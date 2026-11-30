#!/bin/bash
#
# Checks every proof of the artifact and the boundary checker. Writes only
# to build/.

set -euo pipefail

JOBS=${JOBS:-8}

readonly JASMIN_URL=https://github.com/jasmin-lang/jasmin.git
readonly JASMIN_BASE=1a54c9292f4de8003a2d3c42ebf51c674ea6ecea
readonly JASMIN_TREE=05378c160295c82011f142bbaef0920f9d02fab1
readonly X86=(-arch x86-64 -system linux -call-conv linux)
readonly ARM=(-arch armv8a -system macosx)

usage() {
  cat <<EOF
usage: [JOBS=N] ./check.sh [JASMIN]

Needs Rocq 9.0.1 and the opam dependencies of Jasmin.

  JASMIN  a local Jasmin clone, to skip the download
  JOBS    parallel jobs of make (default 8)
EOF
}

ok()  { echo "  ok    $*"; }
die() { echo "  FAIL  $*" >&2; exit 1; }

jasminc() { "$J/compiler/jasminc" "$@" 2>&1; }

# says PATTERN... succeeds when every pattern occurs in the last jasminc output.
says() {
  local p
  for p in "$@"; do
    grep -q -- "$p" <<< "$out" || return 1
  done
}

patched_jasmin() {
  echo "1/4  Jasmin ${JASMIN_BASE:0:7} with patch series 1 and 2"
  if [[ ! -d $J ]]; then
    git clone -q "${1:-$JASMIN_URL}" "$J"
    git -C "$J" checkout -q "$JASMIN_BASE"
    git -C "$J" -c user.name=check -c user.email=check@localhost \
      am -q "$PWD"/jasmin/[12]-*/*.patch
  fi
  [[ $(git -C "$J" rev-parse 'HEAD^{tree}') = "$JASMIN_TREE" ]] ||
    die "patched tree differs from ${JASMIN_TREE:0:8}. Remove build/jasmin and rerun."
  ok "tree $JASMIN_TREE"

  grep -rqwE 'Admitted\.|admit\.' "$J/proofs" rocq && die "Admitted or admit in a proof"
  grep -qE '^[[:space:]]*((Local|Global)[[:space:]]+)?(Axiom|Axioms|Parameter|Parameters|Conjecture)[[:space:]]' \
    rocq/*.v && die "Axiom or Parameter declared in rocq/*.v"
  ok "no Admitted or admit"

  case "$(coqc --version 2>/dev/null)" in
    *"version 9.0"*) ok "$(coqc --version | head -1)" ;;
    *) die "Rocq 9.0 not found. Run: opam install --deps-only build/jasmin" ;;
  esac
}

jasmin_proofs() {
  echo
  echo "2/4  Jasmin proofs and compiler"
  make -C "$J" -j"$JOBS" build > build/jasmin.log 2>&1 || die "see build/jasmin.log"
  ok "built"
}

rocq_proofs() {
  echo
  echo "3/4  Rocq development and its axioms"
  mkdir -p "$R"
  cp -p rocq/*.v rocq/Makefile "$R"
  make -s -C "$R" -j"$JOBS" JASMIN="$J/proofs" model jasmin > build/rocq.log 2>&1 ||
    die "see build/rocq.log"
  ok "built"
  make -s -C "$R" JASMIN="$J/proofs" assumptions > build/axioms.log 2>&1 ||
    die "see build/axioms.log"
  grep -hv '^exit ' rocq/verification/assumptions.log rocq/verification/assumptions-multi.log |
    diff -b - build/axioms.log > /dev/null ||
    die "axioms differ from rocq/verification/, see build/axioms.log"
  ok "axioms of every theorem equal rocq/verification/"
}

boundary_checker() {
  echo
  echo "4/4  Boundary checker on control programs"

  out=$(jasminc "${X86[@]}" -clear-regs-fence -check-boundary 8 \
    -o build/control.s measure/checker/boundary-control.jazz) && die "jasminc accepted k"
  says 'k FAIL (depth 0' 'f PASS (depth 2' || die "$out"
  ok "k fails at its system call, f passes at depth 2"

  out=$(jasminc "${ARM[@]}" -check-boundary 8 \
    -o build/fence.s measure/checker/boundary-fence.jazz) && die "jasminc accepted bare"
  says 'bare FAIL (depth 0' 'pair PASS (depth 0' || die "$out"
  ok "on ARMv8-A, pair passes with dsb sy then isb, bare fails with isb alone"

  out=$(jasminc "${ARM[@]}" -check-boundary 8 \
    -o build/isb.s measure/checker/boundary-isb.jazz) && die "jasminc accepted inner and callee"
  says 'inner FAIL (depth 0' 'callee FAIL (depth 1' \
    'inner_pair PASS (depth 0' 'callee_pair PASS (depth 1' || die "$out"
  ok "on ARMv8-A, an isb inside a body or a callee passes after dsb sy and fails alone"

  out=$(jasminc "${X86[@]}" -clear-regs-fence -check-boundary 8 \
    -o build/thm6-instance.s examples/thm6-instance.jazz) || die "$out"
  { says 'f PASS (depth 0' && cmp -s build/thm6-instance.s examples/thm6-instance.s; } ||
    die "examples/thm6-instance.s differs from jasminc's output"
  ok "the export of rocq/InstanceX86.v passes at depth 0 and compiles to examples/thm6-instance.s"

  out=$(jasminc "${X86[@]}" -clear-regs-fence -check-boundary 8 \
    -o build/thm6-clear.s examples/thm6-clear.jazz) || die "$out"
  { says 'g PASS (depth 0' && cmp -s build/thm6-clear.s examples/thm6-clear.s; } ||
    die "examples/thm6-clear.s differs from jasminc's output"
  out=$(jasminc "${X86[@]}" -o build/thm6-clear-noclear.s examples/thm6-clear.jazz) || die "$out"
  cmp -s build/thm6-clear-noclear.s examples/thm6-clear-noclear.s ||
    die "examples/thm6-clear-noclear.s differs from jasminc's output"
  ok "the export of rocq/InstanceX86Clear.v passes at depth 0 and compiles to examples/thm6-clear.s"
  ok "without clearing, it compiles to examples/thm6-clear-noclear.s, where rcx is not cleared"
}

main() {
  case ${1:-} in
    -h | --help) usage; exit 0 ;;
    -*) usage >&2; exit 1 ;;
  esac
  [[ $# -le 1 ]] || { usage >&2; exit 1; }

  cd "$(dirname "$0")"
  J=$PWD/build/jasmin
  R=$PWD/build/rocq

  patched_jasmin "$@"
  jasmin_proofs
  rocq_proofs
  boundary_checker
  echo
  echo "All checks passed in $SECONDS s."
}

main "$@"
