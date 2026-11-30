#!/bin/bash
#
# Runs jasminc -check-boundary on every export build and counts call depth
# a second way.

set -euo pipefail

cd "$(dirname "$0")"
. ../lib.sh
. ./targets.sh

JC=$NATIVE/bin/jasminc-boundary
BUILD=$MEASURE/build/checker
OUT=$MEASURE/out/checker
RAW=$OUT/boundary-check
CONTROLS="control-x86_64 control-aarch64"
VARIANTS="crf16 crf8 crf4 crf cr16 none16"

usage() {
  cat <<EOF
usage: SECP=... SHA2=... LIBJADE=... nice -n 10 ./run.sh

  SECP     secp256k1 checkout (820882e), optional
  SHA2     nirapod-sha2 checkout (ebdad33)
  LIBJADE  formosa-libjade checkout (408898d7)

Each target is compiled with ../native/bin/jasminc-boundary in six ways:

  crf16   -clear-regs-fence -check-boundary 16
  crf8    -clear-regs-fence -check-boundary 8
  crf4    -clear-regs-fence -check-boundary 4
  crf     -clear-regs-fence, no check (its assembly must equal crf16's)
  cr16    -clear-regs -check-boundary 16 (no fence, so every export fails)
  none16  -check-boundary 16 (no clearing)

Writes boundary-check/, boundary-check.txt, calldepth.txt and their .env
files under ../out/checker, and the assembly to ../build/checker.
EOF
}

# variant V sets the array VF to the jasminc options of V.
variant() {
  case $1 in
    crf16)  VF=(-clear-regs-fence -check-boundary 16) ;;
    crf8)   VF=(-clear-regs-fence -check-boundary 8) ;;
    crf4)   VF=(-clear-regs-fence -check-boundary 4) ;;
    crf)    VF=(-clear-regs-fence) ;;
    cr16)   VF=(-clear-regs -check-boundary 16) ;;
    none16) VF=(-check-boundary 16) ;;
  esac
}

# compile TARGET VARIANT writes the assembly to BUILD, jasminc's output and
# time to RAW, and a line with the exit status to RAW/runs.tsv. jasminc
# exits with 1 when an export fails the check.
compile() {
  local tg=$1 v=$2 asm rc=0
  target "$tg" "$BUILD"
  variant "$v"
  asm=$BUILD/$tg.$v.s
  echo "$tg $v"
  (cd "$CWD" && { time -p env ${JENV:+"$JENV"} "$JC" "${FL[@]}" "${VF[@]}" -o "$asm" "$SRC" \
      > "$RAW/$tg.$v.log" 2>&1; } 2> "$RAW/$tg.$v.time") || rc=$?
  if [[ ! -s $asm ]]; then
    cat "$RAW/$tg.$v.log" >&2
    die "jasminc wrote no assembly for $tg $v"
  fi
  printf '%s\t%s\t%s\t%s\n' "$tg" "$v" "$rc" \
    "$(show jasminc "${FL[@]}" "${VF[@]}" "$SRC")" >> "$RAW/runs.tsv"
}

# The header, library revisions and flags of every target.
env_common() {
  local tg
  record_header
  [[ -z $SECP ]] || record_lib secp256k1 "$SECP"
  record_lib nirapod-sha2 "$SHA2"
  record_lib formosa-libjade "$LIBJADE"
  for tg in $LIBRARIES $CONTROLS; do
    target "$tg" "$BUILD"
    echo "target $tg: $(show ${JENV:+"$JENV"} jasminc "${FL[@]}" "$SRC")"
  done
}

# asm_sums [FILE...] lists the sha256 of these files of BUILD, or of all
# its assembly.
asm_sums() {
  if [[ $# -eq 0 ]]; then
    (cd "$BUILD" && sha256 -- *.s)
  else
    (cd "$BUILD" && sha256 "$@")
  fi | sed 's/^/asm: /'
}

main() {
  local tg v libs=() controls=()
  case ${1:-} in
    -h | --help) usage; exit 0 ;;
  esac

  optional_secp
  SHA2=$(cd "${SHA2:?set SHA2 to the nirapod-sha2 checkout}" && pwd)
  LIBJADE=$(cd "${LIBJADE:?set LIBJADE to the formosa-libjade checkout}" && pwd)
  LIBRARIES="mlkem768 mldsa65 secp256k1-x86_64 sha2-x86_64-portable
    sha2-x86_64-shani sha2-x86_64-avx2 secp256k1-aarch64 sha2-aarch64-portable"
  if [[ -z $SECP ]]; then
    LIBRARIES=$(for tg in $LIBRARIES; do [[ $tg = secp256k1-* ]] || echo "$tg"; done)
  fi
  for tg in $LIBRARIES; do libs+=("$tg.crf16.s"); done
  for tg in $CONTROLS; do controls+=("$tg.crf16.s"); done
  build_tools

  rm -rf ../build/checker ../out/checker/boundary-check
  mkdir -p "$BUILD" "$RAW"
  for tg in $LIBRARIES $CONTROLS; do
    for v in $VARIANTS; do
      compile "$tg" "$v"
    done
  done

  {
    env_common
    for v in $VARIANTS; do
      variant "$v"
      echo "variant $v: ${VF[*]}"
    done
    asm_sums
  } > "$OUT/boundary-check.env"
  {
    env_common
    variant crf16
    echo "variant crf16: ${VF[*]}"
    asm_sums "${libs[@]}"
  } > "$OUT/calldepth.env"

  (cd "$BUILD" && "$BIN/calldepth" "${libs[@]}") > "$OUT/calldepth.txt"
  (cd "$BUILD" && "$BIN/calldepth" "${controls[@]}") > "$RAW/calldepth-control.txt"
  "$BIN/checker-report" "$OUT" > "$OUT/boundary-check.txt"
  sed -n '/^### totals/,$p' "$OUT/boundary-check.txt"
}

main "$@"
