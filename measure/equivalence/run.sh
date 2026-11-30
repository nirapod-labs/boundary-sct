#!/bin/bash
#
# Residue and outputs of builds with -clear-regs and -clear-regs-fence, run
# natively.

set -euo pipefail
export LC_ALL=C

HERE=$(cd "$(dirname "$0")" && pwd)
. "$HERE/../lib.sh"

JBIN=$NATIVE/bin
RES=$MEASURE/residue
OUT=$MEASURE/out/equivalence
B=$MEASURE/build/equivalence
SEED=${SEED:-0x243f6a8885a308d3}
ITERS=${ITERS:-200}
MODES="none clear-regs clear-regs-fence"

usage() {
  cat <<EOF
usage: SECP=... SHA2=... ./run.sh [PART...]

  native   jasminc-boundary builds secp256k1 and the SHA-2 units of this
           host with none, clear-regs and clear-regs-fence. residue.c runs
           on every build and equiv.c compares each clearing build with
           none. On arm64 equiv-rand.c also compares them on ITERS random
           inputs, against a control that must differ, and the exit
           sequence of jz_seckey_verify is cut for Figure 4.
  simd     arm64 only: the same with jasminc-simd and the three ARMv8-A
           SHA-2 units, with counts of clearing instructions and vstate.c
  regress  regress.sh on the trees of jasminc-boundary and jasminc-simd,
           or one of them with regress-boundary or regress-simd

Without PART: native simd regress on arm64, native on x86_64.

  SECP, SHA2   secp256k1 (820882e, optional) and nirapod-sha2 (ebdad33)
  SEED, ITERS  equiv-rand inputs (0x243f6a8885a308d3, 200)
  CPU          Linux: run every harness under taskset -c CPU
  MC           llvm-mc for regress (default: PATH, then Homebrew LLVM)
EOF
}

suffix() {
  case $1 in
    clear-regs)       echo __cr ;;
    clear-regs-fence) echo __crf ;;
  esac
}

need() {
  local f
  for f in "$@"; do
    [[ -e $f ]] || die "missing $f"
  done
}

need_lib() {
  local dir=${!1:-}
  [[ -n $dir && -d $dir ]] || die "set $1 to the $2 checkout"
  printf -v "$1" %s "$(cd "$dir" && pwd)"
}

scrub() {
  sed -e "s|${SECP:-/nonexistent}|\$SECP|g" \
      -e "s|${SHA2:-/nonexistent}|\$SHA2|g" \
      -e "s|$MEASURE/|measure/|g"
}

on_cpu() {
  if [[ -n ${CPU:-} ]]; then
    taskset -c "$CPU" "$@"
  else
    "$@"
  fi
}

# build EXE ARG... compiles with cc -O1, and keeps the messages in EXE.log.
build() {
  local exe=$1
  shift
  cc -O1 -o "$exe" "$@" > "$exe.log" 2>&1 || { cat "$exe.log" >&2; return 1; }
}

# report PREFIX CMD... runs a comparison. A nonzero exit means a
# difference, which the printed counts show.
report() {
  local prefix=$1
  shift
  { on_cpu "$@" 2>&1 || true; } | sed "s/^/$prefix: /"
}

# report_ctl PREFIX CMD... is report for a control that must differ,
# without the lines of single differences.
report_ctl() {
  local prefix=$1
  shift
  { on_cpu "$@" 2>&1 || true; } |
    { grep -Ev '^(DIFFER|fixed: )' || true; } |
    sed "s/^/$prefix: /"
}

rename() {
  "$BIN/rename-exports" "$1" "$2" "$3" > /dev/null
}

# swapctl FILE A B exchanges the exports A__ctl and B__ctl in FILE.
swapctl() {
  sed "s/$2__ctl/@@__ctl/g; s/$3__ctl/$2__ctl/g; s/@@__ctl/$3__ctl/g" "$1" > "$1.tmp"
  mv "$1.tmp" "$1"
}

# The jasminc flags and include roots of a SHA-2 unit, from the library's
# Makefile.
unit_flags() {
  make -s --no-print-directory -C "$SHA2" -f Makefile -f "$W/unit-flags.mk" "print-unit-flags-$1"
  make -s --no-print-directory -C "$SHA2" "print-roots-$1" | sed "s|=src|=$SHA2/src|g"
}

# setup SET JASMINC UNITS selects a set of builds. A is its assembly folder
# and W its scratch folder.
setup() {
  local m
  SET=$1 JC=$JBIN/$2 JCN=$2 UNITS=$3
  A=$B/$SET
  W=$A/run
  need "$JC"
  need_lib SHA2 nirapod-sha2
  rm -rf "${A:?}"
  mkdir -p "$A/units" "$W" "$OUT"
  for m in $MODES; do
    mkdir -p "$A/sha2-$m"
  done
  cat > "$W/unit-flags.mk" <<'EOF'
print-unit-flags-%:
	@echo $(call unit_flags,$*,$(SYSTEM_$(call unit_arch,$*)))
EOF
  case $HOST in
    aarch64) JARCH=armv8a ;;
    x86_64)  JARCH=x86-64 ;;
  esac
  PROBE=$RES/probe_$HOST.S
  SECP_FLAGS=(-arch "$JARCH" -system "$SYS"
              -I "ARCH=$SECP/src/jasmin/$HOST" -I "SECP=$SECP/src/jasmin"
              -stack-zero loop -stack-zero-size u64)
}

# secp256k1 and each unit of UNITS in every mode. A unit that the compiler
# rejects is printed with its messages and left out of OK_UNITS.
generate() {
  local m u ok w args
  echo "## generation: $JCN"
  for m in $MODES; do
    [[ -n $SECP ]] || continue
    args=("${SECP_FLAGS[@]}")
    [[ $m = none ]] || args+=("-$m")
    "$JC" "${args[@]}" -o "$A/secp.$m.s" "$SECP/src/jasmin/secp256k1.jazz" \
      > "$W/jc-secp-$m.log" 2>&1 || { cat "$W/jc-secp-$m.log" >&2; return 1; }
    echo "secp256k1 $m: ok"
  done

  OK_UNITS=
  for u in $UNITS; do
    printf 'namespace nirapod_sha2_jz_%s {\n  from Hash require "nirapod_sha2.jinc"\n}\n' \
      "${u//-/_}" > "$A/units/$u.jazz"
    ok=1
    for m in $MODES; do
      args=()
      for w in $(unit_flags "$u"); do
        args+=("$w")
      done
      [[ $m = none ]] || args+=("-$m")
      if "$JC" "${args[@]}" -o "$A/sha2-$m/$u.s" "$A/units/$u.jazz" > "$W/jc-$u-$m.log" 2>&1; then
        echo "nirapod-sha2 $u $m: ok"
      else
        echo "nirapod-sha2 $u $m: REJECTED by the compiler:"
        sed 's/^/    /' "$W/jc-$u-$m.log"
        rm -f "$A/sha2-$m/$u.s"
        ok=0
      fi
    done
    [[ $ok = 0 ]] || OK_UNITS="$OK_UNITS $u"
  done
}

counts() {
  local f movi mov0 dsb ret vregs
  echo "## assembly counts per file: movi vN.2d #0, mov xN #0, dsb sy, ret, V registers named"
  for f in "$A"/secp.*.s "$A"/sha2-*/*.s; do
    [[ -e $f ]] || continue
    movi=$(grep -c 'movi.*\.2d, #0' "$f" || true)
    mov0=$(grep -cE 'mov[[:space:]]+x[0-9]+, #0$' "$f" || true)
    dsb=$(grep -c 'dsb sy' "$f" || true)
    ret=$(grep -cE '^[[:space:]]+ret' "$f" || true)
    vregs=$(grep -oE '\bv[0-9]+\.' "$f" | sort -u | tr -d . | sort -t v -k2 -n | tr '\n' ' ' || true)
    printf '%s: movi %s  mov0 %s  dsb %s  ret %s  vregs %s\n' \
      "${f#"$A"/}" "$movi" "$mov0" "$dsb" "$ret" "$vregs"
  done
}

# residue.c on every build. SHA2_T holds the target flags of the SHA-2 units.
residue() {
  local m u
  echo "## residue"
  for m in $MODES; do
    if [[ -n $SECP ]]; then
      build "$W/res-secp-$m" -I"$RES" -DTARGETS_H='"targets_secp256k1.h"' \
        -DBUILD_LABEL="\"secp256k1 $HOST, $JCN, $m\"" "$RES/residue.c" "$PROBE" "$A/secp.$m.s"
      on_cpu "$W/res-secp-$m"
    fi
    for u in $OK_UNITS; do
      build "$W/res-$u-$m" "${SHA2_T[@]}" -DSHA2_UNIT="${u//-/_}" \
        -DBUILD_LABEL="\"nirapod-sha2 $u, $JCN, $m\"" "$RES/residue.c" "$PROBE" "$A/sha2-$m/$u.s"
      on_cpu "$W/res-$u-$m"
    done
  done
}

vstate() {
  local m u
  echo "## vstate (absolute V state at return)"
  for m in $MODES; do
    for u in $OK_UNITS; do
      build "$W/vstate-$u-$m" -I"$HERE" -DSHA2_UNIT="${u//-/_}" -DTARGETS_H='"targets_sha2_simd.h"' \
        -DBUILD_LABEL="\"nirapod-sha2 $u, $JCN, $m\"" "$HERE/vstate.c" "$PROBE" "$A/sha2-$m/$u.s"
      if "$W/vstate-$u-$m"; then
        echo "vstate $u $m: ideal box holds for V"
      else
        echo "vstate $u $m: ideal box does NOT hold for V"
      fi
    done
  done
}

# asm NAME MODE prints the assembly file of secp256k1, for NAME secp, or of
# a SHA-2 unit.
asm() {
  if [[ $1 = secp ]]; then
    echo "$A/secp.$2.s"
  else
    echo "$A/sha2-$2/$1.s"
  fi
}

# equiv_lib NAME CTL_A CTL_B TARGET_FLAG... runs equiv.c and, with RAND=1,
# equiv-rand.c and its control, in which exports CTL_A and CTL_B swap names.
equiv_lib() {
  local name=$1 ca=$2 cb=$3 m lib label none objs=()
  shift 3
  none=$(asm "$name" none)
  for m in clear-regs clear-regs-fence; do
    rename "$(asm "$name" "$m")" "$W/eq-$name.$m.s" "$(suffix "$m")"
    objs+=("$W/eq-$name.$m.s")
  done
  if [[ $name = secp ]]; then
    lib=-DLIB_SECP label=secp
  else
    lib=-DLIB_SHA2 label="sha2 $name"
  fi

  build "$W/equiv-$name" -rdynamic "$@" "$HERE/equiv.c" "$PROBE" "$none" "${objs[@]}"
  report "$label equiv.c" "$W/equiv-$name" __cr __crf
  [[ $RAND = 1 ]] || return 0

  rename "$none" "$W/eq-$name.ctl.s" __ctl
  swapctl "$W/eq-$name.ctl.s" "$ca" "$cb"
  build "$W/equivr-$name" -rdynamic "$@" "$lib" "$HERE/equiv-rand.c" "$PROBE" "$none" \
    "${objs[@]}" "$W/eq-$name.ctl.s"
  report "$label equiv-rand" "$W/equivr-$name" "$SEED" "$ITERS" __cr __crf
  report_ctl "$label equiv-rand ctl (must differ)" "$W/equivr-$name" "$SEED" "$ITERS" __ctl
}

equiv() {
  local u
  echo "## output equivalence (none vs each clearing mode)"
  if [[ -n $SECP ]]; then
    equiv_lib secp jz_seckey_tweak_add jz_seckey_tweak_mul -I"$RES" -DTARGETS_H='"targets_secp256k1.h"'
  fi
  for u in $OK_UNITS; do
    equiv_lib "$u" __sha224 __sha256 "${SHA2_T[@]}" -DSHA2_UNIT="${u//-/_}"
  done
}

env_record() {
  local u
  record_header
  [[ -z $SECP ]] || record_lib secp256k1 "$SECP"
  record_lib nirapod-sha2 "$SHA2"
  echo "compiler: $JCN"
  [[ -z $SECP ]] || echo "secp256k1 flags: ${SECP_FLAGS[*]} [-<mode>]"
  for u in $OK_UNITS; do
    echo "nirapod-sha2 $u flags: $(unit_flags "$u" | tr '\n' ' ')[-<mode>]"
  done
  [[ $RAND = 0 ]] || echo "equiv-rand: seed $SEED, $ITERS inputs per export"
  echo "cc: -O1, equiv and equiv-rand with -rdynamic"
  (cd "$MEASURE" && sha256 residue/residue.c "residue/probe_$HOST.S" residue/targets_secp256k1.h \
    residue/targets_sha2.h equivalence/*.c equivalence/*.h tools/rename.c tools/util.c tools/util.h)
  if [[ -n $SECP ]]; then
    (cd "$B" && sha256 "$SET"/secp.*.s "$SET"/sha2-*/*.s)
  else
    (cd "$B" && sha256 "$SET"/sha2-*/*.s)
  fi
}

# The exit sequence of jz_seckey_verify in the clear-regs-fence build of
# secp256k1, with its own .env record.
exit_sequence() {
  local s=$A/secp.clear-regs-fence.s
  "$BIN/exitseq" "$s" "$SET/secp.clear-regs-fence.s" jz_seckey_verify \
    "$(sha256 "$s" | cut -d' ' -f1)" > "$OUT/exit-sequence-$SET.txt"
  {
    record_header
    record_lib secp256k1 "$SECP"
    echo "compiler: $JCN"
    echo "secp256k1 flags: ${SECP_FLAGS[*]} -clear-regs-fence"
    (cd "$B" && sha256 "$SET/secp.clear-regs-fence.s")
  } | scrub > "$OUT/exit-sequence-$SET.env"
}

# run_set NAME runs every check of the current set into record NAME.
run_set() {
  {
    generate
    [[ $COUNTS = 0 ]] || counts
    residue
    [[ $VSTATE = 0 ]] || vstate
    equiv
    env_record | scrub > "$OUT/$1.env"
  } 2>&1 | scrub | tee "$OUT/$1.txt"
}

part_native() {
  case $HOST in
    aarch64)
      setup aarch64 jasminc-boundary "aarch64-portable aarch64-scalar aarch64-sha2"
      SHA2_T=(-I"$RES" -I"$SHA2/include" -DRAW_ONLY '-DTARGETS_H="targets_sha2.h"')
      RAND=1 COUNTS=0 VSTATE=0
      run_set native-aarch64
      [[ -z $SECP ]] || exit_sequence
      ;;
    x86_64)
      setup x86_64 jasminc-boundary "x86_64-shani x86_64-avx2"
      SHA2_T=(-I"$RES" -I"$SHA2/include" -DRAW_ONLY '-DTARGETS_H="targets_sha2.h"')
      RAND=0 COUNTS=0 VSTATE=0
      run_set native-x86_64
      ;;
  esac
}

part_simd() {
  [[ $HOST = aarch64 ]] || die "simd needs an ARMv8-A host"
  setup aarch64-simd jasminc-simd "aarch64-scalar aarch64-sha2 aarch64-portable"
  SHA2_T=(-I"$RES" -I"$HERE" '-DTARGETS_H="targets_sha2_simd.h"')
  RAND=1 COUNTS=1 VSTATE=1
  run_set native-aarch64-simd
}

find_mc() {
  local c
  for c in llvm-mc /opt/homebrew/opt/llvm/bin/llvm-mc /usr/local/opt/llvm/bin/llvm-mc; do
    if command -v "$c" > /dev/null; then
      command -v "$c"
      return 0
    fi
  done
  echo "run.sh: no llvm-mc found. Set MC." >&2
  return 1
}

# part_regress TREE... runs regress.sh on native/src/TREE with jasminc-TREE.
part_regress() {
  local t tree
  MC=${MC:-$(find_mc)}
  export MC
  mkdir -p "$OUT"
  for t in "$@"; do
    tree=$NATIVE/src/$t
    need "$tree/compiler" "$JBIN/jasminc-$t"
    "$HERE/regress.sh" "$tree" "$JBIN/jasminc-$t" 2>&1 | scrub | tee "$OUT/regress-$t.txt"
    {
      record_header
      echo "tree: native/src/$t, commit $(git -C "$tree" rev-parse HEAD), tree $(git -C "$tree" rev-parse 'HEAD^{tree}')"
      echo "compiler: jasminc-$t"
      echo "llvm-mc: $("$MC" --version | head -1)"
    } | scrub > "$OUT/regress-$t.env"
  done
}

main() {
  local parts p
  case $(uname -m) in
    arm64 | aarch64) HOST=aarch64 ;;
    x86_64)          HOST=x86_64 ;;
    *)               die "unsupported machine $(uname -m)" ;;
  esac
  case $(uname -s) in
    Darwin) SYS=macosx ;;
    *)      SYS=linux ;;
  esac
  case ${1:-} in
    -h | --help) usage; exit 0 ;;
  esac

  if [[ $# -gt 0 ]]; then
    parts="$*"
  elif [[ $HOST = aarch64 ]]; then
    parts="native simd regress"
  else
    parts=native
  fi
  case " $parts " in
    *" native "* | *" simd "*) optional_secp ;;
  esac

  build_tools
  for p in $parts; do
    case $p in
      native | simd)                   "part_$p" ;;
      regress)                         part_regress boundary simd ;;
      regress-boundary | regress-simd) part_regress "${p#regress-}" ;;
      *)                               die "unknown part $p. PART is native, simd or regress." ;;
    esac
  done
}

main "$@"
