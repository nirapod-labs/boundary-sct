#!/bin/bash
#
# Measures the residue that an export leaves at its return.

set -euo pipefail
export LC_ALL=C

HERE=$(cd "$(dirname "$0")" && pwd)
. "$HERE/../lib.sh"

JBIN=$NATIVE/bin
B=$MEASURE/build/residue
OUT=$MEASURE/out/residue
FLAG=

usage() {
  cat <<EOF
usage: ./run.sh [-v | -s] [LIB...]

  -v  print every residue word
  -s  add a line per target with the floating-point status words of the
      three runs, which compare-fp-status reads

LIB is sha2, secp256k1 or libjade (x86-64 only), and every library of this
host without LIB:

  sha2       nirapod-sha2, each unit of this host's architecture, built by
             the library's Makefile with jasminc-pin
  secp256k1  three builds: noz (jasminc-upstream), z (jasminc-upstream with
             the library Makefile's STACKZERO flags) and prod (the assembly
             committed in gen/)
  libjade    ML-KEM-768 and ML-DSA-65, the shipped AVX2 assembly, with a
             probe window of 256 KiB

SHA2, SECP and LIBJADE name the checkouts of the libraries.
EOF
}

need() {
  local dir=${!1:-}
  [[ -n $dir && -d $dir ]] || die "set $1 to the $2 checkout"
  printf -v "$1" %s "$(cd "$dir" && pwd)"
}

need_jasminc() {
  [[ -x $JBIN/jasminc-$1 ]] || die "no $JBIN/jasminc-$1. Run ../compilers.sh."
}

# Records name paths relative to the checkouts.
scrub() {
  local args=(-e "s|$JBIN/||g" -e "s|$MEASURE|measure|g") v
  for v in SECP SHA2 LIBJADE; do
    [[ -z ${!v:-} ]] || args+=(-e "s|${!v}|\$$v|g")
  done
  sed "${args[@]}"
}

makevar() {
  printf "print-var:\n\t@echo \$(%s)\n" "$2" |
    make -s --no-print-directory -C "$1" -f Makefile -f - print-var
}

jasminc() {
  local env=$1 name=$2
  shift 2
  echo "command: jasminc-$name $*" | scrub >> "$env"
  "$JBIN/jasminc-$name" "$@"
}

probe() {
  local name=$1 label=$2
  shift 2
  cc -O1 -Wall -Wextra -DBUILD_LABEL="\"$label\"" -o "$B/$name" \
    "$HERE/residue.c" "$HERE/probe_$ARCH.S" "$@"
  "$B/$name" ${FLAG:+"$FLAG"}
}

# make prints each jasminc command on two lines.
make_commands() {
  awk 'c { sub(/^[ \t]+/, " ") } { c = sub(/[ \t]*\\$/, ""); printf "%s%s", $0, c ? "" : "\n" }' "$1" |
    grep "^$JBIN/jasminc-pin " |
    sed "s/.*/command: (cd \$SHA2 \&\& &)/"
}

run_sha2() {
  local d=$B/sha2-$ARCH env=$OUT/$ARCH-sha2.env units lib u
  need SHA2 nirapod-sha2
  case $ARCH in
    aarch64) units="aarch64_sha2 aarch64_scalar aarch64_portable" ;;
    x86_64)  units="x86_64_shani x86_64_avx2 x86_64_portable" ;;
  esac

  { record_header; record_lib nirapod-sha2 "$SHA2"; } | scrub > "$env"
  rm -rf "${d:?}"
  mkdir -p "$d"
  make -C "$SHA2" all BUILD="$d" JASMINC="$JBIN/jasminc-pin" > "$d.log" 2>&1 ||
    { cat "$d.log" >&2; exit 1; }
  make_commands "$d.log" | scrub >> "$env"

  lib=$d/$ARCH-$SYS/lib/libnirapod_sha2_testing.a
  for u in $units; do
    probe "residue-sha2-$u" "nirapod-sha2 $ARCH unit $u (api rows: dispatched unit)" \
      -I"$SHA2/include" -DTARGETS_H='"targets_sha2.h"' -DSHA2_UNIT="$u" "$lib"
  done | tee "$OUT/$ARCH-sha2.txt"
  (cd "$d" && sha256 asm/"$SYS"/*.s) >> "$env"
}

run_secp256k1() {
  local d=$B/secp256k1-$ARCH env=$OUT/$ARCH-secp256k1.env
  local src flags zero prod f v
  need SECP secp256k1
  src=$SECP/src/jasmin/secp256k1.jazz
  case $ARCH in
    aarch64)
      flags=(-arch armv8a -system "$SYS")
      prod=gen/aarch64/secp256k1.s
      [[ $SYS = linux ]] || prod=gen/aarch64/secp256k1.macho.s
      ;;
    x86_64)
      flags=(-arch x86-64 -call-conv linux -system linux)
      prod=gen/x86_64/secp256k1.s
      ;;
  esac
  flags+=(-I "ARCH=$SECP/src/jasmin/$ARCH" -I "SECP=$SECP/src/jasmin")
  zero=("${flags[@]}")
  for f in $(makevar "$SECP" "STACKZERO_$ARCH"); do
    zero+=("$f")
  done

  { record_header; record_lib secp256k1 "$SECP"; } | scrub > "$env"
  rm -rf "${d:?}"
  mkdir -p "$d"
  jasminc "$env" upstream "${flags[@]}" -o "$d/secp.noz.s" "$src"
  jasminc "$env" upstream "${zero[@]}" -o "$d/secp.z.s" "$src"
  cp "$SECP/$prod" "$d/secp.prod.s"
  echo "prod: copy of \$SECP/$prod" >> "$env"

  for v in noz z prod; do
    probe "residue-secp-$v" "secp256k1 $ARCH $v" -DTARGETS_H='"targets_secp256k1.h"' "$d/secp.$v.s"
  done | tee "$OUT/$ARCH-secp256k1.txt"
  (cd "$d" && sha256 secp.*.s) >> "$env"
}

run_libjade() {
  local env=$OUT/x86_64-libjade.env asm
  if [[ $ARCH != x86_64 ]]; then
    echo "libjade: x86-64 assembly only, skipped on $ARCH"
    return
  fi
  need LIBJADE formosa-libjade
  asm=("$LIBJADE/asm/mlkem/avx2/mlkem768_avx2_sct.s"
       "$LIBJADE/asm/mldsa/avx2/mldsa65_avx2_sct.s")

  { record_header; record_lib formosa-libjade "$LIBJADE"; } | scrub > "$env"
  probe residue-libjade "formosa-libjade x86_64 avx2 (committed asm)" \
    -DSTACK_N=262144 -DTARGETS_H='"targets_libjade.h"' "${asm[@]}" |
    tee "$OUT/x86_64-libjade.txt"
  sha256 "${asm[@]}" | scrub >> "$env"
}

main() {
  local libs lib
  case $(uname -m) in
    arm64 | aarch64) ARCH=aarch64 ;;
    x86_64)          ARCH=x86_64 ;;
    *)               die "unsupported machine $(uname -m)" ;;
  esac
  case $(uname -s) in
    Darwin) SYS=macosx ;;
    *)      SYS=linux ;;
  esac

  case ${1:-} in
    -h | --help) usage; exit 0 ;;
    -v | -s)     FLAG=$1; shift ;;
  esac
  if [[ $# -gt 0 ]]; then
    libs="$*"
  elif [[ $ARCH = x86_64 ]]; then
    libs="sha2 secp256k1 libjade"
  else
    libs="sha2 secp256k1"
  fi

  for lib in $libs; do
    case $lib in
      sha2)      need SHA2 nirapod-sha2; need_jasminc pin ;;
      secp256k1) need SECP secp256k1; need_jasminc upstream ;;
      libjade)   [[ $ARCH != x86_64 ]] || need LIBJADE formosa-libjade ;;
      *)         die "unknown library $lib. LIB is sha2, secp256k1 or libjade." ;;
    esac
  done

  mkdir -p "$B" "$OUT"
  for lib in $libs; do
    "run_$lib"
  done
}

main "$@"
