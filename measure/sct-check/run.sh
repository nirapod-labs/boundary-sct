#!/bin/bash
#
# Types the measured libraries with jasmin-ct --sct.

# No -e: a jasmin-ct that rejects a file gives a verdict, not an error.
set -u

HERE=$(cd "$(dirname "$0")" && pwd)
LAB=$(cd "$HERE/../.." && pwd)
. "$HERE/../lib.sh"

CT=$MEASURE/native/src/boundary/compiler/jasmin-ct
CHK=$MEASURE/build/checker
UNITS="x86_64-portable x86_64-shani x86_64-avx2 aarch64-portable"

usage() {
  cat <<EOF
usage: SECP=... SHA2=... LIBJADE=... ./run.sh OUT

SHA2 and LIBJADE are the checkouts of ../README.md. SECP is optional.
Needs the jasmin-ct that ../compilers.sh builds for jasminc-boundary and
the SHA-2 sources that ../checker/run.sh writes to ../build/checker.
EOF
}

check_inputs() {
  local u
  [[ -x $CT ]] || die "$CT is missing. Run measure/compilers.sh first, which builds it."
  for u in $UNITS; do
    [[ -f $CHK/sha2-$u.jazz ]] ||
      die "$CHK/sha2-$u.jazz is missing. Run measure/checker/run.sh first, which writes it."
  done
}

write_env() {
  echo "date: $(date -u +%FT%TZ)"
  echo "host: $(uname -srm)"
  echo "jasmin-ct: $(shasum -a 256 "$CT" | cut -d' ' -f1)  $("$CT" --version 2>&1 | head -1)"
  echo "jasmin tree: $(git -C "$MEASURE/native/src/boundary" rev-parse HEAD)"
  [[ -z $SECP ]] || record_lib secp256k1 "$SECP"
  record_lib nirapod-sha2 "$SHA2"
  record_lib formosa-libjade "$LIBJADE"
}

# target NAME DIR ARCH FILE INCLUDE...
target() {
  local name=$1 dir=$2 arch=$3 file=$4 v n
  shift 4
  echo "target $name: (cd $dir) jasmin-ct --arch=$arch --sct $* $file" >> "$OUT/env.txt"
  if (cd "$dir" && nice -n 15 "$CT" --arch="$arch" --sct "$@" "$file") > "$OUT/$name.sct.log" 2>&1; then
    v=PASS
  else
    v=FAIL
  fi
  n=$(grep -c -E 'modmsf|nomodmsf' "$OUT/$name.sct.log")
  echo "$name whole-file $v typed=$n" | tee -a "$OUT/verdicts.txt"
}

# The include roots of the ARMv8-A unit, as the checker run recorded them.
aarch64_roots() {
  local roots
  roots=$(grep -E '^target sha2-aarch64-portable' "$LAB/results/checker/boundary-check.env" |
    sed -E 's/.*-stack-zero-size u64 //; s/ build\/checker\/.*//')
  echo "${roots//\$SHA2/$SHA2}"
}

whole_files() {
  local lj=$LIBJADE/src x86=$SHA2/src/x86_64 s2=(-I "Hash=$SHA2/src") roots=() r
  target mlkem768 "$lj" x86-64 mlkem/avx2/sct/768/jmlkem.jazz -I Keccak=fips202
  target mldsa65 "$lj" x86-64 mldsa/avx2/sct/65/mldsa.jazz \
    -I Common=mldsa/avx2/sct/common -I Keccak=fips202
  if [[ -n $SECP ]]; then
    target secp256k1-x86_64 "$LAB" x86-64 "$SECP/src/jasmin/secp256k1.jazz" \
      -I ARCH="$SECP/src/jasmin/x86_64" -I SECP="$SECP/src/jasmin"
    target secp256k1-aarch64 "$LAB" armv8a "$SECP/src/jasmin/secp256k1.jazz" \
      -I ARCH="$SECP/src/jasmin/aarch64" -I SECP="$SECP/src/jasmin"
  fi
  target sha2-x86_64-portable "$LAB" x86-64 "$CHK/sha2-x86_64-portable.jazz" "${s2[@]}" \
    -I HashWord="$x86" -I Sha256Kernel="$SHA2/src" -I Sha512Kernel="$SHA2/src" \
    -I Sha256KernelX="$SHA2/src" -I Sha512KernelX="$SHA2/src"
  target sha2-x86_64-shani "$LAB" x86-64 "$CHK/sha2-x86_64-shani.jazz" "${s2[@]}" \
    -I HashWord="$x86" -I Sha256Kernel="$x86/shani" -I Sha512Kernel="$x86/avx2" \
    -I Sha256KernelX="$x86/shani" -I Sha512KernelX="$SHA2/src"
  target sha2-x86_64-avx2 "$LAB" x86-64 "$CHK/sha2-x86_64-avx2.jazz" "${s2[@]}" \
    -I HashWord="$x86" -I Sha256Kernel="$x86/avx2" -I Sha512Kernel="$x86/avx2" \
    -I Sha256KernelX="$x86/avx2" -I Sha512KernelX="$x86/avx2"
  for r in $(aarch64_roots); do
    roots+=("$r")
  done
  target sha2-aarch64-portable "$LAB" armv8a "$CHK/sha2-aarch64-portable.jazz" "${roots[@]}"
  echo "done" >> "$OUT/verdicts.txt"
}

# The whole-file run also types functions that no export reaches, so each
# export of secp256k1 is typed on its own slice.
slices() {
  local jz=$SECP/src/jasmin arch a d e v names
  for arch in x86-64:x86_64 armv8a:aarch64; do
    [[ -n $SECP ]] || continue
    a=${arch%%:*} d=${arch##*:}
    names=$(grep -h -E '^[[:space:]]*export[[:space:]]+fn' "$jz"/*.jazz "$jz"/*.jinc "$jz/$d"/*.jinc 2>/dev/null |
      sed -E 's/.*fn[[:space:]]+([A-Za-z0-9_]+).*/\1/' |
      sort -u)
    for e in $names; do
      if (cd "$LAB" && nice -n 15 "$CT" --arch="$a" --sct --slice="$e" \
          -I ARCH="$jz/$d" -I SECP="$jz" "$jz/secp256k1.jazz") > "$OUT/secp256k1-$d.$e.sct.log" 2>&1; then
        v=PASS
      else
        v=FAIL
      fi
      echo "secp256k1-$d $e $v" | tee -a "$OUT/verdicts.txt"
    done
  done
  echo done-slices >> "$OUT/verdicts.txt"
}

main() {
  case ${1:-} in
    -h | --help) usage; exit 0 ;;
  esac
  [[ $# -eq 1 ]] || { usage >&2; exit 1; }
  OUT=$1

  optional_secp
  SHA2=$(cd "${SHA2:?set SHA2 to the nirapod-sha2 checkout}" && pwd)
  LIBJADE=$(cd "${LIBJADE:?set LIBJADE to the formosa-libjade checkout}" && pwd)
  check_inputs
  mkdir -p "$OUT"
  write_env > "$OUT/env.txt"
  : > "$OUT/verdicts.txt"
  whole_files
  slices
}

main "$@"
