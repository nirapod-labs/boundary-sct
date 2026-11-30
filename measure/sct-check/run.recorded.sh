#!/bin/bash
# Source-level SCT of the measured libraries: jasmin-ct --sct (selective SLH
# typing, misprediction of conditional branches), built from the same tree
# as the compiler of the checker experiment (Jasmin 1a54c92 with patch
# series 1 and 2). One whole-file run per target, with the include paths of
# the checker experiment (work/records/checker/boundary-check.env), and one
# run per export (--slice) where the whole-file run fails.
#
#   ./run.sh OUT
set -u
LAB=$(cd "$(dirname "$0")/../.." && pwd)
OUT=${1:?usage: run.sh OUT}
CT=$LAB/work/artifact/measure/native/src/boundary/compiler/jasmin-ct
SECP=$LAB/work/repos/secp256k1
SHA2=$LAB/work/repos/nirapod-sha2
LJ=$LAB/work/repos/formosa-libjade/src
CHK=$LAB/work/artifact/measure/build/checker
mkdir -p "$OUT"
{ echo "date: $(date -u +%FT%TZ)"; echo "host: $(uname -srm)"
  echo "jasmin-ct: $(shasum -a 256 "$CT" | cut -d' ' -f1)  $($CT --version 2>&1 | head -1)"
  echo "jasmin tree: $(git -C "$LAB/work/artifact/measure/native/src/boundary" rev-parse HEAD)"
  for r in secp256k1 nirapod-sha2 formosa-libjade; do
    echo "$r: $(git -C "$LAB/work/repos/$r" rev-parse HEAD) ($(git -C "$LAB/work/repos/$r" status --porcelain | wc -l | tr -d ' ') changed files)"
  done; } > "$OUT/env.txt"
: > "$OUT/verdicts.txt"
# target NAME DIR ARCH FILE INCLUDES...
target() {
  name=$1 dir=$2 arch=$3 file=$4; shift 4
  echo "target $name: (cd $dir) jasmin-ct --arch=$arch --sct $* $file" >> "$OUT/env.txt"
  if (cd "$dir" && nice -n 15 "$CT" --arch="$arch" --sct "$@" "$file") > "$OUT/$name.sct.log" 2>&1
  then v=PASS; else v=FAIL; fi
  n=$(grep -c -E 'modmsf|nomodmsf' "$OUT/$name.sct.log")
  echo "$name whole-file $v typed=$n" | tee -a "$OUT/verdicts.txt"
}
S2="-I Hash=$SHA2/src"
target mlkem768 "$LJ" x86-64 mlkem/avx2/sct/768/jmlkem.jazz -I Keccak=fips202
target mldsa65 "$LJ" x86-64 mldsa/avx2/sct/65/mldsa.jazz -I Common=mldsa/avx2/sct/common -I Keccak=fips202
target secp256k1-x86_64 "$LAB" x86-64 "$SECP/src/jasmin/secp256k1.jazz" -I ARCH="$SECP/src/jasmin/x86_64" -I SECP="$SECP/src/jasmin"
target secp256k1-aarch64 "$LAB" armv8a "$SECP/src/jasmin/secp256k1.jazz" -I ARCH="$SECP/src/jasmin/aarch64" -I SECP="$SECP/src/jasmin"
target sha2-x86_64-portable "$LAB" x86-64 "$CHK/sha2-x86_64-portable.jazz" $S2 -I HashWord="$SHA2/src/x86_64" -I Sha256Kernel="$SHA2/src" -I Sha512Kernel="$SHA2/src" -I Sha256KernelX="$SHA2/src" -I Sha512KernelX="$SHA2/src"
target sha2-x86_64-shani "$LAB" x86-64 "$CHK/sha2-x86_64-shani.jazz" $S2 -I HashWord="$SHA2/src/x86_64" -I Sha256Kernel="$SHA2/src/x86_64/shani" -I Sha512Kernel="$SHA2/src/x86_64/avx2" -I Sha256KernelX="$SHA2/src/x86_64/shani" -I Sha512KernelX="$SHA2/src"
target sha2-x86_64-avx2 "$LAB" x86-64 "$CHK/sha2-x86_64-avx2.jazz" $S2 -I HashWord="$SHA2/src/x86_64" -I Sha256Kernel="$SHA2/src/x86_64/avx2" -I Sha512Kernel="$SHA2/src/x86_64/avx2" -I Sha256KernelX="$SHA2/src/x86_64/avx2" -I Sha512KernelX="$SHA2/src/x86_64/avx2"
A=$(grep -E '^target sha2-aarch64-portable' "$LAB/work/records/checker/boundary-check.env" | sed -E 's/.*-stack-zero-size u64 //; s/ build\/checker\/.*//; s/\$SHA2/'"$(printf '%s' "$SHA2" | sed 's/\//\\\//g')"'/g')
target sha2-aarch64-portable "$LAB" armv8a "$CHK/sha2-aarch64-portable.jazz" $A
echo done >> "$OUT/verdicts.txt"
# secp256k1: the whole-file run also types functions that no export reaches,
# so each export is typed on its own slice.
for arch in x86-64:x86_64 armv8a:aarch64; do
  a=${arch%%:*} d=${arch##*:}
  for e in $(grep -h -E '^[[:space:]]*export[[:space:]]+fn' "$SECP"/src/jasmin/*.jazz "$SECP"/src/jasmin/*.jinc "$SECP"/src/jasmin/$d/*.jinc 2>/dev/null | sed -E 's/.*fn[[:space:]]+([A-Za-z0-9_]+).*/\1/' | sort -u); do
    if (cd "$LAB" && nice -n 15 "$CT" --arch="$a" --sct --slice="$e" -I ARCH="$SECP/src/jasmin/$d" -I SECP="$SECP/src/jasmin" "$SECP/src/jasmin/secp256k1.jazz") > "$OUT/secp256k1-$d.$e.sct.log" 2>&1
    then v=PASS; else v=FAIL; fi
    echo "secp256k1-$d $e $v" | tee -a "$OUT/verdicts.txt"
  done
done
echo done-slices >> "$OUT/verdicts.txt"
