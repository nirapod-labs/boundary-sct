#!/bin/bash
#
# Types the units that run.sh leaves out, and runs the controls.

# No -e: a jasmin-ct that rejects a file gives a verdict, not an error.
set -u
export LC_ALL=C

HERE=$(cd "$(dirname "$0")" && pwd)
. "$HERE/../lib.sh"

# FILE:EXPECT-ct:EXPECT-sct:LINE-ct:LINE-sct
CONTROLS="neg-branch:reject:reject:7:7 neg-address:reject:reject:6:6
          neg-spectre:accept:reject:-:17 pos-spectre:accept:accept:-:-"

usage() {
  cat <<EOF
usage: CT=... [CT_PIN=...] [SHA2=...] [LIBJADE=...] ./extra.sh OUT

  CT           jasmin-ct of the jasminc-boundary tree (Jasmin 1a54c92 with
               patch series 1 and 2)
  CT_PIN       jasmin-ct of the jasminc-pin tree (nirapod-labs/jasmin
               87a265ecc), whose ARMv8-A model has the vector and SHA-2
               instructions of two SHA-2 units
  CT_TREE      source tree of CT, whose commit env.txt then lists
  CT_PIN_TREE  source tree of CT_PIN, likewise
  LIBJADE      ML-KEM-512 and 1024, ML-DSA-44 and 87, whole file, with CT
  SHA2         the three ARMv8-A units of nirapod-sha2, whole file, with
               CT_PIN, and the two vectorized ones with CT as well

A control is OK if its exit status is the expected one and a rejection
names the planted line.
EOF
}

scrub() {
  local args=(-e "s|$HERE|\$MEASURE/sct-check|g" -e "s|$OUT|OUT|g")
  [[ -z ${SHA2:-} ]]    || args+=(-e "s|$SHA2|\$SHA2|g")
  [[ -z ${LIBJADE:-} ]] || args+=(-e "s|$LIBJADE|\$LIBJADE|g")
  sed "${args[@]}"
}

# ct_lines NAME BINARY TREE describes one jasmin-ct and its Jasmin tree.
ct_lines() {
  local name=$1 bin=$2 tree=$3
  [[ -n $bin ]] || return 0
  echo "jasmin-ct ($name): $(sha256 "$bin" | cut -d' ' -f1)  $("$bin" --version 2>&1 | head -1)"
  [[ -z $tree ]] ||
    echo "jasmin tree ($name): commit $(git -C "$tree" rev-parse HEAD), tree $(git -C "$tree" rev-parse 'HEAD^{tree}')"
}

write_env() {
  echo "date: $(date -u +%FT%TZ)"
  echo "host: $(uname -srm)"
  echo "extra.sh: $(sha256 "$0" | cut -d' ' -f1)"
  ct_lines boundary "$CT" "${CT_TREE:-}"
  ct_lines pin "${CT_PIN:-}" "${CT_PIN_TREE:-}"
  [[ -z ${SHA2:-} ]]    || record_lib nirapod-sha2 "$SHA2"
  [[ -z ${LIBJADE:-} ]] || record_lib formosa-libjade "$LIBJADE"
  (cd "$HERE" && sha256 controls/*.jazz) | sed 's/^/control source: /'
}

controls() {
  local c n b row f ect esct lct lsct arch mode flag exp line log st ok
  for c in "boundary:$CT" "pin:${CT_PIN:-}"; do
    n=${c%%:*} b=${c#*:}
    [[ -n $b ]] || continue
    for row in $CONTROLS; do
      IFS=: read -r f ect esct lct lsct <<< "$row"
      for arch in x86-64 armv8a; do
        for mode in ct sct; do
          if [[ $mode = sct ]]; then
            flag=--sct exp=$esct line=$lsct
          else
            flag='' exp=$ect line=$lct
          fi
          log=$OUT/control.$n.$f.$arch.$mode.log
          echo "control $n $f $arch $mode: (cd \$MEASURE/sct-check/controls)" \
            "jasmin-ct --arch=$arch $flag $f.jazz" >> "$OUT/env.txt"
          (cd "$HERE/controls" && "$b" --arch="$arch" ${flag:+"$flag"} "$f.jazz") > "$log" 2>&1
          st=$?

          ok=MISMATCH
          if [[ $exp = accept && $st -eq 0 ]]; then
            ok=OK
          elif [[ $exp = reject && $st -eq 1 ]] &&
            grep -q "\"$f.jazz\", line $line " "$log" &&
            grep -q 'constant type checker' "$log"; then
            ok=OK
          fi
          echo "control $n $f $arch $mode exit=$st expect=$exp $ok" | tee -a "$OUT/verdicts.txt"
        done
      done
    done
  done
}

# target CHECKER-NAME BINARY NAME DIR ARCH FILE INCLUDE...
target() {
  local cn=$1 b=$2 name=$3 dir=$4 arch=$5 file=$6 log v n
  shift 6
  log=$OUT/$name.$cn.sct.log
  echo "target $name ($cn): (cd $dir) jasmin-ct --arch=$arch --sct $* $file" | scrub >> "$OUT/env.txt"
  if (cd "$dir" && nice -n 15 "$b" --arch="$arch" --sct "$@" "$file") > "$log" 2>&1; then
    v=PASS
  else
    v=FAIL
  fi
  scrub < "$log" > "$log.tmp" && mv "$log.tmp" "$log"
  n=$(grep -c -E 'modmsf|nomodmsf' "$log")
  echo "$name $cn whole-file $v typed=$n" | tee -a "$OUT/verdicts.txt"
}

libjade() {
  local lj=$LIBJADE/src p
  for p in 512 1024; do
    target boundary "$CT" "mlkem$p" "$lj" x86-64 "mlkem/avx2/sct/$p/jmlkem.jazz" -I Keccak=fips202
  done
  for p in 44 87; do
    target boundary "$CT" "mldsa$p" "$lj" x86-64 "mldsa/avx2/sct/$p/mldsa.jazz" \
      -I Common=mldsa/avx2/sct/common -I Keccak=fips202
  done
}

sha2_exports() {
  sed -n 's/^export fn \([a-z0-9_]*\)(.*/\1/p' "$SHA2/src/nirapod_sha2.jinc" | sort -u
}

sha2() {
  local exports u src r roots log ns n e
  exports=$(sha2_exports | wc -l | tr -d ' ')
  echo "nirapod-sha2 exports in src/nirapod_sha2.jinc: $exports" >> "$OUT/env.txt"
  for u in aarch64-sha2 aarch64-scalar aarch64-portable; do
    src=$OUT/units/sha2-$u.jazz
    printf 'namespace nirapod_sha2_jz_%s {\n  from Hash require "nirapod_sha2.jinc"\n}\n' \
      "${u//-/_}" > "$src"
    roots=()
    for r in $(make -s -C "$SHA2" "print-roots-$u" | sed "s|=src|=$SHA2/src|g"); do
      roots+=("$r")
    done
    [[ -z ${CT_PIN:-} ]] || target pin "$CT_PIN" "sha2-$u" "$SHA2" armv8a "$src" "${roots[@]}"
    [[ $u = aarch64-portable ]] || target boundary "$CT" "sha2-$u" "$SHA2" armv8a "$src" "${roots[@]}"
  done

  # Every export of the library must have a type in each passing log.
  for log in "$OUT"/sha2-*.pin.sct.log; do
    [[ -e $log ]] || continue
    u=$(basename "$log" .pin.sct.log)
    ns=nirapod_sha2_jz_${u#sha2-}
    ns=${ns//-/_}
    n=0
    for e in $(sha2_exports); do
      if grep -q -E "^(modmsf|nomodmsf) ${ns}::${e} :" "$log"; then
        n=$((n + 1))
      fi
    done
    echo "$u pin exports-typed=$n of $exports" | tee -a "$OUT/verdicts.txt"
  done
}

main() {
  case ${1:-} in
    -h | --help) usage; exit 0 ;;
  esac
  [[ $# -eq 1 ]] || { usage >&2; exit 1; }
  : "${CT:?set CT to a jasmin-ct of the jasminc-boundary tree}"
  mkdir -p "$1/units"
  OUT=$(cd "$1" && pwd)
  [[ -z ${SHA2:-} ]]    || SHA2=$(cd "$SHA2" && pwd)
  [[ -z ${LIBJADE:-} ]] || LIBJADE=$(cd "$LIBJADE" && pwd)

  write_env > "$OUT/env.txt"
  : > "$OUT/verdicts.txt"
  controls
  [[ -z ${LIBJADE:-} ]] || libjade
  [[ -z ${SHA2:-} ]]    || sha2
  echo "done" >> "$OUT/verdicts.txt"
}

main "$@"
