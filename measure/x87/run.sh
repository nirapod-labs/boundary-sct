#!/bin/bash
#
# MMX state at the exits of libjade, with and without clearing.

set -euo pipefail
export LC_ALL=C

HERE=$(cd "$(dirname "$0")" && pwd)
. "$HERE/../lib.sh"

JBIN=$NATIVE/bin
R=$MEASURE/residue
B=$MEASURE/build/x87
A=$B/asm
OUT=$MEASURE/out/x87
SHIPPED=(asm/mlkem/avx2/mlkem768_avx2_sct.s asm/mldsa/avx2/mldsa65_avx2_sct.s)
BUILDS="base cr crf cr0 crf0"
LIBS="mlkem768 mldsa65"

usage() {
  cat <<EOF
usage: LIBJADE=... [MC=...] [CPU=N] ./run.sh

Part (a) runs on any host. It compiles both libraries for x86-64 with the
flags of the shipped assembly, in five builds:

  base  jasminc-boundary
  cr    jasminc-boundary -clear-regs
  crf   jasminc-boundary -clear-regs-fence
  cr0   jasminc-old -clear-regs
  crf0  jasminc-old -clear-regs-fence

and writes ../out/x87/mmx-asm-x86_64.txt and mmx-functions.txt. On x86-64,
x87-abi-x86_64.txt and native-x86_64-mmx.txt follow. MC is the assembler
of part (a), by default llvm-mc, else cc. CPU is a core for taskset on
Linux.
EOF
}

scrub() {
  sed -e "s|$JBIN/||g" -e "s|$LIBJADE|\$LIBJADE|g" -e "s|$MEASURE|measure|g"
}

# build_of TAG sets JC, the compiler of a build, and OPT, its option.
build_of() {
  case $1 in
    base) JC=boundary OPT= ;;
    cr)   JC=boundary OPT=-clear-regs ;;
    crf)  JC=boundary OPT=-clear-regs-fence ;;
    cr0)  JC=old      OPT=-clear-regs ;;
    crf0) JC=old      OPT=-clear-regs-fence ;;
  esac
}

# compile ENV TAG builds both libraries into A, and notes the commands in ENV.
compile() {
  local env=$1 tag=$2 t0
  build_of "$tag"
  t0=$(date +%s)
  set -- "$JBIN/jasminc-$JC" -arch=x86-64 -system linux -call-conv linux ${OPT:+"$OPT"}
  {
    echo "command: (cd \$LIBJADE/src && JASMINPATH=Keccak=fips202" \
      "jasminc-$JC ${*:2} -o $A/mlkem768.$tag.s mlkem/avx2/sct/768/jmlkem.jazz)"
    echo "command: (cd \$LIBJADE/src && JASMINPATH=Common=mldsa/avx2/sct/common:Keccak=fips202" \
      "jasminc-$JC ${*:2} -o $A/mldsa65.$tag.s mldsa/avx2/sct/65/mldsa.jazz)"
  } | scrub >> "$env"
  (
    cd "$LIBJADE/src"
    JASMINPATH=Keccak=fips202 \
      "$@" -o "$A/mlkem768.$tag.s" mlkem/avx2/sct/768/jmlkem.jazz
    JASMINPATH=Common=mldsa/avx2/sct/common:Keccak=fips202 \
      "$@" -o "$A/mldsa65.$tag.s" mldsa/avx2/sct/65/mldsa.jazz
  )
  printf '%-5s %-26s %-18s ok %3s s\n' "$tag" "jasminc-$JC" "$OPT" $(($(date +%s) - t0))
}

# assembler sets the array AS to the command that assembles x86-64 Linux
# assembly on this host.
assembler() {
  if [[ -n ${MC:-} ]] || command -v llvm-mc > /dev/null; then
    AS=("${MC:-llvm-mc}" -triple=x86_64-unknown-linux-gnu -filetype=obj)
  elif [[ $(uname -m) = x86_64 && $(uname -s) = Linux ]]; then
    AS=(cc -c)
  else
    AS=(cc -c -target x86_64-linux-gnu)
  fi
}

# diff_new OLD NEW prints the number of lines that NEW removes from OLD,
# and each line that it adds, with registers abstracted, and its count.
diff_new() {
  local d
  d=$B/diff/$(basename "$1" .s)-$(basename "$2" .s).diff
  mkdir -p "$B/diff"
  diff "$1" "$2" > "$d" || [[ $? -eq 1 ]]
  echo "### $(basename "$1") -> $(basename "$2"): $(grep -c '^<' "$d" || true) lines removed"
  awk '
    /^>/ { gsub(/%r[a-z0-9]+/, "%rX"); gsub(/%mm[0-7]/, "%mmN"); n[$0]++ }
    END  { for (k in n) printf "%4d %s\n", n[k], k }
  ' "$d" | sort -rn
}

# epilogue FILE FUNCTION N prints the last N lines of FUNCTION up to its
# first ret.
epilogue() {
  echo "### $2"
  awk -v f="$2:" -v n="$3" '
    $0 == f { on = 1; k = 0; next }
    on {
      line[k++ % n] = $0
      if ($0 ~ /^[ \t]+ret/) {
        for (i = k - n; i < k; i++)
          if (i >= 0) print line[i % n]
        exit
      }
    }
  ' "$1"
}

static_part() {
  local env=$OUT/mmx-asm-x86_64.env as_name tag lib f o pair fn
  assembler
  { record_header; record_lib formosa-libjade "$LIBJADE"; } > "$env"
  rm -rf "${A:?}"
  mkdir -p "$A" "$B/obj"

  echo "# x86-64 assembly of formosa-libjade ML-KEM-768 and ML-DSA-65 in five builds" \
    "(host and compilers in mmx-asm-x86_64.env)"
  echo
  echo "## (a) compile"
  for tag in $BUILDS; do
    compile "$env" "$tag"
  done
  (cd "$A" && sha256 -- *.s) | tee -a "$env"

  echo
  as_name="$(basename "${AS[0]}") ${AS[*]:1}"
  echo "## assembled with $as_name"
  echo "assembler: $as_name ($("${AS[@]}" --version 2>&1 | head -n 1))" >> "$env"
  for f in "$A"/*.s; do
    o=$B/obj/$(basename "$f" .s)
    if "${AS[@]}" -o "$o.o" "$f" 2> "$o.log"; then
      echo "ok $(basename "$f")"
    else
      echo "FAIL $(basename "$f")"
    fi
  done

  echo
  echo "## exit sequence of every export: MMX registers cleared (from the compiler output)"
  for tag in cr crf cr0; do
    for lib in $LIBS; do
      echo "### $lib.$tag.s"
      "$BIN/mmx-epilogue" "$A/$lib.$tag.s"
    done
  done

  echo
  echo "## cross-check: MMX registers written by each export and the functions it calls," \
    "read from the base assembly (AT&T destination operand)"
  for lib in $LIBS; do
    echo "### $lib.base.s"
    "$BIN/mmx-writes" "$A/$lib.base.s"
  done

  echo
  echo "## diff OLD -> NEW (same flags): lines added, registers abstracted"
  for pair in cr0:cr crf0:crf; do
    for lib in $LIBS; do
      diff_new "$A/$lib.${pair%:*}.s" "$A/$lib.${pair#*:}.s"
    done
  done

  echo
  echo "## epilogues, -clear-regs-fence (last 38 lines up to ret)"
  for fn in jade_kem_mlkem_mlkem768_amd64_avx2_dec jade_kem_mlkem_mlkem768_amd64_avx2_check_pk; do
    epilogue "$A/mlkem768.crf.s" "$fn" 38
  done
}

shipped_env() {
  record_header
  record_lib formosa-libjade "$LIBJADE"
  (cd "$LIBJADE" && sha256 "${SHIPPED[@]}") | sed "s/  /  \$LIBJADE\//"
}

functions_part() {
  shipped_env > "$OUT/mmx-functions.env"
  echo "# Functions of the shipped libjade x86-64 assembly that write an MMX register" \
    "(AT&T destination %mm0-%mm7)."
  echo "# A function starts at an export or a call target; other labels belong to the" \
    "function above. Command:"
  echo "#   cd \$LIBJADE && awk -f mmx_functions.awk ${SHIPPED[*]}"
  (cd "$LIBJADE" && awk -f "$HERE/mmx_functions.awk" "${SHIPPED[@]}")
}

# pin CMD... runs CMD on core CPU if CPU is set.
pin() {
  if [[ -n ${CPU:-} ]]; then
    taskset -c "$CPU" "$@"
  else
    "$@"
  fi
}

shipped_part() {
  shipped_env > "$OUT/x87-abi-x86_64.env"
  (cd "$LIBJADE" && cc -O1 -Wall -Wextra -o "$B/x87_abi" "$HERE/x87_abi.c" "${SHIPPED[@]}")
  "$B/x87_abi"
}

native_part() {
  local env=$OUT/native-x86_64-mmx.env tag lib ren=()
  local ct=(-I"$R" -DSTACK_N=262144 -DTARGETS_H='"targets_libjade.h"')
  {
    record_header
    record_lib formosa-libjade "$LIBJADE"
    echo "equiv.c: $(sha256 "$MEASURE/equivalence/equiv.c" | cut -d' ' -f1)"
    echo "pinned: ${CPU:+taskset -c }${CPU:-no}"
  } > "$env"
  echo "## assembly (sha256, from part (a))"
  (cd "$A" && sha256 -- *.s)

  echo
  echo "## (b) x87 ABI test (FTW via FNSTENV, abridged tag via FXSAVE)"
  for tag in base cr0 cr crf; do
    echo "### $tag"
    cc -O1 "${ct[@]}" -DLIBJADE_PUBLIC -o "$B/x87-$tag" "$HERE/x87_abi_mmx.c" "$R/probe_x86_64.S" \
      "$A/mlkem768.$tag.s" "$A/mldsa65.$tag.s"
    pin "$B/x87-$tag" || true
  done

  echo
  echo "## (c) residue"
  for tag in base cr crf; do
    cc -O1 "${ct[@]}" -DBUILD_LABEL="\"formosa-libjade from source, $tag\"" \
      -o "$B/res-$tag" "$R/residue.c" "$R/probe_x86_64.S" "$A/mlkem768.$tag.s" "$A/mldsa65.$tag.s"
    pin "$B/res-$tag"
  done

  echo
  echo "## (d) output equivalence (base vs cr, crf, cr0, crf0)"
  for tag in cr crf cr0 crf0; do
    for lib in $LIBS; do
      "$BIN/rename-exports" "$A/$lib.$tag.s" "$B/$lib.$tag.ren.s" "__$tag" > /dev/null
      ren+=("$B/$lib.$tag.ren.s")
    done
  done
  cc -O1 -rdynamic "${ct[@]}" -o "$B/equiv" "$MEASURE/equivalence/equiv.c" "$R/probe_x86_64.S" \
    "$A/mlkem768.base.s" "$A/mldsa65.base.s" "${ren[@]}"
  "$B/equiv" __cr __crf __cr0 __crf0 || true
}

main() {
  local name
  case ${1:-} in
    -h | --help) usage; exit 0 ;;
  esac
  : "${LIBJADE:?set LIBJADE to the formosa-libjade checkout}"
  LIBJADE=$(cd "$LIBJADE" && pwd)
  for name in boundary old; do
    [[ -x $JBIN/jasminc-$name ]] || die "no $JBIN/jasminc-$name. Run ../compilers.sh."
  done
  build_tools

  mkdir -p "$B" "$OUT"
  static_part | tee "$OUT/mmx-asm-x86_64.txt"
  functions_part | tee "$OUT/mmx-functions.txt"
  if [[ $(uname -m) != x86_64 ]]; then
    echo "x87: the native tests need an x86-64 host. Part (a) is done."
    exit 0
  fi
  shipped_part | tee "$OUT/x87-abi-x86_64.txt"
  native_part | tee "$OUT/native-x86_64-mmx.txt"
}

main "$@"
