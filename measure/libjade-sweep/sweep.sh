#!/bin/bash
#
# Compiles and checks every export of every x86-64 entry point of
# formosa-libjade.

set -euo pipefail
export LC_ALL=C

HERE=$(cd "$(dirname "$0")" && pwd)
. "$HERE/../lib.sh"

COMMIT=408898d71aa5d9915cea28be67f08549aa2ea71d
URL=https://github.com/formosa-crypto/formosa-libjade.git

usage() {
  cat <<EOF
usage: JASMINC=... [LIBJADE=...] [JOBS=4] ./sweep.sh OUT

  JASMINC  jasminc of Jasmin 1a54c92 with patch series 1 and 2
  LIBJADE  checkout of formosa-libjade at 408898d7, cloned into OUT if unset
  JOBS     jasminc runs at a time (default 4)

Writes OUT/env.txt, flags/, entries.tsv, builds/, asm/, analysis/, native/,
exports.tsv and summary.txt.
EOF
}

variant_flags() {
  case $1 in
    base | host) echo "" ;;
    none16)      echo "-check-boundary 16" ;;
    none8)       echo "-check-boundary 8" ;;
    crf16)       echo "-clear-regs-fence -check-boundary 16" ;;
    crf8)        echo "-clear-regs-fence -check-boundary 8" ;;
    cr16)        echo "-clear-regs -check-boundary 16" ;;
  esac
}

scrub() {
  local s=$1
  s=${s//"$LIBJADE"/\$LIBJADE}
  s=${s//"$MEASURE"/\$MEASURE}
  echo "$s" | tr -s ' '
}

# build_one ENTRY VARIANT runs jasminc once. It writes OUT/asm/ENTRY.VARIANT.s,
# its output and time to OUT/builds, and its runs.tsv row to a .row file.
# It runs in a process of its own, from xargs.
build_one() {
  local e=$1 v=$2 tier name cwd jp flags src hostflags fl w asm sum n secs rc=0
  # \037 is not white space, so empty fields survive read.
  # shellcheck disable=SC2034
  IFS=$'\037' read -r tier name cwd jp flags src hostflags \
    < <(awk -F'\t' -v e="$e" '$2 == e' "$OUT/entries.tsv" | tr '\t' '\037')
  fl=$flags
  [[ $v != host ]] || fl=$hostflags
  asm=$OUT/asm/$e.$v.s
  rm -f "$asm"

  # The command goes into the positional parameters. bash's time prints
  # nothing for a subshell, so the cd happens here.
  if [[ -n $jp ]]; then
    set -- env JASMINPATH="$jp" "$JASMINC"
  else
    set -- env -u JASMINPATH "$JASMINC"
  fi
  for w in $fl $(variant_flags "$v"); do
    set -- "$@" "$w"
  done
  cd "$cwd"
  { time -p "$@" -o "$asm" "$src" > "$OUT/builds/$e.$v.log" 2>&1; } \
    2> "$OUT/builds/$e.$v.time" || rc=$?

  if [[ -s $asm ]]; then
    sum=$(sha256 "$asm" | cut -d' ' -f1)
    n=$(grep -c -E '^[[:space:]]*\.glob(a)?l[[:space:]]' "$asm" || true)
  else
    sum=- n=-
  fi
  secs=$(awk '$1 == "real" { print $2 }' "$OUT/builds/$e.$v.time")
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$e" "$v" "$rc" "$secs" "$sum" "$n" \
    "$(scrub "cd $cwd &&${jp:+ JASMINPATH=$jp} jasminc $fl $(variant_flags "$v") $src")" \
    > "$OUT/builds/$e.$v.row"
}

clone_libjade() {
  LIBJADE=$OUT/formosa-libjade
  [[ ! -d $LIBJADE/.git ]] || return 0
  git init -q "$LIBJADE"
  git -C "$LIBJADE" remote add origin "$URL"
  git -C "$LIBJADE" fetch -q --depth 1 origin "$COMMIT"
  git -C "$LIBJADE" checkout -q FETCH_HEAD
}

write_env() {
  local options head changed
  echo "date: $(date -u +%FT%TZ)"
  echo "host: $(host_line)"
  echo "jasminc path: $JASMINC"
  echo "jasminc sha256: $(sha256 "$JASMINC" | cut -d' ' -f1)"
  echo "jasminc version: $("$JASMINC" -version 2>&1 | head -1)"
  options=$("$JASMINC" -help 2>&1 | grep -c -E '^  -(clear-regs-fence|check-boundary) ' || true)
  echo "jasminc options: $options of -clear-regs-fence, -check-boundary"
  echo "libjade path: $LIBJADE"
  head=$(git -C "$LIBJADE" rev-parse HEAD)
  changed=$(git -C "$LIBJADE" status --porcelain | wc -l | tr -d ' ')
  echo "libjade commit: $head ($changed changed files)"
  echo "measure path: $MEASURE"
  echo "make: $(make --version | head -1)"
  echo "cc: $(cc --version 2>&1 | head -1)"
  echo "jobs: $JOBS"
  (cd "$HERE" && sha256 sweep.sh mmx_mode.c walk.c walk.h exits.c entries.c summary.c x87_all.c) |
    sed 's/^/script: /'
  (cd "$MEASURE" && sha256 checker/calldepth.c checker/boundary-control.jazz x87/mmx_writes.c \
      tools/util.c tools/util.h) |
    sed 's/^/measure: /'
}

# The jasminc commands of libjade's build files, logged by a stand-in for
# jasminc.
read_flags() {
  local f print="print-%: ; @echo \$*=\$(\$*)"
  cat > "$OUT/flags/jasminc-log" <<'EOF'
#!/bin/sh
{ printf '%s\t%s' "$PWD" "${JASMINPATH-}"; for a in "$@"; do printf '\t%s' "$a"; done; printf '\n'; } >> "$JASMINC_LOG"
EOF
  chmod +x "$OUT/flags/jasminc-log"

  JASMINC_LOG=$OUT/flags/make-extract-asm.tsv make -s -C "$LIBJADE/src" extract-asm \
    JASMINC="$OUT/flags/jasminc-log" ASM="$OUT/flags/asm-unused" > "$OUT/flags/make-extract-asm.out" 2>&1
  JASMINC_LOG=$OUT/flags/make-all.tsv make -s -C "$LIBJADE/src" all \
    JASMINC="$OUT/flags/jasminc-log" BUILD="$OUT/flags/build-unused" > "$OUT/flags/make-all.out" 2>&1
  make -s -C "$LIBJADE/src" --eval "$print" print-ARCH print-ASM_FLAGS print-JFLAGS print-KECCAK \
    > "$OUT/flags/src-vars.txt"
  make -s -C "$LIBJADE/proofs" --eval "$print" print-KECCAK print-SRC > "$OUT/flags/proofs-vars.txt"

  for f in make-extract-asm.tsv make-all.tsv src-vars.txt proofs-vars.txt; do
    sed -i.bak -e "s|$LIBJADE|\$LIBJADE|g" -e "s|$OUT|\$OUT|g" "$OUT/flags/$f"
    rm "$OUT/flags/$f.bak"
  done
}

var() {
  sed -n "s/^$2=//p" "$OUT/flags/$1"
}

# entries.tsv: tier, entry, directory, JASMINPATH, flags, source, host flags.
# Tier A holds the six implementations, as `make extract-asm` compiles them.
# Tier B holds every other .jazz file under src/, and tier C every one
# under proofs/, with the flags of each Makefile. The control program is
# boundary-control.jazz.
entries() {
  local arch asm_flags src_keccak proofs_keccak xflags tier_a f rel name
  arch=$(var src-vars.txt ARCH)
  asm_flags=$(var src-vars.txt ASM_FLAGS)
  src_keccak=$(var src-vars.txt KECCAK)
  proofs_keccak=$(var proofs-vars.txt KECCAK)
  xflags="-arch=$arch $asm_flags"
  "$BIN/sweep-entries" "$OUT/flags" "$LIBJADE" > "$OUT/entries.tsv"
  tier_a=$(awk -F'\t' '$1 == "A" { print $6 }' "$OUT/entries.tsv")

  (cd "$LIBJADE" && git ls-files '*.jazz') | while read -r f; do
    case $f in
      src/*)
        rel=${f#src/}
        if grep -qxF -- "$rel" <<< "$tier_a"; then
          continue
        fi
        name=${rel%.jazz}
        printf 'B\tsrc-%s\t%s\tKeccak=%s\t%s\t%s\t\n' \
          "${name//\//-}" "$LIBJADE/src" "$src_keccak" "$xflags" "$rel"
        ;;
      proofs/*)
        rel=${f#proofs/}
        name=${rel%.jazz}
        printf 'C\tproofs-%s\t%s\t\t%s %s\t%s\t\n' \
          "${name//\//-}" "$LIBJADE/proofs" "$xflags" "$proofs_keccak" "$rel"
        ;;
      *)
        echo "unexpected entry point $f" >&2
        exit 1
        ;;
    esac
  done >> "$OUT/entries.tsv"

  printf 'control\tcontrol\t%s\t\t%s\tboundary-control.jazz\t\n' "$MEASURE/checker" "$xflags" \
    >> "$OUT/entries.tsv"
  awk -F'\t' '{ print $1 }' "$OUT/entries.tsv" | sort | uniq -c | sed 's/^ */entries: /' >> "$OUT/env.txt"
}

# The variants are base, none16, none8, crf16, crf8 and cr16, and for tier A
# also host, with the flags of `make all`.
builds() {
  local e v
  awk -F'\t' '{
    v = "base none16 none8 crf16 crf8 cr16" ($1 == "A" ? " host" : "")
    n = split(v, a, " ")
    for (i = 1; i <= n; i++) print $2, a[i]
  }' "$OUT/entries.tsv" > "$OUT/builds/jobs.txt"
  echo "sweep: $(wc -l < "$OUT/builds/jobs.txt" | tr -d ' ') builds, $JOBS at a time"
  xargs -n 2 -P "$JOBS" "$HERE/sweep.sh" --build-one "$OUT" < "$OUT/builds/jobs.txt"

  while read -r e v; do
    cat "$OUT/builds/$e.$v.row"
  done < "$OUT/builds/jobs.txt" > "$OUT/builds/runs.tsv"
  rm -f "$OUT"/builds/*.row
  awk -F'\t' '$5 == "-" { print "no assembly: " $1 " " $2 " (exit " $3 ")" }' "$OUT/builds/runs.tsv"
}

files() {
  (cd "$OUT/asm" && for f in *."$1".s; do [[ -s $f ]] && echo "$f"; done) || true
}

# on_builds VARIANT CMD... runs CMD in OUT/asm on the assembly of VARIANT.
on_builds() {
  local v=$1 f
  shift
  for f in $(files "$v"); do
    set -- "$@" "$f"
  done
  (cd "$OUT/asm" && "$@")
}

# on_shipped CMD... runs CMD in LIBJADE on the shipped assembly.
on_shipped() {
  local s
  for s in $SHIPPED; do
    set -- "$@" "$s"
  done
  (cd "$LIBJADE" && "$@")
}

analyses() {
  local v f a=$OUT/analysis
  for v in base crf16; do
    on_builds "$v" "$BIN/calldepth" > "$a/calldepth.$v.txt"
    on_builds "$v" "$BIN/mmx-mode" > "$a/mmx.$v.tsv"
    on_builds "$v" "$BIN/sweep-exits" > "$a/exits.$v.tsv"
  done
  on_builds base "$BIN/mmx-mode" -w > "$a/witness.base.txt"
  (cd "$OUT/asm" && for f in $(files base); do echo "### $f"; "$BIN/mmx-writes" "$f"; done) \
    > "$a/mmx_writes.base.txt"

  on_shipped "$BIN/calldepth" > "$a/calldepth.shipped.txt"
  on_shipped "$BIN/mmx-mode" > "$a/mmx.shipped.tsv"
  on_shipped "$BIN/mmx-mode" -w > "$a/witness.shipped.txt"
  on_shipped "$BIN/sweep-exits" > "$a/exits.shipped.tsv"
  on_shipped sha256 | sed 's/^/shipped: /' >> "$OUT/env.txt"
}

# The six implementations on x86-64 Linux with AVX2.
native() {
  local b s objs
  if [[ "$(uname -s)-$(uname -m)" != Linux-x86_64 ]] || ! grep -q -w avx2 /proc/cpuinfo; then
    echo "native: skipped (needs x86-64 Linux with AVX2)" >> "$OUT/env.txt"
    return
  fi
  for b in shipped base crf16; do
    objs=()
    if [[ $b = shipped ]]; then
      for s in $SHIPPED; do
        objs+=("$LIBJADE/$s")
      done
    else
      while read -r s; do
        objs+=("$s")
      done < <(awk -F'\t' -v b="$b" -v out="$OUT" '$1 == "A" { print out "/asm/" $2 "." b ".s" }' \
        "$OUT/entries.tsv")
    fi
    cc -O1 -Wall -Wextra -I"$LIBJADE/src/include" -o "$OUT/native/x87-$b" "$HERE/x87_all.c" "${objs[@]}"
    "$OUT/native/x87-$b" > "$OUT/native/x87.$b.txt" || true
  done
  echo "native: $(cc --version | head -1)" >> "$OUT/env.txt"
}

main() {
  case ${1:-} in
    -h | --help)
      usage
      exit 0
      ;;
    --build-one)
      OUT=$2
      JASMINC=$(sed -n 's/^jasminc path: //p' "$2/env.txt")
      LIBJADE=$(sed -n 's/^libjade path: //p' "$2/env.txt")
      MEASURE=$(sed -n 's/^measure path: //p' "$2/env.txt")
      build_one "$3" "$4"
      exit 0
      ;;
  esac
  [[ $# -eq 1 ]] || { usage >&2; exit 1; }

  mkdir -p "$1"
  OUT=$(cd "$1" && pwd)
  JASMINC=$(cd "$(dirname "${JASMINC:?set JASMINC}")" && pwd)/$(basename "$JASMINC")
  JOBS=${JOBS:-4}
  [[ -n ${LIBJADE:-} ]] || clone_libjade
  LIBJADE=$(cd "$LIBJADE" && pwd)
  [[ $(git -C "$LIBJADE" rev-parse HEAD) = "$COMMIT" ]] || die "LIBJADE is not at $COMMIT"
  [[ -z $(git -C "$LIBJADE" status --porcelain) ]] || die "LIBJADE has local changes"
  [[ -f $MEASURE/checker/boundary-control.jazz ]] || die "no $MEASURE/checker/boundary-control.jazz"
  build_tools

  rm -rf "$OUT/flags" "$OUT/builds" "$OUT/asm" "$OUT/analysis" "$OUT/native"
  mkdir -p "$OUT/flags" "$OUT/builds" "$OUT/asm" "$OUT/analysis" "$OUT/native"
  write_env > "$OUT/env.txt"
  read_flags
  entries
  builds
  SHIPPED=$(cd "$LIBJADE" && ls asm/*/*/*.s)
  analyses
  native
  "$BIN/sweep-summary" "$OUT" "$LIBJADE"
}

main "$@"
