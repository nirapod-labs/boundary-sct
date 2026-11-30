#!/usr/bin/env bash
# Sweep of formosa-libjade 408898d7 with the checker compiler: every export
# of every x86-64 entry point, compiled with libjade's own flags, with and
# without -clear-regs-fence, checked at capacities 16 and 8; MMX mode,
# call depth, system calls and stack zeroization of each export, and on an
# x86-64 Linux host a native x87 test of the six implementations.
#
#   JASMINC=... [LIBJADE=...] [MEASURE=...] [JOBS=4] ./sweep.sh OUT
#
# JASMINC  jasminc of Jasmin 1a54c92 with patch series 1 and 2 (tree
#          3fc8c6d1): -clear-regs-fence and -check-boundary.
# LIBJADE  full checkout of formosa-libjade at 408898d7; when unset, the
#          script clones it into OUT/formosa-libjade.
# MEASURE  the lab's artifact/measure (checker/calldepth.py,
#          checker/boundary-control.jazz, x87/mmx_writes.py); default
#          ../../artifact/measure from this script.
# JOBS     jasminc runs at a time (default 4).
#
# Entry points. Tier A: the six implementations, with the commands that
# `make -C src extract-asm` runs (it writes the committed asm/), read by
# running that target with a stand-in for jasminc that only logs its
# directory, JASMINPATH and arguments; `make -C src all` is logged the same
# way and gives variant host. Tier B: every other .jazz file under src/
# (FIPS 202 test and building-block harnesses, which no build file
# compiles), with the flags and Keccak root of src/Makefile. Tier C: every
# .jazz file under proofs/ (extraction harnesses, which only jasmin2ec
# reads), with those flags and the Keccak root of proofs/Makefile.
# Control: boundary-control.jazz of the checker experiment.
#
# Variants: base (the flags alone), none16 and none8 (-check-boundary 16
# and 8), crf16 and crf8 (-clear-regs-fence -check-boundary 16 and 8),
# cr16 (-clear-regs -check-boundary 16, a control: no fence), and for
# tier A host (the flags of `make -C src all`).
#
# Writes OUT/env.txt, OUT/flags/, OUT/entries.tsv, OUT/builds/ (jasminc
# output and time of each build, runs.tsv), OUT/asm/, OUT/analysis/,
# OUT/native/ and, through summary.py, OUT/exports.tsv and OUT/summary.txt.
set -eu -o pipefail
export LC_ALL=C

COMMIT=408898d71aa5d9915cea28be67f08549aa2ea71d
URL=https://github.com/formosa-crypto/formosa-libjade.git
HERE=$(cd "$(dirname "$0")" && pwd)

sha256() { if command -v sha256sum > /dev/null; then sha256sum "$@"; else shasum -a 256 "$@"; fi; }

variant_flags() {
  case $1 in
    base | host) echo "" ;;
    none16) echo "-check-boundary 16" ;;
    none8) echo "-check-boundary 8" ;;
    crf16) echo "-clear-regs-fence -check-boundary 16" ;;
    crf8) echo "-clear-regs-fence -check-boundary 8" ;;
    cr16) echo "-clear-regs -check-boundary 16" ;;
  esac
}

# build_one ENTRY VARIANT: one jasminc run, from OUT/entries.tsv. Writes
# OUT/asm/ENTRY.VARIANT.s, its output to OUT/builds/ENTRY.VARIANT.log, its
# time to .time and a runs.tsv row to .row.
build_one() {
  local e=$1 v=$2 tier name cwd jp flags src hostflags fl asm rc sum n
  # \037 is not white space, so that empty fields survive read
  IFS=$'\037' read -r tier name cwd jp flags src hostflags \
    < <(awk -F'\t' -v e="$e" '$2 == e' "$OUT/entries.tsv" | tr '\t' '\037')
  fl=$flags
  if [ "$v" = host ]; then fl=$hostflags; fi
  asm=$OUT/asm/$e.$v.s
  rm -f "$asm"
  # bash's time prints nothing for a subshell, so no ( ... ) here; this
  # function runs in a process of its own, so the cd stays local
  cd "$cwd"
  if [ -n "$jp" ]; then set -- env JASMINPATH="$jp"; else set -- env -u JASMINPATH; fi
  rc=0
  # shellcheck disable=SC2086
  { time -p "$@" "$JASMINC" $fl $(variant_flags "$v") -o "$asm" "$src" \
      > "$OUT/builds/$e.$v.log" 2>&1; } 2> "$OUT/builds/$e.$v.time" || rc=$?
  if [ -s "$asm" ]; then
    sum=$(sha256 "$asm" | cut -d' ' -f1)
    n=$(grep -c -E '^[[:space:]]*\.glob(a)?l[[:space:]]' "$asm" || true)
  else
    sum=- n=-
  fi
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$e" "$v" "$rc" \
    "$(awk '$1 == "real" { print $2 }' "$OUT/builds/$e.$v.time")" "$sum" "$n" \
    "$(scrub "cd $cwd &&${jp:+ JASMINPATH=$jp} jasminc $fl $(variant_flags "$v") $src")" \
    > "$OUT/builds/$e.$v.row"
}

scrub() {
  local s=$1
  s=${s//"$LIBJADE"/\$LIBJADE}
  s=${s//"$MEASURE"/\$MEASURE}
  echo "$s" | tr -s ' '
}

if [ "${1:-}" = --build-one ]; then
  OUT=$2 JASMINC=$(sed -n 's/^jasminc path: //p' "$2/env.txt")
  LIBJADE=$(sed -n 's/^libjade path: //p' "$2/env.txt") MEASURE=$(sed -n 's/^measure path: //p' "$2/env.txt")
  build_one "$3" "$4"
  exit 0
fi

OUT=${1:?usage: JASMINC=... [LIBJADE=...] ./sweep.sh OUT}
mkdir -p "$OUT"
OUT=$(cd "$OUT" && pwd)
JASMINC=$(cd "$(dirname "${JASMINC:?set JASMINC}")" && pwd)/$(basename "$JASMINC")
MEASURE=$(cd "${MEASURE:-$HERE/../../artifact/measure}" && pwd)
JOBS=${JOBS:-4}
if [ -z "${LIBJADE:-}" ]; then
  LIBJADE=$OUT/formosa-libjade
  if [ ! -d "$LIBJADE/.git" ]; then
    git init -q "$LIBJADE"
    git -C "$LIBJADE" remote add origin "$URL"
    git -C "$LIBJADE" fetch -q --depth 1 origin "$COMMIT"
    git -C "$LIBJADE" checkout -q FETCH_HEAD
  fi
fi
LIBJADE=$(cd "$LIBJADE" && pwd)
[ "$(git -C "$LIBJADE" rev-parse HEAD)" = "$COMMIT" ] || { echo "LIBJADE is not at $COMMIT" >&2; exit 1; }
[ -z "$(git -C "$LIBJADE" status --porcelain)" ] || { echo "LIBJADE has local changes" >&2; exit 1; }
for f in checker/calldepth.py checker/boundary-control.jazz x87/mmx_writes.py; do
  [ -f "$MEASURE/$f" ] || { echo "no $MEASURE/$f" >&2; exit 1; }
done

rm -rf "$OUT/flags" "$OUT/builds" "$OUT/asm" "$OUT/analysis" "$OUT/native"
mkdir -p "$OUT/flags" "$OUT/builds" "$OUT/asm" "$OUT/analysis" "$OUT/native"

host_line() {
  case "$(uname -s)" in
    Darwin) echo "$(uname -srm); $(sysctl -n machdep.cpu.brand_string)" ;;
    *) echo "$(uname -srm); $(grep -m1 'model name' /proc/cpuinfo | cut -d: -f2 | sed 's/^ *//')" ;;
  esac
}

{
  echo "date: $(date -u +%FT%TZ)"
  echo "host: $(host_line)"
  echo "jasminc path: $JASMINC"
  echo "jasminc sha256: $(sha256 "$JASMINC" | cut -d' ' -f1)"
  echo "jasminc version: $("$JASMINC" -version 2>&1 | head -1)"
  echo "jasminc options: $("$JASMINC" -help 2>&1 | grep -c -E '^  -(clear-regs-fence|check-boundary) ') of -clear-regs-fence, -check-boundary"
  echo "libjade path: $LIBJADE"
  echo "libjade commit: $(git -C "$LIBJADE" rev-parse HEAD) ($(git -C "$LIBJADE" status --porcelain | wc -l | tr -d ' ') changed files)"
  echo "measure path: $MEASURE"
  echo "python3: $(python3 --version 2>&1)"
  echo "make: $(make --version | head -1)"
  echo "cc: $(cc --version 2>&1 | head -1)"
  echo "jobs: $JOBS"
  (cd "$HERE" && sha256 sweep.sh mmx_mode.py exits.py summary.py x87_all.c) | sed 's/^/script: /'
  (cd "$MEASURE" && sha256 checker/calldepth.py checker/boundary-control.jazz x87/mmx_writes.py) | sed 's/^/measure: /'
} > "$OUT/env.txt"

# --- flags from libjade's build files ------------------------------------
cat > "$OUT/flags/jasminc-log" << 'EOF'
#!/bin/sh
# Stands in for jasminc in libjade's Makefile: logs directory, JASMINPATH and arguments.
{ printf '%s\t%s' "$PWD" "${JASMINPATH-}"; for a in "$@"; do printf '\t%s' "$a"; done; printf '\n'; } >> "$JASMINC_LOG"
EOF
chmod +x "$OUT/flags/jasminc-log"
JASMINC_LOG=$OUT/flags/make-extract-asm.tsv make -s -C "$LIBJADE/src" extract-asm \
  JASMINC="$OUT/flags/jasminc-log" ASM="$OUT/flags/asm-unused" > "$OUT/flags/make-extract-asm.out" 2>&1
JASMINC_LOG=$OUT/flags/make-all.tsv make -s -C "$LIBJADE/src" all \
  JASMINC="$OUT/flags/jasminc-log" BUILD="$OUT/flags/build-unused" > "$OUT/flags/make-all.out" 2>&1
PRINT='print-%: ; @echo $*=$($*)'
make -s -C "$LIBJADE/src" --eval "$PRINT" print-ARCH print-ASM_FLAGS print-JFLAGS print-KECCAK \
  > "$OUT/flags/src-vars.txt"
make -s -C "$LIBJADE/proofs" --eval "$PRINT" print-KECCAK print-SRC > "$OUT/flags/proofs-vars.txt"
for f in make-extract-asm.tsv make-all.tsv src-vars.txt proofs-vars.txt; do
  sed -i.bak -e "s|$LIBJADE|\$LIBJADE|g" -e "s|$OUT|\$OUT|g" "$OUT/flags/$f" && rm "$OUT/flags/$f.bak"
done
var() { sed -n "s/^$2=//p" "$OUT/flags/$1"; }
ARCH=$(var src-vars.txt ARCH) ASM_FLAGS=$(var src-vars.txt ASM_FLAGS)
SRC_KECCAK=$(var src-vars.txt KECCAK) PROOFS_KECCAK=$(var proofs-vars.txt KECCAK)
XFLAGS="-arch=$ARCH $ASM_FLAGS"

# --- entry points --------------------------------------------------------
# entries.tsv: tier, entry, directory, JASMINPATH, flags, source, host flags
python3 -I - "$OUT/flags" "$LIBJADE" > "$OUT/entries.tsv" << 'EOF'
import os, sys
flags, lib = sys.argv[1], sys.argv[2]
def read(name):
    rows = {}
    for line in open(os.path.join(flags, name)):
        cwd, jp, *args = line.rstrip("\n").split("\t")
        o = args.index("-o")
        out, src = args[o + 1], args[-1]
        fl = args[:o] + args[o + 2:-1]
        entry = os.path.basename(out).split("_")[0]
        rows[src] = (entry, cwd.replace("$LIBJADE", lib), jp, " ".join(fl))
    return rows
asm, host = read("make-extract-asm.tsv"), read("make-all.tsv")
for src in sorted(asm, key=lambda s: asm[s][0]):
    entry, cwd, jp, fl = asm[src]
    hcwd, hjp, hfl = host[src][1:]
    assert (hcwd, hjp) == (cwd, jp), src
    print("\t".join(("A", entry, cwd, jp, fl, src, hfl)))
EOF
(cd "$LIBJADE" && git ls-files '*.jazz') | while read -r f; do
  case $f in
    src/*)
      rel=${f#src/}
      if awk -F'\t' -v s="$rel" '$1 == "A" && $6 == s { found = 1 } END { exit !found }' "$OUT/entries.tsv"; then continue; fi
      printf 'B\tsrc-%s\t%s\tKeccak=%s\t%s\t%s\t\n' "$(echo "${rel%.jazz}" | tr / -)" "$LIBJADE/src" \
        "$SRC_KECCAK" "$XFLAGS" "$rel" ;;
    proofs/*)
      rel=${f#proofs/}
      printf 'C\tproofs-%s\t%s\t\t%s %s\t%s\t\n' "$(echo "${rel%.jazz}" | tr / -)" "$LIBJADE/proofs" \
        "$XFLAGS" "$PROOFS_KECCAK" "$rel" ;;
    *) echo "unexpected entry point $f" >&2; exit 1 ;;
  esac
done >> "$OUT/entries.tsv"
printf 'control\tcontrol\t%s\t\t%s\tboundary-control.jazz\t\n' "$MEASURE/checker" "$XFLAGS" >> "$OUT/entries.tsv"
awk -F'\t' '{ print $1 }' "$OUT/entries.tsv" | sort | uniq -c | sed 's/^ */entries: /' >> "$OUT/env.txt"

# --- builds --------------------------------------------------------------
awk -F'\t' '{ v = "base none16 none8 crf16 crf8 cr16" ($1 == "A" ? " host" : "");
  n = split(v, a, " "); for (i = 1; i <= n; i++) print $2, a[i] }' "$OUT/entries.tsv" > "$OUT/builds/jobs.txt"
echo "sweep: $(wc -l < "$OUT/builds/jobs.txt" | tr -d ' ') builds, $JOBS at a time"
xargs -n 2 -P "$JOBS" "$HERE/sweep.sh" --build-one "$OUT" < "$OUT/builds/jobs.txt"
while read -r e v; do cat "$OUT/builds/$e.$v.row"; done < "$OUT/builds/jobs.txt" > "$OUT/builds/runs.tsv"
rm -f "$OUT"/builds/*.row
awk -F'\t' '$5 == "-" { print "no assembly: " $1 " " $2 " (exit " $3 ")" }' "$OUT/builds/runs.tsv"

# --- analyses ------------------------------------------------------------
files() { (cd "$OUT/asm" && for f in *."$1".s; do [ -s "$f" ] && echo "$f"; done) || true; }
SHIPPED=$(cd "$LIBJADE" && ls asm/*/*/*.s)
for v in base crf16; do
  (cd "$OUT/asm" && python3 -I "$MEASURE/checker/calldepth.py" $(files $v)) > "$OUT/analysis/calldepth.$v.txt"
  (cd "$OUT/asm" && python3 -I "$HERE/mmx_mode.py" $(files $v)) > "$OUT/analysis/mmx.$v.tsv"
  (cd "$OUT/asm" && python3 -I "$HERE/exits.py" $(files $v)) > "$OUT/analysis/exits.$v.tsv"
done
(cd "$OUT/asm" && python3 -I "$HERE/mmx_mode.py" --witness $(files base)) > "$OUT/analysis/witness.base.txt"
(cd "$OUT/asm" && for f in $(files base); do echo "### $f"; python3 -I "$MEASURE/x87/mmx_writes.py" "$f"; done) \
  > "$OUT/analysis/mmx_writes.base.txt"
(cd "$LIBJADE" && python3 -I "$MEASURE/checker/calldepth.py" $SHIPPED) > "$OUT/analysis/calldepth.shipped.txt"
(cd "$LIBJADE" && python3 -I "$HERE/mmx_mode.py" $SHIPPED) > "$OUT/analysis/mmx.shipped.tsv"
(cd "$LIBJADE" && python3 -I "$HERE/mmx_mode.py" --witness $SHIPPED) > "$OUT/analysis/witness.shipped.txt"
(cd "$LIBJADE" && python3 -I "$HERE/exits.py" $SHIPPED) > "$OUT/analysis/exits.shipped.tsv"
(cd "$LIBJADE" && sha256 $SHIPPED) | sed 's/^/shipped: /' >> "$OUT/env.txt"

# --- native x87 test (x86-64 Linux with AVX2) ----------------------------
if [ "$(uname -s)-$(uname -m)" = Linux-x86_64 ] && grep -q -w avx2 /proc/cpuinfo; then
  for b in shipped base crf16; do
    if [ $b = shipped ]; then
      objs=$(for s in $SHIPPED; do echo "$LIBJADE/$s"; done)
    else
      objs=$(awk -F'\t' -v b=$b -v out="$OUT" '$1 == "A" { print out "/asm/" $2 "." b ".s" }' "$OUT/entries.tsv")
    fi
    # shellcheck disable=SC2086
    cc -O1 -Wall -Wextra -I"$LIBJADE/src/include" -o "$OUT/native/x87-$b" "$HERE/x87_all.c" $objs
    "$OUT/native/x87-$b" > "$OUT/native/x87.$b.txt" || true
  done
  echo "native: $(cc --version | head -1)" >> "$OUT/env.txt"
else
  echo "native: skipped (needs x86-64 Linux with AVX2)" >> "$OUT/env.txt"
fi

python3 -I "$HERE/summary.py" "$OUT" "$LIBJADE"
