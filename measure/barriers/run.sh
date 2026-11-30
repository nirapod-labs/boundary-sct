#!/bin/bash
#
# Times six exit barriers in place of `dsb sy; isb` on an Apple M4.

set -euo pipefail

HERE=$(cd "$(dirname "$0")" && pwd)
LAB=$(cd "$HERE/../.." && pwd)
export NATIVE=${NATIVE:-$LAB/measure/native}
. "$HERE/../lib.sh"
. "$HERE/../checker/targets.sh"

ROUNDS=${ROUNDS:-18}
REPS=${REPS:-1001}
LOAD_MAX=${LOAD_MAX:-3}
LOAD_WAIT=${LOAD_WAIT:-300}
GATE_GHZ=${GATE_GHZ:-3.5}
GATE_WAIT=${GATE_WAIT:-120}
GATE_BUDGET=${GATE_BUDGET:-1500}
NAME=${NAME:-barriers-aarch64}
PATCH=${PATCH:-$HERE/bench-barriers-v2.patch}
US=100

TAG=boundary
JASMINC=$NATIVE/bin/jasminc-$TAG
RECORD=$LAB/results/cost/repeat-aarch64/bench-pass-aarch64.env
BENCH_PASS_SHA=f6d3bba3eb6223449d4461de52afaa2ffa883b8eff78f26887e4af018852a1c4
MODES="none clear-regs clear-regs-fence"
# source:suffix in link order 0. The first copy keeps its C names.
COPIES="none:base none:__aa clear-regs:__cr clear-regs-fence:__crf sb:__sb nsh:__nsh ish:__ish isb:__isb dsb:__dsb"
SUFFIXES=(__aa __cr __crf __sb __nsh __ish __isb __dsb)
NCOPIES=9

usage() {
  cat <<EOF
usage: [SECP=...] [BUILD_ONLY=1] [NAME=...] ./run.sh

  SECP         secp256k1 checkout at 820882e, optional
  NATIVE       folder with bin/jasminc-boundary and src/boundary (../native)
  ROUNDS       rounds, each one process per library (18)
  REPS         repetitions of ~100 us batches per export (1001)
  LOAD_MAX     wait before the first round until the 1-minute load is below
               this (3), for at most LOAD_WAIT seconds (300)
  GATE_GHZ     wait before each process until clockprobe finds a
               performance core at this clock (3.5), for at most GATE_WAIT
               seconds per process (120) and GATE_BUDGET per run (1500)
  PATCH        patch of bench-pass.c (bench-barriers-v2.patch)
  NAME         record name (barriers-aarch64)
  BUILD_ONLY   stop after the checks
EOF
}

target_of() {
  case $1 in
    secp) echo secp256k1-aarch64 ;;
    ctl)  echo control-aarch64 ;;
  esac
}

# barrier_args LIB MODE sets the array JA to the jasminc options of a build,
# after target.
barrier_args() {
  JA=("${FL[@]}")
  [[ $2 = none ]] || JA+=("-$2")
  [[ $1 != secp || $2 != clear-regs-fence ]] || JA+=(-check-boundary 16)
}

exits_name() {
  case $1 in
    clear-regs)       echo cr ;;
    clear-regs-fence) echo crf ;;
    *)                echo "$1" ;;
  esac
}

# defines LIB sets the array DEFS to the C definitions of its targets.
defines() {
  case $1 in
    secp) DEFS=(-I"$MEASURE/residue" '-DTARGETS_H="targets_secp256k1.h"') ;;
    ctl)  DEFS=(-I"$MEASURE/cost" -DBP_CTL '-DTARGETS_H="bench-pass-targets.h"') ;;
  esac
}

selection() {
  case $1 in
    secp) echo "seckey_verify,seckey_tweak_add" ;;
    ctl)  echo "ctl f" ;;
  esac
}

# shorten WORD... prints the words with checkout and folder paths
# shortened. Each prefix goes through a variable, since bash 3.2 splits
# ${s//"$x/"/} at the quoted slash.
shorten() {
  local s="$*" pre
  s=${s//"$SECP"/\$SECP}
  s=${s//"$MEASURE"/\$MEASURE}
  s=${s//"$NATIVE"/\$NATIVE}
  pre=$B/
  s=${s//"$pre"/}
  pre=$HERE/
  s=${s//"$pre"/}
  pre=$LAB/
  s=${s//"$pre"/LAB/}
  echo "$s"
}

load1() {
  sysctl -n vm.loadavg | awk '{print $2}'
}

# "cpu0:E cpu1:E ... cpu9:P" from the device tree.
cpu_clusters() {
  ioreg -p IODeviceTree -n cpus -r -l -d 2 | awk -F'"' '
    /"cluster-type"/ { t = $4 }
    /"name" = <"cpu[0-9]/ { n = $4 }
    n != "" && t != "" { m[n] = t; n = ""; t = "" }
    END {
      for (i = 0; i < 64; i++)
        if (("cpu" i) in m)
          printf "%scpu%d:%s", (i ? " " : ""), i, m["cpu" i]
      print ""
    }'
}

power() {
  pmset -g batt | head -1 | sed -e "s/^Now drawing from //" -e "s/'//g"
}

# gate ROUND LIB probes the clock every 10 s until 6 of clockprobe's 8
# samples end on a performance core at GATE_GHZ or more, or the waits of
# this process or of the run run out. The process runs either way, and the
# tables show the last probe printed.
gate() {
  local w=0 pr good
  while :; do
    pr=$(./clockprobe 8)
    echo "probe round $1 $2: $pr"
    good=$(echo "$pr" | tr ' ' '\n' |
      awk -F: -v ne="$NE" -v g="$GATE_GHZ" '$1 >= ne && $2 >= g' | wc -l)
    if [[ $good -ge 6 ]]; then
      echo "gate round $1 $2: passed after $w s"
      return
    fi
    if [[ $w -ge $GATE_WAIT || $budget -lt 10 ]]; then
      echo "gate round $1 $2: NOT MET after $w s ($budget s of the budget left), running anyway"
      return
    fi
    sleep 10
    w=$((w + 10)) budget=$((budget - 10))
  done
}

generate() {
  local lib m
  for lib in $LIBS; do
    target "$(target_of "$lib")" "$B/$TAG"
    for m in $MODES; do
      barrier_args "$lib" "$m"
      echo "$TAG/$lib.$m.s: $(shorten jasminc "${JA[@]}" "$SRC")"
      "$JASMINC" "${JA[@]}" -o "$TAG/$lib.$m.s" "$SRC" > "$TAG/$lib.$m.log" 2>&1
    done
  done
  if [[ -n $SECP ]]; then
    echo "# boundary check of secp's -clear-regs-fence build"
    grep '^check-boundary:' "$TAG/secp.clear-regs-fence.log"
  fi
}

# The six builds must have the sha256 of the cost records.
check_sums() {
  local lib m f h want
  echo "# sha256 against $(shorten "$RECORD")"
  for lib in $LIBS; do
    for m in $MODES; do
      f=$TAG/$lib.$m.s
      h=$(sha256 "$f" | cut -d' ' -f1)
      want=$(awk -v f="$f" '$1 == "asm:" && $3 == f {print $2}' "$RECORD")
      if [[ $h != "$want" ]]; then
        echo "MISMATCH $f: $h, record ${want:-none}"
        exit 1
      fi
      echo "$h  $f  equal to the record"
    done
  done
}

variants() {
  local lib m
  echo "# variants of the -clear-regs-fence builds"
  for lib in $LIBS; do
    "$BIN/barriers-variants" "$TAG/$lib.clear-regs.s" "$TAG/$lib.clear-regs-fence.s" "$TAG"
    diff "$TAG/$lib.clear-regs.s" "$TAG/$lib.clear-regs-fence.s" > "$TAG/$lib.clear-regs.s.diff" || true
  done
  sha256 "$TAG"/*.s | grep -v '\.ren\.s$'

  # One export per variant: _f of the control program, its second hunk,
  # and _jz_seckey_verify of secp256k1, the last hunk.
  for m in clear-regs sb nsh ish isb dsb; do
    echo "== diff -U3 $TAG/ctl.clear-regs-fence.s $TAG/ctl.$m.s, export _f"
    { diff -U3 "$TAG/ctl.clear-regs-fence.s" "$TAG/ctl.$m.s" || true; } | awk '/^@@/ {n++} n == 2'
    [[ -n $SECP ]] || continue
    echo "== diff -U3 $TAG/secp.clear-regs-fence.s $TAG/secp.$m.s, export _jz_seckey_verify"
    { diff -U3 "$TAG/secp.clear-regs-fence.s" "$TAG/secp.$m.s" || true; } | awk '/^@@/ {n++} n == 19'
  done > "$RAW/exit-diffs.txt"
}

exit_sequences() {
  local lib m n
  echo "# exit sequences in the assembled objects (objdump -d)"
  for lib in $LIBS; do
    n=$(grep -c '^[[:space:]]*\.glob' "$TAG/$lib.none.s")
    for m in none clear-regs clear-regs-fence sb nsh ish isb dsb; do
      cc -c -o "$TAG/$lib.$m.o" "$TAG/$lib.$m.s"
      objdump -d "$TAG/$lib.$m.o" | "$BIN/barriers-exits" "$(exits_name "$m")" "$n" | sed "s/^/$lib /"
    done
  done
}

# bench-barriers.c is the measured cost/bench-pass.c with PATCH. That
# version lacks the calibration guard of today's file, so the guard comes
# out first.
bench_source() {
  echo "# bench-barriers.c: cost/bench-pass.c with $(basename "$PATCH")"
  cp "$MEASURE/cost/bench-pass.c" bench-pass-measured.c
  patch -s -R bench-pass-measured.c "$MEASURE/cost/bench-pass-guard.patch"
  if [[ $(sha256 bench-pass-measured.c | cut -d' ' -f1) != "$BENCH_PASS_SHA" ]]; then
    echo "cost/bench-pass.c differs from the measured version"
    exit 1
  fi
  cp bench-pass-measured.c bench-barriers.c
  patch -s bench-barriers.c "$PATCH"
  { diff -u bench-pass-measured.c bench-barriers.c || true; } | tail -n +3
  cc -O2 -o clockprobe "$HERE/clockprobe.c"
  echo "# CPU clusters (ioreg -p IODeviceTree -n cpus): $(cpu_clusters)"
}

link() {
  local probe=$MEASURE/residue/probe_aarch64.S lib c src suf k files rot cmd
  echo "# renaming and link"
  for lib in $LIBS; do
    files=()
    for c in $COPIES; do
      src=${c%%:*} suf=${c#*:}
      if [[ $suf = base ]]; then
        files+=("$TAG/$lib.$src.s")
      else
        "$BIN/rename-exports" "$TAG/$lib.$src.s" "$TAG/$lib.$src.ren.s" "$suf"
        files+=("$TAG/$lib.$src.ren.s")
      fi
    done
    defines "$lib"
    for ((k = 0; k < NCOPIES; k++)); do
      rot=("${files[@]:k}" "${files[@]:0:k}")
      cmd=(cc -O2 "${DEFS[@]}" -o "bench-$lib-L$k" bench-barriers.c "$probe" "${rot[@]}")
      shorten "${cmd[@]}"
      "${cmd[@]}"
    done
    cmd=(cc -O2 "${DEFS[@]}" -o "check-$lib" "$HERE/check-outputs.c" "$probe" "${files[@]}")
    shorten "${cmd[@]}"
    "${cmd[@]}"
  done
}

compiler_line() {
  local src=$NATIVE/src/$TAG
  echo "$(git -C "$src" rev-parse HEAD), tree $(git -C "$src" rev-parse 'HEAD^{tree}')"
}

build() {
  echo "# compilers and checkouts"
  echo "jasminc-$TAG: $(sha256 "$JASMINC" | cut -d' ' -f1), $(compiler_line)"
  [[ -z $SECP ]] || record_lib secp256k1 "$SECP"
  echo "# generation"
  generate
  check_sums
  variants
  exit_sequences
  bench_source
  link
}

checks() {
  local lib
  echo "# outputs of every copy against the build without clearing"
  for lib in $LIBS; do
    echo "== check-$lib ${SUFFIXES[*]}"
    "./check-$lib" "${SUFFIXES[@]}"
  done
}

wait_load() {
  local waited=0
  echo "uptime before timing: $(uptime)"
  while [[ $(echo "$(load1) >= $LOAD_MAX" | bc) = 1 && $waited -lt $LOAD_WAIT ]]; do
    echo "wait $(date -u +%T) loadavg $(sysctl -n vm.loadavg)"
    sleep 30
    waited=$((waited + 30))
  done
  echo "start $(date -u +%T) loadavg $(sysctl -n vm.loadavg) after waiting $waited s, power $(power)"
}

# One process per library and round, nothing else of ours running.
timing() {
  local r k lib wake0
  budget=$GATE_BUDGET
  wake0=$(sysctl -n kern.waketime)
  for ((r = 1; r <= ROUNDS; r++)); do
    k=$(((r - 1) % NCOPIES))
    echo "round $r start $(date -u +%T) order $k loadavg $(sysctl -n vm.loadavg) power $(power)" >> "$RAW/load.txt"
    for lib in $TIMED; do
      gate "$r" "$lib" >> "$RAW/load.txt"
      "./bench-$lib-L$k" -r "$REPS" -b "$US" -t "$(selection "$lib")" "${SUFFIXES[@]}" \
        > "$RAW/$TAG-$lib-short-r$r.tsv" 2>> "$RAW/calls.txt"
      # A system sleep inside a batch enters its time.
      if [[ $(sysctl -n kern.waketime) != "$wake0" ]]; then
        echo "SLEPT: the system slept during round $r ($lib), last wake $(sysctl -n kern.waketime)" |
          tee -a "$RAW/load.txt"
        exit 1
      fi
    done
  done
  echo "end $(date -u +%T) loadavg $(sysctl -n vm.loadavg)" >> "$RAW/load.txt"
}

record_env() {
  local lib m at_once waited missed
  record_header
  mac_lines
  echo "FEAT_SB: $(sysctl -n hw.optional.arm.FEAT_SB)"
  echo "timing: QoS user-interactive (set by bench-barriers), no pinning"
  echo "cpu clusters: $(cpu_clusters)"
  echo "jasminc-$TAG commit: $(compiler_line)"
  [[ -z $SECP ]] || record_lib secp256k1 "$SECP"
  echo "rounds: $ROUNDS ($NCOPIES link orders); reps: $REPS x ~$US us batches; warm-up 20 batches per copy"
  echo "gate: >= 6 of 8 clockprobe samples on CPU >= $NE at >= $GATE_GHZ GHz; at most $GATE_WAIT s per process, $GATE_BUDGET s per run"
  at_once=$(grep -c 'passed after 0 s' "$RAW/load.txt" || true)
  waited=$(grep 'passed after' "$RAW/load.txt" | grep -vc 'after 0 s' || true)
  missed=$(grep -c 'NOT MET' "$RAW/load.txt" || true)
  echo "gates: $at_once passed at once, $waited after a wait, $missed not met"
  echo "copies: $COPIES"
  echo "load before: $LOAD0"
  echo "load after: $LOAD1"
  echo "memory pressure after: $(memory_pressure -Q | tail -1)"

  for lib in $LIBS; do
    target "$(target_of "$lib")" "$B/$TAG"
    echo "target $TAG $lib: $(shorten jasminc "${FL[@]}" "$SRC")"
  done
  for m in $MODES; do
    if [[ $m = none ]]; then
      echo "mode $m: "
    else
      echo "mode $m: -$m"
    fi
  done
  [[ -z $SECP ]] || echo "check: -check-boundary 16 on secp's clear-regs-fence build"

  (cd "$B" && sha256 "$TAG"/*.s) | grep -v '\.ren\.s$' | sed 's/^/asm: /'
  (cd "$MEASURE" && sha256 cost/bench-pass.c cost/bench-pass-guard.patch cost/bench-pass-targets.h \
      residue/targets_secp256k1.h residue/probe_aarch64.S checker/boundary-control.jazz \
      tools/rename.c tools/util.c tools/util.h) |
    sed "s/^/source: \$MEASURE\//"
  (cd "$HERE" && sha256 run.sh variants.c exits.c check-outputs.c summarize.c rounds.c rounds.h \
      clockprobe.c bench-barriers.patch bench-barriers-v2.patch) |
    sed 's/^/source: /'
  echo "patch: $(basename "$PATCH")"
  (cd "$B" && sha256 bench-barriers.c) | sed 's/^/source: /'
}

main() {
  case ${1:-} in
    -h | --help) usage; exit 0 ;;
  esac
  [[ $# -eq 0 ]] || { usage >&2; exit 1; }
  optional_secp
  # CPUs 0 to NE - 1 form the efficiency cluster.
  NE=$(sysctl -n hw.perflevel1.logicalcpu)
  case $NAME in
    */* | .*) die "NAME must be a plain file name" ;;
  esac
  [[ $(uname -sm) = "Darwin arm64" ]] || die "needs macOS on arm64"

  B=$MEASURE/build/barriers/$NAME
  OUT=$MEASURE/out/barriers
  RAW=$OUT/$NAME
  LIBS="ctl secp" TIMED="secp ctl"
  [[ -n $SECP ]] || LIBS=ctl TIMED=ctl

  build_tools
  rm -rf "${B:?}" "${RAW:?}"
  mkdir -p "$B/$TAG" "$RAW"
  cd "$B"
  build 2>&1 | tee "$RAW/build.txt"
  checks 2>&1 | tee "$RAW/checks.txt"
  [[ -z ${BUILD_ONLY:-} ]] || exit 0

  wait_load >> "$RAW/load.txt"
  LOAD0=$(sysctl -n vm.loadavg)
  timing
  LOAD1=$(sysctl -n vm.loadavg)

  "$BIN/barriers-summarize" "$RAW" "$NCOPIES" "$NE" > "$OUT/$NAME.tables.md"
  gzip -9f "$RAW"/*.tsv
  record_env > "$OUT/$NAME.env"
  echo "records in $(shorten "$OUT")/$NAME*"
}

main "$@"
