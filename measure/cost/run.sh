#!/bin/bash
#
# Measures the time per call and the code size that the exit protocol adds.

set -euo pipefail

cd "$(dirname "$0")"
COST=$(pwd)
. ../lib.sh
. ../checker/targets.sh

CPU=${CPU:-3}
ROUNDS=${ROUNDS:-8}
SHORT_REPS=${SHORT_REPS:-1001}
LONG_REPS=${LONG_REPS:-201}
SHORT_US=100
LONG_US=2000
MODES="none clear-regs clear-regs-fence"
JOBS=4

usage() {
  cat <<EOF
usage: SECP=... SHA2=... [LIBJADE=...] nice -n 10 ./run.sh

  SECP, SHA2  secp256k1 (820882e) and nirapod-sha2 (ebdad33) checkouts.
              SECP is optional.
  LIBJADE     formosa-libjade checkout (408898d7), needed on x86_64
  CPU         core for taskset on Linux (default 3)
  ROUNDS      rounds, each one process per library (default 8)
  SHORT_REPS  repetitions of ~100 us batches for short calls (default 1001)
  LONG_REPS   repetitions of ~2 ms batches for whole operations (default 201)
  NAME        record name (default bench-pass-ARCH)

On macOS arm64, jasminc-simd builds secp256k1, SHA-2 unit aarch64-sha2 and
the control program, and jasminc-boundary builds secp256k1 and the control
program. On Linux x86_64, jasminc-boundary builds secp256k1, SHA-2 unit
x86_64-shani, the control program and libjade ML-KEM-768 and ML-DSA-65.
Writes ../out/cost/NAME/ and NAME.env, NAME.tables.md and NAME.size.md
beside it, and the builds to ../build/cost/NAME.
EOF
}

files() {
  case $1 in
    libjade) echo mlkem768 mldsa65 ;;
    *)       echo "$1" ;;
  esac
}

target_of() {
  case $1 in
    secp) echo "secp256k1-$ARCH" ;;
    sha2) echo "sha2-$UNIT" ;;
    ctl)  echo "control-$ARCH" ;;
    *)    echo "$1" ;;
  esac
}

suffix() {
  case $1 in
    none)             echo __aa ;;
    clear-regs)       echo __cr ;;
    clear-regs-fence) echo __crf ;;
  esac
}

# jasminc_args TAG FILE MODE sets the array JA to the jasminc options of a
# build, after target. Every -clear-regs-fence build of jasminc-boundary
# also runs the checker, which leaves the assembly unchanged, so the timed
# assembly is the checked one. The control program is left out, since its
# export k must fail, and jasminc-simd has no checker.
jasminc_args() {
  JA=("${FL[@]}")
  [[ $3 = none ]] || JA+=("-$3")
  if [[ $1 = boundary && $2 != ctl && $3 = clear-regs-fence ]]; then
    JA+=(-check-boundary 16)
  fi
}

# defines LIB sets the array DEFS to the C definitions that select the
# targets of bench-pass.c.
defines() {
  case $1 in
    secp)    DEFS=(-I"$MEASURE/residue" '-DTARGETS_H="targets_secp256k1.h"') ;;
    libjade) DEFS=(-I"$MEASURE/residue" '-DTARGETS_H="targets_libjade.h"') ;;
    sha2)    DEFS=(-DBP_SHA2 "-DSHA2_UNIT=${UNIT//-/_}" '-DTARGETS_H="bench-pass-targets.h"') ;;
    ctl)     DEFS=(-DBP_CTL '-DTARGETS_H="bench-pass-targets.h"') ;;
  esac
}

# The exports that a run times, by name in the target tables.
selection() {
  case $1:$2 in
    secp:short)   echo "seckey_verify,seckey_tweak_add" ;;
    secp:long)    echo "pubkey_create,ecdsa_sign (sk)" ;;
    sha2:short)   echo "sha256 32B,sha512 32B,hmac_sha256 32B" ;;
    sha2:long)    echo "sha256 16KiB,sha512 16KiB,hmac_sha256 16KiB" ;;
    ctl:short)    echo "ctl f" ;;
    libjade:long) echo "mlkem768 enc_derand,mlkem768 dec,mldsa65 sign" ;;
  esac
}

# gen TAG FILE makes the three builds of FILE with jasminc-TAG in B/TAG.
# jasminc exits with 1 if an export fails the check.
gen() {
  local m
  target "$(target_of "$2")" "$B/$1"
  cd "$CWD"
  for m in $MODES; do
    jasminc_args "$1" "$2" "$m"
    env ${JENV:+"$JENV"} "$NATIVE/bin/jasminc-$1" "${JA[@]}" \
      -o "$B/$1/$2.$m.s" "$SRC" > "$B/$1/$2.$m.log" 2>&1
  done
}

# Every build, at most JOBS jasminc at a time, with its command in build.txt.
generate() {
  local pids=() tl tag f m p
  for tl in $BUILDS; do
    tag=${tl%:*}
    for f in $(files "${tl#*:}"); do
      mkdir -p "$B/$tag"
      target "$(target_of "$f")" "$B/$tag"
      for m in $MODES; do
        jasminc_args "$tag" "$f" "$m"
        echo "$tag/$f.$m.s: $(show ${JENV:+"$JENV"} jasminc "${JA[@]}" "$SRC")"
      done
      while [[ $(jobs -rp | wc -l) -ge $JOBS ]]; do
        sleep 1
      done
      gen "$tag" "$f" &
      pids+=($!)
    done
  done

  for p in "${pids[@]}"; do
    if ! wait "$p"; then
      grep -h '^check-boundary: .* FAIL' "$B"/*/*.log || true
      echo "jasminc failed or an export failed the boundary check."
      echo "Its output is in $(show "$B")/*/*.log"
      exit 1
    fi
  done
}

# link TAG LIB renames the exports of each build and links four binaries,
# each with the four copies in another order. It also assembles each build
# for the size table. It runs in B, so that build.txt shows short paths.
link() {
  local tag=$1 lib=$2 copies k i f m objs cmd
  copies=(none.s none.ren.s clear-regs.ren.s clear-regs-fence.ren.s)
  for f in $(files "$lib"); do
    for m in $MODES; do
      "$BIN/rename-exports" "$tag/$f.$m.s" "$tag/$f.$m.ren.s" "$(suffix "$m")"
      cc -c -o "$tag/$f.$m.o" "$tag/$f.$m.s"
    done
  done

  defines "$lib"
  for k in 0 1 2 3; do
    objs=()
    for i in 0 1 2 3; do
      for f in $(files "$lib"); do
        objs+=("$tag/$f.${copies[(i + k) % 4]}")
      done
    done
    cmd=(cc -O2 ${LDFLAGS:+"$LDFLAGS"} "${DEFS[@]}" -o "bench-$tag-$lib-L$k"
         "$COST/bench-pass.c" "$PROBE" "${objs[@]}")
    show "${cmd[@]}"
    "${cmd[@]}"
  done
}

# Section headers and global symbols of every object, for bench-pass-size.
objects() {
  local o
  for o in */*.o; do
    echo "== objdump -h $o"
    objdump -h "$o"
    echo "== nm -n $o"
    nm -n "$o"
  done
}

pinned() {
  if [[ $ARCH = x86_64 ]]; then
    taskset -c "$CPU" "$@"
  else
    "$@"
  fi
}

loadavg() {
  if [[ $ARCH = x86_64 ]]; then
    cat /proc/loadavg
  else
    sysctl -n vm.loadavg
  fi
}

# timed TAG LIB KIND ROUND runs one process. Round r runs link order
# (r - 1) mod 4, so every copy sits at every position.
timed() {
  local reps us
  case $3 in
    short) reps=$SHORT_REPS us=$SHORT_US ;;
    long)  reps=$LONG_REPS us=$LONG_US ;;
  esac
  pinned "$B/bench-$1-$2-L$((($4 - 1) % 4))" -r "$reps" -b "$us" -t "$(selection "$2" "$3")" \
    __aa __cr __crf > "$RAW/$1-$2-$3-r$4.tsv" 2>> "$RAW/calls.txt"
}

host_details() {
  if [[ $ARCH = x86_64 ]]; then
    local os tsc
    # shellcheck source=/dev/null
    os=$(. /etc/os-release && echo "$PRETTY_NAME")
    tsc=$(grep -m1 '^flags' /proc/cpuinfo | grep -o -w -e constant_tsc -e nonstop_tsc | tr '\n' ' ')
    echo "threads: $(nproc)"
    echo "memory: $(grep -m1 MemTotal /proc/meminfo)"
    echo "os: $os"
    echo "hypervisor: $(grep -m1 -o -w hypervisor /proc/cpuinfo || echo none)"
    echo "tsc: $tsc"
    echo "timing: taskset -c $CPU"
  else
    mac_lines
    echo "timing: QoS user-interactive, no pinning"
  fi
}

record_env() {
  local tl f m
  record_header
  host_details
  [[ -z $SECP ]] || record_lib secp256k1 "$SECP"
  record_lib nirapod-sha2 "$SHA2"
  [[ $ARCH != x86_64 ]] || record_lib formosa-libjade "$LIBJADE"
  echo "rounds: $ROUNDS; short: $SHORT_REPS reps x ~$SHORT_US us; long: $LONG_REPS reps x ~$LONG_US us"
  echo "load before: $LOAD0"
  echo "load after: $LOAD1"
  [[ $ARCH != aarch64 ]] || echo "memory pressure after: $(memory_pressure -Q | tail -1)"

  for tl in $BUILDS; do
    for f in $(files "${tl#*:}"); do
      target "$(target_of "$f")" "$B/${tl%:*}"
      echo "target ${tl%:*} $f: $(show ${JENV:+"$JENV"} jasminc "${FL[@]}" "$SRC")"
    done
  done
  for m in $MODES; do
    if [[ $m = none ]]; then
      echo "mode $m: "
    else
      echo "mode $m: -$m"
    fi
  done
  echo "check: -check-boundary 16 on the clear-regs-fence builds of jasminc-boundary, control program excepted"

  (cd "$B" && sha256 -- */*.s) | grep -v '\.ren\.s$' | sed 's/^/asm: /'
  (cd "$MEASURE" && sha256 cost/bench-pass.c cost/bench-pass-targets.h \
      residue/targets_secp256k1.h residue/targets_libjade.h "residue/probe_$ARCH.S") |
    sed 's/^/source: /'
}

main() {
  local r run kind tl
  case ${1:-} in
    -h | --help) usage; exit 0 ;;
  esac
  optional_secp
  SHA2=$(cd "${SHA2:?set SHA2 to the nirapod-sha2 checkout}" && pwd)

  # RUNS lists the timed runs of one round in order, as compiler:library:kind.
  case "$(uname -s) $(uname -m)" in
    "Darwin arm64")
      ARCH=aarch64 UNIT=aarch64-sha2 LDFLAGS=
      RUNS="simd:secp:short simd:secp:long simd:sha2:short simd:sha2:long
        simd:ctl:short boundary:secp:short boundary:secp:long boundary:ctl:short"
      ;;
    "Linux x86_64")
      ARCH=x86_64 UNIT=x86_64-shani LDFLAGS=-rdynamic
      LIBJADE=$(cd "${LIBJADE:?set LIBJADE to the formosa-libjade checkout}" && pwd)
      RUNS="boundary:ctl:short boundary:secp:short boundary:sha2:short
        boundary:secp:long boundary:sha2:long boundary:libjade:long"
      ;;
    *)
      die "supports macOS arm64 and Linux x86_64, not $(uname -sm)"
      ;;
  esac
  if [[ -z $SECP ]]; then
    RUNS=$(for r in $RUNS; do [[ $r = *:secp:* ]] || echo "$r"; done)
  fi

  NAME=${NAME:-bench-pass-$ARCH}
  case $NAME in
    */* | .*) die "NAME must be a plain file name" ;;
  esac
  B=$MEASURE/build/cost/$NAME
  OUT=$MEASURE/out/cost
  RAW=$OUT/$NAME
  PROBE=$MEASURE/residue/probe_$ARCH.S

  # The compiler:library pairs of RUNS, each once.
  BUILDS=
  for r in $RUNS; do
    case " $BUILDS " in
      *" ${r%:*} "*) ;;
      *) BUILDS="$BUILDS ${r%:*}" ;;
    esac
  done

  build_tools
  rm -rf "../build/cost/${NAME:?}" "../out/cost/${NAME:?}"
  mkdir -p "$B" "$RAW"
  LOAD0=$(loadavg)
  {
    echo "# generation"
    generate
    echo "# link"
    cd "$B"
    for tl in $BUILDS; do
      link "${tl%:*}" "${tl#*:}"
    done
    objects > "$RAW/objects.txt"
    sha256 -- */*.s | grep -v '\.ren\.s$'
    echo "# boundary check of the measured builds"
    grep '^check-boundary:' -- */*.clear-regs-fence.log || true
  } 2>&1 | tee "$RAW/build.txt"

  for ((r = 1; r <= ROUNDS; r++)); do
    echo "round $r start $(date -u +%T) loadavg $(loadavg)" >> "$RAW/load.txt"
    for run in $RUNS; do
      kind=${run##*:} tl=${run%:*}
      timed "${tl%:*}" "${tl#*:}" "$kind" "$r"
    done
  done
  echo "end $(date -u +%T) loadavg $(loadavg)" >> "$RAW/load.txt"
  LOAD1=$(loadavg)

  "$BIN/bench-pass-summarize" "$RAW" > "$OUT/$NAME.tables.md"
  gzip -9f "$RAW"/*.tsv
  "$BIN/bench-pass-size" "$ARCH" "$RAW/objects.txt" > "$OUT/$NAME.size.md"
  record_env > "$OUT/$NAME.env"
  echo "records in $(show "$OUT")/$NAME*"
}

main "$@"
