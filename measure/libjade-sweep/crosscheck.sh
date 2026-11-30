#!/bin/bash
#
# Cross-checks the sweep's methods on the eight exports that the paper
# measured.

set -euo pipefail
export LC_ALL=C

HERE=$(cd "$(dirname "$0")" && pwd)
. "$HERE/../lib.sh"

FLAGS=(-arch=x86-64 -system linux -call-conv linux)
FILES=(mlkem768.base.s mldsa65.base.s mlkem768.crf.s mldsa65.crf.s)

usage() {
  cat <<EOF
usage: JASMINC=... LIBJADE=... [RESULTS=...] ./crosscheck.sh OUT [SWEEP_OUT]

Builds libjade ML-KEM-768 and ML-DSA-65 as ../x87/run.sh does into OUT
and compares their sha256, MMX analyses and exits with the records under
RESULTS (../../results). With SWEEP_OUT, the output folder of sweep.sh,
it also compares the sweep's checker verdicts with the checker record.
EOF
}

compile() {
  local b opts
  for b in base crf; do
    opts=("${FLAGS[@]}")
    [[ $b = base ]] || opts+=(-clear-regs-fence)
    (
      cd "$LIBJADE/src"
      JASMINPATH=Keccak=fips202 \
        "$JASMINC" "${opts[@]}" -o "$OUT/mlkem768.$b.s" mlkem/avx2/sct/768/jmlkem.jazz
      JASMINPATH=Common=mldsa/avx2/sct/common:Keccak=fips202 \
        "$JASMINC" "${opts[@]}" -o "$OUT/mldsa65.$b.s" mldsa/avx2/sct/65/mldsa.jazz
    )
  done
}

main() {
  case ${1:-} in
    -h | --help) usage; exit 0 ;;
  esac
  [[ $# -eq 1 || $# -eq 2 ]] || { usage >&2; exit 1; }

  local sweep=${2:-}
  RESULTS=$(cd "${RESULTS:-$HERE/../../results}" && pwd)
  LIBJADE=$(cd "${LIBJADE:?set LIBJADE}" && pwd)
  mkdir -p "$1"
  OUT=$(cd "$1" && pwd)
  build_tools

  echo "# cross-check on the eight measured exports"
  echo "jasminc: $(sha256 "${JASMINC:?set JASMINC}" | cut -d' ' -f1)"
  echo "libjade: $(git -C "$LIBJADE" rev-parse HEAD)"
  compile

  echo
  echo "## sha256: this run, then the record"
  (cd "$OUT" && sha256 "${FILES[@]}")
  grep -E '^[0-9a-f]{64}  (mlkem768|mldsa65)\.(base|crf)\.s$' "$RESULTS/x87/mmx-asm-x86_64.txt" |
    sort -u |
    sed 's/^/record: /'

  echo
  echo "## mmx-mode"
  (cd "$OUT" && "$BIN/mmx-mode" "${FILES[@]}") | cut -f1-7,10-11

  echo
  echo "## mmx-mode -w, base: path to a ret in x87 mode"
  (cd "$OUT" && "$BIN/mmx-mode" -w mlkem768.base.s mldsa65.base.s) |
    awk '/^# / { show = ($0 ~ /in x87$/) } show'

  echo
  echo "## sweep-exits"
  (cd "$OUT" && "$BIN/sweep-exits" "${FILES[@]}")

  echo
  echo "## written MMX registers: mmx-mode on base against the record of mmx-writes"
  (cd "$OUT" && "$BIN/mmx-mode" mlkem768.base.s mldsa65.base.s) |
    "$BIN/crosscheck-writes" "$RESULTS/x87/mmx-asm-x86_64.txt"

  if [[ -n $sweep ]]; then
    echo
    echo "## checker: the sweep against RESULTS/checker/boundary-check.txt (verdict and depth)"
    "$BIN/crosscheck-verdicts" "$sweep" "$RESULTS/checker/boundary-check.txt"
  fi
}

main "$@"
