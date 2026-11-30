# shellcheck shell=bash disable=SC2034
#
# Helpers for the scripts of measure/, which source this file.

MEASURE=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
NATIVE=${NATIVE:-$MEASURE/native}
BIN=$MEASURE/build/bin

die() {
  echo "${0##*/}: $*" >&2
  exit 1
}

sha256() {
  if command -v sha256sum > /dev/null; then
    sha256sum "$@"
  else
    shasum -a 256 "$@"
  fi
}

host_line() {
  case $(uname -s) in
    Darwin) echo "$(uname -srm); $(sysctl -n machdep.cpu.brand_string)" ;;
    *)      echo "$(uname -srm); $(grep -m1 'model name' /proc/cpuinfo | cut -d: -f2 | sed 's/^ *//')" ;;
  esac
}

# The first lines of every .env record. A run without a Jasmin compiler says
# so in place of the jasminc lines.
record_header() {
  echo "date: $(date -u +%FT%TZ)"
  echo "host: $(host_line)"
  echo "cc: $(cc --version | head -1)"
  if compgen -G "$NATIVE/bin/jasminc-*" > /dev/null; then
    (cd "$NATIVE/bin" && sha256 jasminc-*) | sed 's/^/jasminc: /'
  else
    echo "jasminc: none in native/bin, no Jasmin compiler used"
  fi
}

# The core, memory, OS and power lines of a Mac's records.
mac_lines() {
  local ncpu p e battery lowpower
  ncpu=$(sysctl -n hw.ncpu)
  p=$(sysctl -n hw.perflevel0.physicalcpu)
  e=$(sysctl -n hw.perflevel1.physicalcpu)
  echo "cores: $ncpu ($p P + $e E)"
  echo "memory: $(sysctl -n hw.memsize) bytes"
  echo "os: $(sw_vers -productName) $(sw_vers -productVersion) ($(sw_vers -buildVersion))"
  battery=$(pmset -g batt | head -1 | sed "s/^Now drawing from //")
  lowpower=$(pmset -g | grep -w lowpowermode | tr -s ' ' | sed 's/^ //')
  echo "power: $battery, $lowpower"
}

# record_lib NAME DIR
record_lib() {
  local head changed
  head=$(git -C "$2" rev-parse HEAD)
  changed=$(git -C "$2" status --porcelain | wc -l | tr -d ' ')
  echo "$1: $head ($changed changed files)"
}

# secp256k1 is not public, so a run without SECP skips its targets.
optional_secp() {
  if [[ -n ${SECP:-} && -d $SECP ]]; then
    SECP=$(cd "$SECP" && pwd)
  else
    echo "SECP is unset or names no directory: secp256k1 targets skipped" >&2
    SECP=
  fi
}

build_tools() {
  make -s -C "$MEASURE" tools
}
