#!/bin/bash
#
# Compiles and assembles the examples and tests of a Jasmin tree in four modes.

set -eu

MC=${MC:-llvm-mc}
MODES=("" "-clear-regs" "-clear-regs-fence" "-stack-zero=loop -clear-regs-fence")

usage() {
  cat <<EOF
usage: [MC=llvm-mc] ./regress.sh TREE JASMINC

Files under an x86-64 or common folder are compiled for x86-64, those under
an armv8a folder for ARMv8-A, all with -system linux. llvm-mc assembles them
for x86_64-linux-gnu, and for aarch64-linux-gnu with NEON and the SHA-2 and
SHA-3 extensions, which the vector tests use. Prints, per architecture and
mode, "ARCH [MODE]: N files, N ok, N fail", after a FAIL line with the first
messages of each failing file.
EOF
}

files_of() {
  case $1 in
    x86-64) find examples tests/success \( -path '*x86-64*' -o -path '*common*' \) -name '*.jazz' ;;
    armv8a) find examples tests/success -path '*armv8a*' -name '*.jazz' ;;
  esac | sort
}

# run ARCH MC_ARG...
run() {
  local arch=$1 mode files f n ok fail
  shift
  files=$(files_of "$arch")
  n=$(echo "$files" | grep -c . || true)
  for mode in "${MODES[@]}"; do
    ok=0 fail=0
    for f in $files; do
      # A mode is zero, one or two options.
      # shellcheck disable=SC2086
      if "$JC" -arch "$arch" -system linux $mode -o "$T/out.s" "$f" > "$T/log" 2>&1 &&
        "$MC" "$@" -filetype=obj -o "$T/out.o" "$T/out.s" > "$T/log" 2>&1; then
        ok=$((ok + 1))
      else
        fail=$((fail + 1))
        echo "  FAIL $arch [$mode] $f: $(head -3 "$T/log" | tr '\n' ' ')"
      fi
    done
    echo "$arch [${mode:-no option}]: $n files, $ok ok, $fail fail"
  done
}

main() {
  case ${1:-} in
    -h | --help) usage; exit 0 ;;
  esac
  [[ $# -eq 2 ]] || { usage >&2; exit 1; }

  JC=$(cd "$(dirname "$2")" && pwd)/$(basename "$2")
  T=$(mktemp -d)
  trap 'rm -rf "${T:?}"' EXIT
  cd "$1/compiler"

  run x86-64 -triple=x86_64-linux-gnu
  run armv8a -triple=aarch64-linux-gnu -mattr=+neon,+sha2,+sha3
}

main "$@"
