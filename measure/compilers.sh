#!/bin/bash
#
# Builds the five Jasmin compilers of the measurements into native/bin.

set -eu

readonly BASE_UPSTREAM=1a54c9292f4de8003a2d3c42ebf51c674ea6ecea
readonly BASE_PIN=87a265eccd7ebd7b73f954bffa482715c6c771de

usage() {
  cat <<EOF
usage: [JOBS=N] [SWITCH_UPSTREAM=...] [SWITCH_PIN=...] ./compilers.sh UPSTREAM PIN

  UPSTREAM  a clone of jasmin-lang/jasmin
  PIN       a clone of nirapod-labs/jasmin
  SWITCH_*  the opam switch to build each base in
  JOBS      parallel jobs of make (default 8)
EOF
}

# in_switch SWITCH CMD... runs CMD in the opam switch, or as it is if empty.
in_switch() {
  local switch=$1
  shift
  if [[ -n $switch ]]; then
    opam exec --switch="$switch" -- "$@"
  else
    "$@"
  fi
}

# build NAME REPO BASE SWITCH PATCH...
build() {
  local name=$1 repo=$2 base=$3 switch=$4 tree start
  shift 4
  tree=$OUT/src/$name
  if [[ ! -d $tree ]]; then
    git -C "$repo" worktree add --detach "$tree" "$base" > /dev/null
    if [[ $# -gt 0 ]]; then
      git -C "$tree" -c user.name=artifact -c user.email=artifact@localhost \
        am --quiet --committer-date-is-author-date "$@"
    fi
  fi
  echo "== $name: $(git -C "$tree" rev-parse --short=12 HEAD), tree $(git -C "$tree" rev-parse 'HEAD^{tree}')"

  start=$(date +%s)
  (cd "$tree" && in_switch "$switch" make -j"${JOBS:-8}" build) > "$OUT/build-$name.log" 2>&1
  cp "$tree/compiler/_build/install/default/bin/jasminc" "$OUT/bin/jasminc-$name"
  echo "   built in $(($(date +%s) - start)) s"
}

main() {
  case ${1:-} in
    -h | --help) usage; exit 0 ;;
  esac
  [[ $# -eq 2 ]] || { usage >&2; exit 1; }

  local upstream pin here patches s1 s1_old s2 s3
  upstream=$(cd "$1" && pwd)
  pin=$(cd "$2" && pwd)
  here=$(cd "$(dirname "$0")" && pwd)
  patches=$here/../jasmin
  OUT=$here/native
  mkdir -p "$OUT/src" "$OUT/bin"

  s1=("$patches"/1-clear-regs/*.patch)
  s1_old=("$patches"/1-clear-regs/000[1-8]-*.patch)
  s2=("$patches"/2-boundary-check/*.patch)
  s3=("$patches"/3-armv8a-vregs/*.patch)

  {
    echo "date: $(date -u +%FT%TZ)"
    echo "host: $(uname -srm)"
    build upstream "$upstream" "$BASE_UPSTREAM" "${SWITCH_UPSTREAM:-}"
    build old      "$upstream" "$BASE_UPSTREAM" "${SWITCH_UPSTREAM:-}" "${s1_old[@]}"
    build boundary "$upstream" "$BASE_UPSTREAM" "${SWITCH_UPSTREAM:-}" "${s1[@]}" "${s2[@]}"
    build pin      "$pin"      "$BASE_PIN"      "${SWITCH_PIN:-}"
    build simd     "$pin"      "$BASE_PIN"      "${SWITCH_PIN:-}" "${s3[@]}"
    echo "== sha256"
    (cd "$OUT/bin" && shasum -a 256 jasminc-*)
  } | tee "$OUT/compilers.txt"
}

main "$@"
