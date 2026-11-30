# shellcheck shell=bash disable=SC2034
#
# Sources and flags of each target, for checker/run.sh and cost/run.sh.

CHECKER=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)

# target NAME DIR sets ARCH, CWD, JENV (libjade's JASMINPATH), the array FL
# of jasminc options, and SRC.
target() {
  CWD=$MEASURE JENV=
  case $1 in
    mlkem768)
      ARCH=x86_64 CWD=${LIBJADE:?set LIBJADE}/src
      JENV=JASMINPATH=Keccak=fips202
      FL=(-arch=x86-64 -system linux -call-conv linux)
      SRC=mlkem/avx2/sct/768/jmlkem.jazz
      ;;
    mldsa65)
      ARCH=x86_64 CWD=${LIBJADE:?set LIBJADE}/src
      JENV=JASMINPATH=Common=mldsa/avx2/sct/common:Keccak=fips202
      FL=(-arch=x86-64 -system linux -call-conv linux)
      SRC=mldsa/avx2/sct/65/mldsa.jazz
      ;;
    secp256k1-x86_64)
      ARCH=x86_64
      FL=(-arch x86-64 -call-conv linux -system linux
          -I "ARCH=$SECP/src/jasmin/x86_64" -I "SECP=$SECP/src/jasmin"
          -stack-zero loop -stack-zero-size u64)
      SRC=$SECP/src/jasmin/secp256k1.jazz
      ;;
    secp256k1-aarch64)
      ARCH=aarch64
      FL=(-arch armv8a -system macosx
          -I "ARCH=$SECP/src/jasmin/aarch64" -I "SECP=$SECP/src/jasmin"
          -stack-zero loop -stack-zero-size u64)
      SRC=$SECP/src/jasmin/secp256k1.jazz
      ;;
    sha2-*)
      sha2_unit "${1#sha2-}" "$2"
      ;;
    control-x86_64)
      ARCH=x86_64
      FL=(-arch x86-64 -system linux -call-conv linux)
      SRC=$CHECKER/boundary-control.jazz
      ;;
    control-aarch64)
      ARCH=aarch64
      FL=(-arch armv8a -system macosx)
      SRC=$CHECKER/boundary-control.jazz
      ;;
    *)
      echo "unknown target $1" >&2
      return 1
      ;;
  esac
}

# A SHA-2 unit compiles through a wrapper source in DIR, with the flags and
# include roots of the library's Makefile.
sha2_unit() {
  local zero root
  case $1 in
    x86_64-*)  ARCH=x86_64  FL=(-arch x86-64 -system linux) ;;
    aarch64-*) ARCH=aarch64 FL=(-arch armv8a -system macosx) ;;
  esac
  case $1 in
    x86_64-shani | x86_64-avx2) zero=u256 ;;
    *)                          zero=u64 ;;
  esac
  FL+=(-stack-zero loop -stack-zero-size "$zero")
  for root in $(make -s -C "$SHA2" "print-roots-$1" | sed "s|=src|=$SHA2/src|g"); do
    FL+=("$root")
  done
  SRC=$2/sha2-$1.jazz
  printf 'namespace nirapod_sha2_jz_%s {\n  from Hash require "nirapod_sha2.jinc"\n}\n' \
    "${1//-/_}" > "$SRC"
}

# show WORD... prints the words with library paths as $SECP, $SHA2 and
# $LIBJADE, and paths inside MEASURE relative to it.
show() {
  local s="$*" m=$MEASURE/
  [[ -z ${SECP:-} ]]    || s=${s//"$SECP"/\$SECP}
  [[ -z ${SHA2:-} ]]    || s=${s//"$SHA2"/\$SHA2}
  [[ -z ${LIBJADE:-} ]] || s=${s//"$LIBJADE"/\$LIBJADE}
  echo "${s//"$m"/}"
}
