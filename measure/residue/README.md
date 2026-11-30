# Residue at the return of an export

This experiment backs §3.1 and Table 1. Compiled Jasmin exports return
with secret-dependent values in caller-saved registers. All four libraries
leave residue after every measured export but one, secp256k1 `keypair_sec`
on x86-64, and builds with `-stack-zero` leave none on the stack.

## Running

```sh
SHA2=... SECP=... ./run.sh               # ARMv8-A
SHA2=... SECP=... LIBJADE=... ./run.sh   # x86-64
SECP=... ./run.sh -v secp256k1           # one library, every residue word
SHA2=... SECP=... ./run.sh -s            # with floating-point status words
```

`run.sh` needs `jasminc-pin` and `jasminc-upstream` from
`../compilers.sh`. On x86-64 the probe needs AVX-512F and the SHA-2 units
AVX2 and SHA-NI. A run takes under a minute on an Apple M4.

## Method

[`probe_aarch64.S`](probe_aarch64.S) and
[`probe_x86_64.S`](probe_x86_64.S) fill registers and the `STACK_N` bytes
below the stack pointer with a pattern, call the export and dump machine
state before any other instruction runs: x0 to x30, sp, NZCV, FPSR, v0 to
v31 and the stack on ARMv8-A, or 16 general registers, flags, MXCSR, zmm0
to zmm31, mm0 to mm7, the x87 tag word and the stack on x86-64. Vector
registers are dumped in full. `STACK_N` is 32 KiB, or 256 KiB for libjade.

The residue counts cover general registers, flags, vector registers,
MMX registers and the stack. They leave out FPSR on ARMv8-A, and MXCSR
and the x87 control and status words on x86-64, which the probe sets to
fixed values before the call. `run.sh -s` prints these words for the
three runs of each target, and
[`compare-fp-status.c`](compare-fp-status.c) compares them. The probe
does not dump the direction flag.

[`residue.c`](residue.c) calls each export with secret A, secret B and A
again, all other inputs equal, and compares 8-byte words. secp256k1
`ecdsa_sign` has two rows, each with its own pair: `(sk)` varies the
secret key with public nonce data, and `(nd)` varies the nonce data with
a fixed key. A word is
residue when runs A and B differ while both runs with A agree. Words where
the runs with A differ count as `nondet`, and residue that also occurs in
an output buffer counts as `output-matches`, since it may be public.

Two controls run first in every binary. `ctl_leak` must show exactly its
planted words: x9, the upper half of v5 and one stack word on ARMv8-A, or
r10, zmm5, mm3, one stack word and an x87 unit in MMX mode on x86-64.
`ctl_clean` must show nothing.

Each `targets_*.h` names the exports of one library and their secrets.
SHA-2 runs in each unit of the host, where `raw` rows call a Jasmin export
and `api` rows its C wrapper, which clears registers after the call.
secp256k1 runs its 9 exports that take a secret in three builds: `noz`
from `jasminc-upstream` without stack zeroization, `z` with the
`STACKZERO` flags of its Makefile, and `prod`, its committed assembly.
libjade runs as shipped.

## Records

[`results/residue/`](../../results/residue/) holds a `.txt` and a `.env`
per architecture and library. Each `.env` lists host, compilers, library
revision, `jasminc` commands and assembly sha256. x86-64 SHA-2 and
secp256k1 were compiled on the ARMv8-A host, so their `.env` files name
the compiler by commit, without hashes or commands, and list assembly
sha256. On 2026-11-28 the commands below, run on the M4 with
`jasminc-upstream` (`137e6def`) and `jasminc-pin` (`dc7e6430`), gave
exactly these sha256:

```sh
J="-arch x86-64 -call-conv linux -system linux -I ARCH=$SECP/src/jasmin/x86_64 -I SECP=$SECP/src/jasmin"
jasminc-upstream $J -o secp.noz.s $SECP/src/jasmin/secp256k1.jazz                  # a13ac590
jasminc-upstream $J -stack-zero loop -o secp.z.s $SECP/src/jasmin/secp256k1.jazz   # 7575db2c
make -C $SHA2 asm ARCH=x86_64 BUILD=$PWD/sha2 JASMINC=jasminc-pin
```

`secp.z.s` takes `-stack-zero loop` alone, the `STACKZERO_x86_64` of the
library's Makefile. With `-stack-zero-size u64` added the sha256 is
another (`6704fd5c`). `secp.prod.s` is the committed
`gen/x86_64/secp256k1.s` (`5d56672d`). `make` runs, from `$SHA2`:

```sh
jasminc-pin -arch x86-64 -system linux -stack-zero loop -stack-zero-size u64 -I Hash=src -I HashWord=src/x86_64 -I Sha256Kernel=src -I Sha512Kernel=src -I Sha256KernelX=src -I Sha512KernelX=src -o BUILD/asm/linux/x86_64-portable.s BUILD/units/x86_64-portable.jazz   # 6183f945
jasminc-pin -arch x86-64 -system linux -stack-zero loop -stack-zero-size u256 -I Hash=src -I HashWord=src/x86_64 -I Sha256Kernel=src/x86_64/shani -I Sha512Kernel=src/x86_64/avx2 -I Sha256KernelX=src/x86_64/shani -I Sha512KernelX=src -o BUILD/asm/linux/x86_64-shani.s BUILD/units/x86_64-shani.jazz   # 38063e9d
jasminc-pin -arch x86-64 -system linux -stack-zero loop -stack-zero-size u256 -I Hash=src -I HashWord=src/x86_64 -I Sha256Kernel=src/x86_64/avx2 -I Sha512Kernel=src/x86_64/avx2 -I Sha256KernelX=src/x86_64/avx2 -I Sha512KernelX=src/x86_64/avx2 -o BUILD/asm/linux/x86_64-avx2.s BUILD/units/x86_64-avx2.jazz   # 42317f2f
```

Table 1 takes the largest counts of `prod` or the shipped build, per
library and architecture. Every `api` row is clean, only `noz` leaves
stack words, 130 to 142 after signing, and `x87tag ff` after each libjade
export is the defect of [`../x87/`](../x87/).

[`fp-status.txt`](../../results/residue/fp-status.txt) holds the
comparison of the floating-point status words, from runs of 2026-11-28
whose raw output is in
[`fp-status/`](../../results/residue/fp-status/): the M4 run is `run.sh
-s`, and the Zen 4 run links this `residue.c` with the assembly files of
the published records, by sha256. Without their `fpstatus` lines these
outputs equal the published `.txt` files, except that the four `api` rows
of each x86-64 SHA-2 unit touch 8 more bytes of stack. FPSR is 0 after
all 54 target rows on the M4. On the Zen 4, MXCSR is `1f80`, the control
word `037f` and the status word 0 after all 59 target rows, in all three
runs, so none of them depends on a secret here. The tag word is `ff`
after the five libjade exports, the MMX mode of [`../x87/`](../x87/), in
all three runs. From `results/residue/fp-status`:

```sh
make -s -C ../../../measure tools
../../../measure/build/bin/compare-fp-status aarch64-sha2.txt aarch64-secp256k1.txt \
  x86_64-sha2.txt x86_64-secp256k1.txt x86_64-libjade.txt | diff - ../fp-status.txt
```

Compare a rerun with `diff -r ../out/residue ../../results/residue`,
which also lists the two files and the folder of this comparison. On
ARMv8-A only dates differ. On x86-64 the `.txt` files and assembly sha256
should match.
