# Source-level SCT

This check backs "Source-level SCT" in §7.1: at the source, every export
of the measured libraries passes Jasmin's SCT checker. All six parameter
sets of libjade and the six SHA-2 units type-check as whole files. Each
of the 19 secp256k1 exports type-checks on its own slice, on both
architectures, and its whole file does not. This is evidence about the
source. No proof carries the typing through `jasminc`, so it does not
establish SCT of the assembly.

Two runs make this up. `run.sh`, of 2026-11-27, typed ML-KEM-768,
ML-DSA-65, the three x86-64 SHA-2 units, the portable ARMv8-A unit and
secp256k1. `extra.sh`, of 2026-11-28, typed what that run left out: the
two vectorized ARMv8-A SHA-2 units (`aarch64-scalar`, with NEON, and
`aarch64-sha2`, with the SHA-2 instructions), which Table 1 measures and
Table 4 times, and ML-KEM-512 and 1024 and ML-DSA-44 and 87 of the
libjade sweep. It also records controls on public code.

## Running

```sh
SECP=... SHA2=... LIBJADE=... ./run.sh OUT
```

`run.sh` needs the tree that `../compilers.sh` builds for
`jasminc-boundary`, whose `jasmin-ct` it runs, and the SHA-2 sources that
`../checker/run.sh` writes to `../build/checker`, so run that script
first. `run.sh` stops and says so if `jasmin-ct` or those sources are
missing. `SECP` is optional. Without it, `run.sh` says that the secp256k1
targets are skipped and types the others. The recorded run took about
half a minute on an Apple M4.

## Method

`jasmin-ct --sct` types a program for selective speculative load
hardening, with mispredicted conditional branches. `run.sh` runs it once
per target on the whole file, with the include paths of the checker
experiment, for the eight targets of
[`../checker/targets.sh`](../checker/targets.sh). A whole-file run types
every function of a file. secp256k1 also holds functions that no export
reaches and that carry no protection, `_sc_wnaf` on x86-64 and `_sc_inv`
on ARMv8-A, so its whole-file run fails. `run.sh` therefore types each of
its 19 exports with `--slice`, on both architectures.

## Records

[`results/sct-check/`](../../results/sct-check/) holds the run of
2026-11-27 on the M4. `env.txt` gives the sha256 of `jasmin-ct`, the
commits and the command of each target. `verdicts.txt` has one line per
run, and each run has its log. From `results/sct-check`:

```sh
grep -c 'whole-file PASS' verdicts.txt                 # 6
grep 'whole-file FAIL' verdicts.txt                    # both secp256k1 files
grep -c '^secp256k1-x86_64 jz_.* PASS' verdicts.txt    # 19
grep -c '^secp256k1-aarch64 jz_.* PASS' verdicts.txt   # 19
grep -c ' FAIL$' verdicts.txt                          # 0
```

A whole-file log lists the type of every function, and `typed=` in
`verdicts.txt` counts them. Both failing logs give the source line in
`scalar.jinc` that stops the whole-file run.

This `run.sh` runs the commands of that run with this artifact's layout,
`SECP` made optional and checks for `jasmin-ct` and the SHA-2 sources
added. It was not run again after those changes.
[`run.recorded.sh`](run.recorded.sh) is the script as it ran, for the
layout the run was made in: its file time is three seconds before that of
the record's `env.txt`, and the record holds no sha256 of it. In the
records,
`$SECP`, `$SHA2` and `$LIBJADE` stand for the checkouts, `$MEASURE` for
this `measure` folder and `$LAB` for a folder above the artifact that the
run started in.

## The other units, and controls

```sh
CT=... CT_PIN=... SHA2=... LIBJADE=... ./extra.sh OUT
```

`CT` is a `jasmin-ct` of the tree of `jasminc-boundary` and `CT_PIN` one
of the tree of `jasminc-pin`, which `../compilers.sh` builds beside each
`jasminc` (`native/src/boundary/compiler/jasmin-ct` and
`native/src/pin/compiler/jasmin-ct`). The two vectorized ARMv8-A units
need `CT_PIN`: upstream Jasmin at `1a54c9292` has no ARMv8-A vector
instruction, so its `jasmin-ct` stops at the first one, as `jasminc` does,
and the record keeps both failures (`typing error: unknown primitive:
"VADD_4u32"` and `"VSRI_4u32"`). `jasmin-ct` of `87a265ecc` is the
checker of the compiler that builds these units for Table 1. Table 4
times them from `jasminc-simd`, that tree with patch series 3, whose
`jasmin-ct` was not run.

[`controls/`](controls/) holds four programs that need no library.
`neg-branch.jazz` branches on a secret and `neg-address.jazz` loads from
an address that depends on one, and `jasmin-ct` must reject both with and
without `--sct`. `neg-spectre.jazz` passes a bounds check and uses the
loaded value as the address of a second load, with no protection: it is
constant-time, so `jasmin-ct` accepts it, and `--sct` must reject it.
`pos-spectre.jazz` adds `#update_msf` and `#protect`, and both must accept
it. `extra.sh` counts a rejection only if the exit status is 1 and the
message names the planted line.

[`results/sct-check/v3d/`](../../results/sct-check/v3d/) holds two runs of
2026-11-28. `zen4/` ran on the Zen 4 machine with `jasmin-ct` built on
Linux from series 1 and 2 (tree `10b45256`) and from `87a265ecc`, and
`m4/` on the M4 with the `jasmin-ct` that `../../check.sh` built from
series 1 and 2, without `CT_PIN`. Each `env.txt` gives the sha256 of the
checkers, their trees and every command. From `results/sct-check/v3d`:

```sh
grep -c ' OK$' zen4/verdicts.txt m4/verdicts.txt          # 32 and 16 controls
grep -c 'MISMATCH' zen4/verdicts.txt m4/verdicts.txt      # 0 and 0
grep 'pin whole-file' zen4/verdicts.txt                   # three ARMv8-A units PASS
grep 'exports-typed' zen4/verdicts.txt                    # 42 of 42 in each
grep -E '^ml(kem|dsa)' zen4/verdicts.txt m4/verdicts.txt  # four parameter sets PASS
```

A control named `neg` has status 1 on every line that expects `reject`,
and `neg-spectre` has status 0 without `--sct`. The M4 run agrees with the
Zen 4 run on every line they share.

Limits: no run used `CT_PIN` on the M4. secp256k1 was not typed again, and
its earlier controls, a slice that names no function and two files of its
own repository, were run by hand and left no log.
