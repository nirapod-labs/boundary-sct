# Equivalence of clearing builds

This experiment backs "Residue and outputs", §7.2, and the ARMv8-A
listing of Figure 4. Builds made with `-clear-regs` or `-clear-regs-fence`
leave no residue and give the outputs of a build without either option, on
both machines.

## Running

```sh
SECP=... SHA2=... ./run.sh               # every part for this host
SECP=... SHA2=... ./run.sh native simd   # or some of native, simd, regress
```

macOS on arm64 runs all three parts and Linux on x86-64 only `native`.
`SEED` and `ITERS` set random inputs, `CPU` pins harnesses with `taskset`
on Linux, and `MC` names `llvm-mc` for `regress`. On an Apple M4, `native`
and `simd` take a few minutes together. `SECP` is optional. Without it,
`native` and `simd` say that the secp256k1 builds are skipped, run on the
SHA-2 units alone and leave out the exit sequence of Figure 4.

## Method

Both sides of a comparison come from one compiler, so a difference can come
only from the option. `jasminc-boundary` builds secp256k1 and the host's
SHA-2 units, except the two ARMv8-A units that use NEON or the SHA-2
extension, and `jasminc-simd` builds secp256k1 and all three ARMv8-A units.

`../residue/residue.c` runs on every build with its controls, and each row
of a clearing build must read 0. `equiv.c` compares output buffers of each
clearing build with those of `none`, a build without either option, on the
residue targets with secrets A and B. On ARMv8-A, `equiv-rand.c` does so
for every export on `ITERS` inputs from splitmix64(`SEED`), edge cases
first, and compares inputs too. Both count the return register apart,
since only some exports return a value, and a copy of `none` with two
exports swapped must differ.

With series 3, `vstate.c` reads vector registers at the return: v0 to v7
and v16 to v31 must be 0 on all 128 bits and v8 to v15 must hold the
caller's values. `regress.sh` compiles Jasmin's own examples and tests of
each patched tree in four modes and assembles each result with `llvm-mc`.

## Records

[`native-aarch64.txt`](../../results/equivalence/native-aarch64.txt) shows
no residue in 14 rows per clearing mode, and equal outputs in 56
comparisons of `equiv.c` and in 7,600 random secp256k1 and 8,000 SHA-2
comparisons, while each swapped copy differs.
[`exit-sequence-aarch64.txt`](../../results/equivalence/exit-sequence-aarch64.txt)
holds the ARMv8-A listing of Figure 4, cut from that run's secp256k1
assembly.

[`native-aarch64-simd.txt`](../../results/equivalence/native-aarch64-simd.txt)
shows no residue in 28 rows per clearing mode, `vstate` passing all six
clearing builds and failing the three without clearing, and equal outputs
in 112 comparisons of `equiv.c` and 31,600 random ones.

Built without an option, secp256k1 from `jasminc-boundary` and the SHA-2
units from `jasminc-simd` have the sha256 of the `jasminc-upstream` and
`jasminc-pin` builds in [`results/residue/`](../../results/residue/).

[`regress-boundary.txt`](../../results/equivalence/regress-boundary.txt)
and [`regress-simd.txt`](../../results/equivalence/regress-simd.txt) count
no failure in any mode.

[`native-x86_64.txt`](../../results/equivalence/native-x86_64.txt) shows
no residue with clearing and equal outputs in 72 comparisons, which with
the 40 of `../x87/` make the 112 of §7. It predates `run.sh`, but its six
clearing builds have the sha256 of the `cr16` and `crf16` builds in
[`results/checker/`](../../results/checker/).

Compare a rerun with `diff -r ../out/equivalence ../../results/equivalence`.
Counts, verdicts and sha256 should match.
