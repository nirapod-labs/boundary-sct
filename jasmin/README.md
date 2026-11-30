# Jasmin patches

Three patch series for the Jasmin compiler. Series 1 adds the clearing pass
of §5.1 and its proof. Series 2 adds the boundary checker of §5.3 and two
facts of §5.2 that Jasmin's end-to-end theorem lacks, a zeroized stack
window and return-address integrity. Series 3 brings series 1 to an ARMv8-A
model with vector registers.

## Applying

Series 1 and 2 apply, in that order, to upstream Jasmin:

```sh
git clone https://github.com/jasmin-lang/jasmin.git && cd jasmin
git checkout -b boundary 1a54c9292f4de8003a2d3c42ebf51c674ea6ecea
git am /path/to/artifact/jasmin/1-clear-regs/*.patch
git am /path/to/artifact/jasmin/2-boundary-check/*.patch
git rev-parse 'HEAD^{tree}'     # 05378c160295c82011f142bbaef0920f9d02fab1
```

Series 1 alone gives tree `6096f537fdccbc4898c2a38f26ec6dc0a7c49b3d`.

Series 3 applies to a commit of the `integration` branch of
[nirapod-labs/jasmin](https://github.com/nirapod-labs/jasmin), whose ARMv8-A
model has vector registers. That commit is upstream `af6e17f9ad34` plus
topic branches not yet merged upstream, among them `feature/armv8a-simd`.
Some of these branches hold commits by other Jasmin developers.

```sh
git clone https://github.com/nirapod-labs/jasmin.git jasmin-simd && cd jasmin-simd
git checkout -b vregs 87a265eccd7ebd7b73f954bffa482715c6c771de
git am /path/to/artifact/jasmin/3-armv8a-vregs/*.patch
git rev-parse 'HEAD^{tree}'     # 0a7ebd9603d66a17ef634d0b0ccad31345cc22e8
```

Patches 0001 to 0008 of series 3 equal those of series 1 up to context.
Series 3 has neither MMX clearing nor the checker.

## Options

`-clear-regs` ends every export, after stack zeroization, with straight-line
code that zeroes each caller-saved register holding no result and fixes the
flags. On x86-64 it emits `xor` for general registers, `vpxor` for YMM
registers, which needs AVX2, and `cmp r, r`. If an export or its callees may write MMX
registers, it clears those too and runs `emms`. Under the Windows calling
convention it keeps RDI, RSI and XMM6 to XMM15. On ARMv8-A it emits
`mov xN, #0` for x0 to x17 and `cmp`, and series 3 adds `movi vN.2d, #0`
for v0 to v7 and v16 to v31. ARM Cortex-M and RISC-V reject the option.
`-clear-regs-fence` adds a final `lfence` on x86-64, or `dsb sy; isb` on
ARMv8-A. `-pclearregs` and `-until_clearregs` print and stop after the
pass.

`-check-boundary <cap>` runs `check_export`, extracted from Rocq, on every
export of the generated assembly with call-depth bound `cap`, on x86-64 and
ARMv8-A. An export must end with the fence of `-clear-regs-fence`. That
fence is `lfence` on x86-64. On ARMv8-A it is `isb` right after `dsb sy`,
which patch 0009 of series 2 requires. Patch 0010 also requires on ARMv8-A
that every other `isb` of an export, and of each function that it
reaches, comes right after `dsb sy`. The option prints
`check-boundary: <export> PASS|FAIL (depth d, cap c)` and exits with
status 1 if an export fails. It leaves the assembly unchanged. An
unverified diagnostic in `checkBoundary.ml` names the first failing check.

Series 1 also adds the x86 instruction `EMMS`, a no-op in the model.

## Lemmas

Files are in `proofs/compiler/` unless their path says otherwise.

- `it_compile_prog_to_asm_ideal_regsP` in `it_compiler_proof.v`, from
  series 1, is Theorem 3. Besides `full_post`, at the return of a compiled
  export every cleared register is 0 and every flag has its fixed value.
  Its linear-level parts are `iclear_registers_lprogP` and
  `clear_registers_exportcall_cleared_all` in `clear_registers_proof.v`.
- `it_compile_prog_to_asm_zero_windowP` in `it_compiler_proof.v`, from
  series 2. With stack zeroization, the window below the entry stack
  pointer reads 0 at the return.
- `it_compile_prog_to_asm_ra` in `it_compiler_proof.v`, from series 2.
  Every return in an export's assembly run reads the word its call wrote.
  It builds on `linear_exportcall_ra` in `it_linearization_proof.v` and
  `proofs/lang/linear_ra.v`, on `ra_passes.v`, `proofs/arch/asm_ra.v` and
  `proofs/arch/asm_gen_proof.v`. `ra_x86.v` and `ra_armv8a.v` prove its
  hypotheses on appended code.
- `x86_lfence_is_fence_at` and `armv8a_isb_is_fence_at`, with their
  converses, in `x86_boundary_check.v` and `armv8a_boundary_check.v`. Only
  `LFENCE`, or `ISB` on ARMv8-A, passes the checker's fence test.
- `armv8a_last_fence_dsb_isb`, `armv8a_last_fence_bare_isb`,
  `armv8a_last_fence_inv` and `armv8a_check_export_dsb_isb` in
  `armv8a_boundary_check.v`, from series 2. On ARMv8-A, the checker's test
  on the end of an export's body accepts `DSB SY` then `ISB` and no other
  ending. So it rejects an export whose final `ISB` does not follow
  `DSB SY`. By `x86_last_fence` in `x86_boundary_check.v`, the test on
  x86-64 asks only for a final `LFENCE`.
- `check_export_before_fence` in `boundary_check.v`, from series 2. The
  checker applies its test on the instructions before a fence at every
  fence of an export and of each function that it reaches. On ARMv8-A,
  `armv8a_check_export_isb_paired` and `armv8a_check_export_isb_after_dsb`
  in `armv8a_boundary_check.v` follow from it. In an accepted export and in
  each function that it reaches, every `ISB` comes right after `DSB SY`.

`check_export` is in `boundary_check.v`, and
[`../rocq/Checker.v`](../rocq/Checker.v) proves it sound, which is Theorem 4.
`it_compile_prog_to_asmP` and the other upstream lemmas keep their
statements and follow from the new ones.

## Building and axioms

[`../check.sh`](../check.sh) builds series 1 and 2 and checks the axioms
of the first three lemmas and of the lemmas on the fence test. Each of the
first three uses the 27 axioms of upstream `it_compile_prog_to_asmP`.
They are Rocq's primitive 63-bit integers with their specifications,
`proof_irrelevance`, `eq_rect_eq` and Jasmin's three axioms on label
encoding. Lemmas on the fence test use at most four of these 27, and
`x86_last_fence` adds the two parameters with which Jasmin describes the
AES instructions of x86-64.
[`../results/jasmin-build/`](../results/jasmin-build/) records builds of
series 1, of series 1 and 2 up to patch 0008, and of series 3. Each has
`Print Assumptions` for its lemmas.

## Commits named in records

Records name ten commits of these series, and
`../rocq/verification/env.txt` names one more. A commit ID depends on dates
and on the committer, so two ways of making one tree give two IDs. The tree
identifies the code. `git am` of the patches gives the trees below, and
`git rev-parse 'HEAD^{tree}'` after each patch prints them.

`4f01a6b1fe39` in `../rocq/verification/env.txt` has tree `05378c160295`,
series 1 and 2. `git am` made it on the build host.

The ten commits of the records come from earlier versions of the patches.
Their comments and the changelog entries under `changes/01-feature/` differ
from those of the patches. Their code does not. With comments removed,
every `.v`, `.ml` and `.mli` file that differs has the same sequence of
tokens in both trees. Each entry below gives the commit's tree and then the
tree of the same patches as shipped.

- `29333f98be41`, compiler `old` of
  `../results/jasmin-build/compilers-aarch64.txt`, has tree
  `6134991e2ff1`. Series 1 up to patch 0008 gives `af41ec4f6dd1`.
- `ccea46362036` and `742b5eaf57a4` have tree `3fc8c6d1e73b`. Series 1 and
  series 2 up to patch 0008 give `1506e62f68ee`. The first is `boundary` of
  that file and of the `.env` files of `barriers/`,
  `equivalence/regress-boundary.env` and `sct-check/env.txt`. The second is
  in `jasmin-build/series-1-2-build.txt`. `jasminc-boundary` with sha256
  `cf20b624` comes from `ccea46362036`.
- `230f2c261e88`, `simd` of that file, of `equivalence/regress-simd.env`
  and of `jasmin-build/series-3-build.txt`, has tree `bdd54ba817c3`. Series
  3 on `87a265ecc` gives `0a7ebd9603d6`. `jasminc-simd` with sha256
  `88812316` comes from it.
- `8a946d3e0101` in `../results/sct-check/v3d/zen4/env.txt` and
  `cefdc5f7b2d3` in `../results/sct-check/v3d/m4/env.txt` have tree
  `10b45256bc5e`. Series 1 and series 2 up to patch 0009 give
  `b013080525b7`. `git am` made both commits, one on each host.
- `f699a24c0`, in `equivalence/native-x86_64.env`, has tree
  `29809dfea64f`. Series 1 up to patch 0008 gives `af41ec4f6dd1`. This
  compiler has no MMX clearing and no checker.
- `770dacd2f`, `check` in `cost/bench-pass-aarch64*/build.txt` with sha256
  `ee7dc22f`, has tree `972d881246ff`. Series 1 and series 2 up to patch
  0002 give `9af0520c85aa`.
- `b3b90d417`, in `cost/bench-pass-x86_64*` with sha256 `0f78a6c5`, has
  tree `9193d7f9fe24`. Series 1 and series 2 up to patch 0008 give
  `1506e62f68ee`. The 15 assembly files of each of these two cost runs
  have the sha256 that a compiler built on the same host from tree
  `3fc8c6d1e73b` gives, as
  [`../results/checker/zen4-linux/`](../results/checker/zen4-linux/)
  records.

`86b0464f7`, `simd` in `cost/bench-pass-aarch64*/build.txt`, is patch 0009
of series 3 on `0e77edc87`, whose sources equal `87a265ecc` outside a
committed build folder, `compiler/_build-test`. That commit is in no
repository that the artifact names, so we did not compare its tree
again. Its compiler has the sha256 of `jasminc-simd`, `88812316`.

Patch 0010 of series 2 changes the checker alone. Two records come from a
compiler with it, `../rocq/verification/` and
[`../results/checker/isb-paired/`](../results/checker/isb-paired/). The
second names tree `4f1373178c9c`, the earlier version of series 1 and 2,
whose code equals that of tree `05378c160295`.
