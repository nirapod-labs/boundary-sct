# Measurements

One folder per experiment, each with its scripts and a README on the claim
it backs and its records in [`../results/`](../results/).

- [`residue/`](residue/) measures secret-dependent state that an export
  leaves at its `ret` (§3.1, Table 1).
- [`x87/`](x87/) shows libjade returning in MMX mode and clearing restoring
  x87 mode (§3.3, §7).
- [`equivalence/`](equivalence/) finds no residue and unchanged outputs in
  clearing builds (§7.2, Figure 4).
- [`checker/`](checker/) runs `-check-boundary` on 214 export builds and
  counts call depth a second way (§7.1).
- [`libjade-sweep/`](libjade-sweep/) extends the x87 and checker results
  to all 24 exports of libjade (§3.3, §7.1, §7.2).
- [`sct-check/`](sct-check/) types the measured libraries with Jasmin's
  SCT checker at the source, secp256k1 one export at a time, and records
  negative controls (§7.1).
- [`cost/`](cost/) measures time per call and code size (§7.3, Table 4,
  Appendix C).
- [`barriers/`](barriers/) times other exit barriers on the M4 (§7.3,
  Appendix C).
- [`tail-call/`](tail-call/) holds a C wrapper that Clang compiles to a
  tail call (§8).

## Libraries

```sh
git clone https://github.com/formosa-crypto/formosa-libjade.git
git -C formosa-libjade checkout 408898d71aa5d9915cea28be67f08549aa2ea71d
git clone https://github.com/nirapod-labs/nirapod-sha2.git
git -C nirapod-sha2 checkout ebdad3324a595585b19a7d2d6e955b7728b8da8c
export LIBJADE=$PWD/formosa-libjade SHA2=$PWD/nirapod-sha2 SECP=/path/to/secp256k1
```

`LIBJADE` gives ML-KEM-768 and ML-DSA-65 for AVX2, and `residue/` runs its
committed assembly:

```text
e32d77581d73ab6498c26ab2024f0c52f41be508f75a4d422c3c83bc4cf8b31c  asm/mlkem/avx2/mlkem768_avx2_sct.s
b047ac0c49b398f41c8588ea3c115de389dd846625f743b6fbfe4669a15f3c4f  asm/mldsa/avx2/mldsa65_avx2_sct.s
```

`SHA2` gives SHA-2 and HMAC units for x86-64 and ARMv8-A. `SECP` is a
secp256k1 library in Jasmin at `820882eb542fe610b49863f63e31a16da69c0552`,
measured from `src/jasmin/secp256k1.jazz` and from its committed
`gen/aarch64/secp256k1.macho.s` and `gen/x86_64/secp256k1.s`. It is not
public, so its rows check against the recorded sha256 but do not rebuild.
Without `SECP`, the scripts of `checker/`, `cost/`, `equivalence/`,
`sct-check/` and `barriers/` say in one line that the secp256k1 targets
are skipped and run the others. `residue/` takes the libraries to run as
arguments.

## Compilers

```sh
git clone https://github.com/jasmin-lang/jasmin.git
git clone https://github.com/nirapod-labs/jasmin.git jasmin-pin
./compilers.sh jasmin jasmin-pin
```

`compilers.sh` builds each compiler in a worktree under `native/src`, with
patches from [`../jasmin/`](../jasmin/), copies it to `native/bin` and
lists commits, trees, build times and sha256 in `native/compilers.txt`.
Each base needs Rocq 9.0.1 and its other opam dependencies, in the switch
that `SWITCH_UPSTREAM` or `SWITCH_PIN` may name. `JOBS` sets the number of
make jobs (default 8). On an Apple M4 the five builds take about 33
minutes.

Assembly sha256 in the records reproduce with compilers built with OCaml
5.3.0, as on the M4. A `jasminc` built from the same tree with OCaml 4.14.2 on
Linux allocates some registers differently: on the Zen 4 machine it gave
other sha256 and residue words, with equal counts, verdicts and call
depths. [`../results/checker/zen4-linux/`](../results/checker/README.md)
holds the checker run of that compiler: 42 of its 60 assembly files
differ from those of the M4 build of the same tree. The two builds differ
in OCaml version and in host, and no record separates the two causes. The
OCaml version is the likely one. Published x86-64 cost runs and
`libjade-sweep/` used assembly of the Linux kind. The x86-64 assembly of
`residue/`, `equivalence/`, `x87/` and `checker/` has the sha256 of M4
builds.

- `jasminc-upstream`, upstream Jasmin at `1a54c9292`, compiles secp256k1
  for `residue/`.
- `jasminc-pin`, nirapod-labs/jasmin at `87a265ecc` and the Jasmin pin of
  the SHA-2 library, compiles SHA-2 for `residue/`.
- `jasminc-old` holds patches 0001 to 0008 of series 1, without MMX
  clearing, and serves `x87/`.
- `jasminc-boundary` holds series 1 and 2 and serves `equivalence/`,
  `x87/`, `checker/` and `cost/`. Published x86-64 records of
  `equivalence/` name a compiler of series 1 up to patch 0008 instead,
  and those of `cost/` one of series 1 and series 2 up to patch 0008,
  both built on Linux.
- `jasminc-simd` holds series 3 on `87a265ecc` and serves `equivalence/`
  and `cost/` on ARMv8-A.

Every `.env` record that the scripts write lists the sha256 of all five.
Some records name a commit of the patch series instead, which
[`../jasmin/README.md`](../jasmin/README.md#commits-named-in-records) maps
to its patch.

Records in [`../results/`](../results/) list a `jasminc-boundary` built
from series 2 up to patch 0008, with sha256 `cf20b624`. Patch 0009 changes
only the checker: a `jasminc-boundary` with it has another sha256 and
compiles every target of `checker/` to the same assembly
([`../results/checker/dsb-isb/`](../results/checker/dsb-isb/)).

## Running

Set the library variables that an experiment's README names and start
`./run.sh` in its folder. It picks its targets from the host, macOS on
arm64 or Linux on x86-64, and writes records to `out/<experiment>/` and
scratch files to `build/<experiment>/` in this folder. Run `cost/` and
`barriers/` on an idle machine that stays awake. `libjade-sweep/` and
`sct-check/` take their output folder as an argument, and `tail-call/`
gives its two commands in its README. The scripts were rewritten after the
recorded runs, with the same commands. Where a record pins the script that
ran, a `.recorded.sh` beside it is that script (`sct-check/`,
`libjade-sweep/`). Each barrier record holds its own as `run.sh.used`.

The tools that read assembly and turn raw rounds into tables are small C
programs in the folders that use them. `make tools` here builds them into
`build/bin`, and every script does so first. They need a C11 compiler,
`make` and `gzip`, and no library beyond libc. The records name the Python
tools that the runs used.

`diff -r out/residue ../results/residue`, and so on, compares a rerun with
its record. Dates, times and host lines differ, but counts and verdicts
should not, nor assembly sha256 with compilers built as above.

## Machines

ARMv8-A records come from an Apple M4, and x86-64 records from an AMD
Ryzen 7 7700X (Zen 4) under WSL2. On x86-64 the residue probe needs
AVX-512F, and the SHA-2 units need AVX2 and SHA-NI.
