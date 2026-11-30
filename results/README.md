# Records

One folder per experiment of [`../measure/`](../measure/), whose READMEs
explain each record and the claim it backs. [`jasmin-build/`](jasmin-build/)
holds builds of the patch series with the axioms of their lemmas, and the
compiler list that `../measure/compilers.sh` wrote.

Most files are raw output of a `run.sh`, and `.env` files give host,
compilers, library revisions, flags and the sha256 of every input. Build
trees, assembly, object files and binaries are not shipped, only their
sha256, except for the two short assembly files of `tail-call/`.

The records name the Python tools of their time. The C tools in
`../measure/` give the same tables and numbers. Their output equals the
records byte for byte for the tables of `cost/` and `barriers/` and for
most analysis files. The other files differ only in lines that name a
tool, or in how they write a list of MMX registers. No input of
`libjade-sweep/analysis/reject-paths.txt` is shipped, so `reject-paths`
was compared with the old tool on other assembly.

Build records in
`jasmin-build/` say in their first lines how they were collected.

Paths private to the machines are replaced by placeholders, and no number,
count, checksum or verdict changed. `$SECP`, `$SHA2` and `$LIBJADE` stand
for checkouts of the libraries at the commits in `../measure/README.md`.
In `libjade-sweep/`, `sct-check/` and `barriers/`, `$MEASURE` stands for
the `measure` folder, and `$LAB` or `LAB` for a folder above the artifact
that a run started in.

Records of `cost/` on ARMv8-A, and some x86-64 records, name a compiler by
a commit of the patch series, which `../jasmin/README.md` maps to its patch.

Of the 112 output comparisons on the Zen 4 that §7.2 counts, 72 are in
`equivalence/native-x86_64.txt` and 40 in `x87/native-x86_64-mmx.txt`.
The 72 compare builds of a compiler of series 1 up to patch 0008
(`f699a24c0`), which has neither MMX clearing nor the checker. Their six
assembly files have the sha256 of the `cr16` and `crf16` builds of
`checker/`, made by `jasminc-boundary`: secp256k1 and the SHA-2 units
write no MMX register, so the later patches do not change their assembly.
The 40 compare libjade builds, 20 from `jasminc-boundary` (`cr`, `crf`)
and 20 from `jasminc-old`, without MMX clearing (`cr0`, `crf0`).

Records added on 2026-11-28, after the others: `sct-check/v3d/` (the
units that the first run left out, and controls), `residue/fp-status.txt`
with `residue/fp-status/` (floating-point status words),
`checker/zen4-linux/` (the checker on the Zen 4 machine, whose assembly is
the one the x86-64 cost runs timed), `checker/isb-paired/` (the checker
with patch 0010, which asks for `dsb sy` before every `isb`) and
`barriers/barriers-aarch64-selection.md` (every process of the barrier
runs, and costs over all of them).

x86-64 records come from scripts that the `run.sh` files replace.
Rerunning each `run.sh` on an x86-64 host gives records of the ARMv8-A
form. In x86-64 records of `equivalence/` and `cost/`, `$JASMIN_S1` and
`$JASMIN_S12` stand for Jasmin trees with series 1, and with series 1 and
2, at the commits named there.

Commit IDs in `jasmin-build/` predate the `Co-authored-by` line of each
patch, which changes commit IDs but not trees, and trees identify the code.
