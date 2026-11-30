# Exit barriers on the M4

This experiment backs the last paragraph of §7.3 and "Barrier runs" in
Appendix C. On the Apple M4 it times five other barriers in place of the
exit pair `dsb sy; isb`. Over the processes kept, the pair adds 13.3 to
14.8 ns per call and costs the same with `dsb ish` or `dsb nsh`. `isb`
alone adds 7.3 to 9.8 ns, `dsb sy` alone 3.0 to 4.3 ns, and `sb` 5.2 to
8.8 ns, between 38% and 66% of the pair. These are costs only. Nothing
here shows which barrier ends a mispredicted path on the M4.

## Running

```sh
SECP=... ./run.sh                              # macOS arm64, about 5 minutes
NAME=barriers-aarch64-run2 SECP=... ./run.sh   # a second run
```

`run.sh` needs `jasminc-boundary` from `../compilers.sh` and writes to
`../build/barriers` and `../out/barriers`. Its head lists the settings for
rounds, load and the clock gate. `SECP` is optional. Without it, `run.sh`
says that the secp256k1 targets are skipped and builds and times the
control program alone.

## Method

`run.sh` compiles the control program and secp256k1 as
[`../cost/run.sh`](../cost/run.sh) does, and stops unless all six assembly
files have the sha256 of the cost records.
[`variants.c`](variants.c) writes five more copies of each
`-clear-regs-fence` build, in which the exit pair of every export, and no
other line, becomes `sb`, `dsb nsh; isb`, `dsb ish; isb`, `isb` or
`dsb sy`. [`exits.c`](exits.c) checks the exit sequence of every export
in the assembled objects. One binary per library links nine copies: the
build without clearing, the same again as an A/A control, `-clear-regs`,
`-clear-regs-fence` and the five variants. There are nine link orders, and
a run has 18 rounds, so each order occurs twice.
[`check-outputs.c`](check-outputs.c) compares the outputs of all copies
before any timing.

Timing is that of [`../cost/bench-pass.c`](../cost/bench-pass.c) with a
patch. [`bench-barriers.patch`](bench-barriers.patch), of runs 2 and 3,
raises the number of copies per process and adds a column with the CPU
number read after each batch. Run 1 raised the number of copies with
`sed` and has no such column.
[`bench-barriers-v2.patch`](bench-barriers-v2.patch), of run 4,
also repeats the calibration until its last measurement is long enough,
which avoids the hang that `../cost/README.md` describes.
`../cost/bench-pass.c` now has that guard as well, so `run.sh` first
undoes it with `../cost/bench-pass-guard.patch`, checks that the result
has the sha256 of the measured file, and applies the patch to that.
Before each
process, [`clockprobe.c`](clockprobe.c) records on which core a thread of
the same QoS runs and at what clock. From the third run on, a process
starts only after the probe finds a performance core at 3.5 GHz or more.

[`summarize.c`](summarize.c) keeps a process if its probe had at least 6
of 8 samples on a performance core at 3.5 GHz or more, and if at most 10%
of its batches ended on an efficiency core.

## Records

[`results/barriers/`](../../results/barriers/) holds four runs of
2026-11-27 on battery power. Each run has a folder of raw rounds with
`build.txt`, `checks.txt`, `exit-diffs.txt`, `load.txt`, `calls.txt` and
the `run.sh` that made it (`run.sh.used`), beside `.env`, `.log` and
`.tables.md` files. `barriers-aarch64-pooled.tables.md` pools the kept
processes of all four runs, and Appendix C takes its numbers from that
file. [`REPORT.md`](../../results/barriers/REPORT.md) is the report
written after the runs, with the load and placement of each run.

Each program has 72 processes in four runs, and 40 are kept: all 36 of
runs 3 and 4, and 4 of run 2. Run 1 recorded no core data. Each cell then
has 40,040 pairs. The keep rule dates from run 3, whose script first has
the clock gate, and was applied to the records of run 2 afterwards. Of
the 14 processes of run 2 dropped per program, 13 (`ctl`) and 12 (`secp`)
had more than 10% of their batches on efficiency cores, and `ctl` round 1 and
`secp` rounds 2 and 10 fail on the probed clock, 2.62, 2.87 and 2.35 GHz.
[`selection.c`](selection.c) lists every process with the two
quantities of the rule and gives each cost over all 72 processes beside
the cost over kept ones, in
[`barriers-aarch64-selection.md`](../../results/barriers/barriers-aarch64-selection.md):
over all processes `dsb sy; isb` adds 14.0 to 16.4 ns and `sb` 6.1 to
9.3 ns, 41 to 66% of the pair. All four runs were on battery. All tables rebuild from the raw rounds, from
`results/barriers`:

```sh
make -s -C ../../measure tools
B=../../measure/build/bin
$B/barriers-summarize -p 6 barriers-aarch64 barriers-aarch64-run2 \
  barriers-aarch64-run3 barriers-aarch64-run4 | diff - barriers-aarch64-pooled.tables.md
$B/barriers-summarize barriers-aarch64-run4 9 6 | diff - barriers-aarch64-run4.tables.md
$B/barriers-selection 6 barriers-aarch64 barriers-aarch64-run2 barriers-aarch64-run3 \
  barriers-aarch64-run4 | diff - barriers-aarch64-selection.md
grep comparisons barriers-aarch64*/checks.txt   # 72 and 296 per run, 0 differences
```

In the pooled file, the column "X - base, median" gives the added time of
each barrier on the three exports, and "X / crf" its share of the pair.

The four runs used four versions of `run.sh`, and each `.env` gives the
sha256 of the one it used, and each record folder holds that script as
`run.sh.used`, with this sha256. This folder's `run.sh` runs the commands
of run 4 with this artifact's layout, `SECP` made optional, the guard of
`bench-pass.c` undone before patching and the C tools in place of the
Python ones. It was not run again after those changes.
The script of run 4 as it ran, with sha256 `895d8ec8`, for the layout the
runs were made in, is
[`run.sh.used`](../../results/barriers/barriers-aarch64-run4/run.sh.used)
of its record. The runs used
Python tools, `variants.py`, `exits.py` and three versions of
`summarize.py`, which are not shipped. The C tools give the same checks
and tables. Both patches are those of run 4 and have the sha256 in its
`.env`. `REPORT.md` and the records name paths
of the layout the runs were made in: `LAB/work/barriers` is this folder
with its records, and `LAB/artifact` is this artifact.
