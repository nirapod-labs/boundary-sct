# Cost of the exit protocol

This experiment backs "Cost", §7.3, with Table 4 and code sizes, and
Appendix C. With the two runs of each machine pooled, `-clear-regs-fence`
adds 3.0 ns per call to the control export and 4.3 to 8.6 ns to the other
short exports on Zen 4. On the M4 it adds 13.4 ns and 13.8 to 14.9 ns.
Whole operations change by -0.30% to +0.89%.

## Running

```sh
SECP=... SHA2=... ./run.sh                                # macOS arm64
NAME=bench-pass-aarch64-run2 SECP=... SHA2=... ./run.sh   # a second run
CPU=3 SECP=... SHA2=... LIBJADE=... nice -n 10 ./run.sh   # Linux x86-64
```

A run takes a few minutes on an idle host that stays awake, since a sleep
inside a batch enters its time. `ROUNDS`, `SHORT_REPS` and `LONG_REPS`
shorten a test run. `SECP` is optional. Without it, `run.sh` says that the
secp256k1 runs are skipped and times the others.

## Method

One `jasminc` compiles each library without clearing (`none`), with
`-clear-regs` (`cr`) and with `-clear-regs-fence` (`crf`).
[`bench-pass.c`](bench-pass.c) links four copies into one binary: `none`
under its C names, `none` under `__aa` as an A/A control at another
address, and `cr` and `crf` under `__cr` and `__crf`. Each binary exists
in four link orders, and round `r` runs order `(r - 1) mod 4`.

Each repetition runs one calibrated batch of every copy in rotated order,
aimed at 100 µs each or 2 ms for whole operations, and so gives one paired
difference per copy against `none`. A process calibrates each export
once, from a few short measurements, and a disturbed calibration gives a
shorter batch for that export in that process. With the calls of
`calls.txt` and the base medians, batches of short calls last 57 to 120 µs
on the Zen 4. On the M4 they last 77 to 122 µs for `seckey_tweak_add`,
`sha512` and the control, but as little as 30 µs for `seckey_verify`,
44 µs for `hmac_sha256` and 8 µs for `sha256` (171 calls in one process of
the second run, against up to 2,216 in others).
[`bench-pass-summarize.c`](bench-pass-summarize.c) reports their median
and 10th to 90th percentiles for one run, and
[`bench-pass-pooled.c`](bench-pass-pooled.c) pools the two published
runs of each machine into 16 rounds. A run has 8 rounds, each one process per
library with 1,001 or 201 repetitions per export. Export `f` of
[`boundary-control.jazz`](../checker/boundary-control.jazz), a small
function with two nested internal calls and no memory access, measures the
protocol alone.

On macOS arm64 `run.sh` times `jasminc-boundary` and `jasminc-simd`, which
also clears 24 vector registers, on one unpinned thread at QoS
user-interactive, and on Linux x86-64 `jasminc-boundary` on one pinned
core. The SHA-2 rows come from one unit per machine: `aarch64-sha2`, with
the SHA-2 instructions, on the M4, and `x86_64-shani`, with SHA-NI for
SHA-256 and AVX2 for SHA-512, on the Zen 4, a WSL2 guest. Each `crf` library build of `jasminc-boundary` also runs
`-check-boundary 16`, which leaves its assembly unchanged and stops the run
on a FAIL.

## Records

[`results/cost/`](../../results/cost/) holds two runs per machine,
`bench-pass-<arch>` and `bench-pass-<arch>-run2`, each a folder of raw
rounds and `build.txt` beside `.env`, `.tables.md` and `.size.md` files.
Table 4 pools both runs of a machine, so each cell rests on 16 rounds and
16,016 paired repetitions. Its cells are those of
[`bench-pass-pooled.tables.md`](../../results/cost/bench-pass-pooled.tables.md),
rounded to one decimal: the base median, the medians of `A/A - base`,
`cr - base` and `crf - base`, and the smallest and largest of the 16
round medians of `crf - base`.
On the M4 its control and secp256k1 rows are those of compiler `check` and
its SHA-2 rows those of `simd`. That file also lists the short calls of
every compiler, calls per batch, and whole operations in percent of the
pooled base median, from which §7.3 takes -0.30% to +0.89% over 15
combinations. It gives no confidence interval, since repetitions of one
round share a process. Clearing
adds 72 to 80 bytes per export on ARMv8-A, 168 to 180 with vector
registers, and 95 to 128 on x86-64. Tables rebuild from raw rounds, and
size tables from `objects.txt`:

```sh
make -s -C .. tools
B=../build/bin R=../../results/cost
$B/bench-pass-pooled $R | diff - $R/bench-pass-pooled.tables.md
$B/bench-pass-summarize $R/bench-pass-aarch64 | diff - $R/bench-pass-aarch64.tables.md
$B/bench-pass-size aarch64 $R/bench-pass-aarch64/objects.txt | diff - $R/bench-pass-aarch64.size.md
```

The pooled table differs from its record in one line, which names
`bench-pass-pooled.c` where the record names `bench-pass-pooled.py`.

Appendix C reports four later runs on the M4, in
[`repeat-aarch64/`](../../results/cost/repeat-aarch64/), made on AC power
with this `run.sh` and the compilers of `../compilers.sh`. The two
published M4 runs did not record their power source. Their assembly
has the published sha256. Times of the control and of secp256k1 are about
10% lower, `none` included, consistent with a higher clock, and the
protocol's share of each secp256k1 call stays within 0.1 percentage
points of the published runs. SHA-2 base times are not uniformly lower: they range from 8% below the
published ones to 14% above.
SHA-2 short calls vary more, since in some processes one linked copy runs
10 to 35 ns slower throughout, and their `crf - base` medians range from
10.99 to 14.58 ns.

A new M4 run should match the sha256 in `build.txt` and the sizes in
`.size.md`, though published records name their series 2 compiler `check`.
The calibration of the published runs could hang on the M4. If the
process is preempted while it doubles the batch size, a short batch can
read 0 ns on the 24 MHz clock. `bench-pass.c` now repeats the calibration
until its last measurement takes at least an eighth of the batch time, as
[`../barriers/bench-barriers-v2.patch`](../barriers/bench-barriers-v2.patch)
does. That guard, in [`bench-pass-guard.patch`](bench-pass-guard.patch),
is the only change to this file since the runs of `repeat-aarch64/` and
`results/barriers/`. `patch -R bench-pass.c bench-pass-guard.patch` gives
the file that those runs used, whose sha256 `f6d3bba3` their records
hold. A calibration whose last measurement takes an eighth of the batch
time or more makes the same calls and gives the same batch size as
before, so only a disturbed calibration changes.
A new run records the sha256 of the new `bench-pass.c`.
Published x86-64 runs predate this `run.sh`. Their compiler was built on
the Zen 4 machine from commit `b3b90d417`, whose code equals series 1 and
series 2 up to patch 0008 but whose tree is another
([`../../jasmin/README.md`](../../jasmin/README.md#commits-named-in-records)).
The runs did not call `-check-boundary` and hold no `objects.txt`, so
their code-size table does not rebuild. Their assembly differs from the
x86-64 assembly of the checker records, which `jasminc-boundary` built on
the M4 (secp256k1 with `-clear-regs-fence`: `95de048b` against
`1e33e2f3`). A later run of the checker on the Zen 4 machine, with a
compiler built there from the patches, gave assembly with the sha256 of
all 15 timed files of each run and passed their exports
([`../../results/checker/zen4-linux/`](../../results/checker/README.md)).
On the M4, the `check` builds of the published runs have the sha256 of
the checker records' `cr16`, `crf16` and `none16` builds of secp256k1 and
of the control.
