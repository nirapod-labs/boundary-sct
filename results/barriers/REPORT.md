# Exit barriers on the Apple M4: time per call

Date: 2026-11-27. Status: MEASURED, cost only. Scripts, raw data and records live in `LAB/work/barriers/` (LAB is the folder that held the artifact as `LAB/artifact` when the runs were made). Nothing in `LAB/artifact` changed and nothing was committed.

## Answer in short

On this M4, replacing the exit pair `dsb sy; isb` with `sb` cuts the time the protocol adds to a call by a third to almost two thirds:
- control export `f`: 13.3 to 8.8 ns
- `seckey_verify`: 13.6 to 5.2 ns
- `seckey_tweak_add`: 14.8 to 7.2 ns

These are medians of paired differences against the build without clearing, over 40 clean processes from four runs.

`dsb nsh; isb` and `dsb ish; isb` cost the same as `dsb sy; isb` to within 0.1 ns. `isb` alone costs 7.3 to 9.8 ns and `dsb sy` alone 3.0 to 4.3 ns. Clearing without a barrier costs 0.25 ns on `f` and nothing measurable on the secp256k1 exports. These numbers say nothing about whether any of these barriers stops speculation.

## What ran

**Compiler.** `jasminc-boundary`: series 1 and 2 on upstream Jasmin `1a54c9292f4de8003a2d3c42ebf51c674ea6ecea`.
- commit `ccea463620362260867737e370787a124b97b3ff`
- tree `3fc8c6d1e73bd3db789d6c0ec9578f1e04619219`
- binary sha256 `cf20b6248d44c4dd3211ebf26b27c0cadefab31bfe148068a4af536aa89a8b52`

It is the binary of the M4 repeat runs in `artifact/results/cost/repeat-aarch64/`. `compilers.sh` built it on the M4, and it is kept in `work/artifact/measure/native/bin`, because `artifact/measure/native` does not exist. It links only Homebrew's libgmp and libSystem, so no opam switch was needed or touched.

**Libraries.**
- secp256k1 at `820882eb542fe610b49863f63e31a16da69c0552` (`work/repos/secp256k1`, 0 changed files).
- The control program `artifact/measure/checker/boundary-control.jazz` (sha256 `3396591a…540d535`), export `f`.

Flags come from `artifact/measure/checker/targets.sh`, as in the cost runs:

```sh
jasminc -arch armv8a -system macosx [-clear-regs | -clear-regs-fence] $MEASURE/checker/boundary-control.jazz
jasminc -arch armv8a -system macosx -I ARCH=$SECP/src/jasmin/aarch64 -I SECP=$SECP/src/jasmin \
  -stack-zero loop -stack-zero-size u64 [-clear-regs | -clear-regs-fence -check-boundary 16] \
  $SECP/src/jasmin/secp256k1.jazz
```

**Checks on the build.**
- All six assembly files (`ctl` and `secp`, each `none`, `clear-regs`, `clear-regs-fence`) have the sha256 recorded for `boundary/*.s` in `repeat-aarch64/bench-pass-aarch64.env`. Those equal `check/*.s` in the published `bench-pass-aarch64/build.txt`. `run.sh` stops on a mismatch.
- So variant (1) is, byte for byte, the assembly behind the paper's M4 rows.
- `-check-boundary 16` passes all 19 secp256k1 exports.
- C compiler: Apple clang 21.0.0 (clang-2100.4.1.1), `cc -O2`, default CPU apple-m1, which assembles `sb`.
- All four runs built byte-identical assembly for all 16 files.

## Variants

`variants.py` first checks the `-clear-regs-fence` file against its `-clear-regs` file. They must differ by exactly one `dsb sy` / `isb` pair per export and nothing else. The pair must sit between `cmp x1, x1` (end of the clearing block) and the printed `ldr x30, [sp], #16` / `ret`.

It then replaces each such pair and no other line. A `diff` check confirms three things:
- every hunk lies inside one exit pair
- there is one hunk per export
- only barrier lines change.

The library's own 55 `dsb sy; isb` pairs (`#init_msf` at secp256k1 entries) and its 109 `csdb` stay as they are.

`exits.py` checks the disassembled objects. Every export ends with the clearing block, then the variant's barriers, then `ldr x30` and `ret`. The barrier encodings are `sb` = `d50330ff`, `dsb nsh` = `d503379f`, `dsb ish` = `d5033b9f`, `dsb sy` = `d5033f9f`, `isb` = `d5033fdf`. The check expects 2 exports for `ctl` and 19 for `secp`.

The exit of `_jz_seckey_verify` in each variant, as `diff -U3` against the `-clear-regs-fence` build (`out/*/exit-diffs.txt` also has export `_f`):

```diff
(0) -clear-regs                 (2) sb                     (3) dsb nsh; isb
 mov  x17, #0                    mov  x17, #0               mov  x17, #0
 cmp  x1, x1                     cmp  x1, x1                cmp  x1, x1
-dsb sy                         -dsb sy                    -dsb sy
-isb                            -isb                       +dsb nsh
 ldr  x30, [sp], #16            +sb                         isb
 ret                             ldr  x30, [sp], #16        ldr  x30, [sp], #16

(4) dsb ish; isb                (5) isb                    (6) dsb sy
 cmp  x1, x1                     cmp  x1, x1                cmp  x1, x1
-dsb sy                         -dsb sy                     dsb sy
+dsb ish                         isb                       -isb
 isb                             ldr  x30, [sp], #16        ldr  x30, [sp], #16
 ldr  x30, [sp], #16             ret                        ret
```

`artifact/measure/tools/rename.py` gives each variant's file its own symbol suffix:
- `__aa`: a second copy of `none`, the A/A control
- `__cr`, `__crf`, `__sb`, `__nsh`, `__ish`, `__isb`, `__dsb`

The `none` build keeps its C names. One binary per library links all nine copies.

**Output check.** Before any timing, `check-outputs.c` calls every copy on the same inputs and compares return values and output bytes with the `none` copy. The inputs:
- `f` on seven values, also checked against 2x + 6
- all 10 secp256k1 targets of `targets_secp256k1.h`, with both secrets
- `seckey_verify` on 0, 1, n − 1, n, n + 1, 2^256 − 1 and two valid keys
- `seckey_tweak_add` on nine pairs, including a sum of 0 mod n, a tweak of n and a key of 0.

Every run recorded 72 and 296 comparisons with 0 differences (`out/*/checks.txt`).

## Method and changes from the cost runs

The method is the same as `artifact/measure/cost`:
- `bench-pass.c` calibrates one batch of the base copy to about 100 µs and warms up 20 batches per copy.
- It then runs 1,001 repetitions. Each repetition runs one batch of every copy in rotated order, which gives one paired difference per copy against `none`.
- One unpinned thread runs at QoS user-interactive. The clock is `clock_gettime_nsec_np(CLOCK_UPTIME_RAW)`. There is no cycle counter.
- Statistics follow `bench-pass-summarize.py`: median and linearly interpolated 10th and 90th percentiles of the pooled paired differences, plus the range of per-round medians (here per-process medians).

Changes, with reasons:

- **Nine copies instead of four.** `MAXV` goes from 8 to 16, and there are nine link orders instead of four. Round r runs order (r − 1) mod 9. A run has 18 rounds instead of 8, so each order runs twice, as each of the four orders does in a cost run. Batch size and repetitions are unchanged. A repetition now spans nine batches (about 0.9 ms), so paired batches can sit up to 0.8 ms apart instead of 0.3 ms.
- **CPU and clock records, from run 2 on.** Each output line carries the CPU number read after the batch, outside the timed interval (`pthread_cpu_number_np`). From the device tree, CPUs 0 to 5 are the efficiency cluster and 6 to 9 the performance cluster. Before each process, `clockprobe.c` records where a user-interactive thread runs and at what clock (dependent adds per ns).
- **Clock gate, from run 3 on.** Each process waits until the probe finds a performance core at 3.5 GHz or more. The wait is at most 120 s per process and 1,500 s per run. If the gate fails, the process runs anyway. All 36 gates of runs 3 and 4 passed, two after a 10 to 40 s wait.
- **Guarded calibration in run 4** (`bench-barriers-v2.patch`). Calibration repeats until its last measurement takes at least 12.5 µs. An earlier attempt at run 4 hung, and lldb showed the warm-up loop running with n = LONG_MAX. The cause:
  - a preemption during an early doubling step can stop calibration at a tiny n
  - one 25 ns call can then read 0 ns on the M4's 24 MHz clock
  - 100 µs / 0 saturates to LONG_MAX.

  `artifact/measure/cost/bench-pass.c` has the same calibration. A hang yields no data, so finished cost runs are not affected, but the artifact can hang on a busy machine.
- **Sleep check.** `run.sh` stops if `kern.waketime` changes during timing. The other attempt at run 4 was discarded: the lid was closed while the machine ran on battery, and its round 1 ran during a maintenance dark wake before the system slept again. No tool held the machine awake.

The timed code is the same in every copy except for the barrier lines.

## Load and placement

All four runs were on battery, with low power mode off. The cost records of Appendix C ran on AC and were about 10% faster throughout.

- **Run 1.** The 1-minute load average stayed above 3 for the whole 900 s wait. It was 11.4 at first, from other jobs on the machine. The run started at 3.88, and rounds started at 3.88 to 9.96. Base times are about 1.5 times those of later runs in every round. Three rounds are flagged slow: 8 and 11 for `seckey_verify`, 12 for `seckey_tweak_add`. The run has no CPU numbers. Low clock or efficiency cores are likely (INFERRED).
- **Run 2.** Rounds started at load 2.57 to 6.94. In rounds 1 to 5 every probe sample was on a performance core, at a median clock of 2.6 to 4.0 GHz. Two of these ten probes were below 3.5 GHz (`ctl` round 1 at 2.62 and `secp` round 2 at 2.87). From round 6 on, the probe found performance cores at only 1.8 to 2.4 GHz, or efficiency cores. In rounds 6 to 18 every process but one has a target with more than 10% of its batches on efficiency cores (up to 73%). The `secp` process of round 10 has at most 2.8%, after a probe at 2.35 GHz with samples on both kinds of core.
- **Run 3.** Started after the 300 s load wait at 3.34. Rounds started at 2.83 to 3.51. Every probe found a performance core at 3.8 to 4.0 GHz. At most 5.6% of a process's batches ran on efficiency cores. No round flagged.
- **Run 4.** Rounds started at 2.23 to 3.48. Probes found performance cores at 3.9 to 4.2 GHz. At most 7.7% of batches ran on efficiency cores. No round flagged.

Per-round load, power, probe and flags are in the `## Rounds` table of each `out/NAME.tables.md`. Every probe sample is in `out/NAME/load.txt`.

A process counts as clean if its probe had at least 6 of 8 samples on a performance core at 3.5 GHz or more, and at most 10% of its batches ended on an efficiency core. That covers:
- all 36 processes of runs 3 and 4
- 4 of 18 per library in run 2 (`ctl` rounds 2 to 5, `secp` rounds 1 and 3 to 5).

Run 1 has no CPU data and contributes none.

The rule was fixed after runs 1 and 2 had been seen. The 3.5 GHz clock gate first appears in the script of run 3 (`barriers-aarch64-run3/run.sh.used`), and `summarize.py`, which holds the clean test, changed with each of the first three runs (its sha256 in the `.env` files is `84c88250` for run 1, `98b37545` for run 2 and `5a80aa7a` for runs 3 and 4. The two earlier versions are not kept). The test of the last version was then applied to the records of run 2. Of the 28 processes of run 2 that it drops, 25 have more than 10% of their batches on efficiency cores, and 3 do not: `ctl` round 1 and `secp` round 2 ran on performance cores (at most 0.8% of batches elsewhere) and fail on the probed clock alone, 2.62 and 2.87 GHz, and `secp` round 10 (2.8%) fails on a probe at 2.35 GHz with samples on both kinds of core. A kept process, `ctl` round 5, had 7.1% of its batches on efficiency cores.

[`barriers-aarch64-selection.md`](barriers-aarch64-selection.md) lists every process with both quantities of the test and the reason it was dropped, and gives each cost over all processes beside the cost over kept ones. `barriers-selection 6 barriers-aarch64 barriers-aarch64-run2 barriers-aarch64-run3 barriers-aarch64-run4`, built by `make -C ../../measure tools`, rebuilds it from the raw rounds. Over all 72 processes per library, `dsb sy; isb` adds 14.0 to 16.4 ns instead of 13.3 to 14.8 ns, and `sb` 6.1 to 9.3 ns instead of 5.2 to 8.8 ns, at 41 to 66% of the pair instead of 38 to 66%. The order of the barriers is the same in both selections.

## Results

Added time per call against the build without clearing, in ns. Column by column:
- the median of the paired differences, with [p10..p90], over the 40 clean processes of all runs (40,040 pairs per cell)
- the range of per-process medians
- the medians of runs 3 and 4 alone
- the share of (1), `dsb sy; isb`.

Base times without clearing: `f` 1.76 ns, `seckey_verify` 25.34 ns, `seckey_tweak_add` 37.40 ns.

| export | exit barrier | added, median [p10..p90] | per-process medians | run 3 | run 4 | share of (1) |
|---|---|---|---|---|---|---|
| f | A/A control | +0.00 [−0.05..+0.12] | +0.00..+0.25 | +0.00 | +0.00 | |
| f | (0) none, `-clear-regs` | +0.25 [+0.18..+0.35] | +0.25..+0.25 | +0.25 | +0.25 | 2% |
| f | (1) `dsb sy; isb` | +13.31 [+12.99..+14.05] | +12.85..+13.49 | +13.41 | +13.27 | 100% |
| f | (2) `sb` | +8.78 [+8.21..+9.30] | +8.20..+8.90 | +8.82 | +8.76 | 66% |
| f | (3) `dsb nsh; isb` | +13.30 [+12.48..+14.05] | +12.46..+13.50 | +13.40 | +13.23 | 100% |
| f | (4) `dsb ish; isb` | +13.30 [+12.29..+14.05] | +12.29..+13.50 | +13.41 | +13.21 | 100% |
| f | (5) `isb` | +7.28 [+6.73..+7.73] | +6.57..+7.50 | +7.32 | +7.28 | 55% |
| f | (6) `dsb sy` | +3.01 [+2.89..+3.19] | +2.85..+3.05 | +3.01 | +3.01 | 23% |
| seckey_verify | A/A control | +0.00 [−0.97..+0.94] | +0.00..+0.00 | +0.00 | +0.00 | |
| seckey_verify | (0) none | +0.00 [−1.30..+1.31] | +0.00..+0.00 | +0.00 | +0.00 | 0% |
| seckey_verify | (1) `dsb sy; isb` | +13.64 [+12.00..+15.72] | +12.47..+15.17 | +13.66 | +13.62 | 100% |
| seckey_verify | (2) `sb` | +5.21 [+3.51..+7.27] | +4.76..+5.79 | +5.21 | +5.22 | 38% |
| seckey_verify | (3) `dsb nsh; isb` | +13.71 [+11.81..+15.72] | +12.47..+15.17 | +13.72 | +13.64 | 101% |
| seckey_verify | (4) `dsb ish; isb` | +13.68 [+11.98..+15.72] | +12.47..+15.18 | +13.70 | +13.63 | 100% |
| seckey_verify | (5) `isb` | +7.69 [+6.38..+9.54] | +7.02..+8.56 | +7.69 | +7.68 | 56% |
| seckey_verify | (6) `dsb sy` | +3.48 [+2.54..+4.68] | +3.17..+3.87 | +3.48 | +3.47 | 25% |
| seckey_tweak_add | A/A control | +0.03 [−1.32..+1.63] | −0.15..+0.20 | +0.03 | +0.05 | |
| seckey_tweak_add | (0) none | +0.00 [−1.86..+2.18] | −0.21..+0.24 | +0.00 | +0.00 | 0% |
| seckey_tweak_add | (1) `dsb sy; isb` | +14.79 [+12.64..+17.77] | +14.36..+19.37 | +14.66 | +14.79 | 100% |
| seckey_tweak_add | (2) `sb` | +7.19 [+4.45..+10.10] | +4.96..+9.36 | +7.18 | +7.18 | 49% |
| seckey_tweak_add | (3) `dsb nsh; isb` | +14.80 [+12.55..+17.96] | +14.56..+19.07 | +14.80 | +14.80 | 100% |
| seckey_tweak_add | (4) `dsb ish; isb` | +14.81 [+12.55..+17.94] | +14.54..+19.14 | +14.81 | +14.80 | 100% |
| seckey_tweak_add | (5) `isb` | +9.77 [+7.85..+12.62] | +9.41..+12.61 | +9.77 | +9.75 | 66% |
| seckey_tweak_add | (6) `dsb sy` | +4.28 [+2.90..+6.08] | +4.01..+5.59 | +4.29 | +4.28 | 29% |

The upper ends of the `seckey_tweak_add` ranges (+19.37 for (1)) come from run 2's round 1. That round passed the clean test but ran at a base of 48.2 ns instead of about 37.

Direct pairs agree:
- `sb − crf` is −4.53 ns on `f`, −8.42 on `seckey_verify` and −7.53 on `seckey_tweak_add`
- `nsh − crf` and `ish − crf` are between −0.04 and +0.00 on all three.

These come from the pooled clean tables in `out/barriers-aarch64-pooled.tables.md`.

Here `dsb sy; isb` adds 13.3 to 14.8 ns, as in the paper's first two M4 runs (13.3 to 14.8 ns for the same three rows). So battery power and the nine-copy binary did not change its cost noticeably.

### Disturbed runs and efficiency cores

Over all their batches, runs 1 and 2 give larger costs in ns, but nearly the same shares of (1):
- (1) itself: 20.3 to 22.6 ns in run 1, 16.3 to 18.8 ns in run 2
- `sb`: 66%, 38%, 34% of (1) in run 1, and 70%, 45%, 65% in run 2
- `dsb nsh; isb` and `dsb ish; isb`: 100% in both.

In run 2's slow rounds, the probes found performance cores at about 1.8 to 2.1 GHz, and `dsb sy; isb` on `f` took about 25.4 ns. That is about the same number of cycles as 13.3 ns at 4 GHz, so the barriers cost roughly a fixed number of cycles (INFERRED: the probe only estimates the clock, and no cycle counter exists).

Pairs whose two batches both ended on an efficiency core come from run 2: about 4,200 to 5,200 pairs per cell, clock unknown, probe 2.4 to 2.8 GHz. They give:
- `dsb sy; isb`: +16.0 to +16.5 ns
- `sb`: +11.9 (`f`), +7.2 (`seckey_verify`), +12.5 (`seckey_tweak_add`)
- `isb`: +12.5 to +13.7 ns
- `dsb sy`: +3.5 to +5.6 ns.

On efficiency cores `sb` saves less on `f` and `seckey_tweak_add`, at 73 to 76% of (1). These numbers are indicative only: few processes, unknown clock, and migrations within a process.

## What the numbers show and do not show

They show the time each exit barrier adds per call, for these three exports on this M4 and macOS 27.0 build:
- The domain of the DSB (`sy`, `ish`, `nsh`) makes no difference to cost here.
- `sb` is the cheapest of the candidates for a complete replacement of the pair (`sb`, `dsb nsh; isb`, `dsb ish; isb`). It costs less than `isb` alone on all three exports.
- The cost of a barrier depends on the code around it. `sb` costs 5.2 ns at the end of `seckey_verify` but 8.8 ns at the end of `f`.
- The pair's two halves do not add up: `isb` alone plus `dsb sy` alone is 10.3 ns on `f`, against 13.3 ns for the pair.
- Both secp256k1 exports also run the library's own `dsb sy; isb` at entry, which `f` does not. Why the costs differ was not studied.

They do not show whether any of these barriers stops speculation on the M4, or which one the protocol's hardware assumption H6 can rest on. That needs architectural documentation and a test of the barrier's effect on hardware. A cheaper barrier that does not stop speculation is no improvement.

They also do not cover:
- whole operations (`pubkey_create`, `ecdsa_sign`). The cost runs found the whole exit protocol within noise there
- SHA-2, or the `jasminc-simd` builds with vector clearing
- x86-64, AC power, cycle counts, other Apple cores, or other macOS versions.

The runs were not pinned (macOS cannot pin), shared the machine with other work at a load average of 2.2 to 3.5 in the clean runs, and ran on battery.

## Reproducing

```sh
cd LAB/work/barriers
NAME=barriers-aarch64-run4 ./run.sh          # build, check, time, summarize (~5 min)
python3 -I summarize.py out/NAME 9 6 > out/NAME.tables.md
python3 -I summarize.py --pool 6 out/barriers-aarch64 out/barriers-aarch64-run2 \
  out/barriers-aarch64-run3 out/barriers-aarch64-run4 > out/barriers-aarch64-pooled.tables.md
```

The top of `run.sh` documents its settings: `SECP`, `NATIVE`, `ROUNDS`, `REPS`, `LOAD_MAX`, `LOAD_WAIT`, `GATE_GHZ`, `GATE_WAIT`, `GATE_BUDGET` and `PATCH`.

The four runs used successive versions of `run.sh`. Each is saved as `out/NAME/run.sh.used`, with its sha256 in `out/NAME.env`:
- run 1, `d8fcbcb8`: MAXV patched by `sed`, no CPU column, 900 s load wait
- run 2, `c5c1c58a`: `bench-barriers.patch`, clock probe
- run 3, `ef0ce81d`: clock gate, 300 s load wait
- run 4, `895d8ec8`: `bench-barriers-v2.patch`, sleep check. This is the current `run.sh`.

All tables were regenerated from the raw rounds with the final `summarize.py` (sha256 `5a80aa7a…`). The C tools of `measure/barriers/` now do the same jobs as these Python tools.

Files in `LAB/work/barriers/`:
- scripts: `run.sh`, `variants.py`, `exits.py`, `check-outputs.c`, `clockprobe.c`, `summarize.py`, `bench-barriers.patch`, `bench-barriers-v2.patch`
- per run in `out/NAME/`: raw rounds `.tsv.gz`, `build.txt`, `checks.txt`, `exit-diffs.txt`, `load.txt`, `calls.txt`, `run.sh.used`
- per run: `out/NAME.env` and `out/NAME.tables.md`
- pooled: `out/barriers-aarch64-pooled.tables.md`
- builds in `build/NAME/` (290 MB, reproducible).
