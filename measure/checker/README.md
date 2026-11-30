# Boundary checker on real libraries

This experiment backs "Structure and source-level SCT", §7.1. All 214
export builds, 153 for x86-64 and 61 for ARMv8-A, pass
`jasminc -check-boundary` at capacities 16 and 8, and a separate count
from assembly text agrees with the checker's call depth, 0 to 6, for each.

## Running

```sh
SECP=... SHA2=... LIBJADE=... nice -n 10 ./run.sh
```

Assembly does not depend on its host, so one host compiles both
architectures with `jasminc-boundary`. A run also needs `make`, `git` and a C
compiler, compiles one target at a time and takes about seven minutes on
an Apple M4. `SECP` is optional. Without it, `run.sh` says that the
secp256k1 targets are skipped and checks the others.

## Method

`-check-boundary <cap>`, from patch series 2, runs a checker extracted from
Rocq on every export after assembly generation. A PASS means the
conditions of §5.3 hold, and Theorem 4 (`check_sound` in
[`Checker.v`](../../rocq/Checker.v)) proves the checker sound.

On ARMv8-A, patch 0009 of series 2 makes the checker ask for `dsb sy`
right before an export's final `isb`. [`boundary-fence.jazz`](boundary-fence.jazz)
controls this test: compiled without clearing, its export `pair` ends with
`dsb sy` and `isb`, and `bare` with `isb` alone, so `bare` must fail.
Patch 0010 extends the test to every `isb` of an export and of the
functions that it reaches. [`boundary-isb.jazz`](boundary-isb.jazz)
controls it: `inner` has an `isb` alone inside its body and `callee` calls
a function that has one, so both must fail, while `inner_pair` and
`callee_pair`, with `dsb sy` before each `isb`, must pass.
[`../../check.sh`](../../check.sh) runs both controls.

[`targets.sh`](targets.sh), shared with `../cost/`, gives sources and flags
for libjade ML-KEM-768 and ML-DSA-65, secp256k1, four SHA-2 units and
[`boundary-control.jazz`](boundary-control.jazz), whose export `f` has
call depth 2 and whose export `k` calls `#randombytes`, a system call.
Vectorized ARMv8-A units of SHA-2 need series 3, which has no checker.
Each target is compiled six ways:

- `crf16`, `crf8` and `crf4` check `-clear-regs-fence` builds at capacity 16, 8 and 4
- `crf` leaves them unchecked, and its assembly must equal that of `crf16`
- `cr16` checks `-clear-regs` builds, which end in no fence, so every export must fail
- `none16` checks builds without clearing, where an export passes only if its body already ends with a fence

[`calldepth.c`](calldepth.c) counts call depth from direct calls between
labels of one `.s` file and shares no code with the checker.
[`report.c`](report.c) compares both counts for every `crf16` build.

## Records

In [`boundary-check.txt`](../../results/checker/boundary-check.txt), HMAC
exports of SHA-2 are deepest, and 28 exports fail at capacity 4, each of
depth 5 or 6. With `cr16` all 214 fail. With `none16`, 206 fail and eight
libjade exports pass, since their stack zeroization already ends in
`lfence`. Assembly of `crf8`, `crf4` and `crf` equals that of `crf16` for
every target. In each control `k` fails at its system call and `f` passes at
depth 2. For `k`, `calldepth` counts a printed call to `randombytes`
that the checker does not, which gives both `depth mismatches 1` lines.

[`calldepth.txt`](../../results/checker/calldepth.txt) lists the depths of
`calldepth`, and [`boundary-check/`](../../results/checker/boundary-check/)
keeps jasminc's output, `time -p` output and exit status for every build.
`checker-report` rebuilds `boundary-check.txt` from these records. Its
output differs from the record in one label per target, which names
`calldepth` where the record names `calldepth.py`:

```sh
make -s -C .. tools
../build/bin/checker-report ../../results/checker | diff - ../../results/checker/boundary-check.txt
```

Compare a rerun with `diff -r ../out/checker ../../results/checker`.
Verdicts, depths and sha256 should match, times not. In this run,
checking at capacity 16 adds at most 6.4 s to a compilation, for the
portable SHA-2 unit on ARMv8-A.

These records come from series 2 up to patch 0008.
[`dsb-isb/`](../../results/checker/dsb-isb/) repeats the run with patch
0009 and gives equal verdicts, depths and assembly, and its
`fence-control.txt` records the controls of the new test on ARMv8-A.
[`isb-paired/`](../../results/checker/isb-paired/) repeats it with patch
0010 and gives equal verdicts and depths, and its `isb-control.txt`
records the controls of `boundary-isb.jazz`.
[`../../results/checker/README.md`](../../results/checker/README.md)
names the compiler of each run.
