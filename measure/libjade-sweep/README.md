# All of libjade

This sweep backs three statements about every x86-64 implementation of
libjade at commit `408898d7`: ML-KEM-512, 768 and 1024 and ML-DSA-44, 65
and 87, with 24 exports. In §3.3, the abstract and the introduction, 21 of
the 24 exports return with the x87 unit in MMX mode, twelve on every path
and nine on every path that passes an early check of an input. In §7.1,
"All of libjade", all 24 pass `-check-boundary` without the pass and with
it, their call depths are at most 5, and none makes a system call. In
§7.2, "The x87 unit", 0 of 48 calls return in MMX mode with the pass.

## Running

```sh
JASMINC=$PWD/../native/bin/jasminc-boundary LIBJADE=... ./sweep.sh OUT
JASMINC=... LIBJADE=... ./crosscheck.sh OUT2 OUT
```

`sweep.sh` needs a full checkout of libjade at that commit and
`jasminc-boundary` from `../compilers.sh`. Its native x87 test runs only
on x86-64 Linux with AVX2. `OUT` is a new folder of your choice.
`RESULTS` of `crosscheck.sh` defaults to this artifact's `results` and can
name another folder.

The scripts were written for another folder layout, and later rewritten
with the same commands, the C tools in place of the Python ones and no
`MEASURE` variable. [`sweep.recorded.sh`](sweep.recorded.sh) is `sweep.sh`
as it ran, and its sha256 is the one in the record's `env.txt`. A new run
records the sha256 of the new scripts and C sources.

## Method

`sweep.sh` reads the flags of each implementation from libjade's own
Makefile, through a stand-in for `jasminc` that only logs its arguments.
It compiles every `.jazz` file of the commit six ways: with these flags
alone (`base`), with `-check-boundary 16` or `8` (`none16`, `none8`), with
`-clear-regs-fence` and the same check (`crf16`, `crf8`), and with
`-clear-regs -check-boundary 16` (`cr16`), a control without a fence that
every export must fail. Tier A holds the six implementations. Tiers B and
C hold test and extraction harnesses that libjade's build does not
compile, and the paper makes no claim about them.

[`mmx_mode.c`](mmx_mode.c) follows control flow through assembly text
from each export's entry in x87 mode. An instruction that names an MMX
register switches to MMX mode and `emms` switches back. Each export gets
`x87`, `MMX` on every path, or `both`, with a shortest path to each mode.
[`reject_paths.c`](reject_paths.c) repeats that walk with chosen
branches forced, to show that an export of mode `both` returns in MMX mode
on every path that its input checks accept. [`exits.c`](exits.c) reads
the stack zeroization and the last instruction before each `ret`.
[`calldepth`](../checker/calldepth.c) counts call depth a second way.
[`x87_all.c`](x87_all.c) links all six implementations and calls each
export after `fninit`, with valid inputs and with inputs that the export
rejects, 48 calls and three controls per build. After each call it reads
the tag word and computes `1.5L*3.0L`. [`summary.c`](summary.c) joins
all of this into one row per export. [`crosscheck.sh`](crosscheck.sh)
compares the sweep's method with the records of `../x87/` and
`../checker/` on the eight exports of ML-KEM-768 and ML-DSA-65.

## Records

[`results/libjade-sweep/`](../../results/libjade-sweep/) holds one run on
the Zen 4 machine, of 2026-11-27. `summary.txt` gives totals per tier, and
`exports.tsv` one row per export. `env.txt` lists host, compiler, commit
and the sha256 of scripts and of libjade's committed assembly.
`entries.tsv` and `flags/` hold the commands read from libjade's Makefile.
`builds/` holds `jasminc`'s output and time for each of the 198 builds,
with `runs.tsv`. `analysis/` holds the output of each analysis script, and
`analysis/reject-paths.txt` the forced walks of the nine exports of mode
`both`. `x87-native/` holds the output of `x87_all` on libjade's committed
assembly (`shipped`), on our build without the pass (`base`) and with it
(`crf16`). `sweep.sh` writes that folder as `OUT/native`.
`crosscheck.ryzen.txt` and `crosscheck.mac.txt` hold the cross-check with
the compiler of this run and with the one behind the other records.

Assembly is not shipped. `sweep-summary` also reads libjade's sources, so it
needs a checkout. Every number that the paper takes from this sweep can be
recomputed from `exports.tsv` and `x87-native/` alone, from
`results/libjade-sweep`:

```sh
# 12 MMX on every path, 9 both, 3 x87: 21 of 24 exports
awk -F'\t' 'NR > 1 && $1 == "A" { n[$4]++ } END { for (k in n) print k, n[k] }' exports.tsv
# with the pass, all 24 in x87 mode
awk -F'\t' 'NR > 1 && $1 == "A" { n[$8]++ } END { for (k in n) print k, n[k] }' exports.tsv
# verdicts none16, none8, crf16, crf8, cr16, and no external call
awk -F'\t' 'NR > 1 && $1 == "A" { n[$15 " " $16 " " $17 " " $18 " " $19 " external " $25]++ }
  END { for (k in n) print n[k], k }' exports.tsv
# call depths 2 to 5
awk -F'\t' 'NR > 1 && $1 == "A" { n[$11]++ } END { for (k in n) print "depth", k, n[k] }' exports.tsv
# each of the nine exports of mode both: MMX alone once its checks accept
awk -F'\t' '!/^[#$]/ { last[$2] = $4 } END { for (k in last) print k, last[k] }' analysis/reject-paths.txt
# native test: calls and calls in MMX mode, all inputs and valid inputs
for b in shipped base crf16; do
  awk -v b=$b '$1 != "control" && / mode$/ { n++; v += / valid /; m += /MMX mode$/; vm += / valid .*MMX mode$/ }
    END { print b, n, "calls,", m, "in MMX mode; valid inputs:", v, "calls,", vm, "in MMX mode" }' x87-native/x87.$b.txt
done
```

The first command prints 12, 9 and 3, and the native test 21 of 24 valid
calls in MMX mode for `shipped` and `base` and 0 of 48 for `crf16`. In
`crf16` every call is followed by a product of 4.5.

The compiler of this run was built on Linux with OCaml 4.14.2 from the
tree of series 1 and of series 2 up to patch 0008, and has sha256
`78d4a925`. As [`../README.md`](../README.md#compilers) says, it allocates
some registers differently from the `jasminc-boundary` of the other
records, so its assembly has other sha256. `crosscheck.mac.txt` repeats
the analysis with that other compiler, whose four files have the sha256 of
`../../results/x87/mmx-asm-x86_64.txt`. Modes, written registers, verdicts
and depths are equal in both.

In the records, `$LIBJADE` stands for the libjade checkout and `$MEASURE`
for this `measure` folder.
