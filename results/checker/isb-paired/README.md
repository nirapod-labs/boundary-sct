# Boundary checker records with patch 0010

A rerun of [`../../../measure/checker/run.sh`](../../../measure/checker/run.sh)
with patch 0010 of series 2, whose checker asks on ARMv8-A for `dsb sy`
right before every `isb` of an export and of each function that it
reaches, and no longer only before an export's final `isb`.
[`../README.md`](../README.md) describes the earlier runs.

Its compiler is the `jasminc` that `../../../check.sh` built on Linux
x86-64 (Ryzen 7 7700X under WSL2, OCaml 4.14.2) from upstream `1a54c9292`
with series 1 and 2 (tree `4f137317`), sha256
`c2c7036c9217ca8dd330f966d335416da805b5a58a13ed65d036ede24df57f62`. Its
`.env` files list only this compiler. Library revisions are those of the
earlier runs.

All 214 export builds pass at capacities 16 and 8, 153 for x86-64 and 61
for ARMv8-A. Up to dates and times, every jasminc output, verdict, failure
reason, exit status and call depth equals that of `../dsb-isb/`, of the
records at the top of `../` and of `../zen4-linux/`. The sha256 of all 60
assembly files equals that of `../zen4-linux/`, the earlier run with a
compiler built on Linux, from series 2 up to patch 0008. Against the two
runs with compilers built on macOS, 18 files have equal sha256 and 42
have another, as `../README.md` reports for `../zen4-linux/`. No run on
one host compares patch 0009 with patch 0010 directly. From this folder:

```sh
diff -r -x '*.time' ../dsb-isb/boundary-check boundary-check
diff -r -x '*.time' ../zen4-linux/boundary-check boundary-check
diff <(grep '^asm:' ../zen4-linux/boundary-check.env) <(grep '^asm:' boundary-check.env)
diff ../calldepth.txt calldepth.txt
```

[`isb-count.txt`](isb-count.txt) counts, in each of the 18 ARMv8-A
assembly files of this run, the lines `isb` and those that do not come
right after a line `dsb sy`: 834 and 0. So the new test rejects no export
of these libraries.

[`isb-control.txt`](isb-control.txt) runs this compiler and the one of
`../../../check.sh` before patch 0010 (series 2 up to patch 0009, built on
the same host) on two controls, compiled without clearing. Both give
equal assembly. In
[`boundary-isb.jazz`](../../../measure/checker/boundary-isb.jazz) every
export ends with `dsb sy` and `isb`. Export `inner` has one more `isb` in
its body that does not follow `dsb sy`, and `callee` calls a function
that has one. Both pass the checker without patch 0010 and fail the one
with it, at that `isb`. Exports `inner_pair` and `callee_pair`, where
`dsb sy` precedes each `isb`, pass both. On
[`boundary-fence.jazz`](../../../measure/checker/boundary-fence.jazz)
both checkers agree: `pair` passes and `bare` fails.
`../../../check.sh` runs both controls.
