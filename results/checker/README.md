# Boundary checker records

[`../../measure/checker/README.md`](../../measure/checker/README.md)
describes this experiment, its records and the claims they back.

Records at the top of this folder come from `jasminc-boundary` with
sha256 `cf20b6248d44c4dd3211ebf26b27c0cadefab31bfe148068a4af536aa89a8b52`,
built from upstream Jasmin `1a54c9292` with series 1 and with series 2 up
to patch 0008 (tree `3fc8c6d1`). Their `.env` files list all five
compilers of `../../measure/compilers.sh`.

[`dsb-isb/`](dsb-isb/) holds a rerun of `run.sh` with patch 0009 of
series 2, whose checker asks on ARMv8-A for `dsb sy` right before the
final `isb` of each export. Its compiler is the `jasminc` that
`../../check.sh` built from upstream `1a54c9292` with series 1 and 2
(tree `10b45256`), sha256
`1a385484b07981002ba5c65bf1e813514353fbaf13650c98231031f2dcc445cc`, and
its `.env` files list only this compiler. Up to dates, times and that
line, both runs agree: every jasminc output, verdict, failure reason,
exit status and call depth, on x86-64 and ARMv8-A, and the sha256 of all
60 assembly files. In every ARMv8-A build of both runs, each `isb` comes
right after `dsb sy`, so the new test rejects no export of these
libraries. From this folder:

```sh
diff -r -x '*.time' boundary-check dsb-isb/boundary-check
diff <(grep '^asm:' boundary-check.env) <(grep '^asm:' dsb-isb/boundary-check.env)
diff calldepth.txt dsb-isb/calldepth.txt
```

[`dsb-isb/fence-control.txt`](dsb-isb/fence-control.txt) runs both
compilers on two controls. Compiled without clearing,
[`boundary-fence.jazz`](../../measure/checker/boundary-fence.jazz) gives
equal assembly with both. Its export `pair`, which ends with `dsb sy`
and `isb`, passes both checkers, and `bare`, which ends with `isb` alone,
passes only the checker without patch 0009. With `-clear-regs-fence`,
export `f` of
[`boundary-control.jazz`](../../measure/checker/boundary-control.jazz)
passes both checkers. For its assembly without `dsb sy`, the record uses
two test compilers, the two above with their extracted ARMv8-A clearing
command edited to emit `isb` alone, as the record shows. Their assembly
differs from that of the two compilers only in the line `dsb sy` of each
export, and `f` then passes the checker without patch 0009 and fails the
one with it. These test compilers, with sha256 `6d3b6e80` and `010ae4b4`,
are not part of the artifact. Their edit, seven lines of the extracted
`compiler/src/CIL/armv8a_params.ml`, is in the record and in
[`../../measure/checker/isb-alone.diff`](../../measure/checker/isb-alone.diff).
The assembly of `f` without `dsb sy` has sha256 `c496a46b`, which is also
that of `ctl.isb.s` in the `.env` files of `../barriers/`, made there by
deleting the `dsb sy` lines from the assembly of the unedited compiler.

[`zen4-linux/`](zen4-linux/) holds a run of `run.sh` of 2026-11-27 on the
Zen 4 machine, with the `jasminc-boundary` that `compilers.sh` built there
on Linux with OCaml 4.14.2 from the same tree `3fc8c6d1` (sha256
`78d4a925`). Counts, verdicts and call depths equal those of the records
above, and `calldepth.txt` is equal up to dates. Of the 60 assembly files,
18 have the sha256 of the records above (both control programs and the
portable x86-64 SHA-2 unit) and 42 have another. Its x86-64 files have the
sha256 of the 15 assembly files that each published x86-64 cost run timed
(`../cost/bench-pass-x86_64*/build.txt`), so this run is the check of the
timed assembly: `-check-boundary 16` passes all 19 exports of secp256k1,
all 42 of the SHA-NI unit, the 8 of libjade and export `f` of the control.

[`isb-paired/`](isb-paired/) holds a run of `run.sh` with patch 0010, whose
checker asks on ARMv8-A for `dsb sy` right before every `isb` of an export
and of the functions that it reaches. Its compiler was built on the same
Zen 4 machine from tree `4f137317`. Verdicts, failure reasons and call
depths equal those above, and all 60 assembly files have the sha256 of
`zen4-linux/`. Its README gives the commands that compare them, and its
`isb-count.txt` finds no `isb` that does not follow `dsb sy` in the 18
ARMv8-A files.

```sh
awk -F'\t' '$1 == "SUMMARY" { p[$3] += $5; f[$3] += $6 } END { for (k in p) print k, p[k], f[k] }' boundary-check.txt
awk -F'\t' '$1 == "SUMMARY" { p[$3] += $5; f[$3] += $6 } END { for (k in p) print k, p[k], f[k] }' zen4-linux/boundary-check.txt
grep -E '^[0-9a-f]{64}' ../cost/bench-pass-x86_64/build.txt | cut -d' ' -f1 | sort -u |
  while read h; do grep -q "^asm: $h" zen4-linux/boundary-check.env || echo "missing $h"; done
```
