<div align="center">

# Preservation of Speculative Constant‑Time<br>across Library Boundaries

**Artifact of the [paper](https://eprint.iacr.org/2026/3240):** Rocq proofs, Jasmin compiler patches, measurements and their records

[![IACR ePrint 2026/3240](https://img.shields.io/badge/IACR%20ePrint-2026%2F3240-1f5fa8)](https://eprint.iacr.org/2026/3240)
[![License: MIT](https://img.shields.io/badge/license-MIT-2b7489)](LICENSE)
[![Rocq 9.0.1](https://img.shields.io/badge/Rocq-9.0.1-d0692b)](rocq/)
[![Admitted proofs: 0](https://img.shields.io/badge/admitted%20proofs-0-2ea44f)](rocq/)
[![Jasmin 1a54c92](https://img.shields.io/badge/Jasmin-1a54c92-6f42c1)](jasmin/)
[![Targets: x86-64 and ARMv8-A](https://img.shields.io/badge/targets-x86--64%20%C2%B7%20ARMv8--A-555)](measure/)

[Proofs](#proofs) · [Measurements](#measurements) · [Limits](#limits) · [Citation](#citation)

</div>

<!-- note -->

A library compiled from a constant-time language can be secure on its own
and still leak once arbitrary code calls it. Registers keep secrets after
`ret`, and a mispredicted return can run the caller's code on them. The
paper defines security at such a boundary, proves that an exit protocol
preserves speculative constant-time across it, and adds that protocol to
the Jasmin compiler with a proof and a checker.

```mermaid
flowchart LR
  P["<b>jasmin/</b><br/>three patch series"]
  J["patched Jasmin<br/>compiler lemmas, Theorem 3"]
  R["<b>rocq/</b><br/>Theorems 1, 2 and 4 to 6,<br/>counterexamples"]
  C["<b>measure/</b><br/>five compilers,<br/>nine experiments"]
  D["<b>results/</b><br/>records, tables, sha256"]
  P --> J --> R
  P --> C --> D
```

## Proofs

Every theorem of the paper has a Rocq proof with no `Admitted`. The
boundary model and §4 use no axioms, and results about Jasmin use only
those of Jasmin's own proofs.

[Machine.v](rocq/Machine.v) proves §4. In every calling context, a
library behind the exit protocol gives the same observations as its ideal
box (Theorem 1), so SCT of the ideal world carries over to the real one
for every context (Corollary 1, preservation across the boundary), and
one-step unwinding conditions on context and box give SCT of the whole
program (Theorem 2). [FenceNeeded.v](rocq/FenceNeeded.v),
[DepthNeeded.v](rocq/DepthNeeded.v) and
[ClearingNeeded.v](rocq/ClearingNeeded.v) build the counterexamples of
Table 2. Without the fence, the depth bound or the clearing, some context
breaks the result. FenceNeeded.v also holds the leak of §3.
[DepthNeededLr.v](rocq/DepthNeededLr.v) shows the depth bound needed even
for a library that is SCT on its own, with returns through the link
register. A box applies to every committed transfer from the context to
an export's entry, and [TailCall.v](rocq/TailCall.v) shows it for a
wrapper's tail call, a call through a pointer and a linkage stub.

[Patch series 1](jasmin/1-clear-regs/) adds the clearing pass to Jasmin and
proves it inside Jasmin's compiler proof (Theorem 3).
[Series 2](jasmin/2-boundary-check/) adds the zeroized stack window, the
return-address lemmas and the checker that `jasminc -check-boundary` runs,
which on ARMv8-A asks for `dsb sy` right before every `isb` of an export
and of the functions that it reaches.
[Checker.v](rocq/Checker.v) proves that checker sound (Theorem 4) and a
checked export equal to its box (Theorem 5), and
[EndToEnd.v](rocq/EndToEnd.v) joins them into whole-program SCT for
compiled exports (Theorem 6). [InstanceX86.v](rocq/InstanceX86.v) and
[InstanceX86Clear.v](rocq/InstanceX86Clear.v) apply Theorem 6 to two small
exports and contexts, with the compiler run as premise. In the second, the
statement fails for the build without clearing (`thm6_clear_needed`).

One command checks all of it:

```console
$ ./check.sh
1/4  Jasmin 1a54c92 with patch series 1 and 2
  ok    tree 05378c160295c82011f142bbaef0920f9d02fab1
  ok    no Admitted or admit
  ok    The Rocq Prover, version 9.0.1

2/4  Jasmin proofs and compiler
  ok    built

3/4  Rocq development and its axioms
  ok    built
  ok    axioms of every theorem equal rocq/verification/

4/4  Boundary checker on control programs
  ok    k fails at its system call, f passes at depth 2
  ok    on ARMv8-A, pair passes with dsb sy then isb, bare fails with isb alone
  ok    on ARMv8-A, an isb inside a body or a callee passes after dsb sy and fails alone
  ok    the export of rocq/InstanceX86.v passes at depth 0 and compiles to examples/thm6-instance.s
  ok    the export of rocq/InstanceX86Clear.v passes at depth 0 and compiles to examples/thm6-clear.s
  ok    without clearing, it compiles to examples/thm6-clear-noclear.s, where rcx is not cleared

All checks passed in 734 s.
```

This script clones Jasmin, or takes a local clone as its argument,
applies series 1 and 2, and builds Jasmin and [rocq](rocq/). It stops if
Jasmin's proofs or `rocq/` contain `Admitted` or `admit`, or if a file of
`rocq/` declares an `Axiom` or `Parameter`. `JOBS` sets the number of
parallel `make` jobs (default 8), as in `JOBS=4 ./check.sh`. It then
compares the axioms of every theorem with the records in
[rocq/verification](rocq/verification/) and runs the checker on three
control programs, each with exports that it must reject, and on the
exports of the two instance files, whose assembly it compares with
[examples](examples/). It writes only to `build/`, and took 12 minutes on
a Ryzen 7 7700X. [rocq/README.md](rocq/README.md#results-and-where-they-are-proved)
gives the file and line of every result and explains the axioms, 27 per
compiler lemma and all from upstream Jasmin.

It needs Rocq 9.0.1 and Jasmin's other opam dependencies, and stops at
once if they are missing. These two commands install them:

```sh
opam repo add coq-released https://coq.inria.fr/opam/released
opam install --deps-only build/jasmin
```

## Measurements

Nine experiments back §3, §7 and §8, one folder each in [measure](measure/):

- [residue](measure/residue/) finds secret-dependent state that exports
  leave in registers at their return (Table 1).
- [x87](measure/x87/) shows libjade returning in MMX mode, so that the
  caller's next x87 computation gives NaN.
- [equivalence](measure/equivalence/) finds no residue and unchanged
  outputs once the protocol is on (Figure 4).
- [checker](measure/checker/) passes all 214 export builds through the
  boundary checker.
- [libjade-sweep](measure/libjade-sweep/) covers all 24 exports of
  libjade. Of these, 21 return in MMX mode, none does with the protocol on,
  and all pass the checker.
- [sct-check](measure/sct-check/) types the measured libraries with
  Jasmin's SCT checker at the source, secp256k1 one export at a time.
- [cost](measure/cost/) measures time per call and code size (Table 4).
- [barriers](measure/barriers/) times other exit barriers on the M4
  (Appendix C).
- [tail-call](measure/tail-call/) holds a C wrapper that Clang compiles to
  a tail call (§8).

```sh
cd measure
./compilers.sh path/to/jasmin path/to/jasmin-pin   # five compilers, about 33 minutes
cd residue && ./run.sh                             # likewise for each experiment
```

[measure/README.md](measure/README.md) sets up the three libraries and
lists the five compilers with their patch series (Table 8). Each run picks
its targets from the host, macOS on arm64 or Linux on x86-64, and writes
records that compare with [results](results/) by `diff`. Without `SECP`,
or with `SECP` naming no folder, the scripts of checker, cost,
equivalence, sct-check and barriers print one line saying that the
secp256k1 targets are skipped and run the others. residue takes its
libraries as arguments, as in `./run.sh sha2 libjade`. sct-check needs
the SHA-2 sources that the checker run writes, so run checker first. For
libjade-sweep, sct-check, barriers and tail-call the records come from one
machine each, and their READMEs say how to recompute the paper's numbers
from those records.

## Limits

secp256k1, one of the measured libraries, is not public. Its rows
check against the recorded sha256 of its assembly but do not rebuild.

Most ARMv8-A records come from compilers that `measure/compilers.sh`
builds from these patches. x86-64 records and ARMv8-A cost runs name
commits of the same series instead, with equal code, which
[jasmin/README.md](jasmin/README.md#commits-named-in-records) maps to
patches. Some x86-64 inputs were compiled on the ARMv8-A machine.
Rerunning each `run.sh` on an x86-64 host gives records of the ARMv8-A
form, code-size tables included.

Build records in `results/jasmin-build/` were collected from build output
and say how in their first lines.

The scripts of `measure/` were rewritten after the recorded runs, with this
repository's folders, the same commands, and C tools in place of the
Python tools that the runs used. They were not run again. The
`.recorded.sh` files of `measure/sct-check/` and `measure/libjade-sweep/`,
and the `run.sh.used` files of `results/barriers/`, are scripts as they
ran. The first
run of the source-level SCT check left out two ARMv8-A SHA-2 units and
four parameter sets of libjade, and recorded no negative control. A
second run, in `results/sct-check/v3d/`, covers both. secp256k1 passes
that check one export at a time, not as a whole file.

Published x86-64 cost runs timed assembly from a compiler built on Linux,
which differs from the x86-64 assembly of the other records, built on the
ARMv8-A machine from the same patches. A later checker run on the x86-64
machine, in `results/checker/zen4-linux/`, produced the timed assembly
again, by sha256, and passed it. Test compilers behind one control of
`results/checker/dsb-isb/` are not shipped, but their edit is.

<!-- cite -->
## Citation

```bibtex
@misc{cryptoeprint:2026/3240,
  author       = {H.M. Yousuf and Rifat Ahmed},
  title        = {Preservation of Speculative Constant-Time across Library Boundaries},
  howpublished = {Cryptology {ePrint} Archive, Paper 2026/3240},
  year         = {2026},
  url          = {https://eprint.iacr.org/2026/3240}
}
```
<!-- /cite -->

## License

MIT, in [LICENSE](LICENSE). Patches in `jasmin/` change Jasmin, which is
under the MIT license too, so they can go upstream on the same terms.
