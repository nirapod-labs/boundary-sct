# Rocq development

These files mechanize §4 to §6 of the paper. Twelve build with Rocq's
standard library alone. Fifteen more need a patched Jasmin tree, which
also holds Theorem 3. No file declares an axiom or a parameter, or contains
`Admitted`, `admit` or `Abort`, as [`verification/grep.txt`](verification/grep.txt) records.

## Model

A library L and a context C share one address space. A misspeculation
flag never resets once set. Attacker directives choose branches, indirect
jump targets and return targets that the RSB does not predict. A fence
cannot step while a run misspeculates. Only calls inside L push on the
RSB, which has a fixed capacity. In an ideal world, each committed
transfer from C to an export's entry is one step of a box. The box emits
the export's declared leakage and continues at its exit in a specified
state. The transfer may be a call, a jump, an indirect jump, a taken
branch or a return. So a tail call, a linkage stub and a call through a
pointer are boxed too, by `boxed` at [Machine.v:725](Machine.v#L725).
[`Machine.v`](Machine.v) is generic in data and code, and
[`JasminEmbed.v`](JasminEmbed.v) instantiates it with Jasmin's assembly.

In `Machine.v`, WF is `body_ok`, SCT in isolation is `sct_isolated`, Exit
is `tseq`, U1 is `unwind_step` and U2 is `unwind_box`. Theorem 1 is stated
over `implements`, which `implements_of_parts` at
[Machine.v:1084](Machine.v#L1084) derives from the first three. `code_wf`
and `x_proper` are the side conditions of its footnote.

## Results and where they are proved

- Theorem 1, real equals ideal, is `exec_real_ideal` at
  [Machine.v:1116](Machine.v#L1116). For simpler machines, see
  [Boundary.v:357](Boundary.v#L357) and
  [BoundaryRSB.v:560](BoundaryRSB.v#L560).
- Corollary 1, preservation across the boundary, is `sct_transfer` at
  [Machine.v:1154](Machine.v#L1154).
- Theorem 2, whole-program SCT, is `real_sct_of_unwinding` at
  [Machine.v:1357](Machine.v#L1357). Its core, `ideal_sct_of_unwinding` at
  [Machine.v:1337](Machine.v#L1337), proves the ideal world SCT.
- Exit correctness at the first committed arrival, from §4.4, is
  `tseq_arrival` at [Machine.v:865](Machine.v#L865). From an empty RSB at
  process start, every step of the context finds the RSB empty, by
  `rsb_inv_step` at [Machine.v:1233](Machine.v#L1233) and `boxed_reach` at
  [Machine.v:1305](Machine.v#L1305).
- Table 2 of §4.6. Without the fence, see `fence_needed` at
  [FenceNeeded.v:311](FenceNeeded.v#L311), with `not_implements` at
  [271](FenceNeeded.v#L271) and `empty_rsb_not_sct` at
  [296](FenceNeeded.v#L296). Without the depth bound, see `depth_needed` at
  [DepthNeeded.v:298](DepthNeeded.v#L298), with `underflow_not_sct` at
  [282](DepthNeeded.v#L282). With returns through the link register and a
  library that is SCT on its own, by `sct_lr` at
  [DepthNeededLr.v:207](DepthNeededLr.v#L207), see `depth_needed_lr` at
  [DepthNeededLr.v:343](DepthNeededLr.v#L343), with `not_implements` at
  [331](DepthNeededLr.v#L331). Without the clearing, see `clearing_needed`
  at [ClearingNeeded.v:456](ClearingNeeded.v#L456), with `A_box_breaks_RG`
  at [413](ClearingNeeded.v#L413) and `entry_U1_fails` at
  [444](ClearingNeeded.v#L444).
- Entry without a call, from §4.3. A wrapper's tail call, a jump through a
  pointer and a linkage stub's jump are boxed, and both worlds agree, by
  `tail_call` at [TailCall.v:200](TailCall.v#L200) with `enter_real_ideal`
  at [131](TailCall.v#L131). A boxed step runs an instruction of the
  context whose outcome is the entry state, by `boxed_outcome` at
  [Machine.v:751](Machine.v#L751).
- Theorem 3, cleared exit state, is `it_compile_prog_to_asm_ideal_regsP`,
  `proofs/compiler/it_compiler_proof.v:2521` in the patched Jasmin tree.
  Its neighbours `it_compile_prog_to_asm_zero_windowP` at 2548 and
  `it_compile_prog_to_asm_ra` at 2576 give the zeroized window and
  return-address integrity. The latter comes from `linear_exportcall_ra`,
  `proofs/compiler/it_linearization_proof.v:7128`, for §5.2.
- Jasmin's assembly in the machine, from §6.1, is `tseq_jexport` at
  [JasminEmbed.v:757](JasminEmbed.v#L757).
- Theorem 4, checker soundness, is `check_sound` at
  [Checker.v:805](Checker.v#L805). On ARMv8-A the checker accepts an
  export only if its body ends with DSB SY then ISB. This is
  `armv8a_last_fence_dsb_isb`,
  `proofs/compiler/armv8a_boundary_check.v:76` in the patched Jasmin tree,
  with `armv8a_last_fence_bare_isb` at 84 and `armv8a_check_export_dsb_isb`
  at 107. On x86-64 it asks only for a final LFENCE, by `x86_last_fence`,
  `proofs/compiler/x86_boundary_check.v:44`.
- Every ISB in the region of an accepted ARMv8-A export comes right after
  DSB SY, in the export and in each function that it reaches. This is
  `armv8a_check_export_isb_paired`,
  `proofs/compiler/armv8a_boundary_check.v:139` in the patched Jasmin tree,
  from `check_export_before_fence`, `proofs/compiler/boundary_check.v:197`.
  So the translation runs as a fence only an ISB that follows DSB SY, by
  `fcode_fence_before` at [Checker.v:1328](Checker.v#L1328) and
  `armv8a_fence_dsb_isb` at [InstancesArm.v:142](InstancesArm.v#L142).
- Theorem 5, real equals ideal for Jasmin, is `jasmin_real_ideal` at
  [Checker.v:1281](Checker.v#L1281).
- The exit state of the box comes from Jasmin's compiler theorem, as in
  Appendix A, by `jasmin_post_link` at [PostLink.v:347](PostLink.v#L347)
  and `jasmin_cleared_agrees` at [PostLink.v:452](PostLink.v#L452).
  Return-address integrity in the machine is `compiled_Hra` at
  [RaRun.v:236](RaRun.v#L236). The zeroized window is `zero_window_holds`
  at [ZeroWindow.v:72](ZeroWindow.v#L72).
- A fallback for the whole state would break the frame of the ARMv8-A
  header of §6.1, by `whole_fallback_not_frame` at
  [ArmFrame.v:507](ArmFrame.v#L507).
- Call agreement from `call` on x86-64 and `bl` on ARMv8-A, from §6.2, is
  `call_agree_push_inv` at [Discharge.v:468](Discharge.v#L468) and
  `call_agree_bl` at [Discharge.v:523](Discharge.v#L523). Both also cover
  an entry by a jump, an indirect jump or a taken branch, which leaves
  data unchanged, by `call_agree_enter` at
  [Discharge.v:409](Discharge.v#L409). A return to the entry and a basic
  instruction just before it fall under the side condition `enter_ctx` at
  [246](Discharge.v#L246). Standard returns meet it, by `enter_ctx_pop` at
  [258](Discharge.v#L258) and `enter_ctx_lr` at [274](Discharge.v#L274).
- Theorem 6, whole-program SCT for Jasmin on any architecture, is
  `jasmin_robust_sct` at [EndToEnd.v:374](EndToEnd.v#L374). With the
  printed ARMv8-A header and tail, it is `arm_robust_sct` at
  [ArmFrame.v:422](ArmFrame.v#L422) and `arm_robust_sct_bl` at
  [ArmFrame.v:445](ArmFrame.v#L445). On Jasmin's back ends, it is
  `x86_robust_sct` at [InstancesX86.v:127](InstancesX86.v#L116),
  `x86_robust_sct_push` at [InstancesX86.v:165](InstancesX86.v#L141),
  `armv8a_robust_sct` at [InstancesArm.v:112](InstancesArm.v#L112) and
  `armv8a_robust_sct_bl` at [InstancesArm.v:123](InstancesArm.v#L123).
  The forms with an invariant, as the paper states Theorem 6, are
  `jasmin_robust_sct_inv` at [EndToEnd.v:391](EndToEnd.v#L391),
  `arm_robust_sct_inv` at [ArmFrame.v:432](ArmFrame.v#L432),
  `x86_robust_sct_inv` at [InstancesX86.v:140](InstancesX86.v#L127), and on
  ARMv8-A for a list of exports `armv8a_robust_sct_multi_inv` at
  [InstancesMultiArm.v:286](InstancesMultiArm.v#L286).
- Theorem 6 holds at one export and one context on x86-64, with every
  hypothesis proved except the compiler run, by `thm6_instance` at
  [InstanceX86.v:1277](InstanceX86.v#L1184). Its export has a secret
  argument, a public argument and a secret result. Its context calls it
  and then observes a cleared register. Two initial states are related
  and differ in the secret, by `thm6_instance_related` at
  [1292](InstanceX86.v#L1196). A run enters the box and comes back, by
  `thm6_instance_run` at [1303](InstanceX86.v#L1204). The proof applies
  `x86_robust_sct_inv` at [InstancesX86.v:140](InstancesX86.v#L127), the
  form of `x86_robust_sct` with an invariant.
- Theorem 6 holds at an export whose clearing the conclusion needs, with
  the same context and the same premises, by `thm6_clear` at
  [InstanceX86Clear.v:1298](InstanceX86Clear.v#L1200). This export
  computes through rcx, and its context observes rcx after the call.
  Related initial states differ in the secret, by `thm6_clear_related` at
  [1315](InstanceX86Clear.v#L1214). A run enters the box, comes back and
  observes 0, by `thm6_clear_run` at [1326](InstanceX86Clear.v#L1223).
  For the assembly that jasminc prints without clearing, the same two
  states give different observations under eight directives, by
  `thm6_clear_needed` at [1229](InstanceX86Clear.v#L1146), with the run
  `thm6_clear_noclear_run` at [1241](InstanceX86Clear.v#L1156).
- Several exports at once, from §6.2. Region lemmas are
  `run_until_region_entry`, `sct_isolated_region` and `tseq_region`, at
  [MultiExport.v:129](MultiExport.v#L129), [141](MultiExport.v#L141) and
  [151](MultiExport.v#L151). The theorems are `check_sound_multi` at
  [MultiExport.v:255](MultiExport.v#L255), `jasmin_real_ideal_multi` at
  [MultiExport.v:368](MultiExport.v#L368), `jasmin_robust_sct_multi` at
  [MultiExport.v:549](MultiExport.v#L549), and
  `jasmin_robust_sct_multi_inv` at [MultiExport.v:562](MultiExport.v#L562).
  On the back ends, they are `x86_robust_sct_multi` at
  [InstancesMultiX86.v:116](InstancesMultiX86.v#L114) and
  `armv8a_robust_sct_multi` at
  [InstancesMultiArm.v:275](InstancesMultiArm.v#L275).

## Axioms

Every axiom comes from Rocq's standard library or from Jasmin.
[`verification/axioms.txt`](verification/axioms.txt) counts each
theorem's axioms against Theorem 3, and [`../check.sh`](../check.sh)
checks them against these records on every run.

Theorem 3 has 27 axioms, as upstream's `it_compile_prog_to_asmP` does.
They are Rocq's primitive 63-bit integers, `PrimInt63.int` and ten
operations, with eleven specifications from the standard library,
`proof_irrelevance`, `eq_rect_eq`, and three axioms of Jasmin's
`proofs/arch/label.v` that encode code labels as machine words.

Theorems 1 and 2, Corollary 1, the simpler machines, the counterexamples,
`tail_call` and the region lemmas of `MultiExport.v` use none. Results on
Jasmin's assembly that avoid its compiler theorem use six of the 27:
`PrimInt63.int`, `PrimInt63.eqb`, `eqb_refl`, `eqb_correct`,
`encode_label` and `decode_label`. These results are `tseq_jexport`,
Theorems 4 and 5, both call-agreement lemmas and their versions for
several exports. Lemmas of Jasmin's tree on the checker's fence test use
at most the first four of these six. `fcode_fence_before` uses the six,
`armv8a_fence_dsb_isb` uses 24 of the 27, and `x86_last_fence` uses
`PrimInt63.int` and the two `waes` parameters of x86-64 named below.
Results built on the compiler theorem use all 27: `jasmin_post_link`,
`zero_window_holds`, `compiled_Hra`, and Theorem 6, for one export or
several, on any architecture or on ARMv8-A. On x86-64 Theorem 6 uses 29,
adding `waes.MixColumns` and `waes.InvMixColumns`. With these parameters
Jasmin's `proofs/lang/waes.v` describes the AES instructions.
`thm6_instance` and `thm6_clear` use these 29 and no other, and
`thm6_clear_needed` uses 26 of them.

## Hypotheses that remain

These are hypotheses of Theorem 6, listed in §6.3 and Table 3, and
declared in [`EndToEnd.v`](EndToEnd.v). None is an axiom.

Build hypotheses say that Jasmin's printing hooks return their argument,
by `print_uprogP`, `print_sprogP` and `print_linearP` as in Jasmin's own
theorems. They also say that the program compiles, `ok_xp`, and that the
export is an entry point, `ok_fn`. This entry point is compiled with
`-clear-regs`, `hcrs`, present in the output, `Hfd`, and accepted by the
checker, `Hck`.

`H_sct` assumes that the export is SCT on its own, which no verified tool
yet establishes. `Hsrc` says that valid entries meet Jasmin's precondition
and that the source run returns. `Hshape` gives each result register and
output byte its declared kind: kept, cleared, public result or secret.
`Hkind`, `Hcompat` and `Hpub` relate these kinds to the context's
labeling `G` and the entry labeling `Gin`. U1 and call agreement are
premises rather than section hypotheses. Call agreement, `call_agree`,
says that the entry states of two related steps into the box agree on
`Gin`.

`jasmin_robust_sct` also assumes `haparams`, return-address integrity
`Hra`, and frames of the printed header and tail, `Hpro` and `Htail`.
`arm_robust_sct` proves `Hra` and the frames. It assumes the shape of the
code that zeroization and clearing append, `hsz` and `hcr`, and `Hsp_kind`
declares the stack pointer kept. `x86_robust_sct` and `armv8a_robust_sct`
prove all of these. `x86_robust_sct_push` and `armv8a_robust_sct_bl` also
prove call agreement, for a context that enters the box by `call` or
`bl`, by a jump, by an indirect jump or by a taken branch. They keep two
premises on entries without a call. `enter_ctx` asks that a return of the
context to the entry and a basic instruction just before the entry keep
agreement. On ARMv8-A, `lr_keep_site` asks that x30 holds equal values in
related states at an entry that leaves data unchanged, if `Gin` makes x30
public. A termination witness `S` defines the box's exit state.
`fexport_settles` at [EndToEnd.v:184](EndToEnd.v#L184) builds one, so no
theorem is vacuous in it.

[`InstanceX86.v`](InstanceX86.v) shows that these hypotheses hold together
for one export and one context. Its export is
[`../examples/thm6-instance.jazz`](../examples/thm6-instance.jazz), 28
instructions of straight-line code once compiled to
[`../examples/thm6-instance.s`](../examples/thm6-instance.s). Its context
calls the export and observes rcx at the return site. For these, the file
proves the checker's verdict, `H_sct`, `Hsrc`, `Hshape`, `Hkind`,
`Hcompat`, `Hpub`, U1, call agreement and the invariant after the box.
Seven premises of `thm6_instance` remain, as the paper counts them. Three
are the printing identities `HpU`, `HpS` and `HpL`. `Hcompile` says that
Jasmin's compiler maps the source to this assembly, and `Hclear` that it
ran with -clear-regs for this export. `Hks` and `Hkp` say that the
source's two arguments are of kind `reg`. Rocq cannot check `Hcompile`
by computation, because Jasmin seals its types of names, `Ident.ident`
and `funname`. No closed term of type `var` or `funname` exists, and the
compiler's sets and maps do not compute on abstract names. So we wrote
source and assembly by hand from jasminc's output, up to fields that this
output does not show, over which the theorem quantifies. Jasmin's memory
is sealed as well, so `thm6_instance` holds for every memory.
`thm6_instance_run` states what a run through the box asks of one: an
aligned rip, a stack without free space and a valid slot for the return
address.

[`InstanceX86Clear.v`](InstanceX86Clear.v) does the same for an export
whose clearing matters to this context. Its export `g` is
[`../examples/thm6-clear.jazz`](../examples/thm6-clear.jazz). It returns
the exclusive or of a secret in rdi and a public value in rsi, and it
computes this value in a scratch register, which jasminc places in rcx.
Both listings are jasminc's output, and `check.sh` compares them:

```sh
jasminc -arch x86-64 -system linux -call-conv linux -clear-regs-fence \
  -check-boundary 8 -o thm6-clear.s thm6-clear.jazz
jasminc -arch x86-64 -system linux -call-conv linux \
  -o thm6-clear-noclear.s thm6-clear.jazz
```

[`thm6-clear.s`](../examples/thm6-clear.s) has 31 instructions, and
[`thm6-clear-noclear.s`](../examples/thm6-clear-noclear.s) has its first
five, after which rcx holds the exclusive or of both arguments.
`thm6_clear` has the seven premises of `thm6_instance` and one more
hypothesis on initial data, `entry_ok` at
[InstanceX86Clear.v:246](InstanceX86Clear.v#L232). It asks that rip is
aligned, the stack has no free space, and rsp is eight bytes above a
valid slot, so that the call enters the box. This hypothesis comes from
the body of `g`, which moves the secret into rcx before it overwrites
rcx. No labeling with rdi secret and rcx public types its second
instruction. So we prove U1 under an invariant, `Ic` at
[264](InstanceX86Clear.v#L250). A state satisfies it if it is an entry
state, from which a call is boxed, or holds 0 in rdi, as every exit state
of the box does because rdi is cleared. `thm6_clear_needed` has no
premise on the compiler. It runs the linked program in the real world,
for every `m` that meets `entry_ok` and every two different secrets. Both
runs are committed, and the difference is the address in rcx, with no
misspeculation. The assembly without clearing has no fence either, and
the checker rejects it, by `Hck_n` at [1130](InstanceX86Clear.v#L1051).
So this counterexample shows that the clearing is needed and says nothing
about the fence.

Every theorem quantifies over the calling convention, system-call and
veneer semantics, fallbacks where Jasmin's semantics is undefined, RSB
capacity, and the box's precondition, public part and leakage. Trusted
parts of the model are the leakage contract, the semantics of fences and
the RSB, and the printed code around each export, as §6.3 lists. The
model has one thread and no signal during a call, as in §2.4.

## Several exports at once

[`MultiExport.v`](MultiExport.v) states Theorems 5 and 6 for a list of
exports of one program. L is the union of their regions, and each export
`k` has a labeling `Gin k`, output kinds and a box. Each export carries
every single-export hypothesis, none is new, and U1 is stated once for the
list. Region lemmas show that an export's run, SCT on its own and exit
correctness do not depend on the rest of L.

## Building and records

[`../check.sh`](../check.sh) applies patch series 1 and 2 of
[`../jasmin/`](../jasmin/README.md) to upstream Jasmin `1a54c9292`, tree
`05378c160295c82011f142bbaef0920f9d02fab1`, builds both, and checks the
axioms. By hand, after `make -C proofs` in such a tree:

```sh
make JASMIN=/path/to/jasmin/proofs   # all files, then the two Assumptions files
make model                           # the twelve files that need no Jasmin
make clean
```

Rocq 9.0.1 is required, and Jasmin's `opam` file lists its other
dependencies. `_CoqProject` covers only the model files, and the
[`Makefile`](Makefile) gives the `-R` flags for the rest.

[`verification/`](verification/) records a clean build on Linux x86-64,
a Ryzen 7 7700X under WSL2 with six threads, with Rocq 9.0.1 and OCaml
4.14.2. It took 44 s with `make -j6`. The record holds its environment,
log, axioms per theorem, statements printed by `About`, a search for
unfinished proofs and axioms, and source checksums. It used the published
patches applied to upstream `1a54c92`, tree `05378c16`. For every theorem
that it covers,
[`../results/jasmin-build/series-1-2-build.txt`](../results/jasmin-build/series-1-2-build.txt)
records equal axioms on series 2 up to patch 0008, tree `3fc8c6d1`. That
record does not cover lemmas of patches 0009 and 0010.
