(* Theorem 6 of the paper for Jasmin's ARMv8-A back end, for Section 6.2:
   [armv8a_robust_sct], and [armv8a_robust_sct_bl], in which call
   agreement follows from the context's [bl]. This file instantiates
   [ArmFrame.arm_robust_sct] and [ArmFrame.arm_robust_sct_bl], which state
   [EndToEnd.jasmin_robust_sct] for the printed ARMv8-A header and tail
   and discharge their frame conditions. Its back end is [armv8a_extra],
   with parameters [armv8a_params] and their proof [armv8a_h_params] from
   compiler/armv8a_params_proof.v in Jasmin's tree, and its link register
   is x30, [R30]. In compiler/armv8a_boundary_check.v, the checker's
   parameters make ISB its fence, ask for DSB SY right before every ISB
   that it checks, count a JMPI as a return exactly when its argument is
   x30, and reject POPPC. Return-address integrity follows from the shape
   of code that zeroization and clearing append, [armv8a_sz_cmd_ok] and
   [armv8a_cr_cmd_ok] in compiler/ra_armv8a.v.

   Remaining hypotheses are facts about the build, the checker's verdict,
   two source assumptions, SCT on its own, labeling conditions and
   obligations of the context. [Hshape] declares kinds for every register
   but sp. For sp, [Hsp_kind] asks for Keep, and ArmFrame.v proves that
   the export restores sp. Everything else is arbitrary: syscall and
   veneer semantics, the calling convention, fallbacks, the RSB capacity
   and box fields. *)

From mathcomp Require Import ssreflect ssrfun ssrbool ssrnat eqtype seq.
From Stdlib Require Import ZArith.
From Jasmin Require Import armv8a_decl armv8a_instr_decl armv8a_extra armv8a armv8a_params
  armv8a_params_proof ra_armv8a armv8a_boundary_check.
From Jasmin Require Import utils word wsize var label memory_model low_memory arch_decl arch_sem
  arch_extra sem_params_of_arch_extra compiler.
From Jasmin Require Import expr sem_params it_compiler_proof.
From BoundarySCT Require Boundary Machine JasminEmbed Unwinding Checker PostLink EndToEnd
  Discharge ArmFrame.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section ARMV8A.

Context {atoI : arch_toIdent} {syscall_state : Type}
  {sc_sem : syscall.syscall_sem syscall_state}
  {call_conv : calling_convention} {asm_scsem : asm_syscall_sem}
  {vregs : veneer_regs_info} {avs : asm_veneer_sem}.

Local Notation addr := Boundary.addr.
Local Notation mstate := (Machine.state asmmem).

Variable cparams : compiler_params.
Hypothesis print_uprogP : forall s p, cparams.(print_uprog) s p = p.
Hypothesis print_sprogP : forall s p, cparams.(print_sprog) s p = p.
Hypothesis print_linearP : forall s p, cparams.(print_linear) s p = p.
Variables (entries : seq funname) (up : uprog (asmop := _asmop)) (xp : asm_prog).
Variables (fn : funname) (fd : asm_fundef).
Hypothesis ok_xp : compile_prog_to_asm armv8a_params cparams entries up = ok xp.
Hypothesis ok_fn : fn \in entries.
Hypothesis hcrs : clear_registers_info cparams fn <> None.
Hypothesis Hfd : get_fundef (asm_funcs xp) fn = Some fd.

Variables (fbm : asmmem -> mem) (fbr : asmmem -> word reg_size).
Variables (fb_dat : addr -> asmmem -> asmmem) (fb_cond : addr -> asmmem -> bool)
  (fb_tgt : addr -> asmmem -> addr).
Variable cap : nat.

(* Jasmin's printer puts [str x30, [sp, #-16]!] before an export's body
   and [ldr x30, [sp], #16] with [ret] after it, as Section 6.1 of the
   paper describes. *)
Local Notation pro := (ArmFrame.arm_pro_l R30 fbm).
Local Notation tail := (ArmFrame.arm_tail_l R30 fbr).
Local Notation xret := (JasminEmbed.arm_xret R30).
Local Notation fcode :=
  (Checker.fcode xp armv8a_jmpi_ret pro tail xret fb_dat fb_cond fb_tgt armv8a_is_fence).
Local Notation B := (Checker.inR xp pro tail (Checker.reach xp fn)).
Local Notation xe := (JasminEmbed.x_exit_j xp pro tail fn fd).
Local Notation c1 := (Machine.isolated fcode B).

Hypothesis Hck :
  Checker.check_export xp armv8a_jmpi_ret armv8a_is_fence armv8a_before_fence false fn cap = true.

Variables (pre : mstate -> bool) (pub : mstate -> seq Z)
  (xleak : seq Z -> seq Boundary.directive -> seq Boundary.obs)
  (xlen : seq Z -> seq Boundary.directive -> nat)
  (xok : seq Z -> seq Boundary.directive -> bool).

Local Notation good := (JasminEmbed.good xp pro tail fn pre).

Variable S : forall t, good t = true -> exists n, Machine.crun c1 B cap xe t n <> None.

Local Notation FX := (Checker.fexport pub xleak xlen xok S).

Hypothesis Hsrc : PostLink.src_link up xp fn fd pro tail pre.
Variables (oreg : asm_typed_reg -> Unwinding.output) (omem : seq Z -> pointer -> Unwinding.output).
Hypothesis Hshape :
  ArmFrame.arm_src_shape (lr := R30) armv8a_params cparams entries up pub xleak xlen xok S
    oreg omem.
Hypothesis Hsp_kind : oreg (ARReg ad_rsp) = Unwinding.Keep.

Hypothesis H_sct : Machine.sct_isolated fcode B cap FX.

Variables (G Gin : PostLink.jlabelling).
Hypothesis Hkind : forall r o,
  PostLink.ckind armv8a_params cparams entries up fn fd ArmFrame.arm_pro_w
    (ArmFrame.arm_tail_w R30) r = Some o -> oreg r = o.
Hypothesis Hcompat : PostLink.jcompat Gin G oreg omem.
Hypothesis Hpub : forall t1 t2, good t1 = true -> good t2 = true ->
  PostLink.jagree Gin (Machine.dat t1) (Machine.dat t2) -> pub t1 = pub t2.

Variable C : addr -> option (Machine.instr asmmem).

Local Notation call_agree := (EndToEnd.call_agree pub xleak xlen xok S Gin C).

(* Theorem 6 of the paper on ARMv8-A. *)
Theorem armv8a_robust_sct :
  Machine.unwind_step C fcode B cap [:: FX] (EndToEnd.R_G G) ->
  call_agree (EndToEnd.R_G G) ->
  forall s1 s2 D, EndToEnd.R_G G s1 s2 ->
    Machine.exec_real C fcode B cap s1 D = Machine.exec_real C fcode B cap s2 D.
Proof.
  exact: (ArmFrame.arm_robust_sct armv8a_h_params print_uprogP print_sprogP print_linearP
            ok_xp ok_fn hcrs Hfd armv8a_sz_cmd_ok armv8a_cr_cmd_ok Hck Hsrc Hshape Hsp_kind
            H_sct Hkind Hcompat Hpub).
Qed.

Theorem armv8a_robust_sct_bl :
  Discharge.bl_ctx xp fn pro tail C R30 ->
  (forall r, PostLink.jpubR Gin r -> r = ARReg R30 \/ PostLink.jpubR G r) ->
  (forall a, PostLink.jpubM Gin a -> PostLink.jpubM G a) ->
  Discharge.enter_ctx G Gin C B (JasminEmbed.base xp pro tail fn) ->
  Discharge.lr_keep_site Gin C B (JasminEmbed.base xp pro tail fn) R30 (EndToEnd.R_G G) ->
  Machine.unwind_step C fcode B cap [:: FX] (EndToEnd.R_G G) ->
  forall s1 s2 D, EndToEnd.R_G G s1 s2 ->
    Machine.exec_real C fcode B cap s1 D = Machine.exec_real C fcode B cap s2 D.
Proof.
  exact: (ArmFrame.arm_robust_sct_bl armv8a_h_params print_uprogP print_sprogP print_linearP
            ok_xp ok_fn hcrs Hfd armv8a_sz_cmd_ok armv8a_cr_cmd_ok Hck Hsrc Hshape Hsp_kind
            H_sct Hkind Hcompat Hpub).
Qed.

(* In the region of an accepted export, the translation runs as a fence
   only an ISB that comes right after DSB SY. So every fence of [fcode] in
   this region is the barrier DSB SY then ISB, in the export and in each
   function that it reaches, and not only at the export's end. *)
Lemma armv8a_fence_dsb_isb a :
  B a -> fcode a = Some Machine.Ifence ->
  exists f fdf j ii ii' opts opts',
    [/\ f \in Checker.reach xp fn, get_fundef (asm_funcs xp) f = Some fdf,
        a = JasminEmbed.layout xp pro tail f j.+1,
        oseq.onth (asm_fd_body fdf) j = Some (MkAI ii (AsmOp (ARMv8A_op DSB opts) [::])) &
        oseq.onth (asm_fd_body fdf) j.+1 = Some (MkAI ii' (AsmOp (ARMv8A_op ISB opts') [::]))].
Proof.
  move=> HB Hfc.
  have [f [fdf [i [[ii' ai] [[Hf Hg Ea Ho] [Hfe _]]]]]] :=
    Checker.fcode_fence_before Hck HB Hfc.
  have [j [ii [opts [Ei Hd]]]] := armv8a_check_export_isb_paired Hck Hf Hg Ho Hfe.
  have [opts' Eai] := armv8a_is_fence_at_ISB Hfe. move: Ea Ho. rewrite Ei [ai]Eai => Ea Ho.
  by exists f, fdf, j, ii, ii', opts, opts'.
Qed.

End ARMV8A.
