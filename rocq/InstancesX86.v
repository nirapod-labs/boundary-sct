(* Theorem 6 of the paper for Jasmin's x86-64 back end, for Section 6.2:
   [x86_robust_sct], and [x86_robust_sct_push], in which call agreement
   follows from the context's [call]. This file instantiates
   [EndToEnd.jasmin_robust_sct] and discharges every hypothesis that
   depends on the architecture. Its back end is [x86_extra], with
   parameters [x86_params] and their proof [x86_h_params] from
   compiler/x86_params_proof.v in Jasmin's tree. Jasmin's printer,
   pp_x86.ml, adds no header and no tail, so both frame conditions hold
   with nothing written, and its exit is [ret], [JasminEmbed.x86_xret].
   In compiler/x86_boundary_check.v, the checker's parameters make LFENCE
   its fence, accept any instructions before an export's final LFENCE,
   count no JMPI as a return and allow POPPC. Return-address integrity
   follows from [RaRun.compiled_Hra] and from the shape of code that
   zeroization and clearing append, [x86_sz_cmd_ok] and [x86_cr_cmd_ok]
   in compiler/ra_x86.v.

   Remaining hypotheses are facts about the build, the checker's verdict,
   two source assumptions, SCT on its own, labeling conditions and
   obligations of the context. Everything else is arbitrary: syscall and
   veneer semantics, the calling convention, fallbacks, the RSB capacity
   and box fields. *)

From mathcomp Require Import ssreflect ssrfun ssrbool ssrnat eqtype seq.
From Stdlib Require Import ZArith.
From Jasmin Require Import x86_decl x86_instr_decl x86_extra x86 x86_params x86_params_proof
  ra_x86 x86_boundary_check.
From Jasmin Require Import utils word wsize var label memory_model arch_decl arch_sem
  arch_extra sem_params_of_arch_extra compiler.
From Jasmin Require Import expr sem_params it_compiler_proof.
From BoundarySCT Require Boundary Machine JasminEmbed Unwinding Checker PostLink EndToEnd
  Discharge RaRun.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section X86.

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
Hypothesis ok_xp : compile_prog_to_asm x86_params cparams entries up = ok xp.
Hypothesis ok_fn : fn \in entries.
Hypothesis hcrs : clear_registers_info cparams fn <> None.
Hypothesis Hfd : get_fundef (asm_funcs xp) fn = Some fd.

Variable fbr : asmmem -> addr.
Variables (fb_dat : addr -> asmmem -> asmmem) (fb_cond : addr -> asmmem -> bool)
  (fb_tgt : addr -> asmmem -> addr).
Variable cap : nat.

Local Notation pro := ([::] : seq ((asmmem -> asmmem) * (asmmem -> seq Boundary.obs))).
Local Notation xret := (JasminEmbed.x86_xret fbr).
Local Notation fcode :=
  (Checker.fcode xp x86_jmpi_ret pro pro xret fb_dat fb_cond fb_tgt x86_is_fence).
Local Notation B := (Checker.inR xp pro pro (Checker.reach xp fn)).
Local Notation xe := (JasminEmbed.x_exit_j xp pro pro fn fd).
Local Notation c1 := (Machine.isolated fcode B).

Hypothesis Hck :
  Checker.check_export xp x86_jmpi_ret x86_is_fence x86_before_fence true fn cap = true.

Variables (pre : mstate -> bool) (pub : mstate -> seq Z)
  (xleak : seq Z -> seq Boundary.directive -> seq Boundary.obs)
  (xlen : seq Z -> seq Boundary.directive -> nat)
  (xok : seq Z -> seq Boundary.directive -> bool).

Local Notation good := (JasminEmbed.good xp pro pro fn pre).

Variable S : forall t, good t = true -> exists n, Machine.crun c1 B cap xe t n <> None.

Local Notation FX := (Checker.fexport pub xleak xlen xok S).

Hypothesis Hsrc : PostLink.src_link up xp fn fd pro pro pre.
Variables (oreg : asm_typed_reg -> Unwinding.output) (omem : seq Z -> pointer -> Unwinding.output).
Hypothesis Hshape :
  EndToEnd.src_shape_x x86_params cparams entries up pred0 pred0 pub xleak xlen xok S oreg omem.

Hypothesis H_sct : Machine.sct_isolated fcode B cap FX.

Variables (G Gin : PostLink.jlabelling).
Hypothesis Hkind : forall r o,
  PostLink.ckind x86_params cparams entries up fn fd pred0 pred0 r = Some o -> oreg r = o.
Hypothesis Hcompat : PostLink.jcompat Gin G oreg omem.
Hypothesis Hpub : forall t1 t2, good t1 = true -> good t2 = true ->
  PostLink.jagree Gin (Machine.dat t1) (Machine.dat t2) -> pub t1 = pub t2.

Variable C : addr -> option (Machine.instr asmmem).

Local Notation call_agree := (EndToEnd.call_agree pub xleak xlen xok S Gin C).

Lemma x86_Hframe m (r : asm_typed_reg) :
  ~~ pred0 r -> preserved_register r m (JasminEmbed.apply_basics pro m).
Proof. move=> _. exact: PostLink.basics_nil_frame. Qed.

Lemma x86_Hra : forall t, good t = true ->
  Checker.ra_run xp x86_jmpi_ret (JasminEmbed.endpc fn fd)
    (JasminEmbed.jentry fn fd (JasminEmbed.m0_of pro t)) [::].
Proof.
  exact: (RaRun.compiled_Hra x86_h_params print_uprogP print_sprogP print_linearP ok_xp ok_fn
            Hfd x86_sz_cmd_ok x86_cr_cmd_ok Hck Hsrc).
Qed.

(* Theorem 6 of the paper on x86-64. *)
Theorem x86_robust_sct :
  Machine.unwind_step C fcode B cap [:: FX] (EndToEnd.R_G G) ->
  call_agree (EndToEnd.R_G G) ->
  forall s1 s2 D, EndToEnd.R_G G s1 s2 ->
    Machine.exec_real C fcode B cap s1 D = Machine.exec_real C fcode B cap s2 D.
Proof.
  exact: (EndToEnd.jasmin_robust_sct x86_h_params print_uprogP print_sprogP print_linearP
            ok_xp ok_fn hcrs Hfd Hck x86_Hframe x86_Hframe Hsrc Hshape x86_Hra H_sct
            Hkind Hcompat Hpub).
Qed.

Theorem x86_robust_sct_inv (I : mstate -> Prop) :
  Machine.unwind_step C fcode B cap [:: FX] (EndToEnd.with_inv (EndToEnd.R_G G) I) ->
  call_agree (EndToEnd.with_inv (EndToEnd.R_G G) I) ->
  (forall s d s' o, I s ->
     Machine.step (Machine.link C fcode B) B cap s d = Some (s', o) ->
     Machine.boxed B [:: FX] s s' = Some FX -> I (Machine.x_post FX s')) ->
  forall s1 s2 D, EndToEnd.with_inv (EndToEnd.R_G G) I s1 s2 ->
    Machine.exec_real C fcode B cap s1 D = Machine.exec_real C fcode B cap s2 D.
Proof.
  exact: (EndToEnd.jasmin_robust_sct_inv x86_h_params print_uprogP print_sprogP print_linearP
            ok_xp ok_fn hcrs Hfd Hck x86_Hframe x86_Hframe Hsrc Hshape x86_Hra H_sct
            Hkind Hcompat Hpub).
Qed.

Theorem x86_robust_sct_push fbc :
  Discharge.push_ctx xp fn pro pro C fbc ->
  Discharge.enter_ctx G Gin C B (JasminEmbed.base xp pro pro fn) ->
  PostLink.jpubR G (ARReg ad_rsp) ->
  (forall r, PostLink.jpubR Gin r -> PostLink.jpubR G r) ->
  (forall a, PostLink.jpubM Gin a -> PostLink.jpubM G a) ->
  (forall s1 s2 save, EndToEnd.R_G G s1 s2 -> B (Machine.pc s1) = false ->
     C (Machine.pc s1) = Some (Machine.Icall save (JasminEmbed.base xp pro pro fn)) ->
     Discharge.push_ok (Machine.dat s1) = Discharge.push_ok (Machine.dat s2)) ->
  (forall a m1 m2, PostLink.jagree G m1 m2 -> ~~ Discharge.push_ok m1 ->
     PostLink.jagree Gin (fbc a m1) (fbc a m2)) ->
  Machine.unwind_step C fcode B cap [:: FX] (EndToEnd.R_G G) ->
  forall s1 s2 D, EndToEnd.R_G G s1 s2 ->
    Machine.exec_real C fcode B cap s1 D = Machine.exec_real C fcode B cap s2 D.
Proof.
  move=> Hctx Hent Hrsp HinR HinM Hsync Hfb U1.
  apply: x86_robust_sct U1 _.
  exact: (Discharge.call_agree_push_RG Hctx Hent Hrsp HinR HinM Hsync Hfb).
Qed.

End X86.
