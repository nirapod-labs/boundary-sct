(* Theorem 6 of the paper for several exports at once on Jasmin's x86-64
   back end, for Section 6.2: [x86_robust_sct_multi] and
   [x86_robust_sct_multi_inv], and [x86_robust_sct_multi_push] and
   [x86_robust_sct_multi_push_inv], in which call agreement follows from
   the context's [call]. Names ending in _inv are for [R_G G] restricted
   to an invariant that every box keeps.

   This file instantiates MultiExport.v with the choices of InstancesX86.v
   and derives return-address integrity for each export. Each export keeps
   its own copy of every hypothesis that InstancesX86.v leaves, and U1 is
   stated once for the whole list. *)

From mathcomp Require Import ssreflect ssrfun ssrbool ssrnat eqtype seq.
From Stdlib Require Import ZArith.
From Jasmin Require Import x86_decl x86_instr_decl x86_extra x86 x86_params x86_params_proof
  ra_x86 x86_boundary_check.
From Jasmin Require Import utils word wsize var label memory_model arch_decl arch_sem
  arch_extra sem_params_of_arch_extra compiler.
From Jasmin Require Import expr sem_params it_compiler_proof.
From BoundarySCT Require Boundary Machine JasminEmbed Unwinding Checker PostLink EndToEnd
  Discharge RaRun InstancesX86 MultiExport.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Notation addr := Boundary.addr.
Local Notation obs := Boundary.obs.

Section X86M.

Context {atoI : arch_toIdent} {syscall_state : Type}
  {sc_sem : syscall.syscall_sem syscall_state}
  {call_conv : calling_convention} {asm_scsem : asm_syscall_sem}
  {vregs : veneer_regs_info} {avs : asm_veneer_sem}.

Local Notation mstate := (Machine.state asmmem).

Variable cparams : compiler_params.
Hypothesis print_uprogP : forall s p, cparams.(print_uprog) s p = p.
Hypothesis print_sprogP : forall s p, cparams.(print_sprog) s p = p.
Hypothesis print_linearP : forall s p, cparams.(print_linear) s p = p.
Variables (entries : seq funname) (up : uprog (asmop := _asmop)) (xp : asm_prog).
Hypothesis ok_xp : compile_prog_to_asm x86_params cparams entries up = ok xp.

Variable fbr : asmmem -> addr.
Variables (fb_dat : addr -> asmmem -> asmmem) (fb_cond : addr -> asmmem -> bool)
  (fb_tgt : addr -> asmmem -> addr).
Variable cap : nat.

Local Notation pro := ([::] : seq ((asmmem -> asmmem) * (asmmem -> seq Boundary.obs))).
Local Notation xret := (JasminEmbed.x86_xret fbr).
Local Notation fcode :=
  (Checker.fcode xp x86_jmpi_ret pro pro xret fb_dat fb_cond fb_tgt x86_is_fence).

Variable K : Type.
Variable ks : seq K.
Variables (fn : K -> funname) (fd : K -> asm_fundef).
Hypothesis ok_fn : forall k, fn k \in entries.
Hypothesis hcrs : forall k, clear_registers_info cparams (fn k) <> None.
Hypothesis Hfd : forall k, get_fundef (asm_funcs xp) (fn k) = Some (fd k).
Hypothesis Hck : forall k,
  Checker.check_export xp x86_jmpi_ret x86_is_fence x86_before_fence true (fn k) cap = true.

Variables (pre : K -> mstate -> bool) (pub : K -> mstate -> seq Z)
  (xleak : K -> seq Z -> seq Boundary.directive -> seq obs)
  (xlen : K -> seq Z -> seq Boundary.directive -> nat)
  (xok : K -> seq Z -> seq Boundary.directive -> bool).

Local Notation B k := (Checker.inR xp pro pro (Checker.reach xp (fn k))).
Local Notation Lam := (Checker.inR xp pro pro (MultiExport.regions xp (map fn ks))).
Local Notation good k := (JasminEmbed.good xp pro pro (fn k) (pre k)).
Local Notation xe k := (JasminEmbed.x_exit_j xp pro pro (fn k) (fd k)).
Local Notation entry k := (JasminEmbed.base xp pro pro (fn k)).

Variable S : forall k t, good k t = true ->
  exists n, Machine.crun (Machine.isolated fcode (B k)) (B k) cap (xe k) t n <> None.

Local Notation FX k := (Checker.fexport (pub k) (xleak k) (xlen k) (xok k) (@S k)).
Local Notation FXs := (map (fun k => FX k) ks).

Hypothesis Hsrc : forall k, PostLink.src_link up xp (fn k) (fd k) pro pro (pre k).
Variables (oreg : K -> asm_typed_reg -> Unwinding.output)
  (omem : K -> seq Z -> pointer -> Unwinding.output).
Hypothesis Hshape : forall k,
  EndToEnd.src_shape_x x86_params cparams entries up pred0 pred0 (pub k) (xleak k) (xlen k)
    (xok k) (@S k) (oreg k) (omem k).
Hypothesis H_sct : forall k, Machine.sct_isolated fcode (B k) cap (FX k).

Variables (G : PostLink.jlabelling) (Gin : K -> PostLink.jlabelling).
Hypothesis Hkind : forall k r o,
  PostLink.ckind x86_params cparams entries up (fn k) (fd k) pred0 pred0 r = Some o -> oreg k r = o.
Hypothesis Hcompat : forall k, PostLink.jcompat (Gin k) G (oreg k) (omem k).
Hypothesis Hpub : forall k t1 t2, good k t1 = true -> good k t2 = true ->
  PostLink.jagree (Gin k) (Machine.dat t1) (Machine.dat t2) -> pub k t1 = pub k t2.

Variable C : addr -> option (Machine.instr asmmem).

Local Notation R_G := EndToEnd.R_G.
Local Notation with_inv := EndToEnd.with_inv.
Local Notation call_agree_multi := (MultiExport.call_agree_multi ks pub xleak xlen xok S Gin C).
Local Notation lstep := (Machine.step (Machine.link C fcode Lam) Lam cap).
Local Notation lboxed := (Machine.boxed Lam FXs).

Lemma x86_Hra_multi : forall k t, good k t = true ->
  Checker.ra_run xp x86_jmpi_ret (JasminEmbed.endpc (fn k) (fd k))
    (JasminEmbed.jentry (fn k) (fd k) (JasminEmbed.m0_of pro t)) [::].
Proof.
  move=> k.
  exact: (RaRun.compiled_Hra x86_h_params print_uprogP print_sprogP print_linearP ok_xp
            (@ok_fn k) (@Hfd k) x86_sz_cmd_ok x86_cr_cmd_ok (@Hck k) (@Hsrc k)).
Qed.

Theorem x86_robust_sct_multi :
  Machine.unwind_step C fcode Lam cap FXs (R_G G) ->
  call_agree_multi (R_G G) ->
  forall s1 s2 D, R_G G s1 s2 ->
    Machine.exec_real C fcode Lam cap s1 D = Machine.exec_real C fcode Lam cap s2 D.
Proof.
  exact: (MultiExport.jasmin_robust_sct_multi x86_h_params print_uprogP print_sprogP
            print_linearP ok_xp InstancesX86.x86_Hframe InstancesX86.x86_Hframe ok_fn hcrs Hfd
            Hck Hsrc Hshape x86_Hra_multi H_sct Hkind Hcompat Hpub).
Qed.

Theorem x86_robust_sct_multi_inv (I : mstate -> Prop) :
  Machine.unwind_step C fcode Lam cap FXs (with_inv (R_G G) I) ->
  call_agree_multi (with_inv (R_G G) I) ->
  (forall k, List.In k ks -> forall s d s' o, I s -> lstep s d = Some (s', o) ->
     lboxed s s' = Some (FX k) -> I (Machine.x_post (FX k) s')) ->
  forall s1 s2 D, with_inv (R_G G) I s1 s2 ->
    Machine.exec_real C fcode Lam cap s1 D = Machine.exec_real C fcode Lam cap s2 D.
Proof.
  exact: (MultiExport.jasmin_robust_sct_multi_inv x86_h_params print_uprogP print_sprogP
            print_linearP ok_xp InstancesX86.x86_Hframe InstancesX86.x86_Hframe ok_fn hcrs Hfd
            Hck Hsrc Hshape x86_Hra_multi H_sct Hkind Hcompat Hpub).
Qed.

Theorem x86_robust_sct_multi_push fbc :
  MultiExport.push_ctx_multi xp pro pro ks fn C fbc ->
  MultiExport.enter_ctx_multi xp pro pro ks fn G Gin C ->
  PostLink.jpubR G (ARReg ad_rsp) ->
  (forall k, List.In k ks -> forall r, PostLink.jpubR (Gin k) r -> PostLink.jpubR G r) ->
  (forall k, List.In k ks -> forall a, PostLink.jpubM (Gin k) a -> PostLink.jpubM G a) ->
  (forall k, List.In k ks -> forall s1 s2 save, R_G G s1 s2 -> Lam (Machine.pc s1) = false ->
     C (Machine.pc s1) = Some (Machine.Icall save (entry k)) ->
     Discharge.push_ok (Machine.dat s1) = Discharge.push_ok (Machine.dat s2)) ->
  (forall k, List.In k ks -> forall a m1 m2, PostLink.jagree G m1 m2 ->
     ~~ Discharge.push_ok m1 -> PostLink.jagree (Gin k) (fbc a m1) (fbc a m2)) ->
  Machine.unwind_step C fcode Lam cap FXs (R_G G) ->
  forall s1 s2 D, R_G G s1 s2 ->
    Machine.exec_real C fcode Lam cap s1 D = Machine.exec_real C fcode Lam cap s2 D.
Proof.
  move=> Hctx Hent Hrsp HinR HinM Hsync Hfb U1.
  apply: x86_robust_sct_multi U1 _.
  exact: (MultiExport.call_agree_multi_push_RG Hctx Hent Hrsp HinR HinM Hsync Hfb).
Qed.

Theorem x86_robust_sct_multi_push_inv (I : mstate -> Prop) fbc :
  MultiExport.push_ctx_multi xp pro pro ks fn C fbc ->
  MultiExport.enter_ctx_multi xp pro pro ks fn G Gin C ->
  PostLink.jpubR G (ARReg ad_rsp) ->
  (forall k, List.In k ks -> forall r, PostLink.jpubR (Gin k) r -> PostLink.jpubR G r) ->
  (forall k, List.In k ks -> forall a, PostLink.jpubM (Gin k) a -> PostLink.jpubM G a) ->
  (forall k, List.In k ks -> forall s save, I s -> Lam (Machine.pc s) = false ->
     C (Machine.pc s) = Some (Machine.Icall save (entry k)) ->
     Discharge.push_ok (Machine.dat s)) ->
  Machine.unwind_step C fcode Lam cap FXs (with_inv (R_G G) I) ->
  (forall k, List.In k ks -> forall s d s' o, I s -> lstep s d = Some (s', o) ->
     lboxed s s' = Some (FX k) -> I (Machine.x_post (FX k) s')) ->
  forall s1 s2 D, with_inv (R_G G) I s1 s2 ->
    Machine.exec_real C fcode Lam cap s1 D = Machine.exec_real C fcode Lam cap s2 D.
Proof.
  move=> Hctx Hent Hrsp HinR HinM Hok U1 Hinv.
  apply: (x86_robust_sct_multi_inv U1 _ Hinv).
  exact: (MultiExport.call_agree_multi_push_inv Hctx Hent Hrsp HinR HinM Hok).
Qed.

End X86M.

