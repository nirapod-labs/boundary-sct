(* Theorem 6 of the paper for several exports at once on ARMv8-A, for
   Section 6.2, in two steps, as ArmFrame.v and InstancesArm.v take them
   for one export. Section ARMM instantiates MultiExport.v with the
   printed ARMv8-A header and tail, for any architecture. It discharges
   both frame conditions and, for each export, return-address integrity
   and the declared kind of sp, in [arm_robust_sct_multi] and its
   variants. Section ARMV8AM fixes Jasmin's ARMv8-A back end as
   InstancesArm.v does, in [armv8a_robust_sct_multi] and its variants.
   Jasmin's ARMv8-A files are imported after Section ARMM, which does not
   depend on them.

   Names ending in _inv are for [R_G G] restricted to an invariant that
   every box keeps, and names ending in _bl derive call agreement from the
   context's [bl]. Each export keeps its own copy of every hypothesis that
   InstancesArm.v leaves, and U1 is stated once for the whole list. *)

From mathcomp Require Import ssreflect ssrfun ssrbool ssrnat eqtype seq.
From Stdlib Require Import ZArith.
From Jasmin Require Import utils word wsize var label memory_model low_memory arch_decl arch_sem
  arch_extra sem_params_of_arch_extra compiler.
From Jasmin Require Import expr sem_params it_compiler_proof ra_passes.
From Jasmin Require arch_params arch_params_proof.
From BoundarySCT Require Boundary Machine JasminEmbed Unwinding Checker PostLink EndToEnd
  Discharge RaRun ArmFrame MultiExport.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Notation addr := Boundary.addr.
Local Notation obs := Boundary.obs.

Section ARMM.

Context {reg regx xreg rflag cond asm_op extra_op syscall_state : Type}
  {sc_sem : syscall.syscall_sem syscall_state}
  {asm_e : asm_extra reg regx xreg rflag cond asm_op extra_op}
  {call_conv : calling_convention} {asm_scsem : asm_syscall_sem}
  {vregs : veneer_regs_info} {avs : asm_veneer_sem}.

Local Notation mstate := (Machine.state asmmem).

Variables (lr : reg_t) (fbm : asmmem -> mem) (fbr : asmmem -> word reg_size).

Variable aparams : arch_params.architecture_params.
Hypothesis haparams : arch_params_proof.h_architecture_params aparams.
Variable cparams : compiler_params.
Hypothesis print_uprogP : forall s p, cparams.(print_uprog) s p = p.
Hypothesis print_sprogP : forall s p, cparams.(print_sprog) s p = p.
Hypothesis print_linearP : forall s p, cparams.(print_linear) s p = p.
Variables (entries : seq funname) (up : uprog (asmop := _asmop)) (xp : asm_prog).
Hypothesis ok_xp : compile_prog_to_asm aparams cparams entries up = ok xp.

Hypothesis hsz : sz_cmd_ok (arch_params.ap_szp aparams).
Hypothesis hcr : cr_cmd_ok (arch_params.ap_crp aparams).

Variable jmpi_ret : asm_arg -> bool.
Variables (fb_dat : addr -> asmmem -> asmmem) (fb_cond : addr -> asmmem -> bool)
  (fb_tgt : addr -> asmmem -> addr).
Variables (is_fence : asm_i_r -> bool) (before_fence : asm_code -> bool)
  (allow_poppc : bool) (cap : nat).

Local Notation pro := (ArmFrame.arm_pro_l lr fbm).
Local Notation tail := (ArmFrame.arm_tail_l lr fbr).
Local Notation xret := (JasminEmbed.arm_xret lr).
Local Notation fcode := (Checker.fcode xp jmpi_ret pro tail xret fb_dat fb_cond fb_tgt is_fence).

Variable K : Type.
Variable ks : seq K.
Variables (fn : K -> funname) (fd : K -> asm_fundef).
Hypothesis ok_fn : forall k, fn k \in entries.
Hypothesis hcrs : forall k, clear_registers_info cparams (fn k) <> None.
Hypothesis Hfd : forall k, get_fundef (asm_funcs xp) (fn k) = Some (fd k).
Hypothesis Hck : forall k,
  Checker.check_export xp jmpi_ret is_fence before_fence allow_poppc (fn k) cap = true.

Variables (pre : K -> mstate -> bool) (pub : K -> mstate -> seq Z)
  (xleak : K -> seq Z -> seq Boundary.directive -> seq obs)
  (xlen : K -> seq Z -> seq Boundary.directive -> nat)
  (xok : K -> seq Z -> seq Boundary.directive -> bool).

Local Notation B k := (Checker.inR xp pro tail (Checker.reach xp (fn k))).
Local Notation Lam := (Checker.inR xp pro tail (MultiExport.regions xp (map fn ks))).
Local Notation good k := (JasminEmbed.good xp pro tail (fn k) (pre k)).
Local Notation xe k := (JasminEmbed.x_exit_j xp pro tail (fn k) (fd k)).

Variable S : forall k t, good k t = true ->
  exists n, Machine.crun (Machine.isolated fcode (B k)) (B k) cap (xe k) t n <> None.

Local Notation FX k := (Checker.fexport (pub k) (xleak k) (xlen k) (xok k) (@S k)).
Local Notation FXs := (map (fun k => FX k) ks).

Hypothesis Hsrc : forall k, PostLink.src_link up xp (fn k) (fd k) pro tail (pre k).
Variables (oreg : K -> asm_typed_reg -> Unwinding.output)
  (omem : K -> seq Z -> pointer -> Unwinding.output).
Hypothesis Hshape : forall k,
  ArmFrame.arm_src_shape (lr := lr) aparams cparams entries up (pub k) (xleak k) (xlen k) (xok k)
    (@S k) (oreg k) (omem k).
Hypothesis Hsp_kind : forall k, oreg k (ARReg ad_rsp) = Unwinding.Keep.
Hypothesis H_sct : forall k, Machine.sct_isolated fcode (B k) cap (FX k).

Variables (G : PostLink.jlabelling) (Gin : K -> PostLink.jlabelling).
Hypothesis Hkind : forall k r o,
  PostLink.ckind aparams cparams entries up (fn k) (fd k) ArmFrame.arm_pro_w
    (ArmFrame.arm_tail_w lr) r = Some o -> oreg k r = o.
Hypothesis Hcompat : forall k, PostLink.jcompat (Gin k) G (oreg k) (omem k).
Hypothesis Hpub : forall k t1 t2, good k t1 = true -> good k t2 = true ->
  PostLink.jagree (Gin k) (Machine.dat t1) (Machine.dat t2) -> pub k t1 = pub k t2.

Variable C : addr -> option (Machine.instr asmmem).

Local Notation R_G := EndToEnd.R_G.
Local Notation with_inv := EndToEnd.with_inv.
Local Notation call_agree_multi := (MultiExport.call_agree_multi ks pub xleak xlen xok S Gin C).
Local Notation lstep := (Machine.step (Machine.link C fcode Lam) Lam cap).
Local Notation lboxed := (Machine.boxed Lam FXs).

Lemma arm_Hra_multi : forall k t, good k t = true ->
  Checker.ra_run xp jmpi_ret (JasminEmbed.endpc (fn k) (fd k))
    (JasminEmbed.jentry (fn k) (fd k) (JasminEmbed.m0_of pro t)) [::].
Proof.
  move=> k.
  exact: (ArmFrame.arm_Hra haparams print_uprogP print_sprogP print_linearP ok_xp (@ok_fn k)
            (@Hfd k) hsz hcr (@Hck k) (@Hsrc k)).
Qed.

Lemma arm_src_shape_multi : forall k,
  EndToEnd.src_shape_x aparams cparams entries up ArmFrame.arm_pro_w (ArmFrame.arm_tail_w lr)
    (pub k) (xleak k) (xlen k) (xok k) (@S k) (oreg k) (omem k).
Proof.
  move=> k.
  exact: (ArmFrame.arm_src_shape_x haparams print_uprogP print_sprogP print_linearP ok_xp
            (@ok_fn k) (@hcrs k) (@Hfd k) hsz hcr (@Hck k) (@Hsrc k) (@Hshape k) (@Hsp_kind k)).
Qed.

Theorem arm_robust_sct_multi :
  Machine.unwind_step C fcode Lam cap FXs (R_G G) ->
  call_agree_multi (R_G G) ->
  forall s1 s2 D, R_G G s1 s2 ->
    Machine.exec_real C fcode Lam cap s1 D = Machine.exec_real C fcode Lam cap s2 D.
Proof.
  exact: (MultiExport.jasmin_robust_sct_multi haparams print_uprogP print_sprogP print_linearP
            ok_xp (ArmFrame.arm_Hpro lr fbm) (ArmFrame.arm_Htail fbr) ok_fn hcrs Hfd Hck Hsrc
            arm_src_shape_multi arm_Hra_multi H_sct Hkind Hcompat Hpub).
Qed.

Theorem arm_robust_sct_multi_inv (I : mstate -> Prop) :
  Machine.unwind_step C fcode Lam cap FXs (with_inv (R_G G) I) ->
  call_agree_multi (with_inv (R_G G) I) ->
  (forall k, List.In k ks -> forall s d s' o, I s -> lstep s d = Some (s', o) ->
     lboxed s s' = Some (FX k) -> I (Machine.x_post (FX k) s')) ->
  forall s1 s2 D, with_inv (R_G G) I s1 s2 ->
    Machine.exec_real C fcode Lam cap s1 D = Machine.exec_real C fcode Lam cap s2 D.
Proof.
  exact: (MultiExport.jasmin_robust_sct_multi_inv haparams print_uprogP print_sprogP
            print_linearP ok_xp (ArmFrame.arm_Hpro lr fbm) (ArmFrame.arm_Htail fbr) ok_fn hcrs
            Hfd Hck Hsrc arm_src_shape_multi arm_Hra_multi H_sct Hkind Hcompat Hpub).
Qed.

Theorem arm_robust_sct_multi_bl :
  MultiExport.bl_ctx_multi xp pro tail ks fn C lr ->
  (forall k, List.In k ks -> forall r, PostLink.jpubR (Gin k) r -> r = ARReg lr \/ PostLink.jpubR G r) ->
  (forall k, List.In k ks -> forall a, PostLink.jpubM (Gin k) a -> PostLink.jpubM G a) ->
  MultiExport.enter_ctx_multi xp pro tail ks fn G Gin C ->
  MultiExport.lr_keep_site_multi xp pro tail ks fn Gin C lr (R_G G) ->
  Machine.unwind_step C fcode Lam cap FXs (R_G G) ->
  forall s1 s2 D, R_G G s1 s2 ->
    Machine.exec_real C fcode Lam cap s1 D = Machine.exec_real C fcode Lam cap s2 D.
Proof.
  move=> Hbl HinR HinM Hent Hlr U1.
  apply: arm_robust_sct_multi U1 _.
  exact: (MultiExport.call_agree_multi_bl (R := R_G G) (fun _ _ H => H) Hbl HinR HinM Hent Hlr).
Qed.

Theorem arm_robust_sct_multi_inv_bl (I : mstate -> Prop) :
  MultiExport.bl_ctx_multi xp pro tail ks fn C lr ->
  (forall k, List.In k ks -> forall r, PostLink.jpubR (Gin k) r -> r = ARReg lr \/ PostLink.jpubR G r) ->
  (forall k, List.In k ks -> forall a, PostLink.jpubM (Gin k) a -> PostLink.jpubM G a) ->
  MultiExport.enter_ctx_multi xp pro tail ks fn G Gin C ->
  MultiExport.lr_keep_site_multi xp pro tail ks fn Gin C lr (with_inv (R_G G) I) ->
  Machine.unwind_step C fcode Lam cap FXs (with_inv (R_G G) I) ->
  (forall k, List.In k ks -> forall s d s' o, I s -> lstep s d = Some (s', o) ->
     lboxed s s' = Some (FX k) -> I (Machine.x_post (FX k) s')) ->
  forall s1 s2 D, with_inv (R_G G) I s1 s2 ->
    Machine.exec_real C fcode Lam cap s1 D = Machine.exec_real C fcode Lam cap s2 D.
Proof.
  move=> Hbl HinR HinM Hent Hlr U1 Hinv.
  apply: (arm_robust_sct_multi_inv U1 _ Hinv).
  exact: (MultiExport.call_agree_multi_bl (fun s1 s2 (H : with_inv (R_G G) I s1 s2) => proj1 H)
            Hbl HinR HinM Hent Hlr).
Qed.

End ARMM.

From Jasmin Require Import armv8a_decl armv8a_instr_decl armv8a_extra armv8a armv8a_params
  armv8a_params_proof ra_armv8a armv8a_boundary_check.

Section ARMV8AM.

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
Hypothesis ok_xp : compile_prog_to_asm armv8a_params cparams entries up = ok xp.

Variables (fbm : asmmem -> mem) (fbr : asmmem -> word reg_size).
Variables (fb_dat : addr -> asmmem -> asmmem) (fb_cond : addr -> asmmem -> bool)
  (fb_tgt : addr -> asmmem -> addr).
Variable cap : nat.

Local Notation pro := (ArmFrame.arm_pro_l R30 fbm).
Local Notation tail := (ArmFrame.arm_tail_l R30 fbr).
Local Notation xret := (JasminEmbed.arm_xret R30).
Local Notation fcode :=
  (Checker.fcode xp armv8a_jmpi_ret pro tail xret fb_dat fb_cond fb_tgt armv8a_is_fence).

Variable K : Type.
Variable ks : seq K.
Variables (fn : K -> funname) (fd : K -> asm_fundef).
Hypothesis ok_fn : forall k, fn k \in entries.
Hypothesis hcrs : forall k, clear_registers_info cparams (fn k) <> None.
Hypothesis Hfd : forall k, get_fundef (asm_funcs xp) (fn k) = Some (fd k).
Hypothesis Hck : forall k,
  Checker.check_export xp armv8a_jmpi_ret armv8a_is_fence armv8a_before_fence false (fn k) cap = true.

Variables (pre : K -> mstate -> bool) (pub : K -> mstate -> seq Z)
  (xleak : K -> seq Z -> seq Boundary.directive -> seq obs)
  (xlen : K -> seq Z -> seq Boundary.directive -> nat)
  (xok : K -> seq Z -> seq Boundary.directive -> bool).

Local Notation B k := (Checker.inR xp pro tail (Checker.reach xp (fn k))).
Local Notation Lam := (Checker.inR xp pro tail (MultiExport.regions xp (map fn ks))).
Local Notation good k := (JasminEmbed.good xp pro tail (fn k) (pre k)).
Local Notation xe k := (JasminEmbed.x_exit_j xp pro tail (fn k) (fd k)).

Variable S : forall k t, good k t = true ->
  exists n, Machine.crun (Machine.isolated fcode (B k)) (B k) cap (xe k) t n <> None.

Local Notation FX k := (Checker.fexport (pub k) (xleak k) (xlen k) (xok k) (@S k)).
Local Notation FXs := (map (fun k => FX k) ks).

Hypothesis Hsrc : forall k, PostLink.src_link up xp (fn k) (fd k) pro tail (pre k).
Variables (oreg : K -> asm_typed_reg -> Unwinding.output)
  (omem : K -> seq Z -> pointer -> Unwinding.output).
Hypothesis Hshape : forall k,
  ArmFrame.arm_src_shape (lr := R30) armv8a_params cparams entries up (pub k) (xleak k)
    (xlen k) (xok k) (@S k) (oreg k) (omem k).
Hypothesis Hsp_kind : forall k, oreg k (ARReg ad_rsp) = Unwinding.Keep.
Hypothesis H_sct : forall k, Machine.sct_isolated fcode (B k) cap (FX k).

Variables (G : PostLink.jlabelling) (Gin : K -> PostLink.jlabelling).
Hypothesis Hkind : forall k r o,
  PostLink.ckind armv8a_params cparams entries up (fn k) (fd k) ArmFrame.arm_pro_w
    (ArmFrame.arm_tail_w R30) r = Some o -> oreg k r = o.
Hypothesis Hcompat : forall k, PostLink.jcompat (Gin k) G (oreg k) (omem k).
Hypothesis Hpub : forall k t1 t2, good k t1 = true -> good k t2 = true ->
  PostLink.jagree (Gin k) (Machine.dat t1) (Machine.dat t2) -> pub k t1 = pub k t2.

Variable C : addr -> option (Machine.instr asmmem).

Local Notation R_G := EndToEnd.R_G.
Local Notation with_inv := EndToEnd.with_inv.
Local Notation call_agree_multi := (MultiExport.call_agree_multi ks pub xleak xlen xok S Gin C).
Local Notation lstep := (Machine.step (Machine.link C fcode Lam) Lam cap).
Local Notation lboxed := (Machine.boxed Lam FXs).

Theorem armv8a_robust_sct_multi :
  Machine.unwind_step C fcode Lam cap FXs (R_G G) ->
  call_agree_multi (R_G G) ->
  forall s1 s2 D, R_G G s1 s2 ->
    Machine.exec_real C fcode Lam cap s1 D = Machine.exec_real C fcode Lam cap s2 D.
Proof.
  exact: (arm_robust_sct_multi armv8a_h_params print_uprogP print_sprogP print_linearP ok_xp
            armv8a_sz_cmd_ok armv8a_cr_cmd_ok ok_fn hcrs Hfd Hck Hsrc Hshape Hsp_kind H_sct
            Hkind Hcompat Hpub).
Qed.

Theorem armv8a_robust_sct_multi_inv (I : mstate -> Prop) :
  Machine.unwind_step C fcode Lam cap FXs (with_inv (R_G G) I) ->
  call_agree_multi (with_inv (R_G G) I) ->
  (forall k, List.In k ks -> forall s d s' o, I s -> lstep s d = Some (s', o) ->
     lboxed s s' = Some (FX k) -> I (Machine.x_post (FX k) s')) ->
  forall s1 s2 D, with_inv (R_G G) I s1 s2 ->
    Machine.exec_real C fcode Lam cap s1 D = Machine.exec_real C fcode Lam cap s2 D.
Proof.
  exact: (arm_robust_sct_multi_inv armv8a_h_params print_uprogP print_sprogP print_linearP
            ok_xp armv8a_sz_cmd_ok armv8a_cr_cmd_ok ok_fn hcrs Hfd Hck Hsrc Hshape Hsp_kind
            H_sct Hkind Hcompat Hpub).
Qed.

Theorem armv8a_robust_sct_multi_bl :
  MultiExport.bl_ctx_multi xp pro tail ks fn C R30 ->
  (forall k, List.In k ks -> forall r, PostLink.jpubR (Gin k) r -> r = ARReg R30 \/ PostLink.jpubR G r) ->
  (forall k, List.In k ks -> forall a, PostLink.jpubM (Gin k) a -> PostLink.jpubM G a) ->
  MultiExport.enter_ctx_multi xp pro tail ks fn G Gin C ->
  MultiExport.lr_keep_site_multi xp pro tail ks fn Gin C R30 (R_G G) ->
  Machine.unwind_step C fcode Lam cap FXs (R_G G) ->
  forall s1 s2 D, R_G G s1 s2 ->
    Machine.exec_real C fcode Lam cap s1 D = Machine.exec_real C fcode Lam cap s2 D.
Proof.
  exact: (arm_robust_sct_multi_bl armv8a_h_params print_uprogP print_sprogP print_linearP
            ok_xp armv8a_sz_cmd_ok armv8a_cr_cmd_ok ok_fn hcrs Hfd Hck Hsrc Hshape Hsp_kind
            H_sct Hkind Hcompat Hpub).
Qed.

Theorem armv8a_robust_sct_multi_inv_bl (I : mstate -> Prop) :
  MultiExport.bl_ctx_multi xp pro tail ks fn C R30 ->
  (forall k, List.In k ks -> forall r, PostLink.jpubR (Gin k) r -> r = ARReg R30 \/ PostLink.jpubR G r) ->
  (forall k, List.In k ks -> forall a, PostLink.jpubM (Gin k) a -> PostLink.jpubM G a) ->
  MultiExport.enter_ctx_multi xp pro tail ks fn G Gin C ->
  MultiExport.lr_keep_site_multi xp pro tail ks fn Gin C R30 (with_inv (R_G G) I) ->
  Machine.unwind_step C fcode Lam cap FXs (with_inv (R_G G) I) ->
  (forall k, List.In k ks -> forall s d s' o, I s -> lstep s d = Some (s', o) ->
     lboxed s s' = Some (FX k) -> I (Machine.x_post (FX k) s')) ->
  forall s1 s2 D, with_inv (R_G G) I s1 s2 ->
    Machine.exec_real C fcode Lam cap s1 D = Machine.exec_real C fcode Lam cap s2 D.
Proof.
  exact: (arm_robust_sct_multi_inv_bl armv8a_h_params print_uprogP print_sprogP print_linearP
            ok_xp armv8a_sz_cmd_ok armv8a_cr_cmd_ok ok_fn hcrs Hfd Hck Hsrc Hshape Hsp_kind
            H_sct Hkind Hcompat Hpub).
Qed.

End ARMV8AM.
