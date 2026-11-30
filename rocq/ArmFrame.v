(* Frame conditions of the printed ARMv8-A header and tail, and the
   end-to-end theorems for an export printed with them, for Sections 6.1
   and 6.2 of the paper.

   Jasmin's ARMv8-A printer, pp_arm_v8a.ml, puts [str x30, [sp, #-16]!]
   before an export's body and [ldr x30, [sp], #16] and [ret] after it.
   JasminEmbed.v models them as [arm_pro], [arm_tail] and [arm_xret], for
   a link register [lr], which is x30, [R30], on ARMv8-A. Section ARM
   proves that this header writes no register but sp, and that this tail
   writes no register but sp and x30 and no memory, in [arm_Hpro],
   [arm_Htail] and [arm_Htail_mem]. These facts hold for every state and
   every fallback. Where an access fails, the model supplies only the
   memory after a store, [fbm], or a loaded word, [fbr], and sp moves as
   printed. Section WHOLE shows that a fallback for the whole data would
   break them. Section WINDOW shows that the saved slot lies outside the
   zeroized window.

   Section INST states EndToEnd.v's theorems for this header and tail,
   with frame conditions, return-address integrity and sp's kind
   discharged. Since sp is the same after the box as at the entry, by
   [arm_xpost_sp], its kind is Keep. x30's kind after the box stays a
   hypothesis, [arm_src_shape]. These theorems, among them
   [arm_robust_sct] and [arm_robust_sct_bl], are generic in the back end,
   and InstancesArm.v fixes Jasmin's ARMv8-A back end and x30. *)

From mathcomp Require Import ssreflect ssrfun ssrbool ssrnat eqtype seq fintype finfun ssralg.
From Stdlib Require Import ZArith Lia.
From Jasmin Require Import utils word wsize var label memory_model low_memory arch_decl arch_sem
  arch_extra sem_params_of_arch_extra compiler.
From Jasmin Require Import expr sem_params it_compiler_proof ra_passes.
From Jasmin Require arch_params arch_params_proof asm_gen_proof.
From BoundarySCT Require Boundary Machine JasminEmbed Unwinding Checker PostLink EndToEnd
  Discharge ZeroWindow RaRun.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Notation addr := Boundary.addr.
Local Notation obs := Boundary.obs.

Lemma dat_mk (Dt : Type) (a : addr) (d : Dt) (b : bool) (r : seq addr) :
  Machine.dat (Machine.mkState a d b r) = d.
Proof. by []. Qed.

Lemma out_ok_keep (p : seq Z) (v w : Z) : w = v -> Unwinding.out_ok Unwinding.Keep p v w.
Proof. by []. Qed.

Section WRITE.

Context {reg regx xreg rflag cond asm_op extra_op syscall_state : Type}
  {sc_sem : syscall.syscall_sem syscall_state}
  {asm_e : asm_extra reg regx xreg rflag cond asm_op extra_op}.

Lemma wr_same (r : reg_t) sz (w : word sz) (m : asmmem) :
  asm_reg (mem_write_reg MSB_CLEAR r w m) r = zero_extend reg_size w.
Proof. by rewrite /mem_write_reg /RegMap.set /FinMap.set /= ffunE eqxx asm_gen_proof.word_extend_CLEAR. Qed.

Lemma wr_other (r : reg_t) sz (w : word sz) (m : asmmem) x :
  x <> r -> asm_reg (mem_write_reg MSB_CLEAR r w m) x = asm_reg m x.
Proof. move=> hx. rewrite /mem_write_reg /RegMap.set /FinMap.set /= ffunE. by case: eqP. Qed.

Lemma wr_mem (r : reg_t) sz (w : word sz) (m : asmmem) :
  asm_mem (mem_write_reg MSB_CLEAR r w m) = asm_mem m.
Proof. by []. Qed.

Lemma wr_regx (r : reg_t) sz (w : word sz) (m : asmmem) :
  asm_regx (mem_write_reg MSB_CLEAR r w m) = asm_regx m.
Proof. by []. Qed.

Lemma wr_xreg (r : reg_t) sz (w : word sz) (m : asmmem) :
  asm_xreg (mem_write_reg MSB_CLEAR r w m) = asm_xreg m.
Proof. by []. Qed.

Lemma wr_flag (r : reg_t) sz (w : word sz) (m : asmmem) :
  asm_flag (mem_write_reg MSB_CLEAR r w m) = asm_flag m.
Proof. by []. Qed.

Lemma rval_sp (m : asmmem) : PostLink.rval m (ARReg ad_rsp) = wunsigned (asm_reg m ad_rsp).
Proof. by []. Qed.

End WRITE.

Section ARM.

Context {reg regx xreg rflag cond asm_op extra_op syscall_state : Type}
  {sc_sem : syscall.syscall_sem syscall_state}
  {asm_e : asm_extra reg regx xreg rflag cond asm_op extra_op}.

Variables (lr : reg_t) (fbm : asmmem -> mem) (fbr : asmmem -> word reg_size).

Definition arm_pro_l := [:: JasminEmbed.arm_pro lr fbm].
Definition arm_tail_l := [:: JasminEmbed.arm_tail lr fbr].

Definition arm_pro_w : pred asm_typed_reg := fun r => r == ARReg ad_rsp.
Definition arm_tail_w : pred asm_typed_reg := fun r => (r == ARReg ad_rsp) || (r == ARReg lr).

Local Notation hdr := (JasminEmbed.apply_basics arm_pro_l).
Local Notation tl := (JasminEmbed.apply_basics arm_tail_l).

Lemma hdr_eq m :
  hdr m = mem_write_reg MSB_CLEAR ad_rsp (asm_reg m ad_rsp - wrepr Uptr 16)%R
            (JasminEmbed.arm_store lr fbm m).
Proof. by []. Qed.

Lemma tl_eq m :
  tl m = mem_write_reg MSB_CLEAR ad_rsp (asm_reg m ad_rsp + wrepr Uptr 16)%R
           (mem_write_reg MSB_CLEAR lr (JasminEmbed.arm_load fbr m) m).
Proof. by []. Qed.

Lemma arm_store_regs m :
  [/\ asm_reg (JasminEmbed.arm_store lr fbm m) = asm_reg m,
      asm_regx (JasminEmbed.arm_store lr fbm m) = asm_regx m,
      asm_xreg (JasminEmbed.arm_store lr fbm m) = asm_xreg m
    & asm_flag (JasminEmbed.arm_store lr fbm m) = asm_flag m].
Proof.
  rewrite /JasminEmbed.arm_store /mem_write_mem /JasminEmbed.set_mem /=.
  by case: write => [mm | e] /=.
Qed.

Lemma arm_pro_spec m :
  [/\ asm_reg (hdr m) ad_rsp = (asm_reg m ad_rsp - wrepr Uptr 16)%R,
      forall x, x <> ad_rsp -> asm_reg (hdr m) x = asm_reg m x,
      asm_regx (hdr m) = asm_regx m,
      asm_xreg (hdr m) = asm_xreg m
    & asm_flag (hdr m) = asm_flag m].
Proof.
  rewrite hdr_eq.
  have [R1 RX1 XX1 F1] := arm_store_regs m.
  split.
  - by rewrite wr_same zero_extend_u.
  - move=> x hx. by rewrite wr_other // R1.
  - by rewrite wr_regx RX1.
  - by rewrite wr_xreg XX1.
  - by rewrite wr_flag F1.
Qed.

Lemma arm_pro_sp m : asm_reg (hdr m) ad_rsp = (asm_reg m ad_rsp - wrepr Uptr 16)%R.
Proof. by case: (arm_pro_spec m). Qed.

Lemma arm_pro_store m mm :
  write (asm_mem m) Aligned (asm_reg m ad_rsp - wrepr Uptr 16)%R (asm_reg m lr) = ok mm ->
  asm_mem (hdr m) = mm /\
  read mm Aligned (asm_reg m ad_rsp - wrepr Uptr 16)%R reg_size = ok (asm_reg m lr).
Proof.
  move=> Hw. split; last exact: writeP_eq Hw.
  rewrite hdr_eq wr_mem.
  by rewrite /JasminEmbed.arm_store /mem_write_mem /= Hw.
Qed.

Lemma arm_tail_spec m :
  [/\ asm_reg (tl m) ad_rsp = (asm_reg m ad_rsp + wrepr Uptr 16)%R,
      forall x, x <> ad_rsp -> x <> lr -> asm_reg (tl m) x = asm_reg m x,
      asm_mem (tl m) = asm_mem m,
      asm_regx (tl m) = asm_regx m,
      asm_xreg (tl m) = asm_xreg m
    & asm_flag (tl m) = asm_flag m].
Proof.
  rewrite tl_eq. split.
  - by rewrite wr_same zero_extend_u.
  - move=> x h1 h2. by rewrite wr_other // wr_other.
  - by rewrite !wr_mem.
  - by rewrite !wr_regx.
  - by rewrite !wr_xreg.
  - by rewrite !wr_flag.
Qed.

Lemma arm_tail_sp m : asm_reg (tl m) ad_rsp = (asm_reg m ad_rsp + wrepr Uptr 16)%R.
Proof. by case: (arm_tail_spec m). Qed.

Lemma arm_tail_load m v :
  lr <> ad_rsp ->
  read (asm_mem m) Aligned (asm_reg m ad_rsp : pointer) reg_size = ok v ->
  asm_reg (tl m) lr = v.
Proof.
  move=> hne Hr. rewrite tl_eq wr_other // wr_same /JasminEmbed.arm_load /= Hr /=.
  exact: zero_extend_u.
Qed.

Lemma arm_round_trip m mm m' :
  lr <> ad_rsp ->
  write (asm_mem m) Aligned (asm_reg m ad_rsp - wrepr Uptr 16)%R (asm_reg m lr) = ok mm ->
  asm_reg m' ad_rsp = asm_reg (hdr m) ad_rsp ->
  read (asm_mem m') Aligned (asm_reg m' ad_rsp : pointer) reg_size =
    read mm Aligned (asm_reg m ad_rsp - wrepr Uptr 16)%R reg_size ->
  asm_reg (tl m') lr = asm_reg m lr /\ asm_reg (tl m') ad_rsp = asm_reg m ad_rsp.
Proof.
  move=> hne Hw Hsp Hslot.
  have [_ Hrd] := arm_pro_store Hw.
  split.
  - apply: arm_tail_load hne _. by rewrite Hslot Hrd.
  - rewrite arm_tail_sp Hsp arm_pro_sp. exact: GRing.subrK.
Qed.

Lemma arm_pro_w_reg x : ~~ arm_pro_w (ARReg x) -> x <> ad_rsp.
Proof. by move=> h e; move: h; rewrite e /arm_pro_w eqxx. Qed.

Lemma arm_tail_w_reg x : ~~ arm_tail_w (ARReg x) -> x <> ad_rsp /\ x <> lr.
Proof. by move=> h; split => e; move: h; rewrite e /arm_tail_w eqxx ?orbT. Qed.

(* [Hpro] of EndToEnd.v and PostLink.v, with [pro_w] = {sp}. *)
Lemma arm_Hpro m r : ~~ arm_pro_w r -> preserved_register r m (hdr m).
Proof.
  have [_ HR HRX HX HF] := arm_pro_spec m.
  case: r => x hx.
  - change (asm_reg m x = asm_reg (hdr m) x). rewrite HR //. exact: arm_pro_w_reg hx.
  - change (asm_regx m x = asm_regx (hdr m) x). by rewrite HRX.
  - change (asm_xreg m x = asm_xreg (hdr m) x). by rewrite HX.
  - change (asm_flag m x = asm_flag (hdr m) x). by rewrite HF.
Qed.

(* [Htail] of EndToEnd.v and PostLink.v, with [tail_w] = {sp, x30}. *)
Lemma arm_Htail m r : ~~ arm_tail_w r -> preserved_register r m (tl m).
Proof.
  have [_ HR _ HRX HX HF] := arm_tail_spec m.
  case: r => x hx.
  - have [h1 h2] := arm_tail_w_reg hx.
    change (asm_reg m x = asm_reg (tl m) x). by rewrite HR.
  - change (asm_regx m x = asm_regx (tl m) x). by rewrite HRX.
  - change (asm_xreg m x = asm_xreg (tl m) x). by rewrite HX.
  - change (asm_flag m x = asm_flag (tl m) x). by rewrite HF.
Qed.

(* [Htail_mem] of Discharge.v and ZeroWindow.v. *)
Lemma arm_Htail_mem m a : PostLink.mval (tl m) a = PostLink.mval m a.
Proof. have [_ _ Hm _ _ _] := arm_tail_spec m. by rewrite /PostLink.mval Hm. Qed.

(* [Discharge.zero_window_agree_G]'s premise on sp. *)
Lemma arm_pro_rsp m1 m2 :
  asm_reg m1 ad_rsp = asm_reg m2 ad_rsp -> asm_reg (hdr m1) ad_rsp = asm_reg (hdr m2) ad_rsp.
Proof. by rewrite !arm_pro_sp => ->. Qed.

Section INST.

Context {call_conv : calling_convention} {asm_scsem : asm_syscall_sem}
  {vregs : veneer_regs_info} {avs : asm_veneer_sem}.

Local Notation mstate := (Machine.state asmmem).

Variable aparams : arch_params.architecture_params.
Hypothesis haparams : arch_params_proof.h_architecture_params aparams.
Variable cparams : compiler_params.
Hypothesis print_uprogP : forall s p, cparams.(print_uprog) s p = p.
Hypothesis print_sprogP : forall s p, cparams.(print_sprog) s p = p.
Hypothesis print_linearP : forall s p, cparams.(print_linear) s p = p.
Variables (entries : seq funname) (up : uprog (asmop := _asmop)) (xp : asm_prog).
Variables (fn : funname) (fd : asm_fundef).
Hypothesis ok_xp : compile_prog_to_asm aparams cparams entries up = ok xp.
Hypothesis ok_fn : fn \in entries.
Hypothesis hcrs : clear_registers_info cparams fn <> None.
Hypothesis Hfd : get_fundef (asm_funcs xp) fn = Some fd.

Hypothesis hsz : sz_cmd_ok (arch_params.ap_szp aparams).
Hypothesis hcr : cr_cmd_ok (arch_params.ap_crp aparams).

Variable jmpi_ret : asm_arg -> bool.
Variables (fb_dat : addr -> asmmem -> asmmem) (fb_cond : addr -> asmmem -> bool)
  (fb_tgt : addr -> asmmem -> addr).
Variables (is_fence : asm_i_r -> bool) (before_fence : asm_code -> bool)
  (allow_poppc : bool) (cap : nat).
Hypothesis Hck : Checker.check_export xp jmpi_ret is_fence before_fence allow_poppc fn cap = true.

Variables (pre : mstate -> bool) (pub : mstate -> seq Z)
  (xleak : seq Z -> seq Boundary.directive -> seq obs)
  (xlen : seq Z -> seq Boundary.directive -> nat)
  (xok : seq Z -> seq Boundary.directive -> bool).

Local Notation pro := arm_pro_l.
Local Notation tail := arm_tail_l.
Local Notation xret := (JasminEmbed.arm_xret lr).
Local Notation fcode := (Checker.fcode xp jmpi_ret pro tail xret fb_dat fb_cond fb_tgt is_fence).
Local Notation B := (Checker.inR xp pro tail (Checker.reach xp fn)).
Local Notation xe := (JasminEmbed.x_exit_j xp pro tail fn fd).
Local Notation good := (JasminEmbed.good xp pro tail fn pre).
Local Notation c1 := (Machine.isolated fcode B).
Local Notation m0_of := (JasminEmbed.m0_of pro).

Variable S : forall t, good t = true -> exists n, Machine.crun c1 B cap xe t n <> None.

Local Notation FX := (Checker.fexport pub xleak xlen xok S).

Hypothesis Hsrc : PostLink.src_link up xp fn fd pro tail pre.

Lemma arm_Hra : forall t, good t = true ->
  Checker.ra_run xp jmpi_ret (JasminEmbed.endpc fn fd) (JasminEmbed.jentry fn fd (m0_of t)) [::].
Proof.
  exact: (RaRun.compiled_Hra haparams print_uprogP print_sprogP print_linearP ok_xp ok_fn Hfd
            hsz hcr Hck Hsrc).
Qed.

(* After the box, sp is the entry sp. The header subtracts 16, the body
   keeps sp, and the tail adds 16. A body keeps sp because Jasmin checks
   callee-saved registers on export calls, in [iasmsem_exportcall], and
   sp is callee-saved in every calling convention, by
   [callee_saved_has_rsp]. [PostLink.ckind] cannot give sp the kind Keep,
   since both [pro_w] and [tail_w] contain it. So sp's kind rests on this
   theorem. *)
Theorem arm_xpost_sp t : good t = true ->
  asm_reg (Machine.dat (Machine.x_post FX t)) ad_rsp = asm_reg (Machine.dat t) ad_rsp.
Proof.
  move=> Hg.
  have [n [js' Hrun]] := EndToEnd.jterm_src haparams print_uprogP print_sprogP print_linearP
                           ok_xp ok_fn hcrs Hfd Hsrc Hg.
  rewrite (Checker.fexport_post Hfd Hck pub xleak xlen xok S Hg (arm_Hra Hg) Hrun) dat_mk.
  have [s [s' [Hpre Hs]]] := Hsrc Hg.
  have [n' [js'' [Hrun' _ Hff]]] := PostLink.compiled_final haparams print_uprogP print_sprogP
                                      print_linearP ok_xp ok_fn hcrs Hfd Hpre Hs.
  have Ej := JasminEmbed.asmsem_det Hrun' Hrun. subst js''.
  case: Hff => _ _ Hcs.
  have /eqP Hk : asm_reg (m0_of t) ad_rsp == asm_reg (asm_m js') ad_rsp
    := allP Hcs _ callee_saved_has_rsp.
  rewrite arm_tail_sp -Hk /JasminEmbed.m0_of arm_pro_sp.
  exact: GRing.subrK.
Qed.

Section ZERO.

Hypothesis hszi : cparams.(stack_zero_info) fn <> None.

Local Notation in_zwin := (Discharge.in_zwin (ZeroWindow.zal fd) (ZeroWindow.zmax fd)).

Theorem arm_zero_window_xpost t : good t = true ->
  forall p, in_zwin (asm_reg (Machine.dat t) ad_rsp - wrepr Uptr 16)%R p ->
    PostLink.mval (Machine.dat (Machine.x_post FX t)) p = 0%Z.
Proof.
  move=> Hg p Hp.
  apply: (ZeroWindow.zero_window_xpost_proved haparams print_uprogP print_sprogP print_linearP
            ok_xp ok_fn Hfd hcrs Hck pub xleak xlen xok S Hsrc arm_Hra arm_Htail_mem hszi Hg).
  by rewrite /JasminEmbed.m0_of arm_pro_sp.
Qed.

Theorem arm_zero_window_agree_G (Gz : PostLink.jlabelling) t1 t2 :
  PostLink.jpubR Gz (ARReg ad_rsp) ->
  good t1 = true -> good t2 = true ->
  PostLink.jagree Gz (Machine.dat t1) (Machine.dat t2) ->
  forall p, in_zwin (asm_reg (Machine.dat t1) ad_rsp - wrepr Uptr 16)%R p ->
    PostLink.mval (Machine.dat (Machine.x_post FX t1)) p =
    PostLink.mval (Machine.dat (Machine.x_post FX t2)) p.
Proof.
  move=> Hrsp Hg1 Hg2 Hag p Hp.
  apply: (ZeroWindow.zero_window_agree_G_proved haparams print_uprogP print_sprogP print_linearP
            ok_xp ok_fn Hfd hcrs Hck pub xleak xlen xok S Hsrc arm_Hra arm_Htail_mem hszi
            arm_pro_rsp Hrsp Hg1 Hg2 Hag).
  by rewrite /JasminEmbed.m0_of arm_pro_sp.
Qed.

End ZERO.

Theorem arm_cleared_agrees t1 t2 :
  good t1 = true -> good t2 = true ->
  let d1 := Machine.dat (Machine.x_post FX t1) in
  let d2 := Machine.dat (Machine.x_post FX t2) in
  [/\ forall r, PostLink.cleared_reg aparams fd r -> ~~ arm_tail_w (ARReg r) ->
        asm_reg d1 r = 0%R /\ asm_reg d2 r = 0%R,
      forall r, PostLink.cleared_xreg aparams fd r -> ~~ arm_tail_w (AXReg r) ->
        asm_xreg d1 r = 0%R /\ asm_xreg d2 r = 0%R,
      forall r, PostLink.cleared_regx aparams cparams entries up fn r -> ~~ arm_tail_w (ARegX r) ->
        asm_regx d1 r = 0%R /\ asm_regx d2 r = 0%R,
      forall f b, PostLink.cleared_flag aparams f b -> ~~ arm_tail_w (ABReg f) ->
        asm_flag d1 f = Def b /\ asm_flag d2 f = Def b
    & forall r, r \in callee_saved -> ~~ arm_pro_w r -> ~~ arm_tail_w r ->
        preserved_register r (Machine.dat t1) (Machine.dat t2) ->
        preserved_register r d1 d2].
Proof.
  exact: (EndToEnd.fexport_cleared_agrees haparams print_uprogP print_sprogP print_linearP ok_xp
            ok_fn hcrs Hfd Hck arm_Hpro arm_Htail pub xleak xlen xok S Hsrc arm_Hra).
Qed.

Variables (oreg : asm_typed_reg -> Unwinding.output) (omem : seq Z -> pointer -> Unwinding.output).

Local Notation ckind := (PostLink.ckind aparams cparams entries up fn fd arm_pro_w arm_tail_w).

(* [EndToEnd.src_shape_x] for every register but sp, which
   [arm_src_shape_x] adds with kind Keep. This hypothesis also gives x30
   its kind, in [oreg]. x30 is not callee-saved in Jasmin's AAPCS64
   convention, which in armv8a_decl.v is x19 to x29 and sp. The tail
   writes x30, so [PostLink.ckind] gives it no kind. After the box, x30
   holds the word at the body's sp, in the header's slot. This word is the
   entry x30 when the body keeps sp and leaves its slot unchanged, by
   [arm_round_trip]. But [full_post] does not say that this slot is
   unchanged. It is a stack byte, not a byte of the source's memory. For
   such bytes [full_post] gives only "unchanged or 0" per byte, and only
   with stack zeroization. Likewise on x86-64, the kind of the
   return-address bytes at the entry sp stays in [omem]. *)
Definition arm_src_shape : Prop :=
  forall t, good t = true ->
    (forall r, r <> ARReg ad_rsp -> ckind r = None ->
       Unwinding.out_ok (oreg r) (pub t) (PostLink.rval (Machine.dat t) r)
         (PostLink.rval (Machine.dat (Machine.x_post FX t)) r)) /\
    (forall a, Unwinding.out_ok (omem (pub t) a) (pub t) (PostLink.mval (Machine.dat t) a)
                 (PostLink.mval (Machine.dat (Machine.x_post FX t)) a)).

Hypothesis Hshape : arm_src_shape.
Hypothesis Hsp_kind : oreg (ARReg ad_rsp) = Unwinding.Keep.

Lemma arm_src_shape_x :
  EndToEnd.src_shape_x aparams cparams entries up arm_pro_w arm_tail_w pub xleak xlen xok S
    oreg omem.
Proof.
  move=> t Hg. have [HR HM] := Hshape Hg. split; last exact: HM.
  move=> r Hr.
  case: (r =P ARReg ad_rsp) => [Er | hne]; last exact: HR r hne Hr.
  rewrite Er Hsp_kind. apply: out_ok_keep.
  by rewrite !rval_sp (arm_xpost_sp Hg).
Qed.

Hypothesis H_sct : Machine.sct_isolated fcode B cap FX.
Variables (G Gin : PostLink.jlabelling).
Hypothesis Hkind : forall r o, ckind r = Some o -> oreg r = o.
Hypothesis Hcompat : PostLink.jcompat Gin G oreg omem.
Hypothesis Hpub : forall t1 t2, good t1 = true -> good t2 = true ->
  PostLink.jagree Gin (Machine.dat t1) (Machine.dat t2) -> pub t1 = pub t2.

Variable C : addr -> option (Machine.instr asmmem).

Local Notation R_G := EndToEnd.R_G.
Local Notation with_inv := EndToEnd.with_inv.
Local Notation call_agree := (EndToEnd.call_agree pub xleak xlen xok S Gin C).
Local Notation lstep := (Machine.step (Machine.link C fcode B) B cap).
Local Notation lboxed := (Machine.boxed B [:: FX]).

Theorem arm_robust_sct :
  Machine.unwind_step C fcode B cap [:: FX] (R_G G) ->
  call_agree (R_G G) ->
  forall s1 s2 D, R_G G s1 s2 ->
    Machine.exec_real C fcode B cap s1 D = Machine.exec_real C fcode B cap s2 D.
Proof.
  exact: (EndToEnd.jasmin_robust_sct haparams print_uprogP print_sprogP print_linearP ok_xp ok_fn
            hcrs Hfd Hck arm_Hpro arm_Htail Hsrc arm_src_shape_x arm_Hra H_sct Hkind Hcompat Hpub).
Qed.

Theorem arm_robust_sct_inv (I : mstate -> Prop) :
  Machine.unwind_step C fcode B cap [:: FX] (with_inv (R_G G) I) ->
  call_agree (with_inv (R_G G) I) ->
  (forall s d s' o, I s -> lstep s d = Some (s', o) -> lboxed s s' = Some FX ->
     I (Machine.x_post FX s')) ->
  forall s1 s2 D, with_inv (R_G G) I s1 s2 ->
    Machine.exec_real C fcode B cap s1 D = Machine.exec_real C fcode B cap s2 D.
Proof.
  exact: (EndToEnd.jasmin_robust_sct_inv haparams print_uprogP print_sprogP print_linearP ok_xp
            ok_fn hcrs Hfd Hck arm_Hpro arm_Htail Hsrc arm_src_shape_x arm_Hra H_sct Hkind
            Hcompat Hpub).
Qed.

Theorem arm_robust_sct_bl :
  Discharge.bl_ctx xp fn pro tail C lr ->
  (forall r, PostLink.jpubR Gin r -> r = ARReg lr \/ PostLink.jpubR G r) ->
  (forall a, PostLink.jpubM Gin a -> PostLink.jpubM G a) ->
  Discharge.enter_ctx G Gin C B (JasminEmbed.base xp pro tail fn) ->
  Discharge.lr_keep_site Gin C B (JasminEmbed.base xp pro tail fn) lr (R_G G) ->
  Machine.unwind_step C fcode B cap [:: FX] (R_G G) ->
  forall s1 s2 D, R_G G s1 s2 ->
    Machine.exec_real C fcode B cap s1 D = Machine.exec_real C fcode B cap s2 D.
Proof.
  move=> Hbl HinR HinM Hent Hlr U1.
  apply: arm_robust_sct U1 _.
  exact: (Discharge.call_agree_bl_RG Hbl HinR HinM Hent Hlr).
Qed.

Theorem arm_robust_sct_inv_bl (I : mstate -> Prop) :
  Discharge.bl_ctx xp fn pro tail C lr ->
  (forall r, PostLink.jpubR Gin r -> r = ARReg lr \/ PostLink.jpubR G r) ->
  (forall a, PostLink.jpubM Gin a -> PostLink.jpubM G a) ->
  Discharge.enter_ctx G Gin C B (JasminEmbed.base xp pro tail fn) ->
  Discharge.lr_keep_site Gin C B (JasminEmbed.base xp pro tail fn) lr (with_inv (R_G G) I) ->
  Machine.unwind_step C fcode B cap [:: FX] (with_inv (R_G G) I) ->
  (forall s d s' o, I s -> lstep s d = Some (s', o) -> lboxed s s' = Some FX ->
     I (Machine.x_post FX s')) ->
  forall s1 s2 D, with_inv (R_G G) I s1 s2 ->
    Machine.exec_real C fcode B cap s1 D = Machine.exec_real C fcode B cap s2 D.
Proof.
  move=> Hbl HinR HinM Hent Hlr U1 Hinv.
  apply: (arm_robust_sct_inv U1 _ Hinv).
  exact: (Discharge.call_agree_bl (fun s1 s2 (H : with_inv (R_G G) I s1 s2) => proj1 H)
            Hbl HinR HinM Hent Hlr).
Qed.

End INST.

End ARM.

Section WHOLE.

Context {reg regx xreg rflag cond asm_op extra_op syscall_state : Type}
  {sc_sem : syscall.syscall_sem syscall_state}
  {asm_e : asm_extra reg regx xreg rflag cond asm_op extra_op}.

Definition whole_pro (lr : reg_t) (fbw : asmmem -> asmmem) (m : asmmem) : asmmem :=
  let a : pointer := (asm_reg m ad_rsp - wrepr Uptr 16)%R in
  if mem_write_mem Aligned a (asm_reg m lr) m is Ok m1
  then mem_write_reg MSB_CLEAR ad_rsp a m1 else fbw m.

Definition other (w : word reg_size) : word reg_size := if w == 0%R then 1%R else 0%R.

Lemma other_neq w : other w <> w.
Proof.
  rewrite /other. case: eqP => [-> | hne].
  - move=> /(congr1 (@wunsigned _)). by rewrite wunsigned0 wunsigned1.
  - by move=> h; apply: hne; rewrite h.
Qed.

(* For a state whose slot is not writable and any register x, some
   fallback changes x. With x other than sp, this refutes [Hpro] for
   [pro_w] = {sp}. A fallback for the whole data in the tail, or one that
   moves sp, breaks [Htail], [Htail_mem] and [arm_pro_rsp] in the same
   way. No lemma states these cases. *)
Lemma whole_fallback_not_frame lr m x :
  ~~ validw (asm_mem m) Aligned (asm_reg m ad_rsp - wrepr Uptr 16)%R reg_size ->
  exists fbw, ~ preserved_register (ARReg x) m (whole_pro lr fbw m).
Proof.
  move=> hv.
  exists (fun m0 => mem_write_reg MSB_CLEAR x (other (asm_reg m0 x)) m0).
  rewrite /whole_pro /mem_write_mem /=.
  case E: write => [mm | e].
  - case/negP: hv. apply/(writeV (asm_reg m lr)). by exists mm.
  - change (~ asm_reg m x = asm_reg (mem_write_reg MSB_CLEAR x (other (asm_reg m x)) m) x).
    rewrite wr_same zero_extend_u => h. exact: other_neq (esym h).
Qed.

End WHOLE.

Section WINDOW.

Context {reg regx xreg rflag cond asm_op extra_op syscall_state : Type}
  {sc_sem : syscall.syscall_sem syscall_state}
  {asm_e : asm_extra reg regx xreg rflag cond asm_op extra_op}.

(* If the window does not wrap around 0, no byte at or above sp lies in
   the window below align(sp). Since the header's slot is at the body's
   sp, stack zeroization does not erase the saved x30, and the header's
   store does not write into the window. *)
Lemma above_sp_outside_window (zal : wsize) (zmax : Z) (sp p : pointer) :
  (0 <= zmax <= wunsigned (align_word zal sp))%Z ->
  (wunsigned sp <= wunsigned p)%Z ->
  ~~ Discharge.in_zwin zal zmax sp p.
Proof.
  move=> [h0 h1] hp.
  have [_ ha] := @align_word_range _ zal sp.
  have hr := @wunsigned_range _ (align_word zal sp).
  have h8 : wsize_size U8 = 1%Z by [].
  rewrite /Discharge.in_zwin /Discharge.zbot /between /zbetween wunsigned_sub; last by lia.
  apply/negP => /andP [_ /Z.leb_le h]. lia.
Qed.

End WINDOW.
