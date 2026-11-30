(* Theorem 6 of the paper, the end-to-end theorem for one export, is
   [jasmin_robust_sct], for Section 6.2. It holds for any architecture
   that fits Jasmin's interface for back ends. InstancesX86.v and
   InstancesArm.v instantiate it.

   Its proof combines results of three files: an unwinding criterion from
   Machine.v, structure and committed path of a checked export from
   Checker.v, and Jasmin's compiler theorem at the exit, which gives its
   exit state, from PostLink.v. PostLink.v is stated for the translation
   [jcode] of JasminEmbed.v, and Checker.v for [fcode], which also models
   fences. Section BRIDGE shows that from every good entry both
   translations reach one exit state, so PostLink.v's results apply to
   [fcode].

   A context must meet two one-step conditions, U1 as [Machine.unwind_step]
   and call agreement as [call_agree]. U1 must hold at every pair of
   related states, including committed states inside L, where registers
   that a labeling makes public may still hold secrets, as
   [ClearingNeeded.entry_U1_fails] shows. [jasmin_robust_sct_inv] excludes
   such states with an invariant. *)

From mathcomp Require Import ssreflect ssrfun ssrbool ssrnat eqtype seq fintype finfun ssralg.
From Stdlib Require Import ZArith.
From Jasmin Require Import utils word wsize var label memory_model arch_decl arch_sem arch_extra
  sem_params_of_arch_extra compiler.
From Jasmin Require Import expr sem_params it_compiler_proof.
From Jasmin Require arch_params.
From BoundarySCT Require Boundary Machine JasminEmbed Unwinding Checker PostLink.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Notation addr := Boundary.addr.

Section LABEL.

Context {reg regx xreg rflag cond asm_op extra_op syscall_state : Type}
  {sc_sem : syscall.syscall_sem syscall_state}
  {asm_e : asm_extra reg regx xreg rflag cond asm_op extra_op}.

Local Notation mstate := (Machine.state asmmem).

(* Two states are related when they have equal pc, misspeculation flag
   and RSB, and their data agree on registers and memory bytes that [G]
   makes public. No labeling covers fields [asm_rip] and [asm_scs] of
   [asmmem]. A context that needs them equal can fix them with an
   invariant in [jasmin_robust_sct_inv]. *)
Definition R_G (G : PostLink.jlabelling) (s1 s2 : mstate) : Prop :=
  Machine.pc s1 = Machine.pc s2 /\ Machine.ms s1 = Machine.ms s2 /\
  Machine.rsb s1 = Machine.rsb s2 /\ PostLink.jagree G (Machine.dat s1) (Machine.dat s2).

Definition with_inv (R : mstate -> mstate -> Prop) (I : mstate -> Prop) (s1 s2 : mstate) : Prop :=
  R s1 s2 /\ I s1 /\ I s2.

End LABEL.

Lemma arrival_same {Dt} (c1 c2 : addr -> option (Machine.instr Dt)) i1 i2 cap xe good S1 S2 s :
  good s = true ->
  (forall n, Machine.crun c1 i1 cap xe s n = Machine.crun c2 i2 cap xe s n) ->
  Machine.arrival c1 i1 cap xe good S1 s = Machine.arrival c2 i2 cap xe good S2 s.
Proof.
  move=> Hg Heq.
  have [r1 E1] := Machine.arrival_fuel_settled c1 i1 cap xe good S1 s Hg.
  have [r2 E2] := Machine.arrival_fuel_settled c2 i2 cap xe good S2 s Hg.
  rewrite /Machine.arrival E1 E2. rewrite -Heq in E2.
  by rewrite (Machine.crun_det _ _ _ _ _ _ _ _ _ E1 E2).
Qed.

Section E2E.

Context
  {reg regx xreg rflag cond asm_op extra_op syscall_state : Type}
  {sc_sem : syscall.syscall_sem syscall_state}
  {asm_e : asm_extra reg regx xreg rflag cond asm_op extra_op}
  {call_conv : calling_convention}
  {asm_scsem : asm_syscall_sem}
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

(* They describe Jasmin's printer and the hardware, both trusted. *)
Variable jmpi_ret : asm_arg -> bool.
Variables (pro tail : seq ((asmmem -> asmmem) * (asmmem -> seq Boundary.obs))).
Variable xret : asmmem -> addr * asmmem * seq Boundary.obs.
Variables (fb_dat : addr -> asmmem -> asmmem) (fb_cond : addr -> asmmem -> bool)
  (fb_tgt : addr -> asmmem -> addr).
Variables (is_fence : asm_i_r -> bool) (before_fence : asm_code -> bool)
  (allow_poppc : bool) (cap : nat).

Hypothesis Hck : Checker.check_export xp jmpi_ret is_fence before_fence allow_poppc fn cap = true.

Variables (pro_w tail_w : pred asm_typed_reg).
Hypothesis Hpro : forall m r, ~~ pro_w r -> preserved_register r m (JasminEmbed.apply_basics pro m).
Hypothesis Htail : forall m r, ~~ tail_w r -> preserved_register r m (JasminEmbed.apply_basics tail m).

Variables (pre : mstate -> bool) (pub : mstate -> seq Z)
  (xleak : seq Z -> seq Boundary.directive -> seq Boundary.obs)
  (xlen : seq Z -> seq Boundary.directive -> nat)
  (xok : seq Z -> seq Boundary.directive -> bool).

Local Notation jcode := (JasminEmbed.jcode xp jmpi_ret pro tail xret fb_dat fb_cond fb_tgt).
Local Notation fcode := (Checker.fcode xp jmpi_ret pro tail xret fb_dat fb_cond fb_tgt is_fence).
Local Notation B := (Checker.inR xp pro tail (Checker.reach xp fn)).
Local Notation xe := (JasminEmbed.x_exit_j xp pro tail fn fd).
Local Notation good := (JasminEmbed.good xp pro tail fn pre).
Local Notation c1 := (Machine.isolated fcode B).
Local Notation j1 := (Machine.isolated jcode xpredT).

Variable S : forall t, good t = true -> exists n, Machine.crun c1 B cap xe t n <> None.

Local Notation FX := (Checker.fexport pub xleak xlen xok S).

Hypothesis Hsrc : PostLink.src_link up xp fn fd pro tail pre.

Variables (oreg : asm_typed_reg -> Unwinding.output) (omem : seq Z -> pointer -> Unwinding.output).

Definition src_shape_x : Prop :=
  forall t, good t = true ->
    (forall r, PostLink.ckind aparams cparams entries up fn fd pro_w tail_w r = None ->
       Unwinding.out_ok (oreg r) (pub t) (PostLink.rval (Machine.dat t) r)
         (PostLink.rval (Machine.dat (Machine.x_post FX t)) r)) /\
    (forall a, Unwinding.out_ok (omem (pub t) a) (pub t) (PostLink.mval (Machine.dat t) a)
                 (PostLink.mval (Machine.dat (Machine.x_post FX t)) a)).

Hypothesis Hshape : src_shape_x.

(* RaRun.v proves this from Jasmin's compiler, in [compiled_Hra]. *)
Hypothesis Hra : forall t, good t = true ->
  Checker.ra_run xp jmpi_ret (JasminEmbed.endpc fn fd) (JasminEmbed.jentry fn fd (JasminEmbed.m0_of pro t)) [::].

(* [FX] is SCT on its own. No verified tool proves this for compiled
   Jasmin code yet, as Section 6.3 says. *)
Hypothesis H_sct : Machine.sct_isolated fcode B cap FX.

Variables (G Gin : PostLink.jlabelling).

Hypothesis Hkind : forall r o,
  PostLink.ckind aparams cparams entries up fn fd pro_w tail_w r = Some o -> oreg r = o.

Hypothesis Hcompat : PostLink.jcompat Gin G oreg omem.

Hypothesis Hpub : forall t1 t2, good t1 = true -> good t2 = true ->
  PostLink.jagree Gin (Machine.dat t1) (Machine.dat t2) -> pub t1 = pub t2.

Variable C : addr -> option (Machine.instr asmmem).

Local Notation lstep := (Machine.step (Machine.link C fcode B) B cap).
Local Notation lboxed := (Machine.boxed B [:: FX]).

(* Call agreement. When two related states enter [FX], their entry states
   agree on [Gin]. Machine.v fixes no semantics for the instruction that
   enters, since it is an instruction of the context. So this condition
   is an obligation on the context. Discharge.v proves it for x86-64
   [call], for ARMv8-A [bl], and for an entry by a jump, an indirect jump
   or a taken branch. *)
Definition call_agree (R : mstate -> mstate -> Prop) : Prop :=
  forall s1 s2 d s1' s2' o1 o2, R s1 s2 ->
    lstep s1 d = Some (s1', o1) -> lstep s2 d = Some (s2', o2) ->
    lboxed s1 s1' = Some FX -> lboxed s2 s2' = Some FX ->
    PostLink.jagree Gin (Machine.dat s1') (Machine.dat s2').

Lemma jterm_src : Checker.jterm xp pro tail fn fd pre.
Proof.
  move=> t Hg.
  exact: (PostLink.jasmin_term haparams print_uprogP print_sprogP print_linearP ok_xp ok_fn hcrs
            Hfd Hsrc Hg).
Qed.

(* A settling proof exists, so the theorems are not vacuous in [S]. *)
Lemma fexport_settles : forall t, good t = true -> exists n, Machine.crun c1 B cap xe t n <> None.
Proof. exact: (Checker.fsettles xret fb_dat fb_cond fb_tgt Hfd Hck pub xleak xlen xok jterm_src). Qed.

Definition xst (js : asm_state) : mstate :=
  Machine.mkState xe (JasminEmbed.apply_basics tail (asm_m js)) false [::].

Lemma committed_path t : good t = true ->
  exists js' N, Machine.crun c1 B cap xe t N = Some (Some (xst js')) /\
                Machine.crun j1 xpredT cap xe t N = Some (Some (xst js')).
Proof.
  move=> Hg.
  have [n [js' Hrun]] := jterm_src Hg.
  have [N HN] := Checker.ra_arrival xret fb_dat fb_cond fb_tgt Hfd Hck
                   (fun _ => [::]) (fun _ _ => [::]) (fun _ _ => 0) (fun _ _ => true)
                   Hg (Hra Hg) Hrun.
  exists js', N. split; first exact: HN.
  pose proof (Checker.crun_c1_iso xret fb_dat fb_cond fb_tgt Hfd Hck N
                (Checker.inv_good xret fb_dat fb_cond fb_tgt Hfd Hck
                   (fun _ => [::]) (fun _ _ => [::]) (fun _ _ => 0) (fun _ _ => true) Hg)) as E.
  rewrite HN in E. exact: (esym E).
Qed.

Lemma xpost_exit t : good t = true -> exists js', Machine.x_post FX t = xst js'.
Proof.
  move=> Hg. have [n [js' Hrun]] := jterm_src Hg.
  exists js'. exact: (Checker.fexport_post Hfd Hck pub xleak xlen xok S Hg (Hra Hg) Hrun).
Qed.

Lemma jasmin_stays t : good t = true ->
  PostLink.stays xp fn fd jmpi_ret pro tail xret fb_dat fb_cond fb_tgt xpredT cap t.
Proof.
  move=> Hg M HM.
  have [js' [N [_ HN]]] := committed_path Hg.
  have E := Machine.crun_det _ _ _ _ _ _ _ _ _ HM HN. discriminate E.
Qed.

Section BRIDGE.

Variable XS : forall t, good t = true -> exists n, Machine.crun j1 xpredT cap xe t n <> None.

Local Notation X := (JasminEmbed.jexport (p:=xp) (jmpi_ret:=jmpi_ret) (pro:=pro) (tail:=tail)
  (xret:=xret) (fb_dat:=fb_dat) (fb_cond:=fb_cond) (fb_tgt:=fb_tgt) (fn:=fn) (fd:=fd)
  (inL:=xpredT) (cap:=cap) B (pre:=pre) pub xleak xlen xok XS).

Lemma xpost_bridge t : good t = true -> Machine.x_post X t = Machine.x_post FX t.
Proof.
  move=> Hg.
  pose proof (fun n => Checker.crun_c1_iso xret fb_dat fb_cond fb_tgt Hfd Hck n
                (Checker.inv_good xret fb_dat fb_cond fb_tgt Hfd Hck pub xleak xlen xok Hg)) as Hiso.
  exact: (arrival_same XS S Hg (fun n => esym (Hiso n))).
Qed.

Lemma src_shape_transfer :
  src_shape_x <->
  PostLink.src_shape aparams cparams entries up B pub xleak xlen xok XS pro_w tail_w oreg omem.
Proof.
  split.
  - move=> H t Hg _. rewrite (xpost_bridge Hg). exact: H.
  - move=> H t Hg. rewrite -(xpost_bridge Hg). exact: H t Hg (jasmin_stays Hg).
Qed.

End BRIDGE.

Lemma XS0 : forall t, good t = true -> exists n, Machine.crun j1 xpredT cap xe t n <> None.
Proof.
  move=> t Hg.
  exact: (PostLink.jasmin_settles haparams print_uprogP print_sprogP print_linearP ok_xp ok_fn hcrs
            Hfd Hsrc (inL := xpredT) cap (Checker.ck_labels Hfd Hck) (fun _ _ => erefl) Hg).
Qed.

Theorem fexport_cleared_agrees t1 t2 :
  good t1 = true -> good t2 = true ->
  let d1 := Machine.dat (Machine.x_post FX t1) in
  let d2 := Machine.dat (Machine.x_post FX t2) in
  [/\ forall r, PostLink.cleared_reg aparams fd r -> ~~ tail_w (ARReg r) ->
        asm_reg d1 r = 0%R /\ asm_reg d2 r = 0%R,
      forall r, PostLink.cleared_xreg aparams fd r -> ~~ tail_w (AXReg r) ->
        asm_xreg d1 r = 0%R /\ asm_xreg d2 r = 0%R,
      forall r, PostLink.cleared_regx aparams cparams entries up fn r -> ~~ tail_w (ARegX r) ->
        asm_regx d1 r = 0%R /\ asm_regx d2 r = 0%R,
      forall f b, PostLink.cleared_flag aparams f b -> ~~ tail_w (ABReg f) ->
        asm_flag d1 f = Def b /\ asm_flag d2 f = Def b
    & forall r, r \in callee_saved -> ~~ pro_w r -> ~~ tail_w r ->
        preserved_register r (Machine.dat t1) (Machine.dat t2) ->
        preserved_register r d1 d2].
Proof.
  move=> Hg1 Hg2.
  rewrite -(xpost_bridge XS0 Hg1) -(xpost_bridge XS0 Hg2).
  exact: (PostLink.jasmin_cleared_agrees haparams print_uprogP print_sprogP print_linearP ok_xp
            ok_fn hcrs Hfd Hsrc (inL := xpredT) (cap := cap) (Checker.ck_labels Hfd Hck)
            (fun _ _ => erefl) B pub xleak xlen xok XS0 Hpro Htail Hg1 Hg2
            (jasmin_stays Hg1) (jasmin_stays Hg2)).
Qed.

Lemma box_agree t1 t2 :
  good t1 = true -> good t2 = true ->
  PostLink.jagree Gin (Machine.dat t1) (Machine.dat t2) ->
  pub t1 = pub t2 /\ R_G G (Machine.x_post FX t1) (Machine.x_post FX t2).
Proof.
  move=> Hg1 Hg2 Ha.
  have Hsh := PostLink.jasmin_post_shape haparams print_uprogP print_sprogP print_linearP ok_xp
    ok_fn hcrs Hfd Hsrc (inL := xpredT) (Checker.ck_labels Hfd Hck) (fun _ _ => erefl) Hpro Htail
    Hkind (proj1 (src_shape_transfer XS0) Hshape).
  have Hp := Hpub Hg1 Hg2 Ha.
  have Hag := PostLink.jasmin_box_agrees Hsh Hcompat Hg1 Hg2 (jasmin_stays Hg1) (jasmin_stays Hg2)
                Hp Ha.
  rewrite (xpost_bridge XS0 Hg1) (xpost_bridge XS0 Hg2) in Hag.
  split; first exact: Hp.
  have [js1 E1] := xpost_exit Hg1.
  have [js2 E2] := xpost_exit Hg2.
  rewrite E1 E2 in Hag *.
  by rewrite /R_G.
Qed.

Lemma boxed_good s d s' o x :
  lstep s d = Some (s', o) -> lboxed s s' = Some x -> x = FX /\ good s' = true.
Proof.
  move=> _ Hbox.
  have [_ [Hpc [Hms [Hr Hpre]]]] := Machine.boxed_entry _ _ _ _ _ Hbox.
  have Ex : x = FX by case: (Machine.boxed_in _ _ _ _ _ Hbox) => [<-|[]].
  subst x. split => //.
  have Hpc' : Machine.pc s' = JasminEmbed.base xp pro tail fn := Hpc.
  rewrite /JasminEmbed.good Hpc' Z.eqb_refl Hms Hr /=.
  exact: Hpre.
Qed.

Lemma unwind_box_core s1 s2 d s1' s2' o1 o2 x :
  lstep s1 d = Some (s1', o1) -> lstep s2 d = Some (s2', o2) ->
  lboxed s1 s1' = Some x -> lboxed s2 s2' = Some x ->
  PostLink.jagree Gin (Machine.dat s1') (Machine.dat s2') ->
  Machine.x_pub x s1' = Machine.x_pub x s2' /\
  R_G G (Machine.x_post x s1') (Machine.x_post x s2').
Proof.
  move=> E1 E2 B1 B2 Ha.
  have [Ex Hg1] := boxed_good E1 B1. have [_ Hg2] := boxed_good E2 B2. subst x.
  exact: box_agree Hg1 Hg2 Ha.
Qed.

Theorem unwind_box_RG :
  call_agree (R_G G) -> Machine.unwind_box C fcode B cap [:: FX] (R_G G).
Proof.
  move=> Hcall s1 s2 d s1' s2' o1 o2 x HR E1 E2 B1 B2.
  have [Ex _] := boxed_good E1 B1. subst x.
  exact: unwind_box_core E1 E2 B1 B2 (Hcall _ _ _ _ _ _ _ HR E1 E2 B1 B2).
Qed.

Theorem unwind_box_RG_inv (I : mstate -> Prop) :
  call_agree (with_inv (R_G G) I) ->
  (forall s d s' o, I s -> lstep s d = Some (s', o) -> lboxed s s' = Some FX ->
     I (Machine.x_post FX s')) ->
  Machine.unwind_box C fcode B cap [:: FX] (with_inv (R_G G) I).
Proof.
  move=> Hcall Hinv s1 s2 d s1' s2' o1 o2 x HR E1 E2 B1 B2.
  have [Ex _] := boxed_good E1 B1. subst x.
  have [Hp HR'] := unwind_box_core E1 E2 B1 B2 (Hcall _ _ _ _ _ _ _ HR E1 E2 B1 B2).
  case: HR => _ [I1 I2].
  split => //. split => //. split; [exact: Hinv I1 E1 B1 | exact: Hinv I2 E2 B2].
Qed.

Lemma boxed_enter s d s' o x :
  lstep s d = Some (s', o) -> lboxed s s' = Some x ->
  exists i, [/\ B (Machine.pc s) = false, C (Machine.pc s) = Some i
              & Machine.outcome i (Machine.pc s) (Machine.dat s) =
                (JasminEmbed.base xp pro tail fn, Machine.dat s')].
Proof.
  move=> Hstep Hbox.
  have [Ex _] := boxed_good Hstep Hbox. subst x.
  have [HB _] := Machine.boxed_entry _ _ _ _ _ Hbox.
  have [_ [i [HC HO]]] := Machine.boxed_outcome _ _ _ _ _ _ _ _ _ _ Hstep Hbox.
  by exists i.
Qed.

Lemma call_agree_code (R : mstate -> mstate -> Prop) :
  (forall s1 s2, R s1 s2 -> R_G G s1 s2) ->
  (forall a i, B a = false -> C a = Some i ->
     forall m1 m2, PostLink.jagree G m1 m2 ->
       (Machine.outcome i a m1).1 = JasminEmbed.base xp pro tail fn ->
       (Machine.outcome i a m2).1 = JasminEmbed.base xp pro tail fn ->
       PostLink.jagree Gin (Machine.outcome i a m1).2 (Machine.outcome i a m2).2) ->
  call_agree R.
Proof.
  move=> HRG Hc s1 s2 d s1' s2' o1 o2 HR E1 E2 B1 B2.
  have [Hpc [_ [_ Hag]]] := HRG _ _ HR.
  have [i [HB1 HC1 O1]] := boxed_enter E1 B1.
  have [i2 [_ HC2 O2]] := boxed_enter E2 B2.
  rewrite -Hpc HC1 in HC2. case: HC2 => Ei. subst i2. rewrite -Hpc in O2.
  have := Hc _ _ HB1 HC1 _ _ Hag. by rewrite O1 O2 /=; apply.
Qed.

(* Theorem 6 of the paper. *)
Theorem jasmin_robust_sct :
  (* U1 *)
  Machine.unwind_step C fcode B cap [:: FX] (R_G G) ->
  call_agree (R_G G) ->
  forall s1 s2 D, R_G G s1 s2 ->
    Machine.exec_real C fcode B cap s1 D = Machine.exec_real C fcode B cap s2 D.
Proof.
  move=> U1 Hcall s1 s2 D HR.
  have Hideal : forall t1 t2 D', R_G G t1 t2 ->
      Machine.exec_ideal C fcode B cap [:: FX] (size D') t1 D' =
      Machine.exec_ideal C fcode B cap [:: FX] (size D') t2 D'.
  { move=> t1 t2 D' H.
    exact: (Machine.ideal_sct_of_unwinding C fcode B cap [:: FX] (R_G G) U1
              (unwind_box_RG Hcall) t1 t2 H (size D') D'). }
  exact: (Checker.jasmin_sct_transfer_S Hfd Hck H_sct Hideal D HR).
Qed.

Theorem jasmin_robust_sct_inv (I : mstate -> Prop) :
  (* U1 *)
  Machine.unwind_step C fcode B cap [:: FX] (with_inv (R_G G) I) ->
  call_agree (with_inv (R_G G) I) ->
  (* I holds after the box *)
  (forall s d s' o, I s -> lstep s d = Some (s', o) -> lboxed s s' = Some FX ->
     I (Machine.x_post FX s')) ->
  forall s1 s2 D, with_inv (R_G G) I s1 s2 ->
    Machine.exec_real C fcode B cap s1 D = Machine.exec_real C fcode B cap s2 D.
Proof.
  move=> U1 Hcall Hinv s1 s2 D HR.
  have Hideal : forall t1 t2 D', with_inv (R_G G) I t1 t2 ->
      Machine.exec_ideal C fcode B cap [:: FX] (size D') t1 D' =
      Machine.exec_ideal C fcode B cap [:: FX] (size D') t2 D'.
  { move=> t1 t2 D' H.
    exact: (Machine.ideal_sct_of_unwinding C fcode B cap [:: FX] _ U1
              (unwind_box_RG_inv Hcall Hinv) t1 t2 H (size D') D'). }
  exact: (Checker.jasmin_sct_transfer_S Hfd Hck H_sct Hideal D HR).
Qed.

End E2E.
