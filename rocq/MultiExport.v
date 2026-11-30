(* Theorems 5 and 6 of the paper for a library with several exports, all
   boxed at once, for Section 6.2: [jasmin_real_ideal_multi] and
   [jasmin_robust_sct_multi], for any architecture that fits Jasmin's
   interface for back ends. InstancesMultiX86.v and InstancesMultiArm.v
   instantiate them.

   EndToEnd.v boxes one export. Other exports of that program then belong
   to the context, and a context that calls one of them runs that
   export's committed code, where U1 fails, as
   [ClearingNeeded.entry_U1_fails] shows. Here every export of [ks] is
   boxed, the library region is the union of their regions, and a
   committed transfer from context code to the entry of any of them is
   boxed.

   A larger region affects RSB pushes by calls, RSB reads by returns, the
   boxing of entries and the code of the isolated library. Section REGION
   shows that an export's structure, its SCT on its own and its exit
   correctness are the same for every region that contains its body,
   since a run from its entry stays in that body. Each export's exit state
   is defined by its committed path in its own region. So each export
   keeps its own copy of every hypothesis of EndToEnd.v, and each result
   of EndToEnd.v applies to it unchanged. One context labeling [G] serves
   all exports, and U1 is stated once for the whole list. Call agreement
   is asked for each export, and this file also derives it from x86-64
   [call] and ARMv8-A [bl], and for entries without a call. *)

From mathcomp Require Import ssreflect ssrfun ssrbool ssrnat eqtype seq fintype finfun ssralg.
From Stdlib Require Import ZArith.
From Jasmin Require Import utils word wsize var label memory_model arch_decl arch_sem arch_extra
  sem_params_of_arch_extra compiler.
From Jasmin Require Import expr sem_params it_compiler_proof.
From Jasmin Require arch_params.
From BoundarySCT Require Boundary Machine JasminEmbed Unwinding Checker PostLink EndToEnd
  Discharge.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Notation addr := Boundary.addr.
Local Notation obs := Boundary.obs.

Lemma has_In {T} (P : pred T) (s : seq T) : has P s -> exists x, List.In x s /\ P x.
Proof.
  elim: s => [|y s IH] //= /orP [Hy | /IH [x [Hx Hp]]]; first by exists y; split; [left|].
  by exists x; split; [right|].
Qed.

Lemma In_has {T} (P : pred T) (s : seq T) x : List.In x s -> P x -> has P s.
Proof. elim: s => [|y s IH] //= [<- -> // | Hx Hp]. by rewrite IH ?orbT. Qed.

Lemma In_map {T U} (f : T -> U) (s : seq T) y :
  List.In y (map f s) -> exists x, List.In x s /\ y = f x.
Proof.
  elim: s => [|x s IH] //= [<- | /IH [z [Hz ->]]]; first by exists x; split; [left|].
  by exists z; split; [right|].
Qed.

Lemma map_In {T U} (f : T -> U) (s : seq T) x : List.In x s -> List.In (f x) (map f s).
Proof. elim: s => [|y s IH] //= [<- | Hx]; [by left | right; exact: IH]. Qed.

Section REGION.

Context {Dt : Type}.
Variables (Lcode : addr -> option (Machine.instr Dt)) (cap : nat).

Local Notation iso := (Machine.isolated Lcode).

Lemma body_shape_sub inL x fn ht tl :
  Machine.body_shape Lcode inL cap x fn ht tl ->
  forall a, Machine.x_body x a = true -> inL a = true.
Proof. by case=> _ [_ [Hsub _]]. Qed.

Lemma body_shape_widen inL1 inL2 x fn ht tl :
  Machine.body_shape Lcode inL1 cap x fn ht tl ->
  (forall a, Machine.x_body x a = true -> inL2 a = true) ->
  Machine.body_shape Lcode inL2 cap x fn ht tl.
Proof. by case=> H1 [H2 [_ H4]] Hsub; split; [|split; [|split]]. Qed.

Lemma body_ok_widen inL1 inL2 x :
  Machine.body_ok Lcode inL1 cap x ->
  (forall a, Machine.x_body x a = true -> inL2 a = true) ->
  Machine.body_ok Lcode inL2 cap x.
Proof. move=> [fn [ht [tl Hsh]]] Hsub. exists fn, ht, tl. exact: body_shape_widen Hsh Hsub. Qed.

(* Inside an export's body and before its exit, a step of the isolated
   library is the same for any two regions that contain that body. In
   both, [Lcode] gives the instruction at pc. Since pc lies in both
   regions, a return reads the RSB in both. Since a call's target lies in
   that body, a call pushes in both. *)
Lemma step_region inL1 inL2 x fn ht tl s d :
  Machine.body_shape Lcode inL1 cap x fn ht tl ->
  (forall a, Machine.x_body x a = true -> inL2 a = true) ->
  Machine.inv x fn ht tl s -> Machine.pc s <> Machine.x_exit x ->
  Machine.step (iso inL1) inL1 cap s d = Machine.step (iso inL2) inL2 cap s d.
Proof.
  move=> Hsh Hsub Hinv Hne.
  have Hin1 := body_shape_sub Hsh.
  have [_ [_ [_ Hbody]]] := Hsh.
  have HB : Machine.x_body x (Machine.pc s) = true by case: Hinv.
  rewrite (Machine.step_code_ext (iso inL1) Lcode inL1 cap s d);
    last by rewrite /Machine.isolated (Hin1 _ HB).
  rewrite (Machine.step_code_ext (iso inL2) Lcode inL2 cap s d);
    last by rewrite /Machine.isolated (Hsub _ HB).
  apply: Checker.step_inL_ext; first by rewrite (Hin1 _ HB) (Hsub _ HB).
  move=> sv tg Hc. have := Hbody _ _ HB Hc Hne.
  case: (tl (Machine.pc s)) => [[] | [Ht _]]. by rewrite (Hin1 _ Ht) (Hsub _ Ht).
Qed.

Lemma run_until_region inL1 inL2 x fn ht tl D s :
  Machine.body_shape Lcode inL1 cap x fn ht tl ->
  (forall a, Machine.x_body x a = true -> inL2 a = true) ->
  Machine.inv x fn ht tl s ->
  Machine.run_until (iso inL1) inL1 cap (Machine.x_exit x) s D =
  Machine.run_until (iso inL2) inL2 cap (Machine.x_exit x) s D.
Proof.
  move=> Hsh Hsub. elim: D s => [|d D IH] s Hinv //=.
  case Hstop: (_ && _) => //.
  have Hne : Machine.pc s <> Machine.x_exit x.
  { move=> E. have [_ [_ [_ [_ Hm]]]] := Hinv.
    have Hm' : Machine.ms s = false by apply: Hm; rewrite E; exact: Machine.exit_in_seq.
    by rewrite E Z.eqb_refl Hm' in Hstop. }
  rewrite -(step_region d Hsh Hsub Hinv Hne).
  case Hs: (Machine.step (iso inL1) inL1 cap s d) => [[s' o]|] //.
  by rewrite (IH s' (Machine.inv_step eq (fun _ => None) Lcode inL1 cap x fn ht tl s d s' o
                       Hsh Hinv Hne Hs)).
Qed.

Theorem run_until_region_entry inL1 inL2 x s D :
  Machine.body_ok Lcode inL1 cap x ->
  (forall a, Machine.x_body x a = true -> inL2 a = true) ->
  Machine.pc s = Machine.x_entry x -> Machine.ms s = false -> Machine.rsb s = [::] ->
  Machine.run_until (iso inL1) inL1 cap (Machine.x_exit x) s D =
  Machine.run_until (iso inL2) inL2 cap (Machine.x_exit x) s D.
Proof.
  move=> [fn [ht [tl Hsh]]] Hsub Hpc Hms Hrsb.
  exact: (run_until_region D Hsh Hsub
            (Machine.inv_entry Lcode inL1 cap x fn ht tl s Hsh Hpc Hms Hrsb)).
Qed.

Theorem sct_isolated_region inL1 inL2 x :
  Machine.body_ok Lcode inL1 cap x ->
  (forall a, Machine.x_body x a = true -> inL2 a = true) ->
  Machine.sct_isolated Lcode inL1 cap x <-> Machine.sct_isolated Lcode inL2 cap x.
Proof.
  move=> Hok Hsub. split=> H s D Hpc Hms Hrsb Hpre.
  - rewrite -(run_until_region_entry D Hok Hsub Hpc Hms Hrsb). exact: H.
  - rewrite (run_until_region_entry D Hok Hsub Hpc Hms Hrsb). exact: H.
Qed.

Theorem tseq_region deq inL1 inL2 x :
  Machine.body_ok Lcode inL1 cap x ->
  (forall a, Machine.x_body x a = true -> inL2 a = true) ->
  Machine.tseq deq Lcode inL1 cap x <-> Machine.tseq deq Lcode inL2 cap x.
Proof.
  move=> Hok Hsub. split=> H s D s' D' Hpc Hms Hrsb Hpre Hrun; apply: (H s D s' D') => //.
  - by rewrite (run_until_region_entry D Hok Hsub Hpc Hms Hrsb).
  - by rewrite -(run_until_region_entry D Hok Hsub Hpc Hms Hrsb).
Qed.

Lemma L_closed_cover (inL : addr -> bool) (rs : seq (addr -> bool)) :
  (forall r, List.In r rs -> Machine.L_closed Lcode r) ->
  (forall r, List.In r rs -> forall a, r a = true -> inL a = true) ->
  (forall a, inL a = true -> exists r, List.In r rs /\ r a = true) ->
  Machine.L_closed Lcode inL.
Proof.
  move=> Hcl Hsub Hcov a i Ha Hc.
  have [r [Hr Hra]] := Hcov a Ha.
  have H := Hcl r Hr a i Hra Hc. have Hs := Hsub r Hr.
  case: i Hc H => [u lk|c t|t|tg|sv t|ld|] _ //=; try exact: Hs.
  all: by case=> /Hs -> /Hs ->.
Qed.

End REGION.

Section BOXED.

Context {Dt : Type}.
Variables (C Lcode : addr -> option (Machine.instr Dt)) (inL : addr -> bool) (cap : nat).
Variable exs : seq (Machine.export Dt).

Local Notation lstep := (Machine.step (Machine.link C Lcode inL) inL cap).
Local Notation lboxed := (Machine.boxed inL exs).

Lemma boxed_entry s d s' o x :
  lstep s d = Some (s', o) -> lboxed s s' = Some x ->
  [/\ List.In x exs, Machine.pc s' = Machine.x_entry x, Machine.ms s' = false,
      Machine.rsb s' = [::] & Machine.x_pre x s' = true].
Proof.
  move=> _ Hbox.
  have [_ [Hpc [Hms [Hr Hpre]]]] := Machine.boxed_entry _ _ _ _ _ Hbox.
  split => //. exact: (Machine.boxed_in _ _ _ _ _ Hbox).
Qed.

Lemma boxed_enter s d s' o x :
  lstep s d = Some (s', o) -> lboxed s s' = Some x ->
  inL (Machine.pc s) = false /\
  exists i, C (Machine.pc s) = Some i /\
            Machine.outcome i (Machine.pc s) (Machine.dat s) =
            (Machine.x_entry x, Machine.dat s').
Proof.
  move=> Hstep Hbox.
  have [HL _] := Machine.boxed_entry _ _ _ _ _ Hbox.
  have [_ H] := Machine.boxed_outcome _ _ _ _ _ _ _ _ _ _ Hstep Hbox.
  by split.
Qed.

End BOXED.

Section CHECKM.

Context {syscall_state : Type} {sc_sem : syscall.syscall_sem syscall_state}
  `{asm_d : asm} {call_conv : calling_convention} {asm_scsem : asm_syscall_sem}
  {vregs : veneer_regs_info} {avs : asm_veneer_sem}.

Local Notation mstate := (Machine.state asmmem).

Variable p : asm_prog.
Variable jmpi_ret : asm_arg -> bool.
Variables pro tail : seq ((asmmem -> asmmem) * (asmmem -> seq obs)).
Variable xret : asmmem -> addr * asmmem * seq obs.
Variable fb_dat : addr -> asmmem -> asmmem.
Variable fb_cond : addr -> asmmem -> bool.
Variable fb_tgt : addr -> asmmem -> addr.
Variable is_fence : asm_i_r -> bool.
Variable before_fence : asm_code -> bool.
Variable allow_poppc : bool.
Variable cap : nat.

Local Notation fcode := (Checker.fcode p jmpi_ret pro tail xret fb_dat fb_cond fb_tgt is_fence).
Local Notation inR := (Checker.inR p pro tail).
Local Notation reach := (Checker.reach p).
Local Notation check_export :=
  (Checker.check_export p jmpi_ret is_fence before_fence allow_poppc).

Definition regions (fs : seq funname) : seq funname := flatten [seq reach f | f <- fs].

Lemma inR_cat R1 R2 a : inR (R1 ++ R2) a = inR R1 a || inR R2 a.
Proof. exact: has_cat. Qed.

Lemma inR_regions fs a : inR (regions fs) a = has (fun f => inR (reach f) a) fs.
Proof.
  elim: fs => [|f fs IH]; first by [].
  have -> : regions (f :: fs) = reach f ++ regions fs by [].
  by rewrite inR_cat IH.
Qed.

Lemma B_regions fs f : List.In f fs -> forall a, inR (reach f) a = true -> inR (regions fs) a = true.
Proof. move=> Hf a Ha. rewrite inR_regions. exact: (In_has (P := fun g => inR (reach g) a) Hf Ha). Qed.

Lemma check_export_fd f : check_export f cap = true -> exists fd, get_fundef (asm_funcs p) f = Some fd.
Proof. rewrite /boundary_check.check_export. case: get_fundef => [fd|] //. by exists fd. Qed.

(* Theorem 4 of the paper for several exports. *)
Theorem check_sound_multi (fs : seq funname) :
  (forall f, List.In f fs -> check_export f cap = true) ->
  Machine.L_closed fcode (inR (regions fs)) /\
  forall f fd, List.In f fs -> get_fundef (asm_funcs p) f = Some fd ->
    forall pre pub xleak xlen xok post,
      Machine.body_ok fcode (inR (regions fs)) cap
        (Checker.fx p pro tail f fd (reach f) pre pub xleak xlen xok post).
Proof.
  move=> Hck. split.
  - apply: (L_closed_cover (rs := [seq inR (reach f) | f <- fs])).
    + move=> r Hr. have [f [Hf ->]] := In_map Hr.
      have [fd Hfd] := check_export_fd (Hck f Hf).
      exact: (proj2 (Checker.check_sound pro tail xret fb_dat fb_cond fb_tgt Hfd (Hck f Hf)
                       (fun _ => true) (fun _ => [::]) (fun _ _ => [::]) (fun _ _ => 0)
                       (fun _ _ => true) id)).
    + move=> r Hr. have [f [Hf ->]] := In_map Hr. exact: B_regions Hf.
    + move=> a. rewrite inR_regions => /has_In [f [Hf Ha]].
      exists (inR (reach f)). split => //. exact: (map_In (fun g => inR (reach g)) Hf).
  - move=> f fd Hf Hfd pre pub xleak xlen xok post.
    apply: body_ok_widen
      (proj1 (Checker.check_sound pro tail xret fb_dat fb_cond fb_tgt Hfd (Hck f Hf)
                pre pub xleak xlen xok post)) _.
    exact: B_regions Hf.
Qed.

Section EXPORTS.

Variable K : Type.
Variable ks : seq K.
Variables (fn : K -> funname) (fd : K -> asm_fundef).
Hypothesis Hfd : forall k, get_fundef (asm_funcs p) (fn k) = Some (fd k).
Hypothesis Hck : forall k, check_export (fn k) cap = true.

Variables (pre : K -> mstate -> bool) (pub : K -> mstate -> seq Z)
  (xleak : K -> seq Z -> seq Boundary.directive -> seq obs)
  (xlen : K -> seq Z -> seq Boundary.directive -> nat)
  (xok : K -> seq Z -> seq Boundary.directive -> bool).

Local Notation B k := (inR (reach (fn k))).
Local Notation Lam := (inR (regions (map fn ks))).
Local Notation good k := (JasminEmbed.good p pro tail (fn k) (pre k)).
Local Notation xe k := (JasminEmbed.x_exit_j p pro tail (fn k) (fd k)).

Lemma B_Lam k : List.In k ks -> forall a, B k a = true -> Lam a = true.
Proof. move=> Hk. exact: B_regions (map_In fn Hk). Qed.

Lemma Lam_closed : Machine.L_closed fcode Lam.
Proof. apply: (proj1 (check_sound_multi _)) => f Hf. have [k [_ ->]] := In_map Hf. exact: Hck. Qed.

Section SETTLED.

Variable S : forall k t, good k t = true ->
  exists n, Machine.crun (Machine.isolated fcode (B k)) (B k) cap (xe k) t n <> None.

Local Notation FX k := (Checker.fexport (pub k) (xleak k) (xlen k) (xok k) (@S k)).
Local Notation FXs := (map (fun k => FX k) ks).

(* SCT on its own is assumed for each export's own region, as in
   EndToEnd.v. *)
Theorem multi_parts k :
  List.In k ks -> Machine.sct_isolated fcode (B k) cap (FX k) ->
  [/\ Machine.x_proper eq (FX k), Machine.body_ok fcode Lam cap (FX k),
      Machine.sct_isolated fcode Lam cap (FX k) & Machine.tseq eq fcode Lam cap (FX k)].
Proof.
  move=> Hk Hsct.
  assert (Hok : Machine.body_ok fcode (B k) cap (FX k))
    by exact: (proj1 (Checker.check_sound pro tail xret fb_dat fb_cond fb_tgt (Hfd k) (Hck k)
                        _ _ _ _ _ _)).
  have Hsub := B_Lam Hk.
  split.
  - exact: Checker.fexport_proper.
  - exact: body_ok_widen Hok Hsub.
  - exact: (proj1 (sct_isolated_region Hok Hsub) Hsct).
  - exact: (proj1 (tseq_region eq Hok Hsub) (Checker.fexport_tseq (S := @S k))).
Qed.

Theorem jasmin_real_ideal_multi_S
    (H_sct : forall k, Machine.sct_isolated fcode (B k) cap (FX k)) :
  forall C D s, Machine.exec_real C fcode Lam cap s D =
                Machine.exec_ideal C fcode Lam cap FXs (Datatypes.length D) s D.
Proof.
  move=> C.
  apply: (Machine.exec_real_ideal eq C fcode Lam cap FXs);
    [exact: Checker.code_wf_eq | exact: Checker.code_wf_eq |].
  move=> x Hx. have [k [Hk ->]] := In_map Hx.
  have [Hp Hok Hsct Hseq] := multi_parts Hk (H_sct k).
  split; first exact: Hp.
  exact: Machine.implements_of_parts.
Qed.

(* Corollary 1 of the paper in this setting. *)
Corollary jasmin_sct_transfer_multi_S
    (H_sct : forall k, Machine.sct_isolated fcode (B k) cap (FX k))
    C (low : mstate -> mstate -> Prop) :
  (forall s1 s2 D, low s1 s2 ->
     Machine.exec_ideal C fcode Lam cap FXs (Datatypes.length D) s1 D =
     Machine.exec_ideal C fcode Lam cap FXs (Datatypes.length D) s2 D) ->
  forall s1 s2 D, low s1 s2 ->
    Machine.exec_real C fcode Lam cap s1 D = Machine.exec_real C fcode Lam cap s2 D.
Proof.
  move=> Hideal s1 s2 D Hlow.
  rewrite !(jasmin_real_ideal_multi_S H_sct). exact: Hideal.
Qed.

Corollary jasmin_boxed_reach_multi C s s1 d s2 o :
  Machine.Inv Lam s -> Machine.reach C fcode Lam cap s s1 ->
  Machine.step (Machine.link C fcode Lam) Lam cap s1 d = Some (s2, o) ->
  Machine.boxed Lam FXs s1 s2 = Machine.boxed_any Lam FXs s1 s2.
Proof. apply: Machine.boxed_reach. exact: Lam_closed. Qed.

End SETTLED.

(* Theorem 5 of the paper for several exports. *)
Theorem jasmin_real_ideal_multi (Ht : forall k, Checker.jterm p pro tail (fn k) (fd k) (pre k))
    (H_sct : forall k, Machine.sct_isolated fcode (B k) cap
       (Checker.fexport (pub k) (xleak k) (xlen k) (xok k)
          (Checker.fsettles xret fb_dat fb_cond fb_tgt (Hfd k) (Hck k)
             (pub k) (xleak k) (xlen k) (xok k) (Ht k)))) :
  forall C D s, Machine.exec_real C fcode Lam cap s D =
    Machine.exec_ideal C fcode Lam cap
      [seq Checker.fexport (pub k) (xleak k) (xlen k) (xok k)
             (Checker.fsettles xret fb_dat fb_cond fb_tgt (Hfd k) (Hck k)
                (pub k) (xleak k) (xlen k) (xok k) (Ht k)) | k <- ks]
      (Datatypes.length D) s D.
Proof. exact: (jasmin_real_ideal_multi_S H_sct). Qed.

End EXPORTS.

End CHECKM.

Section MULTI.

Context
  {reg regx xreg rflag cond asm_op extra_op syscall_state : Type}
  {sc_sem : syscall.syscall_sem syscall_state}
  {asm_e : asm_extra reg regx xreg rflag cond asm_op extra_op}
  {call_conv : calling_convention}
  {asm_scsem : asm_syscall_sem}
  {vregs : veneer_regs_info} {avs : asm_veneer_sem}.

Local Notation mstate := (Machine.state asmmem).
Local Notation jagree := PostLink.jagree.
Local Notation jpubR := PostLink.jpubR.
Local Notation jpubM := PostLink.jpubM.
Local Notation R_G := EndToEnd.R_G.
Local Notation with_inv := EndToEnd.with_inv.

Variable aparams : arch_params.architecture_params.
Hypothesis haparams : arch_params_proof.h_architecture_params aparams.
Variable cparams : compiler_params.
Hypothesis print_uprogP : forall s p, cparams.(print_uprog) s p = p.
Hypothesis print_sprogP : forall s p, cparams.(print_sprog) s p = p.
Hypothesis print_linearP : forall s p, cparams.(print_linear) s p = p.
Variables (entries : seq funname) (up : uprog (asmop := _asmop)) (xp : asm_prog).
Hypothesis ok_xp : compile_prog_to_asm aparams cparams entries up = ok xp.

Variable jmpi_ret : asm_arg -> bool.
Variables (pro tail : seq ((asmmem -> asmmem) * (asmmem -> seq obs))).
Variable xret : asmmem -> addr * asmmem * seq obs.
Variables (fb_dat : addr -> asmmem -> asmmem) (fb_cond : addr -> asmmem -> bool)
  (fb_tgt : addr -> asmmem -> addr).
Variables (is_fence : asm_i_r -> bool) (before_fence : asm_code -> bool)
  (allow_poppc : bool) (cap : nat).

Variables (pro_w tail_w : pred asm_typed_reg).
Hypothesis Hpro : forall m r, ~~ pro_w r -> preserved_register r m (JasminEmbed.apply_basics pro m).
Hypothesis Htail : forall m r, ~~ tail_w r -> preserved_register r m (JasminEmbed.apply_basics tail m).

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

Local Notation fcode := (Checker.fcode xp jmpi_ret pro tail xret fb_dat fb_cond fb_tgt is_fence).
Local Notation B k := (Checker.inR xp pro tail (Checker.reach xp (fn k))).
Local Notation Lam := (Checker.inR xp pro tail (regions xp (map fn ks))).
Local Notation good k := (JasminEmbed.good xp pro tail (fn k) (pre k)).
Local Notation xe k := (JasminEmbed.x_exit_j xp pro tail (fn k) (fd k)).
Local Notation entry k := (JasminEmbed.base xp pro tail (fn k)).

Hypothesis Hsrc : forall k, PostLink.src_link up xp (fn k) (fd k) pro tail (pre k).

Lemma multi_settles : forall k t, good k t = true ->
  exists n, Machine.crun (Machine.isolated fcode (B k)) (B k) cap (xe k) t n <> None.
Proof.
  move=> k.
  exact: (EndToEnd.fexport_settles haparams print_uprogP print_sprogP print_linearP ok_xp
            (@ok_fn k) (@hcrs k) (@Hfd k) xret fb_dat fb_cond fb_tgt (@Hck k)
            (pub k) (xleak k) (xlen k) (xok k) (@Hsrc k)).
Qed.

Variable S : forall k t, good k t = true ->
  exists n, Machine.crun (Machine.isolated fcode (B k)) (B k) cap (xe k) t n <> None.

Local Notation FX k := (Checker.fexport (pub k) (xleak k) (xlen k) (xok k) (@S k)).
Local Notation FXs := (map (fun k => FX k) ks).

Variables (oreg : K -> asm_typed_reg -> Unwinding.output)
  (omem : K -> seq Z -> pointer -> Unwinding.output).
Hypothesis Hshape : forall k,
  EndToEnd.src_shape_x aparams cparams entries up pro_w tail_w (pub k) (xleak k) (xlen k)
    (xok k) (@S k) (oreg k) (omem k).
Hypothesis Hra : forall k t, good k t = true ->
  Checker.ra_run xp jmpi_ret (JasminEmbed.endpc (fn k) (fd k))
    (JasminEmbed.jentry (fn k) (fd k) (JasminEmbed.m0_of pro t)) [::].
Hypothesis H_sct : forall k, Machine.sct_isolated fcode (B k) cap (FX k).

(* [G] labels the context's state and is shared by all exports, since U1 and
   U2 are about one relation. [Gin k] labels each entry state of export [k].
   Each export meets the side conditions of EndToEnd.v. *)
Variables (G : PostLink.jlabelling) (Gin : K -> PostLink.jlabelling).
Hypothesis Hkind : forall k r o,
  PostLink.ckind aparams cparams entries up (fn k) (fd k) pro_w tail_w r = Some o -> oreg k r = o.
Hypothesis Hcompat : forall k, PostLink.jcompat (Gin k) G (oreg k) (omem k).
Hypothesis Hpub : forall k t1 t2, good k t1 = true -> good k t2 = true ->
  jagree (Gin k) (Machine.dat t1) (Machine.dat t2) -> pub k t1 = pub k t2.

Variable C : addr -> option (Machine.instr asmmem).

Local Notation lstep := (Machine.step (Machine.link C fcode Lam) Lam cap).
Local Notation lboxed := (Machine.boxed Lam FXs).

Definition call_agree_multi (R : mstate -> mstate -> Prop) : Prop :=
  forall k, List.In k ks ->
  forall s1 s2 d s1' s2' o1 o2, R s1 s2 ->
    lstep s1 d = Some (s1', o1) -> lstep s2 d = Some (s2', o2) ->
    lboxed s1 s1' = Some (FX k) -> lboxed s2 s2' = Some (FX k) ->
    jagree (Gin k) (Machine.dat s1') (Machine.dat s2').

Lemma xpost_exit_multi k t : good k t = true ->
  exists js', Machine.x_post (FX k) t = EndToEnd.xst xp (fn k) (fd k) pro tail js'.
Proof.
  exact: (EndToEnd.xpost_exit haparams print_uprogP print_sprogP print_linearP ok_xp (@ok_fn k)
            (@hcrs k) (@Hfd k) (@Hck k) (pub k) (xleak k) (xlen k) (xok k) (@S k) (@Hsrc k)
            (@Hra k)).
Qed.

Lemma box_agree_multi k t1 t2 :
  good k t1 = true -> good k t2 = true ->
  jagree (Gin k) (Machine.dat t1) (Machine.dat t2) ->
  pub k t1 = pub k t2 /\ R_G G (Machine.x_post (FX k) t1) (Machine.x_post (FX k) t2).
Proof.
  exact: (EndToEnd.box_agree haparams print_uprogP print_sprogP print_linearP ok_xp (@ok_fn k)
            (@hcrs k) (@Hfd k) (@Hck k) Hpro Htail (@Hsrc k) (@Hshape k) (@Hra k) (@Hkind k)
            (@Hcompat k) (@Hpub k)).
Qed.

Lemma boxed_good_multi s d s' o x :
  lstep s d = Some (s', o) -> lboxed s s' = Some x ->
  (exists k, List.In k ks /\ x = FX k) /\ (forall k, x = FX k -> good k s' = true).
Proof.
  move=> Hstep Hbox.
  have [Hin Hpc Hms Hr Hpre] := boxed_entry Hstep Hbox.
  split; first by have [k [Hk ->]] := In_map Hin; exists k.
  move=> k Ex. subst x. rewrite /JasminEmbed.good.
  have -> : Machine.pc s' = entry k by rewrite Hpc.
  rewrite Z.eqb_refl Hms Hr /=. exact: Hpre.
Qed.

Theorem unwind_box_RG_multi :
  call_agree_multi (R_G G) -> Machine.unwind_box C fcode Lam cap FXs (R_G G).
Proof.
  move=> Hcall s1 s2 d s1' s2' o1 o2 x HR E1 E2 B1 B2.
  have [[k [Hk Ex]] Hg1] := boxed_good_multi E1 B1.
  have [_ Hg2] := boxed_good_multi E2 B2.
  have G1 := Hg1 k Ex. have G2 := Hg2 k Ex. subst x.
  exact: box_agree_multi G1 G2 (Hcall k Hk _ _ _ _ _ _ _ HR E1 E2 B1 B2).
Qed.

Theorem unwind_box_RG_multi_inv (I : mstate -> Prop) :
  call_agree_multi (with_inv (R_G G) I) ->
  (forall k, List.In k ks -> forall s d s' o, I s -> lstep s d = Some (s', o) ->
     lboxed s s' = Some (FX k) -> I (Machine.x_post (FX k) s')) ->
  Machine.unwind_box C fcode Lam cap FXs (with_inv (R_G G) I).
Proof.
  move=> Hcall Hinv s1 s2 d s1' s2' o1 o2 x HR E1 E2 B1 B2.
  have [[k [Hk Ex]] Hg1] := boxed_good_multi E1 B1.
  have [_ Hg2] := boxed_good_multi E2 B2.
  have G1 := Hg1 k Ex. have G2 := Hg2 k Ex. subst x.
  have [Hp HR'] := box_agree_multi G1 G2 (Hcall k Hk _ _ _ _ _ _ _ HR E1 E2 B1 B2).
  case: HR => _ [I1 I2].
  split => //. split => //. split; [exact: Hinv k Hk _ _ _ _ I1 E1 B1 | exact: Hinv k Hk _ _ _ _ I2 E2 B2].
Qed.

(* Theorem 6 of the paper for several exports. *)
Theorem jasmin_robust_sct_multi :
  Machine.unwind_step C fcode Lam cap FXs (R_G G) ->
  call_agree_multi (R_G G) ->
  forall s1 s2 D, R_G G s1 s2 ->
    Machine.exec_real C fcode Lam cap s1 D = Machine.exec_real C fcode Lam cap s2 D.
Proof.
  move=> U1 Hcall.
  apply: (jasmin_sct_transfer_multi_S Hfd Hck H_sct).
  move=> t1 t2 D' H.
  exact: (Machine.ideal_sct_of_unwinding C fcode Lam cap FXs (R_G G) U1
            (unwind_box_RG_multi Hcall) t1 t2 H).
Qed.

Theorem jasmin_robust_sct_multi_inv (I : mstate -> Prop) :
  Machine.unwind_step C fcode Lam cap FXs (with_inv (R_G G) I) ->
  call_agree_multi (with_inv (R_G G) I) ->
  (forall k, List.In k ks -> forall s d s' o, I s -> lstep s d = Some (s', o) ->
     lboxed s s' = Some (FX k) -> I (Machine.x_post (FX k) s')) ->
  forall s1 s2 D, with_inv (R_G G) I s1 s2 ->
    Machine.exec_real C fcode Lam cap s1 D = Machine.exec_real C fcode Lam cap s2 D.
Proof.
  move=> U1 Hcall Hinv.
  apply: (jasmin_sct_transfer_multi_S Hfd Hck H_sct).
  move=> t1 t2 D' H.
  exact: (Machine.ideal_sct_of_unwinding C fcode Lam cap FXs _ U1
            (unwind_box_RG_multi_inv Hcall Hinv) t1 t2 H).
Qed.

Lemma boxed_enter_multi s d s' o k :
  lstep s d = Some (s', o) -> lboxed s s' = Some (FX k) ->
  exists i, [/\ Lam (Machine.pc s) = false, C (Machine.pc s) = Some i
              & Machine.outcome i (Machine.pc s) (Machine.dat s) =
                (entry k, Machine.dat s')].
Proof.
  move=> Hstep Hbox.
  have [HL [i [HC HO]]] := boxed_enter Hstep Hbox.
  by exists i.
Qed.

Definition enter_ctx_multi : Prop :=
  forall k, List.In k ks -> Discharge.enter_ctx G (Gin k) C Lam (entry k).

Lemma call_agree_multi_enter (R : mstate -> mstate -> Prop) :
  (forall s1 s2, R s1 s2 -> R_G G s1 s2) ->
  (forall k, List.In k ks -> forall s1 s2 save, R s1 s2 -> Lam (Machine.pc s1) = false ->
     C (Machine.pc s1) = Some (Machine.Icall save (entry k)) ->
     jagree (Gin k) (save (Machine.pc s1 + 1)%Z (Machine.dat s1)).1
                    (save (Machine.pc s1 + 1)%Z (Machine.dat s2)).1) ->
  enter_ctx_multi ->
  (forall k, List.In k ks -> Discharge.keep_site (Gin k) C Lam (entry k) R) ->
  call_agree_multi R.
Proof.
  move=> HRG Hcall Hent Hkeep k Hk s1 s2 d s1' s2' o1 o2 HR E1 E2 B1 B2.
  have [Hpc [_ [_ Hag]]] := HRG _ _ HR.
  have [i [HB1 HC1 O1]] := boxed_enter_multi E1 B1.
  have [i2 [_ HC2 O2]] := boxed_enter_multi E2 B2.
  rewrite -Hpc HC1 in HC2. case: HC2 => Ei. subst i2. rewrite -Hpc in O2.
  apply: (Discharge.enter_agree (Hent k Hk) HB1 HC1 O1 O2 Hag).
  - move=> save Ei. subst i. exact: Hcall Hk _ _ _ HR HB1 HC1.
  - move=> Hkd. apply: (Hkeep k Hk _ _ _ HR HB1 HC1 Hkd). by rewrite O1.
Qed.

Definition push_ctx_multi (fbc : addr -> asmmem -> asmmem) : Prop :=
  forall k, List.In k ks -> forall a save, Lam a = false ->
    C a = Some (Machine.Icall save (entry k)) ->
    forall ra m, save ra m = Discharge.push_save fbc ra m.

Theorem call_agree_multi_push (R : mstate -> mstate -> Prop) fbc :
  (forall s1 s2, R s1 s2 -> R_G G s1 s2) ->
  push_ctx_multi fbc ->
  jpubR G (ARReg ad_rsp) ->
  (forall k, List.In k ks -> forall r, jpubR (Gin k) r -> jpubR G r) ->
  (forall k, List.In k ks -> forall s1 s2 save, R s1 s2 -> Lam (Machine.pc s1) = false ->
     C (Machine.pc s1) = Some (Machine.Icall save (entry k)) ->
     Discharge.push_site G (Gin k) fbc s1 s2) ->
  enter_ctx_multi ->
  (forall k, List.In k ks -> Discharge.keep_site (Gin k) C Lam (entry k) R) ->
  call_agree_multi R.
Proof.
  move=> HRG Hctx Hrsp HinR Hsite Hent Hkeep.
  apply: (call_agree_multi_enter HRG _ Hent Hkeep) => k Hk s1 s2 save HR HB1 HC1.
  have [Hpc [_ [_ Hag]]] := HRG _ _ HR.
  rewrite !(Hctx _ Hk _ _ HB1 HC1).
  case: (Hsite _ Hk _ _ _ HR HB1 HC1) => [[ok1 [ok2 HinM]] | [nok1 [nok2 Hfb]]].
  - exact: (Discharge.push_save_agree _ _ Hrsp Hag (HinR _ Hk) HinM ok1 ok2).
  - by rewrite !Discharge.push_save_fail // Z.add_simpl_r.
Qed.

Theorem call_agree_multi_push_inv (I : mstate -> Prop) fbc :
  push_ctx_multi fbc ->
  enter_ctx_multi ->
  jpubR G (ARReg ad_rsp) ->
  (forall k, List.In k ks -> forall r, jpubR (Gin k) r -> jpubR G r) ->
  (forall k, List.In k ks -> forall a, jpubM (Gin k) a -> jpubM G a) ->
  (forall k, List.In k ks -> forall s save, I s -> Lam (Machine.pc s) = false ->
     C (Machine.pc s) = Some (Machine.Icall save (entry k)) -> Discharge.push_ok (Machine.dat s)) ->
  call_agree_multi (with_inv (R_G G) I).
Proof.
  move=> Hctx Hent Hrsp HinR HinM Hok.
  have HRG : forall s1 s2, with_inv (R_G G) I s1 s2 -> R_G G s1 s2 by move=> s1 s2 [].
  apply: (call_agree_multi_push (fbc := fbc) HRG Hctx Hrsp HinR _ Hent);
    last by move=> k Hk; apply: Discharge.keep_site_sub HRG (HinR k Hk) (HinM k Hk).
  move=> k Hk s1 s2 save [[Hpc _] [I1 I2]] HB HC. left.
  split; first exact: (Hok k Hk s1 save I1 HB HC).
  split; last by move=> a /(HinM k Hk); left.
  by apply: (Hok k Hk s2 save I2); rewrite -Hpc.
Qed.

Theorem call_agree_multi_push_RG fbc :
  push_ctx_multi fbc ->
  enter_ctx_multi ->
  jpubR G (ARReg ad_rsp) ->
  (forall k, List.In k ks -> forall r, jpubR (Gin k) r -> jpubR G r) ->
  (forall k, List.In k ks -> forall a, jpubM (Gin k) a -> jpubM G a) ->
  (forall k, List.In k ks -> forall s1 s2 save, R_G G s1 s2 -> Lam (Machine.pc s1) = false ->
     C (Machine.pc s1) = Some (Machine.Icall save (entry k)) ->
     Discharge.push_ok (Machine.dat s1) = Discharge.push_ok (Machine.dat s2)) ->
  (forall k, List.In k ks -> forall a m1 m2, jagree G m1 m2 -> ~~ Discharge.push_ok m1 ->
     jagree (Gin k) (fbc a m1) (fbc a m2)) ->
  call_agree_multi (R_G G).
Proof.
  move=> Hctx Hent Hrsp HinR HinM Hsync Hfb.
  have HRG : forall s1 s2, R_G G s1 s2 -> R_G G s1 s2 by [].
  apply: (call_agree_multi_push (fbc := fbc) HRG Hctx Hrsp HinR _ Hent);
    last by move=> k Hk; apply: Discharge.keep_site_sub HRG (HinR k Hk) (HinM k Hk).
  move=> k Hk s1 s2 save HR HB HC. have := Hsync k Hk _ _ _ HR HB HC.
  have [_ [_ [_ Hag]]] := HR.
  case E1: (Discharge.push_ok (Machine.dat s1)) => /esym E2.
  - left. split => //. split; first by rewrite E2.
    by move=> a /(HinM k Hk); left.
  - right. rewrite /= E1 E2. split => //. split => //.
    apply: (Hfb k Hk _ _ _ Hag). by rewrite E1.
Qed.

Definition bl_ctx_multi (lr : reg_t) : Prop :=
  forall k, List.In k ks -> forall a save, Lam a = false ->
    C a = Some (Machine.Icall save (entry k)) ->
    forall ra m, save ra m = Discharge.lr_save lr ra m.

Definition lr_keep_site_multi (lr : reg_t) (R : mstate -> mstate -> Prop) : Prop :=
  forall k, List.In k ks -> Discharge.lr_keep_site (Gin k) C Lam (entry k) lr R.

Theorem call_agree_multi_bl (R : mstate -> mstate -> Prop) lr :
  (forall s1 s2, R s1 s2 -> R_G G s1 s2) ->
  bl_ctx_multi lr ->
  (forall k, List.In k ks -> forall r, jpubR (Gin k) r -> r = ARReg lr \/ jpubR G r) ->
  (forall k, List.In k ks -> forall a, jpubM (Gin k) a -> jpubM G a) ->
  enter_ctx_multi ->
  lr_keep_site_multi lr R ->
  call_agree_multi R.
Proof.
  move=> HRG Hctx HinR HinM Hent Hlr.
  apply: (call_agree_multi_enter HRG _ Hent).
  - move=> k Hk s1 s2 save HR HB1 HC1.
    have [Hpc [_ [_ Hag]]] := HRG _ _ HR.
    rewrite !(Hctx _ Hk _ _ HB1 HC1).
    exact: (Discharge.lr_save_agree _ Hag (HinR _ Hk) (HinM _ Hk)).
  - move=> k Hk. exact: (Discharge.keep_site_lr HRG (HinR k Hk) (HinM k Hk) (Hlr k Hk)).
Qed.

End MULTI.
