(* Unwinding criterion on the machine of BoundaryRSB.v, and its instance
   for a static labeling of registers and memory.

   [sct_transfer] reduces SCT of the real world to SCT of the ideal world,
   and this file proves the latter one step at a time. A relation R on
   states is an unwinding when it satisfies U1 and U2 of Section 4.5 of
   the paper, here [unwind_step] and [unwind_box]. Under U1, from related
   states and under the same directive, both steps are stuck or neither
   is, their observations are equal, both are boxed by the same export or
   neither is boxed, and their results are related if they are not boxed.
   Under U2, when steps from related states are boxed by the same export,
   both entry states have equal public parts and both exit states are
   related. From related states, the ideal world then produces equal
   observations by [ideal_sct_of_unwinding], and so does the real world by
   [real_sct_of_unwinding], Theorem 2 of the paper on this machine.
   Machine.v proves both theorems for its machine.

   A labeling marks registers and addresses public, and [R_G] relates
   states with equal pc, misspeculation flag and RSB that agree on public
   locations. Each register and address of an export's exit state has an
   output kind, one of [Keep], [Clear], [PubOf] for a public result and
   [Secret]. From these kinds, [unwind_box_RG] derives U2 for [R_G].
   PostLink.v reuses them for Jasmin's assembly state. *)

From Stdlib Require Import List ZArith Bool Lia.
From BoundarySCT Require Import Boundary BoundaryRSB.
Import ListNotations.
Open Scope Z_scope.

Definition box_entry (x : export) (s : state) : Prop :=
  pc s = x_entry x /\ ms s = false /\ rsb s = [] /\ x_pre x s = true.

Lemma step_none code inL sp cap s d :
  code (pc s) = None -> step code inL sp cap s d = None.
Proof. intros E. unfold step. rewrite E. reflexivity. Qed.

Record labelling : Type := mkLabelling {
  pubR : reg -> bool;
  pubM : addr -> bool }.

Definition agree (G : labelling) (s1 s2 : state) : Prop :=
  (forall r, pubR G r = true -> regs s1 r = regs s2 r) /\
  (forall a, pubM G a = true -> mem s1 a = mem s2 a).

Definition R_G (G : labelling) (s1 s2 : state) : Prop :=
  pc s1 = pc s2 /\ ms s1 = ms s2 /\ rsb s1 = rsb s2 /\ agree G s1 s2.

Definition with_inv (R : state -> state -> Prop) (I : state -> Prop) (s1 s2 : state) : Prop :=
  R s1 s2 /\ I s1 /\ I s2.

Lemma agree_upd_reg G r1 r2 x v1 v2 :
  (forall r, pubR G r = true -> r1 r = r2 r) -> (pubR G x = true -> v1 = v2) ->
  forall r, pubR G r = true -> upd_reg r1 x v1 r = upd_reg r2 x v2 r.
Proof.
  intros Hr Hv r Hp. unfold upd_reg.
  destruct (Nat.eqb_spec r x) as [->|_]; [exact (Hv Hp) | exact (Hr r Hp)].
Qed.

Lemma agree_upd_mem G m1 m2 a v1 v2 :
  (forall b, pubM G b = true -> m1 b = m2 b) -> (pubM G a = true -> v1 = v2) ->
  forall b, pubM G b = true -> upd_mem m1 a v1 b = upd_mem m2 a v2 b.
Proof.
  intros Hm Hv b Hp. unfold upd_mem.
  destruct (Z.eqb_spec b a) as [->|_]; [exact (Hv Hp) | exact (Hm b Hp)].
Qed.

(* A callee-saved register and memory outside an export's footprint are
   [Keep]. *)
Inductive output : Type :=
| Keep
| Clear
| PubOf (f : list val -> val)     (* a public result, a function of x_pub *)
| Secret.                         (* a secret result, any value *)

Definition out_ok (o : output) (p : list val) (old new : val) : Prop :=
  match o with
  | Keep => new = old
  | Clear => new = 0
  | PubOf f => new = f p
  | Secret => True
  end.

(* An address's kind may depend on the public part, as for a buffer at a
   pointer argument. *)
Definition post_shape (x : export) (oreg : reg -> output)
    (omem : list val -> addr -> output) : Prop :=
  forall s, box_entry x s ->
    pc (x_post x s) = x_exit x /\ ms (x_post x s) = false /\ rsb (x_post x s) = [] /\
    (forall r, out_ok (oreg r) (x_pub x s) (regs s r) (regs (x_post x s) r)) /\
    (forall a, out_ok (omem (x_pub x s) a) (x_pub x s) (mem s a) (mem (x_post x s) a)).

Definition out_compat (o : output) (pub_in pub_out : bool) : Prop :=
  pub_out = true ->
  match o with
  | Keep => pub_in = true
  | Clear | PubOf _ => True
  | Secret => False
  end.

Definition compat (Gin Gout : labelling) (oreg : reg -> output)
    (omem : list val -> addr -> output) : Prop :=
  (forall r, out_compat (oreg r) (pubR Gin r) (pubR Gout r)) /\
  (forall p a, out_compat (omem p a) (pubM Gin a) (pubM Gout a)).

Definition reads_public (G : labelling) (x : export) : Prop :=
  forall s1 s2, box_entry x s1 -> box_entry x s2 -> agree G s1 s2 ->
    x_pub x s1 = x_pub x s2.

Theorem box_preserves_RG Gin Gout x oreg omem s1 s2 :
  post_shape x oreg omem -> compat Gin Gout oreg omem -> reads_public Gin x ->
  box_entry x s1 -> box_entry x s2 -> R_G Gin s1 s2 ->
  x_pub x s1 = x_pub x s2 /\ R_G Gout (x_post x s1) (x_post x s2).
Proof.
  intros Hsh (HcR & HcM) Hpub E1 E2 (_ & _ & _ & Hag).
  pose proof Hag as (Hr & Hm).
  assert (Hp : x_pub x s1 = x_pub x s2) by exact (Hpub s1 s2 E1 E2 Hag).
  split; [exact Hp|].
  destruct (Hsh s1 E1) as (Hpc1 & Hms1 & Hrsb1 & Hreg1 & Hmem1).
  destruct (Hsh s2 E2) as (Hpc2 & Hms2 & Hrsb2 & Hreg2 & Hmem2).
  unfold R_G, agree. rewrite Hpc1, Hpc2, Hms1, Hms2, Hrsb1, Hrsb2.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split.
  - intros r Hout. specialize (HcR r Hout). specialize (Hreg1 r). specialize (Hreg2 r).
    rewrite <- Hp in Hreg2.
    destruct (oreg r); cbn in HcR, Hreg1, Hreg2; rewrite ?Hreg1, ?Hreg2;
      [exact (Hr r HcR) | reflexivity | reflexivity | contradiction].
  - intros a Hout. specialize (HcM (x_pub x s1) a Hout).
    specialize (Hmem1 a). specialize (Hmem2 a). rewrite <- Hp in Hmem2.
    destruct (omem (x_pub x s1) a); cbn in HcM, Hmem1, Hmem2; rewrite ?Hmem1, ?Hmem2;
      [exact (Hm a HcM) | reflexivity | reflexivity | contradiction].
Qed.

Corollary box_preserves_RG_static G x oreg omem s1 s2 :
  post_shape x oreg omem ->
  (forall r, pubR G r = true -> oreg r <> Secret) ->
  (forall p a, pubM G a = true -> omem p a <> Secret) ->
  reads_public G x -> box_entry x s1 -> box_entry x s2 -> R_G G s1 s2 ->
  x_pub x s1 = x_pub x s2 /\ R_G G (x_post x s1) (x_post x s2).
Proof.
  intros Hsh HR HM. apply box_preserves_RG with (oreg := oreg) (omem := omem); [exact Hsh|].
  split.
  - intros r Hp. specialize (HR r Hp). destruct (oreg r); auto.
  - intros p a Hp. specialize (HM p a Hp). destruct (omem p a); auto.
Qed.

(* This agreement is the guarantee that clearing provides. A cleared
   location may be public after a call, whatever L computes. *)
Corollary cleared_agrees x oreg omem s1 s2 r :
  post_shape x oreg omem -> box_entry x s1 -> box_entry x s2 -> oreg r = Clear ->
  regs (x_post x s1) r = regs (x_post x s2) r.
Proof.
  intros Hsh E1 E2 Hc.
  destruct (Hsh s1 E1) as (_ & _ & _ & H1 & _). destruct (Hsh s2 E2) as (_ & _ & _ & H2 & _).
  specialize (H1 r). specialize (H2 r). rewrite Hc in H1, H2. cbn in H1, H2. congruence.
Qed.

Section UNWINDING.

Variable C : addr -> option instr.
Variable Lcode : addr -> option instr.
Variable inL : addr -> bool.
Variable sp : reg.
Variable cap : nat.
Variable exports : list export.

Local Notation lstep := (step (link C Lcode inL) inL sp cap).
Local Notation lboxed := (boxed C Lcode inL exports).
Local Notation ideal := (exec_ideal C Lcode inL sp cap exports).

(* U1. It asks for related results only at steps that are not boxed.
   Suppose instead that it asked for related results at every step, the
   call into a box included, and that U2 started from related entry
   states. Then R would hold at entry states. Since U1 must hold at every
   pair of related states, L's own committed run from an entry would have
   to keep R. The context's relation would have to prove L again. A
   relation within a static labeling cannot do so once that run loads a
   secret into a register that its labeling makes public. Clearing
   addresses this case, and [ClearingNeeded.entry_U1_fails] shows it on
   Machine.v's machine. So U2 starts from related states before a call,
   and both conditions remain one-step conditions. A criterion with that
   stronger U1, and with U2 from related entry states, follows as the
   corollary [ideal_sct_of_unwinding_entry]. *)
Definition unwind_step (R : state -> state -> Prop) : Prop :=
  forall s1 s2 d, R s1 s2 ->
    match lstep s1 d, lstep s2 d with
    | None, None => True
    | Some (s1', o1), Some (s2', o2) =>
        o1 = o2 /\ lboxed s1 s1' = lboxed s2 s2' /\
        (lboxed s1 s1' = None -> R s1' s2')
    | _, _ => False
    end.

(* U2 *)
Definition unwind_box (R : state -> state -> Prop) : Prop :=
  forall s1 s2 d s1' s2' o1 o2 x, R s1 s2 ->
    lstep s1 d = Some (s1', o1) -> lstep s2 d = Some (s2', o2) ->
    lboxed s1 s1' = Some x -> lboxed s2 s2' = Some x ->
    x_pub x s1' = x_pub x s2' /\ R (x_post x s1') (x_post x s2').

Theorem ideal_sct_of_unwinding (R : state -> state -> Prop) :
  unwind_step R -> unwind_box R ->
  forall s1 s2, R s1 s2 -> forall n D, ideal n s1 D = ideal n s2 D.
Proof.
  intros U1 U2 s1 s2 HR n. revert s1 s2 HR.
  induction n as [|n IH]; intros s1 s2 HR D; [reflexivity|].
  destruct D as [|d D]; [reflexivity|]. cbn [exec_ideal].
  pose proof (U1 s1 s2 d HR) as H.
  destruct (lstep s1 d) as [[s1' o1]|] eqn:E1, (lstep s2 d) as [[s2' o2]|] eqn:E2;
    try contradiction; [|reflexivity].
  destruct H as (<- & Hbox & HR').
  rewrite <- Hbox. destruct (lboxed s1 s1') as [x|] eqn:Hb.
  - destruct (U2 s1 s2 d s1' s2' o1 o1 x HR E1 E2 Hb (eq_sym Hbox))
      as [Hpub Hpost].
    rewrite Hpub. do 2 f_equal.
    destruct (x_ok x (x_pub x s2') D); [|reflexivity]. apply IH. exact Hpost.
  - f_equal. apply IH. exact (HR' eq_refl).
Qed.

(* Theorem 2 of the paper on this machine. *)
Corollary real_sct_of_unwinding (R : state -> state -> Prop) :
  (forall x, In x exports ->
     x_proper x /\ body_ok Lcode inL cap x /\
     sct_isolated Lcode inL sp cap x /\ tseq Lcode inL sp cap x) ->
  unwind_step R -> unwind_box R ->
  forall s1 s2 D, R s1 s2 ->
    exec_real C Lcode inL sp cap s1 D = exec_real C Lcode inL sp cap s2 D.
Proof.
  intros Hparts U1 U2.
  apply (sct_transfer C Lcode inL sp cap exports R Hparts).
  intros s1 s2 D HR. exact (ideal_sct_of_unwinding R U1 U2 s1 s2 HR (length D) D).
Qed.

(* Stronger U1, with related results at every step. *)
Definition unwind_step_entry (R : state -> state -> Prop) : Prop :=
  forall s1 s2 d, R s1 s2 ->
    match lstep s1 d, lstep s2 d with
    | None, None => True
    | Some (s1', o1), Some (s2', o2) =>
        o1 = o2 /\ lboxed s1 s1' = lboxed s2 s2' /\ R s1' s2'
    | _, _ => False
    end.

Definition unwind_box_entry (R : state -> state -> Prop) : Prop :=
  forall s1 s2 d s1' s2' o1 o2 x,
    lstep s1 d = Some (s1', o1) -> lstep s2 d = Some (s2', o2) ->
    lboxed s1 s1' = Some x -> lboxed s2 s2' = Some x -> R s1' s2' ->
    x_pub x s1' = x_pub x s2' /\ R (x_post x s1') (x_post x s2').

Lemma unwind_of_entry R :
  unwind_step_entry R -> unwind_box_entry R -> unwind_step R /\ unwind_box R.
Proof.
  intros U1 U2. split.
  - intros s1 s2 d HR. specialize (U1 s1 s2 d HR).
    destruct (lstep s1 d) as [[s1' o1]|], (lstep s2 d) as [[s2' o2]|]; try exact U1.
    destruct U1 as (Ho & Hb & HR'). auto.
  - intros s1 s2 d s1' s2' o1 o2 x HR E1 E2 B1 B2.
    specialize (U1 s1 s2 d HR). rewrite E1, E2 in U1. destruct U1 as (_ & _ & HR').
    exact (U2 s1 s2 d s1' s2' o1 o2 x E1 E2 B1 B2 HR').
Qed.

Corollary ideal_sct_of_unwinding_entry (R : state -> state -> Prop) :
  unwind_step_entry R -> unwind_box_entry R ->
  forall s1 s2, R s1 s2 -> forall n D, ideal n s1 D = ideal n s2 D.
Proof.
  intros U1 U2. destruct (unwind_of_entry R U1 U2) as [U1' U2'].
  exact (ideal_sct_of_unwinding R U1' U2').
Qed.

Lemma boxed_step s d s' o x :
  lstep s d = Some (s', o) -> lboxed s s' = Some x ->
  In x exports /\ box_entry x s' /\ inL (pc s) = false /\ ms s = false /\ d = Dstep /\
  link C Lcode inL (pc s) = Some (Icall (x_entry x)) /\
  s' = mkState (x_entry x) (upd_reg (regs s) sp (regs s sp - 1))
         (upd_mem (mem s) (regs s sp - 1) (pc s + 1)) (ms s) (rsb s) /\
  o = [Oaddr (regs s sp - 1)].
Proof.
  intros Hstep Hbox. unfold boxed in Hbox.
  destruct (link C Lcode inL (pc s)) as [i|] eqn:Hli; [|discriminate].
  destruct i; try discriminate.
  destruct (inL (pc s) || ms s) eqn:Hcm; [discriminate|].
  apply orb_false_iff in Hcm as [HL Hms].
  destruct (rsb s') eqn:Hrsb'; [|discriminate].
  apply find_some in Hbox as [Hin Hx].
  apply andb_prop in Hx as [Ht Hpre]. apply Z.eqb_eq in Ht. subst t.
  unfold step in Hstep. rewrite Hli in Hstep.
  destruct d; try discriminate.
  rewrite HL in Hstep. injection Hstep as Hs Ho.
  subst s'. cbn in Hrsb', Hpre.
  split; [exact Hin|]. split; [unfold box_entry; cbn; auto|].
  repeat split; auto.
Qed.

(* A call into L keeps [R_G G] when [G] makes the stack pointer public,
   since a call writes below the stack pointer. *)
Lemma call_step_RG G s1 s2 d s1' s2' o1 o2 t :
  pubR G sp = true -> R_G G s1 s2 -> link C Lcode inL (pc s1) = Some (Icall t) ->
  lstep s1 d = Some (s1', o1) -> lstep s2 d = Some (s2', o2) ->
  o1 = o2 /\ R_G G s1' s2'.
Proof.
  intros Hsp (Hpc & Hms & Hrsb & Hr & Hm) Hli E1 E2.
  unfold step in E1, E2. rewrite <- Hpc in E2. rewrite Hli in E1, E2.
  destruct d; try discriminate.
  injection E1 as <- <-. injection E2 as <- <-.
  rewrite <- (Hr sp Hsp), <- Hms, <- Hrsb.
  split; [reflexivity|].
  unfold R_G, agree; cbn. repeat split.
  - apply agree_upd_reg; [exact Hr | reflexivity].
  - apply agree_upd_mem; [exact Hm | reflexivity].
Qed.

Theorem unwind_box_RG G :
  pubR G sp = true ->
  (forall x, In x exports -> exists oreg omem,
     post_shape x oreg omem /\ compat G G oreg omem /\ reads_public G x) ->
  unwind_box (R_G G).
Proof.
  intros Hsp Hx s1 s2 d s1' s2' o1 o2 x HR E1 E2 B1 B2.
  destruct (boxed_step s1 d s1' o1 x E1 B1) as (Hin & Hen1 & _ & _ & _ & Hli & _).
  destruct (boxed_step s2 d s2' o2 x E2 B2) as (_ & Hen2 & _).
  destruct (call_step_RG G s1 s2 d s1' s2' o1 o2 (x_entry x) Hsp HR Hli E1 E2) as [_ HR'].
  destruct (Hx x Hin) as (oreg & omem & Hsh & Hc & Hp).
  exact (box_preserves_RG G G x oreg omem s1' s2' Hsh Hc Hp Hen1 Hen2 HR').
Qed.

Lemma unwind_box_inv R (I : state -> Prop) :
  unwind_box R ->
  (forall s d s' o x, I s -> lstep s d = Some (s', o) -> lboxed s s' = Some x ->
     I (x_post x s')) ->
  unwind_box (with_inv R I).
Proof.
  intros U2 HI s1 s2 d s1' s2' o1 o2 x (HR & I1 & I2) E1 E2 B1 B2.
  destruct (U2 s1 s2 d s1' s2' o1 o2 x HR E1 E2 B1 B2) as [Hp HR'].
  split; [exact Hp|]. split; [exact HR'|]. split; eauto.
Qed.

End UNWINDING.
