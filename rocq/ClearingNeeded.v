(* Register clearing is needed, for Section 4.6 and Table 2 of the paper.
   L's export has a fence before its exit and makes no internal call. It
   loads a secret through its argument r1 into r2, a caller-saved
   register, and clears r1. Calls and returns go through the stack, as on
   x86-64, over registers and memory from Concrete.v. Of its two variants,
   variant A, [cl = false], leaves the secret in r2, and variant B,
   [cl = true], clears r2.

     100  r2 := mem[r1]     load the secret
     101  r1 := 0           clear the argument
     102  r2 := 0           variant B (variant A: jmp 103, a no-op)
     103  fence
     104  ret               exit

     0    call 100          context's call
     10   r6 := mem[r2]     gadget

   An attacker sends the export's ret to the gadget. Since the fence comes
   before that ret, it does not stop speculation past it. Both variants
   meet every hypothesis of [sct_transfer] at every RSB capacity, so in
   each, the real world equals the ideal world. In variant A, the box
   leaves the secret in r2, the gadget observes it, and neither world is
   SCT. In variant B, both worlds are SCT, by unwinding conditions U1 and
   U2 with a static labeling, in [clearing_needed]. *)

From Stdlib Require Import List ZArith Bool Lia.
From BoundarySCT Require Import Boundary Machine Concrete.
Import ListNotations.
Open Scope Z_scope.

Definition inX (a : addr) : bool := (100 <=? a) && (a <=? 104).

Definition libv (cl : bool) (a : addr) : option ins :=
  if a =? 100 then Some (Load 2%nat 1%nat)
  else if a =? 101 then Some (Op 1%nat (fun _ => 0) [])
  else if a =? 102 then Some (if cl then Op 2%nat (fun _ => 0) [] else Jmp 103)
  else if a =? 103 then Some Fence
  else if a =? 104 then Some Ret
  else None.

Definition post_regs_c (cl : bool) (t : RM) : reg -> val :=
  upd_reg (upd_reg (rg t) 2%nat (if cl then 0 else mm t (rg t 1%nat))) 1%nat 0.

Definition xv (cl : bool) : export RM := {|
  x_entry := 100;
  x_exit := 104;
  x_body := inX;
  x_pre := fun _ => true;
  x_pub := fun s => [rg (dat s) 1%nat];
  x_leak := fun p D => match D with Dstep :: _ => [Oaddr (nth 0 p 0)] | _ => [] end;
  x_len := fun _ _ => 4%nat;
  x_ok := fun _ D =>
    match D with Dstep :: Dstep :: Dstep :: Dstep :: _ => true | _ => false end;
  x_post := fun s => mkState 104 (post_regs_c cl (dat s), mm (dat s)) false [] |}.

Definition gadget : addr := 10.

Definition ctx (a : addr) : option ins :=
  if a =? 0 then Some (Call 100)
  else if a =? gadget then Some (Load 6%nat 2%nat)
  else None.

Definition R0 (r : reg) : val :=
  if Nat.eqb r 0 then 1000 else if Nat.eqb r 1 then 50 else 0.

Definition M0 (v : val) (a : addr) : val := if a =? 50 then v else 0.

Definition init (v : val) : state RM := mkState 0 (R0, M0 v) false [].

Definition low (s1 s2 : state RM) : Prop := exists v1 v2, s1 = init v1 /\ s2 = init v2.

Lemma inX_cases a :
  inX a = true -> a = 100 \/ a = 101 \/ a = 102 \/ a = 103 \/ a = 104.
Proof.
  unfold inX. intros Ha. apply andb_prop in Ha as [H1 H2].
  apply Z.leb_le in H1, H2. lia.
Qed.

Lemma body_c cl k : body_ok (prog (libv cl)) inX k (xv cl).
Proof.
  exists (fun _ => 0%nat), (fun _ => 0%nat), (fun _ => false). unfold body_shape; cbn.
  split; [repeat split; lia|].
  split; [repeat split|].
  split; [intros a Ha; exact Ha|].
  intros a i Ha Hi Hne.
  destruct (inX_cases a Ha) as [-> | [-> | [-> | [-> | ->]]]];
    try (exfalso; apply Hne; reflexivity);
    destruct cl; cbn in Hi; injection Hi as <-; cbn; repeat split.
Qed.

Lemma proper_c cl : x_proper deq (xv cl).
Proof.
  intros [p1 t1 b1 l1] [p2 t2 b2 l2] (Hp & [Hr Hm] & Hb & Hl). cbn in *.
  rewrite (Hr 1%nat). split; [reflexivity|]. split; [reflexivity|].
  unfold seqv, deq, post_regs_c; cbn. repeat split; intros;
    unfold upd_reg; rewrite ?Hr, ?Hm; reflexivity.
Qed.

Lemma sct_c cl k : sct_isolated (prog (libv cl)) inX k (xv cl).
Proof.
  intros [pc0 [R M] ms0 rsb0] D Hpc Hms Hrsb _; cbn in Hpc, Hms, Hrsb; subst pc0 ms0 rsb0.
  destruct cl; split_run 6%nat simp auto.
Qed.

Lemma tseq_c cl k : tseq deq (prog (libv cl)) inX k (xv cl).
Proof.
  intros [pc0 [R M] ms0 rsb0] D s' D' Hpc Hms Hrsb _; cbn in Hpc, Hms, Hrsb; subst pc0 ms0 rsb0.
  revert s' D'.
  destruct cl; split_run 6%nat simp
    ltac:(intros s' D' Hrun;
          first [discriminate Hrun | injection Hrun as <- _; unfold post_regs_c; seqv_solve]).
Qed.

Lemma parts_c cl k :
  forall x, In x [xv cl] ->
    x_proper deq x /\ body_ok (prog (libv cl)) inX k x /\
    sct_isolated (prog (libv cl)) inX k x /\ tseq deq (prog (libv cl)) inX k x.
Proof.
  intros x [<- | []].
  split; [apply proper_c|]. split; [apply body_c|]. split; [apply sct_c | apply tseq_c].
Qed.

Corollary real_ideal_c cl k :
  forall D s, exec_real (prog ctx) (prog (libv cl)) inX k s D =
              exec_ideal (prog ctx) (prog (libv cl)) inX k [xv cl] (length D) s D.
Proof.
  apply (exec_real_ideal deq); [apply prog_wf | apply prog_wf|].
  intros x Hx. destruct (parts_c cl k x Hx) as (Hp & Hok & Hsct & Hseq).
  split; [exact Hp|]. apply implements_of_parts; assumption.
Qed.

Definition attack : list directive :=
  [Dstep; Dstep; Dstep; Dstep; Dstep; Dret gadget; Dstep].

Lemma ideal_attack cl k v :
  exec_ideal (prog ctx) (prog (libv cl)) inX k [xv cl] (length attack) (init v) attack =
  [Oaddr 999; Oaddr 50; Oaddr 999; Opc gadget; Oaddr (if cl then 0 else v)].
Proof. destruct cl; reflexivity. Qed.

Lemma real_attack cl k v :
  exec_real (prog ctx) (prog (libv cl)) inX k (init v) attack =
  [Oaddr 999; Oaddr 50; Oaddr 999; Opc gadget; Oaddr (if cl then 0 else v)].
Proof. destruct cl; reflexivity. Qed.

Lemma low78 : low (init 7) (init 8).
Proof. exists 7, 8. split; reflexivity. Qed.

Lemma A_ideal_not_sct k :
  ~ (forall s1 s2 D, low s1 s2 ->
       exec_ideal (prog ctx) (prog (libv false)) inX k [xv false] (length D) s1 D =
       exec_ideal (prog ctx) (prog (libv false)) inX k [xv false] (length D) s2 D).
Proof.
  intros H. specialize (H (init 7) (init 8) attack low78).
  rewrite !ideal_attack in H. discriminate H.
Qed.

Lemma A_real_not_sct k :
  ~ (forall s1 s2 D, low s1 s2 ->
       exec_real (prog ctx) (prog (libv false)) inX k s1 D =
       exec_real (prog ctx) (prog (libv false)) inX k s2 D).
Proof.
  intros H. specialize (H (init 7) (init 8) attack low78).
  rewrite !real_attack in H. discriminate H.
Qed.

Record labelling : Type := mkLabelling {
  pubR : reg -> bool;
  pubM : addr -> bool }.

Definition agree (G : labelling) (s1 s2 : state RM) : Prop :=
  (forall r, pubR G r = true -> rg (dat s1) r = rg (dat s2) r) /\
  (forall a, pubM G a = true -> mm (dat s1) a = mm (dat s2) a).

Definition R_G (G : labelling) (s1 s2 : state RM) : Prop :=
  pc s1 = pc s2 /\ ms s1 = ms s2 /\ rsb s1 = rsb s2 /\ agree G s1 s2.

Definition G_c : labelling :=
  mkLabelling (fun r => negb (Nat.eqb r 6)) (fun a => negb (a =? 50)).

(* [RB] is [R_G G_c] restricted to invariant [Inv]. U1 covers every step
   of a linked program, steps in L's code included. After a box, an
   attacker can send the export's ret into L's body by [Dret 100]. Two
   facts keep a static labeling valid there. First, each box ends its
   call with argument r1 cleared, so L's load at 100, run transiently
   after a box, does not put the secret into r2, which is public. Second,
   sp stays above the secret. A ret that goes to its actual target
   observes the word at sp by [Opc], so [RB] bounds sp from below by
   [spfloor]. Address 0 holds the only call. When that call is not boxed,
   it misspeculates and runs into the fence. *)

Definition spfloor (p : addr) (b : bool) : Z :=
  if (100 <=? p) && (p <=? 103) then (if b then 998 else 999)
  else if (p =? 0) && negb b then 1000 else 999.

Lemma spfloor_le p b : spfloor p b <= 1000.
Proof. unfold spfloor. destruct ((100 <=? p) && (p <=? 103)), b, (p =? 0); cbn; lia. Qed.

Definition Inv (s : state RM) : Prop :=
  rsb s = [] /\ (rg (dat s) 1%nat = 50 -> pc s = 0 /\ ms s = false) /\
  spfloor (pc s) (ms s) <= rg (dat s) sp.

Definition RB (s1 s2 : state RM) : Prop := R_G G_c s1 s2 /\ Inv s1 /\ Inv s2.

Lemma low_RB s1 s2 : low s1 s2 -> RB s1 s2.
Proof.
  intros (v1 & v2 & -> & ->). unfold RB, R_G, agree, Inv, init; cbn.
  repeat split; try discriminate; try lia.
  intros a Ha. unfold M0. apply negb_true_iff in Ha. rewrite Ha. reflexivity.
Qed.

Lemma RB_intro p r1 r2 m1 m2 b :
  (forall r, r <> 6%nat -> r1 r = r2 r) ->
  (forall a, a <> 50 -> m1 a = m2 a) ->
  (r1 1%nat = 50 -> p = 0 /\ b = false) -> spfloor p b <= r1 sp ->
  (r2 1%nat = 50 -> p = 0 /\ b = false) -> spfloor p b <= r2 sp ->
  RB (mkState p (r1, m1) b []) (mkState p (r2, m2) b []).
Proof.
  intros Hr Hm H1 F1 H2 F2. unfold RB, R_G, agree, Inv; cbn.
  split; [|tauto].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split.
  - intros r Hp. apply Hr. intros ->. discriminate Hp.
  - intros a Hp. apply Hm. intros ->. discriminate Hp.
Qed.

Lemma pc_cases cl p :
  p = 0 \/ p = gadget \/ p = 100 \/ p = 101 \/ p = 102 \/ p = 103 \/ p = 104 \/
  link (prog ctx) (prog (libv cl)) inX p = None.
Proof.
  destruct (inX p) eqn:H.
  - apply inX_cases in H. tauto.
  - destruct (Z.eqb_spec p 0) as [|H0]; [tauto|].
    destruct (Z.eqb_spec p gadget) as [|H10]; [tauto|].
    do 7 right. unfold link. rewrite H. unfold prog, ctx.
    apply Z.eqb_neq in H0, H10. rewrite H0, H10. reflexivity.
Qed.

Lemma unwind_step_B k : unwind_step (prog ctx) (prog (libv true)) inX k [xv true] RB.
Proof.
  intros [p [R1 M1] b l1] [p2 [R2 M2] b2 l2] d ((Hp & Hb & Hl & Hr & Hm) & I1 & I2).
  unfold Inv in I1, I2. cbn [pc ms rsb dat rg mm fst snd] in *. subst p2 b2 l2.
  destruct I1 as (-> & Hn1 & Hf1), I2 as (_ & Hn2 & Hf2).
  assert (Hr' : forall r, r <> 6%nat -> R2 r = R1 r).
  { intros r H6. symmetry. apply Hr. cbn. apply negb_true_iff, Nat.eqb_neq. exact H6. }
  assert (Hm' : forall a, a <> 50 -> M2 a = M1 a).
  { intros a H50. symmetry. apply Hm. cbn. apply negb_true_iff, Z.eqb_neq. exact H50. }
  assert (Hsp : R2 sp = R1 sp) by (apply Hr'; discriminate).
  assert (Hr6 : forall r, r <> 6%nat -> R1 r = R2 r) by (intros; symmetry; auto).
  assert (Hm6 : forall a, a <> 50 -> M1 a = M2 a) by (intros; symmetry; auto).
  unfold sp in *.
  destruct (pc_cases true p) as [-> | [-> | [-> | [-> | [-> | [-> | [-> | Hnone]]]]]]].
  8: { unfold step. cbn [pc]. rewrite Hnone. exact I. }
  -
    destruct d as [| ? | t]; cbn; try exact I; unfold sp in *. rewrite ?Hsp.
    destruct b; cbn; [|split; [reflexivity|]; split; [reflexivity | discriminate]].
    split; [reflexivity|]. split; [reflexivity|]. intros _.
    apply RB_intro; cbn; unfold sp in *.
    + intros r Hr6'. unfold upd_reg. rewrite ?Hsp. destruct (Nat.eqb r 0); auto.
    + intros a Ha. unfold upd_mem. rewrite ?Hsp. destruct (a =? R1 0%nat - 1); auto.
    + intros E. destruct (Hn1 E) as [_ F]. discriminate F.
    + cbn in Hf1. lia.
    + rewrite (Hr' 1%nat) by discriminate. intros E. destruct (Hn1 E) as [_ F]. discriminate F.
    + rewrite ?Hsp. cbn in Hf1. lia.
  -
    destruct d as [| ? | t]; cbn; try exact I; unfold sp in *. rewrite (Hr' 2%nat) by discriminate.
    split; [reflexivity|]. split; [reflexivity|]. intros _.
    assert (H1 : R1 1%nat <> 50) by (intros E; destruct (Hn1 E) as [F _]; discriminate F).
    apply RB_intro; cbn; unfold sp in *.
    + intros r Hr6'. unfold upd_reg. destruct (Nat.eqb_spec r 6); [contradiction | auto].
    + exact Hm6.
    + intros E. contradiction.
    + exact Hf1.
    + rewrite (Hr' 1%nat) by discriminate. intros E. contradiction.
    + rewrite ?Hsp. exact Hf1.
  -
    destruct d as [| ? | t]; cbn; try exact I; unfold sp in *.
    assert (H1 : R1 1%nat <> 50) by (intros E; destruct (Hn1 E) as [F _]; discriminate F).
    rewrite (Hr' 1%nat) by discriminate. rewrite (Hm' (R1 1%nat)) by exact H1.
    split; [reflexivity|]. split; [reflexivity|]. intros _.
    apply RB_intro; cbn; unfold sp in *.
    + intros r Hr6'. unfold upd_reg. destruct (Nat.eqb r 2); auto.
    + exact Hm6.
    + intros E. contradiction.
    + exact Hf1.
    + rewrite (Hr' 1%nat) by discriminate. intros E. contradiction.
    + rewrite ?Hsp. exact Hf1.
  -
    destruct d as [| ? | t]; cbn; try exact I; unfold sp in *.
    split; [reflexivity|]. split; [reflexivity|]. intros _.
    apply RB_intro; cbn; unfold sp in *.
    + intros r Hr6'. unfold upd_reg. destruct (Nat.eqb r 1); auto.
    + exact Hm6.
    + intros E. discriminate E.
    + exact Hf1.
    + intros E. discriminate E.
    + rewrite ?Hsp. exact Hf1.
  -
    destruct d as [| ? | t]; cbn; try exact I; unfold sp in *.
    split; [reflexivity|]. split; [reflexivity|]. intros _.
    assert (H1 : R1 1%nat <> 50) by (intros E; destruct (Hn1 E) as [F _]; discriminate F).
    apply RB_intro; cbn; unfold sp in *.
    + intros r Hr6'. unfold upd_reg. destruct (Nat.eqb r 2); auto.
    + exact Hm6.
    + intros E. contradiction.
    + exact Hf1.
    + rewrite (Hr' 1%nat) by discriminate. intros E. contradiction.
    + rewrite ?Hsp. exact Hf1.
  -
    destruct d as [| ? | t]; cbn; try exact I; unfold sp in *.
    destruct b; cbn; [exact I|].
    split; [reflexivity|]. split; [reflexivity|]. intros _.
    assert (H1 : R1 1%nat <> 50) by (intros E; destruct (Hn1 E) as [F _]; discriminate F).
    apply RB_intro; cbn; unfold sp in *.
    + exact Hr6.
    + exact Hm6.
    + intros E. contradiction.
    + cbn in Hf1. lia.
    + rewrite (Hr' 1%nat) by discriminate. intros E. contradiction.
    + rewrite ?Hsp. cbn in Hf1. lia.
  -
    assert (H1 : R1 1%nat <> 50) by (intros E; destruct (Hn1 E) as [F _]; discriminate F).
    assert (Hs : M2 (R1 0%nat) = M1 (R1 0%nat)) by (apply Hm'; cbn in Hf1; destruct b; lia).
    destruct d as [| ? | t]; cbn; try exact I; unfold sp in *; rewrite ?Hsp, ? Hs;
      (split; [reflexivity|]); (split; [reflexivity|]); intros _;
      apply RB_intro; cbn; unfold sp in *.
    all: try (intros r Hr6'; unfold upd_reg; destruct (Nat.eqb r 0); auto; fail).
    all: try exact Hm6.
    all: try (intros E; contradiction).
    all: try (rewrite (Hr' 1%nat) by discriminate; intros E; contradiction).
    all: cbn in Hf1;
         match goal with |- spfloor ?p ?c <= _ => pose proof (spfloor_le p c) end; lia.
Qed.

Lemma boxed_call k p R M b l d s' o x :
  step (link (prog ctx) (prog (libv true)) inX) inX k (mkState p (R, M) b l) d = Some (s', o) ->
  boxed inX [xv true] (mkState p (R, M) b l) s' = Some x ->
  x = xv true /\ p = 0 /\ b = false /\ l = [] /\
  s' = mkState 100 (upd_reg R sp (R sp - 1), upd_mem M (R sp - 1) 1) false [].
Proof.
  destruct (pc_cases true p) as [-> | [-> | [-> | [-> | [-> | [-> | [-> | Hnone]]]]]]].
  8: { unfold step. cbn [pc]. rewrite Hnone. discriminate. }
  3-7: intros _; unfold boxed; cbn; discriminate.
  2: { destruct d; cbn; try discriminate. intros E; injection E as <- _.
       destruct b, l; cbn; discriminate. }
  destruct d; cbn; try discriminate.
  intros E; injection E as <- _.
  destruct b; cbn; [discriminate|].
  destruct l; cbn; [|discriminate].
  intros E; injection E as <-. auto.
Qed.

Lemma unwind_box_B k : unwind_box (prog ctx) (prog (libv true)) inX k [xv true] RB.
Proof.
  intros [p [R1 M1] b l1] [p2 [R2 M2] b2 l2] d s1' s2' o1 o2 x HR E1 E2 B1 B2.
  destruct (boxed_call k _ _ _ _ _ _ _ _ _ E1 B1) as (-> & -> & -> & -> & ->).
  destruct (boxed_call k _ _ _ _ _ _ _ _ _ E2 B2) as (_ & -> & -> & -> & ->).
  destruct HR as ((_ & _ & _ & Hr & Hm) & I1 & I2).
  unfold Inv in I1, I2. cbn [pc ms rsb dat rg mm fst snd] in *.
  destruct I1 as (_ & _ & Hf1), I2 as (_ & _ & Hf2). cbn in Hf1, Hf2.
  assert (Hr' : forall r, r <> 6%nat -> R1 r = R2 r).
  { intros r H6. apply Hr. cbn. apply negb_true_iff, Nat.eqb_neq. exact H6. }
  assert (Hm' : forall a, a <> 50 -> M1 a = M2 a).
  { intros a H50. apply Hm. cbn. apply negb_true_iff, Z.eqb_neq. exact H50. }
  assert (Hsp : R1 sp = R2 sp) by (apply Hr'; discriminate).
  cbn. unfold sp in *. rewrite (Hr' 1%nat) by discriminate.
  split; [reflexivity|].
  apply RB_intro.
  - intros r H6. unfold post_regs_c, upd_reg; cbn.
    destruct (Nat.eqb r 1); [reflexivity|]. destruct (Nat.eqb r 2); [reflexivity|].
    rewrite Hsp. destruct (Nat.eqb r 0); auto.
  - intros a Ha. unfold upd_mem; cbn. rewrite Hsp. destruct (a =? R2 0%nat - 1); auto.
  - intros E. discriminate E.
  - cbn. lia.
  - intros E. discriminate E.
  - cbn. lia.
Qed.

Theorem B_ideal_sct k s1 s2 :
  low s1 s2 -> forall n D,
    exec_ideal (prog ctx) (prog (libv true)) inX k [xv true] n s1 D =
    exec_ideal (prog ctx) (prog (libv true)) inX k [xv true] n s2 D.
Proof.
  intros H. apply (ideal_sct_of_unwinding _ _ _ _ _ RB).
  - apply unwind_step_B.
  - apply unwind_box_B.
  - exact (low_RB s1 s2 H).
Qed.

(* Theorem 2 of the paper for variant B. *)
Theorem B_real_sct k s1 s2 D :
  low s1 s2 ->
  exec_real (prog ctx) (prog (libv true)) inX k s1 D =
  exec_real (prog ctx) (prog (libv true)) inX k s2 D.
Proof.
  intros H. apply (real_sct_of_unwinding deq (prog ctx) (prog (libv true)) inX k [xv true] RB).
  - apply prog_wf.
  - apply prog_wf.
  - apply parts_c.
  - apply unwind_step_B.
  - apply unwind_box_B.
  - exact (low_RB s1 s2 H).
Qed.

Definition box_entry (x : export RM) (s : state RM) : Prop :=
  pc s = x_entry x /\ ms s = false /\ rsb s = [] /\ x_pre x s = true.

Definition entry (v : val) : state RM :=
  mkState 100 (upd_reg R0 sp 999, upd_mem (M0 v) 999 1) false [].

(* In variant A, a box keeps [R_G G] for no labeling [G] that makes r2
   public and the secret's address not public. Entry states from
   [init 7] and [init 8] are related by [R_G G] and pass a box's checks,
   but their exit states differ in r2. *)
Lemma A_box_breaks_RG G :
  pubR G 2%nat = true -> pubM G 50 = false ->
  R_G G (entry 7) (entry 8) /\ box_entry (xv false) (entry 7) /\
  box_entry (xv false) (entry 8) /\
  ~ R_G G (x_post (xv false) (entry 7)) (x_post (xv false) (entry 8)).
Proof.
  intros H2 H50. split; [|split; [|split]].
  - unfold R_G, agree; cbn. repeat split. intros a Ha.
    unfold upd_mem, M0. destruct (Z.eqb_spec a 999); [reflexivity|].
    destruct (Z.eqb_spec a 50) as [->|]; [congruence | reflexivity].
  - repeat split.
  - repeat split.
  - intros (_ & _ & _ & Hr & _). specialize (Hr 2%nat H2). cbn in Hr. discriminate Hr.
Qed.

Definition unwind_step_entry (C L : addr -> option (instr RM)) (inL : addr -> bool)
    (k : nat) (exports : list (export RM)) (R : state RM -> state RM -> Prop) : Prop :=
  forall s1 s2 d, R s1 s2 ->
    match step (link C L inL) inL k s1 d, step (link C L inL) inL k s2 d with
    | None, None => True
    | Some (s1', o1), Some (s2', o2) =>
        o1 = o2 /\ boxed inL exports s1 s1' = boxed inL exports s2 s2' /\ R s1' s2'
    | _, _ => False
    end.

(* With [unwind_step_entry], a relation that holds at [init 7] and
   [init 8] would also have to hold at both entry states. It would then
   have to hold after L's own load at 100, which puts the secret into r2.
   So, for either variant, no such relation contained in [R_G G] meets
   it, for a labeling [G] that makes r2 public. A context's obligation
   would cover L's committed run. *)
Lemma entry_U1_fails cl k G R :
  pubR G 2%nat = true -> (forall s1 s2, R s1 s2 -> R_G G s1 s2) -> R (init 7) (init 8) ->
  ~ unwind_step_entry (prog ctx) (prog (libv cl)) inX k [xv cl] R.
Proof.
  intros H2 HRG H78 U.
  pose proof (U _ _ Dstep H78) as H. cbn in H. destruct H as (_ & _ & H).
  pose proof (U _ _ Dstep H) as H'. cbn in H'. destruct H' as (_ & _ & H').
  destruct (HRG _ _ H') as (_ & _ & _ & Hr & _).
  specialize (Hr 2%nat H2). cbn in Hr. discriminate Hr.
Qed.

(* This theorem is the third row of Table 2 of the paper. *)
Theorem clearing_needed k :
  code_wf deq (prog ctx) /\ (forall cl, code_wf deq (prog (libv cl))) /\
  (* both variants meet every hypothesis of [sct_transfer], so the real
     world equals the ideal world *)
  (forall cl x, In x [xv cl] ->
     x_proper deq x /\ body_ok (prog (libv cl)) inX k x /\
     sct_isolated (prog (libv cl)) inX k x /\ tseq deq (prog (libv cl)) inX k x) /\
  (forall cl D s, exec_real (prog ctx) (prog (libv cl)) inX k s D =
                  exec_ideal (prog ctx) (prog (libv cl)) inX k [xv cl] (length D) s D) /\
  (* variant A, without clearing, where neither world is SCT *)
  ~ (forall s1 s2 D, low s1 s2 ->
       exec_ideal (prog ctx) (prog (libv false)) inX k [xv false] (length D) s1 D =
       exec_ideal (prog ctx) (prog (libv false)) inX k [xv false] (length D) s2 D) /\
  ~ (forall s1 s2 D, low s1 s2 ->
       exec_real (prog ctx) (prog (libv false)) inX k s1 D =
       exec_real (prog ctx) (prog (libv false)) inX k s2 D) /\
  (* variant B, with clearing, where both worlds are SCT *)
  (forall s1 s2 D, low s1 s2 ->
     exec_ideal (prog ctx) (prog (libv true)) inX k [xv true] (length D) s1 D =
     exec_ideal (prog ctx) (prog (libv true)) inX k [xv true] (length D) s2 D) /\
  (forall s1 s2 D, low s1 s2 ->
     exec_real (prog ctx) (prog (libv true)) inX k s1 D =
     exec_real (prog ctx) (prog (libv true)) inX k s2 D).
Proof.
  split; [apply prog_wf|]. split; [intros; apply prog_wf|].
  split; [intros cl; apply parts_c|].
  split; [intros cl; apply real_ideal_c|].
  split; [apply A_ideal_not_sct|].
  split; [apply A_real_not_sct|].
  split; [intros s1 s2 D H; apply (B_ideal_sct k s1 s2 H) | intros s1 s2 D; apply B_real_sct].
Qed.
