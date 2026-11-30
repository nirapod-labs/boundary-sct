(* A fence before the exit is needed, for Section 4.6 and Table 2 of the
   paper. L has one export, f of Figure 2, which returns through the link
   register lr, as on ARMv8-A, over registers and memory from Concrete.v.
   Of its two variants, [libf true] has a fence at 102 and [libf false]
   has r7 := 0 there.

     100  if r4 <> 0 goto 102   argument check (precondition: r4 = 0)
     101  r2 := 0               clear the secret
     102  fence                 without a fence: r7 := 0
     103  ret                   exit, through lr

     0    bl 100                context's call
     10   r6 := mem[r2]         gadget

   A secret arrives in r2. An attacker forces f's check to jump to 102,
   past its clearing of r2. Since f makes no internal call, its ret finds
   an empty RSB, and the attacker sends that ret to the gadget.

   Both variants are SCT on their own and meet every hypothesis of
   [sct_transfer], Corollary 1 of the paper, except f's structure
   [body_ok]. In both, each box ends its call with r2 cleared, so the
   ideal world is SCT. With a fence, [body_ok] holds and the real world is
   SCT. Without one, [body_ok] fails and the real world is not SCT, by
   [fence_needed]. With returns through the stack, as on x86-64, f
   without a fence is not even SCT on its own, by [empty_rsb_not_sct]. *)

From Stdlib Require Import List ZArith Bool Lia.
From BoundarySCT Require Import Boundary Machine Concrete.
Import ListNotations.
Open Scope Z_scope.

Definition inL (a : addr) : bool := (100 <=? a) && (a <=? 103).

Definition libf (f : bool) (a : addr) : option ins :=
  if a =? 100 then Some (Br 4%nat 102)
  else if a =? 101 then Some (Op 2%nat (fun _ => 0) [])
  else if a =? 102 then Some (if f then Fence else Op 7%nat (fun _ => 0) [])
  else if a =? 103 then Some RetLr
  else None.

Definition gadget : addr := 10.

Definition ctx (a : addr) : option ins :=
  if a =? 0 then Some (Bl 100)
  else if a =? gadget then Some (Load 6%nat 2%nat)
  else None.

Definition pubf (s : state RM) : list Z := [rg (dat s) 4%nat; rg (dat s) lr].

Definition canon (p : list Z) : state RM :=
  mkState 100 (fun r => if Nat.eqb r 4 then nth 0 p 0
                        else if Nat.eqb r lr then nth 1 p 0 else 0,
               fun _ => 0) false [].

Definition run_canon (f : bool) (k : nat) (p : list Z) (D : list directive) :=
  run_until (isolated (prog (libf f)) inL) inL k 103 (canon p) D.

Definition leakf f k p D : list obs := fst (run_canon f k p D).

Definition okf f k p D : bool :=
  match snd (run_canon f k p D) with Some _ => true | None => false end.

Definition lenf f k p D : nat :=
  match snd (run_canon f k p D) with Some (_, D') => length D - length D' | None => O end.

Definition postf (f : bool) (t : RM) : RM :=
  if f then (upd_reg (rg t) 2%nat 0, mm t)
  else (upd_reg (upd_reg (rg t) 2%nat 0) 7%nat 0, mm t).

Definition xf (f : bool) (k : nat) : export RM := {|
  x_entry := 100;
  x_exit := 103;
  x_body := inL;
  x_pre := fun s => rg (dat s) 4%nat =? 0;
  x_pub := pubf;
  x_leak := leakf f k;
  x_len := lenf f k;
  x_ok := okf f k;
  x_post := fun s => mkState 103 (postf f (dat s)) false [] |}.

Definition R0 (v : val) (r : reg) : val := if Nat.eqb r 2 then v else 0.

Definition init (v : val) : state RM := mkState 0 (R0 v, fun _ => 0) false [].

Definition low (s1 s2 : state RM) : Prop := exists v1 v2, s1 = init v1 /\ s2 = init v2.

Definition entry (v : val) : state RM :=
  mkState 100 (upd_reg (R0 v) lr 1, fun _ => 0) false [].

Lemma inL_cases a : inL a = true -> a = 100 \/ a = 101 \/ a = 102 \/ a = 103.
Proof.
  unfold inL. intros Ha. apply andb_prop in Ha as [H1 H2].
  apply Z.leb_le in H1, H2. lia.
Qed.

Lemma libf_differ a : a <> 102 -> libf false a = libf true a.
Proof.
  intros H. unfold libf. apply Z.eqb_neq in H. rewrite H. reflexivity.
Qed.

Lemma body_fenced k : body_ok (prog (libf true)) inL k (xf true k).
Proof.
  exists (fun _ => 0%nat), (fun _ => 0%nat), (fun _ => false).
  unfold body_shape; cbn.
  split; [repeat split; lia|].
  split; [repeat split|].
  split; [intros a Ha; exact Ha|].
  intros a i Ha Hi Hne.
  destruct (inL_cases a Ha) as [-> | [-> | [-> | ->]]];
    try (exfalso; apply Hne; reflexivity);
    cbn in Hi; injection Hi as <-; cbn; repeat split.
Qed.

(* Without a fence, no function map and no tail give f's structure. Its
   branch at 100 must not jump into the exit sequence, so 102 lies outside
   the tail, where only a fence may fall through into the exit. Address
   102 holds r7 := 0. *)
Lemma not_body_unfenced k : ~ body_ok (prog (libf false)) inL k (xf false k).
Proof.
  intros (fn & ht & tl & _ & _ & _ & Hb).
  pose proof (Hb 100 (den (Br 4%nat 102)) eq_refl eq_refl ltac:(discriminate)) as H100.
  pose proof (Hb 102 (den (Op 7%nat (fun _ => 0) [])) eq_refl eq_refl ltac:(discriminate))
    as H102.
  unfold exit_seq in H100, H102. cbn in H100, H102.
  destruct (tl 100); [contradiction|].
  destruct H100 as (_ & _ & H & _). rewrite orb_false_r in H. rewrite H in H102.
  destruct H102 as (_ & _ & H'). rewrite orb_true_r in H'. discriminate H'.
Qed.

Lemma proper_f f k : x_proper deq (xf f k).
Proof.
  intros [p1 t1 b1 l1] [p2 t2 b2 l2] (Hp & [Hr Hm] & Hb & Hl). cbn in *.
  unfold pubf. cbn. rewrite !Hr.
  split; [reflexivity|]. split; [reflexivity|].
  unfold seqv, deq, postf; cbn. destruct f; cbn;
    (split; [reflexivity|]); (split; [|split; reflexivity]);
    split; intros; unfold upd_reg; rewrite ?Hr, ?Hm; reflexivity.
Qed.

Definition Rpub (s1 s2 : state RM) : Prop :=
  pc s1 = pc s2 /\ ms s1 = ms s2 /\ rsb s1 = rsb s2 /\
  rg (dat s1) 4%nat = rg (dat s2) 4%nat /\ rg (dat s1) lr = rg (dat s2) lr.

Lemma Rpub_pc s1 s2 : Rpub s1 s2 -> pc s1 = pc s2 /\ ms s1 = ms s2.
Proof. intros (? & ? & _). auto. Qed.

Lemma Rpub_step f k s1 s2 d : Rpub s1 s2 ->
  match step (isolated (prog (libf f)) inL) inL k s1 d,
        step (isolated (prog (libf f)) inL) inL k s2 d with
  | None, None => True
  | Some (s1', o1), Some (s2', o2) => o1 = o2 /\ Rpub s1' s2'
  | _, _ => False
  end.
Proof.
  destruct s1 as [p [R1 M1] b l], s2 as [p2 [R2 M2] b2 l2].
  intros (Hp & Hb & Hl & H4 & Hlr). cbn in Hp, Hb, Hl, H4, Hlr. subst p2 b2 l2.
  unfold step, isolated. cbn [pc dat ms rsb].
  destruct (inL p) eqn:HL; [|exact I].
  unfold Rpub, lr in *.
  destruct (inL_cases p HL) as [-> | [-> | [-> | ->]]]; destruct f, d, l, b; cbn;
    unfold lr in *; rewrite ?H4, ?Hlr; try exact I; split; try reflexivity; cbn;
    repeat split; assumption.
Qed.

Lemma sct_f f k : sct_isolated (prog (libf f)) inL k (xf f k).
Proof.
  intros s D Hpc Hms Hrsb _.
  cbn [x_leak x_ok x_len x_pub x_exit xf].
  unfold leakf, okf, lenf, run_canon.
  assert (HR : Rpub s (canon (pubf s))).
  { destruct s as [p [R M] b l]; cbn in Hpc, Hms, Hrsb; subst.
    unfold Rpub, pubf; cbn. repeat split. }
  destruct (run_until_sim (isolated (prog (libf f)) inL) inL k 103 Rpub Rpub_pc
              (Rpub_step f k) D s (canon (pubf s)) HR) as [H1 H2].
  split; [exact H1|].
  destruct (snd (run_until (isolated (prog (libf f)) inL) inL k 103 s D))
    as [[s' D']|] eqn:E1;
  destruct (snd (run_until (isolated (prog (libf f)) inL) inL k 103 (canon (pubf s)) D))
    as [[c' C']|]; cbn in H2; try discriminate H2; [|reflexivity].
  injection H2 as <-. split; [reflexivity|].
  exact (run_until_suffix _ _ _ _ D s s' D' E1).
Qed.

Lemma tseq_f f k : tseq deq (prog (libf f)) inL k (xf f k).
Proof.
  intros [pc0 [R M] ms0 rsb0] D s' D' Hpc Hms Hrsb Hpre;
    cbn in Hpc, Hms, Hrsb, Hpre; subst pc0 ms0 rsb0.
  apply Z.eqb_eq in Hpre. revert s' D'.
  destruct f; split_run 5%nat ltac:(rewrite ?Hpre in *)
    ltac:(intros s' D' Hrun;
          first [discriminate Hrun | injection Hrun as <- _; seqv_solve | ms_dead Hrun]).
Qed.

Lemma ideal_first f k v d D n :
  exec_ideal (prog ctx) (prog (libf f)) inL k [xf f k] (S n) (init v) (d :: D) =
  match d with
  | Dstep =>
      [] ++ x_leak (xf f k) [0; 1] D ++
      (if x_ok (xf f k) [0; 1] D
       then exec_ideal (prog ctx) (prog (libf f)) inL k [xf f k] n
              (x_post (xf f k) (entry v)) (skipn (x_len (xf f k) [0; 1] D) D)
       else [])
  | _ => []
  end.
Proof. destruct d; reflexivity. Qed.

(* Each box ends its call with r2 cleared. *)
Lemma ideal_sct f k s1 s2 D :
  low s1 s2 ->
  exec_ideal (prog ctx) (prog (libf f)) inL k [xf f k] (length D) s1 D =
  exec_ideal (prog ctx) (prog (libf f)) inL k [xf f k] (length D) s2 D.
Proof.
  intros (v1 & v2 & -> & ->).
  destruct D as [|d D]; [reflexivity|]. cbn [length].
  rewrite !ideal_first. destruct d; try reflexivity.
  do 2 f_equal. destruct (x_ok (xf f k) [0; 1] D); [|reflexivity].
  apply (exec_ideal_seq deq (prog ctx) (prog (libf f)) inL k [xf f k]).
  - apply prog_wf.
  - apply prog_wf.
  - intros x [<- | []]. apply proper_f.
  - unfold entry, R0, postf. destruct f; seqv_solve.
Qed.

Corollary fenced_real_sct k s1 s2 D :
  low s1 s2 ->
  exec_real (prog ctx) (prog (libf true)) inL k s1 D =
  exec_real (prog ctx) (prog (libf true)) inL k s2 D.
Proof.
  revert s1 s2 D.
  apply (sct_transfer deq (prog ctx) (prog (libf true)) inL k [xf true k] low).
  - apply prog_wf.
  - apply prog_wf.
  - intros x [<- | []].
    split; [apply proper_f|]. split; [apply body_fenced|].
    split; [apply sct_f | apply tseq_f].
  - intros s1 s2 D. apply ideal_sct.
Qed.

Definition attack : list directive := [Dstep; Dforce true; Dstep; Dret gadget; Dstep].

(* Without a fence, f's ret goes to the gadget, whose load through r2
   observes the secret. *)
Lemma real_attack k v :
  exec_real (prog ctx) (prog (libf false)) inL k (init v) attack =
  [Obr false; Opc gadget; Oaddr v].
Proof. reflexivity. Qed.

Lemma ideal_attack k v :
  exec_ideal (prog ctx) (prog (libf false)) inL k [xf false k] (length attack) (init v) attack =
  [Obr false; Opc gadget].
Proof. reflexivity. Qed.

Lemma fenced_attack k v :
  exec_real (prog ctx) (prog (libf true)) inL k (init v) attack = [Obr false].
Proof. reflexivity. Qed.

Lemma real_not_sct k :
  ~ (forall s1 s2 D, low s1 s2 ->
       exec_real (prog ctx) (prog (libf false)) inL k s1 D =
       exec_real (prog ctx) (prog (libf false)) inL k s2 D).
Proof.
  intros H.
  specialize (H (init 7) (init 8) attack (ex_intro _ 7 (ex_intro _ 8 (conj eq_refl eq_refl)))).
  rewrite !real_attack in H. discriminate H.
Qed.

(* Inside Theorem 1's proof, containment [run_until_link_isolated] fails.
   From f's entry, the linked run leaves L at the gadget, and its
   observations differ from f's declared leakage. So f does not implement
   its box, [implements], in this context. *)
Lemma not_implements k : ~ implements deq (prog ctx) (prog (libf false)) inL k (xf false k).
Proof.
  intros H.
  destruct (H (entry 7) [Dforce true; Dstep; Dret gadget; Dstep]
              eq_refl eq_refl eq_refl eq_refl) as [Hl _].
  vm_compute in Hl. discriminate Hl.
Qed.

(* With returns through the stack, as on x86-64, f without a fence is not
   SCT on its own. This holds for any export record whose precondition
   admits two entry states that differ only in the caller's stack slot
   above the return address, and whose public part ignores that slot. On
   x86-64, [sct_isolated] already rejects f without a fence, so there the
   fence is not independent of the other hypotheses. *)

Definition libst (a : addr) : option ins := if a =? 103 then Some Ret else libf false a.

Definition entry_k (n : val) : state RM :=
  mkState 100 (fun r => if Nat.eqb r sp then 999 else 0,
               fun a => if a =? 999 then 1 else if a =? 1000 then n else 0) false [].

(* An attacker forces f's check to 102. Its ret, now misspeculating,
   returns to itself by [Dret 103] and pops its return address. A second
   ret finds an empty RSB and goes to its actual target, the word in slot
   1000. It observes that target by [Opc]. *)
Lemma empty_rsb_not_sct k x :
  x_entry x = 100 -> x_exit x = 103 ->
  x_pre x (entry_k 0) = true -> x_pre x (entry_k 1) = true ->
  x_pub x (entry_k 0) = x_pub x (entry_k 1) ->
  ~ sct_isolated (prog libst) inL k x.
Proof.
  intros Hen Hex H0 H1 Hp Hsct.
  set (D := [Dforce true; Dstep; Dret 103; Dstep]).
  destruct (Hsct (entry_k 0) D (eq_sym Hen) eq_refl eq_refl H0) as [L0 _].
  destruct (Hsct (entry_k 1) D (eq_sym Hen) eq_refl eq_refl H1) as [L1 _].
  rewrite Hp, <- L1, Hex in L0. vm_compute in L0. discriminate L0.
Qed.

(* This theorem is the first row of Table 2 of the paper. It holds at
   every RSB capacity [k], because L makes no internal call. *)
Theorem fence_needed k :
  (* both variants differ only at 102 *)
  (forall a, a <> 102 -> libf false a = libf true a) /\
  (* both meet every hypothesis of [sct_transfer] except [body_ok] *)
  code_wf deq (prog ctx) /\
  (forall f, code_wf deq (prog (libf f))) /\
  (forall f x, In x [xf f k] ->
     x_proper deq x /\ sct_isolated (prog (libf f)) inL k x /\
     tseq deq (prog (libf f)) inL k x) /\
  (* [body_ok] holds with a fence and fails without one *)
  body_ok (prog (libf true)) inL k (xf true k) /\
  ~ body_ok (prog (libf false)) inL k (xf false k) /\
  (* both ideal worlds are SCT *)
  (forall f s1 s2 D, low s1 s2 ->
     exec_ideal (prog ctx) (prog (libf f)) inL k [xf f k] (length D) s1 D =
     exec_ideal (prog ctx) (prog (libf f)) inL k [xf f k] (length D) s2 D) /\
  (* the real world is SCT with a fence, and not without one *)
  (forall s1 s2 D, low s1 s2 ->
     exec_real (prog ctx) (prog (libf true)) inL k s1 D =
     exec_real (prog ctx) (prog (libf true)) inL k s2 D) /\
  ~ (forall s1 s2 D, low s1 s2 ->
       exec_real (prog ctx) (prog (libf false)) inL k s1 D =
       exec_real (prog ctx) (prog (libf false)) inL k s2 D).
Proof.
  split; [exact libf_differ|].
  split; [apply prog_wf|]. split; [intros; apply prog_wf|].
  split; [intros f x [<- | []]; split; [apply proper_f|]; split; [apply sct_f | apply tseq_f]|].
  split; [apply body_fenced|]. split; [apply not_body_unfenced|].
  split; [intros f s1 s2 D; apply ideal_sct|].
  split; [intros s1 s2 D; apply fenced_real_sct | apply real_not_sct].
Qed.
