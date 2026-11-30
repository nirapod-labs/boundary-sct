(* A call-depth bound is needed even when L is SCT on its own, for Section
   4.6 and Table 2 of the paper. Calls and returns go through the link
   register lr, as on ARMv8-A, over registers and memory from Concrete.v.
   L's export calls f and f calls g, so its call depth is 2. Across its
   call, the export keeps its return address in r8, and f keeps its own in
   r9. Before its exit, the export clears the secret and runs a fence.

     100  r8 := lr        export saves its return address
     101  bl 200          export calls f           RSB [102]
     102  lr := r8
     103  r2 := 0         clear the secret
     104  fence
     105  ret             exit
     200  r9 := lr        f saves its return address
     201  bl 300          f calls g                RSB [202; 102]
     202  lr := r9
     203  ret             f returns
     300  r3 := r4 + 1    g computes its result from a public input
     301  ret             g returns

     0    bl 100          context's call
     10   r6 := mem[r2]   gadget

   A secret arrives in r2 and stays there until 103. With RSB capacity 2,
   the RSB predicts every internal ret, the export meets every hypothesis
   of [sct_transfer], Corollary 1 of the paper, and the real world is
   SCT. At capacity 1, g's call at 201 drops 102 from the RSB, so f's ret
   finds it empty, and an attacker sends that ret to the gadget, which
   loads through r2 before the export clears it.

   L is SCT on its own at every capacity, by [sct_lr]. A ret in L observes
   only the target it takes, and from the export's entry, lr holds only
   the export's return address or a return site inside L, since r8 and r9
   are written before any ret. In isolation, a ret that leaves L is stuck
   after it observes its target, which the attacker chose. So at capacity
   1, every hypothesis of [sct_transfer] holds except [body_ok], which
   fails only through its depth bound. Here the ideal world is SCT, and
   the real world differs from it and is not SCT, by [depth_needed_lr].
   With returns through the stack, as in DepthNeeded.v, an underflowing
   ret reads its target from the caller's stack instead, and L is not SCT
   on its own, by [underflow_not_sct]. *)

From Stdlib Require Import List ZArith Bool Lia.
From BoundarySCT Require Import Boundary Machine Concrete.
Import ListNotations.
Open Scope Z_scope.

Definition inLr (a : addr) : bool :=
  ((100 <=? a) && (a <=? 105)) || ((200 <=? a) && (a <=? 203)) ||
  ((300 <=? a) && (a <=? 301)).

Definition mv (x y : reg) : ins := Op x (fun l => hd 0 l) [y].

Definition lib (a : addr) : option ins :=
  if a =? 100 then Some (mv 8%nat lr)
  else if a =? 101 then Some (Bl 200)
  else if a =? 102 then Some (mv lr 8%nat)
  else if a =? 103 then Some (Op 2%nat (fun _ => 0) [])
  else if a =? 104 then Some Fence
  else if a =? 105 then Some RetLr
  else if a =? 200 then Some (mv 9%nat lr)
  else if a =? 201 then Some (Bl 300)
  else if a =? 202 then Some (mv lr 9%nat)
  else if a =? 203 then Some RetLr
  else if a =? 300 then Some (Op 3%nat (fun l => hd 0 l + 1) [4%nat])
  else if a =? 301 then Some RetLr
  else None.

Definition fnl (a : addr) : nat := if 300 <=? a then 2 else if 200 <=? a then 1 else 0.
Definition htl (f : nat) : nat := 2 - f.

Definition publ (s : state RM) : list Z := [rg (dat s) 4%nat; rg (dat s) lr].

Definition canon (p : list Z) : state RM :=
  mkState 100 (fun r => if Nat.eqb r 4 then nth 0 p 0
                        else if Nat.eqb r lr then nth 1 p 0 else 0,
               fun _ => 0) false [].

Definition run_canon (k : nat) (p : list Z) (D : list directive) :=
  run_until (isolated (prog lib) inLr) inLr k 105 (canon p) D.

Definition leakl k p D : list obs := fst (run_canon k p D).

Definition okl k p D : bool :=
  match snd (run_canon k p D) with Some _ => true | None => false end.

Definition lenl k p D : nat :=
  match snd (run_canon k p D) with Some (_, D') => length D - length D' | None => O end.

Definition postl (t : RM) : RM :=
  let R := rg t in
  (upd_reg (upd_reg (upd_reg (upd_reg R 8%nat (R lr)) 9%nat 102) 3%nat (R 4%nat + 1)) 2%nat 0,
   mm t).

Definition xl (k : nat) : export RM := {|
  x_entry := 100;
  x_exit := 105;
  x_body := inLr;
  x_pre := fun _ => true;
  x_pub := publ;
  x_leak := leakl k;
  x_len := lenl k;
  x_ok := okl k;
  x_post := fun s => mkState 105 (postl (dat s)) false [] |}.

Definition gadget : addr := 10.

Definition ctx (a : addr) : option ins :=
  if a =? 0 then Some (Bl 100)
  else if a =? gadget then Some (Load 6%nat 2%nat)
  else None.

Definition R0 (v : val) (r : reg) : val := if Nat.eqb r 2 then v else 0.

Definition init (v : val) : state RM := mkState 0 (R0 v, fun _ => 0) false [].

Definition low (s1 s2 : state RM) : Prop := exists v1 v2, s1 = init v1 /\ s2 = init v2.

Definition entry (v : val) : state RM :=
  mkState 100 (upd_reg (R0 v) lr 1, fun _ => 0) false [].

Lemma inLr_cases a :
  inLr a = true ->
  a = 100 \/ a = 101 \/ a = 102 \/ a = 103 \/ a = 104 \/ a = 105 \/
  a = 200 \/ a = 201 \/ a = 202 \/ a = 203 \/ a = 300 \/ a = 301.
Proof.
  unfold inLr. intros Ha. apply orb_true_iff in Ha as [Ha | Ha];
    [apply orb_true_iff in Ha as [Ha | Ha]|];
    apply andb_prop in Ha as [H1 H2]; apply Z.leb_le in H1, H2; lia.
Qed.

Lemma body_cap2 k : body_ok (prog lib) inLr 2 (xl k).
Proof.
  exists fnl, htl, (fun _ => false). unfold body_shape; cbn.
  split; [repeat split; lia|].
  split; [repeat split|].
  split; [intros a Ha; exact Ha|].
  intros a i Ha Hi Hne.
  destruct (inLr_cases a Ha)
    as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]]]]];
    try (exfalso; apply Hne; reflexivity);
    cbn in Hi; injection Hi as <-; cbn;
    repeat split; try discriminate; try lia.
Qed.

(* At capacity 1, no function map, heights and tail give L's structure.
   Calls at 101 and 201 need ht 0 > ht (fn 200) > ht (fn 300), so
   ht 0 >= 2, but an export's height must be at most the RSB capacity. *)
Lemma not_body_cap1 k : ~ body_ok (prog lib) inLr 1 (xl k).
Proof.
  intros (f & h & tl & (_ & Hf0 & Hcap) & _ & _ & Hbody). cbn in Hf0.
  pose proof (Hbody 100 (den (mv 8%nat lr)) eq_refl eq_refl ltac:(discriminate)) as H100.
  pose proof (Hbody 101 (den (Bl 200)) eq_refl eq_refl ltac:(discriminate)) as H101.
  pose proof (Hbody 200 (den (mv 9%nat lr)) eq_refl eq_refl ltac:(discriminate)) as H200.
  pose proof (Hbody 201 (den (Bl 300)) eq_refl eq_refl ltac:(discriminate)) as H201.
  cbn in H100, H101, H200, H201.
  destruct (tl 101); [contradiction|]. destruct (tl 201); [contradiction|].
  assert (E100 : f 101 = f 100) by (destruct (tl 100); apply H100).
  assert (E200 : f 201 = f 200) by (destruct (tl 200); apply H200).
  destruct H101 as (_ & _ & L1 & _). destruct H201 as (_ & _ & L2 & _).
  rewrite E100, Hf0 in L1. rewrite E200 in L2. lia.
Qed.

Lemma proper_l k : x_proper deq (xl k).
Proof.
  intros [p1 t1 b1 l1] [p2 t2 b2 l2] (Hp & [Hr Hm] & Hb & Hl). cbn in *.
  unfold publ. cbn. rewrite !Hr. split; [reflexivity|]. split; [reflexivity|].
  unfold seqv, deq, postl; cbn. repeat split; intros;
    unfold upd_reg; rewrite ?Hr, ?Hm; reflexivity.
Qed.

(* L's steps keep [Rpub]. It asks for equal pc, misspeculation flag, RSB
   and lr. It also asks for equal r8 away from 100, which writes it, and
   equal r9 away from 100, 101 and 200, which a run passes before f writes
   it. A run from the export's entry writes r8 at 100 and r9 at 200 before
   its first ret, and only a ret can reach an address out of this
   order. *)
Definition Rpub (s1 s2 : state RM) : Prop :=
  pc s1 = pc s2 /\ ms s1 = ms s2 /\ rsb s1 = rsb s2 /\
  rg (dat s1) lr = rg (dat s2) lr /\
  (pc s1 <> 100 -> rg (dat s1) 8%nat = rg (dat s2) 8%nat) /\
  (pc s1 <> 100 -> pc s1 <> 101 -> pc s1 <> 200 -> rg (dat s1) 9%nat = rg (dat s2) 9%nat).

Lemma Rpub_pc s1 s2 : Rpub s1 s2 -> pc s1 = pc s2 /\ ms s1 = ms s2.
Proof. intros (? & ? & _). auto. Qed.

Lemma Rpub_step k s1 s2 d : Rpub s1 s2 ->
  match step (isolated (prog lib) inLr) inLr k s1 d,
        step (isolated (prog lib) inLr) inLr k s2 d with
  | None, None => True
  | Some (s1', o1), Some (s2', o2) => o1 = o2 /\ Rpub s1' s2'
  | _, _ => False
  end.
Proof.
  destruct s1 as [p [R1 M1] b l], s2 as [p2 [R2 M2] b2 l2].
  intros (Hp & Hb & Hl & Hlr & H8 & H9). cbn in Hp, Hb, Hl, Hlr, H8, H9. subst p2 b2 l2.
  unfold step, isolated. cbn [pc dat ms rsb].
  destruct (inLr p) eqn:HL; [|exact I].
  unfold Rpub, mv, upd_reg, lr in *.
  destruct (inLr_cases p HL)
    as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]]]]];
    destruct d, l, b; cbn in *; unfold lr in *; rewrite ?Hlr; try exact I;
    (split; [reflexivity|]); repeat split; try reflexivity; intros;
    first [ exact Hlr | apply H8; lia | apply H9; lia | lia ].
Qed.

Lemma sct_lr k : sct_isolated (prog lib) inLr k (xl k).
Proof.
  intros s D Hpc Hms Hrsb _.
  cbn [x_leak x_ok x_len x_pub x_exit xl].
  unfold leakl, okl, lenl, run_canon.
  assert (HR : Rpub s (canon (publ s))).
  { destruct s as [p [R M] b l]; cbn in Hpc, Hms, Hrsb; subst.
    unfold Rpub, publ; cbn. repeat split; intros; congruence. }
  destruct (run_until_sim (isolated (prog lib) inLr) inLr k 105 Rpub Rpub_pc
              (Rpub_step k) D s (canon (publ s)) HR) as [H1 H2].
  split; [exact H1|].
  destruct (snd (run_until (isolated (prog lib) inLr) inLr k 105 s D))
    as [[s' D']|] eqn:E1;
  destruct (snd (run_until (isolated (prog lib) inLr) inLr k 105 (canon (publ s)) D))
    as [[c' C']|]; cbn in H2; try discriminate H2; [|reflexivity].
  injection H2 as <-. split; [reflexivity|].
  exact (run_until_suffix _ _ _ _ D s s' D' E1).
Qed.

Lemma tseq_cap2 : tseq deq (prog lib) inLr 2 (xl 2).
Proof.
  intros [pc0 [R M] ms0 rsb0] D s' D' Hpc Hms Hrsb _; cbn in Hpc, Hms, Hrsb; subst pc0 ms0 rsb0.
  revert s' D'.
  split_run 12%nat simp
    ltac:(intros s' D' Hrun;
          first [discriminate Hrun | injection Hrun as <- _; unfold postl; seqv_solve]).
Qed.

Lemma tseq_cap1 : tseq deq (prog lib) inLr 1 (xl 1).
Proof.
  intros [pc0 [R M] ms0 rsb0] D s' D' Hpc Hms Hrsb _; cbn in Hpc, Hms, Hrsb; subst pc0 ms0 rsb0.
  revert s' D'.
  split_run 12%nat ltac:(simp; tsplit)
    ltac:(intros s' D' Hrun;
          first [discriminate Hrun | injection Hrun as <- _; unfold postl; seqv_solve
                | ms_dead Hrun]).
Qed.

Lemma ideal_first k v d D n :
  exec_ideal (prog ctx) (prog lib) inLr k [xl k] (S n) (init v) (d :: D) =
  match d with
  | Dstep =>
      [] ++ x_leak (xl k) [0; 1] D ++
      (if x_ok (xl k) [0; 1] D
       then exec_ideal (prog ctx) (prog lib) inLr k [xl k] n (x_post (xl k) (entry v))
              (skipn (x_len (xl k) [0; 1] D) D)
       else [])
  | _ => []
  end.
Proof. destruct d; reflexivity. Qed.

(* Each box ends its call with r2 cleared. *)
Lemma ideal_sct k s1 s2 D :
  low s1 s2 ->
  exec_ideal (prog ctx) (prog lib) inLr k [xl k] (length D) s1 D =
  exec_ideal (prog ctx) (prog lib) inLr k [xl k] (length D) s2 D.
Proof.
  intros (v1 & v2 & -> & ->).
  destruct D as [|d D]; [reflexivity|]. cbn [length].
  rewrite !ideal_first. destruct d; try reflexivity.
  do 2 f_equal. destruct (x_ok (xl k) [0; 1] D); [|reflexivity].
  apply (exec_ideal_seq deq (prog ctx) (prog lib) inLr k [xl k]).
  - apply prog_wf.
  - apply prog_wf.
  - intros x [<- | []]. apply proper_l.
  - unfold entry, R0, postl. seqv_solve.
Qed.

Corollary real_sct_cap2 s1 s2 D :
  low s1 s2 ->
  exec_real (prog ctx) (prog lib) inLr 2 s1 D = exec_real (prog ctx) (prog lib) inLr 2 s2 D.
Proof.
  revert s1 s2 D.
  apply (sct_transfer deq (prog ctx) (prog lib) inLr 2 [xl 2] low).
  - apply prog_wf.
  - apply prog_wf.
  - intros x [<- | []].
    split; [apply proper_l|]. split; [apply body_cap2|].
    split; [apply sct_lr | exact tseq_cap2].
  - intros s1 s2 D. apply ideal_sct.
Qed.

Definition attack : list directive :=
  [Dstep; Dstep; Dstep; Dstep; Dstep; Dstep; Dstep; Dstep; Dret gadget; Dstep].

(* At capacity 1, f's ret finds an empty RSB and goes to the gadget, whose
   load through r2 observes the secret. *)
Lemma real_attack v :
  exec_real (prog ctx) (prog lib) inLr 1 (init v) attack = [Opc 202; Opc gadget; Oaddr v].
Proof. reflexivity. Qed.

Lemma ideal_attack v :
  exec_ideal (prog ctx) (prog lib) inLr 1 [xl 1] (length attack) (init v) attack =
  [Opc 202; Opc gadget].
Proof. reflexivity. Qed.

Lemma cap2_attack v :
  exec_real (prog ctx) (prog lib) inLr 2 (init v) attack = [Opc 202].
Proof. reflexivity. Qed.

(* So at capacity 1, the conclusion of Theorem 1 fails for this
   context. *)
Lemma real_ideal_differ :
  exists C s D, exec_real C (prog lib) inLr 1 s D <>
                exec_ideal C (prog lib) inLr 1 [xl 1] (length D) s D.
Proof.
  exists (prog ctx), (init 7), attack.
  rewrite real_attack, ideal_attack. discriminate.
Qed.

Lemma real_not_sct :
  ~ (forall s1 s2 D, low s1 s2 ->
       exec_real (prog ctx) (prog lib) inLr 1 s1 D = exec_real (prog ctx) (prog lib) inLr 1 s2 D).
Proof.
  intros H.
  specialize (H (init 7) (init 8) attack
                (ex_intro _ 7 (ex_intro _ 8 (conj eq_refl eq_refl)))).
  rewrite !real_attack in H. discriminate H.
Qed.

(* Inside Theorem 1's proof, containment [run_until_link_isolated] fails.
   From its entry, the linked run leaves L at the gadget, and its
   observations differ from the declared leakage. So at capacity 1, the
   export does not implement its box, [implements]. *)
Lemma not_implements : ~ implements deq (prog ctx) (prog lib) inLr 1 (xl 1).
Proof.
  intros H.
  destruct (H (entry 7) [Dstep; Dstep; Dstep; Dstep; Dstep; Dstep; Dstep; Dret gadget; Dstep]
              eq_refl eq_refl eq_refl eq_refl) as [Hl _].
  vm_compute in Hl. discriminate Hl.
Qed.

(* This theorem strengthens [depth_needed] of DepthNeeded.v, the second
   row of Table 2 of the paper. Here L is SCT on its own at capacity 1, so
   the depth bound is needed independently of the other hypotheses of
   Theorem 1. *)
Theorem depth_needed_lr :
  code_wf deq (prog ctx) /\ code_wf deq (prog lib) /\
  (* at capacity 2, every hypothesis of [sct_transfer] holds, and the real
     world is SCT *)
  (forall x, In x [xl 2] ->
     x_proper deq x /\ body_ok (prog lib) inLr 2 x /\
     sct_isolated (prog lib) inLr 2 x /\ tseq deq (prog lib) inLr 2 x) /\
  (forall s1 s2 D, low s1 s2 ->
     exec_real (prog ctx) (prog lib) inLr 2 s1 D = exec_real (prog ctx) (prog lib) inLr 2 s2 D) /\
  (* at capacity 1, [body_ok] fails, while [x_proper], SCT on its own and
     [tseq] hold *)
  ~ body_ok (prog lib) inLr 1 (xl 1) /\ x_proper deq (xl 1) /\
  sct_isolated (prog lib) inLr 1 (xl 1) /\ tseq deq (prog lib) inLr 1 (xl 1) /\
  (* at capacity 1, the ideal world is SCT, the real world differs from it,
     and the real world is not SCT *)
  (forall s1 s2 D, low s1 s2 ->
     exec_ideal (prog ctx) (prog lib) inLr 1 [xl 1] (length D) s1 D =
     exec_ideal (prog ctx) (prog lib) inLr 1 [xl 1] (length D) s2 D) /\
  (exists C s D, exec_real C (prog lib) inLr 1 s D <>
                 exec_ideal C (prog lib) inLr 1 [xl 1] (length D) s D) /\
  ~ (forall s1 s2 D, low s1 s2 ->
       exec_real (prog ctx) (prog lib) inLr 1 s1 D = exec_real (prog ctx) (prog lib) inLr 1 s2 D).
Proof.
  split; [apply prog_wf|]. split; [apply prog_wf|].
  split.
  { intros x [<- | []]. split; [apply proper_l|]. split; [apply body_cap2|].
    split; [apply sct_lr | exact tseq_cap2]. }
  split; [exact real_sct_cap2|].
  split; [apply not_body_cap1|]. split; [apply proper_l|].
  split; [apply sct_lr|]. split; [exact tseq_cap1|].
  split; [intros; apply ideal_sct; assumption|].
  split; [exact real_ideal_differ | exact real_not_sct].
Qed.
