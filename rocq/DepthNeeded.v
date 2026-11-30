(* A call-depth bound is needed, for Section 4.6 and Table 2 of the paper.
   L's export calls f and f calls g, so its call depth is 2. Calls and
   returns go through the stack, as on x86-64, over registers and memory
   from Concrete.v. A context calls the export at 0 and has a gadget at 10
   that loads through r2.

     100  call 200        export calls f           RSB [101]
     101  r2 := 0         clear the secret
     102  fence
     103  ret             exit
     200  call 300        f calls g                RSB [201; 101]
     201  ret             f returns
     300  r3 := r4 + 1    g computes its result from a public input
     301  ret             g returns

   A secret arrives in r2 and stays there until 101. With RSB capacity 2,
   the RSB predicts every internal ret, the export meets every hypothesis
   of [sct_transfer], Corollary 1 of the paper, and the real world is
   SCT. At capacity 1, f's call at 200 drops 101 from the RSB, so f's ret
   finds it empty, and the attacker sends that ret to the gadget. Here
   the ideal world is still SCT, [body_ok] fails only through its depth
   bound, and the real world is not SCT, by [depth_needed]. At capacity 1,
   L is not SCT on its own either, by [underflow_not_sct]. *)

From Stdlib Require Import List ZArith Bool Lia.
From BoundarySCT Require Import Boundary Machine Concrete.
Import ListNotations.
Open Scope Z_scope.

Definition inD (a : addr) : bool :=
  ((100 <=? a) && (a <=? 103)) || ((200 <=? a) && (a <=? 201)) ||
  ((300 <=? a) && (a <=? 301)).

Definition deep (a : addr) : option ins :=
  if a =? 100 then Some (Call 200)
  else if a =? 101 then Some (Op 2%nat (fun _ => 0) [])
  else if a =? 102 then Some Fence
  else if a =? 103 then Some Ret
  else if a =? 200 then Some (Call 300)
  else if a =? 201 then Some Ret
  else if a =? 300 then Some (Op 3%nat (fun l => hd 0 l + 1) [4%nat])
  else if a =? 301 then Some Ret
  else None.

Definition fnd (a : addr) : nat := if 300 <=? a then 2 else if 200 <=? a then 1 else 0.
Definition htd (f : nat) : nat := 2 - f.

Definition xd : export RM := {|
  x_entry := 100;
  x_exit := 103;
  x_body := inD;
  x_pre := fun _ => true;
  x_pub := fun s => [rg (dat s) sp; rg (dat s) 4%nat];
  x_leak := fun p D =>
    let S := nth 0 p 0 in
    match D with
    | Dstep :: Dstep :: Dstep :: Dstep :: Dstep :: _ =>
        [Oaddr (S - 1); Oaddr (S - 2); Oaddr (S - 2); Opc 201; Oaddr (S - 1); Opc 101]
    | Dstep :: Dstep :: Dstep :: Dstep :: _ =>
        [Oaddr (S - 1); Oaddr (S - 2); Oaddr (S - 2); Opc 201]
    | Dstep :: Dstep :: _ => [Oaddr (S - 1); Oaddr (S - 2)]
    | Dstep :: _ => [Oaddr (S - 1)]
    | _ => []
    end;
  x_len := fun _ _ => 7%nat;
  x_ok := fun _ D =>
    match D with
    | Dstep :: Dstep :: Dstep :: Dstep :: Dstep :: Dstep :: Dstep :: _ => true
    | _ => false
    end;
  x_post := fun s =>
    let R := rg (dat s) in
    let M := mm (dat s) in
    mkState 103 (upd_reg (upd_reg R 3%nat (R 4%nat + 1)) 2%nat 0,
                 upd_mem (upd_mem M (R sp - 1) 101) (R sp - 2) 201) false [] |}.

Definition gadget : addr := 10.

Definition Cd (a : addr) : option ins :=
  if a =? 0 then Some (Call 100)
  else if a =? gadget then Some (Load 6%nat 2%nat)
  else None.

Definition R0 (v : val) (r : reg) : val :=
  if Nat.eqb r 0 then 1000 else if Nat.eqb r 2 then v else 0.

Definition init (v : val) : state RM := mkState 0 (R0 v, fun _ => 0) false [].

Definition low (s1 s2 : state RM) : Prop := exists v1 v2, s1 = init v1 /\ s2 = init v2.

Lemma inD_cases a :
  inD a = true ->
  a = 100 \/ a = 101 \/ a = 102 \/ a = 103 \/ a = 200 \/ a = 201 \/ a = 300 \/ a = 301.
Proof.
  unfold inD. intros Ha. apply orb_true_iff in Ha as [Ha | Ha];
    [apply orb_true_iff in Ha as [Ha | Ha]|];
    apply andb_prop in Ha as [H1 H2]; apply Z.leb_le in H1, H2; lia.
Qed.

Lemma body_cap2 : body_ok (prog deep) inD 2 xd.
Proof.
  exists fnd, htd, (fun _ => false). unfold body_shape; cbn.
  split; [repeat split; lia|].
  split; [repeat split|].
  split; [intros a Ha; exact Ha|].
  intros a i Ha Hi Hne.
  destruct (inD_cases a Ha) as [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]];
    try (exfalso; apply Hne; reflexivity);
    cbn in Hi; injection Hi as <-; cbn;
    repeat split; try discriminate; try lia.
Qed.

(* At capacity 1, no function map, heights and tail give L's structure.
   Calls at 100 and 200 need ht 0 > ht (fn 200) > ht (fn 300), so
   ht 0 >= 2, but an export's height must be at most the RSB
   capacity. *)
Lemma not_body_cap1 : ~ body_ok (prog deep) inD 1 xd.
Proof.
  intros (f & h & tl & (_ & Hf0 & Hcap) & _ & _ & Hbody). cbn in Hf0.
  pose proof (Hbody 100 (den (Call 200)) eq_refl eq_refl ltac:(discriminate)) as H1.
  pose proof (Hbody 200 (den (Call 300)) eq_refl eq_refl ltac:(discriminate)) as H2.
  cbn in H1, H2.
  destruct (tl 100); [contradiction|]. destruct (tl 200); [contradiction|].
  destruct H1 as (_ & _ & H1 & _). destruct H2 as (_ & _ & H2 & _).
  rewrite Hf0 in H1. lia.
Qed.

Lemma proper_d : x_proper deq xd.
Proof.
  intros [p1 t1 b1 l1] [p2 t2 b2 l2] (Hp & [Hr Hm] & Hb & Hl). cbn in *.
  rewrite !Hr. split; [reflexivity|]. split; [reflexivity|].
  unfold seqv, deq; cbn. repeat split; intros;
    unfold upd_reg, upd_mem; rewrite ?Hr, ?Hm; reflexivity.
Qed.

Lemma sct_cap2 : sct_isolated (prog deep) inD 2 xd.
Proof.
  intros [pc0 [R M] ms0 rsb0] D Hpc Hms Hrsb _; cbn in Hpc, Hms, Hrsb; subst pc0 ms0 rsb0.
  split_run 8%nat simp ltac:(split; [obs_eq | auto]).
Qed.

Lemma tseq_cap2 : tseq deq (prog deep) inD 2 xd.
Proof.
  intros [pc0 [R M] ms0 rsb0] D s' D' Hpc Hms Hrsb _; cbn in Hpc, Hms, Hrsb; subst pc0 ms0 rsb0.
  revert s' D'.
  split_run 8%nat simp
    ltac:(intros s' D' Hrun; first [discriminate Hrun | injection Hrun as <- _; seqv_solve]).
Qed.

Lemma tseq_cap1 : tseq deq (prog deep) inD 1 xd.
Proof.
  intros [pc0 [R M] ms0 rsb0] D s' D' Hpc Hms Hrsb _; cbn in Hpc, Hms, Hrsb; subst pc0 ms0 rsb0.
  revert s' D'.
  split_run 8%nat ltac:(simp; tsplit)
    ltac:(intros s' D' Hrun;
          first [discriminate Hrun | injection Hrun as <- _; seqv_solve | ms_dead Hrun]).
Qed.

Definition entry (v : val) : state RM :=
  mkState 100 (upd_reg (R0 v) sp 999, upd_mem (fun _ => 0) 999 1) false [].

Lemma ideal_first c v d D n :
  exec_ideal (prog Cd) (prog deep) inD c [xd] (S n) (init v) (d :: D) =
  match d with
  | Dstep =>
      [Oaddr 999] ++ x_leak xd [999; 0] D ++
      (if x_ok xd [999; 0] D
       then exec_ideal (prog Cd) (prog deep) inD c [xd] n (x_post xd (entry v))
              (skipn (x_len xd [999; 0] D) D)
       else [])
  | _ => []
  end.
Proof. destruct d; reflexivity. Qed.

(* A secret stays in a register, out of memory, and each box ends its call
   with that register cleared. *)
Lemma ideal_sct c s1 s2 D :
  low s1 s2 ->
  exec_ideal (prog Cd) (prog deep) inD c [xd] (length D) s1 D =
  exec_ideal (prog Cd) (prog deep) inD c [xd] (length D) s2 D.
Proof.
  intros (v1 & v2 & -> & ->).
  destruct D as [|d D]; [reflexivity|]. cbn [length].
  rewrite !ideal_first. destruct d; try reflexivity.
  do 2 f_equal. destruct (x_ok xd [999; 0] D); [|reflexivity].
  apply (exec_ideal_seq deq (prog Cd) (prog deep) inD c [xd]).
  - apply prog_wf.
  - apply prog_wf.
  - intros x [<- | []]. exact proper_d.
  - unfold entry, R0. seqv_solve.
Qed.

Corollary real_sct_cap2 s1 s2 D :
  low s1 s2 ->
  exec_real (prog Cd) (prog deep) inD 2 s1 D = exec_real (prog Cd) (prog deep) inD 2 s2 D.
Proof.
  revert s1 s2 D.
  apply (sct_transfer deq (prog Cd) (prog deep) inD 2 [xd] low).
  - apply prog_wf.
  - apply prog_wf.
  - intros x [<- | []].
    split; [exact proper_d|]. split; [exact body_cap2|].
    split; [exact sct_cap2 | exact tseq_cap2].
  - intros s1 s2 D. apply ideal_sct.
Qed.

Definition attack : list directive :=
  [Dstep; Dstep; Dstep; Dstep; Dstep; Dret gadget; Dstep].

(* At capacity 1, f's ret finds an empty RSB and goes to the gadget, whose
   load through r2 observes the secret. *)
Lemma real_attack v :
  exec_real (prog Cd) (prog deep) inD 1 (init v) attack =
  [Oaddr 999; Oaddr 998; Oaddr 997; Oaddr 997; Opc 201; Oaddr 998; Opc gadget; Oaddr v].
Proof. reflexivity. Qed.

(* In the ideal world, the box replaces this call. [xd] declares the
   leakage of a run at capacity 2. That run ends before f's ret, because
   a ret that an RSB entry predicts has no step under [Dret]. Since the
   export never reaches its exit, ideal observations end there. *)
Lemma ideal_attack v :
  exec_ideal (prog Cd) (prog deep) inD 1 [xd] (length attack) (init v) attack =
  [Oaddr 999; Oaddr 998; Oaddr 997; Oaddr 997; Opc 201].
Proof. reflexivity. Qed.

Lemma cap2_attack v :
  exec_real (prog Cd) (prog deep) inD 2 (init v) attack =
  [Oaddr 999; Oaddr 998; Oaddr 997; Oaddr 997; Opc 201].
Proof. reflexivity. Qed.

Lemma real_not_sct :
  ~ (forall s1 s2 D, low s1 s2 ->
       exec_real (prog Cd) (prog deep) inD 1 s1 D = exec_real (prog Cd) (prog deep) inD 1 s2 D).
Proof.
  intros H.
  specialize (H (init 7) (init 8) attack
                (ex_intro _ 7 (ex_intro _ 8 (conj eq_refl eq_refl)))).
  rewrite !real_attack in H. discriminate H.
Qed.

(* Inside Theorem 1's proof, containment [run_until_link_isolated] fails.
   From its entry, the linked run leaves L at the gadget, and its
   observations differ from [xd]'s declared leakage. So at capacity 1,
   [xd] does not implement its box, [implements]. *)
Lemma not_implements : ~ implements deq (prog Cd) (prog deep) inD 1 xd.
Proof.
  intros H.
  destruct (H (entry 7) [Dstep; Dstep; Dstep; Dstep; Dret gadget; Dstep]
              eq_refl eq_refl eq_refl eq_refl) as [Hl _].
  vm_compute in Hl. discriminate Hl.
Qed.

(* On its own, L meets the same empty RSB at f's ret. Each such ret that
   an attacker sends back to itself moves sp up one slot. A final ret
   goes to its actual target, the word in the caller's stack slot above
   the return address, and observes it by [Opc]. So in this model,
   [sct_isolated] rejects L at capacity 1 for every export record whose
   precondition admits two entry states that differ only in that slot,
   and whose public part ignores it. Here the depth bound is not
   independent of SCT on its own. FenceNeeded.v shows the same for the
   fence, with returns through the stack, by [empty_rsb_not_sct]. *)

Definition entry_k (n : val) : state RM :=
  mkState 100 (fun r => if Nat.eqb r 0 then 999 else 0,
               fun a => if a =? 999 then 1 else if a =? 1000 then n else 0) false [].

(* f's ret finds an empty RSB. An attacker sends it back to itself twice,
   which moves sp to 1000. A third ret goes to its actual target, the
   word in slot 1000. *)
Definition climb : list directive :=
  [Dstep; Dstep; Dstep; Dstep; Dret 201; Dret 201; Dstep].

Lemma climb_leak :
  fst (run_until (isolated (prog deep) inD) inD 1 103 (entry_k 0) climb) =
    [Oaddr 998; Oaddr 997; Oaddr 997; Opc 201; Oaddr 998; Opc 201;
     Oaddr 999; Opc 201; Oaddr 1000; Opc 0] /\
  fst (run_until (isolated (prog deep) inD) inD 1 103 (entry_k 1) climb) =
    [Oaddr 998; Oaddr 997; Oaddr 997; Opc 201; Oaddr 998; Opc 201;
     Oaddr 999; Opc 201; Oaddr 1000; Opc 1].
Proof. split; reflexivity. Qed.

Lemma underflow_not_sct x :
  x_entry x = 100 -> x_exit x = 103 ->
  x_pre x (entry_k 0) = true -> x_pre x (entry_k 1) = true ->
  x_pub x (entry_k 0) = x_pub x (entry_k 1) ->
  ~ sct_isolated (prog deep) inD 1 x.
Proof.
  intros Hen Hex H0 H1 Hp Hsct.
  destruct (Hsct (entry_k 0) climb (eq_sym Hen) eq_refl eq_refl H0) as [L0 _].
  destruct (Hsct (entry_k 1) climb (eq_sym Hen) eq_refl eq_refl H1) as [L1 _].
  rewrite Hp, <- L1, Hex in L0. vm_compute in L0. discriminate L0.
Qed.

Corollary not_sct_cap1 : ~ sct_isolated (prog deep) inD 1 xd.
Proof. apply underflow_not_sct; reflexivity. Qed.

(* This theorem is the second row of Table 2 of the paper. *)
Theorem depth_needed :
  code_wf deq (prog Cd) /\ code_wf deq (prog deep) /\
  (* at capacity 2, every hypothesis of [sct_transfer] holds, and the real
     world is SCT *)
  (forall x, In x [xd] ->
     x_proper deq x /\ body_ok (prog deep) inD 2 x /\
     sct_isolated (prog deep) inD 2 x /\ tseq deq (prog deep) inD 2 x) /\
  (forall s1 s2 D, low s1 s2 ->
     exec_real (prog Cd) (prog deep) inD 2 s1 D = exec_real (prog Cd) (prog deep) inD 2 s2 D) /\
  (* at capacity 1, [body_ok] fails, [x_proper] and [tseq] still hold, the
     ideal world is SCT and the real world is not *)
  ~ body_ok (prog deep) inD 1 xd /\ x_proper deq xd /\ tseq deq (prog deep) inD 1 xd /\
  (forall s1 s2 D, low s1 s2 ->
     exec_ideal (prog Cd) (prog deep) inD 1 [xd] (length D) s1 D =
     exec_ideal (prog Cd) (prog deep) inD 1 [xd] (length D) s2 D) /\
  ~ (forall s1 s2 D, low s1 s2 ->
       exec_real (prog Cd) (prog deep) inD 1 s1 D = exec_real (prog Cd) (prog deep) inD 1 s2 D) /\
  (* at capacity 1, L is not SCT on its own either *)
  ~ sct_isolated (prog deep) inD 1 xd.
Proof.
  split; [apply prog_wf|]. split; [apply prog_wf|].
  split.
  { intros x [<- | []]. split; [exact proper_d|]. split; [exact body_cap2|].
    split; [exact sct_cap2 | exact tseq_cap2]. }
  split; [exact real_sct_cap2|].
  split; [exact not_body_cap1|]. split; [exact proper_d|]. split; [exact tseq_cap1|].
  split; [intros; apply ideal_sct; assumption|].
  split; [exact real_not_sct | exact not_sct_cap1].
Qed.
