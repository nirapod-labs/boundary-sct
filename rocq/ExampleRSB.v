(* A library with one export that makes an internal call and meets the
   hypotheses of Theorem 1 of the paper, from Section 4.4, on the machine
   of BoundaryRSB.v, with an RSB of capacity 1. This export satisfies
   [x_proper], [body_ok], [sct_isolated] and [tseq], so [exec_real_ideal]
   applies to it in [call_real_ideal], and it meets every condition that
   [sct_transfer] places on a library.

     100  r2 := mem[r1]    load the secret
     101  call 200         call f, which pushes 102 on the RSB
     102  r2 := 0          clear scratch register r2
     103  fence
     104  ret              exit
     200  r3 := r2 + 1     f: result
     201  ret              f returns to 102, predicted by the RSB

   Function 0 is 100-104 and function 1, f, is 200-201, with heights
   ht 0 = 1 and ht 1 = 0. At 101, the call writes its return address
   below the stack pointer, so a run's state at the exit equals the exit
   state only pointwise. Its stack pointer is (sp - 1) + 1, and its
   registers are a chain of updates. For this reason, [seq] compares
   states pointwise. *)

From Stdlib Require Import List ZArith Bool Lia.
From BoundarySCT Require Import Boundary BoundaryRSB.
Import ListNotations.
Open Scope Z_scope.

Definition sp : reg := 0%nat.
Definition cap : nat := 1.

Definition inL (a : addr) : bool :=
  ((100 <=? a) && (a <=? 104)) || ((200 <=? a) && (a <=? 201)).

Definition lib (a : addr) : option instr :=
  if a =? 100 then Some (Iload 2%nat 1%nat)
  else if a =? 101 then Some (Icall 200)
  else if a =? 102 then Some (Iop 2%nat (fun _ => 0) [])
  else if a =? 103 then Some Ifence
  else if a =? 104 then Some Iret
  else if a =? 200 then Some (Iop 3%nat (fun l => hd 0 l + 1) [2%nat])
  else if a =? 201 then Some Iret
  else None.

Definition fn (a : addr) : nat := if 200 <=? a then 1 else 0.
Definition ht (f : nat) : nat := if Nat.eqb f 0 then 1 else 0.

Definition post_regs (s : state) : reg -> val :=
  let v := mem s (regs s 1%nat) in
  upd_reg (upd_reg (regs s) 3%nat (v + 1)) 2%nat 0.

Definition post_mem (s : state) : addr -> val :=
  upd_mem (mem s) (regs s sp - 1) 102.

Definition xcall : export := {|
  x_entry := 100;
  x_exit := 104;
  x_body := inL;
  x_pre := fun _ => true;
  x_pub := fun s => [regs s 1%nat; regs s sp];
  x_leak := fun p D =>
    let a := nth 0 p 0 in
    let r := nth 1 p 0 - 1 in
    match D with
    | Dstep :: Dstep :: Dstep :: Dstep :: _ => [Oaddr a; Oaddr r; Oaddr r; Opc 102]
    | Dstep :: Dstep :: _ => [Oaddr a; Oaddr r]
    | Dstep :: _ => [Oaddr a]
    | _ => []
    end;
  x_len := fun _ _ => 6%nat;
  x_ok := fun _ D =>
    match D with
    | Dstep :: Dstep :: Dstep :: Dstep :: Dstep :: Dstep :: _ => true
    | _ => false
    end;
  x_post := fun s => mkState 104 (post_regs s) (post_mem s) false [] |}.

Ltac zsimp :=
  repeat match goal with
  | |- context [Z.eqb ?a ?b] =>
      first [ replace (Z.eqb a b) with true by (symmetry; apply Z.eqb_eq; lia)
            | replace (Z.eqb a b) with false by (symmetry; apply Z.eqb_neq; lia) ]
  end.

Ltac simp := unfold upd_mem in *; zsimp.

Ltac split_run n simp leaf :=
  cbn in *; simp; cbn in *;
  first [ solve [leaf]
        | lazymatch n with
          | S ?m => match goal with D : list directive |- _ =>
                      destruct D as [|[| [] |?t] D]; split_run m simp leaf
                    end
          end ].

Ltac obs_eq :=
  repeat match goal with
  | |- ?l = ?l => reflexivity
  | |- (_ :: _) = (_ :: _) => f_equal
  | |- Oaddr _ = Oaddr _ => f_equal; lia
  end.

Ltac pointwise :=
  intros; unfold upd_reg, upd_mem, sp in *; cbn in *;
  repeat (match goal with
          | |- context [Nat.eqb ?a ?b] => destruct (Nat.eqb_spec a b); subst
          | |- context [Z.eqb ?a ?b] => destruct (Z.eqb_spec a b)
          end; cbn in *);
  first [ reflexivity | lia | exfalso; lia ].

Ltac seq_solve :=
  unfold seq; cbn; repeat split; try reflexivity; unfold post_regs, post_mem; pointwise.

Lemma inL_cases a :
  inL a = true ->
  a = 100 \/ a = 101 \/ a = 102 \/ a = 103 \/ a = 104 \/ a = 200 \/ a = 201.
Proof.
  unfold inL. intros Ha. apply orb_true_iff in Ha as [Ha | Ha];
    apply andb_prop in Ha as [H1 H2]; apply Z.leb_le in H1, H2; lia.
Qed.

Lemma body_call : body_ok lib inL cap xcall.
Proof.
  exists fn, ht. unfold body_shape; cbn.
  split; [repeat split; unfold cap; lia|].
  split; [repeat split|].
  split; [intros a Ha; exact Ha|].
  intros a i Ha Hi Hne.
  destruct (inL_cases a Ha) as [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]];
    try (exfalso; apply Hne; reflexivity);
    cbn in Hi; injection Hi as <-; cbn;
    repeat split; try discriminate; try lia; try (intros E; discriminate E);
    intros; reflexivity.
Qed.

Lemma proper_call : x_proper xcall.
Proof.
  intros s1 s2 (Hpc & Hr & Hm & Hms & Hrsb).
  split; [reflexivity|]. split; [cbn; rewrite !Hr; reflexivity|].
  unfold seq; cbn; repeat split; try reflexivity; intros;
    unfold post_regs, post_mem, upd_reg, upd_mem; rewrite ?Hr, ?Hm; reflexivity.
Qed.

Lemma sct_call : sct_isolated lib inL sp cap xcall.
Proof.
  intros [pc0 R M ms0 rsb0] D Hpc Hms Hrsb _; cbn in Hpc, Hms, Hrsb; subst pc0 ms0 rsb0.
  split_run 7%nat simp auto.
Qed.

Lemma tseq_call : tseq lib inL sp cap xcall.
Proof.
  intros [pc0 R M ms0 rsb0] D s' D' Hpc Hms Hrsb _; cbn in Hpc, Hms, Hrsb; subst pc0 ms0 rsb0.
  revert s' D'.
  split_run 7%nat simp
    ltac:(intros s' D' Hrun; first [discriminate Hrun | injection Hrun as <- _; seq_solve]).
Qed.

(* L's code leaves L only by a return. So on a run that starts with an
   empty RSB, every call from the context finds the RSB empty, and the
   box's condition on the RSB always holds, by [rsb_inv_reach] and
   [boxed_reach]. *)
Lemma closed_call : L_closed lib inL.
Proof.
  intros a i Ha Hi.
  destruct (inL_cases a Ha) as [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]];
    cbn in Hi; injection Hi as <-; cbn; repeat split.
Qed.

Corollary call_real_ideal C :
  forall D s, exec_real C lib inL sp cap s D = exec_ideal C lib inL sp cap [xcall] (length D) s D.
Proof.
  apply exec_real_ideal. intros x [<- | []]. split; [exact proper_call|].
  apply implements_of_parts; [exact body_call | exact sct_call | exact tseq_call].
Qed.

Definition s0 : state :=
  mkState 100 (fun r => if Nat.eqb r 0 then 1000 else if Nat.eqb r 1 then 50 else 0)
    (fun a => if a =? 50 then 42 else 0) false [].

Example call_run :
  (exists s1 s2,
     step (isolated lib inL) inL sp cap s0 Dstep = Some (s1, [Oaddr 50]) /\
     regs s1 2%nat = 42 /\
     step (isolated lib inL) inL sp cap s1 Dstep = Some (s2, [Oaddr 999]) /\
     pc s2 = 200 /\ rsb s2 = [102]) /\
  (exists s',
     run_until (isolated lib inL) inL sp cap 104 s0 [Dstep; Dstep; Dstep; Dstep; Dstep; Dstep] =
       ([Oaddr 50; Oaddr 999; Oaddr 999; Opc 102], Some (s', [])) /\
     seq s' (x_post xcall s0) /\ rsb s' = [] /\ regs s' 2%nat = 0 /\ regs s' 3%nat = 43).
Proof.
  split.
  - do 2 eexists. repeat split; reflexivity.
  - eexists. split; [reflexivity|]. split; [seq_solve | repeat split].
Qed.
