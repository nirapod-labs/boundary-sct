(* A library with one export that meets the hypotheses of Theorem 1 of
   the paper, from Section 4.4, on the machine of Boundary.v. This export
   satisfies [body_ok], [sct_isolated] and [tseq], so [exec_real_ideal]
   applies to it in [good_real_ideal], and it meets every condition that
   [sct_transfer] places on a library.

   Through its pointer argument r1, the export loads a secret into its
   scratch register r2. It computes its result from that secret, clears
   r2 and returns through a fence. Its precondition makes its argument
   check fall through. A misprediction of this check skips the clearing,
   and the fence stops that path before the return. For Section 4.6,
   FenceNeeded.v shows on Machine.v's machine that without this fence such
   a misprediction leaks.

     100  r2 := mem[r1]        load the secret
     101  if r4 <> 0 goto 104  argument check (x_pre: r4 = 0)
     102  r3 := r2 + 1         result
     103  r2 := 0              clear scratch register r2
     104  fence
     105  ret                  exit
*)

From Stdlib Require Import List ZArith Bool Lia.
From BoundarySCT Require Import Boundary.
Import ListNotations.
Open Scope Z_scope.

Definition sp : reg := 0%nat.

Definition inL (a : addr) : bool := (100 <=? a) && (a <=? 105).

Definition lib (a : addr) : option instr :=
  if a =? 100 then Some (Iload 2%nat 1%nat)
  else if a =? 101 then Some (Ibr 4%nat 104)
  else if a =? 102 then Some (Iop 3%nat (fun l => hd 0 l + 1) [2%nat])
  else if a =? 103 then Some (Iop 2%nat (fun _ => 0) [])
  else if a =? 104 then Some Ifence
  else if a =? 105 then Some Iret
  else None.

Definition post_regs (s : state) : reg -> val :=
  let v := mem s (regs s 1%nat) in
  upd_reg (upd_reg (upd_reg (regs s) 2%nat v) 3%nat (v + 1)) 2%nat 0.

Definition xgood : export := {|
  x_entry := 100;
  x_exit := 105;
  x_body := inL;
  x_pre := fun s => regs s 4%nat =? 0;
  x_pub := fun s => [regs s 1%nat];
  x_leak := fun p D =>
    match D with
    | Dstep :: (Dstep | Dforce _) :: _ => [Oaddr (hd 0 p); Obr false]
    | Dstep :: _ => [Oaddr (hd 0 p)]
    | _ => []
    end;
  x_len := fun _ _ => 5%nat;
  x_ok := fun _ D =>
    match D with
    | Dstep :: (Dstep | Dforce false) :: Dstep :: Dstep :: Dstep :: _ => true
    | _ => false
    end;
  x_post := fun s => mkState 105 (post_regs s) (mem s) false (rsb s) |}.

Lemma body_good : body_ok lib inL xgood.
Proof.
  unfold body_ok; cbn.
  repeat split; try reflexivity.
  - intros a Ha; exact Ha.
  - intros a i Ha Hi Hne.
    apply andb_prop in Ha as [H1 H2]. apply Z.leb_le in H1, H2.
    assert (a = 100 \/ a = 101 \/ a = 102 \/ a = 103 \/ a = 104 \/ a = 105)
      as [-> | [-> | [-> | [-> | [-> | ->]]]]] by lia;
      try contradiction; cbn in Hi; injection Hi as <-; cbn;
      repeat split; discriminate.
Qed.

Ltac split_run n simp leaf :=
  cbn in *; simp; cbn in *;
  first [ solve [leaf]
        | lazymatch n with
          | S ?m => match goal with D : list directive |- _ =>
                      destruct D as [|[| [] |?t] D]; split_run m simp leaf
                    end
          end ].

Lemma sct_good : sct_isolated lib inL sp xgood.
Proof.
  intros [pc0 R M ms0 rsb0] D Hpc Hms Hpre; cbn in Hpc, Hms, Hpre; subst pc0 ms0.
  apply Z.eqb_eq in Hpre.
  split_run 6%nat ltac:(rewrite ?Hpre in *) auto.
Qed.

Lemma tseq_good : tseq lib inL sp xgood.
Proof.
  intros [pc0 R M ms0 rsb0] D s' D' Hpc Hms Hpre;
    cbn in Hpc, Hms, Hpre; subst pc0 ms0.
  apply Z.eqb_eq in Hpre. revert s' D'.
  split_run 6%nat ltac:(rewrite ?Hpre in *)
    ltac:(intros s' D' Hrun; first [discriminate Hrun | injection Hrun as <- _; reflexivity]).
Qed.

Corollary good_real_ideal C :
  forall D s, exec_real C lib inL sp s D = exec_ideal C lib inL sp [xgood] (length D) s D.
Proof.
  apply exec_real_ideal. intros x [<- | []].
  apply implements_of_parts; [exact body_good | exact sct_good | exact tseq_good].
Qed.

Definition s0 : state :=
  mkState 100 (fun r => if Nat.eqb r 1 then 50 else 0)
    (fun a => if a =? 50 then 42 else 0) false [].

Example good_run :
  x_pre xgood s0 = true /\
  (exists s1, step (isolated lib inL) inL sp s0 Dstep = Some (s1, [Oaddr 50]) /\
              regs s1 2%nat = 42) /\
  run_until (isolated lib inL) inL sp 105 s0 [Dstep; Dstep; Dstep; Dstep; Dstep] =
    ([Oaddr 50; Obr false], Some (x_post xgood s0, [])) /\
  regs (x_post xgood s0) 2%nat = 0 /\ regs (x_post xgood s0) 3%nat = 43.
Proof. repeat split; try reflexivity. eexists; split; reflexivity. Qed.
