(* A concrete instance of the machine of Machine.v, in which
   FenceNeeded.v, DepthNeeded.v and ClearingNeeded.v state their
   counterexamples for Section 4.6 and Table 2 of the paper.

   Its data [RM] are a register file and a memory, both total functions,
   and [deq] compares them pointwise. Programs are written in a small
   syntax [ins], which [den] maps to instructions of Machine.v. Every
   program built with [prog] is well formed by [prog_wf], so every
   [code_wf] hypothesis of Machine.v holds for every example. Speculation,
   the RSB and its capacity are as in Machine.v.

   Calls and returns come in two kinds, one for each target architecture.
   [Call t] and [Ret] go through the stack, like x86-64's [call] and
   [ret], with one word per slot. [Call t] moves sp to sp - 1, stores its
   return address there and observes that slot. [Ret] reads the word at
   sp, observes that slot and adds 1 to sp. [Bl t] and [RetLr] go through
   the link register [lr], like ARMv8-A's [bl] and [ret]. They touch no
   memory and observe nothing besides their target, which the machine
   observes at every return.

   Concrete.v also proves a simulation lemma for [run_until],
   [run_until_sim], and that [run_until] stops with a suffix of its
   directive list, [run_until_suffix]. It provides tactics that compute
   runs from states with abstract registers and memory. *)

From Stdlib Require Import List ZArith Bool Lia.
From BoundarySCT Require Import Boundary Machine.
Import ListNotations.
Open Scope Z_scope.

Definition RM : Type := (reg -> val) * (addr -> val).

Definition rg (t : RM) : reg -> val := fst t.
Definition mm (t : RM) : addr -> val := snd t.

Definition deq (t1 t2 : RM) : Prop :=
  (forall r, rg t1 r = rg t2 r) /\ (forall a, mm t1 a = mm t2 a).

Lemma deq_refl t : deq t t.
Proof. split; reflexivity. Qed.

Definition sp : reg := 0%nat.
Definition lr : reg := 30%nat.

Inductive ins : Type :=
| Op (x : reg) (f : list val -> val) (args : list reg)
| Load (x a : reg)
| Br (c : reg) (t : addr)
| Jmp (t : addr)
| Call (t : addr)                                      (* through the stack *)
| Ret
| Bl (t : addr)                                        (* through lr *)
| RetLr
| Fence.

Definition den (i : ins) : instr RM :=
  match i with
  | Op x f args =>
      Ibasic (fun t : RM => (upd_reg (rg t) x (f (map (rg t) args)), mm t)) (fun _ => [])
  | Load x a =>
      Ibasic (fun t : RM => (upd_reg (rg t) x (mm t (rg t a)), mm t))
             (fun t : RM => [Oaddr (rg t a)])
  | Br c tg => Ibr (fun t : RM => negb (Z.eqb (rg t c) 0)) tg
  | Jmp tg => Ijmp tg
  | Call tg =>
      Icall (fun ra (t : RM) => let a := rg t sp - 1 in
                                ((upd_reg (rg t) sp a, upd_mem (mm t) a ra), [Oaddr a])) tg
  | Ret =>
      Iret (fun t : RM => let a := rg t sp in
                          (mm t a, (upd_reg (rg t) sp (a + 1), mm t), [Oaddr a]))
  | Bl tg => Icall (fun ra (t : RM) => ((upd_reg (rg t) lr ra, mm t), [])) tg
  | RetLr => Iret (fun t : RM => (rg t lr, t, []))
  | Fence => Ifence
  end.

Definition prog (c : addr -> option ins) (a : addr) : option (instr RM) :=
  option_map den (c a).

Lemma upd_reg_ext r1 r2 x v1 v2 :
  (forall r, r1 r = r2 r) -> v1 = v2 -> forall r, upd_reg r1 x v1 r = upd_reg r2 x v2 r.
Proof. intros H -> r. unfold upd_reg. destruct (Nat.eqb r x); auto. Qed.

Lemma upd_mem_ext m1 m2 a v1 v2 :
  (forall b, m1 b = m2 b) -> v1 = v2 -> forall b, upd_mem m1 a v1 b = upd_mem m2 a v2 b.
Proof. intros H -> b. unfold upd_mem. destruct (Z.eqb b a); auto. Qed.

Lemma den_wf i : instr_wf deq (den i).
Proof.
  destruct i; cbn [den instr_wf]; unfold deq.
  -
    intros t1 t2 [Hr Hm]. cbn [rg mm fst snd].
    assert (E : map (rg t1) args = map (rg t2) args) by (apply map_ext; exact Hr).
    split; [|reflexivity].
    split; [apply upd_reg_ext; [exact Hr | congruence] | exact Hm].
  -
    intros t1 t2 [Hr Hm]. cbn [rg mm fst snd].
    pose proof (Hr a) as Ea. pose proof (Hm (rg t2 a)) as Em.
    split; [|congruence].
    split; [apply upd_reg_ext; [exact Hr | congruence] | exact Hm].
  -
    intros t1 t2 [Hr _]. pose proof (Hr c). congruence.
  -
    exact I.
  -
    intros a t1 t2 [Hr Hm]. cbn [rg mm fst snd].
    rewrite (Hr sp).
    split; [|reflexivity].
    split; [apply upd_reg_ext; [exact Hr | reflexivity]
           | apply upd_mem_ext; [exact Hm | reflexivity]].
  -
    intros t1 t2 [Hr Hm]. cbn [rg mm fst snd].
    pose proof (Hr sp) as Es. pose proof (Hm (rg t2 sp)) as Em.
    split; [congruence|]. split; [|congruence].
    split; [apply upd_reg_ext; [exact Hr | congruence] | exact Hm].
  -
    intros a t1 t2 [Hr Hm]. cbn [rg mm fst snd].
    split; [|reflexivity].
    split; [apply upd_reg_ext; [exact Hr | reflexivity] | exact Hm].
  -
    intros t1 t2 [Hr Hm]. pose proof (Hr lr). cbn [fst snd].
    split; [congruence|]. split; [split; assumption | reflexivity].
  -
    exact I.
Qed.

Lemma prog_wf c : code_wf deq (prog c).
Proof.
  intros a i H. unfold prog in H.
  destruct (c a) as [j|]; [|discriminate].
  cbn in H. injection H as <-. apply den_wf.
Qed.

Lemma skipn_length_suffix {A} k (l : list A) :
  skipn k l = skipn (length l - length (skipn k l)) l.
Proof.
  rewrite length_skipn.
  destruct (Nat.le_gt_cases k (length l)) as [H|H].
  - replace (length l - (length l - k))%nat with k by lia. reflexivity.
  - rewrite (skipn_all2 l) by lia. rewrite (skipn_all2 l); [reflexivity | lia].
Qed.

Lemma run_until_suffix {Dt} (code : addr -> option (instr Dt)) inL cap x D :
  forall s s' D', snd (run_until code inL cap x s D) = Some (s', D') ->
    D' = skipn (length D - length D') D.
Proof.
  assert (H : forall s s' D', snd (run_until code inL cap x s D) = Some (s', D') ->
                exists k, D' = skipn k D).
  { induction D as [|d D IH]; intros s s' D' Hr; cbn [run_until] in Hr.
    - destruct (Z.eqb (pc s) x && negb (ms s)); [|discriminate].
      injection Hr as _ <-. exists O. reflexivity.
    - destruct (Z.eqb (pc s) x && negb (ms s)).
      + injection Hr as _ <-. exists O. reflexivity.
      + destruct (step code inL cap s d) as [[s1 o]|]; [|discriminate].
        destruct (run_until code inL cap x s1 D) as [o' r] eqn:E. cbn in Hr. subst r.
        destruct (IH s1 s' D' (f_equal snd E)) as [k ->]. exists (S k). reflexivity. }
  intros s s' D' Hr. destruct (H s s' D' Hr) as [k ->]. apply skipn_length_suffix.
Qed.

Section SIM.

Context {Dt : Type}.
Variables (code : addr -> option (instr Dt)) (inL : addr -> bool) (cap : nat) (x : addr).
Variable R : state Dt -> state Dt -> Prop.
Hypothesis R_pc : forall s1 s2, R s1 s2 -> pc s1 = pc s2 /\ ms s1 = ms s2.
Hypothesis R_step : forall s1 s2 d, R s1 s2 ->
  match step code inL cap s1 d, step code inL cap s2 d with
  | None, None => True
  | Some (s1', o1), Some (s2', o2) => o1 = o2 /\ R s1' s2'
  | _, _ => False
  end.

Lemma run_until_sim D : forall s1 s2, R s1 s2 ->
  fst (run_until code inL cap x s1 D) = fst (run_until code inL cap x s2 D) /\
  option_map snd (snd (run_until code inL cap x s1 D)) =
  option_map snd (snd (run_until code inL cap x s2 D)).
Proof.
  induction D as [|d D IH]; intros s1 s2 HR; cbn [run_until];
    destruct (R_pc s1 s2 HR) as [Hp Hm]; rewrite Hp, Hm;
    destruct (Z.eqb (pc s2) x && negb (ms s2)); try (split; reflexivity).
  pose proof (R_step s1 s2 d HR) as H.
  destruct (step code inL cap s1 d) as [[s1' o1]|], (step code inL cap s2 d) as [[s2' o2]|];
    try contradiction; [|split; reflexivity].
  destruct H as [<- HR'].
  destruct (IH s1' s2' HR') as [H1 H2].
  destruct (run_until code inL cap x s1' D) as [q1 r1],
           (run_until code inL cap x s2' D) as [q2 r2].
  cbn in H1, H2 |- *. subst q2. split; [reflexivity | exact H2].
Qed.

End SIM.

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
  intros; unfold upd_reg, upd_mem, sp, lr in *; cbn in *;
  repeat (match goal with
          | |- context [Nat.eqb ?a ?b] => destruct (Nat.eqb_spec a b); subst
          | |- context [Z.eqb ?a ?b] => destruct (Z.eqb_spec a b)
          end; cbn in *);
  first [ reflexivity | lia | exfalso; lia ].

Ltac seqv_solve :=
  unfold seqv, deq; cbn; repeat split; try reflexivity; pointwise.

Ltac tsplit :=
  repeat match goal with
  | t : addr |- context [Z.eqb ?t' ?b] =>
      lazymatch t' with t => destruct (Z.eqb_spec t b) as [->|?] end
  end.

Ltac ms_dead H :=
  match type of H with context [run_until ?c ?i ?k ?x ?s ?D] =>
    let N := fresh in
    assert (N : snd (run_until c i k x s D) = None) by (apply run_until_ms; reflexivity);
    destruct (run_until c i k x s D); cbn in N; subst; cbn in H; discriminate H
  end.
