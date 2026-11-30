(* A speculative machine over any type [Dt] of data, from Section 4.1 of
   the paper, with its exports and its real and ideal worlds from Section
   4.3. For Sections 4.4 and 4.5 it proves Theorem 1 as [exec_real_ideal],
   with [implements_of_parts], Corollary 1 as [sct_transfer] and Theorem 2
   as [real_sct_of_unwinding]. As data, JasminEmbed.v takes Jasmin's
   assembly state [asmmem], and Concrete.v a register file and a memory.

   Three conditions on an export enter Theorem 1: its structure [body_ok],
   SCT on its own [sct_isolated] and exit correctness [tseq]. U1 and U2
   are [unwind_step] and [unwind_box]. For embedding Jasmin, Machine.v
   also defines a state's committed path [crun] and its first committed
   arrival [arrival] at an exit, and proves in [tseq_arrival] that an
   export whose exit state is this arrival meets exit correctness.

   Machine.v generalizes the machine of BoundaryRSB.v to any type of data.
   Its calls and returns carry their own functions to save and load a
   return address, and it also has indirect jumps. Proofs follow those of
   BoundaryRSB.v and rely only on control structure. From Boundary.v,
   Machine.v takes [addr], [obs] and [directive]. It defines everything
   else and must be imported after Boundary.v. *)

From Stdlib Require Import List ZArith Bool Lia ConstructiveEpsilon.
From BoundarySCT Require Import Boundary.
Import ListNotations.
Open Scope Z_scope.

Section DEFS.

Variable Dt : Type.

(* Every function in an instruction is total. Hardware produces a result,
   also on a transient path, where an architectural semantics fails. *)
Inductive instr : Type :=
| Ibasic (u : Dt -> Dt) (lk : Dt -> list obs)
| Ibr (c : Dt -> bool) (t : addr)
| Ijmp (t : addr)
| Ijmpi (tg : Dt -> addr * list obs)
| Icall (save : addr -> Dt -> Dt * list obs) (t : addr)
| Iret (load : Dt -> addr * Dt * list obs)
| Ifence.

(* An RSB lists its top entry first. *)
Record state : Type := mkState {
  pc : addr;
  dat : Dt;
  ms : bool;
  rsb : list addr }.

End DEFS.

Arguments Ibasic {Dt} u lk.
Arguments Ibr {Dt} c t.
Arguments Ijmp {Dt} t.
Arguments Ijmpi {Dt} tg.
Arguments Icall {Dt} save t.
Arguments Iret {Dt} load.
Arguments Ifence {Dt}.
Arguments mkState {Dt} pc dat ms rsb.
Arguments pc {Dt} s.
Arguments dat {Dt} s.
Arguments ms {Dt} s.
Arguments rsb {Dt} s.

Definition call_target {Dt} (i : instr Dt) : option addr :=
  match i with
  | Icall _ t => Some t
  | _ => None
  end.

Section MACHINE.

Context {Dt : Type}.
Variable code : addr -> option (instr Dt).
Variable inL : addr -> bool.
Variable cap : nat.

(* Under [Dstep], a return in L takes the RSB's top entry if there is one.
   Every other return goes to its actual target under [Dstep] and to [a]
   under [Dret a], which covers straight-line speculation past a return.
   The BTB, never the RSB, predicts an indirect jump. *)
Definition step (s : state Dt) (d : directive) : option (state Dt * list obs) :=
  match code (pc s) with
  | None => None
  | Some i =>
    match i, d with
    | Ibasic u lk, Dstep =>
        Some (mkState (pc s + 1) (u (dat s)) (ms s) (rsb s), lk (dat s))
    | Ibr c t, Dstep =>
        let b := c (dat s) in
        Some (mkState (if b then t else pc s + 1) (dat s) (ms s) (rsb s), [Obr b])
    | Ibr c t, Dforce b' =>
        let b := c (dat s) in
        Some (mkState (if b' then t else pc s + 1) (dat s)
                (ms s || negb (Bool.eqb b b')) (rsb s), [Obr b])
    | Ijmp t, Dstep => Some (mkState t (dat s) (ms s) (rsb s), [])
    | Ijmpi tg, Dstep =>
        let (a, o) := tg (dat s) in
        Some (mkState a (dat s) (ms s) (rsb s), o ++ [Opc a])
    | Ijmpi tg, Dret t =>
        let (a, o) := tg (dat s) in
        Some (mkState t (dat s) (ms s || negb (Z.eqb t a)) (rsb s), o ++ [Opc t])
    | Icall save t, Dstep =>
        let (t', o) := save (pc s + 1) (dat s) in
        (* only calls from L to L push, and a full RSB drops its oldest entry *)
        let rsb' := if inL (pc s) && inL t then firstn cap ((pc s + 1) :: rsb s)
                    else rsb s in
        Some (mkState t t' (ms s) rsb', o)
    | Iret load, _ =>
        let '(actual, t', o) := load (dat s) in
        match (if inL (pc s) then rsb s else []), d with
        | r :: rest, Dstep =>
            Some (mkState r t' (ms s || negb (Z.eqb r actual)) rest, o ++ [Opc r])
        | [], Dstep =>
            Some (mkState actual t' (ms s) (rsb s), o ++ [Opc actual])
        | [], Dret a =>
            Some (mkState a t' (ms s || negb (Z.eqb a actual)) (rsb s), o ++ [Opc a])
        | _, _ => None
        end
    | Ifence, Dstep =>
        if ms s then None
        else Some (mkState (pc s + 1) (dat s) (ms s) (rsb s), [])
    | _, _ => None
    end
  end.

Fixpoint exec (s : state Dt) (D : list directive) : list obs :=
  match D with
  | [] => []
  | d :: D' =>
    match step s d with
    | None => []
    | Some (s', o) => o ++ exec s' D'
    end
  end.

Fixpoint run_until (x : addr) (s : state Dt) (D : list directive)
  : list obs * option (state Dt * list directive) :=
  if Z.eqb (pc s) x && negb (ms s) then ([], Some (s, D))
  else
    match D with
    | [] => ([], None)
    | d :: D' =>
      match step s d with
      | None => ([], None)
      | Some (s', o) =>
        let (o', r) := run_until x s' D' in (o ++ o', r)
      end
    end.

(* From [s], [crun] follows the committed path under [Dstep] for at most
   [n] steps. It gives [Some (Some s')] if this path arrives at [x] in a
   committed state [s']. It gives [Some None] if the path is stuck or
   reaches a misspeculating state first, and [None] if it has not settled
   after [n] steps. *)
Fixpoint crun (x : addr) (s : state Dt) (n : nat) : option (option (state Dt)) :=
  if Z.eqb (pc s) x && negb (ms s) then Some (Some s)
  else if ms s then Some None
  else
    match n with
    | O => None
    | S n' =>
      match step s Dstep with
      | None => Some None
      | Some (s', _) => crun x s' n'
      end
    end.

End MACHINE.

Lemma step_code_ext {Dt} (code1 code2 : addr -> option (instr Dt)) inL cap s d :
  code1 (pc s) = code2 (pc s) -> step code1 inL cap s d = step code2 inL cap s d.
Proof. intros E. unfold step. rewrite E. reflexivity. Qed.

Lemma exec_run_until {Dt} (code : addr -> option (instr Dt)) inL cap x s D :
  exec code inL cap s D =
  fst (run_until code inL cap x s D) ++
  match snd (run_until code inL cap x s D) with
  | Some (s', D') => exec code inL cap s' D'
  | None => []
  end.
Proof.
  revert s; induction D as [|d D IH]; intros s; simpl.
  - destruct (Z.eqb (pc s) x && negb (ms s)); reflexivity.
  - destruct (Z.eqb (pc s) x && negb (ms s)); [reflexivity|].
    destruct (step code inL cap s d) as [[s' o]|]; [|reflexivity].
    rewrite (IH s'). destruct (run_until code inL cap x s' D) as [o' r].
    apply app_assoc.
Qed.

Lemma run_until_code_ext {Dt} (code1 code2 : addr -> option (instr Dt)) inL cap x :
  (forall a, code1 a = code2 a) ->
  forall D s, run_until code1 inL cap x s D = run_until code2 inL cap x s D.
Proof.
  intros E. induction D as [|d D IH]; intros s; cbn [run_until]; [reflexivity|].
  rewrite (step_code_ext code1 code2 inL cap s d (E (pc s))).
  destruct (step code2 inL cap s d) as [[s' o]|]; [|reflexivity].
  rewrite IH. reflexivity.
Qed.

Lemma exec_code_ext {Dt} (code1 code2 : addr -> option (instr Dt)) inL cap :
  (forall a, code1 a = code2 a) ->
  forall D s, exec code1 inL cap s D = exec code2 inL cap s D.
Proof.
  intros E. induction D as [|d D IH]; intros s; [reflexivity|]. cbn [exec].
  rewrite (step_code_ext code1 code2 inL cap s d (E (pc s))).
  destruct (step code2 inL cap s d) as [[s' o]|]; [|reflexivity].
  rewrite IH. reflexivity.
Qed.

Lemma step_ms {Dt} (code : addr -> option (instr Dt)) inL cap s d s' o :
  step code inL cap s d = Some (s', o) -> ms s = true -> ms s' = true.
Proof.
  intros H Hms. unfold step in H.
  destruct (code (pc s)) as [i|]; [|discriminate].
  destruct i, d; cbv beta iota zeta in H; try discriminate;
    repeat match type of H with
           | context [match ?e with _ => _ end] => destruct e
           end;
    try discriminate; injection H as <- _; cbn; rewrite ?Hms; reflexivity.
Qed.

Lemma run_until_ms {Dt} (code : addr -> option (instr Dt)) inL cap x D : forall s,
  ms s = true -> snd (run_until code inL cap x s D) = None.
Proof.
  induction D as [|d D IH]; intros s Hms; cbn [run_until];
    rewrite Hms, andb_false_r; [reflexivity|].
  destruct (step code inL cap s d) as [[s' o]|] eqn:Hs; [|reflexivity].
  pose proof (IH s' (step_ms code inL cap s d s' o Hs Hms)) as H.
  destruct (run_until code inL cap x s' D) as [o' r]. exact H.
Qed.

(* JasminEmbed.v shows that [outcome] equals Jasmin's result where Jasmin's
   step succeeds. *)
Definition outcome {Dt} (i : instr Dt) (a : addr) (t : Dt) : addr * Dt :=
  match i with
  | Ibasic u _ => (a + 1, u t)
  | Ibr c tg => (if c t then tg else a + 1, t)
  | Ijmp tg => (tg, t)
  | Ijmpi tg => (fst (tg t), t)
  | Icall save tg => (tg, fst (save (a + 1) t))
  | Iret load => fst (load t)
  | Ifence => (a + 1, t)
  end.

Definition keeps_data {Dt} (i : instr Dt) : bool :=
  match i with
  | Ibr _ _ | Ijmp _ | Ijmpi _ | Ifence => true
  | Ibasic _ _ | Icall _ _ | Iret _ => false
  end.

Lemma keeps_data_outcome {Dt} (i : instr Dt) a t :
  keeps_data i = true -> snd (outcome i a t) = t.
Proof. destruct i; cbn; intros H; try discriminate; reflexivity. Qed.

Lemma orb_negb_false b c : b || negb c = false -> b = false /\ c = true.
Proof. destruct b, c; cbn; intros H; try discriminate; auto. Qed.

Lemma step_outcome {Dt} (code : addr -> option (instr Dt)) inL cap s d s' o i :
  code (pc s) = Some i -> step code inL cap s d = Some (s', o) -> ms s' = false ->
  (pc s', dat s') = outcome i (pc s) (dat s).
Proof.
  intros Hi. unfold step. rewrite Hi.
  destruct i, d; cbv beta iota zeta; cbn [outcome]; try discriminate.
  - intros H _; injection H as <- _; reflexivity.
  - intros H _; injection H as <- _; reflexivity.
  - intros H Hm; injection H as <- _; cbn in Hm |- *.
    apply orb_negb_false in Hm as [_ Hm]. apply Bool.eqb_prop in Hm. rewrite Hm. reflexivity.
  - intros H _; injection H as <- _; reflexivity.
  - destruct (tg (dat s)) as [ta to]. intros H _; injection H as <- _; reflexivity.
  - destruct (tg (dat s)) as [ta to]. intros H Hm; injection H as <- _; cbn in Hm |- *.
    apply orb_negb_false in Hm as [_ Hm]. apply Z.eqb_eq in Hm. subst. reflexivity.
  - destruct (save (pc s + 1) (dat s)) as [t' o']. intros H _; injection H as <- _; reflexivity.
  - destruct (load (dat s)) as [[act t'] o'].
    destruct (if inL (pc s) then rsb s else []) as [|r rest]; [intros H _ | intros H Hm];
      injection H as <- _; cbn in *; [reflexivity|].
    apply orb_negb_false in Hm as [_ Hm]. apply Z.eqb_eq in Hm. subst. reflexivity.
  - destruct (load (dat s)) as [[act t'] o'].
    destruct (if inL (pc s) then rsb s else []); discriminate.
  - destruct (load (dat s)) as [[act t'] o'].
    destruct (if inL (pc s) then rsb s else []); [|discriminate].
    intros H Hm; injection H as <- _; cbn in Hm |- *.
    apply orb_negb_false in Hm as [_ Hm]. apply Z.eqb_eq in Hm. subst. reflexivity.
  - destruct (ms s); [discriminate|]. intros H _; injection H as <- _; reflexivity.
Qed.

Lemma outcome_step {Dt} (code : addr -> option (instr Dt)) inL cap s i :
  code (pc s) = Some i -> ms s = false ->
  exists s' o, step code inL cap s Dstep = Some (s', o) /\
    dat s' = snd (outcome i (pc s) (dat s)) /\
    (ms s' = false -> pc s' = fst (outcome i (pc s) (dat s))).
Proof.
  intros Hi Hms. unfold step. rewrite Hi.
  destruct i; cbv beta iota zeta; cbn [outcome].
  - eexists _, _. split; [reflexivity|]. split; [reflexivity | intros _; reflexivity].
  - eexists _, _. split; [reflexivity|]. split; [reflexivity | intros _; reflexivity].
  - eexists _, _. split; [reflexivity|]. split; [reflexivity | intros _; reflexivity].
  - destruct (tg (dat s)) as [ta to].
    eexists _, _. split; [reflexivity|]. split; [reflexivity | intros _; reflexivity].
  - destruct (save (pc s + 1) (dat s)) as [t' o'].
    eexists _, _. split; [reflexivity|]. split; [reflexivity | intros _; reflexivity].
  - destruct (load (dat s)) as [[act t'] o'].
    destruct (if inL (pc s) then rsb s else []) as [|r rest];
      (eexists _, _; split; [reflexivity|]); cbn; (split; [reflexivity|]); [intros _; reflexivity|].
    intros Hm. apply orb_negb_false in Hm as [_ Hm]. apply Z.eqb_eq in Hm. exact Hm.
  - rewrite Hms. eexists _, _. split; [reflexivity|]. split; [reflexivity | intros _; reflexivity].
Qed.

(* Committed steps are deterministic. *)
Lemma committed_dstep {Dt} (code : addr -> option (instr Dt)) inL cap s d s1 o :
  step code inL cap s d = Some (s1, o) -> ms s1 = false ->
  exists o', step code inL cap s Dstep = Some (s1, o').
Proof.
  unfold step. destruct (code (pc s)) as [i|]; [|discriminate].
  destruct i, d; cbv beta iota zeta; try discriminate;
    repeat match goal with |- context [match ?e with pair _ _ => _ end] => destruct e end;
    try (intros H _; injection H as <- <-; eexists; reflexivity).
  -
    intros H Hm; injection H as <- <-; cbn in Hm.
    apply orb_negb_false in Hm as [Hm E]. apply Bool.eqb_prop in E. rewrite E, Hm, Bool.eqb_reflx.
    eexists. reflexivity.
  -
    intros H Hm; injection H as <- <-; cbn in Hm.
    apply orb_negb_false in Hm as [Hm E]. apply Z.eqb_eq in E. subst. rewrite Hm, Z.eqb_refl.
    eexists. reflexivity.
  -
    destruct (if inL (pc s) then rsb s else []); intros H _; injection H as <- <-;
      eexists; reflexivity.
  -
    destruct (if inL (pc s) then rsb s else []); discriminate.
  -
    destruct (if inL (pc s) then rsb s else []); [|discriminate].
    intros H Hm; injection H as <- <-; cbn in Hm.
    apply orb_negb_false in Hm as [Hm E]. apply Z.eqb_eq in E. subst. rewrite Hm, Z.eqb_refl.
    eexists. reflexivity.
  -
    intros H _; eexists; exact H.
Qed.

Section CRUN.

Context {Dt : Type}.
Variable code : addr -> option (instr Dt).
Variable inL : addr -> bool.
Variable cap : nat.
Variable x : addr.

Lemma crun_eq s n :
  crun code inL cap x s n =
  if Z.eqb (pc s) x && negb (ms s) then Some (Some s)
  else if ms s then Some None
  else
    match n with
    | O => None
    | S n' =>
      match step code inL cap s Dstep with
      | None => Some None
      | Some (s', _) => crun code inL cap x s' n'
      end
    end.
Proof. destruct n; reflexivity. Qed.

Lemma crun_ms s n : ms s = true -> crun code inL cap x s n = Some None.
Proof. intros H. rewrite crun_eq, H, andb_false_r. reflexivity. Qed.

Lemma crun_step s n s1 o :
  pc s <> x -> ms s = false -> step code inL cap s Dstep = Some (s1, o) ->
  crun code inL cap x s (S n) = crun code inL cap x s1 n.
Proof.
  intros Hx Hm Hs. rewrite crun_eq, Hm, Hs.
  replace (Z.eqb (pc s) x) with false by (symmetry; apply Z.eqb_neq; exact Hx).
  reflexivity.
Qed.

Lemma crun_S n : forall s r, crun code inL cap x s n = Some r -> crun code inL cap x s (S n) = Some r.
Proof.
  induction n as [|n IH]; intros s r H; rewrite crun_eq in H |- *;
    destruct (Z.eqb (pc s) x && negb (ms s)); [exact H | | exact H |];
    destruct (ms s); try exact H.
  - discriminate.
  - destruct (step code inL cap s Dstep) as [[s' o]|]; [apply IH; exact H | exact H].
Qed.

Lemma crun_mono n m s r :
  (n <= m)%nat -> crun code inL cap x s n = Some r -> crun code inL cap x s m = Some r.
Proof.
  intros Hle. induction Hle as [|m _ IH]; intros H; [exact H|].
  apply crun_S. exact (IH H).
Qed.

Lemma crun_det n m s r1 r2 :
  crun code inL cap x s n = Some r1 -> crun code inL cap x s m = Some r2 -> r1 = r2.
Proof.
  intros H1 H2.
  pose proof (crun_mono n (Nat.max n m) s r1 ltac:(lia) H1) as E1.
  pose proof (crun_mono m (Nat.max n m) s r2 ltac:(lia) H2) as E2.
  rewrite E1 in E2. injection E2 as E. exact E.
Qed.

Lemma crun_arrived n s s' :
  crun code inL cap x s n = Some (Some s') -> pc s' = x /\ ms s' = false.
Proof.
  revert s; induction n as [|n IH]; intros s H; rewrite crun_eq in H;
    destruct (Z.eqb (pc s) x && negb (ms s)) eqn:E.
  1,3: injection H as <-; apply andb_prop in E as [E1 E2];
       split; [apply Z.eqb_eq; exact E1 | apply negb_true_iff; exact E2].
  all: destruct (ms s); try discriminate.
  destruct (step code inL cap s Dstep) as [[s1 o]|]; [exact (IH s1 H) | discriminate].
Qed.

Lemma run_until_crun D : forall s s' D',
  snd (run_until code inL cap x s D) = Some (s', D') ->
  exists n, crun code inL cap x s n = Some (Some s').
Proof.
  induction D as [|d D IH]; intros s s' D' H; cbn [run_until] in H;
    destruct (Z.eqb (pc s) x && negb (ms s)) eqn:Hstop.
  1,3: injection H as <- _; exists O; rewrite crun_eq, Hstop; reflexivity.
  - discriminate.
  - destruct (step code inL cap s d) as [[s1 o]|] eqn:Hs; [|discriminate].
    destruct (run_until code inL cap x s1 D) as [o' r] eqn:E. cbn in H. subst r.
    destruct (ms s1) eqn:Hm1.
    { pose proof (run_until_ms code inL cap x D s1 Hm1) as N. rewrite E in N. discriminate. }
    destruct (ms s) eqn:Hm.
    { rewrite (step_ms code inL cap s d s1 o Hs Hm) in Hm1. discriminate. }
    destruct (committed_dstep code inL cap s d s1 o Hs Hm1) as [o2 Hd].
    destruct (IH s1 s' D' (f_equal snd E)) as [n Hn].
    exists (S n). rewrite crun_eq, Hm, Hstop, Hd. exact Hn.
Qed.

End CRUN.

Lemma crun_code_ext {Dt} (code1 code2 : addr -> option (instr Dt)) inL cap x :
  (forall a, code1 a = code2 a) ->
  forall n s, crun code1 inL cap x s n = crun code2 inL cap x s n.
Proof.
  intros E. induction n as [|n IH]; intros s; rewrite !crun_eq; [reflexivity|].
  rewrite (step_code_ext code1 code2 inL cap s Dstep (E (pc s))).
  destruct (step code2 inL cap s Dstep) as [[s' o]|]; [rewrite IH|]; reflexivity.
Qed.

Lemma dstep_ms_iret {Dt} (code : addr -> option (instr Dt)) inL cap s s' o :
  ms s = false -> step code inL cap s Dstep = Some (s', o) -> ms s' = true ->
  exists load r rest, code (pc s) = Some (Iret load) /\ inL (pc s) = true /\
    rsb s = r :: rest /\ r <> fst (fst (load (dat s))).
Proof.
  intros Hm. unfold step. destruct (code (pc s)) as [i|] eqn:Hi; [|discriminate].
  destruct i; cbv beta iota zeta.
  1-3: intros H Hm'; injection H as <- _; cbn in Hm'; congruence.
  - destruct (tg (dat s)); intros H Hm'; injection H as <- _; cbn in Hm'; congruence.
  - destruct (save (pc s + 1) (dat s)); intros H Hm'; injection H as <- _; cbn in Hm'; congruence.
  - destruct (load (dat s)) as [[act t'] o'] eqn:Hl.
    destruct (inL (pc s)) eqn:HL; [|intros H Hm'; injection H as <- _; cbn in Hm'; congruence].
    destruct (rsb s) as [|r rest] eqn:Hr; intros H Hm'; injection H as <- _; cbn in Hm'.
    + congruence.
    + rewrite Hm in Hm'. cbn in Hm'.
      exists load, r, rest. rewrite Hl. cbn.
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      intros E. rewrite E, Z.eqb_refl in Hm'. discriminate.
  - destruct (ms s); [discriminate|].
    intros H Hm'; injection H as <- _; cbn in Hm'; discriminate.
Qed.

(* Arrival of a committed path at [xe] is undecidable. Without an axiom,
   Rocq's logic cannot define "the arrival if there is one" as a total
   function. Instead, [arrival] finds its fuel by a search that needs no
   axiom, ConstructiveEpsilon. This search relies on [settles], which
   says that the path settles from every state where [good] holds. *)
Section ARRIVAL.

Context {Dt : Type}.
Variable code : addr -> option (instr Dt).
Variable inL : addr -> bool.
Variable cap : nat.
Variable xe : addr.
Variable good : state Dt -> bool.
Hypothesis settles : forall s, good s = true -> exists n, crun code inL cap xe s n <> None.

Definition settled (s : state Dt) (n : nat) : bool :=
  negb (good s) || match crun code inL cap xe s n with Some _ => true | None => false end.

Lemma settled_ex s : exists n, settled s n = true.
Proof.
  unfold settled. destruct (good s) eqn:Hg.
  - destruct (settles s Hg) as [n Hn]. exists n.
    destruct (crun code inL cap xe s n); [reflexivity | congruence].
  - exists O. reflexivity.
Qed.

Definition arrival_fuel (s : state Dt) : nat :=
  proj1_sig (constructive_indefinite_ground_description_nat
               (fun n => settled s n = true) (fun n => Bool.bool_dec (settled s n) true)
               (settled_ex s)).

(* If the path is stuck or misspeculates before it arrives, [arrival s] is
   a default state at [xe]. *)
Definition arrival (s : state Dt) : state Dt :=
  match crun code inL cap xe s (arrival_fuel s) with
  | Some (Some s') => s'
  | _ => mkState xe (dat s) false []
  end.

Lemma arrival_fuel_settled s :
  good s = true -> exists r, crun code inL cap xe s (arrival_fuel s) = Some r.
Proof.
  intros Hg.
  assert (H : settled s (arrival_fuel s) = true)
    by (unfold arrival_fuel;
        exact (proj2_sig (constructive_indefinite_ground_description_nat
                 (fun n => settled s n = true) (fun n => Bool.bool_dec (settled s n) true)
                 (settled_ex s)))).
  unfold settled in H. rewrite Hg in H. cbn in H.
  destruct (crun code inL cap xe s (arrival_fuel s)) as [r|]; [exists r; reflexivity | discriminate].
Qed.

Theorem arrival_crun s n s' :
  good s = true -> crun code inL cap xe s n = Some (Some s') -> arrival s = s'.
Proof.
  intros Hg Hn. destruct (arrival_fuel_settled s Hg) as [r Hr].
  unfold arrival. rewrite Hr.
  rewrite (crun_det code inL cap xe (arrival_fuel s) n s r (Some s') Hr Hn). reflexivity.
Qed.

Theorem arrival_run s D s' D' :
  good s = true -> snd (run_until code inL cap xe s D) = Some (s', D') -> arrival s = s'.
Proof.
  intros Hg H. destruct (run_until_crun code inL cap xe D s s' D' H) as [n Hn].
  exact (arrival_crun s n s' Hg Hn).
Qed.

End ARRIVAL.

(* [deq] is pointwise equality of register and memory functions in
   Concrete.v, and Leibniz equality of [asmmem] in JasminEmbed.v. *)
Section WF.

Context {Dt : Type}.
Variable deq : Dt -> Dt -> Prop.

Definition instr_wf (i : instr Dt) : Prop :=
  match i with
  | Ibasic u lk => forall t1 t2, deq t1 t2 -> deq (u t1) (u t2) /\ lk t1 = lk t2
  | Ibr c _ => forall t1 t2, deq t1 t2 -> c t1 = c t2
  | Ijmpi tg => forall t1 t2, deq t1 t2 -> tg t1 = tg t2
  | Icall save _ =>
      forall a t1 t2, deq t1 t2 ->
        deq (fst (save a t1)) (fst (save a t2)) /\ snd (save a t1) = snd (save a t2)
  | Iret load =>
      forall t1 t2, deq t1 t2 ->
        fst (fst (load t1)) = fst (fst (load t2)) /\
        deq (snd (fst (load t1))) (snd (fst (load t2))) /\ snd (load t1) = snd (load t2)
  | Ijmp _ | Ifence => True
  end.

Definition code_wf (code : addr -> option (instr Dt)) : Prop :=
  forall a i, code a = Some i -> instr_wf i.

Definition seqv (s1 s2 : state Dt) : Prop :=
  pc s1 = pc s2 /\ deq (dat s1) (dat s2) /\ ms s1 = ms s2 /\ rsb s1 = rsb s2.

Lemma seqv_refl : (forall t, deq t t) -> forall s, seqv s s.
Proof. intros Hr s. repeat split; auto. Qed.

Definition step_rel (r1 r2 : option (state Dt * list obs)) : Prop :=
  match r1, r2 with
  | None, None => True
  | Some (s1, o1), Some (s2, o2) => seqv s1 s2 /\ o1 = o2
  | _, _ => False
  end.

Definition run_rel (r1 r2 : list obs * option (state Dt * list directive)) : Prop :=
  fst r1 = fst r2 /\
  match snd r1, snd r2 with
  | None, None => True
  | Some (s1, D1), Some (s2, D2) => seqv s1 s2 /\ D1 = D2
  | _, _ => False
  end.

Ltac seqv_tac :=
  unfold step_rel, seqv; cbn [pc dat ms rsb];
  split; [repeat split; first [reflexivity | assumption] | reflexivity].

Lemma step_seq code inL cap s1 s2 d :
  code_wf code -> seqv s1 s2 ->
  step_rel (step code inL cap s1 d) (step code inL cap s2 d).
Proof.
  destruct s1 as [p t1 b l], s2 as [p2 t2 b2 l2].
  intros Hwf (Hp & Hd & Hb & Hl); cbn in Hp, Hd, Hb, Hl; subst p2 b2 l2.
  unfold step; cbn [pc dat ms rsb].
  destruct (code p) as [i|] eqn:Hi; [|exact I].
  pose proof (Hwf p i Hi) as Hw. clear Hi Hwf.
  destruct i; cbn in Hw.
  -
    destruct (Hw t1 t2 Hd) as [Hu Hlk].
    destruct d; try exact I. rewrite Hlk. seqv_tac.
  -
    rewrite (Hw t1 t2 Hd). destruct d; try exact I; seqv_tac.
  -
    destruct d; try exact I. seqv_tac.
  -
    rewrite (Hw t1 t2 Hd).
    destruct d; try exact I; destruct (tg t2) as [ta to]; seqv_tac.
  -
    destruct d; try exact I.
    destruct (Hw (p + 1) t1 t2 Hd) as [Ha Ho].
    destruct (save (p + 1) t1) as [a1 o1], (save (p + 1) t2) as [a2 o2].
    cbn in Ha, Ho. subst o2. seqv_tac.
  -
    destruct (Hw t1 t2 Hd) as (Hr & Ha & Ho).
    destruct (load t1) as [[r1 a1] o1], (load t2) as [[r2 a2] o2].
    cbn in Hr, Ha, Ho. subst r2 o2.
    destruct (if inL p then l else []) as [|r rest], d; try exact I; seqv_tac.
  -
    destruct d; try exact I. destruct b; [exact I|]. seqv_tac.
Qed.

Lemma exec_seq code inL cap D : forall s1 s2,
  code_wf code -> seqv s1 s2 -> exec code inL cap s1 D = exec code inL cap s2 D.
Proof.
  induction D as [|d D IH]; intros s1 s2 Hwf H; [reflexivity|]. cbn [exec].
  pose proof (step_seq code inL cap s1 s2 d Hwf H) as Hs.
  destruct (step code inL cap s1 d) as [[s1' o1]|],
           (step code inL cap s2 d) as [[s2' o2]|];
    cbn in Hs; try contradiction; [|reflexivity].
  destruct Hs as [Hs ->]. f_equal. exact (IH _ _ Hwf Hs).
Qed.

Lemma run_until_seq code inL cap x D : forall s1 s2,
  code_wf code -> seqv s1 s2 ->
  run_rel (run_until code inL cap x s1 D) (run_until code inL cap x s2 D).
Proof.
  induction D as [|d D IH]; intros s1 s2 Hwf H; cbn [run_until];
    pose proof H as (Hp & _ & Hb & _); rewrite Hp, Hb;
    (destruct (Z.eqb (pc s2) x && negb (ms s2)); [split; [reflexivity | cbn; auto]|]).
  - split; reflexivity.
  - pose proof (step_seq code inL cap s1 s2 d Hwf H) as Hs.
    destruct (step code inL cap s1 d) as [[s1' o1]|],
             (step code inL cap s2 d) as [[s2' o2]|];
      cbn in Hs; try contradiction; [|split; reflexivity].
    destruct Hs as [Hs ->].
    specialize (IH _ _ Hwf Hs).
    destruct (run_until code inL cap x s1' D) as [q1 r1'],
             (run_until code inL cap x s2' D) as [q2 r2'].
    destruct IH as [Hq Hr']; cbn in Hq, Hr' |- *. subst q2.
    split; [reflexivity | exact Hr'].
Qed.

End WF.

(* As in Boundary.v, over [state Dt]. For Jasmin, [x_pub] reads words as
   their unsigned value. *)
Record export (Dt : Type) : Type := mkExport {
  x_entry : addr;
  x_exit : addr;                         (* address of its only return *)
  x_body : addr -> bool;
  x_pre : state Dt -> bool;
  x_pub : state Dt -> list Z;
  x_leak : list Z -> list directive -> list obs;
  x_len : list Z -> list directive -> nat;
  x_ok : list Z -> list directive -> bool;
  x_post : state Dt -> state Dt }.

Arguments mkExport {Dt}.
Arguments x_entry {Dt} e.
Arguments x_exit {Dt} e.
Arguments x_body {Dt} e.
Arguments x_pre {Dt} e.
Arguments x_pub {Dt} e.
Arguments x_leak {Dt} e.
Arguments x_len {Dt} e.
Arguments x_ok {Dt} e.
Arguments x_post {Dt} e.

Definition x_proper {Dt} (deq : Dt -> Dt -> Prop) (x : export Dt) : Prop :=
  forall s1 s2, seqv deq s1 s2 ->
    x_pre x s1 = x_pre x s2 /\ x_pub x s1 = x_pub x s2 /\
    seqv deq (x_post x s1) (x_post x s2).

Definition exit_seq {Dt} (x : export Dt) (tl : addr -> bool) (a : addr) : bool :=
  tl a || Z.eqb a (x_exit x).

Lemma exit_in_seq {Dt} (x : export Dt) tl : exit_seq x tl (x_exit x) = true.
Proof. unfold exit_seq. rewrite Z.eqb_refl, orb_true_r. reflexivity. Qed.

Definition is_ret {Dt} (oi : option (instr Dt)) : Prop :=
  match oi with
  | Some (Iret _) => True
  | _ => False
  end.

Lemma find_ext_in {A} (f g : A -> bool) l :
  (forall a, In a l -> f a = g a) -> find f l = find g l.
Proof.
  induction l as [|a l IH]; intros H; [reflexivity|]. cbn.
  rewrite (H a (or_introl eq_refl)).
  destruct (g a); [reflexivity|]. apply IH. intros b Hb. apply H. right. exact Hb.
Qed.

Lemma In_firstn {A} n (l : list A) a : In a (firstn n l) -> In a l.
Proof.
  intros H. rewrite <- (firstn_skipn n l). apply in_or_app. left. exact H.
Qed.

Section WORLDS.

Context {Dt : Type}.
Variable deq : Dt -> Dt -> Prop.
Variable C : addr -> option (instr Dt).       (* the context, any code *)
Variable Lcode : addr -> option (instr Dt).
Variable inL : addr -> bool.
Variable cap : nat.
Variable exports : list (export Dt).

Definition link (a : addr) : option (instr Dt) := if inL a then Lcode a else C a.

(* L in isolation. No code lies outside L, so leaving L is stuck. *)
Definition isolated (a : addr) : option (instr Dt) := if inL a then Lcode a else None.

Lemma link_wf : code_wf deq C -> code_wf deq Lcode -> code_wf deq link.
Proof.
  intros HC HL a i. unfold link. destruct (inL a); [apply HL | apply HC].
Qed.

(* Any committed transfer from the context to the entry is boxed, not only
   a call. A tail call from a wrapper, a jump through a linkage stub and a
   call through a pointer are such transfers. *)
Definition boxed (s s' : state Dt) : option (export Dt) :=
  if inL (pc s) || ms s' then None
  else match rsb s' with
       | [] => find (fun x => Z.eqb (x_entry x) (pc s') && x_pre x s') exports
       | _ :: _ => None
       end.

Lemma boxed_in s s' x : boxed s s' = Some x -> In x exports.
Proof.
  unfold boxed. destruct (inL (pc s) || ms s'); [discriminate|].
  destruct (rsb s'); [|discriminate].
  intros H. exact (proj1 (find_some _ _ H)).
Qed.

Lemma boxed_entry s s' x :
  boxed s s' = Some x ->
  inL (pc s) = false /\ pc s' = x_entry x /\ ms s' = false /\ rsb s' = [] /\
  x_pre x s' = true.
Proof.
  unfold boxed. destruct (inL (pc s)); [discriminate|]. cbn [orb].
  destruct (ms s'); [discriminate|].
  destruct (rsb s'); [|discriminate].
  intros H. apply find_some in H as [_ H].
  apply andb_prop in H as [Ht Hpre]. apply Z.eqb_eq in Ht. auto.
Qed.

Lemma boxed_outcome s d s' o x :
  step link inL cap s d = Some (s', o) -> boxed s s' = Some x ->
  ms s = false /\
  exists i, C (pc s) = Some i /\ outcome i (pc s) (dat s) = (x_entry x, dat s').
Proof.
  intros Hstep Hbox.
  destruct (boxed_entry s s' x Hbox) as (HL & Hpc' & Hms' & _).
  split.
  - destruct (ms s) eqn:Hms; [|reflexivity].
    rewrite (step_ms link inL cap s d s' o Hstep Hms) in Hms'. discriminate.
  - assert (Hli : link (pc s) = C (pc s)) by (unfold link; rewrite HL; reflexivity).
    destruct (C (pc s)) as [i|] eqn:Hi.
    + exists i. split; [reflexivity|]. rewrite <- Hpc'. symmetry.
      exact (step_outcome link inL cap s d s' o i Hli Hstep Hms').
    + unfold step in Hstep. rewrite Hli in Hstep. discriminate.
Qed.

Lemma boxed_intro s s' x rest :
  exports = x :: rest ->
  inL (pc s) = false -> ms s' = false -> rsb s' = [] ->
  pc s' = x_entry x -> x_pre x s' = true -> boxed s s' = Some x.
Proof.
  intros E HL Hms Hrsb Hpc Hpre. unfold boxed.
  rewrite HL, Hms, Hrsb, E. cbn [orb find]. rewrite Hpc, Z.eqb_refl, Hpre. reflexivity.
Qed.

(* Ideal world, Section 4.3 of the paper. [fuel] bounds the recursion, by
   [exec_ideal_fuel]. *)
Fixpoint exec_ideal (fuel : nat) (s : state Dt) (D : list directive) : list obs :=
  match fuel with
  | O => []
  | S fuel' =>
    match D with
    | [] => []
    | d :: D' =>
      match step link inL cap s d with
      | None => []
      | Some (s', o) =>
        match boxed s s' with
        | Some x =>
            let p := x_pub x s' in
            o ++ x_leak x p D' ++
            (if x_ok x p D'
             then exec_ideal fuel' (x_post x s') (skipn (x_len x p D') D')
             else [])
        | None => o ++ exec_ideal fuel' s' D'
        end
      end
    end
  end.

Definition exec_real (s : state Dt) (D : list directive) : list obs :=
  exec link inL cap s D.

(* Theorem 1 needs this of every export. *)
Definition implements (x : export Dt) : Prop :=
  forall s D,
    pc s = x_entry x -> ms s = false -> rsb s = [] -> x_pre x s = true ->
    fst (run_until link inL cap (x_exit x) s D) = x_leak x (x_pub x s) D /\
    match snd (run_until link inL cap (x_exit x) s D) with
    | Some (s', D') =>
        x_ok x (x_pub x s) D = true /\ D' = skipn (x_len x (x_pub x s) D) D /\
        seqv deq s' (x_post x s)
    | None => x_ok x (x_pub x s) D = false
    end.

(* Structure, Section 4.4 of the paper. The tail [tl] is straight-line code
   between a fence and the exit, where ARMv8-A reloads the link register. *)
Definition body_shape (x : export Dt) (fn : addr -> nat) (ht : nat -> nat)
    (tl : addr -> bool) : Prop :=
  let B := x_body x in
  let X := exit_seq x tl in
  (B (x_entry x) = true /\ fn (x_entry x) = 0%nat /\ (ht 0%nat <= cap)%nat) /\
  (B (x_exit x) = true /\ is_ret (Lcode (x_exit x)) /\ fn (x_exit x) = 0%nat) /\
  (forall a, B a = true -> inL a = true) /\
  (forall a i, B a = true -> Lcode a = Some i -> a <> x_exit x ->
     if tl a then
       match i with
       | Ibasic _ _ => B (a + 1) = true /\ fn (a + 1) = fn a /\ X (a + 1) = true
       | _ => False
       end
     else
       match i with
       | Ibasic _ _ => B (a + 1) = true /\ fn (a + 1) = fn a /\ X (a + 1) = false
       | Ifence => B (a + 1) = true /\ fn (a + 1) = fn a
       | Ibr _ t =>
           B t = true /\ fn t = fn a /\ X t = false /\
           B (a + 1) = true /\ fn (a + 1) = fn a /\ X (a + 1) = false
       | Ijmp t => B t = true /\ fn t = fn a /\ X t = false
       | Icall _ t =>
           B t = true /\ fn t <> 0%nat /\ (ht (fn t) < ht (fn a))%nat /\ X t = false /\
           B (a + 1) = true /\ fn (a + 1) = fn a /\ X (a + 1) = false
       | Iret _ => fn a <> 0%nat
       | Ijmpi _ => False
       end).

Definition body_ok (x : export Dt) : Prop :=
  exists (fn : addr -> nat) (ht : nat -> nat) (tl : addr -> bool), body_shape x fn ht tl.

Definition sct_isolated (x : export Dt) : Prop :=
  forall s D,
    pc s = x_entry x -> ms s = false -> rsb s = [] -> x_pre x s = true ->
    fst (run_until isolated inL cap (x_exit x) s D) = x_leak x (x_pub x s) D /\
    match snd (run_until isolated inL cap (x_exit x) s D) with
    | Some (_, D') => x_ok x (x_pub x s) D = true /\ D' = skipn (x_len x (x_pub x s) D) D
    | None => x_ok x (x_pub x s) D = false
    end.

Definition tseq (x : export Dt) : Prop :=
  forall s D s' D',
    pc s = x_entry x -> ms s = false -> rsb s = [] -> x_pre x s = true ->
    snd (run_until isolated inL cap (x_exit x) s D) = Some (s', D') ->
    seqv deq s' (x_post x s).

Theorem tseq_arrival x good
    (settles : forall s, good s = true -> exists n, crun isolated inL cap (x_exit x) s n <> None) :
  (forall t, deq t t) ->
  (forall s, pc s = x_entry x -> ms s = false -> rsb s = [] -> x_pre x s = true -> good s = true) ->
  (forall s, good s = true -> x_post x s = arrival isolated inL cap (x_exit x) good settles s) ->
  tseq x.
Proof.
  intros Hrefl Hgood Hpost s D s' D' Hpc Hms Hrsb Hpre Hrun.
  pose proof (Hgood s Hpc Hms Hrsb Hpre) as Hg.
  rewrite (Hpost s Hg), (arrival_run isolated inL cap (x_exit x) good settles s D s' D' Hg Hrun).
  apply seqv_refl. exact Hrefl.
Qed.

Section INVARIANT.

Variable x : export Dt.
Variable fn : addr -> nat.
Variable ht : nat -> nat.
Variable tl : addr -> bool.

Local Notation X := (exit_seq x tl).

(* [rs] holds return sites of pending internal calls. Each entry lies in
   the body and outside the exit sequence. Exactly its bottom entry
   returns to function 0. For each entry, the height of its function plus
   the number of entries below it is at most function 0's height. *)
Fixpoint pending (rs : list addr) : Prop :=
  match rs with
  | [] => True
  | r :: rest =>
      x_body x r = true /\ X r = false /\ (rest = [] <-> fn r = 0%nat) /\
      (length rest + ht (fn r) <= ht 0%nat)%nat /\ pending rest
  end.

(* [inv] is the invariant behind Theorem 1. It holds along every path of
   L in isolation from a committed entry, misspeculating or not. A state
   satisfies it under four conditions. Its pc is in the body. Its RSB
   satisfies [pending] and is empty exactly in function 0. The length of
   its RSB plus the height of its function is at most function 0's
   height. It is committed if it is in the exit sequence. *)
Definition inv (s : state Dt) : Prop :=
  x_body x (pc s) = true /\ pending (rsb s) /\
  (rsb s = [] <-> fn (pc s) = 0%nat) /\
  (length (rsb s) + ht (fn (pc s)) <= ht 0%nat)%nat /\
  (X (pc s) = true -> ms s = false).

Lemma inv_entry s :
  body_shape x fn ht tl -> pc s = x_entry x -> ms s = false -> rsb s = [] -> inv s.
Proof.
  intros ((HB & Hf & _) & _) Hpc Hms Hrsb. unfold inv.
  rewrite Hpc, Hrsb, Hf, Hms. repeat split; auto; cbn; lia.
Qed.

Lemma inv_intro p t b l :
  x_body x p = true -> pending l -> (l = [] <-> fn p = 0%nat) ->
  (length l + ht (fn p) <= ht 0%nat)%nat -> (X p = true -> b = false) ->
  inv (mkState p t b l).
Proof. intros. unfold inv; cbn. tauto. Qed.

Lemma inv_step s d s' o :
  body_shape x fn ht tl -> inv s -> pc s <> x_exit x ->
  step isolated inL cap s d = Some (s', o) -> inv s'.
Proof.
  intros ((_ & _ & Hcap) & (_ & _ & Hfex) & HinL & Hbody)
         (HB & Hpend & Hiff & Hlen & HX) Hne.
  unfold step, isolated. rewrite (HinL _ HB).
  destruct (Lcode (pc s)) as [i|] eqn:Hi; [|discriminate].
  specialize (Hbody _ _ HB Hi Hne).
  destruct (tl (pc s)) eqn:Htl.
  -
    destruct i; try (exfalso; exact Hbody).
    destruct d; cbv beta iota zeta; try discriminate.
    destruct Hbody as (HB' & Hf' & _). intros H; injection H as <- _.
    apply inv_intro; [exact HB' | exact Hpend | rewrite Hf'; exact Hiff
                      | rewrite Hf'; exact Hlen |].
    intros _. apply HX. unfold exit_seq. rewrite Htl. reflexivity.
  - destruct i; try (exfalso; exact Hbody); destruct d; cbv beta iota zeta;
      try discriminate.
    +
        destruct Hbody as (HB' & Hf' & Hx). intros H; injection H as <- _.
      apply inv_intro; [exact HB' | exact Hpend | rewrite Hf'; exact Hiff
                        | rewrite Hf'; exact Hlen | intros E; congruence].
    +
      generalize (c (dat s)) as b; intros b.
      destruct Hbody as (HBt & Hft & Htx & HB' & Hf' & Hx'). intros H; injection H as <- _.
      destruct b; apply inv_intro; try assumption;
        try rewrite Hft; try rewrite Hf'; try assumption; intros E; congruence.
    +
      generalize (c (dat s)) as b'; intros b'.
      destruct Hbody as (HBt & Hft & Htx & HB' & Hf' & Hx'). intros H; injection H as <- _.
      destruct b; apply inv_intro; try assumption;
        try rewrite Hft; try rewrite Hf'; try assumption; intros E; congruence.
    +
      destruct Hbody as (HBt & Hft & Htx). intros H; injection H as <- _.
      apply inv_intro; try assumption; try rewrite Hft; try assumption.
      intros E; congruence.
    +
      destruct (save (pc s + 1) (dat s)) as [t' o'].
      destruct Hbody as (HBt & Hft & Hht & HXt & HB' & Hf' & HX').
      rewrite (HinL _ HBt). cbn [andb].
      rewrite firstn_all2 by (cbn; unfold addr in *; lia).
      intros H; injection H as <- _.
      apply inv_intro; [exact HBt | | | cbn; unfold addr in *; lia | intros E; congruence].
      * cbn. rewrite Hf'. tauto.
      * split; [discriminate | contradiction].
    +
      destruct (load (dat s)) as [[act t'] o'].
      destruct (rsb s) as [|r rest] eqn:Hr.
      * exfalso. apply Hbody, Hiff. reflexivity.
      * destruct Hpend as (HBr & Hrx & Hrest & Hlr & Hpr).
        intros H; injection H as <- _.
        apply inv_intro; try assumption. intros E; congruence.
    +
      destruct (load (dat s)) as [[act t'] o'].
      destruct (rsb s); discriminate.
    +
      destruct (load (dat s)) as [[act t'] o'].
      destruct (rsb s) as [|r rest] eqn:Hr; [|discriminate].
      exfalso. apply Hbody, Hiff. reflexivity.
    +
      destruct Hbody as (HB' & Hf').
      destruct (ms s) eqn:Hms; [discriminate|]. intros H; injection H as <- _.
      apply inv_intro; [exact HB' | exact Hpend | rewrite Hf'; exact Hiff
                        | rewrite Hf'; exact Hlen | intros _; reflexivity].
Qed.

Lemma push_no_truncate s i t :
  body_shape x fn ht tl -> inv s -> pc s <> x_exit x -> Lcode (pc s) = Some i ->
  call_target i = Some t -> (length (rsb s) < cap)%nat.
Proof.
  intros ((_ & _ & Hcap) & _ & _ & Hbody) (HB & _ & _ & Hlen & _) Hne Hi Ht.
  specialize (Hbody _ _ HB Hi Hne).
  destruct (tl (pc s)); destruct i; cbn in Ht; try discriminate;
    try (exfalso; exact Hbody);
    destruct Hbody as (_ & _ & Hht & _); lia.
Qed.

Lemma ret_rsb_nonempty s :
  body_shape x fn ht tl -> inv s -> pc s <> x_exit x ->
  is_ret (Lcode (pc s)) -> rsb s <> [].
Proof.
  intros (_ & _ & _ & Hbody) (HB & _ & Hiff & _) Hne Hr E.
  destruct (Lcode (pc s)) as [i|] eqn:Hi; [|contradiction].
  specialize (Hbody _ _ HB Hi Hne).
  destruct (tl (pc s)); destruct i; cbn in Hr; try contradiction;
    exact (Hbody (proj1 Hiff E)).
Qed.

Lemma predicted_ret_in_body s r rest :
  inv s -> rsb s = r :: rest -> x_body x r = true /\ X r = false.
Proof. intros (_ & Hp & _) E. rewrite E in Hp. destruct Hp as (? & ? & _). auto. Qed.

Lemma run_until_inv s D s' D' :
  body_shape x fn ht tl -> inv s ->
  snd (run_until isolated inL cap (x_exit x) s D) = Some (s', D') ->
  inv s' /\ pc s' = x_exit x /\ ms s' = false.
Proof.
  intros Hok. revert s; induction D as [|d D IH]; intros s Hinv Hrun;
    cbn [run_until] in Hrun.
  - destruct (Z.eqb (pc s) (x_exit x) && negb (ms s)) eqn:Hstop; [|discriminate].
    injection Hrun as <- _. apply andb_prop in Hstop as [E Hm].
    apply Z.eqb_eq in E. apply negb_true_iff in Hm. auto.
  - destruct (Z.eqb (pc s) (x_exit x) && negb (ms s)) eqn:Hstop.
    + injection Hrun as <- _. apply andb_prop in Hstop as [E Hm].
      apply Z.eqb_eq in E. apply negb_true_iff in Hm. auto.
    + assert (Hne : pc s <> x_exit x).
      { intros E. destruct Hinv as (_ & _ & _ & _ & Hm).
        assert (Hm' : ms s = false) by (apply Hm; rewrite E; apply exit_in_seq).
        rewrite E, Z.eqb_refl, Hm' in Hstop. discriminate. }
      destruct (step isolated inL cap s d) as [[s1 o]|] eqn:Hstep; [|discriminate].
      destruct (run_until isolated inL cap (x_exit x) s1 D) as [o' r] eqn:E.
      cbn in Hrun. subst r.
      apply (IH s1); [exact (inv_step s d s1 o Hok Hinv Hne Hstep) | rewrite E; reflexivity].
Qed.

End INVARIANT.

(* Containment. *)
Theorem run_until_link_isolated x s D :
  body_ok x -> pc s = x_entry x -> ms s = false -> rsb s = [] ->
  run_until link inL cap (x_exit x) s D = run_until isolated inL cap (x_exit x) s D.
Proof.
  intros (fn & ht & tl & Hok) Hpc Hms Hrsb.
  pose proof (inv_entry x fn ht tl s Hok Hpc Hms Hrsb) as Hinv. clear Hpc Hms Hrsb.
  revert s Hinv; induction D as [|d D IH]; intros s Hinv; simpl.
  - reflexivity.
  - destruct (Z.eqb (pc s) (x_exit x) && negb (ms s)) eqn:Hstop; [reflexivity|].
    assert (Hne : pc s <> x_exit x).
    { intros E. destruct Hinv as (_ & _ & _ & _ & Hm).
      assert (Hm' : ms s = false) by (apply Hm; rewrite E; apply exit_in_seq).
      rewrite E, Z.eqb_refl, Hm' in Hstop. discriminate. }
    assert (Hcode : link (pc s) = isolated (pc s)).
    { unfold link, isolated. destruct Hok as (_ & _ & HinL & _).
      destruct Hinv as (HB & _). rewrite (HinL _ HB). reflexivity. }
    rewrite (step_code_ext _ _ _ _ _ d Hcode).
    destruct (step isolated inL cap s d) as [[s' o]|] eqn:Hstep; [|reflexivity].
    rewrite (IH s' (inv_step x fn ht tl s d s' o Hok Hinv Hne Hstep)). reflexivity.
Qed.

Theorem exit_rsb_nil_isolated x s D s' D' :
  body_ok x -> pc s = x_entry x -> ms s = false -> rsb s = [] ->
  snd (run_until isolated inL cap (x_exit x) s D) = Some (s', D') -> rsb s' = [].
Proof.
  intros (fn & ht & tl & Hok) Hpc Hms Hrsb Hrun.
  destruct (run_until_inv x fn ht tl s D s' D' Hok
              (inv_entry x fn ht tl s Hok Hpc Hms Hrsb) Hrun)
    as ((_ & _ & Hiff & _) & Hpc' & _).
  apply Hiff. rewrite Hpc'. exact (proj2 (proj2 (proj1 (proj2 Hok)))).
Qed.

Theorem exit_rsb_nil x s D s' D' :
  body_ok x -> pc s = x_entry x -> ms s = false -> rsb s = [] ->
  snd (run_until link inL cap (x_exit x) s D) = Some (s', D') -> rsb s' = [].
Proof.
  intros Hok Hpc Hms Hrsb Hrun.
  rewrite (run_until_link_isolated x s D Hok Hpc Hms Hrsb) in Hrun.
  exact (exit_rsb_nil_isolated x s D s' D' Hok Hpc Hms Hrsb Hrun).
Qed.

Theorem implements_of_parts x :
  body_ok x -> sct_isolated x -> tseq x -> implements x.
Proof.
  intros Hok Hsct Hseq s D Hpc Hms Hrsb Hpre.
  rewrite (run_until_link_isolated x s D Hok Hpc Hms Hrsb).
  specialize (Hsct s D Hpc Hms Hrsb Hpre).
  destruct (run_until isolated inL cap (x_exit x) s D) as [o [[s' D']|]] eqn:E;
    cbn in Hsct |- *; destruct Hsct as [Hl Hr]; (split; [exact Hl|]).
  - destruct Hr as [Hx HD]. split; [exact Hx|]. split; [exact HD|].
    exact (Hseq s D s' D' Hpc Hms Hrsb Hpre (f_equal snd E)).
  - exact Hr.
Qed.

(* With enough fuel, the ideal world does not depend on its fuel, because
   each round consumes at least one directive. *)
Lemma exec_ideal_fuel f1 f2 s D :
  (length D <= f1)%nat -> (length D <= f2)%nat ->
  exec_ideal f1 s D = exec_ideal f2 s D.
Proof.
  revert f2 s D; induction f1 as [|f1 IH]; intros f2 s D H1 H2.
  - destruct D; [destruct f2; reflexivity | simpl in H1; lia].
  - destruct D as [|d D]; [destruct f2; reflexivity|].
    destruct f2 as [|f2]; [simpl in H2; lia|].
    simpl in H1, H2. cbn [exec_ideal].
    destruct (step link inL cap s d) as [[s' o]|]; [|reflexivity].
    destruct (boxed s s') as [x|].
    + destruct (x_ok x (x_pub x s') D); [|reflexivity].
      rewrite (IH f2); [reflexivity | |]; rewrite length_skipn; lia.
    + rewrite (IH f2); [reflexivity | lia | lia].
Qed.

(* Theorem 1 of the paper, real equals ideal. *)
Theorem exec_real_ideal :
  code_wf deq C -> code_wf deq Lcode ->
  (forall x, In x exports -> x_proper deq x /\ implements x) ->
  forall D s, exec_real s D = exec_ideal (length D) s D.
Proof.
  intros HwC HwL Himpl.
  pose proof (link_wf HwC HwL) as Hwf.
  assert (H : forall n D s, (length D <= n)%nat ->
                exec_real s D = exec_ideal (length D) s D).
  2: { intros D s. apply (H (length D)). lia. }
  induction n as [|n IH]; intros D s Hlen.
  - destruct D; [reflexivity | simpl in Hlen; lia].
  - destruct D as [|d D]; [reflexivity|]. simpl in Hlen.
    unfold exec_real. cbn [exec exec_ideal length].
    destruct (step link inL cap s d) as [[s' o]|] eqn:Hstep; [|reflexivity].
    destruct (boxed s s') as [x|] eqn:Hbox.
    +
      pose proof (boxed_in s s' x Hbox) as Hin.
      destruct (boxed_entry s s' x Hbox) as (_ & Hpc' & Hms' & Hrsb' & Hpre).
      f_equal.
      rewrite (exec_run_until _ _ _ (x_exit x)).
      destruct (proj2 (Himpl x Hin) s' D Hpc' Hms' Hrsb' Hpre) as [Hl Hr].
      rewrite Hl. f_equal.
      destruct (snd (run_until link inL cap (x_exit x) s' D)) as [[s'' D'']|].
      * destruct Hr as (Hx & HD & Hseq). rewrite Hx. subst D''.
        rewrite (exec_seq _ _ _ _ _ _ _ Hwf Hseq).
        set (D' := skipn (x_len x (x_pub x s') D) D).
        assert (HD' : (length D' <= length D)%nat)
          by (unfold D'; rewrite length_skipn; lia).
        transitivity (exec_ideal (length D') (x_post x s') D').
        -- apply IH. lia.
        -- apply exec_ideal_fuel; lia.
      * rewrite Hr. reflexivity.
    +
      f_equal. apply IH. lia.
Qed.

(* Corollary 1 of the paper, preservation across the boundary. *)
Corollary sct_transfer (low : state Dt -> state Dt -> Prop) :
  code_wf deq C -> code_wf deq Lcode ->
  (forall x, In x exports -> x_proper deq x /\ body_ok x /\ sct_isolated x /\ tseq x) ->
  (forall s1 s2 D, low s1 s2 ->
     exec_ideal (length D) s1 D = exec_ideal (length D) s2 D) ->
  forall s1 s2 D, low s1 s2 -> exec_real s1 D = exec_real s2 D.
Proof.
  intros HwC HwL Hparts Hideal s1 s2 D Hlow.
  assert (Himpl : forall x, In x exports -> x_proper deq x /\ implements x).
  { intros x Hx. destruct (Hparts x Hx) as (Hp & Hok & Hsct & Hseq).
    split; [exact Hp|]. apply implements_of_parts; assumption. }
  rewrite (exec_real_ideal HwC HwL Himpl D s1), (exec_real_ideal HwC HwL Himpl D s2).
  apply Hideal; assumption.
Qed.

Lemma boxed_seq s1 s2 s1' s2' :
  (forall x, In x exports -> x_proper deq x) ->
  seqv deq s1 s2 -> seqv deq s1' s2' -> boxed s1 s1' = boxed s2 s2'.
Proof.
  intros Hp (Hpc & _) H'. pose proof H' as (Hpc' & _ & Hms' & Hrsb').
  unfold boxed. rewrite Hpc, Hms', Hrsb'.
  destruct (inL (pc s2) || ms s2'); [reflexivity|].
  destruct (rsb s2'); [|reflexivity].
  apply find_ext_in. intros x Hx.
  rewrite Hpc', (proj1 (Hp x Hx s1' s2' H')). reflexivity.
Qed.

Lemma exec_ideal_seq :
  code_wf deq C -> code_wf deq Lcode -> (forall x, In x exports -> x_proper deq x) ->
  forall n s1 s2 D, seqv deq s1 s2 -> exec_ideal n s1 D = exec_ideal n s2 D.
Proof.
  intros HwC HwL Hp. pose proof (link_wf HwC HwL) as Hwf.
  induction n as [|n IH]; intros s1 s2 D H; [reflexivity|].
  destruct D as [|d D]; [reflexivity|]. cbn [exec_ideal].
  pose proof (step_seq deq link inL cap s1 s2 d Hwf H) as Hs.
  destruct (step link inL cap s1 d) as [[s1' o1]|],
           (step link inL cap s2 d) as [[s2' o2]|];
    cbn in Hs; try contradiction; [|reflexivity].
  destruct Hs as [Hs ->].
  rewrite (boxed_seq s1 s2 s1' s2' Hp H Hs).
  destruct (boxed s2 s2') as [x|] eqn:Hbox.
  - destruct (Hp x (boxed_in s2 s2' x Hbox) s1' s2' Hs) as (_ & Hpub & Hpost).
    rewrite Hpub. f_equal. f_equal.
    destruct (x_ok x (x_pub x s2') D); [|reflexivity].
    apply IH. exact Hpost.
  - f_equal. apply IH. exact Hs.
Qed.

(* A box applies only when the RSB is empty at its entry. Along a run from
   a state that satisfies [Inv], such as a state with an empty RSB, this
   condition always holds if L's code leaves L only by a return. See
   [L_closed] and [boxed_reach]. *)

Definition L_closed : Prop :=
  forall a i, inL a = true -> Lcode a = Some i ->
    match i with
    | Ibasic _ _ | Ifence => inL (a + 1) = true
    | Ibr _ t | Icall _ t => inL t = true /\ inL (a + 1) = true
    | Ijmp t => inL t = true
    | Ijmpi _ => False
    | Iret _ => True
    end.

Lemma step_context_rsb s d s' o :
  inL (pc s) = false -> step link inL cap s d = Some (s', o) -> rsb s' = rsb s.
Proof.
  intros HL. unfold step. rewrite HL.
  destruct (link (pc s)) as [i|]; [|discriminate].
  destruct i, d; cbv beta iota zeta delta [andb]; try discriminate;
    repeat match goal with |- context [match ?e with _ => _ end] => destruct e end;
    try discriminate; intros H; injection H as <- _; reflexivity.
Qed.

Definition Inv (s : state Dt) : Prop :=
  (forall r, In r (rsb s) -> inL r = true) /\ (inL (pc s) = false -> rsb s = []).

Lemma Inv_nil s : rsb s = [] -> Inv s.
Proof. intros E. split; [rewrite E; intros r [] | intros _; exact E]. Qed.

Theorem rsb_inv_step s d s' o :
  L_closed -> Inv s -> step link inL cap s d = Some (s', o) -> Inv s'.
Proof.
  intros Hcl (Hin & Hout) Hstep.
  destruct (inL (pc s)) eqn:HL.
  2: { apply Inv_nil. rewrite (step_context_rsb s d s' o HL Hstep). exact (Hout eq_refl). }
  revert Hstep. unfold step, link. rewrite HL.
  destruct (Lcode (pc s)) as [i|] eqn:Hi; [|discriminate].
  specialize (Hcl _ _ HL Hi).
  assert (Hpc : forall p t b l, inL p = true -> (forall r, In r l -> inL r = true) ->
                  Inv (mkState p t b l)).
  { intros p t b l Hp Hl. split; cbn; [exact Hl | intros E; congruence]. }
  destruct i; try (exfalso; exact Hcl); destruct d; cbv beta iota zeta; try discriminate.
  -
    intros H; injection H as <- _.
    apply Hpc; assumption.
  -
    generalize (c (dat s)) as b; intros b. intros H; injection H as <- _.
    destruct Hcl as [Ht Ha]. destruct b; apply Hpc; assumption.
  -
    generalize (c (dat s)) as b'; intros b'. intros H; injection H as <- _.
    destruct Hcl as [Ht Ha]. destruct b; apply Hpc; assumption.
  -
    intros H; injection H as <- _. apply Hpc; assumption.
  -
    destruct (save (pc s + 1) (dat s)) as [t' o'].
    destruct Hcl as [Ht Ha]. rewrite Ht. cbn [andb].
    intros H; injection H as <- _. apply Hpc; [exact Ht|].
    intros r Hr; apply In_firstn in Hr; destruct Hr as [<- | Hr]; auto.
  -
    destruct (load (dat s)) as [[act t'] o'].
    destruct (rsb s) as [|r rest] eqn:Hr; intros H; injection H as <- _.
    + apply Inv_nil. reflexivity.
    + split; cbn.
      * intros r' Hr'. apply Hin. right. exact Hr'.
      * intros E. rewrite (Hin r (or_introl eq_refl)) in E. discriminate.
  -
    destruct (load (dat s)) as [[act t'] o'].
    destruct (rsb s); discriminate.
  -
    destruct (load (dat s)) as [[act t'] o'].
    destruct (rsb s) as [|r rest] eqn:Hr; [|discriminate].
    intros H; injection H as <- _. apply Inv_nil. reflexivity.
  -
    destruct (ms s); [discriminate|].
    intros H; injection H as <- _. apply Hpc; assumption.
Qed.

Inductive reach (s : state Dt) : state Dt -> Prop :=
| reach_refl : reach s s
| reach_step s1 d s2 o :
    reach s s1 -> step link inL cap s1 d = Some (s2, o) -> reach s s2.

Corollary rsb_inv_reach s s' : L_closed -> Inv s -> reach s s' -> Inv s'.
Proof.
  intros Hcl Hinv Hr. induction Hr as [|s1 d s2 o _ IH Hstep]; [exact Hinv|].
  exact (rsb_inv_step s1 d s2 o Hcl IH Hstep).
Qed.

Corollary context_step_rsb_nil s s1 d s2 o :
  L_closed -> Inv s -> reach s s1 -> inL (pc s1) = false ->
  step link inL cap s1 d = Some (s2, o) -> rsb s2 = [].
Proof.
  intros Hcl Hinv Hr HL Hstep.
  destruct (rsb_inv_reach s s1 Hcl Hinv Hr) as [_ Hout].
  rewrite (step_context_rsb s1 d s2 o HL Hstep). exact (Hout HL).
Qed.

Definition boxed_any (s s' : state Dt) : option (export Dt) :=
  if inL (pc s) || ms s' then None
  else find (fun x => Z.eqb (x_entry x) (pc s') && x_pre x s') exports.

Corollary boxed_reach s s1 d s2 o :
  L_closed -> Inv s -> reach s s1 -> step link inL cap s1 d = Some (s2, o) ->
  boxed s1 s2 = boxed_any s1 s2.
Proof.
  intros Hcl Hinv Hr Hstep.
  unfold boxed, boxed_any.
  destruct (inL (pc s1)) eqn:HL; [reflexivity|]. cbn [orb].
  destruct (ms s2); [reflexivity|].
  rewrite (context_step_rsb_nil s s1 d s2 o Hcl Hinv Hr HL Hstep). reflexivity.
Qed.

Local Notation lstep := (step link inL cap).

(* U1, Section 4.5 of the paper. After a boxed step, U2 starts from the
   related states before the entry. *)
Definition unwind_step (R : state Dt -> state Dt -> Prop) : Prop :=
  forall s1 s2 d, R s1 s2 ->
    match lstep s1 d, lstep s2 d with
    | None, None => True
    | Some (s1', o1), Some (s2', o2) =>
        o1 = o2 /\ boxed s1 s1' = boxed s2 s2' /\
        (boxed s1 s1' = None -> R s1' s2')
    | _, _ => False
    end.

(* U2, Section 4.5 of the paper. *)
Definition unwind_box (R : state Dt -> state Dt -> Prop) : Prop :=
  forall s1 s2 d s1' s2' o1 o2 x, R s1 s2 ->
    lstep s1 d = Some (s1', o1) -> lstep s2 d = Some (s2', o2) ->
    boxed s1 s1' = Some x -> boxed s2 s2' = Some x ->
    x_pub x s1' = x_pub x s2' /\ R (x_post x s1') (x_post x s2').

Theorem ideal_sct_of_unwinding (R : state Dt -> state Dt -> Prop) :
  unwind_step R -> unwind_box R ->
  forall s1 s2, R s1 s2 -> forall n D, exec_ideal n s1 D = exec_ideal n s2 D.
Proof.
  intros U1 U2 s1 s2 HR n. revert s1 s2 HR.
  induction n as [|n IH]; intros s1 s2 HR D; [reflexivity|].
  destruct D as [|d D]; [reflexivity|]. cbn [exec_ideal].
  pose proof (U1 s1 s2 d HR) as H.
  destruct (lstep s1 d) as [[s1' o1]|] eqn:E1, (lstep s2 d) as [[s2' o2]|] eqn:E2;
    try contradiction; [|reflexivity].
  destruct H as (<- & Hbox & HR').
  rewrite <- Hbox. destruct (boxed s1 s1') as [x|] eqn:Hb.
  - destruct (U2 s1 s2 d s1' s2' o1 o1 x HR E1 E2 Hb (eq_sym Hbox))
      as [Hpub Hpost].
    rewrite Hpub. do 2 f_equal.
    destruct (x_ok x (x_pub x s2') D); [|reflexivity]. apply IH. exact Hpost.
  - f_equal. apply IH. exact (HR' eq_refl).
Qed.

(* Theorem 2 of the paper, whole-program SCT. *)
Corollary real_sct_of_unwinding (R : state Dt -> state Dt -> Prop) :
  code_wf deq C -> code_wf deq Lcode ->
  (forall x, In x exports -> x_proper deq x /\ body_ok x /\ sct_isolated x /\ tseq x) ->
  unwind_step R -> unwind_box R ->
  forall s1 s2 D, R s1 s2 -> exec_real s1 D = exec_real s2 D.
Proof.
  intros HwC HwL Hparts U1 U2.
  apply (sct_transfer R HwC HwL Hparts).
  intros s1 s2 D HR. exact (ideal_sct_of_unwinding R U1 U2 s1 s2 HR (length D) D).
Qed.

End WORLDS.
