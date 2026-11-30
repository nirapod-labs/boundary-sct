(* Addresses, observations and directives, which every file uses, and a
   machine with registers and memory for exports without internal calls,
   with its composition theorem.

   [obs] and [directive] follow Section 4.1 of the paper. On this machine,
   the real world runs L's code, and the ideal world replaces each
   committed call from the context to an export by that export's box, as
   in Section 4.3. [exec_real_ideal] states that both worlds produce equal
   observations when every export meets three conditions. Its structure
   satisfies [body_ok], [sct_isolated] says that it is SCT on its own, and
   [tseq] says that it ends in its exit state. [sct_transfer] carries SCT
   from the ideal world to the real one. These are Theorem 1 and
   Corollary 1 of Sections 4.4 and 4.5 for exports without internal calls,
   as for code whose calls are inlined or replaced by return tables.
   BoundaryRSB.v adds internal calls and an RSB of bounded capacity to this
   machine.

   As in work on selSLH and Spectre-RSB for Jasmin, a run carries a
   misspeculation flag [ms] that never returns to false. An attacker
   chooses every branch direction, and every target of a return that the
   RSB does not predict, which covers straight-line speculation past a
   return. A fence is stuck while [ms] is set. *)

From Stdlib Require Import List ZArith Bool Lia.
Import ListNotations.
Open Scope Z_scope.

Definition val := Z.
Definition addr := Z.
Definition reg := nat.

Inductive instr : Type :=
| Iop (d : reg) (f : list val -> val) (args : list reg)  (* constant time *)
| Iload (d : reg) (a : reg)
| Istore (a : reg) (v : reg)
| Ibr (c : reg) (t : addr)
| Ijmp (t : addr)
| Icall (t : addr)
| Iret
| Ifence.

Inductive obs : Type :=
| Oaddr (a : addr)          (* address of a load or a store *)
| Obr (b : bool)            (* actual condition of a branch *)
| Opc (a : addr).           (* target taken by a return *)

Inductive directive : Type :=
| Dstep                     (* actual outcome, or an RSB prediction *)
| Dforce (b : bool)         (* at a branch, go in direction b *)
| Dret (a : addr).          (* at an unpredicted return, go to a *)

Record state : Type := mkState {
  pc : addr;
  regs : reg -> val;
  mem : addr -> val;
  ms : bool;
  rsb : list addr }.

Definition upd_reg (r : reg -> val) (x : reg) (v : val) : reg -> val :=
  fun y => if Nat.eqb y x then v else r y.

Definition upd_mem (m : addr -> val) (a : addr) (v : val) : addr -> val :=
  fun b => if Z.eqb b a then v else m b.

Section MACHINE.

Variable code : addr -> option instr.
Variable inL : addr -> bool.
Variable sp : reg.

Definition step (s : state) (d : directive) : option (state * list obs) :=
  match code (pc s) with
  | None => None
  | Some i =>
    match i, d with
    | Iop x f args, Dstep =>
        Some (mkState (pc s + 1) (upd_reg (regs s) x (f (map (regs s) args)))
                (mem s) (ms s) (rsb s), [])
    | Iload x a, Dstep =>
        let ad := regs s a in
        Some (mkState (pc s + 1) (upd_reg (regs s) x (mem s ad)) (mem s) (ms s) (rsb s),
              [Oaddr ad])
    | Istore a v, Dstep =>
        let ad := regs s a in
        Some (mkState (pc s + 1) (regs s) (upd_mem (mem s) ad (regs s v)) (ms s) (rsb s),
              [Oaddr ad])
    | Ibr c t, Dstep =>
        let b := negb (Z.eqb (regs s c) 0) in
        Some (mkState (if b then t else pc s + 1) (regs s) (mem s) (ms s) (rsb s), [Obr b])
    | Ibr c t, Dforce b' =>
        let b := negb (Z.eqb (regs s c) 0) in
        Some (mkState (if b' then t else pc s + 1) (regs s) (mem s)
                (ms s || negb (Bool.eqb b b')) (rsb s), [Obr b])
    | Ijmp t, Dstep => Some (mkState t (regs s) (mem s) (ms s) (rsb s), [])
    | Icall t, Dstep =>
        let a := regs s sp - 1 in
        (* only a call from L to L pushes an RSB entry *)
        let rsb' := if inL (pc s) && inL t then (pc s + 1) :: rsb s else rsb s in
        Some (mkState t (upd_reg (regs s) sp a) (upd_mem (mem s) a (pc s + 1)) (ms s) rsb',
              [Oaddr a])
    | Iret, _ =>
        let a := regs s sp in
        let actual := mem s a in
        let regs' := upd_reg (regs s) sp (a + 1) in
        match (if inL (pc s) then rsb s else []), d with
        | r :: rest, Dstep =>
            Some (mkState r regs' (mem s) (ms s || negb (Z.eqb r actual)) rest,
                  [Oaddr a; Opc r])
        | [], Dstep =>
            Some (mkState actual regs' (mem s) (ms s) (rsb s), [Oaddr a; Opc actual])
        | [], Dret t =>
            Some (mkState t regs' (mem s) (ms s || negb (Z.eqb t actual)) (rsb s),
                  [Oaddr a; Opc t])
        | _, _ => None
        end
    | Ifence, Dstep =>
        if ms s then None
        else Some (mkState (pc s + 1) (regs s) (mem s) (ms s) (rsb s), [])
    | _, _ => None
    end
  end.

Fixpoint exec (s : state) (D : list directive) : list obs :=
  match D with
  | [] => []
  | d :: D' =>
    match step s d with
    | None => []
    | Some (s', o) => o ++ exec s' D'
    end
  end.

Fixpoint run_until (x : addr) (s : state) (D : list directive)
  : list obs * option (state * list directive) :=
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

End MACHINE.

Lemma step_code_ext code1 code2 inL sp s d :
  code1 (pc s) = code2 (pc s) -> step code1 inL sp s d = step code2 inL sp s d.
Proof. intros E. unfold step. rewrite E. reflexivity. Qed.

Lemma exec_run_until code inL sp x s D :
  exec code inL sp s D =
  fst (run_until code inL sp x s D) ++
  match snd (run_until code inL sp x s D) with
  | Some (s', D') => exec code inL sp s' D'
  | None => []
  end.
Proof.
  revert s; induction D as [|d D IH]; intros s; simpl.
  - destruct (Z.eqb (pc s) x && negb (ms s)); reflexivity.
  - destruct (Z.eqb (pc s) x && negb (ms s)); [reflexivity|].
    destruct (step code inL sp s d) as [[s' o]|]; [|reflexivity].
    rewrite (IH s'). destruct (run_until code inL sp x s' D) as [o' r].
    apply app_assoc.
Qed.

(* An export with its box's specification. [x_leak], [x_len] and [x_ok]
   take a public part and the directives after a call, and give the
   declared leakage, the directives consumed up to the exit and whether
   the run reaches it. *)
Record export : Type := mkExport {
  x_entry : addr;
  x_exit : addr;                         (* address of its only return *)
  x_body : addr -> bool;
  x_pre : state -> bool;
  x_pub : state -> list val;
  x_leak : list val -> list directive -> list obs;
  x_len : list val -> list directive -> nat;
  x_ok : list val -> list directive -> bool;
  x_post : state -> state }.

Section WORLDS.

Variable C : addr -> option instr.       (* the context, any code *)
Variable Lcode : addr -> option instr.
Variable inL : addr -> bool.
Variable sp : reg.
Variable exports : list export.

Definition link (a : addr) : option instr := if inL a then Lcode a else C a.

(* L in isolation. No code lies outside L, so leaving L is stuck. *)
Definition isolated (a : addr) : option instr := if inL a then Lcode a else None.

Definition boxed (s s' : state) : option export :=
  match link (pc s) with
  | Some (Icall t) =>
      if inL (pc s) || ms s then None
      else find (fun x => Z.eqb (x_entry x) t && x_pre x s') exports
  | _ => None
  end.

(* Ideal world, Section 4.3 of the paper. *)
Fixpoint exec_ideal (fuel : nat) (s : state) (D : list directive) : list obs :=
  match fuel with
  | O => []
  | S fuel' =>
    match D with
    | [] => []
    | d :: D' =>
      match step link inL sp s d with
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

Definition exec_real (s : state) (D : list directive) : list obs :=
  exec link inL sp s D.

Definition implements (x : export) : Prop :=
  forall s D,
    pc s = x_entry x -> ms s = false -> x_pre x s = true ->
    run_until link inL sp (x_exit x) s D =
      (x_leak x (x_pub x s) D,
       if x_ok x (x_pub x s) D
       then Some (x_post x s, skipn (x_len x (x_pub x s) D) D)
       else None).

(* An export's structure, checkable on its code. *)
Definition body_ok (x : export) : Prop :=
  let B := x_body x in
  B (x_entry x) = true /\
  B (x_exit x) = true /\ Lcode (x_exit x) = Some Iret /\
  B (x_exit x - 1) = true /\ Lcode (x_exit x - 1) = Some Ifence /\
  (forall a, B a = true -> inL a = true) /\
  (forall a i, B a = true -> Lcode a = Some i -> a <> x_exit x ->
         match i with
         | Iop _ _ _ | Iload _ _ | Istore _ _ | Ifence =>
             B (a + 1) = true /\ (a + 1 = x_exit x -> i = Ifence)
         | Ibr _ t => B t = true /\ t <> x_exit x /\ B (a + 1) = true /\ a + 1 <> x_exit x
         | Ijmp t => B t = true /\ t <> x_exit x
         | Icall _ | Iret => False
         end).

Definition sct_isolated (x : export) : Prop :=
  forall s D,
    pc s = x_entry x -> ms s = false -> x_pre x s = true ->
    fst (run_until isolated inL sp (x_exit x) s D) = x_leak x (x_pub x s) D /\
    match snd (run_until isolated inL sp (x_exit x) s D) with
    | Some (_, D') => x_ok x (x_pub x s) D = true /\ D' = skipn (x_len x (x_pub x s) D) D
    | None => x_ok x (x_pub x s) D = false
    end.

(* Exit correctness. From a committed entry, a run in isolation that makes
   a committed arrival at the exit arrives in [x_post] of its entry state.
   For a Jasmin export, this fact is Jasmin's compiler theorem
   [it_compile_prog_to_asm_ideal_regsP] with [full_post], up to this
   machine's adequacy for x86-64 or ARMv8-A. *)
Definition tseq (x : export) : Prop :=
  forall s D s' D',
    pc s = x_entry x -> ms s = false -> x_pre x s = true ->
    snd (run_until isolated inL sp (x_exit x) s D) = Some (s', D') ->
    s' = x_post x s.

(* From any body address but the exit, a step of L's code stays in the
   body. It reaches the exit only on a committed run. Only a fall-through
   from a fence enters the exit, and a fence is stuck while
   misspeculating. *)
Lemma body_step x s d s' o :
  body_ok x -> x_body x (pc s) = true -> pc s <> x_exit x ->
  step isolated inL sp s d = Some (s', o) ->
  x_body x (pc s') = true /\ (pc s' = x_exit x -> ms s' = false).
Proof.
  intros (_ & _ & _ & _ & _ & HinL & Hbody) HB Hne.
  unfold step, isolated. rewrite (HinL _ HB).
  destruct (Lcode (pc s)) as [i|] eqn:Hi; [|discriminate].
  specialize (Hbody _ _ HB Hi Hne).
  destruct i; try contradiction; destruct d; try discriminate;
    try (destruct (ms s) eqn:Ems; [discriminate|]);
    intros Hstep; injection Hstep as <- _; simpl.
  all: repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: try destruct (negb _); try match goal with b : bool |- _ => destruct b end.
  all: split; [assumption|]; intros E; try reflexivity; try congruence.
  all: match goal with H : _ = _ -> _ |- _ => now specialize (H E) end.
Qed.

(* Containment. From a committed entry, an export's run in the linked
   program stays in its body until its first committed arrival at the
   exit. So it equals its run in isolation. This lemma uses the fence
   before the exit, through [body_step]. *)
Lemma run_until_link_isolated x s D :
  body_ok x -> pc s = x_entry x -> ms s = false ->
  run_until link inL sp (x_exit x) s D = run_until isolated inL sp (x_exit x) s D.
Proof.
  intros Hok Hpc Hms.
  assert (HB : x_body x (pc s) = true) by (rewrite Hpc; exact (proj1 Hok)).
  assert (Hm : pc s = x_exit x -> ms s = false) by (intros _; exact Hms).
  clear Hpc Hms.
  revert s HB Hm; induction D as [|d D IH]; intros s HB Hm; simpl.
  - reflexivity.
  - destruct (Z.eqb (pc s) (x_exit x) && negb (ms s)) eqn:Hstop; [reflexivity|].
    assert (Hne : pc s <> x_exit x).
    { intros E. rewrite E, Z.eqb_refl, (Hm E) in Hstop. discriminate. }
    assert (Hcode : link (pc s) = isolated (pc s)).
    { unfold link, isolated. destruct Hok as (_ & _ & _ & _ & _ & HinL & _).
      rewrite (HinL _ HB). reflexivity. }
    rewrite (step_code_ext _ _ _ _ _ d Hcode).
    destruct (step isolated inL sp s d) as [[s' o]|] eqn:Hstep; [|reflexivity].
    destruct (body_step x s d s' o Hok HB Hne Hstep) as [HB' Hm'].
    rewrite (IH s' HB' Hm'). reflexivity.
Qed.

Theorem implements_of_parts x :
  body_ok x -> sct_isolated x -> tseq x -> implements x.
Proof.
  intros Hok Hsct Hseq s D Hpc Hms Hpre.
  rewrite (run_until_link_isolated x s D Hok Hpc Hms).
  specialize (Hsct s D Hpc Hms Hpre).
  destruct (run_until isolated inL sp (x_exit x) s D) as [o [[s' D']|]] eqn:E;
    simpl in Hsct; destruct Hsct as [-> Hr].
  - destruct Hr as [Hx ->]. rewrite Hx.
    rewrite (Hseq s D s' _ Hpc Hms Hpre (f_equal snd E)). reflexivity.
  - rewrite Hr. reflexivity.
Qed.

(* With enough fuel, the ideal world gives one trace for any amount of
   fuel, since each round consumes at least one directive. *)
Lemma exec_ideal_fuel f1 f2 s D :
  (length D <= f1)%nat -> (length D <= f2)%nat ->
  exec_ideal f1 s D = exec_ideal f2 s D.
Proof.
  revert f2 s D; induction f1 as [|f1 IH]; intros f2 s D H1 H2.
  - destruct D; [destruct f2; reflexivity | simpl in H1; lia].
  - destruct D as [|d D]; [destruct f2; reflexivity|].
    destruct f2 as [|f2]; [simpl in H2; lia|].
    simpl in H1, H2. cbn [exec_ideal].
    destruct (step link inL sp s d) as [[s' o]|]; [|reflexivity].
    destruct (boxed s s') as [x|].
    + destruct (x_ok x (x_pub x s') D); [|reflexivity].
      rewrite (IH f2); [reflexivity | |]; rewrite length_skipn; lia.
    + rewrite (IH f2); [reflexivity | lia | lia].
Qed.

(* Theorem 1 of the paper on this machine. *)
Theorem exec_real_ideal :
  (forall x, In x exports -> implements x) ->
  forall D s, exec_real s D = exec_ideal (length D) s D.
Proof.
  intros Himpl.
  assert (H : forall n D s, (length D <= n)%nat ->
                exec_real s D = exec_ideal (length D) s D).
  2: { intros D s. apply (H (length D)). lia. }
  induction n as [|n IH]; intros D s Hlen.
  - destruct D; [reflexivity | simpl in Hlen; lia].
  - destruct D as [|d D]; [reflexivity|]. simpl in Hlen.
    unfold exec_real. cbn [exec exec_ideal length].
    destruct (step link inL sp s d) as [[s' o]|] eqn:Hstep; [|reflexivity].
    destruct (boxed s s') as [x|] eqn:Hbox.
    +
      unfold boxed in Hbox.
      destruct (link (pc s)) as [i|] eqn:Hli; [|discriminate].
      destruct i; try discriminate.
      destruct (inL (pc s) || ms s) eqn:Hcm; [discriminate|].
      apply find_some in Hbox as [Hin Hx].
      apply andb_prop in Hx as [Ht Hpre]. apply Z.eqb_eq in Ht.
      apply orb_false_iff in Hcm as [_ Hms].
      unfold step in Hstep. rewrite Hli in Hstep.
      destruct d; try discriminate.
      injection Hstep as Hs' _.
      assert (Hpc' : pc s' = x_entry x) by (rewrite <- Hs'; exact (eq_sym Ht)).
      assert (Hms' : ms s' = false) by (rewrite <- Hs'; exact Hms).
      clear Hs'.
      f_equal.
      rewrite (exec_run_until _ _ _ (x_exit x)).
      rewrite (Himpl x Hin s' D Hpc' Hms' Hpre). simpl.
      f_equal. destruct (x_ok x (x_pub x s') D); [|reflexivity].
      set (D' := skipn (x_len x (x_pub x s') D) D).
      assert (HD' : (length D' <= length D)%nat)
        by (unfold D'; rewrite length_skipn; lia).
      transitivity (exec_ideal (length D') (x_post x s') D').
      * apply IH. lia.
      * apply exec_ideal_fuel; lia.
    +
      f_equal. apply IH. lia.
Qed.

(* Corollary 1 of the paper on this machine. *)
Corollary sct_transfer (low : state -> state -> Prop) :
  (forall x, In x exports -> body_ok x /\ sct_isolated x /\ tseq x) ->
  (forall s1 s2 D, low s1 s2 ->
     exec_ideal (length D) s1 D = exec_ideal (length D) s2 D) ->
  forall s1 s2 D, low s1 s2 -> exec_real s1 D = exec_real s2 D.
Proof.
  intros Hparts Hideal s1 s2 D Hlow.
  assert (Himpl : forall x, In x exports -> implements x).
  { intros x Hx. destruct (Hparts x Hx) as (Hok & Hsct & Hseq).
    apply implements_of_parts; assumption. }
  rewrite (exec_real_ideal Himpl D s1), (exec_real_ideal Himpl D s2).
  apply Hideal; assumption.
Qed.

End WORLDS.
