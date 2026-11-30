(* Boundary.v's machine with internal calls and an RSB of capacity [cap],
   and its composition theorem. [exec_real_ideal] and [sct_transfer] are
   Theorem 1 and Corollary 1 of Sections 4.4 and 4.5 of the paper on this
   machine. Machine.v generalizes this machine to any data type.

   A call from L to L pushes its return site and keeps the first [cap]
   entries, so a full RSB drops its oldest entry, as on hardware. A return
   in L that finds an empty RSB goes where an attacker sends it, as on an
   underflow into the BTB. An export's structure [body_ok] bounds its call
   depth. It gives each function of its body a height, and the export's
   own code, function 0, has height at most [cap]. From a committed entry
   with an empty RSB, the RSB then holds exactly the return sites of
   pending internal calls, which is the invariant [inv], on misspeculating
   paths too. So no push drops an entry, no return in L before the exit
   finds an empty RSB, and a run reaches the exit only by falling through
   a fence, with an empty RSB, as in the proof of Theorem 1.

   A box applies only when the RSB is empty at its entry. If L's code
   leaves L only by a return, this condition excludes no committed call
   from the context on a run that starts with an empty RSB, by
   [boxed_reach]. This file reuses [val], [addr], [reg], [instr], [obs],
   [directive], [state], [upd_reg], [upd_mem] and [export] of Boundary.v
   and redefines its other definitions under the same names. Import it
   after Boundary.v, and after Stdlib's List, whose [seq] it shadows. *)

From Stdlib Require Import List ZArith Bool Lia.
From BoundarySCT Require Import Boundary.
Import ListNotations.
Open Scope Z_scope.

(* Registers and memory are functions, and a compiler theorem such as
   Jasmin's gives them pointwise, so we compare states pointwise. *)
Definition seq (s1 s2 : state) : Prop :=
  pc s1 = pc s2 /\ (forall r, regs s1 r = regs s2 r) /\
  (forall a, mem s1 a = mem s2 a) /\ ms s1 = ms s2 /\ rsb s1 = rsb s2.

Lemma seq_refl s : seq s s.
Proof. repeat split; intros; reflexivity. Qed.

Lemma seq_sym s1 s2 : seq s1 s2 -> seq s2 s1.
Proof. intros (? & Hr & Hm & ? & ?). repeat split; auto. Qed.

Lemma seq_trans s1 s2 s3 : seq s1 s2 -> seq s2 s3 -> seq s1 s3.
Proof.
  intros (? & Hr1 & Hm1 & ? & ?) (? & Hr2 & Hm2 & ? & ?).
  repeat split; intros; congruence.
Qed.

Definition x_proper (x : export) : Prop :=
  forall s1 s2, seq s1 s2 ->
    x_pre x s1 = x_pre x s2 /\ x_pub x s1 = x_pub x s2 /\
    seq (x_post x s1) (x_post x s2).

Section MACHINE.

Variable code : addr -> option instr.
Variable inL : addr -> bool.
Variable sp : reg.
Variable cap : nat.

(* As in Boundary.v, except that an internal call's push keeps only the
   first [cap] entries. *)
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
        (* only a call from L to L pushes, and a full RSB drops its
           oldest entry *)
        let rsb' := if inL (pc s) && inL t then firstn cap ((pc s + 1) :: rsb s)
                    else rsb s in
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

Lemma step_code_ext code1 code2 inL sp cap s d :
  code1 (pc s) = code2 (pc s) -> step code1 inL sp cap s d = step code2 inL sp cap s d.
Proof. intros E. unfold step. rewrite E. reflexivity. Qed.

Lemma exec_run_until code inL sp cap x s D :
  exec code inL sp cap s D =
  fst (run_until code inL sp cap x s D) ++
  match snd (run_until code inL sp cap x s D) with
  | Some (s', D') => exec code inL sp cap s' D'
  | None => []
  end.
Proof.
  revert s; induction D as [|d D IH]; intros s; simpl.
  - destruct (Z.eqb (pc s) x && negb (ms s)); reflexivity.
  - destruct (Z.eqb (pc s) x && negb (ms s)); [reflexivity|].
    destruct (step code inL sp cap s d) as [[s' o]|]; [|reflexivity].
    rewrite (IH s'). destruct (run_until code inL sp cap x s' D) as [o' r].
    apply app_assoc.
Qed.

(* Once set, the misspeculation flag stays set, so a misspeculating run
   never makes a committed arrival. *)
Lemma step_ms code inL sp cap s d s' o :
  step code inL sp cap s d = Some (s', o) -> ms s = true -> ms s' = true.
Proof.
  intros H Hms. unfold step in H.
  destruct (code (pc s)) as [i|]; [|discriminate].
  destruct i, d; cbv beta iota zeta in H; try discriminate;
    repeat match type of H with
           | context [match ?e with _ => _ end] => destruct e
           end;
    try discriminate; injection H as <- _; cbn; rewrite Hms; reflexivity.
Qed.

Lemma run_until_ms code inL sp cap x s D :
  ms s = true -> snd (run_until code inL sp cap x s D) = None.
Proof.
  revert s; induction D as [|d D IH]; intros s Hms; cbn [run_until];
    rewrite Hms, andb_false_r; [reflexivity|].
  destruct (step code inL sp cap s d) as [[s' o]|] eqn:Hs; [|reflexivity].
  specialize (IH s' (step_ms _ _ _ _ _ _ _ _ Hs Hms)).
  destruct (run_until code inL sp cap x s' D). exact IH.
Qed.

Definition step_rel (r1 r2 : option (state * list obs)) : Prop :=
  match r1, r2 with
  | None, None => True
  | Some (s1, o1), Some (s2, o2) => seq s1 s2 /\ o1 = o2
  | _, _ => False
  end.

Definition run_rel (r1 r2 : list obs * option (state * list directive)) : Prop :=
  fst r1 = fst r2 /\
  match snd r1, snd r2 with
  | None, None => True
  | Some (s1, D1), Some (s2, D2) => seq s1 s2 /\ D1 = D2
  | _, _ => False
  end.

Lemma upd_reg_ext r1 r2 x v1 v2 :
  (forall y, r1 y = r2 y) -> v1 = v2 -> forall y, upd_reg r1 x v1 y = upd_reg r2 x v2 y.
Proof. intros Hr -> y. unfold upd_reg. destruct (Nat.eqb y x); auto. Qed.

Lemma upd_mem_ext m1 m2 a v1 v2 :
  (forall b, m1 b = m2 b) -> v1 = v2 -> forall b, upd_mem m1 a v1 b = upd_mem m2 a v2 b.
Proof. intros Hm -> b. unfold upd_mem. destruct (Z.eqb b a); auto. Qed.

Lemma step_seq code inL sp cap s1 s2 d :
  seq s1 s2 -> step_rel (step code inL sp cap s1 d) (step code inL sp cap s2 d).
Proof.
  destruct s1 as [p r1 m1 b l], s2 as [p2 r2 m2 b2 l2].
  intros (Hp & Hr & Hm & Hb & Hl); cbn in Hp, Hr, Hm, Hb, Hl; subst p2 b2 l2.
  assert (Hmap : forall args, map r1 args = map r2 args)
    by (intros; apply map_ext; exact Hr).
  unfold step; cbn [pc regs mem ms rsb].
  destruct (code p) as [i|]; [|exact I].
  destruct i, d; cbv beta iota zeta; rewrite ?Hr, ?Hm, ?Hmap;
    repeat match goal with |- context [match ?e with _ => _ end] => destruct e end;
    unfold step_rel; try exact I; (split; [|reflexivity]);
    unfold seq; cbn [pc regs mem ms rsb]; repeat split; try reflexivity;
    first [ exact Hr | exact Hm
          | apply upd_reg_ext; [exact Hr | reflexivity]
          | apply upd_mem_ext; [exact Hm | reflexivity] ].
Qed.

Lemma exec_seq code inL sp cap D : forall s1 s2,
  seq s1 s2 -> exec code inL sp cap s1 D = exec code inL sp cap s2 D.
Proof.
  induction D as [|d D IH]; intros s1 s2 H; [reflexivity|]. cbn [exec].
  pose proof (step_seq code inL sp cap s1 s2 d H) as Hs.
  destruct (step code inL sp cap s1 d) as [[s1' o1]|],
           (step code inL sp cap s2 d) as [[s2' o2]|];
    cbn in Hs; try contradiction; [|reflexivity].
  destruct Hs as [Hs ->]. f_equal. exact (IH _ _ Hs).
Qed.

Lemma run_until_seq code inL sp cap x D : forall s1 s2,
  seq s1 s2 ->
  run_rel (run_until code inL sp cap x s1 D) (run_until code inL sp cap x s2 D).
Proof.
  induction D as [|d D IH]; intros s1 s2 H; cbn [run_until];
    pose proof H as (Hp & _ & _ & Hb & _); rewrite Hp, Hb;
    (destruct (Z.eqb (pc s2) x && negb (ms s2)); [split; [reflexivity | cbn; auto]|]).
  - split; reflexivity.
  - pose proof (step_seq code inL sp cap s1 s2 d H) as Hs.
    destruct (step code inL sp cap s1 d) as [[s1' o1]|],
             (step code inL sp cap s2 d) as [[s2' o2]|];
      cbn in Hs; try contradiction; [|split; reflexivity].
    destruct Hs as [Hs ->].
    specialize (IH _ _ Hs).
    destruct (run_until code inL sp cap x s1' D) as [q1 r1'],
             (run_until code inL sp cap x s2' D) as [q2 r2'].
    destruct IH as [Hq Hr']; cbn in Hq, Hr' |- *. subst q2.
    split; [reflexivity | exact Hr'].
Qed.

Section WORLDS.

Variable C : addr -> option instr.       (* the context, any code *)
Variable Lcode : addr -> option instr.
Variable inL : addr -> bool.
Variable sp : reg.
Variable cap : nat.
Variable exports : list export.

Definition link (a : addr) : option instr := if inL a then Lcode a else C a.

Definition isolated (a : addr) : option instr := if inL a then Lcode a else None.

(* As in Boundary.v, and with an empty RSB at the entry. *)
Definition boxed (s s' : state) : option export :=
  match link (pc s) with
  | Some (Icall t) =>
      if inL (pc s) || ms s then None
      else match rsb s' with
           | [] => find (fun x => Z.eqb (x_entry x) t && x_pre x s') exports
           | _ :: _ => None
           end
  | _ => None
  end.

Fixpoint exec_ideal (fuel : nat) (s : state) (D : list directive) : list obs :=
  match fuel with
  | O => []
  | S fuel' =>
    match D with
    | [] => []
    | d :: D' =>
      match step link inL sp cap s d with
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
  exec link inL sp cap s D.

Definition implements (x : export) : Prop :=
  forall s D,
    pc s = x_entry x -> ms s = false -> rsb s = [] -> x_pre x s = true ->
    fst (run_until link inL sp cap (x_exit x) s D) = x_leak x (x_pub x s) D /\
    match snd (run_until link inL sp cap (x_exit x) s D) with
    | Some (s', D') =>
        x_ok x (x_pub x s) D = true /\ D' = skipn (x_len x (x_pub x s) D) D /\
        seq s' (x_post x s)
    | None => x_ok x (x_pub x s) D = false
    end.

(* No proof uses [B (x_exit x)] or [Lcode (x_exit x) = Some Iret]. These
   two clauses identify the exit. *)
Definition body_shape (x : export) (fn : addr -> nat) (ht : nat -> nat) : Prop :=
  let B := x_body x in
  (B (x_entry x) = true /\ fn (x_entry x) = 0%nat /\ (ht 0%nat <= cap)%nat) /\
  (B (x_exit x) = true /\ Lcode (x_exit x) = Some Iret /\ fn (x_exit x) = 0%nat) /\
  (forall a, B a = true -> inL a = true) /\
  (forall a i, B a = true -> Lcode a = Some i -> a <> x_exit x ->
     match i with
     | Iop _ _ _ | Iload _ _ | Istore _ _ | Ifence =>
         B (a + 1) = true /\ fn (a + 1) = fn a /\ (a + 1 = x_exit x -> i = Ifence)
     | Ibr _ t =>
         B t = true /\ fn t = fn a /\ t <> x_exit x /\
         B (a + 1) = true /\ fn (a + 1) = fn a /\ a + 1 <> x_exit x
     | Ijmp t => B t = true /\ fn t = fn a /\ t <> x_exit x
     | Icall t =>
         B t = true /\ fn t <> 0%nat /\ (ht (fn t) < ht (fn a))%nat /\
         B (a + 1) = true /\ fn (a + 1) = fn a /\ a + 1 <> x_exit x
     | Iret => fn a <> 0%nat
     end).

Definition body_ok (x : export) : Prop :=
  exists (fn : addr -> nat) (ht : nat -> nat), body_shape x fn ht.

Definition sct_isolated (x : export) : Prop :=
  forall s D,
    pc s = x_entry x -> ms s = false -> rsb s = [] -> x_pre x s = true ->
    fst (run_until isolated inL sp cap (x_exit x) s D) = x_leak x (x_pub x s) D /\
    match snd (run_until isolated inL sp cap (x_exit x) s D) with
    | Some (_, D') => x_ok x (x_pub x s) D = true /\ D' = skipn (x_len x (x_pub x s) D) D
    | None => x_ok x (x_pub x s) D = false
    end.

Definition tseq (x : export) : Prop :=
  forall s D s' D',
    pc s = x_entry x -> ms s = false -> rsb s = [] -> x_pre x s = true ->
    snd (run_until isolated inL sp cap (x_exit x) s D) = Some (s', D') ->
    seq s' (x_post x s).

Section INVARIANT.

Variable x : export.
Variable fn : addr -> nat.
Variable ht : nat -> nat.

(* [pending rs] states that [rs] is a stack of return sites of pending
   calls. Each site lies in the export's body and is not its exit. A site
   has no entry below it exactly when it is in function 0, and its
   function's height plus the count of entries below it is at most
   [ht 0]. *)
Fixpoint pending (rs : list addr) : Prop :=
  match rs with
  | [] => True
  | r :: rest =>
      x_body x r = true /\ r <> x_exit x /\ (rest = [] <-> fn r = 0%nat) /\
      (length rest + ht (fn r) <= ht 0%nat)%nat /\ pending rest
  end.

Definition inv (s : state) : Prop :=
  x_body x (pc s) = true /\ pending (rsb s) /\
  (rsb s = [] <-> fn (pc s) = 0%nat) /\
  (length (rsb s) + ht (fn (pc s)) <= ht 0%nat)%nat /\
  (pc s = x_exit x -> ms s = false).

Lemma inv_entry s :
  body_shape x fn ht -> pc s = x_entry x -> ms s = false -> rsb s = [] -> inv s.
Proof.
  intros ((HB & Hf & _) & _) Hpc Hms Hrsb. unfold inv.
  rewrite Hpc, Hrsb, Hf. repeat split; auto; cbn; lia.
Qed.

Lemma inv_intro p r m b l :
  x_body x p = true -> pending l -> (l = [] <-> fn p = 0%nat) ->
  (length l + ht (fn p) <= ht 0%nat)%nat -> (p = x_exit x -> b = false) ->
  inv (mkState p r m b l).
Proof. intros. unfold inv; cbn. tauto. Qed.

Lemma inv_step s d s' o :
  body_shape x fn ht -> inv s -> pc s <> x_exit x ->
  step isolated inL sp cap s d = Some (s', o) -> inv s'.
Proof.
  intros ((_ & _ & Hcap) & (_ & _ & Hfex) & HinL & Hbody)
         (HB & Hpend & Hiff & Hlen & _) Hne.
  unfold step, isolated. rewrite (HinL _ HB).
  destruct (Lcode (pc s)) as [i|] eqn:Hi; [|discriminate].
  specialize (Hbody _ _ HB Hi Hne).
  destruct i; destruct d; cbv beta iota zeta; try discriminate.
  1-3: destruct Hbody as (HB' & Hf' & Hx); intros H; injection H as <- _;
       apply inv_intro; [exact HB' | exact Hpend | rewrite Hf'; exact Hiff
                         | rewrite Hf'; exact Hlen | intros E; discriminate (Hx E)].
  -
    destruct Hbody as (HBt & Hft & Htx & HB' & Hf' & Hx'). intros H; injection H as <- _.
    destruct (negb (regs s c =? 0)); apply inv_intro; try assumption;
      try rewrite Hft; try rewrite Hf'; try assumption; intros E; contradiction.
  -
    destruct Hbody as (HBt & Hft & Htx & HB' & Hf' & Hx'). intros H; injection H as <- _.
    destruct b; apply inv_intro; try assumption;
      try rewrite Hft; try rewrite Hf'; try assumption; intros E; contradiction.
  -
    destruct Hbody as (HBt & Hft & Htx). intros H; injection H as <- _.
    apply inv_intro; try assumption; try rewrite Hft; try assumption.
    intros E; contradiction.
  -
    destruct Hbody as (HBt & Hft & Hht & HB' & Hf' & Hx').
    rewrite (HinL _ HBt). cbn [andb].
    (* [addr] is [Z], but lia needs it unfolded. *)
    rewrite firstn_all2 by (cbn; unfold addr in *; lia).
    intros H; injection H as <- _.
    apply inv_intro; [exact HBt | | | cbn; unfold addr in *; lia |].
    + cbn. rewrite Hf'. tauto.
    + split; [discriminate | contradiction].
    + intros E. exfalso. apply Hft. rewrite E. exact Hfex.
  -
    destruct (rsb s) as [|r rest] eqn:Hr.
    + exfalso. apply Hbody, Hiff. reflexivity.
    + destruct Hpend as (HBr & Hrx & Hrest & Hlr & Hpr).
      intros H; injection H as <- _.
      apply inv_intro; try assumption. intros E; contradiction.
  -
    destruct (rsb s); discriminate.
  -
    destruct (rsb s) as [|r rest] eqn:Hr; [|discriminate].
    exfalso. apply Hbody, Hiff. reflexivity.
  -
    destruct Hbody as (HB' & Hf' & _).
    destruct (ms s) eqn:Hms; [discriminate|]. intros H; injection H as <- _.
    apply inv_intro; [exact HB' | exact Hpend | rewrite Hf'; exact Hiff
                      | rewrite Hf'; exact Hlen | intros _; reflexivity].
Qed.

Lemma push_no_truncate s t :
  body_shape x fn ht -> inv s -> pc s <> x_exit x -> Lcode (pc s) = Some (Icall t) ->
  (length (rsb s) < cap)%nat.
Proof.
  intros ((_ & _ & Hcap) & _ & _ & Hbody) (HB & _ & _ & Hlen & _) Hne Hi.
  destruct (Hbody _ _ HB Hi Hne) as (_ & _ & Hht & _). lia.
Qed.

Lemma ret_rsb_nonempty s :
  body_shape x fn ht -> inv s -> pc s <> x_exit x -> Lcode (pc s) = Some Iret ->
  rsb s <> [].
Proof.
  intros (_ & _ & _ & Hbody) (HB & _ & Hiff & _) Hne Hi E.
  exact (Hbody _ _ HB Hi Hne (proj1 Hiff E)).
Qed.

Lemma predicted_ret_in_body s r rest :
  inv s -> rsb s = r :: rest -> x_body x r = true /\ r <> x_exit x.
Proof. intros (_ & Hp & _) E. rewrite E in Hp. destruct Hp as (? & ? & _). auto. Qed.

Lemma run_until_inv s D s' D' :
  body_shape x fn ht -> inv s ->
  snd (run_until isolated inL sp cap (x_exit x) s D) = Some (s', D') ->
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
        rewrite E, Z.eqb_refl, (Hm E) in Hstop. discriminate. }
      destruct (step isolated inL sp cap s d) as [[s1 o]|] eqn:Hstep; [|discriminate].
      destruct (run_until isolated inL sp cap (x_exit x) s1 D) as [o' r] eqn:E.
      cbn in Hrun. subst r.
      apply (IH s1); [exact (inv_step s d s1 o Hok Hinv Hne Hstep) | rewrite E; reflexivity].
Qed.

End INVARIANT.

(* Containment, as in Boundary.v. *)
Theorem run_until_link_isolated x s D :
  body_ok x -> pc s = x_entry x -> ms s = false -> rsb s = [] ->
  run_until link inL sp cap (x_exit x) s D = run_until isolated inL sp cap (x_exit x) s D.
Proof.
  intros (fn & ht & Hok) Hpc Hms Hrsb.
  pose proof (inv_entry x fn ht s Hok Hpc Hms Hrsb) as Hinv. clear Hpc Hms Hrsb.
  revert s Hinv; induction D as [|d D IH]; intros s Hinv; simpl.
  - reflexivity.
  - destruct (Z.eqb (pc s) (x_exit x) && negb (ms s)) eqn:Hstop; [reflexivity|].
    assert (Hne : pc s <> x_exit x).
    { intros E. destruct Hinv as (_ & _ & _ & _ & Hm).
      rewrite E, Z.eqb_refl, (Hm E) in Hstop. discriminate. }
    assert (Hcode : link (pc s) = isolated (pc s)).
    { unfold link, isolated. destruct Hok as (_ & _ & HinL & _).
      destruct Hinv as (HB & _). rewrite (HinL _ HB). reflexivity. }
    rewrite (step_code_ext _ _ _ _ _ _ d Hcode).
    destruct (step isolated inL sp cap s d) as [[s' o]|] eqn:Hstep; [|reflexivity].
    rewrite (IH s' (inv_step x fn ht s d s' o Hok Hinv Hne Hstep)). reflexivity.
Qed.

Theorem exit_rsb_nil x s D s' D' :
  body_ok x -> pc s = x_entry x -> ms s = false -> rsb s = [] ->
  snd (run_until link inL sp cap (x_exit x) s D) = Some (s', D') -> rsb s' = [].
Proof.
  intros Hok Hpc Hms Hrsb Hrun.
  rewrite (run_until_link_isolated x s D Hok Hpc Hms Hrsb) in Hrun.
  destruct Hok as (fn & ht & Hok).
  destruct (run_until_inv x fn ht s D s' D' Hok
              (inv_entry x fn ht s Hok Hpc Hms Hrsb) Hrun)
    as ((_ & _ & Hiff & _) & Hpc' & _).
  apply Hiff. rewrite Hpc'. exact (proj2 (proj2 (proj1 (proj2 Hok)))).
Qed.

Theorem implements_of_parts x :
  body_ok x -> sct_isolated x -> tseq x -> implements x.
Proof.
  intros Hok Hsct Hseq s D Hpc Hms Hrsb Hpre.
  rewrite (run_until_link_isolated x s D Hok Hpc Hms Hrsb).
  specialize (Hsct s D Hpc Hms Hrsb Hpre).
  destruct (run_until isolated inL sp cap (x_exit x) s D) as [o [[s' D']|]] eqn:E;
    cbn in Hsct |- *; destruct Hsct as [Hl Hr]; (split; [exact Hl|]).
  - destruct Hr as [Hx HD]. split; [exact Hx|]. split; [exact HD|].
    exact (Hseq s D s' D' Hpc Hms Hrsb Hpre (f_equal snd E)).
  - exact Hr.
Qed.

Lemma exec_ideal_fuel f1 f2 s D :
  (length D <= f1)%nat -> (length D <= f2)%nat ->
  exec_ideal f1 s D = exec_ideal f2 s D.
Proof.
  revert f2 s D; induction f1 as [|f1 IH]; intros f2 s D H1 H2.
  - destruct D; [destruct f2; reflexivity | simpl in H1; lia].
  - destruct D as [|d D]; [destruct f2; reflexivity|].
    destruct f2 as [|f2]; [simpl in H2; lia|].
    simpl in H1, H2. cbn [exec_ideal].
    destruct (step link inL sp cap s d) as [[s' o]|]; [|reflexivity].
    destruct (boxed s s') as [x|].
    + destruct (x_ok x (x_pub x s') D); [|reflexivity].
      rewrite (IH f2); [reflexivity | |]; rewrite length_skipn; lia.
    + rewrite (IH f2); [reflexivity | lia | lia].
Qed.

(* Theorem 1 of the paper on this machine. Its proof does not use
   [x_proper], which [exec_ideal_seq] needs. *)
Theorem exec_real_ideal :
  (forall x, In x exports -> x_proper x /\ implements x) ->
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
    destruct (step link inL sp cap s d) as [[s' o]|] eqn:Hstep; [|reflexivity].
    destruct (boxed s s') as [x|] eqn:Hbox.
    +
      unfold boxed in Hbox.
      destruct (link (pc s)) as [i|] eqn:Hli; [|discriminate].
      destruct i; try discriminate.
      destruct (inL (pc s) || ms s) eqn:Hcm; [discriminate|].
      destruct (rsb s') eqn:Hrsb'; [|discriminate].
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
      rewrite (exec_run_until _ _ _ _ (x_exit x)).
      destruct (proj2 (Himpl x Hin) s' D Hpc' Hms' Hrsb' Hpre) as [Hl Hr].
      rewrite Hl. f_equal.
      destruct (snd (run_until link inL sp cap (x_exit x) s' D)) as [[s'' D'']|].
      * destruct Hr as (Hx & HD & Hseq). rewrite Hx. subst D''.
        rewrite (exec_seq _ _ _ _ _ _ _ Hseq).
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

(* Corollary 1 of the paper on this machine. *)
Corollary sct_transfer (low : state -> state -> Prop) :
  (forall x, In x exports -> x_proper x /\ body_ok x /\ sct_isolated x /\ tseq x) ->
  (forall s1 s2 D, low s1 s2 ->
     exec_ideal (length D) s1 D = exec_ideal (length D) s2 D) ->
  forall s1 s2 D, low s1 s2 -> exec_real s1 D = exec_real s2 D.
Proof.
  intros Hparts Hideal s1 s2 D Hlow.
  assert (Himpl : forall x, In x exports -> x_proper x /\ implements x).
  { intros x Hx. destruct (Hparts x Hx) as (Hp & Hok & Hsct & Hseq).
    split; [exact Hp|]. apply implements_of_parts; assumption. }
  rewrite (exec_real_ideal Himpl D s1), (exec_real_ideal Himpl D s2).
  apply Hideal; assumption.
Qed.

Lemma find_ext_in {A} (f g : A -> bool) l :
  (forall a, In a l -> f a = g a) -> find f l = find g l.
Proof.
  induction l as [|a l IH]; intros H; [reflexivity|]. cbn.
  rewrite (H a (or_introl eq_refl)).
  destruct (g a); [reflexivity|]. apply IH. intros b Hb. apply H. right. exact Hb.
Qed.

Lemma boxed_seq s1 s2 s1' s2' :
  (forall x, In x exports -> x_proper x) ->
  seq s1 s2 -> seq s1' s2' -> boxed s1 s1' = boxed s2 s2'.
Proof.
  intros Hp (Hpc & _ & _ & Hms & _) H'.
  unfold boxed. rewrite Hpc, Hms.
  destruct (link (pc s2)) as [[| | | | | t | |]|]; try reflexivity.
  destruct (inL (pc s2) || ms s2); [reflexivity|].
  rewrite (proj2 (proj2 (proj2 (proj2 H')))).
  destruct (rsb s2'); [|reflexivity].
  apply find_ext_in. intros x Hx.
  rewrite (proj1 (Hp x Hx s1' s2' H')). reflexivity.
Qed.

Lemma exec_ideal_seq :
  (forall x, In x exports -> x_proper x) ->
  forall n s1 s2 D, seq s1 s2 -> exec_ideal n s1 D = exec_ideal n s2 D.
Proof.
  intros Hp. induction n as [|n IH]; intros s1 s2 D H; [reflexivity|].
  destruct D as [|d D]; [reflexivity|]. cbn [exec_ideal].
  pose proof (step_seq link inL sp cap s1 s2 d H) as Hs.
  destruct (step link inL sp cap s1 d) as [[s1' o1]|],
           (step link inL sp cap s2 d) as [[s2' o2]|];
    cbn in Hs; try contradiction; [|reflexivity].
  destruct Hs as [Hs ->].
  rewrite (boxed_seq s1 s2 s1' s2' Hp H Hs).
  destruct (boxed s2 s2') as [x|] eqn:Hbox.
  - assert (Hin : In x exports).
    { unfold boxed in Hbox.
      destruct (link (pc s2)) as [[| | | | | t | |]|]; try discriminate.
      destruct (inL (pc s2) || ms s2); [discriminate|].
      destruct (rsb s2'); [|discriminate].
      exact (proj1 (find_some _ _ Hbox)). }
    destruct (Hp x Hin s1' s2' Hs) as (_ & Hpub & Hpost).
    rewrite Hpub. f_equal. f_equal.
    destruct (x_ok x (x_pub x s2') D); [|reflexivity].
    apply IH. exact Hpost.
  - f_equal. apply IH. exact Hs.
Qed.

Definition L_closed : Prop :=
  forall a i, inL a = true -> Lcode a = Some i ->
    match i with
    | Iop _ _ _ | Iload _ _ | Istore _ _ | Ifence => inL (a + 1) = true
    | Ibr _ t | Icall t => inL t = true /\ inL (a + 1) = true
    | Ijmp t => inL t = true
    | Iret => True
    end.

Definition Inv (s : state) : Prop :=
  (forall r, In r (rsb s) -> inL r = true) /\ (inL (pc s) = false -> rsb s = []).

Lemma Inv_nil s : rsb s = [] -> Inv s.
Proof. intros E. split; [rewrite E; intros r [] | intros _; exact E]. Qed.

Lemma In_firstn {A} n (l : list A) a : In a (firstn n l) -> In a l.
Proof.
  intros H. rewrite <- (firstn_skipn n l). apply in_or_app. left. exact H.
Qed.

Lemma step_context_rsb s d s' o :
  inL (pc s) = false -> step link inL sp cap s d = Some (s', o) -> rsb s' = rsb s.
Proof.
  intros HL. unfold step. rewrite HL.
  destruct (link (pc s)) as [i|]; [|discriminate].
  destruct i, d; cbv beta iota zeta delta [andb]; try discriminate;
    repeat match goal with |- context [match ?e with _ => _ end] => destruct e end;
    try discriminate; intros H; injection H as <- _; reflexivity.
Qed.

Theorem rsb_inv_step s d s' o :
  L_closed -> Inv s -> step link inL sp cap s d = Some (s', o) -> Inv s'.
Proof.
  intros Hcl (Hin & Hout) Hstep.
  destruct (inL (pc s)) eqn:HL.
  2: { apply Inv_nil. rewrite (step_context_rsb s d s' o HL Hstep). exact (Hout eq_refl). }
  revert Hstep. unfold step, link. rewrite HL.
  destruct (Lcode (pc s)) as [i|] eqn:Hi; [|discriminate].
  specialize (Hcl _ _ HL Hi).
  destruct i, d; cbv beta iota zeta; try discriminate.
  1-6: repeat match goal with H : _ /\ _ |- _ => destruct H end;
       intros Hs; injection Hs as <- _; split; [exact Hin|]; cbn;
       try (destruct (negb _)); try destruct b;
       intros E; congruence.
  -
    destruct Hcl as [Ht Ha]. rewrite Ht. cbn [andb].
    intros H; injection H as <- _. split; cbn; [|intros E; congruence].
    intros r Hr. apply In_firstn in Hr. destruct Hr as [<- | Hr]; auto.
  -
    destruct (rsb s) as [|r rest] eqn:Hr; intros H; injection H as <- _.
    + apply Inv_nil. reflexivity.
    + split; cbn.
      * intros r' Hr'. apply Hin. right. exact Hr'.
      * intros E. rewrite (Hin r (or_introl eq_refl)) in E. discriminate.
  -
    destruct (rsb s); discriminate.
  -
    destruct (rsb s) as [|r rest] eqn:Hr; [|discriminate].
    intros H; injection H as <- _. apply Inv_nil. reflexivity.
  -
    destruct (ms s); [discriminate|].
    intros H; injection H as <- _. split; [exact Hin|]. cbn. intros E; congruence.
Qed.

Inductive reach (s : state) : state -> Prop :=
| reach_refl : reach s s
| reach_step s1 d s2 o :
    reach s s1 -> step link inL sp cap s1 d = Some (s2, o) -> reach s s2.

Corollary rsb_inv_reach s s' : L_closed -> Inv s -> reach s s' -> Inv s'.
Proof.
  intros Hcl Hinv Hr. induction Hr as [|s1 d s2 o _ IH Hstep]; [exact Hinv|].
  exact (rsb_inv_step s1 d s2 o Hcl IH Hstep).
Qed.

(* A call from the context to an export is such a step, and its result is
   that export's entry state. *)
Corollary context_step_rsb_nil s s1 d s2 o :
  L_closed -> Inv s -> reach s s1 -> inL (pc s1) = false ->
  step link inL sp cap s1 d = Some (s2, o) -> rsb s2 = [].
Proof.
  intros Hcl Hinv Hr HL Hstep.
  destruct (rsb_inv_reach s s1 Hcl Hinv Hr) as [_ Hout].
  rewrite (step_context_rsb s1 d s2 o HL Hstep). exact (Hout HL).
Qed.

(* On every step of a run from a state that satisfies [Inv], [boxed]
   agrees with [Boundary.boxed], which has no condition on the RSB. So
   this condition excludes no committed call from the context. *)
Corollary boxed_reach s s1 d s2 o :
  L_closed -> Inv s -> reach s s1 -> step link inL sp cap s1 d = Some (s2, o) ->
  boxed s1 s2 = Boundary.boxed C Lcode inL exports s1 s2.
Proof.
  intros Hcl Hinv Hr Hstep.
  unfold boxed, Boundary.boxed. change (Boundary.link C Lcode inL) with link.
  destruct (link (pc s1)) as [[| | | | | t | |]|]; try reflexivity.
  destruct (inL (pc s1)) eqn:HL; [reflexivity|]. cbn [orb].
  destruct (ms s1); [reflexivity|].
  rewrite (context_step_rsb_nil s s1 d s2 o Hcl Hinv Hr HL Hstep). reflexivity.
Qed.

End WORLDS.
