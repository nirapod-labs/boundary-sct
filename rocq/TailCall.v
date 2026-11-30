(* An export entered without a call, for Section 4.3 of the paper. Its
   library and export are those of FenceNeeded.v with a fence, f of Figure
   2, which returns through the link register lr. The context enters f in
   three ways, none of which is a call to f's entry.

     100  if r4 <> 0 goto 102   argument check (precondition: r4 = 0)
     101  r2 := 0               clear the secret
     102  fence
     103  ret                   exit, through lr

     0    bl 50                 context calls a wrapper
     50   jmp 100               wrapper: tail call to f

     20   lr := 22              call through a pointer: save the return
     21   jmpi r9               address, then jump to the address in r9

     30   bl 60                 context calls a linkage stub
     60   jmpi mem[200]         stub: jump to the address in its table slot

   A box applies to every committed transfer from the context to f's
   entry, as [Machine.boxed] defines. So the jump at 50, the indirect jump
   at 21 and the stub's indirect jump at 60 are boxed, by [wrapper_boxed],
   [pointer_boxed] and [stub_boxed], although none of them is a call, by
   [enter_not_call]. An indirect jump that an attacker sends to f's actual
   entry with [Dret 100] is committed and boxed too, by
   [stub_predicted_boxed].

   The export meets every hypothesis of Theorem 1 of the paper, which
   concerns the library alone, as FenceNeeded.v shows. So the real and
   ideal worlds agree for this context, by [enter_real_ideal], and three
   runs show the box at work: [wrapper_run], [pointer_run] and
   [stub_run]. After each box, r2 is cleared, so the real world is SCT for
   initial states that differ only in their secret, by [wrapper_real_sct]
   with Corollary 1. [tail_call] collects these results. *)

From Stdlib Require Import List ZArith Bool Lia.
From BoundarySCT Require Import Boundary Machine Concrete FenceNeeded.
Import ListNotations.
Open Scope Z_scope.

Definition slot : addr := 200.

(* Concrete.v's syntax has no indirect jump, so this context uses
   instructions of Machine.v. *)
Definition tctx (a : addr) : option (instr RM) :=
  if a =? 0 then Some (den (Bl 50))
  else if a =? 50 then Some (den (Jmp 100))
  else if a =? 20 then Some (den (Op lr (fun _ => 22) []))
  else if a =? 21 then Some (Ijmpi (fun t : RM => (rg t 9%nat, [])))
  else if a =? 30 then Some (den (Bl 60))
  else if a =? 60 then Some (Ijmpi (fun t : RM => (mm t slot, [Oaddr slot])))
  else None.

Lemma tctx_wf : code_wf deq tctx.
Proof.
  intros a i. unfold tctx.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end;
    intros H; try discriminate; injection H as <-.
  - exact (den_wf (Bl 50)).
  - exact (den_wf (Jmp 100)).
  - exact (den_wf (Op lr (fun _ => 22) [])).
  - intros t1 t2 [Hr _]. cbn. rewrite (Hr 9%nat). reflexivity.
  - exact (den_wf (Bl 60)).
  - intros t1 t2 [_ Hm]. cbn. rewrite (Hm slot). reflexivity.
Qed.

Local Notation L := (prog (libf true)).
Local Notation lstep k := (step (link tctx L inL) inL k).

Definition wrapper (v : val) : state RM :=
  mkState 50 (upd_reg (R0 v) lr 1, fun _ => 0) false [].

Definition Rp (v : val) : reg -> val := upd_reg (upd_reg (R0 v) 9%nat 100) lr 22.

Definition pointer (v : val) : state RM := mkState 21 (Rp v, fun _ => 0) false [].

Definition pointer_entry (v : val) : state RM := mkState 100 (Rp v, fun _ => 0) false [].

Definition Ms : addr -> val := fun a => if a =? slot then 100 else 0.

Definition stub_init (v : val) : state RM := mkState 30 (R0 v, Ms) false [].

Definition stub (v : val) : state RM := mkState 60 (upd_reg (R0 v) lr 31, Ms) false [].

Definition stub_entry (v : val) : state RM := mkState 100 (upd_reg (R0 v) lr 31, Ms) false [].

Lemma enter_not_call :
  option_map call_target (tctx 50) = Some None /\
  option_map call_target (tctx 21) = Some None /\
  option_map call_target (tctx 60) = Some None.
Proof. repeat split. Qed.

Lemma wrapper_boxed k v :
  lstep k (init v) Dstep = Some (wrapper v, []) /\
  lstep k (wrapper v) Dstep = Some (entry v, []) /\
  boxed inL [xf true k] (wrapper v) (entry v) = Some (xf true k).
Proof. repeat split. Qed.

Lemma pointer_boxed k v :
  lstep k (pointer v) Dstep = Some (pointer_entry v, [Opc 100]) /\
  boxed inL [xf true k] (pointer v) (pointer_entry v) = Some (xf true k).
Proof. repeat split. Qed.

Lemma stub_boxed k v :
  lstep k (stub_init v) Dstep = Some (stub v, []) /\
  lstep k (stub v) Dstep = Some (stub_entry v, [Oaddr slot; Opc 100]) /\
  boxed inL [xf true k] (stub v) (stub_entry v) = Some (xf true k).
Proof. repeat split. Qed.

(* A prediction of the stub's jump to its actual target is committed, and
   it is boxed. A prediction to another address of f misspeculates, and it
   is not boxed. *)
Lemma stub_predicted_boxed k v :
  lstep k (stub v) (Dret 100) = Some (stub_entry v, [Oaddr slot; Opc 100]) /\
  (forall s' o, lstep k (stub v) (Dret 101) = Some (s', o) ->
     boxed inL [xf true k] (stub v) s' = None).
Proof.
  split; [reflexivity|]. intros s' o E. cbn in E. injection E as <- _. reflexivity.
Qed.

Lemma enter_boxed k (s s' : state RM) :
  inL (pc s) = false -> ms s' = false -> rsb s' = [] -> pc s' = 100 ->
  rg (dat s') 4%nat = 0 -> boxed inL [xf true k] s s' = Some (xf true k).
Proof.
  intros HL Hms Hrsb Hpc H4.
  apply (boxed_intro inL [xf true k] s s' (xf true k) []); auto.
  cbn. rewrite H4. reflexivity.
Qed.

(* Theorem 1 of the paper for this context. *)
Theorem enter_real_ideal k D s :
  exec_real tctx L inL k s D = exec_ideal tctx L inL k [xf true k] (length D) s D.
Proof.
  apply (exec_real_ideal deq).
  - apply tctx_wf.
  - apply prog_wf.
  - intros x [<- | []]. split; [apply proper_f|].
    apply implements_of_parts; [apply body_fenced | apply sct_f | apply tseq_f].
Qed.

Definition six : list directive := [Dstep; Dstep; Dstep; Dstep; Dstep; Dstep].

Lemma wrapper_run k v :
  exec_ideal tctx L inL k [xf true k] (length six) (init v) six = [Obr false; Opc 1] /\
  exec_real tctx L inL k (init v) six = [Obr false; Opc 1].
Proof. split; reflexivity. Qed.

Lemma pointer_run k v :
  exec_ideal tctx L inL k [xf true k] (length (tl six)) (pointer v) (tl six) =
    [Opc 100; Obr false; Opc 22] /\
  exec_real tctx L inL k (pointer v) (tl six) = [Opc 100; Obr false; Opc 22].
Proof. split; reflexivity. Qed.

Lemma stub_run k v :
  exec_ideal tctx L inL k [xf true k] (length six) (stub_init v) six =
    [Oaddr slot; Opc 100; Obr false; Opc 31] /\
  exec_real tctx L inL k (stub_init v) six = [Oaddr slot; Opc 100; Obr false; Opc 31].
Proof. split; reflexivity. Qed.

Lemma ideal_wrapper k v D n :
  exec_ideal tctx L inL k [xf true k] (S (S n)) (init v) (Dstep :: Dstep :: D) =
  x_leak (xf true k) [0; 1] D ++
  (if x_ok (xf true k) [0; 1] D
   then exec_ideal tctx L inL k [xf true k] n
          (x_post (xf true k) (entry v)) (skipn (x_len (xf true k) [0; 1] D) D)
   else []).
Proof. reflexivity. Qed.

Lemma wrapper_ideal_sct k s1 s2 D :
  low s1 s2 ->
  exec_ideal tctx L inL k [xf true k] (length D) s1 D =
  exec_ideal tctx L inL k [xf true k] (length D) s2 D.
Proof.
  intros (v1 & v2 & -> & ->).
  destruct D as [|d1 D]; [reflexivity|]. destruct d1; try reflexivity.
  destruct D as [|d2 D]; [reflexivity|]. destruct d2; try reflexivity.
  cbn [length]. rewrite !ideal_wrapper. f_equal.
  destruct (x_ok (xf true k) [0; 1] D); [|reflexivity].
  apply (exec_ideal_seq deq tctx L inL k [xf true k]).
  - apply tctx_wf.
  - apply prog_wf.
  - intros x [<- | []]. apply proper_f.
  - unfold entry, R0, postf. seqv_solve.
Qed.

(* Corollary 1 of the paper for this context. *)
Corollary wrapper_real_sct k s1 s2 D :
  low s1 s2 -> exec_real tctx L inL k s1 D = exec_real tctx L inL k s2 D.
Proof.
  revert s1 s2 D.
  apply (sct_transfer deq tctx L inL k [xf true k] low).
  - apply tctx_wf.
  - apply prog_wf.
  - intros x [<- | []].
    split; [apply proper_f|]. split; [apply body_fenced|].
    split; [apply sct_f | apply tseq_f].
  - intros s1 s2 D. apply wrapper_ideal_sct.
Qed.

Theorem tail_call k :
  code_wf deq tctx /\
  (* the wrapper's jump, the jump through a pointer and the stub's jump
     enter f, and each of these steps is boxed *)
  (forall v, lstep k (wrapper v) Dstep = Some (entry v, []) /\
             boxed inL [xf true k] (wrapper v) (entry v) = Some (xf true k)) /\
  (forall v, lstep k (pointer v) Dstep = Some (pointer_entry v, [Opc 100]) /\
             boxed inL [xf true k] (pointer v) (pointer_entry v) = Some (xf true k)) /\
  (forall v, lstep k (stub v) Dstep = Some (stub_entry v, [Oaddr slot; Opc 100]) /\
             boxed inL [xf true k] (stub v) (stub_entry v) = Some (xf true k)) /\
  (* both worlds agree on every run *)
  (forall D s, exec_real tctx L inL k s D =
               exec_ideal tctx L inL k [xf true k] (length D) s D) /\
  (* the real world is SCT for states that differ only in their secret *)
  (forall s1 s2 D, low s1 s2 ->
     exec_real tctx L inL k s1 D = exec_real tctx L inL k s2 D).
Proof.
  split; [apply tctx_wf|].
  split; [intros v; destruct (wrapper_boxed k v) as (_ & H1 & H2); auto|].
  split; [intros v; apply pointer_boxed|].
  split; [intros v; destruct (stub_boxed k v) as (_ & H1 & H2); auto|].
  split; [intros D s; apply enter_real_ideal|].
  intros s1 s2 D. apply wrapper_real_sct.
Qed.
