(* An embedding of Jasmin's assembly semantics, arch_sem.v for any
   architecture, into the machine of Machine.v, for Section 6.1 of the
   paper.

   Machine states carry Jasmin's state [asmmem] as data, compared with
   Leibniz equality, which is extensional because register maps in
   [asmmem] are finite functions. [jcode] translates a program
   instruction by instruction. Wherever Jasmin's step succeeds, its
   translation computes Jasmin's result. Three trusted parts of this
   model are described where they are declared: printed code in [pro],
   [tail], [xret] and [jmpi_ret], a hardware contract for failing steps in
   [fb_dat], [fb_cond] and [fb_tgt], and a leakage contract in [leak].

   [sim_step] relates one committed machine step to one step of Jasmin,
   and [body_path] extends this to runs. By [export_post_data], an
   export's exit state [jexport] has as data Jasmin's final state followed
   by the printed tail, unless a wrong RSB entry predicts a return. This
   is the second layer of the proof outline in Appendix A. This file uses
   only Jasmin's semantics. PostLink.v proves [post_link] from Jasmin's
   compiler theorem. *)

From mathcomp Require Import ssreflect ssrfun ssrbool ssrnat eqtype seq finfun ssralg.
From Stdlib Require Import ZArith Lia.
From Jasmin Require Import utils oseq word var memory_model low_memory label arch_decl arch_sem.
From BoundarySCT Require Boundary Machine.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Notation addr := Boundary.addr.
Local Notation obs := Boundary.obs.
Local Notation Dstep := Boundary.Dstep.

Section EMBED.

Context {syscall_state : Type} {sc_sem : syscall.syscall_sem syscall_state}
  `{asm_d : asm} {call_conv : calling_convention} {asm_scsem : asm_syscall_sem}
  {vregs : veneer_regs_info} {avs : asm_veneer_sem}.

Local Notation instr := (Machine.instr asmmem).
Local Notation mstate := (Machine.state asmmem).

Variable p : asm_prog.

(* [jmpi_ret arg] holds when Jasmin's printer emits a return instruction
   for [JMPI arg]. ARMv8-A prints [JMPI (Reg R30)] as [ret], which the
   RSB predicts. *)
Variable jmpi_ret : asm_arg -> bool.

(* Printed code. Jasmin's printer adds a header [pro], a tail [tail] and a
   final return [xret] around an export's verified body. ArmFrame.v proves
   the frame conditions of the ARMv8-A header and tail. *)
Variable pro : seq ((asmmem -> asmmem) * (asmmem -> seq obs)).
Variable tail : seq ((asmmem -> asmmem) * (asmmem -> seq obs)).
Variable xret : asmmem -> addr * asmmem * seq obs.

(* Hardware contract. Committed hardware behavior refines Jasmin's
   semantics. Where Jasmin's step is defined, a hardware step is Jasmin's
   [eval_instr], with the control transfer of [tr]. A step can be
   undefined for an invalid or misaligned access, an undefined flag, a
   return address that does not decode, or a failed syscall. There,
   hardware still steps, deterministically. The contract assumes only
   that the result is a function of the instruction's address and the
   data. Three functions give it: [fb_dat] for the data after the step,
   [fb_cond] for a branch condition, and [fb_tgt] for the target of an
   indirect jump or return. Every theorem quantifies over these
   functions. They matter under misspeculation, where an out-of-bounds
   load is an error for Jasmin and a normal step for the hardware. *)
Variable fb_dat : addr -> asmmem -> asmmem.
Variable fb_cond : addr -> asmmem -> bool.
Variable fb_tgt : addr -> asmmem -> addr.

(* After each body, one empty slot makes falling off a body stuck, as in
   Jasmin. *)
Definition hdr (fd : asm_fundef) : nat := if asm_fd_export fd then size pro else 0.
Definition ftl (fd : asm_fundef) : nat := if asm_fd_export fd then (size tail).+1 else 0.
Definition span (fd : asm_fundef) : Z := Z.of_nat (hdr fd + size (asm_fd_body fd) + ftl fd).+1.

Fixpoint find_fun (fs : seq (funname * asm_fundef)) (off : Z) (f : funname)
  : option (asm_fundef * Z) :=
  if fs is (g, fd) :: fs' then
    if f == g then Some (fd, off) else find_fun fs' (off + span fd)%Z f
  else None.

Fixpoint region (fs : seq (funname * asm_fundef)) (off : Z) (a : Z)
  : option (funname * asm_fundef * nat) :=
  if fs is (g, fd) :: fs' then
    if ((off <=? a) && (a <? off + span fd))%Z then Some (g, fd, Z.to_nat (a - off))
    else region fs' (off + span fd)%Z a
  else None.

Definition base (f : funname) : addr :=
  if find_fun (asm_funcs p) 0 f is Some (_, b) then b else (-1)%Z.

Definition layout (f : funname) (i : nat) : addr :=
  if find_fun (asm_funcs p) 0 f is Some (fd, b) then (b + Z.of_nat (hdr fd + i))%Z
  else (-1)%Z.

(* Jasmin's semantics has no leakage, so [leak] defines each
   instruction's observations:
   - AsmOp observes the addresses of explicit arguments whose descriptor
     is a memory access, AK_mem, inputs before outputs. An address that
     is only computed, AK_compute as in LEA or ADR, is not observed.
   - CALL observes its push slot. POPPC observes its pop slot.
   - JMPI with a memory operand observes that operand's address.
   - Every other instruction, SysCall and declassifications included,
     observes nothing.
   Machine steps also observe the branch condition by [Obr] and the
   target of an indirect jump or return by [Opc]. Operands of
   variable-time instructions, such as a division, and the accesses of a
   syscall are not observed. No proof in this file depends on [leak].
   Elsewhere, only the hypothesis [H_sct] and [Checker.fence_leak], which
   states that a fence observes nothing, depend on it. *)
Definition oaddr (w : word Uptr) : obs := Boundary.Oaddr (wunsigned w).

Definition mem_arg (m : asmmem) (args : asm_args) (ad : arg_desc) : seq obs :=
  match ad with
  | ADExplicit (AK_mem _) n _ =>
      if onth args n is Some (Addr a) then [:: oaddr (decode_addr m a)] else [::]
  | _ => [::]
  end.

Definition leak_op (o : asm_op_t') (args : asm_args) (m : asmmem) : seq obs :=
  let d := instr_desc_op o in
  flatten [seq mem_arg m args ad | ad <- id_in d ++ id_out d].

Definition leak (ai : asm_i_r) (m : asmmem) : seq obs :=
  match ai with
  | AsmOp o args => leak_op o args m
  | CALL _ => [:: oaddr (asm_reg m ad_rsp - wrepr Uptr (wsize_size Uptr))%R]
  | POPPC => [:: oaddr (asm_reg m ad_rsp)]
  | JMPI (Addr a) => [:: oaddr (decode_addr m a)]
  | _ => [::]
  end.

Definition jst (f : funname) (c : asm_code) (i : nat) (m : asmmem) : asm_state :=
  {| asm_m := m; asm_f := f; asm_c := c; asm_ip := i |}.

(* [land s] is the address of [s]'s position, and [land_ret s] that of
   the slot before it. A call pushes pc + 1 on the RSB. This address is a
   LABEL, which Jasmin requires after every call by
   [return_address_from]. A return lands on that label, since in hardware
   a label has no size. Jasmin's [eval_JMP] lands one instruction later,
   so a return goes to [land_ret] of Jasmin's next state, and the machine
   executes that label as a step that changes nothing. After a return,
   then, the machine is one LABEL step behind Jasmin, by [at_pos] and
   [lag_step]. Every other transfer lands exactly.
   A return lands where Jasmin's [decode_label] sends it. Its landing on
   its call's return site, as the RSB predicts, needs three facts.
   Jasmin's axiom [decode_encode_label] must hold, for a small label
   domain. Each call must have a label after it that is the first with
   its name in its function, by [find_label]. Callees must return to
   their callers. Checker.v and RaRun.v prove these facts for an export
   that passes the checker. No proof in this file needs them. *)
Definition land (s : asm_state) : addr := layout (asm_f s) (asm_ip s).
Definition land_ret (s : asm_state) : addr := layout (asm_f s) (asm_ip s).-1.

Definition static_tgt (rl : remote_label) : option addr :=
  let: (f', lbl) := rl in
  if get_fundef (asm_funcs p) f' is Some fd' then
    if find_label lbl (asm_fd_body fd') is Ok j then Some (layout f' j.+1) else None
  else None.

(* Each step is Jasmin's [eval_instr] where it succeeds and follows the
   hardware contract where it fails. POPPC follows Jasmin's [eval_POP],
   which adds 8 to sp. ARMv8-A prints it as [ldr x30, [sp], #16; ret], but
   the checker's ARMv8-A parameters reject POPPC. A fence is basic here, and
   Checker.v's [fcode] runs it as [Machine.Ifence]. A missing target has no
   translation, so the machine is stuck there. *)
Definition tr (f : funname) (c : asm_code) (i : nat) (ai : asm_i_r) : option instr :=
  let a := layout f i in
  let ev := fun m => eval_instr p ai (jst f c i m) in
  let lk := leak ai in
  match ai with
  | JMP rl => option_map (fun t => Machine.Ijmp t) (static_tgt rl)
  | Jcc lbl ct =>
      if find_label lbl c is Ok j then
        Some (Machine.Ibr (fun m => if eval_cond_mem m ct is Ok b then b else fb_cond a m)
                           (layout f j.+1))
      else None
  | JMPI arg =>
      if jmpi_ret arg then
        Some (Machine.Iret (fun m => if ev m is Ok s' then (land_ret s', asm_m s', lk m)
                                      else (fb_tgt a m, fb_dat a m, lk m)))
      else
        Some (Machine.Ijmpi (fun m => if ev m is Ok s' then (land s', lk m)
                                       else (fb_tgt a m, lk m)))
  | CALL rl | JAL _ rl =>
      option_map (fun t => Machine.Icall (fun _ m => if ev m is Ok s' then (asm_m s', lk m)
                                                else (fb_dat a m, lk m)) t)
           (static_tgt rl)
  | POPPC =>
      Some (Machine.Iret (fun m => if ev m is Ok s' then (land_ret s', asm_m s', lk m)
                                    else (fb_tgt a m, fb_dat a m, lk m)))
  | _ => Some (Machine.Ibasic (fun m => if ev m is Ok s' then asm_m s' else fb_dat a m) lk)
  end.

Definition basic_of (ul : (asmmem -> asmmem) * (asmmem -> seq obs)) : instr :=
  Machine.Ibasic ul.1 ul.2.

Definition code_at (f : funname) (fd : asm_fundef) (k : nat) : option instr :=
  let c := asm_fd_body fd in
  if k < hdr fd then option_map basic_of (onth pro k)
  else
    let i := k - hdr fd in
    if i < size c then obind (fun ai => tr f c i (asmi_i ai)) (onth c i)
    else if asm_fd_export fd then
      let j := i - size c in
      if j < size tail then option_map basic_of (onth tail j)
      else if j == size tail then Some (Machine.Iret xret)
      else None
    else None.

Definition jcode (a : addr) : option instr :=
  if region (asm_funcs p) 0 a is Some (f, fd, k) then code_at f fd k else None.

Definition in_prog (a : addr) : bool :=
  if region (asm_funcs p) 0 a is Some _ then true else false.

Lemma span_pos fd : (0 < span fd)%Z.
Proof. rewrite /span; lia. Qed.

Lemma find_fun_ge fs off f fd b : find_fun fs off f = Some (fd, b) -> (off <= b)%Z.
Proof.
  elim: fs off => [|[g gd] fs IH] off //=.
  case: eqP => _; first by move=> [_ <-]; lia.
  move=> /IH; have := span_pos gd; lia.
Qed.

Lemma find_fun_get fs off f :
  get_fundef fs f = if find_fun fs off f is Some (fd, _) then Some fd else None.
Proof.
  rewrite /get_fundef. elim: fs off => [|[g gd] fs IH] off //=.
  by case: eqP => _ //; apply: IH.
Qed.

Lemma region_find fs off f fd b k :
  find_fun fs off f = Some (fd, b) -> (0 <= k < span fd)%Z ->
  region fs off (b + k)%Z = Some (f, fd, Z.to_nat k).
Proof.
  elim: fs off => [|[g gd] fs IH] off //=.
  case: eqP => [-> [<- <-] Hk | _ Hf Hk].
  - have -> : ((off <=? off + k) && (off + k <? off + span gd))%Z = true.
    { apply/andP; split; [apply/Z.leb_le | apply/Z.ltb_lt]; lia. }
    by do 3 f_equal; lia.
  - have Hb := find_fun_ge Hf.
    have -> : ((off <=? b + k) && (b + k <? off + span gd))%Z = false.
    { apply/negbTE/negP => /andP [_ /Z.ltb_lt]; lia. }
    exact: IH Hf Hk.
Qed.

Lemma layout_found f fd :
  get_fundef (asm_funcs p) f = Some fd ->
  exists b, find_fun (asm_funcs p) 0 f = Some (fd, b) /\
    base f = b /\ forall i, layout f i = (b + Z.of_nat (hdr fd + i))%Z.
Proof.
  rewrite (find_fun_get _ 0) /base /layout.
  case: find_fun => [[fd' b]|] // [<-]. by exists b.
Qed.

Lemma layout_S f fd i :
  get_fundef (asm_funcs p) f = Some fd -> layout f i.+1 = (layout f i + 1)%Z.
Proof. move=> /layout_found [b [_ [_ H]]]. rewrite !H -?plusE; lia. Qed.

Lemma region_layout f fd i :
  get_fundef (asm_funcs p) f = Some fd ->
  (i <= size (asm_fd_body fd) + ftl fd)%nat ->
  region (asm_funcs p) 0 (layout f i) = Some (f, fd, hdr fd + i).
Proof.
  move=> Hf /leP Hi. have [b [Hb [_ ->]]] := layout_found Hf.
  rewrite (region_find (k := Z.of_nat (hdr fd + i)) Hb); first by rewrite Nat2Z.id.
  rewrite /span; rewrite -?plusE in Hi *; lia.
Qed.

Lemma layout_inj f fd i f' fd' i' :
  get_fundef (asm_funcs p) f = Some fd -> get_fundef (asm_funcs p) f' = Some fd' ->
  (i <= size (asm_fd_body fd) + ftl fd)%nat -> (i' <= size (asm_fd_body fd') + ftl fd')%nat ->
  layout f i = layout f' i' -> f = f' /\ i = i'.
Proof.
  move=> Hf Hf' Hi Hi' E.
  have := region_layout Hf Hi. rewrite E (region_layout Hf' Hi') => -[Ef Efd Ei].
  subst f' fd'. split => //. apply/eqP. by rewrite -(eqn_add2l (hdr fd)) Ei.
Qed.

Lemma region_base f fd k :
  get_fundef (asm_funcs p) f = Some fd -> (k < hdr fd)%nat ->
  region (asm_funcs p) 0 (base f + Z.of_nat k) = Some (f, fd, k).
Proof.
  move=> Hf /ltP Hk. have [b [Hb [-> _]]] := layout_found Hf.
  rewrite (region_find Hb); first by rewrite Nat2Z.id.
  rewrite /span; rewrite -?plusE in Hk *; lia.
Qed.

Lemma layout_base f fd :
  get_fundef (asm_funcs p) f = Some fd -> layout f 0 = (base f + Z.of_nat (hdr fd))%Z.
Proof. move=> /layout_found [b [_ [-> ->]]]. by rewrite addn0. Qed.

Lemma onth_size {T} (s : seq T) i x : onth s i = Some x -> (i < size s)%nat.
Proof. by elim: s i => [|y s IH] [|i] //= /IH. Qed.

Lemma onth_lt {T} (s : seq T) i : (i < size s)%nat -> exists x, onth s i = Some x.
Proof. elim: s i => [|y s IH] [|i] //=; [by exists y | exact: IH]. Qed.

Lemma onth_nth_eq {T} (s : seq T) i x x0 : onth s i = Some x -> nth x0 s i = x.
Proof. by elim: s i => [|y s IH] [|i] //= => [[<-] | /IH]. Qed.

Lemma jcode_body f fd i ai :
  get_fundef (asm_funcs p) f = Some fd -> onth (asm_fd_body fd) i = Some ai ->
  jcode (layout f i) = tr f (asm_fd_body fd) i (asmi_i ai).
Proof.
  move=> Hf Hi. have Hs := onth_size Hi.
  rewrite /jcode (region_layout Hf); last by rewrite -?plusE; apply/leP; move/ltP: Hs; lia.
  rewrite /code_at ltnNge leq_addr /= addKn Hs Hi. by [].
Qed.

Lemma jcode_pro f fd k :
  get_fundef (asm_funcs p) f = Some fd -> asm_fd_export fd -> (k < size pro)%nat ->
  jcode (base f + Z.of_nat k)%Z = option_map basic_of (onth pro k).
Proof.
  move=> Hf He Hk. have Hh : (k < hdr fd)%nat by rewrite /hdr He.
  by rewrite /jcode (region_base Hf Hh) /code_at Hh.
Qed.

Lemma jcode_tail f fd j :
  get_fundef (asm_funcs p) f = Some fd -> asm_fd_export fd -> (j < size tail)%nat ->
  jcode (layout f (size (asm_fd_body fd) + j)) = option_map basic_of (onth tail j).
Proof.
  move=> Hf He Hj.
  rewrite /jcode (region_layout Hf); last by rewrite /ftl He -?plusE; apply/leP; move/ltP: Hj; lia.
  rewrite /code_at ltnNge leq_addr /= addKn ltnNge leq_addr /= He addKn Hj. by [].
Qed.

Lemma jcode_exit f fd :
  get_fundef (asm_funcs p) f = Some fd -> asm_fd_export fd ->
  jcode (layout f (size (asm_fd_body fd) + size tail)) = Some (Machine.Iret xret).
Proof.
  move=> Hf He.
  rewrite /jcode (region_layout Hf); last by rewrite /ftl He leq_add2l.
  rewrite /code_at ltnNge leq_addr /= addKn ltnNge leq_addr /= He addKn ltnn eqxx. by [].
Qed.

Definition is_lbl (ai : asm_i_r) : bool := if ai is LABEL _ _ then true else false.

Definition wf_js (s : asm_state) : Prop :=
  exists fd, get_fundef (asm_funcs p) (asm_f s) = Some fd /\ asm_c s = asm_fd_body fd /\
    (asm_ip s <= size (asm_c s))%nat.

Definition at_pos (s : asm_state) (a : addr) : Prop :=
  a = layout (asm_f s) (asm_ip s) \/
  exists j ai, asm_ip s = j.+1 /\ onth (asm_c s) j = Some ai /\ is_lbl (asmi_i ai) /\
    a = layout (asm_f s) j.

Definition corr (s : asm_state) (t : mstate) : Prop :=
  wf_js s /\ Machine.dat t = asm_m s /\ at_pos s (Machine.pc t).

Lemma find_label_spec lbl c j :
  find_label lbl c = ok j ->
  (j < size c)%nat /\ exists ai, onth c j = Some ai /\ is_lbl (asmi_i ai).
Proof.
  rewrite /find_label. case: ifP => // Hj [<-]. split => //.
  have [ai Hai] := onth_lt Hj. exists ai. split => //.
  have Hh : has (is_label lbl) c by rewrite has_find.
  have := nth_find ai Hh. rewrite (onth_nth_eq ai Hai) /is_label /is_lbl.
  by case: (asmi_i ai).
Qed.

Lemma eval_JMP_spec rl s s' :
  eval_JMP p rl s = ok s' ->
  asm_m s' = asm_m s /\ static_tgt rl = Some (land s') /\ wf_js s' /\
  exists j ai, asm_ip s' = j.+1 /\ onth (asm_c s') j = Some ai /\ is_lbl (asmi_i ai).
Proof.
  case: rl => f' lbl. rewrite /eval_JMP /static_tgt.
  case Hf: get_fundef => [fd'|] //. case Hl: find_label => [j|] //= [<-] /=.
  have [Hj [ai [Hai Hlb]]] := find_label_spec Hl.
  split => //. split => //. split; last by exists j, ai.
  by exists fd'.
Qed.

Definition is_ctl (ai : asm_i_r) : bool :=
  match ai with
  | JMP _ | JMPI _ | Jcc _ _ | JAL _ _ | CALL _ | POPPC => true
  | _ => false
  end.

Lemma tr_data f c i ai :
  ~~ is_ctl ai ->
  tr f c i ai =
  Some (Machine.Ibasic (fun m => if eval_instr p ai (jst f c i m) is Ok s' then asm_m s'
                                  else fb_dat (layout f i) m) (leak ai)).
Proof. by case: ai. Qed.

Lemma eval_data ai s s1 :
  ~~ is_ctl ai -> eval_instr p ai s = ok s1 ->
  asm_f s1 = asm_f s /\ asm_c s1 = asm_c s /\ asm_ip s1 = (asm_ip s).+1.
Proof.
  case: ai => [|k l|d l|rl|a|l ct|d rl|rl||o args|o|ty a|z a] //= _.
  1,2: by move=> [<-].
  - by case: encode_label => // ? [<-].
  - by t_xrbindP => ? _ <-.
  - by t_xrbindP => ? _ <-.
  - by move=> [<-].
  - by move=> [<-].
Qed.

Lemma eval_JMPI_inv arg s s1 :
  eval_instr p (JMPI arg) s = ok s1 -> exists rl, eval_JMP p rl s = ok s1.
Proof. rewrite /=. t_xrbindP => ????. case: decode_label => // rl h. by exists rl. Qed.

Lemma eval_CALL_inv rl s s1 :
  eval_instr p (CALL rl) s = ok s1 -> exists s0, eval_JMP p rl s0 = ok s1.
Proof.
  rewrite /=. case: return_address_from => // ra. t_xrbindP => s0 _ h.
  by exists (st_veneer s0).
Qed.

Lemma eval_JAL_inv d rl s s1 :
  eval_instr p (JAL d rl) s = ok s1 -> exists s0, eval_JMP p rl s0 = ok s1.
Proof. rewrite /=. case: return_address_from => // ra h. by eexists; exact h. Qed.

Lemma eval_POPPC_inv s s1 :
  eval_instr p POPPC s = ok s1 -> exists s0 rl, eval_JMP p rl s0 = ok s1.
Proof.
  rewrite /=. t_xrbindP => -[s0 dst] _. case: decode_label => // rl h.
  by exists s0, rl.
Qed.

Lemma eval_Jcc_inv lbl ct s s1 :
  eval_instr p (Jcc lbl ct) s = ok s1 ->
  exists b, eval_cond_mem s ct = ok b /\ asm_m s1 = asm_m s /\ asm_f s1 = asm_f s /\
    asm_c s1 = asm_c s /\
    (if b then exists j, find_label lbl (asm_c s) = ok j /\ asm_ip s1 = j.+1
     else asm_ip s1 = (asm_ip s).+1).
Proof.
  rewrite /= /eval_Jcc. t_xrbindP => b Hb H. exists b. split => //.
  case: b Hb H => Hb.
  - t_xrbindP => j Hj <- /=. split => //. split => //. split => //. by exists j.
  - by move=> [<-].
Qed.

Lemma tr_outcome f fd i ai0 ti m s1 :
  get_fundef (asm_funcs p) f = Some fd ->
  onth (asm_fd_body fd) i = Some ai0 ->
  tr f (asm_fd_body fd) i (asmi_i ai0) = Some ti ->
  eval_instr p (asmi_i ai0) (jst f (asm_fd_body fd) i m) = ok s1 ->
  wf_js s1 /\ exists a, Machine.outcome ti (layout f i) m = (a, asm_m s1) /\ at_pos s1 a.
Proof.
  move=> Hf Hi Htr E. have Hs := onth_size Hi.
  have lagging : forall rl s0, eval_JMP p rl s0 = ok s1 ->
      wf_js s1 /\ at_pos s1 (land_ret s1).
  { move=> rl s0 /eval_JMP_spec [_ [_ [Hwf [j [ai [Ej [Hj Hl]]]]]]].
    split => //. right. exists j, ai. by rewrite /land_ret Ej. }
  have exact : forall rl s0, eval_JMP p rl s0 = ok s1 -> wf_js s1 /\ at_pos s1 (land s1).
  { move=> rl s0 /eval_JMP_spec [_ [_ [Hwf _]]]. split => //. by left. }
  case Hc: (is_ctl (asmi_i ai0)).
  2: { rewrite tr_data ?Hc // in Htr. move: Htr => [<-] /=. rewrite E.
       have [Ef [Ec Eip]] := eval_data (negbT Hc) E.
       split.
       - exists fd. rewrite Ef Ec Eip /=. by do 2 split => //.
       - exists (layout f i + 1)%Z. split => //. left. by rewrite Ef Eip /= (layout_S _ Hf). }
  move: Htr E Hc. case: (asmi_i ai0) => //=.
  -
    move=> rl. case Hst: (static_tgt rl) => [t|] //= [<-] E _.
    have [Em [Est [Hwf _]]] := eval_JMP_spec (E : eval_JMP p rl _ = ok s1).
    rewrite Hst in Est. move: Est => [->]. split => //. exists (land s1).
    rewrite Em /=. split => //. by left.
  -
    move=> arg. case: (jmpi_ret arg) => -[<-] E _ /=; rewrite E.
    + have [rl Hrl] := eval_JMPI_inv E. have [Hwf Hp] := lagging _ _ Hrl.
      split => //. by exists (land_ret s1).
    + have [rl Hrl] := eval_JMPI_inv E. have [Hwf Hp] := exact _ _ Hrl.
      have [Em _] := eval_JMP_spec Hrl.
      split => //. exists (land s1). by rewrite Em.
  -
    move=> lbl ct. case Hl: find_label => [j|] //= [<-] E _ /=.
    have [b [Hb [Em [Ef [Ec Eip]]]]] := eval_Jcc_inv E.
    have Hb' : eval_cond_mem m ct = ok b := Hb. rewrite Hb'.
    rewrite /= in Ef Ec Em.
    have [Hj _] := find_label_spec Hl.
    have Hwf : forall k, (k <= size (asm_fd_body fd))%nat -> asm_ip s1 = k -> wf_js s1.
    { move=> k Hk Ek. exists fd. rewrite Ef Ec Ek. by split. }
    case: b Hb Hb' Eip => _ _ /= Eip.
    + move: Eip => [j' [Hj' Eip]]. rewrite Hl in Hj'. move: Hj' => [Ejj]. subst j'.
      split; first exact: (Hwf j.+1 Hj Eip).
      exists (layout f j.+1). split; first by rewrite Em. left. by rewrite Ef Eip.
    + split; first exact: (Hwf i.+1 Hs Eip).
      exists (layout f i + 1)%Z. split; first by rewrite Em.
      left. by rewrite Ef Eip (layout_S _ Hf).
  -
    move=> d rl. case Hst: (static_tgt rl) => [t|] //= [<-] E _ /=. rewrite E.
    have [s0 Hrl] := eval_JAL_inv E. have [_ [Est _]] := eval_JMP_spec Hrl.
    have [Hwf Hp] := exact _ _ Hrl.
    rewrite Hst in Est. move: Est => [->]. split => //. by exists (land s1).
  -
    move=> rl. case Hst: (static_tgt rl) => [t|] //= [<-] E _ /=. rewrite E.
    have [s0 Hrl] := eval_CALL_inv E. have [_ [Est _]] := eval_JMP_spec Hrl.
    have [Hwf Hp] := exact _ _ Hrl.
    rewrite Hst in Est. move: Est => [->]. split => //. by exists (land s1).
  -
    move=> [<-] E _ /=. rewrite E.
    have [s0 [rl Hrl]] := eval_POPPC_inv E. have [Hwf Hp] := lagging _ _ Hrl.
    split => //. by exists (land_ret s1).
Qed.

(* Every Jcc of [p] has its label, a property of the code alone. A Jcc
   whose label is missing has no translation, so the machine is stuck
   there, while Jasmin still steps when its branch is not taken. *)
Definition labels_ok : Prop :=
  forall f fd i ai lbl ct, get_fundef (asm_funcs p) f = Some fd ->
    onth (asm_fd_body fd) i = Some ai -> asmi_i ai = Jcc lbl ct ->
    exists j, find_label lbl (asm_fd_body fd) = ok j.

Lemma tr_some f fd i ai0 m s1 :
  labels_ok ->
  get_fundef (asm_funcs p) f = Some fd -> onth (asm_fd_body fd) i = Some ai0 ->
  eval_instr p (asmi_i ai0) (jst f (asm_fd_body fd) i m) = ok s1 ->
  exists ti, tr f (asm_fd_body fd) i (asmi_i ai0) = Some ti.
Proof.
  move=> Hlab Hf Hi. case Hc: (is_ctl (asmi_i ai0)).
  2: by rewrite tr_data ?Hc //; eexists.
  have Hlab' := Hlab f fd i ai0. move: Hlab' Hc. case: (asmi_i ai0) => //=.
  - move=> rl _ _ E. have [_ [-> _]] := eval_JMP_spec (E : eval_JMP p rl _ = ok s1). by eexists.
  - move=> arg _ _ _. by case: jmpi_ret; eexists.
  - move=> lbl ct H _ _. have [j ->] := H lbl ct Hf Hi erefl. by eexists.
  - move=> d rl _ _ /eval_JAL_inv [s0 /eval_JMP_spec [_ [-> _]]]. by eexists.
  - move=> rl _ _ /eval_CALL_inv [s0 /eval_JMP_spec [_ [-> _]]]. by eexists.
  - by eexists.
Qed.

Theorem sim_step inL cap js t d t' o js' :
  wf_js js -> Machine.pc t = layout (asm_f js) (asm_ip js) -> Machine.dat t = asm_m js ->
  fetch_and_eval p js = ok js' ->
  Machine.step jcode inL cap t d = Some (t', o) -> Machine.ms t' = false ->
  corr js' t'.
Proof.
  case: js => m f c ip [fd [Hf [Ec _]]] Hpc Hdat. rewrite /= in Hf Ec Hpc Hdat. subst c.
  rewrite /fetch_and_eval /=. case Hi: onth => [ai0|] // E Hstep Hms.
  have Hj := jcode_body Hf Hi. rewrite -Hpc in Hj.
  case Hti: (tr f (asm_fd_body fd) ip (asmi_i ai0)) Hj => [ti|] Hj; last first.
  { move: Hstep. by rewrite /Machine.step Hj. }
  have Ho := Machine.step_outcome jcode inL cap t d t' o ti Hj Hstep Hms.
  have [Hwf [a [Hout Hp]]] := tr_outcome Hf Hi Hti E.
  rewrite Hpc Hdat Hout in Ho. move: Ho => [Ea Ed].
  split => //. split => //. by rewrite Ea.
Qed.

Theorem sim_step_dstep inL cap js t js' :
  labels_ok ->
  wf_js js -> Machine.pc t = layout (asm_f js) (asm_ip js) -> Machine.dat t = asm_m js ->
  Machine.ms t = false ->
  fetch_and_eval p js = ok js' ->
  exists t' o, Machine.step jcode inL cap t Dstep = Some (t', o) /\
    Machine.dat t' = asm_m js' /\ (Machine.ms t' = false -> corr js' t').
Proof.
  move=> Hlab. case: js => m f c ip [fd [Hf [Ec _]]] Hpc Hdat Hms. rewrite /= in Hf Ec Hpc Hdat. subst c.
  rewrite /fetch_and_eval /=. case Hi: onth => [ai0|] // E.
  have [ti Hti] := tr_some Hlab Hf Hi E.
  have Hj := jcode_body Hf Hi. rewrite Hti -Hpc in Hj.
  have [Hwf [a [Hout Hp]]] := tr_outcome Hf Hi Hti E.
  have [t' [o [Hs [Hd Hc]]]] := Machine.outcome_step jcode inL cap t ti Hj Hms.
  rewrite Hpc Hdat Hout /= in Hd Hc.
  exists t', o. split => //. split => // Hm'. split => //. split => //. by rewrite (Hc Hm').
Qed.

Lemma jcode_wf : Machine.code_wf eq jcode.
Proof. move=> a i _. case: i => /= *; by subst. Qed.

Section RUN.

Variables (fn : funname) (fd : asm_fundef).
Hypothesis Hfd : get_fundef (asm_funcs p) fn = Some fd.

Definition endpc : funname * nat := (fn, size (asm_fd_body fd)).

Lemma asmsem_end n js js' :
  (asm_f js, asm_ip js) = endpc -> asmsem_body_n p endpc n js = ok (inr js') -> js' = js.
Proof.
  move=> E. rewrite asmsem_body_nE /asmsem_body E eqxx /=.
  by case: n => [|n] [->].
Qed.

Lemma asmsem_next n js js' :
  (asm_f js, asm_ip js) <> endpc -> asmsem_body_n p endpc n js = ok (inr js') ->
  exists n1 js1, n = n1.+1 /\ fetch_and_eval p js = ok js1 /\
    asmsem_body_n p endpc n1 js1 = ok (inr js').
Proof.
  move=> Hne. rewrite asmsem_body_nE /asmsem_body.
  case: eqP => [E | _]; first by case: Hne; rewrite E.
  case Hf: fetch_and_eval => [js1|] //=. case: n => [|n1] //= H. by exists n1, js1.
Qed.

Lemma asmsem_final n js js' :
  asmsem_body_n p endpc n js = ok (inr js') -> (asm_f js', asm_ip js') = endpc.
Proof.
  elim: n js => [|n IH] js.
  all: case: (boolP ((asm_f js, asm_ip js) == endpc)) => /eqP E.
  1,3: by move=> /(asmsem_end E) ->.
  all: move=> /(asmsem_next E) [n1 [js1 [En [_ H]]]].
  - by [].
  - case: En => En. subst n1. exact: IH H.
Qed.

Lemma asmsem_det n1 n2 js a b :
  asmsem_body_n p endpc n1 js = ok (inr a) -> asmsem_body_n p endpc n2 js = ok (inr b) ->
  a = b.
Proof.
  elim: n1 n2 js => [|n1 IH] n2 js H1 H2.
  all: case: (boolP ((asm_f js, asm_ip js) == endpc)) => /eqP E;
    first by rewrite (asmsem_end E H1) (asmsem_end E H2).
  - by have [? [? [? _]]] := asmsem_next E H1.
  - have [k1 [j1 [Ek1 [F1 R1]]]] := asmsem_next E H1.
    have [k2 [j2 [Ek2 [F2 R2]]]] := asmsem_next E H2.
    case: Ek1 => Ek1. subst k1 n2. rewrite F1 in F2. case: F2 => F2. subst j2.
    exact: IH R1 R2.
Qed.

Variable x : addr.
Hypothesis Hx : forall f fd' i, get_fundef (asm_funcs p) f = Some fd' ->
  (i <= size (asm_fd_body fd'))%nat -> (f, i) <> endpc -> layout f i <> x.
Hypothesis Hlab : labels_ok.
Variables (inL : addr -> bool) (cap : nat).

Definition corr_exact (js : asm_state) (t : mstate) : Prop :=
  wf_js js /\ Machine.dat t = asm_m js /\ Machine.pc t = layout (asm_f js) (asm_ip js).

Local Notation crun := (Machine.crun jcode inL cap x).

Lemma lag_step js t :
  corr js t -> Machine.ms t = false ->
  exists j0 t0, corr_exact js t0 /\ Machine.ms t0 = false /\
    forall k, crun t (j0 + k) = crun t0 k.
Proof.
  move=> [Hwf [Hd [Hp | [j [ai [Eip [Hj [Hl Hp]]]]]]]] Hm.
  - by exists 0, t.
  - case: js Hwf Hd Eip Hj Hp => m f cc ip [fd' [Hf [Ec Hle]]] /= Hd Eip Hj Hp.
    rewrite /= in Hf Ec Hle. subst cc ip.
    have Hs := onth_size Hj.
    have Hjc := jcode_body Hf Hj.
    move: Hl Hjc. case Ea: (asmi_i ai) => [|lk ll|||||||||||] //= _ Hjc.
    set t1 := Machine.mkState (Machine.pc t + 1)%Z m false (Machine.rsb t).
    have Hs1 : Machine.step jcode inL cap t Dstep = Some (t1, [::]).
    { rewrite -Hp in Hjc. by rewrite /Machine.step Hjc /= Hd Hm. }
    have Hpx : Machine.pc t <> x.
    { rewrite Hp. apply: (Hx Hf); first by apply: ltnW.
      move=> [Ef Ej]. subst f. rewrite Hfd in Hf. case: Hf => Hf. subst fd'.
      by rewrite Ej ltnn in Hs. }
    exists 1, t1. split; last split => //.
    + split; first by exists fd'.
      split => //=. by rewrite (layout_S _ Hf) Hp.
    + move=> k. exact: Machine.crun_step jcode inL cap x t k t1 [::] Hpx Hm Hs1.
Qed.

Theorem body_path n : forall js t js',
  asmsem_body_n p endpc n js = ok (inr js') -> corr js t -> Machine.ms t = false ->
  exists j, crun t j = Some None \/
    exists te, corr_exact js' te /\ Machine.ms te = false /\
      forall k, crun t (j + k) = crun te k.
Proof.
  elim: n => [|n IH] js t js' Hrun Hc Hm;
    have [j0 [t0 [[Hwf [Hd Hp]] [Hm0 Hk0]]]] := lag_step Hc Hm;
    (case: (boolP ((asm_f js, asm_ip js) == endpc)) => /eqP E;
     [ exists j0; right; exists t0; rewrite (asmsem_end E Hrun); by split | ]).
  - by have [? [? [? _]]] := asmsem_next E Hrun.
  - have [n1 [js1 [En [Hf1 Hr1]]]] := asmsem_next E Hrun. case: En => En. subst n1.
    have [t1 [o [Hs1 [Hd1 Hc1]]]] := sim_step_dstep inL cap Hlab Hwf Hp Hd Hm0 Hf1.
    have Hpx : Machine.pc t0 <> x.
    { rewrite Hp. have [fd' [Hf' [Ec' Hle]]] := Hwf.
      apply: (Hx Hf'); [by rewrite -Ec' | exact E]. }
    have Hstep : forall k, crun t0 k.+1 = crun t1 k.
    { move=> k. exact: Machine.crun_step jcode inL cap x t0 k t1 o Hpx Hm0 Hs1. }
    case Hm1: (Machine.ms t1).
    + exists (j0 + 1). left. rewrite Hk0 Hstep. exact: Machine.crun_ms.
    + have [j1 [Hl | [te [Hte [Hmte Hkte]]]]] := IH js1 t1 js' Hr1 (Hc1 Hm1) Hm1.
      * exists (j0 + j1.+1). left. by rewrite Hk0 Hstep.
      * exists (j0 + j1.+1). right. exists te. split => //. split => //. move=> k.
        by rewrite -addnA addSn Hk0 Hstep Hkte.
Qed.

Definition apply_basics (l : seq ((asmmem -> asmmem) * (asmmem -> seq obs))) (m : asmmem)
  : asmmem := foldl (fun m ul => ul.1 m) m l.

Lemma crun_basics l : forall t k,
  (forall j, (j < size l)%nat ->
     jcode (Machine.pc t + Z.of_nat j)%Z = option_map basic_of (onth l j)) ->
  (forall j, (j < size l)%nat -> (Machine.pc t + Z.of_nat j)%Z <> x) ->
  Machine.ms t = false ->
  crun t (size l + k) =
  crun (Machine.mkState (Machine.pc t + Z.of_nat (size l))%Z
          (apply_basics l (Machine.dat t)) false (Machine.rsb t)) k.
Proof.
  elim: l => [|ul l IH] t k Hc Hn Hm.
  - case: t Hc Hn Hm => pt dt mt rt /= _ _ ->. by rewrite Z.add_0_r.
  - have Hc0 := Hc 0 erefl. rewrite Z.add_0_r /= in Hc0.
    have Hn0 := Hn 0 erefl. rewrite Z.add_0_r in Hn0.
    set t1 := Machine.mkState (Machine.pc t + 1)%Z (ul.1 (Machine.dat t)) false
                (Machine.rsb t).
    have Hs : Machine.step jcode inL cap t Dstep = Some (t1, ul.2 (Machine.dat t)).
    { by rewrite /Machine.step Hc0 /= Hm. }
    have -> : (size (ul :: l) + k = (size l + k).+1)%nat by [].
    rewrite (Machine.crun_step jcode inL cap x t (size l + k) t1 _ Hn0 Hm Hs).
    have Hc1 : forall j, (j < size l)%nat ->
        jcode (Machine.pc t1 + Z.of_nat j)%Z = option_map basic_of (onth l j).
    { move=> j Hj. have := Hc j.+1 Hj. rewrite /=.
      by have -> : (Machine.pc t + Z.of_nat j.+1 = Machine.pc t + 1 + Z.of_nat j)%Z by lia. }
    have Hn1 : forall j, (j < size l)%nat -> (Machine.pc t1 + Z.of_nat j)%Z <> x.
    { move=> j Hj. have := Hn j.+1 Hj. rewrite /=.
      by have -> : (Machine.pc t + Z.of_nat j.+1 = Machine.pc t + 1 + Z.of_nat j)%Z by lia. }
    rewrite (IH t1 k Hc1 Hn1 erefl) /=.
    by have -> : (Machine.pc t + 1 + Z.of_nat (size l) = Machine.pc t + Z.of_nat (size l).+1)%Z
      by lia.
Qed.

End RUN.

Lemma layout_add f fd i j :
  get_fundef (asm_funcs p) f = Some fd -> layout f (i + j) = (layout f i + Z.of_nat j)%Z.
Proof. move=> /layout_found [b [_ [_ H]]]. rewrite !H -?plusE; lia. Qed.

Section EXPORT.

Variables (fn : funname) (fd : asm_fundef).
Hypothesis Hfd : get_fundef (asm_funcs p) fn = Some fd.
Hypothesis Hexp : asm_fd_export fd.
Hypothesis Hlab : labels_ok.
Variables (inL : addr -> bool) (cap : nat).
Hypothesis HinL : forall a, jcode a <> None -> inL a = true.

Definition x_exit_j : addr := layout fn (size (asm_fd_body fd) + size tail).

Definition m0_of (t : mstate) : asmmem := apply_basics pro (Machine.dat t).

Definition jentry (m : asmmem) : asm_state := jst fn (asm_fd_body fd) 0 m.

(* Box fields that this embedding does not determine. They matter only for
   [H_sct] and for the labeling conditions. *)
Variable B : addr -> bool.
Variable pre : mstate -> bool.
Variable pub : mstate -> seq Z.
Variable xleak : seq Z -> seq Boundary.directive -> seq obs.
Variable xlen : seq Z -> seq Boundary.directive -> nat.
Variable xok : seq Z -> seq Boundary.directive -> bool.

Definition good (t : mstate) : bool :=
  Z.eqb (Machine.pc t) (base fn) && ~~ Machine.ms t &&
  (if Machine.rsb t is [::] then true else false) && pre t.

Local Notation icode := (Machine.isolated jcode inL).
Local Notation crun := (Machine.crun icode inL cap x_exit_j).

(* [settles_of_term] proves [settles] from Jasmin's termination. *)
Variable settles : forall t, good t = true -> exists n, crun t n <> None.

Definition jexport : Machine.export asmmem :=
  Machine.mkExport (base fn) x_exit_j B pre pub xleak xlen xok
    (Machine.arrival icode inL cap x_exit_j good settles).

Theorem tseq_jexport : Machine.tseq eq jcode inL cap jexport.
Proof.
  apply: (Machine.tseq_arrival eq jcode inL cap jexport good settles) => //.
  move=> t /= Hpc Hm Hr Hp. by rewrite /good Hpc Z.eqb_refl Hm Hr Hp.
Qed.

(* With Leibniz equality on [asmmem], equivalent states are equal. So
   both side conditions of [Machine.sct_transfer] on this equivalence
   hold: [jcode_wf] above for the code, and [jexport_proper] for the
   export. *)
Lemma seqv_eq (t1 t2 : mstate) : Machine.seqv eq t1 t2 -> t1 = t2.
Proof.
  case: t1 => p1 d1 m1 r1. case: t2 => p2 d2 m2 r2.
  rewrite /Machine.seqv /= => -[-> [-> [-> ->]]]. by [].
Qed.

Lemma jexport_proper : Machine.x_proper eq jexport.
Proof. move=> t1 t2 /seqv_eq <-. by repeat split. Qed.

Lemma icode_jcode a : icode a = jcode a.
Proof.
  rewrite /Machine.isolated. case E: (jcode a) => [i|]; last by case: inL.
  by rewrite HinL ?E.
Qed.

Lemma hx_exit f fd' i :
  get_fundef (asm_funcs p) f = Some fd' -> (i <= size (asm_fd_body fd'))%nat ->
  (f, i) <> endpc fn fd -> layout f i <> x_exit_j.
Proof.
  move=> Hf Hi Hne E.
  have R1 := region_layout Hf (leq_trans Hi (leq_addr _ _)).
  have R2 : (size (asm_fd_body fd) + size tail <= size (asm_fd_body fd) + ftl fd)%nat.
  { by rewrite /ftl Hexp leq_add2l. }
  have := region_layout Hfd R2. rewrite -/x_exit_j -E R1 => -[Ef Efd Ei].
  subst f fd'. apply: Hne. rewrite /endpc. f_equal.
  move/eqP: Ei. rewrite eqn_add2l => /eqP Ei.
  apply/eqP. rewrite eqn_leq Hi /= Ei. exact: leq_addr.
Qed.

Theorem export_path t n js' :
  good t = true ->
  asmsem_body_n p (endpc fn fd) n (jentry (m0_of t)) = ok (inr js') ->
  exists N, crun t N = Some None \/
    exists te, crun t N = Some (Some te) /\
      Machine.dat te = apply_basics tail (asm_m js').
Proof.
  move=> Hg Hrun.
  have Hcr : forall n s, crun s n = Machine.crun jcode inL cap x_exit_j s n.
  { move=> k s. exact: Machine.crun_code_ext icode_jcode k s. }
  move: Hg Hrun. case: t => pt dt mt rt. rewrite /good /=.
  case/andP => /andP [/andP [/Z.eqb_eq Hpt Hmt] Hrt] _ Hrun.
  rewrite /m0_of /= in Hrun.
  move: Hmt Hrt. case: mt => // _. case: rt => // _. subst pt.
  have Hh : hdr fd = size pro by rewrite /hdr Hexp.
  have Hpro : forall k, Machine.crun jcode inL cap x_exit_j
                (Machine.mkState (base fn) dt false [::]) (size pro + k) =
              Machine.crun jcode inL cap x_exit_j
                (Machine.mkState (layout fn 0) (m0_of (Machine.mkState (base fn) dt false [::]))
                   false [::]) k.
  { move=> k. rewrite (crun_basics _ _ _ _ _) /=.
    - by rewrite (layout_base Hfd) Hh.
    - move=> j Hj. exact: jcode_pro Hfd Hexp Hj.
    - move=> j Hj E.
      have Hj' : (j < hdr fd)%nat by rewrite Hh.
      have := region_base Hfd Hj'. rewrite E /x_exit_j (region_layout Hfd).
      + move=> [Ej]. move/ltP: Hj'. rewrite -Ej -?plusE; lia.
      + by rewrite /ftl Hexp leq_add2l.
    - by []. }
  set tb := Machine.mkState (layout fn 0) (m0_of (Machine.mkState (base fn) dt false [::]))
              false [::].
  have Hcb : corr (jentry (m0_of (Machine.mkState (base fn) dt false [::]))) tb.
  { split; [by exists fd | split => //]. by left. }
  have [j1 [Hl | [te [[Hwf [Hd Hp]] [Hmte Hkte]]]]] :=
    body_path Hfd hx_exit Hlab inL cap Hrun Hcb erefl.
  { exists (size pro + j1). left. by rewrite Hcr Hpro. }
  have [Ef Eip] : asm_f js' = fn /\ asm_ip js' = size (asm_fd_body fd).
  { by case: (asmsem_final Hrun). }
  rewrite Ef Eip in Hp.
  have Htl : forall k, Machine.crun jcode inL cap x_exit_j te (size tail + k) =
                       Machine.crun jcode inL cap x_exit_j
                         (Machine.mkState x_exit_j (apply_basics tail (asm_m js')) false
                            (Machine.rsb te)) k.
  { move=> k. rewrite (crun_basics _ _ _ _ _) /=.
    - by rewrite Hp Hd /x_exit_j (layout_add _ _ Hfd).
    - move=> j Hj. rewrite Hp -(layout_add _ _ Hfd). exact: jcode_tail Hfd Hexp Hj.
    - move=> j Hj. rewrite Hp -(layout_add _ _ Hfd) => E.
      have R1 : (size (asm_fd_body fd) + j <= size (asm_fd_body fd) + ftl fd)%nat.
      { rewrite /ftl Hexp leq_add2l. by apply: ltnW; apply: (leq_trans Hj). }
      have R2 : (size (asm_fd_body fd) + size tail <= size (asm_fd_body fd) + ftl fd)%nat.
      { by rewrite /ftl Hexp leq_add2l. }
      have := region_layout Hfd R1. rewrite E /x_exit_j (region_layout Hfd R2).
      move=> [/eqP]. rewrite !eqn_add2l => /eqP Ej. by rewrite Ej ltnn in Hj.
    - exact: Hmte. }
  exists (size pro + (j1 + (size tail + 0))). right.
  exists (Machine.mkState x_exit_j (apply_basics tail (asm_m js')) false (Machine.rsb te)).
  split => //.
  rewrite Hcr Hpro Hkte Htl Machine.crun_eq /= Z.eqb_refl. by [].
Qed.

Theorem settles_of_term :
  (forall t, good t = true ->
     exists n js', asmsem_body_n p (endpc fn fd) n (jentry (m0_of t)) = ok (inr js')) ->
  forall t, good t = true -> exists n, crun t n <> None.
Proof.
  move=> Hterm t Hg. have [n [js' H]] := Hterm t Hg.
  have [N [HN | [te [HN _]]]] := export_path Hg H; by exists N; rewrite HN.
Qed.

(* Second layer of the proof outline in Appendix A of the paper. *)
Theorem export_post_data t n js' :
  good t = true ->
  asmsem_body_n p (endpc fn fd) n (jentry (m0_of t)) = ok (inr js') ->
  (exists N, crun t N = Some None) \/
  (Machine.dat (Machine.x_post jexport t) = apply_basics tail (asm_m js') /\
   Machine.pc (Machine.x_post jexport t) = x_exit_j /\
   Machine.ms (Machine.x_post jexport t) = false).
Proof.
  move=> Hg H. have [N [HN | [te [HN Hd]]]] := export_path Hg H; first by left; exists N.
  right. have -> : Machine.x_post jexport t = te
    := Machine.arrival_crun icode inL cap x_exit_j good settles t N te Hg HN.
  have [Hp Hm] := Machine.crun_arrived icode inL cap x_exit_j N t te HN. by [].
Qed.

Theorem export_run_data t n js' D t' D' :
  good t = true ->
  asmsem_body_n p (endpc fn fd) n (jentry (m0_of t)) = ok (inr js') ->
  snd (Machine.run_until icode inL cap x_exit_j t D) = Some (t', D') ->
  Machine.dat t' = apply_basics tail (asm_m js').
Proof.
  move=> Hg H Hrun.
  have [k Hk] := Machine.run_until_crun icode inL cap x_exit_j D t t' D' Hrun.
  have [N [HN | [te [HN Hd]]]] := export_path Hg H.
  - by have := Machine.crun_det icode inL cap x_exit_j k N t _ _ Hk HN.
  - have := Machine.crun_det icode inL cap x_exit_j k N t _ _ Hk HN. by case=> ->.
Qed.

(* [post_link ideal] states that whenever Jasmin's run of the body from
   the data after the header terminates, [ideal] relates its final state
   to that data. PostLink.v proves it from Jasmin's compiler theorem
   [it_compile_prog_to_asm_ideal_regsP] in compiler/it_compiler_proof.v,
   for an [ideal] that includes [full_post] and [ideal_regs], namely
   [PostLink.jideal]. That theorem is about Jasmin's ITree semantics of
   an export call, which runs its body from the same state [jentry m0].
   It applies to an [m0] that matches a source state satisfying
   [full_pre]. So [pre] must imply that [m0_of t] matches such a source
   state. This condition links the box's precondition to Jasmin's. *)
Definition post_link (ideal : asmmem -> asmmem -> Prop) : Prop :=
  forall t n js', good t = true ->
    asmsem_body_n p (endpc fn fd) n (jentry (m0_of t)) = ok (inr js') ->
    ideal (m0_of t) (asm_m js').

(* With PostLink.v's [ideal], this result gives cleared registers and fixed
   flags, as [Unwinding.post_shape] requires. *)
Corollary x_post_ideal ideal t n js' :
  post_link ideal -> good t = true ->
  asmsem_body_n p (endpc fn fd) n (jentry (m0_of t)) = ok (inr js') ->
  (exists N, crun t N = Some None) \/
  exists m', ideal (m0_of t) m' /\
    Machine.dat (Machine.x_post jexport t) = apply_basics tail m'.
Proof.
  move=> Hlink Hg H. case: (export_post_data Hg H) => [Hl | [Hd _]]; first by left.
  right. exists (asm_m js'). split => //. exact: Hlink Hg H.
Qed.

End EXPORT.

(* On x86-64, in pp_x86.ml, an export has no header and no tail. Its exit
   is [ret], which pops the return address and observes the address of
   its slot. If that read fails, the contract gives the target by
   [fbr]. *)
Definition x86_xret (fbr : asmmem -> addr) (m : asmmem) : addr * asmmem * seq obs :=
  let sp : pointer := asm_reg m ad_rsp in
  let m' := mem_write_reg MSB_CLEAR ad_rsp (sp + wrepr Uptr (wsize_size Uptr))%R m in
  let t := if read (asm_mem m) Aligned sp reg_size is Ok v then wunsigned v else fbr m in
  (t, m', [:: oaddr sp]).

(* On ARMv8-A, in pp_arm_v8a.ml:153-162, with [lr] the link register
   x30, Jasmin's printer adds a header [str x30, [sp, #-16]!], a tail
   [ldr x30, [sp], #16] and an exit [ret].
   - Header [arm_pro]. It stores the word in x30 at sp - 16, aligned and
     [reg_size] bytes wide, then sets sp to sp - 16. It observes the
     address of the store.
   - Tail [arm_tail]. It loads x30 from sp, aligned and [reg_size] bytes
     wide, then sets sp to sp + 16. It writes no memory and observes the
     address of the load.
   - Exit [arm_xret]. It returns to the address in x30.
   Where an access fails, the contract supplies only its missing result,
   as in [x86_xret]. That result is the memory after a failed store,
   [fbm], or the word of a failed load, [fbr]. In every case, sp is
   updated as printed. A fallback for the whole data, like [fb_dat] for a
   body instruction, would let the header and the tail write any
   register, and no frame condition would hold, by
   [ArmFrame.whole_fallback_not_frame]. *)
Definition set_mem (mm : mem) (m : asmmem) : asmmem :=
  {| asm_rip := asm_rip m; asm_scs := asm_scs m; asm_mem := mm;
     asm_reg := asm_reg m; asm_regx := asm_regx m; asm_xreg := asm_xreg m;
     asm_flag := asm_flag m |}.

Definition arm_store (lr : reg_t) (fbm : asmmem -> mem) (m : asmmem) : asmmem :=
  let a : pointer := (asm_reg m ad_rsp - wrepr Uptr 16)%R in
  if mem_write_mem Aligned a (asm_reg m lr) m is Ok m1 then m1 else set_mem (fbm m) m.

Definition arm_load (fbr : asmmem -> word reg_size) (m : asmmem) : word reg_size :=
  let sp : pointer := asm_reg m ad_rsp in
  if read (asm_mem m) Aligned sp reg_size is Ok v then v else fbr m.

Definition arm_pro (lr : reg_t) (fbm : asmmem -> mem)
  : (asmmem -> asmmem) * (asmmem -> seq obs) :=
  (fun m => mem_write_reg MSB_CLEAR ad_rsp (asm_reg m ad_rsp - wrepr Uptr 16)%R
              (arm_store lr fbm m),
   fun m => [:: oaddr (asm_reg m ad_rsp - wrepr Uptr 16)%R]).

Definition arm_tail (lr : reg_t) (fbr : asmmem -> word reg_size)
  : (asmmem -> asmmem) * (asmmem -> seq obs) :=
  (fun m => mem_write_reg MSB_CLEAR ad_rsp (asm_reg m ad_rsp + wrepr Uptr 16)%R
              (mem_write_reg MSB_CLEAR lr (arm_load fbr m) m),
   fun m => [:: oaddr (asm_reg m ad_rsp)]).

Definition arm_xret (lr : reg_t) (m : asmmem) : addr * asmmem * seq obs :=
  (wunsigned (asm_reg m lr), m, [::]).

End EMBED.
