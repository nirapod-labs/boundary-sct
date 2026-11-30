(* A concrete instance of Theorem 6 on x86-64, for Section 6.3 and
   Appendix A of the paper, with one export, one context, and every
   hypothesis of [InstancesX86.x86_robust_sct_inv] discharged except the
   compiler run.

   Export [f], in examples/thm6-instance.jazz, takes a secret in rdi and a
   public value in rsi and returns their exclusive or in rax. Its
   assembly, examples/thm6-instance.s, is 28 instructions without a
   branch, a call or a memory access: the exclusive or, a move, register
   clearing and LFENCE. [xp0] is this assembly and [up0] its source, both
   written by hand from jasminc's output. Context [C0] calls [f] from
   address 100 and observes rcx at the return site 101.

   Proved here for [xp0], [up0] and [C0]:
   - [Hck0], the checker's verdict
   - [H_sct0], SCT of [f] on its own
   - [Hsrc0], Jasmin's precondition and termination of the source
   - [Hshape0], [Hkind0] and [Hcompat0], the declared kinds
   - [U1_0], U1, and [call_agree0], call agreement
   - [Hinv0], the invariant after the box
   Theorems of section CLOSED at the end of this file state the result:
   [thm6_instance], [thm6_instance_rel], [thm6_instance_related] and
   [thm6_instance_run].

   Not proved here is that Jasmin's compiler maps [up0] to [xp0]. Jasmin
   seals its types of names, [Ident.ident] and [funname], so no closed
   term of type [var] or [funname] exists, and on abstract names the
   compiler's sets and maps do not compute. The compiler run is therefore
   a premise, [Hcompile] in section CLOSED, with the printing identities
   and -clear-regs. Jasmin's memory is sealed too, so initial states range
   over any memory, and [thm6_instance_run] states what it asks of
   one. *)

From mathcomp Require Import ssreflect ssrfun ssrbool ssrnat eqtype seq fintype finfun ssralg.
From Stdlib Require Import ZArith Lia.
From ITree Require Import ITree ITreeFacts.
From Jasmin Require Import x86_decl x86_instr_decl x86_extra x86 x86_params x86_params_proof
  ra_x86 x86_boundary_check.
From Jasmin Require Import utils oseq word wsize var label memory_model low_memory arch_decl
  arch_sem arch_extra sem_params_of_arch_extra compiler.
From Jasmin Require Import expr sem_params values varmap psem it_sems_core it_compiler_proof.
From BoundarySCT Require Boundary Machine JasminEmbed Unwinding Checker PostLink EndToEnd
  Discharge RaRun InstancesX86.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Notation addr := Boundary.addr.
Local Notation obs := Boundary.obs.
Local Notation Reg := arch_decl.Reg.
Local Notation ADExplicit := arch_decl.ADExplicit.
Local Notation ADImplicit := arch_decl.ADImplicit.
Local Notation arg_desc := arch_decl.arg_desc.

Section REGONLY.

Context {atoI : arch_toIdent} {syscall_state : Type}
  {sc_sem : syscall.syscall_sem syscall_state}.

Local Notation xE := (@x86_extra atoI).
Local Notation jagree := PostLink.jagree.
Local Notation jpubR := PostLink.jpubR.
Local Notation rval := PostLink.rval.

Definition reg_arg (a : asm_arg) : bool :=
  match a with
  | Reg _ | Regx _ | XReg _ | Imm _ _ => true
  | _ => false
  end.

Definition regs_of (args : asm_args) (ad : arg_desc) : seq asm_typed_reg :=
  match ad with
  | ADImplicit (IAreg r) => [:: ARReg r]
  | ADImplicit (IArflag f) => [:: ABReg f]
  | ADExplicit _ i _ =>
      match oseq.onth args i with
      | Some (Reg r) => [:: ARReg r]
      | Some (Regx r) => [:: ARegX r]
      | Some (XReg r) => [:: AXReg r]
      | _ => [::]
      end
  end.

Definition regs_ofs (args : asm_args) (aty : seq (arg_desc * ltype)) : seq asm_typed_reg :=
  flatten [seq regs_of args x.1 | x <- aty].

Lemma eval_arg_eq m1 m2 args ad ty :
  all reg_arg args -> (forall r, r \in regs_of args ad -> preserved_register r m1 m2) ->
  eval_arg_in_v m1 args ad ty = eval_arg_in_v m2 args ad ty.
Proof.
  move=> Hall. case: ad => [[f|r]|k i o] /= H.
  - by rewrite /st_get_rflag (H (ABReg f) (mem_head _ _)).
  - by rewrite (H (ARReg r) (mem_head _ _)).
  - case E: (oseq.onth args i) H => [a|] //= H. case: check_oreg => //=.
    have := Checker.all_onth Hall E.
    case: a {E} H => //= r H _.
    + by rewrite (H (ARReg r) (mem_head _ _)).
    + by rewrite (H (ARegX r) (mem_head _ _)).
    + by rewrite (H (AXReg r) (mem_head _ _)).
Qed.

Lemma eval_args_eq m1 m2 args : forall ain tin,
  all reg_arg args ->
  (forall r, r \in regs_ofs args (zip ain tin) -> preserved_register r m1 m2) ->
  eval_args_in m1 args ain tin = eval_args_in m2 args ain tin.
Proof.
  rewrite /eval_args_in. elim=> [|a ain IH] [|t tin] //= Hall H.
  rewrite (@eval_arg_eq m1 m2 args a t Hall); last first.
  { move=> r hr. apply: H. by rewrite /regs_ofs /= mem_cat hr. }
  rewrite (IH tin Hall) //.
  move=> r hr. apply: H. by rewrite /regs_ofs /= mem_cat hr orbT.
Qed.

Definition wrel (r1 r2 : exec asmmem) (m1 m2 : asmmem) : Prop :=
  match r1, r2 with
  | Ok a, Ok b => forall r, preserved_register r m1 m2 -> preserved_register r a b
  | Error _, Error _ => True
  | _, _ => False
  end.

Lemma set_reg_pres f (x : reg_t) sz (w : word sz) m1 m2 r :
  preserved_register r m1 m2 ->
  preserved_register r (mem_write_reg f x w m1) (mem_write_reg f x w m2).
Proof.
  case: r => y //=. rewrite /RegMap.set /FinMap.set !ffunE.
  by case: eqP => // -> ->.
Qed.

Lemma set_regx_pres f (x : regx_t) sz (w : word sz) m1 m2 r :
  preserved_register r m1 m2 ->
  preserved_register r (mem_write_regx f x w m1) (mem_write_regx f x w m2).
Proof.
  case: r => y //=. rewrite /RegXMap.set /FinMap.set !ffunE.
  by case: eqP => // -> ->.
Qed.

Lemma set_xreg_pres f (x : xreg_t) sz (w : word sz) m1 m2 r :
  preserved_register r m1 m2 ->
  preserved_register r (mem_write_xreg f x w m1) (mem_write_xreg f x w m2).
Proof.
  case: r => y //=. rewrite /XRegMap.set /FinMap.set !ffunE.
  by case: eqP => // -> ->.
Qed.

Lemma set_flag_pres (x : rflag_t) b m1 m2 r :
  preserved_register r m1 m2 ->
  preserved_register r (mem_write_rflag m1 x b) (mem_write_rflag m2 x b).
Proof.
  case: r => y //=. rewrite /RflagMap.set /FinMap.set !ffunE.
  by case: eqP.
Qed.

Lemma write_val_rel f args aty v m1 m2 :
  all reg_arg args ->
  wrel (mem_write_val f args aty v m1) (mem_write_val f args aty v m2) m1 m2.
Proof.
  move=> Hall. rewrite /mem_write_val. case: aty => ad ty /=.
  case: (oof_val ty v) => [w|e] //=.
  case: ty w => [|sz] w /=.
  - case: ad => [[x|x]|k i o] //= r. exact: set_flag_pres.
  - case: ad => [[x|x]|k i o] //=; first by move=> r; exact: set_reg_pres.
    case E: (oseq.onth args i) => [a|] //=. case: check_oreg => //=.
    have := Checker.all_onth Hall E.
    case: a {E} => //= x _ r.
    + exact: set_reg_pres.
    + exact: set_regx_pres.
    + exact: set_xreg_pres.
Qed.

Lemma write_val_frame f args aty v m m' :
  all reg_arg args -> mem_write_val f args aty v m = ok m' ->
  [/\ asm_mem m' = asm_mem m, asm_rip m' = asm_rip m, asm_scs m' = asm_scs m
    & forall r, r \notin regs_of args aty.1 -> preserved_register r m m'].
Proof.
  have T : forall (T : eqType) (U : Type) (x y : T) (u0 u1 : U) (c : T -> asm_typed_reg),
    c y \notin [:: c x] -> u1 = (if y == x then u0 else u1).
  { move=> T U x y u0 u1 c. rewrite inE. by case: (y =P x) => [->|//]; rewrite eqxx. }
  move=> Hall. rewrite /mem_write_val. case: aty => ad ty /=.
  case: (oof_val ty v) => [w|e] //=.
  case: ty w => [|sz] w /=.
  - case: ad => [[x|x]|k i o] //= [<-]. split => //.
    case=> y //= hn. rewrite /RflagMap.set /FinMap.set ffunE. exact: (T _ _ _ _ _ _ _ hn).
  - case: ad => [[x|x]|k i o] //=.
    + move=> [<-]. split => //. case=> y //= hn.
      rewrite /RegMap.set /FinMap.set ffunE. exact: (T _ _ _ _ _ _ _ hn).
    + case E: (oseq.onth args i) => [a|] //=. case: check_oreg => //=.
      have := Checker.all_onth Hall E.
      case: a {E} => //= x _ [<-]; split => //; case=> y //= hn.
      * rewrite /RegMap.set /FinMap.set ffunE. exact: (T _ _ _ _ _ _ _ hn).
      * rewrite /RegXMap.set /FinMap.set ffunE. exact: (T _ _ _ _ _ _ _ hn).
      * rewrite /XRegMap.set /FinMap.set ffunE. exact: (T _ _ _ _ _ _ _ hn).
Qed.

Lemma write_vals_rel f args : forall aty vs m1 m2,
  all reg_arg args ->
  wrel (fold2 ErrType (mem_write_val f args) aty vs m1)
       (fold2 ErrType (mem_write_val f args) aty vs m2) m1 m2.
Proof.
  elim=> [|a aty IH] [|v vs] m1 m2 Hall //=.
  have := write_val_rel f a v m1 m2 Hall.
  rewrite {1}/wrel.
  case: (mem_write_val _ _ _ _ m1) => [a1|e1]; case: (mem_write_val _ _ _ _ m2) => [a2|e2] //= H.
  have := IH vs a1 a2 Hall. rewrite /wrel.
  case: fold2 => [b1|e1]; case: fold2 => [b2|e2] //= H' r hr. exact: H' (H r hr).
Qed.

Lemma write_vals_frame f args : forall aty vs m m',
  all reg_arg args -> fold2 ErrType (mem_write_val f args) aty vs m = ok m' ->
  [/\ asm_mem m' = asm_mem m, asm_rip m' = asm_rip m, asm_scs m' = asm_scs m
    & forall r, r \notin regs_ofs args aty -> preserved_register r m m'].
Proof.
  elim=> [|a aty IH] [|v vs] m m' Hall //=; first by move=> [<-]; split => // r _; case: r.
  case E: (mem_write_val _ _ _ _ m) => [m1|] //= E'.
  have [M1 R1 S1 F1] := write_val_frame Hall E.
  have [M2 R2 S2 F2] := IH vs m1 m' Hall E'.
  split; rewrite ?M2 ?R2 ?S2 //.
  move=> r. rewrite /regs_ofs /= mem_cat negb_or => /andP [h1 h2].
  have A := F1 r h1. have B := F2 r h2.
  by case: r {h1 h2} A B => y /= -> ->.
Qed.

Definition uop (o : asm_op_t') (args : asm_args) (m : asmmem) : asmmem :=
  if eval_op o args m is Ok m' then m' else m.

Definition srcs (o : asm_op_t') (args : asm_args) : seq asm_typed_reg :=
  let d := instr_desc_op o in regs_ofs args (zip (id_in d) (id_tin d)).

Definition dests (o : asm_op_t') (args : asm_args) : seq asm_typed_reg :=
  let d := instr_desc_op o in regs_ofs args (zip (id_out d) (id_tout d)).

Lemma pres_refl r (m : asmmem) : preserved_register r m m.
Proof. by case: r. Qed.

Lemma uop_frame o args m :
  all reg_arg args ->
  [/\ asm_mem (uop o args m) = asm_mem m, asm_rip (uop o args m) = asm_rip m,
      asm_scs (uop o args m) = asm_scs m
    & forall r, r \notin dests o args -> preserved_register r m (uop o args m)].
Proof.
  move=> Hall. rewrite /uop /eval_op /exec_instr_op.
  case: eval_instr_op => [vs|e] /=; last by split => // r _; exact: pres_refl.
  case E: mem_write_vals => [m'|e] /=; last by split => // r _; exact: pres_refl.
  exact: (write_vals_frame Hall E).
Qed.

Lemma eval_instr_op_eq (d : instr_desc_t) (args : asm_args) (m1 m2 : asmmem) :
  all reg_arg args ->
  (forall r, r \in regs_ofs args (zip (id_in d) (id_tin d)) -> preserved_register r m1 m2) ->
  eval_instr_op d args m1 = eval_instr_op d args m2.
Proof. by move=> Hall H; rewrite /eval_instr_op (eval_args_eq Hall H). Qed.

Lemma exec_op_ni (d : instr_desc_t) (args : asm_args) (m1 m2 : asmmem) :
  all reg_arg args ->
  (forall r, r \in regs_ofs args (zip (id_in d) (id_tin d)) -> preserved_register r m1 m2) ->
  forall r, preserved_register r m1 m2 ->
    preserved_register r (if exec_instr_op d args m1 is Ok m' then m' else m1)
                         (if exec_instr_op d args m2 is Ok m' then m' else m2).
Proof.
  move=> Hall Hs r hr. rewrite /exec_instr_op (eval_instr_op_eq Hall Hs).
  case: (eval_instr_op _ _ m2) => [vs|e] //=.
  have := write_vals_rel (id_msb_flag d) (zip (id_out d) (id_tout d)) vs m1 m2 Hall.
  rewrite /mem_write_vals /wrel.
  case: fold2 => [a1|e1]; case: fold2 => [a2|e2] //= H. exact: H hr.
Qed.

Lemma uop_ni o args m1 m2 :
  all reg_arg args ->
  (forall r, r \in srcs o args -> preserved_register r m1 m2) ->
  forall r, preserved_register r m1 m2 ->
    preserved_register r (uop o args m1) (uop o args m2).
Proof. exact: exec_op_ni. Qed.

Lemma rval_pres r (m1 m2 : asmmem) : rval m1 r = rval m2 r -> preserved_register r m1 m2.
Proof.
  case: r => y /=; try exact: wunsigned_inj.
  by case: (asm_flag m1 y) => [[]|]; case: (asm_flag m2 y) => [[]|].
Qed.

Definition op_ok (P : asm_typed_reg -> bool) (o : asm_op_t') (args : asm_args) : bool :=
  all reg_arg args && (all P (srcs o args) || all (fun r => ~~ P r) (dests o args)).

Lemma uop_agree (G : PostLink.jlabelling) o args m1 m2 :
  op_ok (jpubR G) o args -> jagree G m1 m2 -> jagree G (uop o args m1) (uop o args m2).
Proof.
  move=> /andP [Hall Hok] [HaR HaM].
  have [M1 _ _ F1] := uop_frame o m1 Hall. have [M2 _ _ F2] := uop_frame o m2 Hall.
  split; last by move=> a ha; rewrite /PostLink.mval M1 M2; exact: HaM.
  move=> r hr. case/orP: Hok => [/allP Hs | /allP Hd].
  - apply: (PostLink.rval_preserved (asm_e := xE)).
    apply: uop_ni => //; last exact: rval_pres (HaR r hr).
    move=> x hx. exact: rval_pres (HaR x (Hs x hx)).
  - have hn : r \notin dests o args by apply/negP => /Hd; rewrite hr.
    have E1 := PostLink.rval_preserved (asm_e := xE) (F1 r hn).
    have E2 := PostLink.rval_preserved (asm_e := xE) (F2 r hn).
    by rewrite -E1 -E2 HaR.
Qed.

End REGONLY.

#[local] Arguments Machine.isolated : simpl never.
#[local] Arguments Machine.link : simpl never.
#[local] Arguments Checker.fcode : simpl never.
#[local] Arguments Checker.inR : simpl never.
#[local] Arguments boundary_check.reach : simpl never.

Section INSTANCE.

Context {atoI : arch_toIdent} {syscall_state : Type}
  {sc_sem : syscall.syscall_sem syscall_state}.

#[local] Existing Instance x86_linux_call_conv.

Context {asm_scsem : asm_syscall_sem} {vregs : veneer_regs_info} {avs : asm_veneer_sem}.

Local Notation mstate := (Machine.state asmmem).
Local Notation xE := (@x86_extra atoI).
Local Notation jagree := (PostLink.jagree (asm_e := xE)).
Local Notation jpubR := PostLink.jpubR.
Local Notation jpubM := PostLink.jpubM.
Local Notation rval := (PostLink.rval (asm_e := xE)).
Local Notation mval := (PostLink.mval (asm_e := xE)).

Variable fn : funname.

(* Assembly of [f], as jasminc prints it in examples/thm6-instance.s. *)
Definition clr (r : register) : asm_i_r := AsmOp (XOR U32) [:: Reg r; Reg r].
Definition clx (x : xmm_register) : asm_i_r := AsmOp (VPXOR U256) [:: XReg x; XReg x; XReg x].

Definition body_r : seq asm_i_r :=
  [:: AsmOp (XOR U64) [:: Reg RDI; Reg RSI]; AsmOp (MOV U64) [:: Reg RAX; Reg RDI]]
  ++ map clr [:: RCX; RDX; RSI; RDI; R8; R9; R10; R11]
  ++ map clx [:: XMM0; XMM1; XMM2; XMM3; XMM4; XMM5; XMM6; XMM7;
                 XMM8; XMM9; XMM10; XMM11; XMM12; XMM13; XMM14; XMM15]
  ++ [:: AsmOp (CMP U64) [:: Reg RCX; Reg RCX]; AsmOp LFENCE [::]].

Variable ii : nat -> instr_info.
Variables (al : wsize) (alargs : seq wsize) (gnames : seq (var * wsize * Z)).

Definition body0 : asm_code := mkseq (fun k => MkAI (ii k) (nth ALIGN body_r k)) 28.

Definition fd0 : asm_fundef :=
  {| asm_fd_align := al; asm_fd_arg := [:: ARReg RDI; ARReg RSI]; asm_fd_body := body0;
     asm_fd_res := [:: ARReg RAX]; asm_fd_export := true; asm_fd_total_stack := 0;
     asm_fd_align_args := alargs |}.

Definition xp0 : asm_prog :=
  {| asm_globs := [::]; asm_glob_names := gnames; asm_funcs := [:: (fn, fd0)] |}.

Lemma size_body0 : size body0 = 28.
Proof. by rewrite size_mkseq. Qed.

Lemma onth_body0 k : (k < 28)%nat ->
  oseq.onth body0 k = Some (MkAI (ii k) (nth ALIGN body_r k)).
Proof.
  move=> Hk. have Hs : (k < size body0)%nat by rewrite size_body0.
  have [x Hx] := JasminEmbed.onth_lt Hs.
  by rewrite Hx -(JasminEmbed.onth_nth_eq (MkAI (ii 0) ALIGN) Hx) nth_mkseq.
Qed.

Lemma get_fd0 : get_fundef (asm_funcs xp0) fn = Some fd0.
Proof. by rewrite /get_fundef /= eqxx. Qed.

Definition fbd (_ : addr) (m : asmmem) : asmmem := m.
Definition fbr (_ : asmmem) : addr := 0%Z.
Variables (fb_cond : addr -> asmmem -> bool) (fb_tgt : addr -> asmmem -> addr).
Variable cap : nat.

Local Notation pro := ([::] : seq ((asmmem -> asmmem) * (asmmem -> seq obs))).
Local Notation xret := (JasminEmbed.x86_xret fbr).
Local Notation fcode :=
  (Checker.fcode (asm_d := x86) xp0 x86_jmpi_ret pro pro xret fbd fb_cond fb_tgt x86_is_fence).
Local Notation B :=
  (Checker.inR (asm_d := x86) xp0 pro pro (boundary_check.reach (asm_d := x86) xp0 fn)).
Local Notation xe := (JasminEmbed.x_exit_j (asm_d := x86) xp0 pro pro fn fd0).
Local Notation lay := (JasminEmbed.layout (asm_d := x86) xp0 pro pro fn).

Lemma lay0 i : lay i = Z.of_nat i.
Proof. by rewrite /JasminEmbed.layout /= eqxx. Qed.

Lemma base0 : JasminEmbed.base xp0 pro pro fn = 0%Z.
Proof. by rewrite /JasminEmbed.base /= eqxx. Qed.

Lemma xe0 : xe = 28%Z.
Proof. by rewrite /JasminEmbed.x_exit_j lay0 size_body0. Qed.

Lemma reach0 : Checker.reach xp0 fn = [:: fn].
Proof.
  have E : boundary_check.callees (asm_d := x86) xp0 fn = [::].
  { rewrite /boundary_check.callees get_fd0. by vm_compute. }
  by rewrite /boundary_check.reach /= E /= eqxx.
Qed.

Lemma B0 a : B a = ((0 <=? a) && (a <? 29))%Z.
Proof.
  rewrite reach0 /Checker.inR /= orbF /Checker.in_fun /= eqxx.
  by rewrite /JasminEmbed.span /=.
Qed.

Lemma leak_reg o args (m : asmmem) :
  all reg_arg args -> JasminEmbed.leak (AsmOp o args) m = [::].
Proof.
  move=> Hall. rewrite /= /JasminEmbed.leak_op.
  elim: (_ ++ _) => //= ad l ->. rewrite cats0.
  case: ad => //= k n o'. case: k => //= al'.
  case E: (oseq.onth args n) => [a|] //. have := Checker.all_onth Hall E. by case: a {E}.
Qed.

Definition iok (P : asm_typed_reg -> bool) (ai : asm_i_r) : bool :=
  if ai is AsmOp o args then
    [&& ~~ boundary_check.is_fence_at (asm_d := x86) x86_is_fence ai, op_ok P o args
      & ARReg RSP \notin dests o args]
  else false.

Lemma fcode_basic P k : (k < 28)%nat -> iok P (nth ALIGN body_r k) ->
  exists o args u lk,
    [/\ fcode (Z.of_nat k) = Some (Machine.Ibasic u lk), forall m, u m = uop o args m,
        forall m, lk m = [::], op_ok P o args & ARReg RSP \notin dests o args].
Proof.
  move=> Hk. have Ho := onth_body0 Hk. move: Ho.
  case: (nth ALIGN body_r k) => // o args Ho /and3P [Hnf Hok Hsp].
  exists o, args.
  have Hle : (k <= size (asm_fd_body fd0) + JasminEmbed.ftl (asm_d := x86) pro fd0)%nat.
  { by apply: leq_trans (ltnW Hk) _. }
  rewrite -lay0 /Checker.fcode (Checker.fence_slot_lay (asm_d := x86) pro x86_is_fence get_fd0 Hle).
  rewrite Ho /= (negbTE Hnf).
  rewrite (JasminEmbed.jcode_body (asm_d := x86) x86_jmpi_ret pro pro xret fbd fb_cond fb_tgt
             get_fd0 Ho) /=.
  eexists _, _. split; [reflexivity | | | exact: Hok | exact: Hsp].
  - move=> m. rewrite /uop /fbd. by case: eval_op.
  - move=> m. apply: leak_reg. by case/andP: Hok.
Qed.

Lemma fcode_fence : fcode 27%Z = Some Machine.Ifence.
Proof.
  have Hle : (27 <= size (asm_fd_body fd0) + JasminEmbed.ftl (asm_d := x86) pro fd0)%nat by [].
  have := Checker.fence_slot_lay (asm_d := x86) pro x86_is_fence get_fd0 Hle.
  have -> : oseq.onth (asm_fd_body fd0) 27 = Some (MkAI (ii 27) (AsmOp LFENCE [::]))
    by exact: (onth_body0 (k := 27)).
  by rewrite lay0 /Checker.fcode x86_lfence_is_fence_at => ->.
Qed.

Lemma fcode_exit : fcode 28%Z = Some (Machine.Iret xret).
Proof.
  have Hle : (28 <= size (asm_fd_body fd0) + JasminEmbed.ftl (asm_d := x86) pro fd0)%nat by [].
  have := Checker.fence_slot_lay (asm_d := x86) pro x86_is_fence get_fd0 Hle.
  have -> : oseq.onth (asm_fd_body fd0) 28 = None by [].
  rewrite lay0 /Checker.fcode => ->.
  have := JasminEmbed.jcode_exit (asm_d := x86) x86_jmpi_ret pro pro xret fbd fb_cond fb_tgt
            get_fd0 (erefl true).
  by rewrite lay0.
Qed.

Definition pubR0 (r : asm_typed_reg) : bool :=
  match r with
  | ARReg x => (x != RDI) && (x != RAX)
  | AXReg _ => true
  | ARegX _ => false
  | ABReg _ => false
  end.

Definition G0 : PostLink.jlabelling := PostLink.JLab pubR0 (fun _ => true).

Lemma body_iok k : (k < 27)%nat -> iok pubR0 (nth ALIGN body_r k).
Proof. by do 27 (case: k => [|k]; first by vm_compute). Qed.

Lemma Hck0 :
  Checker.check_export xp0 x86_jmpi_ret x86_is_fence x86_before_fence true fn cap = true.
Proof.
  have E : boundary_check.callees (asm_d := x86) xp0 fn = [::].
  { rewrite /boundary_check.callees get_fd0. by vm_compute. }
  rewrite /boundary_check.check_export reach0 get_fd0.
  apply/and5P; split.
  - by [].
  - by vm_compute.
  - by rewrite /boundary_check.heights /boundary_check.hstep /= E.
  - rewrite /= andbT /boundary_check.check_fun get_fd0 eqxx /=.
    rewrite /boundary_check.check_body /boundary_check.check_instr eqxx.
    by vm_compute.
  - apply/andP; split; first by vm_compute.
    have -> : label_in_asm_prog (asm_d := x86) xp0 = [::] by vm_compute.
    apply/ZleP. exact: Z.lt_le_incl (Z.gt_lt _ _ (wbase_pos _)).
Qed.

(* Precondition of the box. rip is aligned, rsp is at the top of Jasmin's
   stack, and the memory's stack has no free space. Jasmin's [full_pre]
   then holds with the assembly memory as source memory, since [f] uses no
   stack. *)
Definition pre0 (s : mstate) : bool :=
  let m := Machine.dat s in
  [&& is_align (asm_rip m) U256, asm_reg m RSP == top_stack (asm_mem m),
      stack_limit (asm_mem m) == stack_root (asm_mem m)
    & (wunsigned (stack_limit (asm_mem m)) <=? wunsigned (top_stack (asm_mem m)))%Z].

Definition pub0 (_ : mstate) : seq Z := [::].
Definition xleak0 (_ : seq Z) (_ : seq Boundary.directive) : seq obs := [::].
Definition xlen0 (_ : seq Z) (_ : seq Boundary.directive) : nat := 28.

Fixpoint steps_ok (n : nat) (D : seq Boundary.directive) : bool :=
  match n, D with
  | 0, _ => true
  | n'.+1, Boundary.Dstep :: D' => steps_ok n' D'
  | _, _ => false
  end.

Definition xok0 (_ : seq Z) (D : seq Boundary.directive) : bool := steps_ok 28 D.

Local Notation good := (JasminEmbed.good (asm_d := x86) xp0 pro pro fn pre0).
Local Notation c1 := (Machine.isolated fcode B).

Lemma Bk k : (k < 29)%nat -> B (Z.of_nat k) = true.
Proof.
  move=> /ltP Hk. rewrite B0. apply/andP; split; [apply/Z.leb_le | apply/Z.ltb_lt]; lia.
Qed.

Lemma run_straight n : forall k s D,
  (k + n = 28)%nat -> Machine.pc s = Z.of_nat k -> Machine.ms s = false ->
  (Machine.run_until c1 B cap 28%Z s D).1 = [::] /\
  match (Machine.run_until c1 B cap 28%Z s D).2 with
  | Some (_, D') => steps_ok n D = true /\ D' = List.skipn n D
  | None => steps_ok n D = false
  end.
Proof.
  elim: n => [|n IH] k s D Hk Hpc Hms.
  - have E : k = 28 by rewrite addn0 in Hk.
    have -> : Machine.run_until c1 B cap 28%Z s D = ([::], Some (s, D)).
    { by case: D => [|d D] /=; rewrite Hpc E Hms. }
    by [].
  - have Hk28 : (k < 28)%nat by rewrite -Hk -addSnnS leq_addr.
    have Hne : Z.eqb (Machine.pc s) 28 = false.
    { rewrite Hpc. apply/Z.eqb_neq. move/ltP: Hk28. lia. }
    case: D => [|d D]; first by rewrite /= Hne.
    rewrite [Machine.run_until _ _ _ _ _ _]/= Hne /=.
    have Hcode : c1 (Machine.pc s) = fcode (Z.of_nat k).
    { by rewrite /Machine.isolated Hpc (Bk (ltnW Hk28)). }
    rewrite /Machine.step Hcode.
    have HS : forall (u : asmmem) b,
        Machine.pc (Machine.mkState (Machine.pc s + 1)%Z u b (Machine.rsb s)) = Z.of_nat k.+1.
    { move=> u b /=. rewrite Hpc. lia. }
    have Hk' : (k.+1 + n = 28)%nat by rewrite addSnnS.
    case: (ltnP k 27) => Hk27.
    + have [o [args [u [lk [Hc Hu Hlk _ _]]]]] := fcode_basic Hk28 (body_iok Hk27).
      rewrite Hc. case: d => [|b|a] //=. rewrite Hlk /=.
      have := IH k.+1 _ D Hk' (HS (u (Machine.dat s)) (Machine.ms s)) Hms.
      case: Machine.run_until => o' r /= [E H]. by rewrite E.
    + have E : k = 27 by apply/eqP; rewrite eqn_leq Hk27 -ltnS Hk28.
      rewrite E fcode_fence. case: d => [|b|a] //=. rewrite Hms.
      have := IH k.+1 _ D Hk' (HS (Machine.dat s) false) (erefl _).
      case: Machine.run_until => o' r /= [E' H]. by rewrite E'.
Qed.

Lemma fcode_cases p : B p = true ->
  [\/ exists o args u lk,
        [/\ fcode p = Some (Machine.Ibasic u lk), forall m, u m = uop o args m,
            forall m, lk m = [::], op_ok pubR0 o args & ARReg RSP \notin dests o args],
      fcode p = Some Machine.Ifence
    | p = 28%Z /\ fcode p = Some (Machine.Iret xret)].
Proof.
  rewrite B0 => /andP [/Z.leb_le h1 /Z.ltb_lt h2].
  have Ep : p = Z.of_nat (Z.to_nat p) by rewrite Z2Nat.id.
  have Hk : (Z.to_nat p < 29)%nat by apply/ltP; lia.
  move: (Z.to_nat p) Ep Hk => k -> Hk.
  case: (ltnP k 27) => Hk27.
  - apply: Or31. have [o [args [u [lk H]]]] := fcode_basic (ltnW Hk27) (body_iok Hk27).
    by exists o, args, u, lk.
  - have [-> | ->] : k = 27 \/ k = 28 by move/leP: Hk27; move/ltP: Hk; lia.
    + apply: Or32. exact: fcode_fence.
    + apply: Or33. split; [by [] | exact: fcode_exit].
Qed.

(* [mem0] and [rip0] fix what no labeling covers: the value of rip, the
   shape of Jasmin's stack and the set of valid addresses. *)
Variables (mem0 : mem) (rip0 : pointer).

Definition Idat (m : asmmem) : Prop :=
  [/\ asm_rip m = rip0, stack_stable mem0 (asm_mem m)
    & forall al p ws, validw (asm_mem m) al p ws = validw mem0 al p ws].

Definition I0 (s : mstate) : Prop := Idat (Machine.dat s).

Definition rel_dat (m1 m2 : asmmem) : Prop := [/\ jagree G0 m1 m2, Idat m1 & Idat m2].

Local Notation R0 := (EndToEnd.with_inv (EndToEnd.R_G G0) I0).

Lemma R0_intro p m1 m2 b l :
  rel_dat m1 m2 -> R0 (Machine.mkState p m1 b l) (Machine.mkState p m2 b l).
Proof. by move=> [Ha I1 I2]. Qed.

Lemma Idat_same m m' :
  asm_mem m' = asm_mem m -> asm_rip m' = asm_rip m -> Idat m -> Idat m'.
Proof. by move=> Em Er [H1 H2 H3]; split; rewrite ?Em ?Er. Qed.

(* [C0] calls [f] at address 100. At the return site, 101, it observes rcx,
   as a load at the address in rcx would. *)
Definition C0 (a : addr) : option (Machine.instr asmmem) :=
  if Z.eqb a 100 then Some (Machine.Icall (Discharge.push_save (asm_e := xE) fbd) 0%Z)
  else if Z.eqb a 101 then
    Some (Machine.Ibasic (fun m => m) (fun m => [:: JasminEmbed.oaddr (asm_reg m RCX)]))
  else None.

Local Notation lcode := (Machine.link C0 fcode B).

Definition good_basic (u : asmmem -> asmmem) (lk : asmmem -> seq obs) : Prop :=
  forall m1 m2, rel_dat m1 m2 -> lk m1 = lk m2 /\ rel_dat (u m1) (u m2).

Lemma uop_rel o args m1 m2 :
  op_ok pubR0 o args -> rel_dat m1 m2 -> rel_dat (uop o args m1) (uop o args m2).
Proof.
  move=> Hok [Ha I1 I2]. have /andP [Hall _] := Hok.
  have [M1 P1 _ _] := uop_frame o m1 Hall. have [M2 P2 _ _] := uop_frame o m2 Hall.
  split; [exact: (uop_agree (G := G0) Hok Ha) | exact: Idat_same M1 P1 I1
         | exact: Idat_same M2 P2 I2].
Qed.

Lemma sp_agree m1 m2 : jagree G0 m1 m2 -> asm_reg m1 RSP = asm_reg m2 RSP.
Proof. move=> [HaR _]. apply: wunsigned_inj. exact: (HaR (ARReg RSP) (erefl _)). Qed.

Lemma mval_read8 (m1 m2 : asmmem) a w :
  mval m1 a = mval m2 a ->
  read (asm_mem m1) Aligned a U8 = ok w -> read (asm_mem m2) Aligned a U8 = ok w.
Proof.
  rewrite /PostLink.mval => E H. rewrite H in E.
  case: (read (asm_mem m2) Aligned a U8) E => [w'|e] E; first by rewrite (wunsigned_inj E).
  have := wunsigned_range w. lia.
Qed.

Lemma read_agree (m1 m2 : asmmem) p ws (v : word ws) :
  (forall a, mval m1 a = mval m2 a) ->
  read (asm_mem m1) Aligned p ws = ok v -> read (asm_mem m2) Aligned p ws = ok v.
Proof.
  move=> H Hr. have [Hal H8] := read_read8 Hr.
  rewrite (read8_read (m := asm_mem m2) Aligned (v := v) (p := p)) ?Hal // => al' i hi.
  rewrite (read8_alignment Aligned). exact: mval_read8 (H _) (H8 i hi).
Qed.

Lemma xret_rel m1 m2 : rel_dat m1 m2 ->
  (xret m1).1.1 = (xret m2).1.1 /\ (xret m1).2 = (xret m2).2 /\
  rel_dat (xret m1).1.2 (xret m2).1.2.
Proof.
  move=> [Ha I1 I2]. have [HaR HaM] := Ha. have Hsp := sp_agree Ha.
  have HM : forall a, mval m1 a = mval m2 a by move=> a; exact: HaM.
  have HM' : forall a, mval m2 a = mval m1 a by move=> a; rewrite HM.
  split; last split.
  - rewrite /JasminEmbed.x86_xret /= -Hsp /fbr.
    case E1: (read (asm_mem m1) _ _ _) => [v|e]; first by rewrite (read_agree HM E1).
    case E2: (read (asm_mem m2) _ _ _) => [v|e'] //.
    by rewrite (read_agree HM' E2) in E1.
  - by rewrite /JasminEmbed.x86_xret /= Hsp.
  - split.
    + exact: (Discharge.pop_ret_agree (asm_e := xE) (G := G0) (Gin := G0) fbr (erefl _) Ha
                (fun _ h => h) (fun _ h => h)).
    + exact: Idat_same I1.
    + exact: Idat_same I2.
Qed.

Lemma push_Idat ra m : Idat m -> Idat (Discharge.push_save (asm_e := xE) fbd ra m).1.
Proof.
  move=> Im. rewrite /Discharge.push_save /=.
  case E: Discharge.push_m => [m'|] //=. move: E.
  rewrite /Discharge.push_m truncate_word_u /= /mem_write_mem.
  case W: write => [mm|] //= [<-]. case: Im => H1 H2 H3. split => //=.
  - etransitivity; [exact: H2 | exact: Memory.write_mem_stable W].
  - move=> al' p ws. by rewrite (write_validw_eq W) H3.
Qed.

Lemma push_rel ra m1 m2 : rel_dat m1 m2 ->
  (Discharge.push_save (asm_e := xE) fbd ra m1).2 =
  (Discharge.push_save (asm_e := xE) fbd ra m2).2 /\
  rel_dat (Discharge.push_save (asm_e := xE) fbd ra m1).1
          (Discharge.push_save (asm_e := xE) fbd ra m2).1.
Proof.
  move=> [Ha I1 I2]. have Hsp := sp_agree Ha.
  have Hsl : Discharge.pslot (asm_e := xE) m1 = Discharge.pslot (asm_e := xE) m2
    by rewrite /Discharge.pslot /= Hsp.
  split; first by rewrite /Discharge.push_save /= Hsl.
  split; [ | exact: push_Idat | exact: push_Idat].
  have Hok : Discharge.push_ok (asm_e := xE) m1 = Discharge.push_ok (asm_e := xE) m2.
  { rewrite /Discharge.push_ok Hsl. case: I1 => _ _ ->. by case: I2 => _ _ ->. }
  case Hp: (Discharge.push_ok (asm_e := xE) m1).
  - apply: (Discharge.push_save_agree (asm_e := xE) (G := G0) (Gin := G0) fbd ra (erefl _) Ha
              (fun _ h => h) (fun _ h => or_introl h)) => //. by rewrite -Hok.
  - have N1 : ~~ Discharge.push_ok (asm_e := xE) m1 by rewrite Hp.
    have N2 : ~~ Discharge.push_ok (asm_e := xE) m2 by rewrite -Hok Hp.
    by rewrite (Discharge.push_save_fail (asm_e := xE) fbd ra N1)
      (Discharge.push_save_fail (asm_e := xE) fbd ra N2).
Qed.

Lemma pre0_rel p m1 m2 b l :
  rel_dat m1 m2 -> pre0 (Machine.mkState p m1 b l) = pre0 (Machine.mkState p m2 b l).
Proof.
  move=> [Ha [R1 S1 _] [R2 S2 _]]. rewrite /pre0 /= R1 R2 (sp_agree Ha).
  by rewrite -(ss_top_stack S1) -(ss_top_stack S2) -(ss_limit S1) -(ss_limit S2)
    -(ss_root S1) -(ss_root S2).
Qed.

Lemma code_cases p :
  (exists u lk, lcode p = Some (Machine.Ibasic u lk) /\ good_basic u lk) \/
  lcode p = Some Machine.Ifence \/
  lcode p = Some (Machine.Iret xret) \/
  (lcode p = Some (Machine.Icall (Discharge.push_save (asm_e := xE) fbd) 0%Z) /\
   B p = false) \/
  lcode p = None.
Proof.
  rewrite /Machine.link. case HB: (B p).
  - case: (fcode_cases HB) => [[o [args [u [lk [-> Hu Hlk Hok _]]]]] | -> | [_ ->]];
      [left | by right; left | by right; right; left].
    exists u, lk. split => // m1 m2 Hr. rewrite !Hlk !Hu. split => //. exact: uop_rel.
  - rewrite /C0. case: Z.eqb_spec => [_|_]; first by right; right; right; left.
    case: Z.eqb_spec => [_|_]; last by right; right; right; right.
    left. eexists _, _. split; first reflexivity.
    move=> m1 m2 Hr. split => //. case: Hr => [[HaR _] _ _].
    by rewrite (wunsigned_inj (HaR (ARReg RCX) (erefl _))).
Qed.

Lemma step_rel d s1 s2 : R0 s1 s2 ->
  match Machine.step lcode B cap s1 d, Machine.step lcode B cap s2 d with
  | None, None => True
  | Some (s1', o1), Some (s2', o2) => o1 = o2 /\ R0 s1' s2'
  | _, _ => False
  end.
Proof.
  case: s1 => p m1 b l; case: s2 => p2 m2 b2 l2 [[/= Hp [Hb [Hl Ha]]] [I1 I2]]. subst p2 b2 l2.
  have Hr : rel_dat m1 m2 by split.
  move=> {I1 I2}. rewrite /Machine.step /=.
  case: (code_cases p) => [[u [lk [-> Hg]]] | [-> | [-> | [[-> HB] | ->]]]] //.
  - have [El Hr'] := Hg _ _ Hr. case: d => //=. rewrite El. split => //. exact: R0_intro.
  - case: d => //=. case: b => //. split => //. exact: R0_intro.
  - have [Et [Eo Hr']] := xret_rel Hr. move: Et Eo Hr'.
    case: (xret m1) => [[t1 m1'] o1]; case: (xret m2) => [[t2 m2'] o2] /= -> -> Hr'.
    by case: (if B p then l else [::]) => [|r rest]; case: d => //= *; split => //;
      exact: R0_intro.
  - case: d => //=. have [Eo Hr'] := push_rel (p + 1)%Z Hr.
    split; [exact: Eo | exact: R0_intro Hr'].
Qed.

Lemma R0_refl s : I0 s -> R0 s s.
Proof. by move=> Is. Qed.

Lemma c1_step_mem s d s' o : Machine.step c1 B cap s d = Some (s', o) ->
  [/\ asm_mem (Machine.dat s') = asm_mem (Machine.dat s),
      asm_rip (Machine.dat s') = asm_rip (Machine.dat s)
    & Machine.pc s <> 28%Z ->
      asm_reg (Machine.dat s') RSP = asm_reg (Machine.dat s) RSP /\
      Machine.rsb s' = Machine.rsb s].
Proof.
  rewrite /Machine.step /Machine.isolated. case HB: (B (Machine.pc s)) => //.
  case: (fcode_cases HB) => [[o' [args [u [lk [-> Hu Hlk /andP [Hall _] Hsp]]]]] | -> | [Hp ->]].
  - case: d => //=. move=> [<- _] /=. rewrite Hu.
    have [-> -> _ F] := uop_frame o' (Machine.dat s) Hall. split => // _. split => //.
    by have /= <- := F _ Hsp.
  - case: d => //=. by case: Machine.ms => // -[<- _].
  - rewrite /JasminEmbed.x86_xret /=.
    by case: (Machine.rsb s) => [|r rest]; case: d => [|b|a] //= [<- _].
Qed.

Lemma crun_mem n : forall s s', Machine.crun c1 B cap xe s n = Some (Some s') ->
  [/\ asm_mem (Machine.dat s') = asm_mem (Machine.dat s),
      asm_rip (Machine.dat s') = asm_rip (Machine.dat s),
      asm_reg (Machine.dat s') RSP = asm_reg (Machine.dat s) RSP
    & Machine.rsb s' = Machine.rsb s].
Proof.
  elim: n => [|n IH] s s'; rewrite Machine.crun_eq xe0; case: ifP => Hc.
  - by move=> [<-].
  - by case: Machine.ms.
  - by move=> [<-].
  - case Hm: Machine.ms Hc => //. rewrite andbT => /Z.eqb_neq Hpc.
    case E: Machine.step => [[s1 o]|] //. rewrite -xe0 => /IH [-> -> -> ->].
    have [-> -> H] := c1_step_mem E. by have [-> ->] := H Hpc.
Qed.

(* Source of [f], from examples/thm6-instance.jazz, as jasminc gives it to
   the compiler: [r = s; r = r ^ p; return r]. Its variables are three
   names of kind [reg]. Fields that the source text does not show, such as
   function, instruction and variable information, are arbitrary. *)
Variables (ids idp idr : Ident.ident).
Hypothesis Hks : Ident.id_kind ids = wsize.Reg (Normal, Direct).
Hypothesis Hkp : Ident.id_kind idp = wsize.Reg (Normal, Direct).
Variables (fi : fun_info) (si : nat -> instr_info) (vi : nat -> var_info).

Definition vs : var := {| vtype := aword U64; vname := ids |}.
Definition vp : var := {| vtype := aword U64; vname := idp |}.
Definition vr : var := {| vtype := aword U64; vname := idr |}.

Definition ufd0 : ufundef (asmop := _asmop) :=
  {| f_info := fi; f_contract := None;
     f_tyin := [:: aword U64; aword U64];
     f_params := [:: VarI vs (vi 0); VarI vp (vi 1)];
     f_body :=
       [:: MkI (si 0) (Cassgn (Lvar (VarI vr (vi 2))) AT_none (aword U64)
                         (Pvar (mk_lvar (VarI vs (vi 3)))));
           MkI (si 1) (Cassgn (Lvar (VarI vr (vi 4))) AT_none (aword U64)
                         (Papp2 (Olxor U64) (Pvar (mk_lvar (VarI vr (vi 5))))
                                            (Pvar (mk_lvar (VarI vp (vi 6))))))];
     f_tyout := [:: aword U64];
     f_res := [:: VarI vr (vi 7)];
     f_extra := tt |}.

Definition up0 : uprog (asmop := _asmop) :=
  {| p_funcs := [:: (fn, ufd0)]; p_globs := [::]; p_extra := tt |}.

Definition wd (vm : Vm.t (wsw := nosubword)) (x : var) : Prop :=
  exists w : word U64, vm.[x]%vm = Vword w.

Lemma wd_set (vm : Vm.t (wsw := nosubword)) x y (w : word U64) :
  vtype x = aword U64 -> x = y \/ wd vm y -> wd vm.[x <- Vword w]%vm y.
Proof.
  move=> Hx H. rewrite /wd Vm.setP. case: eqP => [_ | hne]; first by rewrite Hx /=; exists w.
  by case: H.
Qed.

Lemma get_wd (vm : Vm.t (wsw := nosubword)) x :
  wd vm x -> exists w : word U64, get_var (wdb := true) vm x = ok (Vword w).
Proof. rewrite /get_var. case=> w ->. by exists w. Qed.

Definition returns {E : Type -> Type} {T : Type} (t : itree E T) : Prop := exists r, t ≈ Ret r.

#[local] Instance returns_proper {E : Type -> Type} {T : Type} :
  Morphisms.Proper (eutt eq ==> iff) (@returns E T).
Proof. move=> t1 t2 H. split => -[r Hr]; exists r; [by rewrite -H | by rewrite H]. Qed.

Lemma src_term scs (mm : mem) (a b : word U64) :
  returns (isem_unit up0 fn {| fscs := scs; fmem := mm; fvals := [:: Vword a; Vword b] |}).
Proof.
  rewrite /isem_unit.
  rewrite it_sems_core.isem_call_unfold /it_sems_core.isem_fun_body /it_sems_core.kget_fundef.
  rewrite /get_fundef /= eqxx /= bind_ret_l.
  rewrite /isem_pre /sem_pre /get_fundef /= ?eqxx /= bind_ret_l.
  rewrite /initialize_funcall /=.
  rewrite /dc_truncate_val /= /truncate_val /= !truncate_word_u /=.
  rewrite /write_var /set_var /= bind_ret_l.
  set vm1 := (Vm.init.[vs <- Vword a].[vp <- Vword b])%vm.
  have W1s : wd vm1 vs by apply: wd_set => //; right; apply: wd_set => //; left.
  have W1p : wd vm1 vp by apply: wd_set => //; left.
  rewrite /get_gvar /=. have [w1 ->] := get_wd W1s. rewrite /= truncate_word_u /= bind_ret_l.
  set vm2 := (vm1.[vr <- Vword w1])%vm.
  have W2r : wd vm2 vr by apply: wd_set => //; left.
  have W2p : wd vm2 vp by apply: wd_set => //; right.
  have [w2 ->] := get_wd W2r. have [w3 ->] := get_wd W2p.
  rewrite /= /sem_sop2 /= !truncate_word_u /= bind_ret_l.
  set vm3 := (vm2.[vr <- _])%vm.
  have W3r : wd vm3 vr by apply: wd_set => //; left.
  rewrite bind_ret_l /finalize_funcall /=. have [w5 ->] := get_wd W3r.
  rewrite /= /dc_truncate_val /= /truncate_val /= truncate_word_u /= bind_ret_l.
  rewrite /isem_post /sem_post /get_fundef /= ?eqxx /= bind_ret_l.
  eexists. reflexivity.
Qed.

Variable cparams : compiler_params (asmop := _asmop).
Hypothesis print_uprogP : forall s p, cparams.(print_uprog) s p = p.
Hypothesis print_sprogP : forall s p, cparams.(print_sprog) s p = p.
Hypothesis print_linearP : forall s p, cparams.(print_linear) s p = p.
Hypothesis ok_xp : compile_prog_to_asm x86_params cparams [:: fn] up0 = ok xp0.
Hypothesis hcrs : clear_registers_info cparams fn <> None.

Lemma ok_fn0 : fn \in [:: fn].
Proof. by rewrite inE. Qed.

Lemma Hsrc0 : PostLink.src_link up0 xp0 fn fd0 pro pro pre0.
Proof.
  move=> t /andP [_ /and4P [Hal /eqP Hsp /eqP Hlr /Z.leb_le Hlt]].
  set m := Machine.dat t.
  have [s' Hs'] := src_term (asm_scs m) (asm_mem m) (asm_reg m RDI) (asm_reg m RSI).
  eexists _, s'. split; last exact: Hs'.
  exists (asm_mem m). rewrite /JasminEmbed.m0_of /= -/m. split => //=.
  - split => //.
    + split => //.
      * apply/ZleP. rewrite Z.add_0_r. exact: Z.lt_le_incl (proj2 (wunsigned_range _)).
      * move=> p /orP [//|]. rewrite /between /zbetween wsize8 /= => /andP [/ZleP h1 /ZleP h2]. lia.
      * move=> i /=. lia.
    + split => // p. rewrite Hlr => -[h1 h2].
      by case: (Z.lt_irrefl _ (Z.le_lt_trans _ _ _ h1 h2)).
  - move=> fd. rewrite get_fd0 => -[<-] /=. lia.
  - move=> i. rewrite /stack_alloc_proof_1.wf_arg /get_wptrs /= eqxx /= /wptr_status /= Hks Hkp.
    by case: i => [|[|i]] //=; rewrite nth_nil.
  - rewrite /get_wptrs /= eqxx /= /wptr_status /= Hks Hkp.
    apply: Forall3_cons; first exact: value_uincl_refl.
    apply: Forall3_cons; first exact: value_uincl_refl.
    exact: Forall3_nil.
Qed.

Local Notation ckind0 := (PostLink.ckind x86_params cparams [:: fn] up0 fn fd0 pred0 pred0).

Definition oreg0 (r : asm_typed_reg) : Unwinding.output :=
  if ckind0 r is Some o then o else Unwinding.Secret.

Definition omem0 (_ : seq Z) (_ : pointer) : Unwinding.output := Unwinding.Keep.

Lemma Hkind0 r o : ckind0 r = Some o -> oreg0 r = o.
Proof. by rewrite /oreg0 => ->. Qed.

Lemma ckind_pub r : pubR0 r -> ckind0 r = Some Unwinding.Keep \/ ckind0 r = Some Unwinding.Clear.
Proof.
  case: r => [x|x|x|f] //= Hp; rewrite /PostLink.ckind.
  - case E: (ARReg x \in callee_saved); [by left | right]. rewrite /= /PostLink.cleared_reg.
    have -> : to_var x \in clear_registers.crp_regs (arch_params.ap_crp x86_params).
    { rewrite /= /x86_clear_regs mem_cat. apply/orP; left. apply: map_f. by case: x Hp E. }
    rewrite /PostLink.kept E /=. by case: x Hp E.
  - right. rewrite /= /PostLink.cleared_xreg.
    have -> : to_var x \in clear_registers.crp_regs (arch_params.ap_crp x86_params).
    { rewrite /= /x86_clear_regs mem_cat. apply/orP; right. apply: map_f. by case: x {Hp}. }
    by [].
Qed.

Lemma Hcompat0 : PostLink.jcompat G0 G0 oreg0 omem0.
Proof.
  split; last by [].
  move=> r /=. rewrite /Unwinding.out_compat /oreg0 => Hp.
  by case: (ckind_pub Hp) => ->.
Qed.

Lemma Hpub0 (t1 t2 : mstate) : pub0 t1 = pub0 t2.
Proof. by []. Qed.

Section BOX.

Variable S : forall t, good t = true -> exists n, Machine.crun c1 B cap xe t n <> None.

Local Notation FX := (Checker.fexport pub0 xleak0 xlen0 xok0 S).

Lemma H_sct0 : Machine.sct_isolated fcode B cap FX.
Proof.
  move=> s D /=. rewrite base0 xe0 => Hpc Hms _ _.
  have := @run_straight 28 0 s D (erefl _) Hpc Hms.
  rewrite /xleak0 /xok0 /xlen0. by case: Machine.run_until => o [[s' D']|] /= [-> H].
Qed.

Lemma xpost_mem t :
  [/\ asm_mem (Machine.dat (Machine.x_post FX t)) = asm_mem (Machine.dat t),
      asm_rip (Machine.dat (Machine.x_post FX t)) = asm_rip (Machine.dat t)
    & asm_reg (Machine.dat (Machine.x_post FX t)) RSP = asm_reg (Machine.dat t) RSP].
Proof.
  rewrite /= /Machine.arrival. case E: Machine.crun => [[s'|]|] //.
  by have [-> -> -> _] := crun_mem E.
Qed.

Lemma xpost_state t : Machine.rsb t = [::] ->
  [/\ Machine.pc (Machine.x_post FX t) = 28%Z, Machine.ms (Machine.x_post FX t) = false
    & Machine.rsb (Machine.x_post FX t) = [::]].
Proof.
  move=> Hr. rewrite /= /Machine.arrival. case E: Machine.crun => [[s'|]|] /=; rewrite ?xe0 //.
  have [Hp Hm] := Machine.crun_arrived _ _ _ _ _ _ _ E. have [_ _ _ ->] := crun_mem E.
  by rewrite Hp xe0 Hm Hr.
Qed.

Lemma boxed_rel s1 s2 s1' s2' : Machine.pc s1 = Machine.pc s2 -> R0 s1' s2' ->
  Machine.boxed B [:: FX] s1 s1' = Machine.boxed B [:: FX] s2 s2'.
Proof.
  move=> Hp. case: s1' => p1 m1 b l; case: s2' => p2 m2 b2 l2 [[/= Hp' [Hb [Hl Ha]]] [I1 I2]].
  subst p2 b2 l2. rewrite /Machine.boxed /= Hp.
  by rewrite (@pre0_rel p1 m1 m2 b l).
Qed.

Lemma U1_0 : Machine.unwind_step C0 fcode B cap [:: FX] R0.
Proof.
  move=> s1 s2 d HR. have := step_rel d HR.
  case: Machine.step => [[s1' o1]|]; case: Machine.step => [[s2' o2]|] //= [-> HR'].
  have Hp : Machine.pc s1 = Machine.pc s2 by case: HR => [[]].
  split => //. split => //. exact: boxed_rel.
Qed.

Lemma call_agree0 : EndToEnd.call_agree pub0 xleak0 xlen0 xok0 S G0 C0 R0.
Proof.
  move=> s1 s2 d s1' s2' o1 o2 HR E1 E2 _ _. have := step_rel d HR.
  by rewrite E1 E2 => -[_ [[_ [_ [_ Ha]]] _]].
Qed.

Lemma Hshape0 :
  EndToEnd.src_shape_x x86_params cparams [:: fn] up0 pred0 pred0 pub0 xleak0 xlen0 xok0 S
    oreg0 omem0.
Proof.
  move=> t Hg. split.
  - move=> r Hr. by rewrite /oreg0 Hr.
  - move=> a /=. have [Em _ _] := xpost_mem t. by rewrite /PostLink.mval Em.
Qed.

Lemma Hinv0 s d s' o : I0 s -> Machine.step lcode B cap s d = Some (s', o) ->
  Machine.boxed B [:: FX] s s' = Some FX -> I0 (Machine.x_post FX s').
Proof.
  move=> Is E _. have := step_rel d (R0_refl Is). rewrite E => -[_ [_ [Is' _]]].
  have [Em Er _] := xpost_mem s'. exact: Idat_same Em Er Is'.
Qed.

Lemma f_sct_S s1 s2 D : R0 s1 s2 ->
  Machine.exec_real C0 fcode B cap s1 D = Machine.exec_real C0 fcode B cap s2 D.
Proof.
  apply: (InstancesX86.x86_robust_sct_inv print_uprogP print_sprogP print_linearP ok_xp ok_fn0 hcrs
            get_fd0 Hck0 Hsrc0 Hshape0 H_sct0 Hkind0 Hcompat0 (fun t1 t2 _ _ _ => Hpub0 t1 t2)
            U1_0 call_agree0 Hinv0).
Qed.

End BOX.

Lemma S0 t : good t = true -> exists n, Machine.crun c1 B cap xe t n <> None.
Proof.
  exact: (EndToEnd.fexport_settles x86_h_params print_uprogP print_sprogP print_linearP ok_xp ok_fn0
            hcrs get_fd0 xret fbd fb_cond fb_tgt Hck0 pub0 xleak0 xlen0 xok0 Hsrc0).
Qed.

Local Notation FX0 := (Checker.fexport pub0 xleak0 xlen0 xok0 S0).

Definition init (m : asmmem) (v : word U64) : mstate :=
  Machine.mkState 100%Z (mem_write_reg MSB_CLEAR RDI v m) false [::].

Lemma init_secret m v : asm_reg (Machine.dat (init m v)) RDI = v.
Proof.
  by rewrite /= /RegMap.set /FinMap.set ffunE eqxx asm_gen_proof.word_extend_CLEAR zero_extend_u.
Qed.

Lemma init_rel m v1 v2 :
  asm_rip m = rip0 -> asm_mem m = mem0 -> R0 (init m v1) (init m v2).
Proof.
  move=> Er Em. apply: R0_intro. split.
  - split => // r. case: r => //= x /andP [/negbTE Hx _].
    by rewrite /RegMap.set /FinMap.set !ffunE Hx.
  - by split => /=; [exact: Er | rewrite Em; reflexivity | rewrite Em].
  - by split => /=; [exact: Er | rewrite Em; reflexivity | rewrite Em].
Qed.

Lemma f_sct_R s1 s2 D : R0 s1 s2 ->
  Machine.exec_real C0 fcode B cap s1 D = Machine.exec_real C0 fcode B cap s2 D.
Proof. exact: (f_sct_S S0). Qed.

Lemma state_eta (s : mstate) :
  s = Machine.mkState (Machine.pc s) (Machine.dat s) (Machine.ms s) (Machine.rsb s).
Proof. by case: s. Qed.

Lemma ideal_step (X : seq (Machine.export asmmem)) fuel s d D :
  Machine.exec_ideal C0 fcode B cap X fuel.+1 s (d :: D) =
  match Machine.step lcode B cap s d with
  | None => [::]
  | Some (s', o) =>
      match Machine.boxed B X s s' with
      | Some x =>
          o ++ Machine.x_leak x (Machine.x_pub x s') D ++
          (if Machine.x_ok x (Machine.x_pub x s') D
           then Machine.exec_ideal C0 fcode B cap X fuel (Machine.x_post x s')
                  (List.skipn (Machine.x_len x (Machine.x_pub x s') D) D)
           else [::])
      | None => o ++ Machine.exec_ideal C0 fcode B cap X fuel s' D
      end
  end.
Proof. by []. Qed.

Lemma f_run m v :
  is_align (asm_rip m) U256 ->
  stack_limit (asm_mem m) = stack_root (asm_mem m) ->
  (wunsigned (stack_limit (asm_mem m)) <= wunsigned (top_stack (asm_mem m)))%Z ->
  asm_reg m RSP = (top_stack (asm_mem m) + wrepr Uptr 8)%R ->
  validw (asm_mem m) Aligned (top_stack (asm_mem m)) U64 ->
  let top := top_stack (asm_mem m) in
  (exists s' o, Machine.step lcode B cap (init m v) Boundary.Dstep = Some (s', o) /\
                Machine.boxed B [:: FX0] (init m v) s' = Some FX0) /\
  Machine.exec_real C0 fcode B cap (init m v) (nseq 31 Boundary.Dstep) =
    [:: JasminEmbed.oaddr top; JasminEmbed.oaddr top; Boundary.Opc 101%Z;
        JasminEmbed.oaddr (0%R : word Uptr)].
Proof.
  move=> Hal Hlr Hlt Hsp Hv top.
  set m1 := mem_write_reg MSB_CLEAR RDI v m.
  have Hsp1 : asm_reg m1 RSP = (top + wrepr Uptr 8)%R.
  { by rewrite /= /RegMap.set /FinMap.set ffunE /=. }
  have Hslot : Discharge.pslot (asm_e := xE) m1 = top.
  { by rewrite /Discharge.pslot /= Hsp1 GRing.addrK. }
  have Hok : Discharge.push_ok (asm_e := xE) m1 by rewrite /Discharge.push_ok Hslot.
  have [m2 Hpush] :=
    elimT (Discharge.push_okP (asm_e := xE) (Discharge.ra_word 101%Z) m1) Hok.
  have [W2 Rsp2 _ _ _ _] := Discharge.push_m_spec Hpush.
  have Hrip2 : asm_rip m2 = asm_rip m.
  { move: Hpush. rewrite /Discharge.push_m truncate_word_u /= /mem_write_mem.
    by case: write => //= ? [<-]. }
  have Hsp2 : asm_reg m2 RSP = top.
  { by rewrite Rsp2 asm_gen_proof.word_extend_CLEAR zero_extend_u Hslot. }
  have SS : stack_stable (asm_mem m) (asm_mem m2) := Memory.write_mem_stable W2.
  set s1 := Machine.mkState 0%Z m2 false [::].
  have Hstep1 : Machine.step lcode B cap (init m v) Boundary.Dstep =
                Some (s1, [:: JasminEmbed.oaddr top]).
  { rewrite /Machine.step /Machine.link /= !B0 /= /C0 /= /Discharge.push_save Hpush Hslot. by []. }
  have Hpre1 : pre0 s1.
  { rewrite /pre0 /= Hrip2 Hal Hsp2 -(ss_top_stack SS) eqxx -(ss_limit SS) -(ss_root SS) /=.
    rewrite {1}Hlr eqxx /=. exact/Z.leb_le. }
  have Hbox1 : Machine.boxed B [:: FX0] (init m v) s1 = Some FX0.
  { by rewrite /Machine.boxed /= B0 /= base0 /= Hpre1. }
  split; first by exists s1, [:: JasminEmbed.oaddr top].
  rewrite (Checker.jasmin_real_ideal_S (asm_d := x86) get_fd0 Hck0 C0 (@H_sct0 S0)).
  rewrite ideal_step Hstep1 Hbox1.
  have Hleak D : Machine.x_leak FX0 (Machine.x_pub FX0 s1) D = [::] by [].
  have Hxok D : Machine.x_ok FX0 (Machine.x_pub FX0 s1) D = steps_ok 28 D by [].
  have Hlen D : Machine.x_len FX0 (Machine.x_pub FX0 s1) D = 28 by [].
  rewrite Hleak Hxok Hlen [steps_ok _ _]/= [List.skipn _ _]/=.
  have Hg1 : good s1 = true by rewrite /JasminEmbed.good /= base0 /= Hpre1.
  have [Hpc2 Hms2 Hrsb2] := xpost_state S0 (erefl : Machine.rsb s1 = [::]).
  have [Em2 Er2 Esp2] := xpost_mem S0 s1.
  have Hrcx : asm_reg (Machine.dat (Machine.x_post FX0 s1)) RCX = 0%R.
  { have [H _ _ _ _] := EndToEnd.fexport_cleared_agrees x86_h_params print_uprogP print_sprogP
      print_linearP ok_xp ok_fn0 hcrs get_fd0 Hck0 (@InstancesX86.x86_Hframe _ sc_sem)
      (@InstancesX86.x86_Hframe _ sc_sem) pub0 xleak0 xlen0 xok0 S0 Hsrc0
      (InstancesX86.x86_Hra print_uprogP print_sprogP print_linearP ok_xp ok_fn0 get_fd0 Hck0 Hsrc0)
      Hg1 Hg1.
    have Hc : PostLink.cleared_reg x86_params fd0 RCX.
    { rewrite /PostLink.cleared_reg.
      have -> : to_var RCX \in clear_registers.crp_regs (arch_params.ap_crp x86_params).
      { rewrite /= /x86_clear_regs mem_cat. apply/orP; left. exact: map_f. }
      by []. }
    exact: (proj1 (H RCX Hc (erefl _))). }
  set s2 := Machine.x_post FX0 s1 in Hpc2 Hms2 Hrsb2 Em2 Er2 Esp2 Hrcx *.
  have Es2 : s2 = Machine.mkState 28%Z (Machine.dat s2) false [::].
  { have := state_eta s2. by rewrite Hpc2 Hms2 Hrsb2. }
  move: (Machine.dat s2) Es2 Em2 Er2 Esp2 Hrcx => d2 -> Em2 Er2 Esp2 Hrcx.
  have Hread :
    read (asm_mem m2) Aligned top reg_size = ok (Discharge.ra_word (asm_e := xE) 101%Z).
  { rewrite -Hslot. exact: writeP_eq W2. }
  have Hstep2 : Machine.step lcode B cap (Machine.mkState 28%Z d2 false [::]) Boundary.Dstep =
                Some (Machine.mkState 101%Z (xret d2).1.2 false [::],
                      [:: JasminEmbed.oaddr top; Boundary.Opc 101%Z]).
  { have Hl : lcode 28%Z = Some (Machine.Iret xret) by rewrite /Machine.link B0 /= fcode_exit.
    rewrite /Machine.step [Machine.pc _]/= Hl /JasminEmbed.x86_xret /=.
    rewrite Esp2 Em2 Hsp2.
    have -> : read (asm_mem (Machine.dat s1)) Aligned top x86_reg_size =
              ok (Discharge.ra_word (asm_e := xE) 101%Z) by exact: Hread.
    have -> : wunsigned (Discharge.ra_word (asm_e := xE) 101%Z) = 101%Z.
    { by rewrite /Discharge.ra_word wunsigned_repr_small. }
    by rewrite B0 /=. }
  set m3 := (xret d2).1.2 in Hstep2 *.
  have Hbox2 : Machine.boxed B [:: FX0] (Machine.mkState 28%Z d2 false [::])
                 (Machine.mkState 101%Z m3 false [::]) = None.
  { by rewrite /Machine.boxed /= B0. }
  have Hstep3 : Machine.step lcode B cap (Machine.mkState 101%Z m3 false [::]) Boundary.Dstep =
                Some (Machine.mkState 102%Z m3 false [::],
                      [:: JasminEmbed.oaddr (0%R : word Uptr)]).
  { have Hl : lcode 101%Z =
        Some (Machine.Ibasic (fun m => m) (fun m => [:: JasminEmbed.oaddr (asm_reg m RCX)]))
      by rewrite /Machine.link B0.
    rewrite /Machine.step [Machine.pc _]/= Hl /=.
    have -> : asm_reg m3 RCX = 0%R.
    { by rewrite /m3 /JasminEmbed.x86_xret /= /RegMap.set /FinMap.set ffunE /= Hrcx. }
    by []. }
  have Hbox3 : Machine.boxed B [:: FX0] (Machine.mkState 101%Z m3 false [::])
                 (Machine.mkState 102%Z m3 false [::]) = None.
  { by rewrite /Machine.boxed /= B0 /= base0. }
  by rewrite ideal_step Hstep2 Hbox2 ideal_step Hstep3 Hbox3.
Qed.

End INSTANCE.

#[local] Existing Instance x86_linux_call_conv.

Section CLOSED.

Context {atoI : arch_toIdent} {syscall_state : Type}
  {sc_sem : syscall.syscall_sem syscall_state}
  {asm_scsem : asm_syscall_sem} {vregs : veneer_regs_info} {avs : asm_veneer_sem}.

Local Notation mstate := (Machine.state asmmem).

Variables (fn : funname) (ii : nat -> instr_info) (al : wsize) (alargs : seq wsize)
  (gnames : seq (var * wsize * Z)).
Variables (ids idp idr : Ident.ident) (fi : fun_info) (si : nat -> instr_info)
  (vi : nat -> var_info).
Variables (fb_cond : addr -> asmmem -> bool) (fb_tgt : addr -> asmmem -> addr) (cap : nat).
Variable cparams : compiler_params (asmop := _asmop).

Local Notation xp := (xp0 fn ii al alargs gnames).
Local Notation up := (up0 fn ids idp idr fi si vi).
Local Notation Lcode :=
  (Checker.fcode (asm_d := x86) xp x86_jmpi_ret [::] [::] (JasminEmbed.x86_xret fbr) fbd fb_cond
     fb_tgt x86_is_fence).
Local Notation L :=
  (Checker.inR (asm_d := x86) xp [::] [::] (boundary_check.reach (asm_d := x86) xp fn)).

(* The compiler run is not proved. Jasmin seals its types of names, so no
   closed term of type [var] or [funname] exists, and the compiler does not
   compute on abstract names. [Hcompile] assumes that Jasmin's compiler maps
   [up] to [xp] for oracles whose printing hooks are the identity, by
   [HpU], [HpS] and [HpL]. [Hclear] assumes that it was asked to clear
   registers in [f]. *)
Hypothesis Hks : Ident.id_kind ids = wsize.Reg (Normal, Direct).
Hypothesis Hkp : Ident.id_kind idp = wsize.Reg (Normal, Direct).
Hypothesis HpU : forall s p, cparams.(print_uprog) s p = p.
Hypothesis HpS : forall s p, cparams.(print_sprog) s p = p.
Hypothesis HpL : forall s p, cparams.(print_linear) s p = p.
Hypothesis Hcompile : compile_prog_to_asm x86_params cparams [:: fn] up = ok xp.
Hypothesis Hclear : clear_registers_info cparams fn <> None.

(* Theorem 6 for [f] and the context [C0]. *)
Theorem thm6_instance (m : asmmem) (v1 v2 : word U64) (D : seq Boundary.directive) :
  Machine.exec_real C0 Lcode L cap (init m v1) D = Machine.exec_real C0 Lcode L cap (init m v2) D.
Proof.
  exact: (f_sct_R fb_cond fb_tgt cap Hks Hkp HpU HpS HpL Hcompile Hclear D
            (init_rel v1 v2 (erefl _) (erefl _))).
Qed.

Theorem thm6_instance_rel (mem0 : mem) (rip0 : pointer) (s1 s2 : mstate) D :
  EndToEnd.with_inv (EndToEnd.R_G G0) (I0 mem0 rip0) s1 s2 ->
  Machine.exec_real C0 Lcode L cap s1 D = Machine.exec_real C0 Lcode L cap s2 D.
Proof. exact: (f_sct_R fb_cond fb_tgt cap Hks Hkp HpU HpS HpL Hcompile Hclear D). Qed.

Theorem thm6_instance_related (m : asmmem) (v1 v2 : word U64) :
  EndToEnd.with_inv (EndToEnd.R_G G0) (I0 (asm_mem m) (asm_rip m)) (init m v1) (init m v2) /\
  (v1 <> v2 -> init m v1 <> init m v2).
Proof.
  split; first exact: (init_rel v1 v2 (erefl _) (erefl _)).
  move=> Hv E. apply: Hv. by rewrite -(init_secret m v1) -(init_secret m v2) E.
Qed.

Theorem thm6_instance_run (m : asmmem) (v : word U64) :
  is_align (asm_rip m) U256 ->
  stack_limit (asm_mem m) = stack_root (asm_mem m) ->
  (wunsigned (stack_limit (asm_mem m)) <= wunsigned (top_stack (asm_mem m)))%Z ->
  asm_reg m RSP = (top_stack (asm_mem m) + wrepr Uptr 8)%R ->
  validw (asm_mem m) Aligned (top_stack (asm_mem m)) U64 ->
  let top := top_stack (asm_mem m) in
  (exists (S : forall t, JasminEmbed.good (asm_d := x86) xp [::] [::] fn pre0 t = true ->
               exists n, Machine.crun (Machine.isolated Lcode L) L cap
                           (JasminEmbed.x_exit_j (asm_d := x86) xp [::] [::] fn
                              (fd0 ii al alargs)) t n <> None)
          s' o,
     let FX := Checker.fexport pub0 xleak0 xlen0 xok0 S in
     Machine.step (Machine.link C0 Lcode L) L cap (init m v) Boundary.Dstep = Some (s', o) /\
     Machine.boxed L [:: FX] (init m v) s' = Some FX) /\
  Machine.exec_real C0 Lcode L cap (init m v) (nseq 31 Boundary.Dstep) =
    [:: JasminEmbed.oaddr top; JasminEmbed.oaddr top; Boundary.Opc 101%Z;
        JasminEmbed.oaddr (0%R : word Uptr)].
Proof.
  move=> Hal Hlr Hlt Hsp Hv top.
  have [[s' [o H]] E] :=
    f_run fb_cond fb_tgt cap Hks Hkp HpU HpS HpL Hcompile Hclear v Hal Hlr Hlt Hsp Hv.
  split; last exact: E.
  eexists _, s', o. exact: H.
Qed.

End CLOSED.

