(* A second concrete instance of Theorem 6 on x86-64, for Section 6.3 and
   Appendix A of the paper, in which the context observes a register
   that the export leaves secret-dependent unless it is cleared.

   Export [g], in examples/thm6-clear.jazz, takes a secret in rdi and a
   public value in rsi, computes their exclusive or in a scratch register,
   rcx, and returns it in rax. With -clear-regs-fence, jasminc prints the
   31 instructions of examples/thm6-clear.s: five moves and exclusive ors,
   register clearing and LFENCE. Without it, jasminc prints the first five
   alone, in examples/thm6-clear-noclear.s, and rcx holds the exclusive or
   of both arguments at the return. Its context is [C0] of InstanceX86.v,
   which calls address 0 from 100 and observes rcx at the return site 101.

   For the cleared assembly [xpc] and its source [upc], this file
   discharges every hypothesis of [InstancesX86.x86_robust_sct_inv] except
   the compiler run, as InstanceX86.v does for its export, in
   [thm6_clear], [thm6_clear_rel], [thm6_clear_related] and
   [thm6_clear_run]. For the assembly without clearing, [xpn], two related
   initial states give different observations in the linked program, by
   [thm6_clear_noclear_run] and [thm6_clear_needed].

   The body of [g] moves the secret into rcx, which the context's labeling
   makes public, before it overwrites rcx. U1 therefore holds for the
   labeling [G0] under an invariant [Ic]. A state meets [Ic] if it is an
   entry state, from which a call is boxed, or holds 0 in rdi. An exit
   state of the box holds 0 in rdi, since rdi is cleared. *)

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
From BoundarySCT Require Import InstanceX86.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Notation addr := Boundary.addr.
Local Notation obs := Boundary.obs.
Local Notation Reg := arch_decl.Reg.

Section VALUES.

Context {syscall_state : Type} {sc_sem : syscall.syscall_sem syscall_state}.

Lemma uop_mov (d s : register) (m : asmmem) :
  asm_reg (uop (MOV U64) [:: Reg d; Reg s] m) d = asm_reg m s.
Proof.
  rewrite /uop /eval_op /exec_instr_op /eval_instr_op /= truncate_word_u /=.
  rewrite /mem_write_vals /= /mem_write_val /= truncate_word_u /=.
  by rewrite /RegMap.set /FinMap.set ffunE eqxx asm_gen_proof.word_extend_CLEAR zero_extend_u.
Qed.

Lemma uop_xor (d s : register) (m : asmmem) :
  asm_reg (uop (XOR U64) [:: Reg d; Reg s] m) d = wxor (asm_reg m d) (asm_reg m s).
Proof.
  rewrite /uop /eval_op /exec_instr_op /eval_instr_op /= !truncate_word_u /=.
  rewrite /mem_write_vals /= /mem_write_val /= truncate_word_u /=.
  by rewrite /RegMap.set /FinMap.set ffunE eqxx asm_gen_proof.word_extend_CLEAR zero_extend_u.
Qed.

Lemma uop_clr (r : register) (m : asmmem) :
  asm_reg (uop (XOR U32) [:: Reg r; Reg r] m) r = 0%R.
Proof.
  rewrite /uop /eval_op /exec_instr_op /eval_instr_op /= !truncate_word_le //=.
  rewrite /mem_write_vals /= /mem_write_val /= truncate_word_u /=.
  rewrite /RegMap.set /FinMap.set ffunE eqxx asm_gen_proof.word_extend_CLEAR.
  by rewrite wxor_xx !zero_extend0.
Qed.

Lemma uop_keep o args (r : register) (m : asmmem) :
  all reg_arg args -> ARReg r \notin dests o args ->
  asm_reg (uop o args m) r = asm_reg m r.
Proof. move=> Hall Hr. have [_ _ _ F] := uop_frame o m Hall. by have /= <- := F _ Hr. Qed.

Lemma uop_mem o args (m : asmmem) : all reg_arg args -> asm_mem (uop o args m) = asm_mem m.
Proof. move=> Hall. by have [-> _ _ _] := uop_frame o m Hall. Qed.

End VALUES.

#[local] Arguments Machine.isolated : simpl never.
#[local] Arguments Machine.link : simpl never.
#[local] Arguments Checker.fcode : simpl never.
#[local] Arguments Checker.inR : simpl never.
#[local] Arguments boundary_check.reach : simpl never.

(* A program with one export, whose body [bd] takes its two arguments in
   rdi and rsi and returns in rax. InstanceX86.v fixes [bd]. Here it is a
   parameter, because this file embeds two bodies. *)
Section CODE.

Context {atoI : arch_toIdent} {syscall_state : Type}
  {sc_sem : syscall.syscall_sem syscall_state}.

#[local] Existing Instance x86_linux_call_conv.

Context {asm_scsem : asm_syscall_sem} {vregs : veneer_regs_info} {avs : asm_veneer_sem}.

Variables (fn : funname) (bd : seq asm_i_r).
Variable ii : nat -> instr_info.
Variables (al : wsize) (alargs : seq wsize) (gnames : seq (var * wsize * Z)).

Definition gbody : asm_code := mkseq (fun k => MkAI (ii k) (nth ALIGN bd k)) (size bd).

Definition gfd : asm_fundef :=
  {| asm_fd_align := al; asm_fd_arg := [:: ARReg RDI; ARReg RSI]; asm_fd_body := gbody;
     asm_fd_res := [:: ARReg RAX]; asm_fd_export := true; asm_fd_total_stack := 0;
     asm_fd_align_args := alargs |}.

Definition gxp : asm_prog :=
  {| asm_globs := [::]; asm_glob_names := gnames; asm_funcs := [:: (fn, gfd)] |}.

Lemma size_gbody : size gbody = size bd.
Proof. by rewrite size_mkseq. Qed.

Lemma onth_gbody k : (k < size bd)%nat ->
  oseq.onth gbody k = Some (MkAI (ii k) (nth ALIGN bd k)).
Proof.
  move=> Hk. have Hs : (k < size gbody)%nat by rewrite size_gbody.
  have [x Hx] := JasminEmbed.onth_lt Hs.
  by rewrite Hx -(JasminEmbed.onth_nth_eq (MkAI (ii 0) ALIGN) Hx) nth_mkseq.
Qed.

Lemma get_gfd : get_fundef (asm_funcs gxp) fn = Some gfd.
Proof. by rewrite /get_fundef /= eqxx. Qed.

Variables (fb_cond : addr -> asmmem -> bool) (fb_tgt : addr -> asmmem -> addr).

Local Notation pro := ([::] : seq ((asmmem -> asmmem) * (asmmem -> seq obs))).
Local Notation xret := (JasminEmbed.x86_xret fbr).
Local Notation fcode :=
  (Checker.fcode (asm_d := x86) gxp x86_jmpi_ret pro pro xret fbd fb_cond fb_tgt x86_is_fence).
Local Notation B :=
  (Checker.inR (asm_d := x86) gxp pro pro (boundary_check.reach (asm_d := x86) gxp fn)).
Local Notation xe := (JasminEmbed.x_exit_j (asm_d := x86) gxp pro pro fn gfd).
Local Notation lay := (JasminEmbed.layout (asm_d := x86) gxp pro pro fn).

Lemma lay_g i : lay i = Z.of_nat i.
Proof. by rewrite /JasminEmbed.layout /= eqxx. Qed.

Lemma base_g : JasminEmbed.base gxp pro pro fn = 0%Z.
Proof. by rewrite /JasminEmbed.base /= eqxx. Qed.

Lemma xe_g : xe = Z.of_nat (size bd).
Proof. by rewrite /JasminEmbed.x_exit_j lay_g size_gbody /= addn0. Qed.

Hypothesis Hcal : boundary_check.callees (asm_d := x86) gxp fn = [::].

Lemma reach_g : Checker.reach gxp fn = [:: fn].
Proof. by rewrite /boundary_check.reach /= Hcal /= eqxx. Qed.

Lemma B_g a : B a = ((0 <=? a) && (a <? Z.of_nat (size bd).+1))%Z.
Proof.
  have E : (JasminEmbed.span (asm_d := x86) pro pro gfd - 1 = Z.of_nat (size bd).+1)%Z.
  { rewrite /JasminEmbed.span.
    have -> : (JasminEmbed.hdr (asm_d := x86) pro gfd + size (asm_fd_body gfd)
               + JasminEmbed.ftl (asm_d := x86) pro gfd
               = (size bd).+1)%nat.
    { by rewrite /JasminEmbed.hdr /JasminEmbed.ftl /= size_gbody add0n addn1. }
    lia. }
  rewrite reach_g /Checker.inR /= orbF /Checker.in_fun /= eqxx.
  by rewrite ?Z.add_0_l E.
Qed.

Lemma Bk_g k : (k < (size bd).+1)%nat -> B (Z.of_nat k) = true.
Proof.
  move=> /ltP Hk. rewrite B_g. apply/andP; split; [apply/Z.leb_le | apply/Z.ltb_lt]; lia.
Qed.

Lemma onth_size_none (T : Type) (s : seq T) : oseq.onth s (size s) = None.
Proof. by elim: s. Qed.

Lemma gcode_basic k o args : (k < size bd)%nat -> nth ALIGN bd k = AsmOp o args ->
  ~~ boundary_check.is_fence_at (asm_d := x86) x86_is_fence (AsmOp o args) ->
  all reg_arg args ->
  exists u lk,
    [/\ fcode (Z.of_nat k) = Some (Machine.Ibasic u lk), forall m, u m = uop o args m
      & forall m, lk m = [::]].
Proof.
  move=> Hk Hn Hnf Hall. have Ho := onth_gbody Hk. rewrite Hn in Ho.
  have Hle : (k <= size (asm_fd_body gfd) + JasminEmbed.ftl (asm_d := x86) pro gfd)%nat.
  { apply: leq_trans (ltnW Hk) _. by rewrite /= size_gbody leq_addr. }
  rewrite -lay_g /Checker.fcode.
  rewrite (Checker.fence_slot_lay (asm_d := x86) pro x86_is_fence get_gfd Hle).
  rewrite Ho /= (negbTE Hnf).
  rewrite (JasminEmbed.jcode_body (asm_d := x86) x86_jmpi_ret pro pro xret fbd fb_cond fb_tgt
             get_gfd Ho) /=.
  eexists _, _. split; first reflexivity.
  - move=> m. rewrite /uop /fbd. by case: eval_op.
  - move=> m. exact: leak_reg.
Qed.

Lemma gcode_fence k : (k < size bd)%nat -> nth ALIGN bd k = AsmOp LFENCE [::] ->
  fcode (Z.of_nat k) = Some Machine.Ifence.
Proof.
  move=> Hk Hn. have Ho := onth_gbody Hk. rewrite Hn in Ho.
  have Hle : (k <= size (asm_fd_body gfd) + JasminEmbed.ftl (asm_d := x86) pro gfd)%nat.
  { apply: leq_trans (ltnW Hk) _. by rewrite /= size_gbody leq_addr. }
  have := Checker.fence_slot_lay (asm_d := x86) pro x86_is_fence get_gfd Hle.
  by rewrite Ho lay_g /Checker.fcode x86_lfence_is_fence_at => ->.
Qed.

Lemma gcode_exit : fcode (Z.of_nat (size bd)) = Some (Machine.Iret xret).
Proof.
  have Hle : (size bd <= size (asm_fd_body gfd) + JasminEmbed.ftl (asm_d := x86) pro gfd)%nat.
  { by rewrite /= size_gbody leq_addr. }
  have := Checker.fence_slot_lay (asm_d := x86) pro x86_is_fence get_gfd Hle.
  have -> : oseq.onth (asm_fd_body gfd) (size bd) = None.
  { by rewrite /= -size_gbody onth_size_none. }
  rewrite lay_g /Checker.fcode => ->.
  have := JasminEmbed.jcode_exit (asm_d := x86) x86_jmpi_ret pro pro xret fbd fb_cond fb_tgt
            get_gfd (erefl true).
  by rewrite lay_g /= size_gbody addn0.
Qed.

End CODE.

Section ENTRY.

Context {atoI : arch_toIdent} {syscall_state : Type}
  {sc_sem : syscall.syscall_sem syscall_state}.

Local Notation mstate := (Machine.state asmmem).
Local Notation xE := (@x86_extra atoI).

Definition entry_ok (m : asmmem) : Prop :=
  [/\ is_align (asm_rip m) U256,
      stack_limit (asm_mem m) = stack_root (asm_mem m),
      (wunsigned (stack_limit (asm_mem m)) <= wunsigned (top_stack (asm_mem m)))%Z,
      asm_reg m RSP = (top_stack (asm_mem m) + wrepr Uptr 8)%R
    & validw (asm_mem m) Aligned (top_stack (asm_mem m)) U64].

Definition at_entry (s : mstate) : Prop :=
  [/\ Machine.pc s = 100%Z, Machine.ms s = false, Machine.rsb s = [::]
    & entry_ok (Machine.dat s)].

Definition zdi (m : asmmem) : Prop := asm_reg m RDI = 0%R.

Variables (mem0 : mem) (rip0 : pointer).

(* Invariant of the relation. U1 needs it, because the body moves the secret
   into rcx, public under [G0], before it overwrites rcx. Besides [Idat], a
   state is an entry state or holds 0 in rdi. *)
Definition Ic (s : mstate) : Prop :=
  Idat mem0 rip0 (Machine.dat s) /\ (zdi (Machine.dat s) \/ at_entry s).

Lemma wr_other (x y : register) (w : word U64) (m : asmmem) :
  y != x -> asm_reg (mem_write_reg MSB_CLEAR x w m) y = asm_reg m y.
Proof. by rewrite /= /RegMap.set /FinMap.set ffunE => /negbTE ->. Qed.

Lemma entry_ok_init m v : entry_ok m -> entry_ok (Machine.dat (init m v)).
Proof. move=> [h1 h2 h3 h4 h5]. split => //. by rewrite /init /= wr_other. Qed.

Lemma entry_push m : entry_ok m ->
  exists m2,
    [/\ Discharge.push_m (asm_e := xE) (Discharge.ra_word (asm_e := xE) 101%Z) m = ok m2,
        Discharge.pslot (asm_e := xE) m = top_stack (asm_mem m),
        pre0 (Machine.mkState 0%Z m2 false [::]),
        asm_reg m2 RSP = top_stack (asm_mem m)
      & read (asm_mem m2) Aligned (top_stack (asm_mem m)) reg_size =
          ok (Discharge.ra_word (asm_e := xE) 101%Z) /\
        forall x, x <> RSP -> asm_reg m2 x = asm_reg m x].
Proof.
  move=> [Hal Hlr Hlt Hsp Hv]. set top := top_stack (asm_mem m).
  have Hslot : Discharge.pslot (asm_e := xE) m = top.
  { by rewrite /Discharge.pslot /= Hsp GRing.addrK. }
  have Hok : Discharge.push_ok (asm_e := xE) m by rewrite /Discharge.push_ok Hslot.
  have [m2 Hpush] :=
    elimT (Discharge.push_okP (asm_e := xE) (Discharge.ra_word 101%Z) m) Hok.
  have [W2 Rsp2 Hoth _ _ _] := Discharge.push_m_spec Hpush.
  have Hrip2 : asm_rip m2 = asm_rip m.
  { move: Hpush. rewrite /Discharge.push_m truncate_word_u /= /mem_write_mem.
    by case: write => //= ? [<-]. }
  have Hsp2 : asm_reg m2 RSP = top.
  { by rewrite Rsp2 asm_gen_proof.word_extend_CLEAR zero_extend_u Hslot. }
  have SS : stack_stable (asm_mem m) (asm_mem m2) := Memory.write_mem_stable W2.
  exists m2. split => //.
  - rewrite /pre0 /= Hrip2 Hal Hsp2 -(ss_top_stack SS) eqxx -(ss_limit SS) -(ss_root SS) /=.
    rewrite {1}Hlr eqxx /=. exact/Z.leb_le.
  - split => //. rewrite -Hslot. exact: writeP_eq W2.
Qed.

Lemma real_step (C Lc : addr -> option (Machine.instr asmmem)) (inL : addr -> bool) cap s d D :
  Machine.exec_real C Lc inL cap s (d :: D) =
  match Machine.step (Machine.link C Lc inL) inL cap s d with
  | None => [::]
  | Some (s', o) => o ++ Machine.exec_real C Lc inL cap s' D
  end.
Proof. by []. Qed.

Lemma ideal_step_g (C Lc : addr -> option (Machine.instr asmmem)) (inL : addr -> bool) cap
    (X : seq (Machine.export asmmem)) fuel s d D :
  Machine.exec_ideal C Lc inL cap X fuel.+1 s (d :: D) =
  match Machine.step (Machine.link C Lc inL) inL cap s d with
  | None => [::]
  | Some (s', o) =>
      match Machine.boxed inL X s s' with
      | Some x =>
          o ++ Machine.x_leak x (Machine.x_pub x s') D ++
          (if Machine.x_ok x (Machine.x_pub x s') D
           then Machine.exec_ideal C Lc inL cap X fuel (Machine.x_post x s')
                  (List.skipn (Machine.x_len x (Machine.x_pub x s') D) D)
           else [::])
      | None => o ++ Machine.exec_ideal C Lc inL cap X fuel s' D
      end
  end.
Proof. by []. Qed.

End ENTRY.

Section CLEARED.

Context {atoI : arch_toIdent} {syscall_state : Type}
  {sc_sem : syscall.syscall_sem syscall_state}.

#[local] Existing Instance x86_linux_call_conv.

Context {asm_scsem : asm_syscall_sem} {vregs : veneer_regs_info} {avs : asm_veneer_sem}.

Local Notation mstate := (Machine.state asmmem).
Local Notation xE := (@x86_extra atoI).
Local Notation jagree := (PostLink.jagree (asm_e := xE)).
Local Notation jpubR := PostLink.jpubR.
Local Notation rval := (PostLink.rval (asm_e := xE)).
Local Notation mval := (PostLink.mval (asm_e := xE)).

Variable fn : funname.

(* Assembly of [g] without clearing, as jasminc prints it in
   examples/thm6-clear-noclear.s. After its third instruction, rcx holds
   the exclusive or of rdi and rsi. *)
Definition bodyn : seq asm_i_r :=
  [:: AsmOp (MOV U64) [:: Reg RAX; Reg RDI]; AsmOp (MOV U64) [:: Reg RCX; Reg RDI];
      AsmOp (XOR U64) [:: Reg RCX; Reg RSI]; AsmOp (XOR U64) [:: Reg RAX; Reg RCX];
      AsmOp (XOR U64) [:: Reg RAX; Reg RDI]].

(* Assembly of [g] with -clear-regs-fence, in examples/thm6-clear.s. *)
Definition bodyc : seq asm_i_r :=
  bodyn
  ++ map clr [:: RCX; RDX; RSI; RDI; R8; R9; R10; R11]
  ++ map clx [:: XMM0; XMM1; XMM2; XMM3; XMM4; XMM5; XMM6; XMM7;
                 XMM8; XMM9; XMM10; XMM11; XMM12; XMM13; XMM14; XMM15]
  ++ [:: AsmOp (CMP U64) [:: Reg RCX; Reg RCX]; AsmOp LFENCE [::]].

Variable ii : nat -> instr_info.
Variables (al : wsize) (alargs : seq wsize) (gnames : seq (var * wsize * Z)).

Definition fdc : asm_fundef := gfd bodyc ii al alargs.
Definition xpc : asm_prog := gxp fn bodyc ii al alargs gnames.

Lemma get_fdc : get_fundef (asm_funcs xpc) fn = Some fdc.
Proof. exact: get_gfd. Qed.

Variables (fb_cond : addr -> asmmem -> bool) (fb_tgt : addr -> asmmem -> addr).
Variable cap : nat.

Local Notation pro := ([::] : seq ((asmmem -> asmmem) * (asmmem -> seq obs))).
Local Notation xret := (JasminEmbed.x86_xret fbr).
Local Notation fcode :=
  (Checker.fcode (asm_d := x86) xpc x86_jmpi_ret pro pro xret fbd fb_cond fb_tgt x86_is_fence).
Local Notation B :=
  (Checker.inR (asm_d := x86) xpc pro pro (boundary_check.reach (asm_d := x86) xpc fn)).
Local Notation xe := (JasminEmbed.x_exit_j (asm_d := x86) xpc pro pro fn fdc).

Lemma calc : boundary_check.callees (asm_d := x86) xpc fn = [::].
Proof. rewrite /boundary_check.callees get_fdc. by vm_compute. Qed.

Lemma base_c : JasminEmbed.base xpc pro pro fn = 0%Z.
Proof. exact: base_g. Qed.

Lemma xe_c : xe = 31%Z.
Proof. exact: xe_g. Qed.

Lemma B_c a : B a = ((0 <=? a) && (a <? 32))%Z.
Proof. exact: (B_g calc). Qed.

Lemma Bk_c k : (k < 32)%nat -> B (Z.of_nat k) = true.
Proof. exact: (Bk_g calc). Qed.

Definition pubR1 (r : asm_typed_reg) : bool :=
  match r with
  | ARReg x => x != RAX
  | AXReg _ => true
  | ARegX _ => false
  | ABReg _ => false
  end.

Definition G1 : PostLink.jlabelling := PostLink.JLab pubR1 (fun _ => true).

Lemma agree1 m1 m2 : jagree G0 m1 m2 -> zdi m1 -> zdi m2 -> jagree G1 m1 m2.
Proof.
  move=> [HaR HaM]. rewrite /zdi => Z1 Z2. split => // r. case: r => //= x Hx.
  - case: (x =P RDI) => [-> | /eqP Hd]; first by rewrite Z1 Z2.
    apply: (HaR (ARReg x)). by rewrite /= Hd Hx.
  - exact: (HaR (AXReg x) (erefl _)).
Qed.

Lemma agree0 m1 m2 : jagree G1 m1 m2 -> jagree G0 m1 m2.
Proof. move=> [HaR HaM]. split => // r Hr. apply: HaR. by case: r Hr => //= x /andP []. Qed.

(* Under [G1], every instruction before the fence has public sources or
   no public destination. Under [G0], the second instruction has neither,
   because it moves rdi into rcx. *)
Lemma body_iok k : (k < 30)%nat -> iok pubR1 (nth ALIGN bodyc k).
Proof. by do 30 (case: k => [|k]; first by vm_compute). Qed.

Lemma second_not_iok : iok pubR0 (nth ALIGN bodyc 1) = false.
Proof. by vm_compute. Qed.

Lemma iokP P ai : iok P ai ->
  exists o args,
    [/\ ai = AsmOp o args, ~~ boundary_check.is_fence_at (asm_d := x86) x86_is_fence ai,
        op_ok P o args & ARReg RSP \notin dests o args].
Proof. case: ai => // o args /and3P [h1 h2 h3]. by exists o, args. Qed.

Lemma body_keeps_rdi k : (k < 30)%nat -> k != 8 ->
  if nth ALIGN bodyc k is AsmOp o args then all reg_arg args && (ARReg RDI \notin dests o args)
  else false.
Proof. by do 30 (case: k => [|k]; first by vm_compute). Qed.

Lemma body_zdi k : (k < 30)%nat ->
  forall o args (m : asmmem), nth ALIGN bodyc k = AsmOp o args -> zdi m -> zdi (uop o args m).
Proof.
  move=> Hk o args m E Zm. case: (k =P 8) E => [-> | /eqP Hk8] E.
  - move: E => /= [<- <-]. exact: uop_clr.
  - have := body_keeps_rdi Hk Hk8. rewrite E => /andP [Hall Hr]. by rewrite /zdi uop_keep.
Qed.

Lemma fcode_basic_c k : (k < 30)%nat ->
  exists o args u lk,
    [/\ fcode (Z.of_nat k) = Some (Machine.Ibasic u lk), forall m, u m = uop o args m,
        forall m, lk m = [::], op_ok pubR1 o args
      & ARReg RSP \notin dests o args /\ forall m : asmmem, zdi m -> zdi (uop o args m)].
Proof.
  move=> Hk. have [o [args [E Hnf Hok Hsp]]] := iokP (body_iok Hk).
  have /andP [Hall _] := Hok.
  have Hk' : (k < size bodyc)%nat by exact: leq_trans Hk _.
  rewrite E in Hnf.
  have [u [lk [Hc Hu Hl]]] := gcode_basic fn ii al alargs gnames fb_cond fb_tgt Hk' E Hnf Hall.
  exists o, args, u, lk. split => //. split => // m. exact: body_zdi E.
Qed.

Lemma fcode_fence_c : fcode 30%Z = Some Machine.Ifence.
Proof.
  exact: (gcode_fence fn ii al alargs gnames fb_cond fb_tgt (erefl : (30 < size bodyc)%nat)
            (erefl _)).
Qed.

Lemma fcode_exit_c : fcode 31%Z = Some (Machine.Iret xret).
Proof. exact: (gcode_exit fn bodyc ii al alargs gnames fb_cond fb_tgt). Qed.

Lemma fcode_cases_c p : B p = true ->
  [\/ exists o args u lk,
        [/\ fcode p = Some (Machine.Ibasic u lk), forall m, u m = uop o args m,
            forall m, lk m = [::], op_ok pubR1 o args
          & ARReg RSP \notin dests o args /\ forall m : asmmem, zdi m -> zdi (uop o args m)],
      fcode p = Some Machine.Ifence
    | p = 31%Z /\ fcode p = Some (Machine.Iret xret)].
Proof.
  rewrite B_c => /andP [/Z.leb_le h1 /Z.ltb_lt h2].
  have Ep : p = Z.of_nat (Z.to_nat p) by rewrite Z2Nat.id.
  have Hk : (Z.to_nat p < 32)%nat by apply/ltP; lia.
  move: (Z.to_nat p) Ep Hk => k -> Hk.
  case: (ltnP k 30) => Hk30.
  - apply: Or31. exact: fcode_basic_c.
  - have [-> | ->] : k = 30 \/ k = 31 by move/leP: Hk30; move/ltP: Hk; lia.
    + apply: Or32. exact: fcode_fence_c.
    + apply: Or33. split; [by [] | exact: fcode_exit_c].
Qed.

Lemma Hck_c :
  Checker.check_export xpc x86_jmpi_ret x86_is_fence x86_before_fence true fn cap = true.
Proof.
  rewrite /boundary_check.check_export (reach_g calc) get_fdc.
  apply/and5P; split.
  - by [].
  - by vm_compute.
  - by rewrite /boundary_check.heights /boundary_check.hstep /= calc.
  - rewrite /= andbT /boundary_check.check_fun get_fdc eqxx /=.
    rewrite /boundary_check.check_body /boundary_check.check_instr eqxx.
    by vm_compute.
  - apply/andP; split; first by vm_compute.
    have -> : label_in_asm_prog (asm_d := x86) xpc = [::] by vm_compute.
    apply/ZleP. exact: Z.lt_le_incl (Z.gt_lt _ _ (wbase_pos _)).
Qed.

Definition xlen1 (_ : seq Z) (_ : seq Boundary.directive) : nat := 31.
Definition xok1 (_ : seq Z) (D : seq Boundary.directive) : bool := steps_ok 31 D.

Local Notation good := (JasminEmbed.good (asm_d := x86) xpc pro pro fn pre0).
Local Notation c1 := (Machine.isolated fcode B).

Lemma run_straight_c n : forall k s D,
  (k + n = 31)%nat -> Machine.pc s = Z.of_nat k -> Machine.ms s = false ->
  (Machine.run_until c1 B cap 31%Z s D).1 = [::] /\
  match (Machine.run_until c1 B cap 31%Z s D).2 with
  | Some (_, D') => steps_ok n D = true /\ D' = List.skipn n D
  | None => steps_ok n D = false
  end.
Proof.
  elim: n => [|n IH] k s D Hk Hpc Hms.
  - have E : k = 31 by rewrite addn0 in Hk.
    have -> : Machine.run_until c1 B cap 31%Z s D = ([::], Some (s, D)).
    { by case: D => [|d D] /=; rewrite Hpc E Hms. }
    by [].
  - have Hk31 : (k < 31)%nat by rewrite -Hk -addSnnS leq_addr.
    have Hne : Z.eqb (Machine.pc s) 31 = false.
    { rewrite Hpc. apply/Z.eqb_neq. move/ltP: Hk31. lia. }
    case: D => [|d D]; first by rewrite /= Hne.
    rewrite [Machine.run_until _ _ _ _ _ _]/= Hne /=.
    have Hcode : c1 (Machine.pc s) = fcode (Z.of_nat k).
    { by rewrite /Machine.isolated Hpc (Bk_c (ltnW Hk31)). }
    rewrite /Machine.step Hcode.
    have HS : forall (u : asmmem) b,
        Machine.pc (Machine.mkState (Machine.pc s + 1)%Z u b (Machine.rsb s)) = Z.of_nat k.+1.
    { move=> u b /=. rewrite Hpc. lia. }
    have Hk' : (k.+1 + n = 31)%nat by rewrite addSnnS.
    case: (ltnP k 30) => Hk30.
    + have [o [args [u [lk [Hc Hu Hlk _ _]]]]] := fcode_basic_c Hk30.
      rewrite Hc. case: d => [|b|a] //=. rewrite Hlk /=.
      have := IH k.+1 _ D Hk' (HS (u (Machine.dat s)) (Machine.ms s)) Hms.
      case: Machine.run_until => o' r /= [E H]. by rewrite E.
    + have E : k = 30 by apply/eqP; rewrite eqn_leq Hk30 -ltnS Hk31.
      rewrite E fcode_fence_c. case: d => [|b|a] //=. rewrite Hms.
      have := IH k.+1 _ D Hk' (HS (Machine.dat s) false) (erefl _).
      case: Machine.run_until => o' r /= [E' H]. by rewrite E'.
Qed.

Variables (mem0 : mem) (rip0 : pointer).

Local Notation Idat := (Idat mem0 rip0).
Local Notation rel_dat := (rel_dat (atoI := atoI) mem0 rip0).
Local Notation Ic := (Ic mem0 rip0).
Local Notation R0 := (EndToEnd.with_inv (EndToEnd.R_G G0) (I0 mem0 rip0)).
Local Notation Rc := (EndToEnd.with_inv (EndToEnd.R_G G0) Ic).
Local Notation lcode := (Machine.link C0 fcode B).

Lemma uop_rel1 o args m1 m2 :
  op_ok pubR1 o args -> rel_dat m1 m2 -> zdi m1 -> zdi m2 ->
  rel_dat (uop o args m1) (uop o args m2).
Proof.
  move=> Hok [Ha I1 I2] Z1 Z2. have /andP [Hall _] := Hok.
  have [M1 P1 _ _] := uop_frame o m1 Hall. have [M2 P2 _ _] := uop_frame o m2 Hall.
  split; [exact: agree0 (uop_agree (G := G1) Hok (agree1 Ha Z1 Z2)) | exact: Idat_same M1 P1 I1
         | exact: Idat_same M2 P2 I2].
Qed.

Definition good1 (u : asmmem -> asmmem) (lk : asmmem -> seq obs) : Prop :=
  (forall m, zdi m -> zdi (u m)) /\
  forall m1 m2, rel_dat m1 m2 -> zdi m1 -> zdi m2 -> lk m1 = lk m2 /\ rel_dat (u m1) (u m2).

Lemma code_cases_c p :
  (exists u lk, lcode p = Some (Machine.Ibasic u lk) /\ p <> 100%Z /\ good1 u lk) \/
  lcode p = Some Machine.Ifence \/
  lcode p = Some (Machine.Iret xret) \/
  (lcode p = Some (Machine.Icall (Discharge.push_save (asm_e := xE) fbd) 0%Z) /\
   B p = false) \/
  lcode p = None.
Proof.
  rewrite /Machine.link. case HB: (B p).
  - have Hp : p <> 100%Z by move: HB; rewrite B_c => /andP [_ /Z.ltb_lt]; lia.
    case: (fcode_cases_c HB) => [[o [args [u [lk [-> Hu Hlk Hok [_ Hz]]]]]] | -> | [_ ->]];
      [left | by right; left | by right; right; left].
    exists u, lk. split => //. split => //. split.
    + move=> m Zm. rewrite Hu. exact: Hz.
    + move=> m1 m2 Hr Z1 Z2. rewrite !Hlk !Hu. split => //. exact: uop_rel1.
  - rewrite /C0. case: Z.eqb_spec => [_|Hp]; first by right; right; right; left.
    case: Z.eqb_spec => [_|_]; last by right; right; right; right.
    left. eexists _, _. split; first reflexivity. split => //. split => //.
    move=> m1 m2 Hr _ _. split => //. case: Hr => [[HaR _] _ _].
    by rewrite (wunsigned_inj (HaR (ARReg RCX) (erefl _))).
Qed.

Lemma step_rel_c d s1 s2 : Rc s1 s2 ->
  match Machine.step lcode B cap s1 d, Machine.step lcode B cap s2 d with
  | None, None => True
  | Some (s1', o1), Some (s2', o2) => o1 = o2 /\ R0 s1' s2'
  | _, _ => False
  end.
Proof.
  case: s1 => p m1 b l; case: s2 => p2 m2 b2 l2 [[/= Hp [Hb [Hl Ha]]] [[I1 Z1] [I2 Z2]]].
  subst p2 b2 l2.
  have Hr : rel_dat m1 m2 by split.
  move=> {I1 I2}. rewrite /Machine.step /=.
  case: (code_cases_c p) => [[u [lk [-> [Hp Hg]]]] | [-> | [-> | [[-> HB] | ->]]]] //.
  - have Z1' : zdi m1 by case: Z1 => // -[/= E]; case: (Hp E).
    have Z2' : zdi m2 by case: Z2 => // -[/= E]; case: (Hp E).
    have [El Hr'] := proj2 Hg _ _ Hr Z1' Z2'. case: d => //=. rewrite El. split => //.
    exact: R0_intro.
  - case: d => //=. case: b {Z1 Z2} => //. split => //. exact: R0_intro.
  - have [Et [Eo Hr']] := xret_rel Hr. move: Et Eo Hr'.
    case: (xret m1) => [[t1 m1'] o1]; case: (xret m2) => [[t2 m2'] o2] /= -> -> Hr'.
    by case: (if B p then l else [::]) => [|r rest]; case: d => //= *; split => //;
      exact: R0_intro.
  - case: d => //=. have [Eo Hr'] := push_rel (p + 1)%Z Hr.
    split; [exact: Eo | exact: R0_intro Hr'].
Qed.

Lemma step_zdi s d s' o :
  Machine.step lcode B cap s d = Some (s', o) -> zdi (Machine.dat s) -> zdi (Machine.dat s').
Proof.
  case: s => p m b l. rewrite /Machine.step /=.
  case: (code_cases_c p) => [[u [lk [-> [Hp Hg]]]] | [-> | [-> | [[-> HB] | ->]]]] //.
  - case: d => //= -[<- _] /=. exact: (proj1 Hg).
  - case: d => //=. by case: b => // -[<- _].
  - rewrite /JasminEmbed.x86_xret /=.
    by case: (if B p then l else [::]) => [|r rest]; case: d => [|b'|a] //= [<- _] /=;
      rewrite /zdi /= /RegMap.set /FinMap.set ffunE.
  - rewrite /Discharge.push_save /=. case: d => //=.
    case E: Discharge.push_m => [m'|] /= [<- _] /= Zm; last exact: Zm.
    have [_ _ H _ _ _] := Discharge.push_m_spec E. by rewrite /zdi H.
Qed.

Lemma c1_step_mem_c s d s' o : Machine.step c1 B cap s d = Some (s', o) ->
  [/\ asm_mem (Machine.dat s') = asm_mem (Machine.dat s),
      asm_rip (Machine.dat s') = asm_rip (Machine.dat s)
    & Machine.pc s <> 31%Z ->
      asm_reg (Machine.dat s') RSP = asm_reg (Machine.dat s) RSP /\
      Machine.rsb s' = Machine.rsb s].
Proof.
  rewrite /Machine.step /Machine.isolated. case HB: (B (Machine.pc s)) => //.
  case: (fcode_cases_c HB) =>
    [[o' [args [u [lk [-> Hu Hlk /andP [Hall _] [Hsp _]]]]]] | -> | [Hp ->]].
  - case: d => //=. move=> [<- _] /=. rewrite Hu.
    have [-> -> _ F] := uop_frame o' (Machine.dat s) Hall. split => // _. split => //.
    by have /= <- := F _ Hsp.
  - case: d => //=. by case: Machine.ms => // -[<- _].
  - rewrite /JasminEmbed.x86_xret /=.
    by case: (Machine.rsb s) => [|r rest]; case: d => [|b|a] //= [<- _].
Qed.

Lemma crun_mem_c n : forall s s', Machine.crun c1 B cap xe s n = Some (Some s') ->
  [/\ asm_mem (Machine.dat s') = asm_mem (Machine.dat s),
      asm_rip (Machine.dat s') = asm_rip (Machine.dat s),
      asm_reg (Machine.dat s') RSP = asm_reg (Machine.dat s) RSP
    & Machine.rsb s' = Machine.rsb s].
Proof.
  elim: n => [|n IH] s s'; rewrite Machine.crun_eq xe_c; case: ifP => Hc.
  - by move=> [<-].
  - by case: Machine.ms.
  - by move=> [<-].
  - case Hm: Machine.ms Hc => //. rewrite andbT => /Z.eqb_neq Hpc.
    case E: Machine.step => [[s1 o]|] //. rewrite -xe_c => /IH [-> -> -> ->].
    have [-> -> H] := c1_step_mem_c E. by have [-> ->] := H Hpc.
Qed.

(* Source of [g], from examples/thm6-clear.jazz, as jasminc gives it to
   the compiler: [r = s; t = s; t = t ^ p; r = r ^ t; r = r ^ s; return r].
   Its variables are four names of kind [reg], and fields that the source
   text does not show are arbitrary. *)
Variables (ids idp idt idr : Ident.ident).
Hypothesis Hks : Ident.id_kind ids = wsize.Reg (Normal, Direct).
Hypothesis Hkp : Ident.id_kind idp = wsize.Reg (Normal, Direct).
Variables (fi : fun_info) (si : nat -> instr_info) (vi : nat -> var_info).

Definition sv : var := {| vtype := aword U64; vname := ids |}.
Definition pv : var := {| vtype := aword U64; vname := idp |}.
Definition tv : var := {| vtype := aword U64; vname := idt |}.
Definition rv : var := {| vtype := aword U64; vname := idr |}.

Definition ufdc : ufundef (asmop := _asmop) :=
  {| f_info := fi; f_contract := None;
     f_tyin := [:: aword U64; aword U64];
     f_params := [:: VarI sv (vi 0); VarI pv (vi 1)];
     f_body :=
       [:: MkI (si 0) (Cassgn (Lvar (VarI rv (vi 2))) AT_none (aword U64)
                         (Pvar (mk_lvar (VarI sv (vi 3)))));
           MkI (si 1) (Cassgn (Lvar (VarI tv (vi 4))) AT_none (aword U64)
                         (Pvar (mk_lvar (VarI sv (vi 5)))));
           MkI (si 2) (Cassgn (Lvar (VarI tv (vi 6))) AT_none (aword U64)
                         (Papp2 (Olxor U64) (Pvar (mk_lvar (VarI tv (vi 7))))
                                            (Pvar (mk_lvar (VarI pv (vi 8))))));
           MkI (si 3) (Cassgn (Lvar (VarI rv (vi 9))) AT_none (aword U64)
                         (Papp2 (Olxor U64) (Pvar (mk_lvar (VarI rv (vi 10))))
                                            (Pvar (mk_lvar (VarI tv (vi 11))))));
           MkI (si 4) (Cassgn (Lvar (VarI rv (vi 12))) AT_none (aword U64)
                         (Papp2 (Olxor U64) (Pvar (mk_lvar (VarI rv (vi 13))))
                                            (Pvar (mk_lvar (VarI sv (vi 14))))))];
     f_tyout := [:: aword U64];
     f_res := [:: VarI rv (vi 15)];
     f_extra := tt |}.

Definition upc : uprog (asmop := _asmop) :=
  {| p_funcs := [:: (fn, ufdc)]; p_globs := [::]; p_extra := tt |}.

#[local] Existing Instance returns_proper.

Lemma src_term_c scs (mm : mem) (a b : word U64) :
  returns (isem_unit upc fn {| fscs := scs; fmem := mm; fvals := [:: Vword a; Vword b] |}).
Proof.
  rewrite /isem_unit.
  rewrite it_sems_core.isem_call_unfold /it_sems_core.isem_fun_body /it_sems_core.kget_fundef.
  rewrite /get_fundef /= eqxx /= bind_ret_l.
  rewrite /isem_pre /sem_pre /get_fundef /= ?eqxx /= bind_ret_l.
  rewrite /initialize_funcall /=.
  rewrite /dc_truncate_val /= /truncate_val /= !truncate_word_u /=.
  rewrite /write_var /set_var /= bind_ret_l.
  set vm1 := (Vm.init.[sv <- Vword a].[pv <- Vword b])%vm.
  have W1s : wd vm1 sv by apply: wd_set => //; right; apply: wd_set => //; left.
  have W1p : wd vm1 pv by apply: wd_set => //; left.
  rewrite /get_gvar /=. have [w1 ->] := get_wd W1s. rewrite /= truncate_word_u /= bind_ret_l.
  set vm2 := (vm1.[rv <- Vword w1])%vm.
  have W2r : wd vm2 rv by apply: wd_set => //; left.
  have W2s : wd vm2 sv by apply: wd_set => //; right.
  have W2p : wd vm2 pv by apply: wd_set => //; right.
  have [w2 ->] := get_wd W2s. rewrite /= truncate_word_u /= bind_ret_l.
  set vm3 := (vm2.[tv <- Vword w2])%vm.
  have W3t : wd vm3 tv by apply: wd_set => //; left.
  have W3r : wd vm3 rv by apply: wd_set => //; right.
  have W3s : wd vm3 sv by apply: wd_set => //; right.
  have W3p : wd vm3 pv by apply: wd_set => //; right.
  have [w3 ->] := get_wd W3t. have [w4 ->] := get_wd W3p.
  rewrite /= /sem_sop2 /= !truncate_word_u /= bind_ret_l.
  set vm4 := (vm3.[tv <- _])%vm.
  have W4t : wd vm4 tv by apply: wd_set => //; left.
  have W4r : wd vm4 rv by apply: wd_set => //; right.
  have W4s : wd vm4 sv by apply: wd_set => //; right.
  have [w5 ->] := get_wd W4r. have [w6 ->] := get_wd W4t.
  rewrite /= /sem_sop2 /= !truncate_word_u /= bind_ret_l.
  set vm5 := (vm4.[rv <- _])%vm.
  have W5r : wd vm5 rv by apply: wd_set => //; left.
  have W5s : wd vm5 sv by apply: wd_set => //; right.
  have [w7 ->] := get_wd W5r. have [w8 ->] := get_wd W5s.
  rewrite /= /sem_sop2 /= !truncate_word_u /= bind_ret_l.
  set vm6 := (vm5.[rv <- _])%vm.
  have W6r : wd vm6 rv by apply: wd_set => //; left.
  rewrite bind_ret_l /finalize_funcall /=. have [w9 ->] := get_wd W6r.
  rewrite /= /dc_truncate_val /= /truncate_val /= truncate_word_u /= bind_ret_l.
  rewrite /isem_post /sem_post /get_fundef /= ?eqxx /= bind_ret_l.
  eexists. reflexivity.
Qed.

Variable cparams : compiler_params (asmop := _asmop).
Hypothesis print_uprogP : forall s p, cparams.(print_uprog) s p = p.
Hypothesis print_sprogP : forall s p, cparams.(print_sprog) s p = p.
Hypothesis print_linearP : forall s p, cparams.(print_linear) s p = p.
Hypothesis ok_xp : compile_prog_to_asm x86_params cparams [:: fn] upc = ok xpc.
Hypothesis hcrs : clear_registers_info cparams fn <> None.

Lemma ok_fnc : fn \in [:: fn].
Proof. by rewrite inE. Qed.

Lemma Hsrc_c : PostLink.src_link upc xpc fn fdc pro pro pre0.
Proof.
  move=> t /andP [_ /and4P [Hal /eqP Hsp /eqP Hlr /Z.leb_le Hlt]].
  set m := Machine.dat t.
  have [s' Hs'] := src_term_c (asm_scs m) (asm_mem m) (asm_reg m RDI) (asm_reg m RSI).
  eexists _, s'. split; last exact: Hs'.
  exists (asm_mem m). rewrite /JasminEmbed.m0_of /= -/m. split => //=.
  - split => //.
    + split => //.
      * apply/ZleP. rewrite Z.add_0_r. exact: Z.lt_le_incl (proj2 (wunsigned_range _)).
      * move=> p /orP [//|]. rewrite /between /zbetween wsize8 /= => /andP [/ZleP h1 /ZleP h2]. lia.
      * move=> i /=. lia.
    + split => // p. rewrite Hlr => -[h1 h2].
      by case: (Z.lt_irrefl _ (Z.le_lt_trans _ _ _ h1 h2)).
  - move=> fd. rewrite get_fdc => -[<-] /=. lia.
  - move=> i. rewrite /stack_alloc_proof_1.wf_arg /get_wptrs /= eqxx /= /wptr_status /= Hks Hkp.
    by case: i => [|[|i]] //=; rewrite nth_nil.
  - rewrite /get_wptrs /= eqxx /= /wptr_status /= Hks Hkp.
    apply: Forall3_cons; first exact: value_uincl_refl.
    apply: Forall3_cons; first exact: value_uincl_refl.
    exact: Forall3_nil.
Qed.

Local Notation ckindc := (PostLink.ckind x86_params cparams [:: fn] upc fn fdc pred0 pred0).

Definition oregc (r : asm_typed_reg) : Unwinding.output :=
  if ckindc r is Some o then o else Unwinding.Secret.

Lemma Hkind_c r o : ckindc r = Some o -> oregc r = o.
Proof. by rewrite /oregc => ->. Qed.

Lemma cleared_c (x : register) : (x != RAX) -> ARReg x \notin callee_saved ->
  PostLink.cleared_reg x86_params fdc x.
Proof.
  move=> Hx Hc. rewrite /PostLink.cleared_reg.
  have -> : to_var x \in clear_registers.crp_regs (arch_params.ap_crp x86_params).
  { rewrite /= /x86_clear_regs mem_cat. apply/orP; left. apply: map_f. by case: x Hx Hc. }
  by case: x Hx Hc.
Qed.

Lemma ckind_pub_c r : pubR0 r -> ckindc r = Some Unwinding.Keep \/ ckindc r = Some Unwinding.Clear.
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

Lemma Hcompat_c : PostLink.jcompat G0 G0 oregc omem0.
Proof.
  split; last by [].
  move=> r /=. rewrite /Unwinding.out_compat /oregc => Hp.
  by case: (ckind_pub_c Hp) => ->.
Qed.

Section BOX.

Variable S : forall t, good t = true -> exists n, Machine.crun c1 B cap xe t n <> None.

Local Notation FX := (Checker.fexport pub0 xleak0 xlen1 xok1 S).

Lemma H_sct_c : Machine.sct_isolated fcode B cap FX.
Proof.
  move=> s D /=. rewrite base_c xe_c => Hpc Hms _ _.
  have := @run_straight_c 31 0 s D (erefl _) Hpc Hms.
  rewrite /xleak0 /xok1 /xlen1. by case: Machine.run_until => o [[s' D']|] /= [-> H].
Qed.

Lemma xpost_mem_c t :
  [/\ asm_mem (Machine.dat (Machine.x_post FX t)) = asm_mem (Machine.dat t),
      asm_rip (Machine.dat (Machine.x_post FX t)) = asm_rip (Machine.dat t)
    & asm_reg (Machine.dat (Machine.x_post FX t)) RSP = asm_reg (Machine.dat t) RSP].
Proof.
  rewrite /= /Machine.arrival. case E: Machine.crun => [[s'|]|] //.
  by have [-> -> -> _] := crun_mem_c E.
Qed.

Lemma xpost_state_c t : Machine.rsb t = [::] ->
  [/\ Machine.pc (Machine.x_post FX t) = 31%Z, Machine.ms (Machine.x_post FX t) = false
    & Machine.rsb (Machine.x_post FX t) = [::]].
Proof.
  move=> Hr. rewrite /= /Machine.arrival. case E: Machine.crun => [[s'|]|] /=; rewrite ?xe_c //.
  have [Hp Hm] := Machine.crun_arrived _ _ _ _ _ _ _ E. have [_ _ _ ->] := crun_mem_c E.
  by rewrite Hp xe_c Hm Hr.
Qed.

Lemma boxed_good_c s s' : Machine.boxed B [:: FX] s s' = Some FX -> good s' = true.
Proof.
  move=> Hbox. have [_ [Hpc [Hms [Hr Hpre]]]] := Machine.boxed_entry _ _ _ _ _ Hbox.
  have Hpc' : Machine.pc s' = JasminEmbed.base (asm_d := x86) xpc pro pro fn := Hpc.
  rewrite /JasminEmbed.good Hpc' Z.eqb_refl Hms Hr /=. exact: Hpre.
Qed.

Lemma xpost_cleared t (x : register) : good t = true -> x != RAX -> ARReg x \notin callee_saved ->
  asm_reg (Machine.dat (Machine.x_post FX t)) x = 0%R.
Proof.
  move=> Hg Hx Hc.
  have [H _ _ _ _] := EndToEnd.fexport_cleared_agrees x86_h_params print_uprogP print_sprogP
    print_linearP ok_xp ok_fnc hcrs get_fdc Hck_c (@InstancesX86.x86_Hframe _ sc_sem)
    (@InstancesX86.x86_Hframe _ sc_sem) pub0 xleak0 xlen1 xok1 S Hsrc_c
    (InstancesX86.x86_Hra print_uprogP print_sprogP print_linearP ok_xp ok_fnc get_fdc Hck_c Hsrc_c)
    Hg Hg.
  exact: (proj1 (H x (cleared_c Hx Hc) (erefl _))).
Qed.

Lemma boxed_rel_c s1 s2 s1' s2' : Machine.pc s1 = Machine.pc s2 -> R0 s1' s2' ->
  Machine.boxed B [:: FX] s1 s1' = Machine.boxed B [:: FX] s2 s2'.
Proof.
  move=> Hp. case: s1' => p1 m1 b l; case: s2' => p2 m2 b2 l2 [[/= Hp' [Hb [Hl Ha]]] [I1 I2]].
  subst p2 b2 l2. have Hr : rel_dat m1 m2 by split.
  by rewrite /Machine.boxed /= Hp (pre0_rel p1 b l Hr).
Qed.

Lemma entry_boxed s d s' o : at_entry s ->
  Machine.step lcode B cap s d = Some (s', o) -> Machine.boxed B [:: FX] s s' = Some FX.
Proof.
  case: s => p m b l [/= -> -> -> He]. have [m2 [Hpush Hslot Hpre _ _]] := entry_push He.
  rewrite /Machine.step /Machine.link /= !B_c /= /C0 /= /Discharge.push_save Hpush.
  case: d => //= -[<- _]. by rewrite /Machine.boxed /= B_c /= base_c /= Hpre.
Qed.

(* U1 for the context and the relation. An unboxed step starts from two
   states that hold 0 in rdi, since a step from an entry state is
   boxed. *)
Lemma U1_c : Machine.unwind_step C0 fcode B cap [:: FX] Rc.
Proof.
  move=> s1 s2 d HR. have := step_rel_c d HR.
  case E1: (Machine.step _ _ _ s1 d) => [[s1' o1]|];
    case E2: (Machine.step _ _ _ s2 d) => [[s2' o2]|] //= [-> HR'].
  have Hp : Machine.pc s1 = Machine.pc s2 by case: HR => [[]].
  have Hb := boxed_rel_c Hp HR'.
  split => //. split => // Hn.
  have N1 : ~ at_entry s1 by move=> A; rewrite (entry_boxed A E1) in Hn.
  have N2 : ~ at_entry s2 by move=> A; rewrite Hb (entry_boxed A E2) in Hn.
  case: HR' => HG [J1 J2]. case: HR => _ [[_ [Z1|//]] [_ [Z2|//]]].
  split => //. split; (split; first by []); left.
  - exact: step_zdi E1 Z1.
  - exact: step_zdi E2 Z2.
Qed.

Lemma call_agree_c : EndToEnd.call_agree pub0 xleak0 xlen1 xok1 S G0 C0 Rc.
Proof.
  move=> s1 s2 d s1' s2' o1 o2 HR E1 E2 _ _. have := step_rel_c d HR.
  by rewrite E1 E2 => -[_ [[_ [_ [_ Ha]]] _]].
Qed.

Lemma Hshape_c :
  EndToEnd.src_shape_x x86_params cparams [:: fn] upc pred0 pred0 pub0 xleak0 xlen1 xok1 S
    oregc omem0.
Proof.
  move=> t Hg. split.
  - move=> r Hr. by rewrite /oregc Hr.
  - move=> a /=. have [Em _ _] := xpost_mem_c t. by rewrite /PostLink.mval Em.
Qed.

Lemma Hinv_c s d s' o : Ic s -> Machine.step lcode B cap s d = Some (s', o) ->
  Machine.boxed B [:: FX] s s' = Some FX -> Ic (Machine.x_post FX s').
Proof.
  move=> Is E Hbox. have HR : Rc s s by [].
  have := step_rel_c d HR. rewrite E => -[_ [_ [Is' _]]].
  have [Em Er _] := xpost_mem_c s'. split; first exact: Idat_same Em Er Is'.
  left. exact: (xpost_cleared (boxed_good_c Hbox)).
Qed.

Lemma g_sct_S s1 s2 D : Rc s1 s2 ->
  Machine.exec_real C0 fcode B cap s1 D = Machine.exec_real C0 fcode B cap s2 D.
Proof.
  apply: (InstancesX86.x86_robust_sct_inv print_uprogP print_sprogP print_linearP ok_xp ok_fnc hcrs
            get_fdc Hck_c Hsrc_c Hshape_c H_sct_c Hkind_c Hcompat_c
            (fun t1 t2 _ _ _ => erefl (pub0 t1)) U1_c call_agree_c Hinv_c).
Qed.

End BOX.

Lemma S_c t : good t = true -> exists n, Machine.crun c1 B cap xe t n <> None.
Proof.
  exact: (EndToEnd.fexport_settles x86_h_params print_uprogP print_sprogP print_linearP ok_xp ok_fnc
            hcrs get_fdc xret fbd fb_cond fb_tgt Hck_c pub0 xleak0 xlen1 xok1 Hsrc_c).
Qed.

Local Notation FXc := (Checker.fexport pub0 xleak0 xlen1 xok1 S_c).

Lemma init_rel_c m v1 v2 :
  asm_rip m = rip0 -> asm_mem m = mem0 -> entry_ok m -> Rc (init m v1) (init m v2).
Proof.
  move=> Er Em He. have [HG [J1 J2]] := init_rel v1 v2 Er Em.
  split => //. split; (split; first by []); right; split => //; exact: entry_ok_init.
Qed.

Lemma g_sct_R s1 s2 D : Rc s1 s2 ->
  Machine.exec_real C0 fcode B cap s1 D = Machine.exec_real C0 fcode B cap s2 D.
Proof. exact: (g_sct_S S_c). Qed.

Lemma g_run m v : entry_ok m ->
  (exists s' o, Machine.step lcode B cap (init m v) Boundary.Dstep = Some (s', o) /\
                Machine.boxed B [:: FXc] (init m v) s' = Some FXc) /\
  Machine.exec_real C0 fcode B cap (init m v) (nseq 34 Boundary.Dstep) =
    [:: JasminEmbed.oaddr (top_stack (asm_mem m)); JasminEmbed.oaddr (top_stack (asm_mem m));
        Boundary.Opc 101%Z; JasminEmbed.oaddr (0%R : word Uptr)].
Proof.
  move=> He. set top := top_stack (asm_mem m).
  pose m1 := mem_write_reg MSB_CLEAR RDI v m.
  have He1 : entry_ok m1 := entry_ok_init v He.
  have [m2 [Hpush Hslot Hpre1 Hsp2 [Hread _]]] := entry_push He1.
  set s1 := Machine.mkState 0%Z m2 false [::].
  have Hstep1 : Machine.step lcode B cap (init m v) Boundary.Dstep =
                Some (s1, [:: JasminEmbed.oaddr top]).
  { rewrite /Machine.step /Machine.link /= !B_c /= /C0 /= /Discharge.push_save Hpush Hslot. by []. }
  have Hbox1 : Machine.boxed B [:: FXc] (init m v) s1 = Some FXc.
  { by rewrite /Machine.boxed /= B_c /= base_c /= Hpre1. }
  split; first by exists s1, [:: JasminEmbed.oaddr top].
  rewrite (Checker.jasmin_real_ideal_S (asm_d := x86) get_fdc Hck_c C0 (@H_sct_c S_c)).
  rewrite ideal_step_g Hstep1 Hbox1.
  have Hleak D : Machine.x_leak FXc (Machine.x_pub FXc s1) D = [::] by [].
  have Hxok D : Machine.x_ok FXc (Machine.x_pub FXc s1) D = steps_ok 31 D by [].
  have Hlen D : Machine.x_len FXc (Machine.x_pub FXc s1) D = 31 by [].
  rewrite Hleak Hxok Hlen [steps_ok _ _]/= [List.skipn _ _]/=.
  have Hg1 : good s1 = true by rewrite /JasminEmbed.good /= base_c /= Hpre1.
  have [Hpc2 Hms2 Hrsb2] := xpost_state_c S_c (erefl : Machine.rsb s1 = [::]).
  have [Em2 Er2 Esp2] := xpost_mem_c S_c s1.
  have Hrcx : asm_reg (Machine.dat (Machine.x_post FXc s1)) RCX = 0%R.
  { exact: (@xpost_cleared S_c s1 RCX Hg1 (erefl _) (erefl _)). }
  set s2 := Machine.x_post FXc s1 in Hpc2 Hms2 Hrsb2 Em2 Er2 Esp2 Hrcx *.
  have Es2 : s2 = Machine.mkState 31%Z (Machine.dat s2) false [::].
  { have := state_eta s2. by rewrite Hpc2 Hms2 Hrsb2. }
  move: (Machine.dat s2) Es2 Em2 Er2 Esp2 Hrcx => d2 -> Em2 Er2 Esp2 Hrcx.
  have Hstep2 : Machine.step lcode B cap (Machine.mkState 31%Z d2 false [::]) Boundary.Dstep =
                Some (Machine.mkState 101%Z (xret d2).1.2 false [::],
                      [:: JasminEmbed.oaddr top; Boundary.Opc 101%Z]).
  { have Hl : lcode 31%Z = Some (Machine.Iret xret) by rewrite /Machine.link B_c /= fcode_exit_c.
    rewrite /Machine.step [Machine.pc _]/= Hl /JasminEmbed.x86_xret /=.
    rewrite Esp2 Em2 Hsp2.
    have -> : read (asm_mem (Machine.dat s1)) Aligned top x86_reg_size =
              ok (Discharge.ra_word (asm_e := xE) 101%Z) by exact: Hread.
    have -> : wunsigned (Discharge.ra_word (asm_e := xE) 101%Z) = 101%Z.
    { by rewrite /Discharge.ra_word wunsigned_repr_small. }
    by rewrite B_c /=. }
  set m3 := (xret d2).1.2 in Hstep2 *.
  have Hbox2 : Machine.boxed B [:: FXc] (Machine.mkState 31%Z d2 false [::])
                 (Machine.mkState 101%Z m3 false [::]) = None.
  { by rewrite /Machine.boxed /= B_c. }
  have Hstep3 : Machine.step lcode B cap (Machine.mkState 101%Z m3 false [::]) Boundary.Dstep =
                Some (Machine.mkState 102%Z m3 false [::],
                      [:: JasminEmbed.oaddr (0%R : word Uptr)]).
  { have Hl : lcode 101%Z =
        Some (Machine.Ibasic (fun m => m) (fun m => [:: JasminEmbed.oaddr (asm_reg m RCX)]))
      by rewrite /Machine.link B_c.
    rewrite /Machine.step [Machine.pc _]/= Hl /=.
    have -> : asm_reg m3 RCX = 0%R.
    { by rewrite /m3 /JasminEmbed.x86_xret /= /RegMap.set /FinMap.set ffunE /= Hrcx. }
    by []. }
  have Hbox3 : Machine.boxed B [:: FXc] (Machine.mkState 101%Z m3 false [::])
                 (Machine.mkState 102%Z m3 false [::]) = None.
  { by rewrite /Machine.boxed /= B_c /= base_c. }
  by rewrite ideal_step_g Hstep2 Hbox2 ideal_step_g Hstep3 Hbox3.
Qed.

End CLEARED.

(* [xpn] is the assembly that jasminc prints without -clear-regs-fence,
   in examples/thm6-clear-noclear.s, linked with the same context. Its run
   is computed in the real world. The checker rejects [xpn], whose body
   does not end with a fence, and no box stands for it. *)
Section NOCLEAR.

Context {atoI : arch_toIdent} {syscall_state : Type}
  {sc_sem : syscall.syscall_sem syscall_state}.

#[local] Existing Instance x86_linux_call_conv.

Context {asm_scsem : asm_syscall_sem} {vregs : veneer_regs_info} {avs : asm_veneer_sem}.

Local Notation xE := (@x86_extra atoI).

Variable fn : funname.
Variable ii : nat -> instr_info.
Variables (al : wsize) (alargs : seq wsize) (gnames : seq (var * wsize * Z)).

Definition xpn : asm_prog := gxp fn bodyn ii al alargs gnames.

Variables (fb_cond : addr -> asmmem -> bool) (fb_tgt : addr -> asmmem -> addr).
Variable cap : nat.

Local Notation pro := ([::] : seq ((asmmem -> asmmem) * (asmmem -> seq obs))).
Local Notation xret := (JasminEmbed.x86_xret fbr).
Local Notation fcode :=
  (Checker.fcode (asm_d := x86) xpn x86_jmpi_ret pro pro xret fbd fb_cond fb_tgt x86_is_fence).
Local Notation B :=
  (Checker.inR (asm_d := x86) xpn pro pro (boundary_check.reach (asm_d := x86) xpn fn)).
Local Notation lcode := (Machine.link C0 fcode B).

Lemma caln : boundary_check.callees (asm_d := x86) xpn fn = [::].
Proof. rewrite /boundary_check.callees (get_gfd fn bodyn ii al alargs gnames). by vm_compute. Qed.

Lemma B_n a : B a = ((0 <=? a) && (a <? 6))%Z.
Proof. exact: (B_g caln). Qed.

Lemma Hck_n :
  Checker.check_export xpn x86_jmpi_ret x86_is_fence x86_before_fence true fn cap = false.
Proof.
  rewrite /boundary_check.check_export (reach_g caln) (get_gfd fn bodyn ii al alargs gnames).
  by vm_compute.
Qed.

Lemma step_n k o args (d0 : asmmem) : (k < 5)%nat -> nth ALIGN bodyn k = AsmOp o args ->
  ~~ boundary_check.is_fence_at (asm_d := x86) x86_is_fence (AsmOp o args) ->
  all reg_arg args ->
  Machine.step lcode B cap (Machine.mkState (Z.of_nat k) d0 false [::]) Boundary.Dstep =
  Some (Machine.mkState (Z.of_nat k + 1)%Z (uop o args d0) false [::], [::]).
Proof.
  move=> Hk E Hnf Hall.
  have [u [lk [Hc Hu Hl]]] :=
    gcode_basic fn ii al alargs gnames fb_cond fb_tgt (Hk : (k < size bodyn)%nat) E Hnf Hall.
  by rewrite /Machine.step /Machine.link /= (Bk_g caln (ltnW Hk)) Hc /= Hu Hl.
Qed.

Lemma n_run m v : entry_ok m ->
  Machine.exec_real C0 fcode B cap (init m v) (nseq 8 Boundary.Dstep) =
    [:: JasminEmbed.oaddr (top_stack (asm_mem m)); JasminEmbed.oaddr (top_stack (asm_mem m));
        Boundary.Opc 101%Z; JasminEmbed.oaddr (wxor v (asm_reg m RSI))].
Proof.
  move=> He. set top := top_stack (asm_mem m).
  pose m1 := mem_write_reg MSB_CLEAR RDI v m.
  have He1 : entry_ok m1 := entry_ok_init v He.
  have [m2 [Hpush Hslot _ Hsp2 [Hread Hoth]]] := entry_push (atoI := atoI) He1.
  have Hs0 : Machine.step lcode B cap (init m v) Boundary.Dstep =
             Some (Machine.mkState 0%Z m2 false [::], [:: JasminEmbed.oaddr top]).
  { rewrite /Machine.step /Machine.link /= !B_n /= /C0 /= /Discharge.push_save Hpush Hslot. by []. }
  pose d1 := uop (MOV U64) [:: Reg RAX; Reg RDI] m2.
  pose d2 := uop (MOV U64) [:: Reg RCX; Reg RDI] d1.
  pose d3 := uop (XOR U64) [:: Reg RCX; Reg RSI] d2.
  pose d4 := uop (XOR U64) [:: Reg RAX; Reg RCX] d3.
  pose d5 := uop (XOR U64) [:: Reg RAX; Reg RDI] d4.
  have Hs1 : Machine.step lcode B cap (Machine.mkState 0%Z m2 false [::]) Boundary.Dstep =
             Some (Machine.mkState 1%Z d1 false [::], [::]).
  { exact: (@step_n 0 _ _ m2 (erefl _) (erefl _) (erefl _) (erefl _)). }
  have Hs2 : Machine.step lcode B cap (Machine.mkState 1%Z d1 false [::]) Boundary.Dstep =
             Some (Machine.mkState 2%Z d2 false [::], [::]).
  { exact: (@step_n 1 _ _ d1 (erefl _) (erefl _) (erefl _) (erefl _)). }
  have Hs3 : Machine.step lcode B cap (Machine.mkState 2%Z d2 false [::]) Boundary.Dstep =
             Some (Machine.mkState 3%Z d3 false [::], [::]).
  { exact: (@step_n 2 _ _ d2 (erefl _) (erefl _) (erefl _) (erefl _)). }
  have Hs4 : Machine.step lcode B cap (Machine.mkState 3%Z d3 false [::]) Boundary.Dstep =
             Some (Machine.mkState 4%Z d4 false [::], [::]).
  { exact: (@step_n 3 _ _ d3 (erefl _) (erefl _) (erefl _) (erefl _)). }
  have Hs5 : Machine.step lcode B cap (Machine.mkState 4%Z d4 false [::]) Boundary.Dstep =
             Some (Machine.mkState 5%Z d5 false [::], [::]).
  { exact: (@step_n 4 _ _ d4 (erefl _) (erefl _) (erefl _) (erefl _)). }
  have Em : asm_mem d5 = asm_mem m2 by rewrite /d5 /d4 /d3 /d2 /d1 !uop_mem.
  have Esp : asm_reg d5 RSP = asm_reg m2 RSP.
  { rewrite /d5 /d4 /d3 /d2 /d1 !uop_keep //; by vm_compute. }
  have Ecx : asm_reg d5 RCX = wxor v (asm_reg m RSI).
  { have -> : asm_reg d5 RCX = asm_reg d4 RCX by apply: uop_keep; by vm_compute.
    have -> : asm_reg d4 RCX = asm_reg d3 RCX by apply: uop_keep; by vm_compute.
    rewrite /d3 uop_xor.
    have -> : asm_reg d2 RSI = asm_reg d1 RSI by apply: uop_keep; by vm_compute.
    have -> : asm_reg d1 RSI = asm_reg m2 RSI by apply: uop_keep; by vm_compute.
    rewrite /d2 uop_mov.
    have -> : asm_reg d1 RDI = asm_reg m2 RDI by apply: uop_keep; by vm_compute.
    have E1 : asm_reg m1 RDI = v := init_secret m v.
    have E2 : asm_reg m1 RSI = asm_reg m RSI by rewrite /m1 wr_other.
    by rewrite Hoth // Hoth // E1 E2. }
  have Hs6 : Machine.step lcode B cap (Machine.mkState 5%Z d5 false [::]) Boundary.Dstep =
             Some (Machine.mkState 101%Z (xret d5).1.2 false [::],
                   [:: JasminEmbed.oaddr top; Boundary.Opc 101%Z]).
  { have Hl : lcode 5%Z = Some (Machine.Iret xret).
    { rewrite /Machine.link B_n /=.
      exact: (gcode_exit fn bodyn ii al alargs gnames fb_cond fb_tgt). }
    rewrite /Machine.step [Machine.pc _]/= Hl /JasminEmbed.x86_xret /=.
    rewrite Esp Em Hsp2.
    have -> : read (asm_mem m2) Aligned top x86_reg_size =
              ok (Discharge.ra_word (asm_e := xE) 101%Z) by exact: Hread.
    have -> : wunsigned (Discharge.ra_word (asm_e := xE) 101%Z) = 101%Z.
    { by rewrite /Discharge.ra_word wunsigned_repr_small. }
    by rewrite B_n /=. }
  set m3 := (xret d5).1.2 in Hs6 *.
  have Hs7 : Machine.step lcode B cap (Machine.mkState 101%Z m3 false [::]) Boundary.Dstep =
             Some (Machine.mkState 102%Z m3 false [::], [:: JasminEmbed.oaddr (asm_reg m3 RCX)]).
  { have Hl : lcode 101%Z =
        Some (Machine.Ibasic (fun m => m) (fun m => [:: JasminEmbed.oaddr (asm_reg m RCX)]))
      by rewrite /Machine.link B_n.
    by rewrite /Machine.step [Machine.pc _]/= Hl. }
  have E3 : asm_reg m3 RCX = wxor v (asm_reg m RSI).
  { by rewrite /m3 /JasminEmbed.x86_xret /= /RegMap.set /FinMap.set ffunE /= Ecx. }
  rewrite [nseq _ _]/=.
  by rewrite real_step Hs0 real_step Hs1 real_step Hs2 real_step Hs3 real_step Hs4 real_step Hs5
    real_step Hs6 real_step Hs7 E3.
Qed.

(* Without clearing, the conclusion of [thm6_clear] fails. Two initial
   states that differ in the secret alone give different observations
   under eight [Dstep] directives. Both runs are committed. *)
Theorem thm6_clear_needed (m : asmmem) (v1 v2 : word U64) :
  entry_ok m -> v1 <> v2 ->
  Machine.exec_real C0 fcode B cap (init m v1) (nseq 8 Boundary.Dstep) <>
  Machine.exec_real C0 fcode B cap (init m v2) (nseq 8 Boundary.Dstep).
Proof.
  move=> He Hv. rewrite !n_run // /JasminEmbed.oaddr => -[/wunsigned_inj E]. apply: Hv.
  have := f_equal (fun x => wxor x (asm_reg m RSI)) E.
  by rewrite -!wxorA wxor_xx ![wxor _ 0]wxorC !wxor0.
Qed.

Theorem thm6_clear_noclear_run (m : asmmem) (v : word U64) :
  entry_ok m ->
  Machine.exec_real C0 fcode B cap (init m v) (nseq 8 Boundary.Dstep) =
    [:: JasminEmbed.oaddr (top_stack (asm_mem m)); JasminEmbed.oaddr (top_stack (asm_mem m));
        Boundary.Opc 101%Z; JasminEmbed.oaddr (wxor v (asm_reg m RSI))].
Proof. exact: n_run. Qed.

End NOCLEAR.

#[local] Existing Instance x86_linux_call_conv.

Section CLOSED.

Context {atoI : arch_toIdent} {syscall_state : Type}
  {sc_sem : syscall.syscall_sem syscall_state}
  {asm_scsem : asm_syscall_sem} {vregs : veneer_regs_info} {avs : asm_veneer_sem}.

Local Notation mstate := (Machine.state asmmem).

Variables (fn : funname) (ii : nat -> instr_info) (al : wsize) (alargs : seq wsize)
  (gnames : seq (var * wsize * Z)).
Variables (ids idp idt idr : Ident.ident) (fi : fun_info) (si : nat -> instr_info)
  (vi : nat -> var_info).
Variables (fb_cond : addr -> asmmem -> bool) (fb_tgt : addr -> asmmem -> addr) (cap : nat).
Variable cparams : compiler_params (asmop := _asmop).

Local Notation xp := (xpc fn ii al alargs gnames).
Local Notation up := (upc fn ids idp idt idr fi si vi).
Local Notation Lcode :=
  (Checker.fcode (asm_d := x86) xp x86_jmpi_ret [::] [::] (JasminEmbed.x86_xret fbr) fbd fb_cond
     fb_tgt x86_is_fence).
Local Notation L :=
  (Checker.inR (asm_d := x86) xp [::] [::] (boundary_check.reach (asm_d := x86) xp fn)).

(* Premises, as in InstanceX86.v. *)
Hypothesis Hks : Ident.id_kind ids = wsize.Reg (Normal, Direct).
Hypothesis Hkp : Ident.id_kind idp = wsize.Reg (Normal, Direct).
Hypothesis HpU : forall s p, cparams.(print_uprog) s p = p.
Hypothesis HpS : forall s p, cparams.(print_sprog) s p = p.
Hypothesis HpL : forall s p, cparams.(print_linear) s p = p.
Hypothesis Hcompile : compile_prog_to_asm x86_params cparams [:: fn] up = ok xp.
Hypothesis Hclear : clear_registers_info cparams fn <> None.

(* Theorem 6 for [g] and the context [C0]. *)
Theorem thm6_clear (m : asmmem) (v1 v2 : word U64) (D : seq Boundary.directive) :
  entry_ok m ->
  Machine.exec_real C0 Lcode L cap (init m v1) D = Machine.exec_real C0 Lcode L cap (init m v2) D.
Proof.
  move=> He.
  exact: (g_sct_R fb_cond fb_tgt cap Hks Hkp HpU HpS HpL Hcompile Hclear D
            (init_rel_c v1 v2 (erefl _) (erefl _) He)).
Qed.

Theorem thm6_clear_rel (mem0 : mem) (rip0 : pointer) (s1 s2 : mstate) D :
  EndToEnd.with_inv (EndToEnd.R_G G0) (Ic mem0 rip0) s1 s2 ->
  Machine.exec_real C0 Lcode L cap s1 D = Machine.exec_real C0 Lcode L cap s2 D.
Proof. exact: (g_sct_R fb_cond fb_tgt cap Hks Hkp HpU HpS HpL Hcompile Hclear D). Qed.

Theorem thm6_clear_related (m : asmmem) (v1 v2 : word U64) :
  entry_ok m ->
  EndToEnd.with_inv (EndToEnd.R_G G0) (Ic (asm_mem m) (asm_rip m)) (init m v1) (init m v2) /\
  (v1 <> v2 -> init m v1 <> init m v2).
Proof.
  move=> He. split; first exact: (init_rel_c v1 v2 (erefl _) (erefl _) He).
  move=> Hv E. apply: Hv. by rewrite -(init_secret m v1) -(init_secret m v2) E.
Qed.

Theorem thm6_clear_run (m : asmmem) (v : word U64) :
  entry_ok m ->
  (exists (S : forall t, JasminEmbed.good (asm_d := x86) xp [::] [::] fn pre0 t = true ->
               exists n, Machine.crun (Machine.isolated Lcode L) L cap
                           (JasminEmbed.x_exit_j (asm_d := x86) xp [::] [::] fn
                              (fdc ii al alargs)) t n <> None)
          s' o,
     let FX := Checker.fexport pub0 xleak0 xlen1 xok1 S in
     Machine.step (Machine.link C0 Lcode L) L cap (init m v) Boundary.Dstep = Some (s', o) /\
     Machine.boxed L [:: FX] (init m v) s' = Some FX) /\
  Machine.exec_real C0 Lcode L cap (init m v) (nseq 34 Boundary.Dstep) =
    [:: JasminEmbed.oaddr (top_stack (asm_mem m)); JasminEmbed.oaddr (top_stack (asm_mem m));
        Boundary.Opc 101%Z; JasminEmbed.oaddr (0%R : word Uptr)].
Proof.
  move=> He.
  have [[s' [o H]] E] := g_run fb_cond fb_tgt cap Hks Hkp HpU HpS HpL Hcompile Hclear v He.
  split; last exact: E.
  eexists _, s', o. exact: H.
Qed.

End CLOSED.
