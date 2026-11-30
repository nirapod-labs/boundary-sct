(* Call agreement for x86-64 [call], for ARMv8-A [bl] and for entries
   without a call, and the zeroized stack window at an export's exit, for
   Sections 5.2 and 6.2 of the paper.

   Machine.v fixes no semantics for the instruction that enters an
   export, so EndToEnd.v states call agreement, [EndToEnd.call_agree], as
   an obligation on the context. Sections PUSH, ENTER and CALL discharge
   it for a context whose calls into the export are one of two standard
   call instructions. One is [call], which pushes the return address
   through [push_save], with theorems [call_agree_push_inv] and
   [call_agree_push_RG]. The other is [bl], which writes the link register
   through [lr_save], with theorem [call_agree_bl]. Their conditions
   concern the labelings [G] and [Gin] and, for [call], a push's outcome,
   which agreement on [G] does not determine.

   The same theorems cover every other instruction of the context that
   enters the export. A jump, an indirect jump, a branch and a fence leave
   data unchanged, by [Machine.keeps_data], so agreement on [Gin] follows
   from agreement on [G] and the inclusion of [Gin] in [G]. A tail call
   from a wrapper, a jump through a linkage stub and a call through a
   pointer enter in this way. A return whose target is the entry and a
   basic instruction just before the entry change data, so [enter_ctx]
   asks that their data functions keep agreement. Standard returns meet
   it, by [pop_ret_agree] and [lr_ret_agree].

   For each byte of the stack window below the entry stack pointer,
   Jasmin's end-to-end theorem says only that it is unchanged or 0, which
   allows two runs to end with different windows, as
   [zeroized_p_two_outcomes] shows. Section ZERO assumes instead that
   every byte of this window reads 0, [zero_window], a fact that
   ZeroWindow.v proves from the compiler. From it, each run's window reads
   0 after the box, by [zero_window_xpost], and two runs agree there, by
   [zero_window_agree_G]. *)

From mathcomp Require Import ssreflect ssrfun ssrbool ssrnat eqtype seq fintype finfun ssralg.
From Stdlib Require Import ZArith.
From ITree Require Import ITree ITreeFacts.
From Jasmin Require Import utils word wsize var label memory_model low_memory arch_decl arch_sem
  arch_extra sem_params_of_arch_extra compiler.
From Jasmin Require Import expr sem_params it_compiler_proof.
From Jasmin Require arch_params asm_gen_proof.
From BoundarySCT Require Boundary Machine JasminEmbed Unwinding Checker PostLink EndToEnd.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Notation addr := Boundary.addr.
Local Notation obs := Boundary.obs.

Section PUSH.

Context {reg regx xreg rflag cond asm_op extra_op syscall_state : Type}
  {sc_sem : syscall.syscall_sem syscall_state}
  {asm_e : asm_extra reg regx xreg rflag cond asm_op extra_op}.

Definition ra_word (ra : addr) : wreg := wrepr Uptr ra.

Definition pslot (m : asmmem) : pointer :=
  (asm_reg m ad_rsp - wrepr Uptr (wsize_size Uptr))%R.

Definition in_slot (m : asmmem) (a : pointer) : bool :=
  let i := sub a (pslot m) in (0 <=? i)%Z && (i <? wsize_size Uptr)%Z.

Definition push_m (w : wreg) (m : asmmem) : exec asmmem :=
  Let sp := truncate_word Uptr (asm_reg m ad_rsp) in
  Let m1 := mem_write_mem Aligned (sp - wrepr Uptr (wsize_size Uptr))%R w m in
  ok (mem_write_reg MSB_CLEAR ad_rsp (sp - wrepr Uptr (wsize_size Uptr))%R m1).

Lemma eval_PUSH_m w s :
  eval_PUSH w s =
    Let m' := push_m w (asm_m s) in
    ok {| asm_m := m'; asm_f := asm_f s; asm_c := asm_c s; asm_ip := (asm_ip s).+1 |}.
Proof. rewrite /eval_PUSH /push_m truncate_word_u /=. by case: mem_write_mem. Qed.

Definition push_ok (m : asmmem) : bool := validw (asm_mem m) Aligned (pslot m) Uptr.

Lemma push_okP w m : reflect (exists m', push_m w m = ok m') (push_ok m).
Proof.
  rewrite /push_m truncate_word_u /= /mem_write_mem /push_ok -/(pslot m).
  apply: (iffP (writeV w _ _ _)).
  - by move=> [m1 ->]; eexists.
  - move=> [m' H]. move: H. case: write => //= m1 _. by eexists.
Qed.

Lemma push_m_spec w m m' : push_m w m = ok m' ->
  [/\ write (asm_mem m) Aligned (pslot m) w = ok (asm_mem m'),
      asm_reg m' ad_rsp = word_extend MSB_CLEAR (asm_reg m ad_rsp) (pslot m),
      forall x, x <> ad_rsp -> asm_reg m' x = asm_reg m x,
      asm_regx m' = asm_regx m, asm_xreg m' = asm_xreg m & asm_flag m' = asm_flag m].
Proof.
  rewrite /push_m truncate_word_u /= /mem_write_mem -/(pslot m).
  case Hw: write => [mem'|] //= [<-] /=.
  rewrite /RegMap.set /FinMap.set. split => //.
  - by rewrite ffunE eqxx.
  - move=> x hx. rewrite ffunE. by case: eqP.
Qed.

(* [push_save] models an x86-64 [call] of the context. It pushes the
   return address [ra]. If this push fails, the fallback [fbc] gives the
   data from the call's address, ra - 1, and the old data, as in
   JasminEmbed.v. Each call observes its push slot, as [JasminEmbed.leak]
   does for CALL. Unlike Jasmin's CALL, it applies no veneer,
   [st_veneer]. *)
Definition push_save (fbc : addr -> asmmem -> asmmem) (ra : addr) (m : asmmem)
  : asmmem * seq obs :=
  (if push_m (ra_word ra) m is Ok m' then m' else fbc (ra - 1)%Z m,
   [:: JasminEmbed.oaddr (pslot m)]).

Definition lr_save (lr : reg_t) (ra : addr) (m : asmmem) : asmmem * seq obs :=
  (mem_write_reg MSB_CLEAR lr (ra_word ra) m, [::]).

Local Notation jagree := PostLink.jagree.
Local Notation jpubR := PostLink.jpubR.
Local Notation jpubM := PostLink.jpubM.
Local Notation rval := PostLink.rval.
Local Notation mval := PostLink.mval.

(* [G] need not make the push slot public, because both runs write equal
   words at equal addresses, since sp is public. *)
Lemma push_m_agree w m1 m2 m1' m2' (G Gin : PostLink.jlabelling) :
  push_m w m1 = ok m1' -> push_m w m2 = ok m2' ->
  jpubR G (ARReg ad_rsp) -> jagree G m1 m2 ->
  (forall r, jpubR Gin r -> jpubR G r) ->
  (forall a, jpubM Gin a -> jpubM G a \/ in_slot m1 a) ->
  jagree Gin m1' m2'.
Proof.
  move=> E1 E2 Hrsp [HaR HaM] HinR HinM.
  have [W1 R1 X1 RX1 XX1 F1] := push_m_spec E1.
  have [W2 R2 X2 RX2 XX2 F2] := push_m_spec E2.
  have Hsp : asm_reg m1 ad_rsp = asm_reg m2 ad_rsp
    by apply: wunsigned_inj; exact: (HaR _ Hrsp).
  have Hsl : pslot m1 = pslot m2 by rewrite /pslot Hsp.
  split.
  - move=> r /HinR hG. have := HaR r hG.
    case: r hG => x hG /=; rewrite ?RX1 ?RX2 ?XX1 ?XX2 ?F1 ?F2 //.
    case: (x =P ad_rsp :> ceqT_eqType) => [-> _ | hx]; first by rewrite R1 R2 Hsp Hsl.
    by rewrite (X1 _ hx) (X2 _ hx).
  - move=> a ha. rewrite /mval (write_read8 W1) (write_read8 W2) /= -Hsl.
    case: ifP => // hout.
    case: (HinM a ha) => [hG | hin]; first exact: HaM a hG.
    by move: hin; rewrite /in_slot hout.
Qed.

Lemma push_save_agree fbc ra m1 m2 (G Gin : PostLink.jlabelling) :
  jpubR G (ARReg ad_rsp) -> jagree G m1 m2 ->
  (forall r, jpubR Gin r -> jpubR G r) ->
  (forall a, jpubM Gin a -> jpubM G a \/ in_slot m1 a) ->
  push_ok m1 -> push_ok m2 ->
  jagree Gin (push_save fbc ra m1).1 (push_save fbc ra m2).1.
Proof.
  move=> Hrsp Hag HinR HinM /(push_okP (ra_word ra)) [m1' E1] /(push_okP (ra_word ra)) [m2' E2].
  rewrite /push_save E1 E2 /=. exact: push_m_agree E1 E2 Hrsp Hag HinR HinM.
Qed.

Lemma push_save_fail fbc ra m : ~~ push_ok m -> (push_save fbc ra m).1 = fbc (ra - 1)%Z m.
Proof.
  move=> /negP hn. rewrite /push_save.
  case E: push_m => [m'|] //=. by case: hn; apply/(push_okP (ra_word ra)); exists m'.
Qed.

(* For [lr_save], agreement on [G] gives agreement on [Gin] when every
   register public under [Gin] is x30 or public under [G], and every byte
   public under [Gin] is public under [G]. [G] need not make x30 public.
   With MSB_CLEAR, a written value does not depend on the old one, by
   [word_extend_CLEAR]. This value is the return address, equal in two
   related states because their pcs are equal. *)
Lemma lr_save_agree lr ra m1 m2 (G Gin : PostLink.jlabelling) :
  jagree G m1 m2 ->
  (forall r, jpubR Gin r -> r = ARReg lr \/ jpubR G r) ->
  (forall a, jpubM Gin a -> jpubM G a) ->
  jagree Gin (lr_save lr ra m1).1 (lr_save lr ra m2).1.
Proof.
  move=> [HaR HaM] HinR HinM. split; last by move=> a /HinM; exact: HaM.
  move=> r hin. case: (HinR r hin) => [-> | hG] /=.
  - rewrite /RegMap.set /FinMap.set !ffunE eqxx.
    by rewrite !asm_gen_proof.word_extend_CLEAR.
  - have := HaR r hG. case: r {hin} hG => x hG //=.
    rewrite /RegMap.set /FinMap.set !ffunE.
    case: eqP => // _. by rewrite !asm_gen_proof.word_extend_CLEAR.
Qed.

Lemma jagree_sub (G Gin : PostLink.jlabelling) m1 m2 :
  (forall r, jpubR Gin r -> jpubR G r) ->
  (forall a, jpubM Gin a -> jpubM G a) ->
  jagree G m1 m2 -> jagree Gin m1 m2.
Proof.
  move=> HinR HinM [HaR HaM].
  split; [by move=> r /HinR; exact: HaR | by move=> a /HinM; exact: HaM].
Qed.

Lemma pop_ret_agree fbr m1 m2 (G Gin : PostLink.jlabelling) :
  jpubR G (ARReg ad_rsp) -> jagree G m1 m2 ->
  (forall r, jpubR Gin r -> jpubR G r) ->
  (forall a, jpubM Gin a -> jpubM G a) ->
  jagree Gin (JasminEmbed.x86_xret fbr m1).1.2 (JasminEmbed.x86_xret fbr m2).1.2.
Proof.
  move=> Hrsp [HaR HaM] HinR HinM.
  have Hsp : asm_reg m1 ad_rsp = asm_reg m2 ad_rsp
    by apply: wunsigned_inj; exact: (HaR _ Hrsp).
  split; last by move=> a /HinM; exact: HaM.
  move=> r /HinR hG. have := HaR r hG. case: r hG => x hG //=.
  rewrite /RegMap.set /FinMap.set !ffunE.
  case: eqP => // _ _. by rewrite !asm_gen_proof.word_extend_CLEAR Hsp.
Qed.

Lemma lr_ret_agree lr m1 m2 (G Gin : PostLink.jlabelling) :
  jagree G m1 m2 ->
  (forall r, jpubR Gin r -> r = ARReg lr \/ jpubR G r) ->
  (forall a, jpubM Gin a -> jpubM G a) ->
  (JasminEmbed.arm_xret lr m1).1.1 = (JasminEmbed.arm_xret lr m2).1.1 ->
  jagree Gin (JasminEmbed.arm_xret lr m1).1.2 (JasminEmbed.arm_xret lr m2).1.2.
Proof.
  move=> [HaR HaM] HinR HinM /= Et.
  split; last by move=> a /HinM; exact: HaM.
  move=> r hin. case: (HinR r hin) => [-> | hG] //. exact: HaR.
Qed.

End PUSH.

(* This section concerns the instructions of a context [C] outside a
   region [inB] whose outcome is the address [entry]. CALL takes [inB] as
   the export's region, and MultiExport.v as the union of all regions. *)
Section ENTER.

Context {reg regx xreg rflag cond asm_op extra_op syscall_state : Type}
  {sc_sem : syscall.syscall_sem syscall_state}
  {asm_e : asm_extra reg regx xreg rflag cond asm_op extra_op}.

Local Notation mstate := (Machine.state asmmem).
Local Notation jagree := PostLink.jagree.
Local Notation jpubR := PostLink.jpubR.
Local Notation jpubM := PostLink.jpubM.

Variables (G Gin : PostLink.jlabelling).
Variable C : addr -> option (Machine.instr asmmem).
Variables (inB : addr -> bool) (entry : addr).

(* [enter_ctx] is a condition on the two kinds of instruction that can
   enter and change data without being a call. A basic instruction just
   before [entry] falls through into it, and a return may have [entry] as
   its target. Their data functions must take data that agree on [G] to
   data that agree on [Gin]. A context with no basic instruction at
   entry - 1 and with standard returns meets [enter_ctx], by
   [enter_ctx_pop] and [enter_ctx_lr]. *)
Definition enter_ctx : Prop :=
  forall a i, inB a = false -> C a = Some i ->
    match i with
    | Machine.Ibasic u _ =>
        (a + 1)%Z = entry -> forall m1 m2, jagree G m1 m2 -> jagree Gin (u m1) (u m2)
    | Machine.Iret load =>
        forall m1 m2, jagree G m1 m2 ->
          (load m1).1.1 = entry -> (load m2).1.1 = entry ->
          jagree Gin (load m1).1.2 (load m2).1.2
    | _ => True
    end.

Lemma enter_ctx_pop fbr :
  (forall u lk, C (entry - 1)%Z <> Some (Machine.Ibasic u lk)) ->
  (forall a load, inB a = false -> C a = Some (Machine.Iret load) ->
     load = JasminEmbed.x86_xret fbr) ->
  jpubR G (ARReg ad_rsp) ->
  (forall r, jpubR Gin r -> jpubR G r) ->
  (forall a, jpubM Gin a -> jpubM G a) ->
  enter_ctx.
Proof.
  move=> Hb Hr Hrsp HinR HinM a i HB HC.
  case: i HC => [u lk|c t|t|tg|sv t|load|] HC //=.
  - move=> Ea. case: (Hb u lk). by rewrite -Ea Z.add_simpl_r.
  - move=> m1 m2 Hag _ _. rewrite (Hr _ _ HB HC).
    exact: pop_ret_agree Hrsp Hag HinR HinM.
Qed.

Lemma enter_ctx_lr lr :
  (forall u lk, C (entry - 1)%Z <> Some (Machine.Ibasic u lk)) ->
  (forall a load, inB a = false -> C a = Some (Machine.Iret load) ->
     load = JasminEmbed.arm_xret lr) ->
  (forall r, jpubR Gin r -> r = ARReg lr \/ jpubR G r) ->
  (forall a, jpubM Gin a -> jpubM G a) ->
  enter_ctx.
Proof.
  move=> Hb Hr HinR HinM a i HB HC.
  case: i HC => [u lk|c t|t|tg|sv t|load|] HC //=.
  - move=> Ea. case: (Hb u lk). by rewrite -Ea Z.add_simpl_r.
  - rewrite (Hr _ _ HB HC) => m1 m2 Hag E1 E2.
    apply: lr_ret_agree Hag HinR HinM _. by rewrite E1 E2.
Qed.

Definition keep_site (R : mstate -> mstate -> Prop) : Prop :=
  forall s1 s2 i, R s1 s2 -> inB (Machine.pc s1) = false ->
    C (Machine.pc s1) = Some i -> Machine.keeps_data i ->
    (Machine.outcome i (Machine.pc s1) (Machine.dat s1)).1 = entry ->
    jagree Gin (Machine.dat s1) (Machine.dat s2).

Lemma keep_site_sub (R : mstate -> mstate -> Prop) :
  (forall s1 s2, R s1 s2 -> EndToEnd.R_G G s1 s2) ->
  (forall r, jpubR Gin r -> jpubR G r) ->
  (forall a, jpubM Gin a -> jpubM G a) ->
  keep_site R.
Proof.
  move=> HRG HinR HinM s1 s2 i HR _ _ _ _.
  have [_ [_ [_ Hag]]] := HRG _ _ HR. exact: jagree_sub HinR HinM Hag.
Qed.

(* [lr_keep_site lr R] is [keep_site R] for the link register alone. If
   [Gin] makes [lr] public, two related states that enter without a call
   hold equal values in it. After [bl], [lr] holds the return address,
   which is public. At a tail call, [lr] holds the return address of the
   wrapper. *)
Definition lr_keep_site (lr : reg_t) (R : mstate -> mstate -> Prop) : Prop :=
  forall s1 s2 i, R s1 s2 -> inB (Machine.pc s1) = false ->
    C (Machine.pc s1) = Some i -> Machine.keeps_data i ->
    (Machine.outcome i (Machine.pc s1) (Machine.dat s1)).1 = entry ->
    jpubR Gin (ARReg lr) ->
    PostLink.rval (Machine.dat s1) (ARReg lr) = PostLink.rval (Machine.dat s2) (ARReg lr).

Lemma lr_keep_site_pub lr (R : mstate -> mstate -> Prop) :
  (forall s1 s2, R s1 s2 -> EndToEnd.R_G G s1 s2) ->
  (jpubR Gin (ARReg lr) -> jpubR G (ARReg lr)) ->
  lr_keep_site lr R.
Proof.
  move=> HRG Hlr s1 s2 i HR _ _ _ _ /Hlr hG.
  have [_ [_ [_ [HaR _]]]] := HRG _ _ HR. exact: HaR.
Qed.

Lemma keep_site_lr lr (R : mstate -> mstate -> Prop) :
  (forall s1 s2, R s1 s2 -> EndToEnd.R_G G s1 s2) ->
  (forall r, jpubR Gin r -> r = ARReg lr \/ jpubR G r) ->
  (forall a, jpubM Gin a -> jpubM G a) ->
  lr_keep_site lr R -> keep_site R.
Proof.
  move=> HRG HinR HinM Hlr s1 s2 i HR HB HC Hk He.
  have [_ [_ [_ [HaR HaM]]]] := HRG _ _ HR.
  split; last by move=> a /HinM; exact: HaM.
  move=> r hin. case: (HinR r hin) => [Er | hG]; last exact: HaR.
  subst r. exact: (Hlr _ _ _ HR HB HC Hk He hin).
Qed.

Lemma enter_agree a i m1 m2 d1 d2 :
  enter_ctx -> inB a = false -> C a = Some i ->
  Machine.outcome i a m1 = (entry, d1) -> Machine.outcome i a m2 = (entry, d2) ->
  jagree G m1 m2 ->
  (forall save, i = Machine.Icall save entry ->
     jagree Gin (save (a + 1)%Z m1).1 (save (a + 1)%Z m2).1) ->
  (Machine.keeps_data i -> jagree Gin m1 m2) ->
  jagree Gin d1 d2.
Proof.
  move=> Hctx HB HC O1 O2 Hag Hcall Hkeep.
  have Hi := Hctx a i HB HC.
  case: i HC O1 O2 Hcall Hkeep Hi => [u lk|c t|t|tg|save t|load|] HC /=.
  - move=> [E1 <-] [_ <-] _ _ Hi. exact: Hi E1 _ _ Hag.
  - move=> [_ <-] [_ <-] _ Hkeep _. exact: Hkeep.
  - move=> [_ <-] [_ <-] _ Hkeep _. exact: Hkeep.
  - move=> [_ <-] [_ <-] _ Hkeep _. exact: Hkeep.
  - move=> [E1 <-] [_ <-] Hcall _ _. apply: Hcall. by rewrite E1.
  - move=> O1 O2 _ _ Hi. have := Hi _ _ Hag. by rewrite O1 O2 /=; apply.
  - move=> [_ <-] [_ <-] _ Hkeep _. exact: Hkeep.
Qed.

End ENTER.

Section CALL.

Context
  {reg regx xreg rflag cond asm_op extra_op syscall_state : Type}
  {sc_sem : syscall.syscall_sem syscall_state}
  {asm_e : asm_extra reg regx xreg rflag cond asm_op extra_op}
  {call_conv : calling_convention}
  {asm_scsem : asm_syscall_sem}
  {vregs : veneer_regs_info} {avs : asm_veneer_sem}.

Local Notation mstate := (Machine.state asmmem).
Local Notation jagree := PostLink.jagree.
Local Notation jpubR := PostLink.jpubR.
Local Notation jpubM := PostLink.jpubM.

Variables (xp : asm_prog) (fn : funname) (fd : asm_fundef).
Variable jmpi_ret : asm_arg -> bool.
Variables (pro tail : seq ((asmmem -> asmmem) * (asmmem -> seq obs))).
Variable xret : asmmem -> addr * asmmem * seq obs.
Variables (fb_dat : addr -> asmmem -> asmmem) (fb_cond : addr -> asmmem -> bool)
  (fb_tgt : addr -> asmmem -> addr).
Variables (is_fence : asm_i_r -> bool) (cap : nat).
Variables (pre : mstate -> bool) (pub : mstate -> seq Z)
  (xleak : seq Z -> seq Boundary.directive -> seq obs)
  (xlen : seq Z -> seq Boundary.directive -> nat)
  (xok : seq Z -> seq Boundary.directive -> bool).

Local Notation fcode := (Checker.fcode xp jmpi_ret pro tail xret fb_dat fb_cond fb_tgt is_fence).
Local Notation B := (Checker.inR xp pro tail (Checker.reach xp fn)).
Local Notation xe := (JasminEmbed.x_exit_j xp pro tail fn fd).
Local Notation good := (JasminEmbed.good xp pro tail fn pre).
Local Notation c1 := (Machine.isolated fcode B).

Variable S : forall t, good t = true -> exists n, Machine.crun c1 B cap xe t n <> None.

Local Notation FX := (Checker.fexport pub xleak xlen xok S).

Variables (G Gin : PostLink.jlabelling).
Variable C : addr -> option (Machine.instr asmmem).

Local Notation lstep := (Machine.step (Machine.link C fcode B) B cap).
Local Notation lboxed := (Machine.boxed B [:: FX]).
Local Notation entry := (JasminEmbed.base xp pro tail fn).
Local Notation call_agree := (EndToEnd.call_agree pub xleak xlen xok S Gin C).
Local Notation R_G := EndToEnd.R_G.
Local Notation with_inv := EndToEnd.with_inv.

Lemma call_agree_enter (R : mstate -> mstate -> Prop) :
  (forall s1 s2, R s1 s2 -> R_G G s1 s2) ->
  (forall s1 s2 save, R s1 s2 -> B (Machine.pc s1) = false ->
     C (Machine.pc s1) = Some (Machine.Icall save entry) ->
     jagree Gin (save (Machine.pc s1 + 1)%Z (Machine.dat s1)).1
                (save (Machine.pc s1 + 1)%Z (Machine.dat s2)).1) ->
  enter_ctx G Gin C B entry ->
  keep_site Gin C B entry R ->
  call_agree R.
Proof.
  move=> HRG Hcall Hent Hkeep s1 s2 d s1' s2' o1 o2 HR E1 E2 B1 B2.
  have [Hpc [_ [_ Hag]]] := HRG _ _ HR.
  have [i [HB1 HC1 O1]] := EndToEnd.boxed_enter E1 B1.
  have [i2 [_ HC2 O2]] := EndToEnd.boxed_enter E2 B2.
  rewrite -Hpc HC1 in HC2. case: HC2 => Ei. subst i2. rewrite -Hpc in O2.
  apply: (enter_agree Hent HB1 HC1 O1 O2 Hag).
  - move=> save Ei. subst i. exact: Hcall HR HB1 HC1.
  - move=> Hk. apply: (Hkeep _ _ _ HR HB1 HC1 Hk). by rewrite O1.
Qed.

Definition push_ctx (fbc : addr -> asmmem -> asmmem) : Prop :=
  forall a save, B a = false -> C a = Some (Machine.Icall save entry) ->
    forall ra m, save ra m = push_save fbc ra m.

(* [push_site] is the condition at a boxed call site of two related
   states. Either both pushes succeed and every byte public under [Gin]
   is public under [G] or lies in the push slot, or both fail and the
   fallback [fbc] keeps agreement on [Gin]. Agreement on [G] cannot tell
   these cases apart, even when [G] makes the slot public. [PostLink.mval]
   reads -1 both for a byte that is not allocated and for one that is
   allocated but not initialized. Jasmin's [get] in memory_example.v asks
   for both, and [valid8] only for allocation. So two related states can
   differ in the writability of their slots. *)
Definition push_site (fbc : addr -> asmmem -> asmmem) (s1 s2 : mstate) : Prop :=
  (push_ok (Machine.dat s1) /\ push_ok (Machine.dat s2) /\
   forall a, jpubM Gin a -> jpubM G a \/ in_slot (Machine.dat s1) a) \/
  (~~ push_ok (Machine.dat s1) /\ ~~ push_ok (Machine.dat s2) /\
   jagree Gin (fbc (Machine.pc s1) (Machine.dat s1)) (fbc (Machine.pc s1) (Machine.dat s2))).

Theorem call_agree_push (R : mstate -> mstate -> Prop) fbc :
  (forall s1 s2, R s1 s2 -> R_G G s1 s2) ->
  push_ctx fbc ->
  jpubR G (ARReg ad_rsp) ->
  (forall r, jpubR Gin r -> jpubR G r) ->
  (forall s1 s2 save, R s1 s2 -> B (Machine.pc s1) = false ->
     C (Machine.pc s1) = Some (Machine.Icall save entry) -> push_site fbc s1 s2) ->
  enter_ctx G Gin C B entry ->
  keep_site Gin C B entry R ->
  call_agree R.
Proof.
  move=> HRG Hctx Hrsp HinR Hsite Hent Hkeep.
  apply: (call_agree_enter HRG _ Hent Hkeep) => s1 s2 save HR HB1 HC1.
  have [Hpc [_ [_ Hag]]] := HRG _ _ HR.
  rewrite !(Hctx _ _ HB1 HC1).
  case: (Hsite _ _ _ HR HB1 HC1) => [[ok1 [ok2 HinM]] | [nok1 [nok2 Hfb]]].
  - exact: push_save_agree Hrsp Hag HinR HinM ok1 ok2.
  - by rewrite !push_save_fail // Z.add_simpl_r.
Qed.

Theorem call_agree_push_inv (I : mstate -> Prop) fbc :
  push_ctx fbc ->
  enter_ctx G Gin C B entry ->
  jpubR G (ARReg ad_rsp) ->
  (forall r, jpubR Gin r -> jpubR G r) ->
  (forall a, jpubM Gin a -> jpubM G a) ->
  (forall s save, I s -> B (Machine.pc s) = false ->
     C (Machine.pc s) = Some (Machine.Icall save entry) -> push_ok (Machine.dat s)) ->
  call_agree (with_inv (R_G G) I).
Proof.
  move=> Hctx Hent Hrsp HinR HinM Hok.
  have HRG : forall s1 s2, with_inv (R_G G) I s1 s2 -> R_G G s1 s2 by move=> s1 s2 [].
  apply: (call_agree_push (fbc := fbc) HRG Hctx Hrsp HinR _ Hent); last by apply: keep_site_sub HRG HinR HinM.
  move=> s1 s2 save [[Hpc _] [I1 I2]] HB HC. left.
  split; first exact: (Hok s1 save I1 HB HC).
  split; last by move=> a /HinM; left.
  by apply: (Hok s2 save I2); rewrite -Hpc.
Qed.

(* For [R_G G] itself, agreement on [G] leaves a push's outcome open, as
   [push_site] explains. So related states must agree on this outcome,
   and where both pushes fail, the fallback must keep agreement on
   [Gin]. *)
Theorem call_agree_push_RG fbc :
  push_ctx fbc ->
  enter_ctx G Gin C B entry ->
  jpubR G (ARReg ad_rsp) ->
  (forall r, jpubR Gin r -> jpubR G r) ->
  (forall a, jpubM Gin a -> jpubM G a) ->
  (forall s1 s2 save, R_G G s1 s2 -> B (Machine.pc s1) = false ->
     C (Machine.pc s1) = Some (Machine.Icall save entry) ->
     push_ok (Machine.dat s1) = push_ok (Machine.dat s2)) ->
  (forall a m1 m2, jagree G m1 m2 -> ~~ push_ok m1 -> jagree Gin (fbc a m1) (fbc a m2)) ->
  call_agree (R_G G).
Proof.
  move=> Hctx Hent Hrsp HinR HinM Hsync Hfb.
  have HRG : forall s1 s2, R_G G s1 s2 -> R_G G s1 s2 by [].
  apply: (call_agree_push (fbc := fbc) HRG Hctx Hrsp HinR _ Hent); last by apply: keep_site_sub HRG HinR HinM.
  move=> s1 s2 save HR HB HC. have := Hsync _ _ _ HR HB HC.
  have [_ [_ [_ Hag]]] := HR.
  case E1: (push_ok (Machine.dat s1)) => /esym E2.
  - left. split => //. split; first by rewrite E2.
    by move=> a /HinM; left.
  - right. rewrite /= E1 E2. split => //. split => //. apply: (Hfb _ _ _ Hag). by rewrite E1.
Qed.

Definition bl_ctx (lr : reg_t) : Prop :=
  forall a save, B a = false -> C a = Some (Machine.Icall save entry) ->
    forall ra m, save ra m = lr_save lr ra m.

(* Call agreement for a context that enters by [bl] or without a call,
   for any relation [R] contained in [R_G G]. A [bl] cannot fail, so no
   condition bears on call sites. [G] need not make x30 public, so at an
   entry that leaves data unchanged, x30 must hold equal values, by
   [lr_keep_site]. *)
Theorem call_agree_bl (R : mstate -> mstate -> Prop) lr :
  (forall s1 s2, R s1 s2 -> R_G G s1 s2) ->
  bl_ctx lr ->
  (forall r, jpubR Gin r -> r = ARReg lr \/ jpubR G r) ->
  (forall a, jpubM Gin a -> jpubM G a) ->
  enter_ctx G Gin C B entry ->
  lr_keep_site Gin C B entry lr R ->
  call_agree R.
Proof.
  move=> HRG Hctx HinR HinM Hent Hlr.
  apply: (call_agree_enter HRG _ Hent (keep_site_lr HRG HinR HinM Hlr)).
  move=> s1 s2 save HR HB1 HC1.
  have [Hpc [_ [_ Hag]]] := HRG _ _ HR.
  rewrite !(Hctx _ _ HB1 HC1).
  exact: lr_save_agree Hag HinR HinM.
Qed.

Corollary call_agree_bl_RG lr :
  bl_ctx lr ->
  (forall r, jpubR Gin r -> r = ARReg lr \/ jpubR G r) ->
  (forall a, jpubM Gin a -> jpubM G a) ->
  enter_ctx G Gin C B entry ->
  lr_keep_site Gin C B entry lr (R_G G) ->
  call_agree (R_G G).
Proof. exact: call_agree_bl. Qed.

End CALL.

Section WEAK.

Context {reg regx xreg rflag cond asm_op extra_op syscall_state : Type}
  {sc_sem : syscall.syscall_sem syscall_state}
  {asm_e : asm_extra reg regx xreg rflag cond asm_op extra_op}.

(* Take a byte that is not valid in the source's entry memory and not in
   a writable argument. For it, Jasmin's [full_post] in
   it_compiler_proof.v says only [zeroized_p], through [zeroized_u]. Its
   final value is unchanged or 0. From one entry memory, both outcomes
   satisfy [zeroized_p] and differ at a nonzero byte. So two runs, even
   from equal stack bytes and equal sp, may end with different bytes as
   far as [full_post] says. Other conjuncts of [full_post] do not fix
   these bytes either. [mem_agreement] is [match_mem] from
   it_linearization_proof.v. It fixes those bytes of the final ghost
   memory that are valid or readable in its stack region, and a freed
   frame is neither. This last point follows from the definitions and is
   not proved here. *)
Lemma zeroized_p_two_outcomes (ms mt mt0 : low_memory.mem) p v :
  read mt Aligned p U8 = ok v -> v <> 0%R ->
  write mt Aligned p (0%R : u8) = ok mt0 ->
  [/\ zeroized_p ms mt mt p, zeroized_p ms mt mt0 p
    & read mt Aligned p U8 <> read mt0 Aligned p U8].
Proof.
  move=> Hr Hv Hw. split.
  - by move=> _; left.
  - by move=> _; right; exact: writeP_eq Hw.
  - by rewrite Hr (writeP_eq Hw) => -[].
Qed.

End WEAK.

Section ZERO.

Context
  {reg regx xreg rflag cond asm_op extra_op syscall_state : Type}
  {sc_sem : syscall.syscall_sem syscall_state}
  {asm_e : asm_extra reg regx xreg rflag cond asm_op extra_op}
  {call_conv : calling_convention}
  {asm_scsem : asm_syscall_sem}
  {vregs : veneer_regs_info} {avs : asm_veneer_sem}.

Local Notation mstate := (Machine.state asmmem).

Variable aparams : arch_params.architecture_params.
Hypothesis haparams : arch_params_proof.h_architecture_params aparams.
Variable cparams : compiler_params.
Hypothesis print_uprogP : forall s p, cparams.(print_uprog) s p = p.
Hypothesis print_sprogP : forall s p, cparams.(print_sprog) s p = p.
Hypothesis print_linearP : forall s p, cparams.(print_linear) s p = p.
Variables (entries : seq funname) (up : uprog (asmop := _asmop)) (xp : asm_prog).
Variables (fn : funname) (fd : asm_fundef).
Hypothesis ok_xp : compile_prog_to_asm aparams cparams entries up = ok xp.
Hypothesis ok_fn : fn \in entries.
Hypothesis hcrs : clear_registers_info cparams fn <> None.
Hypothesis Hfd : get_fundef (asm_funcs xp) fn = Some fd.

Variable jmpi_ret : asm_arg -> bool.
Variables (pro tail : seq ((asmmem -> asmmem) * (asmmem -> seq obs))).
Variable xret : asmmem -> addr * asmmem * seq obs.
Variables (fb_dat : addr -> asmmem -> asmmem) (fb_cond : addr -> asmmem -> bool)
  (fb_tgt : addr -> asmmem -> addr).
Variables (is_fence : asm_i_r -> bool) (before_fence : asm_code -> bool)
  (allow_poppc : bool) (cap : nat).
Hypothesis Hck : Checker.check_export xp jmpi_ret is_fence before_fence allow_poppc fn cap = true.

Variables (pre : mstate -> bool) (pub : mstate -> seq Z)
  (xleak : seq Z -> seq Boundary.directive -> seq obs)
  (xlen : seq Z -> seq Boundary.directive -> nat)
  (xok : seq Z -> seq Boundary.directive -> bool).

Local Notation fcode := (Checker.fcode xp jmpi_ret pro tail xret fb_dat fb_cond fb_tgt is_fence).
Local Notation B := (Checker.inR xp pro tail (Checker.reach xp fn)).
Local Notation xe := (JasminEmbed.x_exit_j xp pro tail fn fd).
Local Notation good := (JasminEmbed.good xp pro tail fn pre).
Local Notation c1 := (Machine.isolated fcode B).
Local Notation m0_of := (JasminEmbed.m0_of pro).

Variable S : forall t, good t = true -> exists n, Machine.crun c1 B cap xe t n <> None.

Local Notation FX := (Checker.fexport pub xleak xlen xok S).

Hypothesis Hsrc : PostLink.src_link up xp fn fd pro tail pre.
Hypothesis Hra : forall t, good t = true ->
  Checker.ra_run xp jmpi_ret (JasminEmbed.endpc fn fd) (JasminEmbed.jentry fn fd (m0_of t)) [::].

Hypothesis Htail_mem : forall m a,
  PostLink.mval (JasminEmbed.apply_basics tail m) a = PostLink.mval m a.

Variables (zal : wsize) (zmax : Z).

Definition zbot (sp : pointer) : pointer := (align_word zal sp - wrepr Uptr zmax)%R.
Definition in_zwin (sp p : pointer) : bool := between (zbot sp) zmax p U8.

(* For an export compiled with stack zeroization, every byte of its
   window below the entry sp reads 0 in the assembly's final memory, for
   every returning source run related to the entry by [full_pre]. Stack
   zeroization proves this. Its theorem [istack_zeroization_lprogP] in
   stack_zeroization_proof.v has a postcondition [sz_post] whose
   [match_mem_zero] gives [read_zero]. In it_compiler_proof.v,
   [trans_post_ovm_lin] splits each byte on membership in the window, 0
   by [read_zero] or unchanged by [read_untouched]. It keeps only their
   disjunction, so [full_post] does not state this fact. ZeroWindow.v
   proves [zero_window] from [it_compile_prog_to_asm_zero_windowP]. *)
Definition zero_window : Prop :=
  cparams.(stack_zero_info) fn <> None ->
  forall s m0 s' m',
    full_pre up xp fn fd s m0 -> isem_unit up fn s ≈ Ret s' -> isem_asm xp fn m0 ≈ Ret m' ->
    forall p, in_zwin (asm_reg m0 ad_rsp) p -> read (asm_mem m') Aligned p U8 = ok 0%R.

Hypothesis Hzero : zero_window.
Hypothesis hszi : cparams.(stack_zero_info) fn <> None.

Theorem zero_window_xpost t : good t = true ->
  forall p, in_zwin (asm_reg (m0_of t) ad_rsp) p ->
    PostLink.mval (Machine.dat (Machine.x_post FX t)) p = 0%Z.
Proof.
  move=> Hg p Hp.
  have [n [js' Hrun]] := EndToEnd.jterm_src haparams print_uprogP print_sprogP print_linearP
                           ok_xp ok_fn hcrs Hfd Hsrc Hg.
  rewrite (Checker.fexport_post Hfd Hck pub xleak xlen xok S Hg (Hra Hg) Hrun) /= Htail_mem.
  have [s [s' [Hpre Hs]]] := Hsrc Hg.
  have [n' [js'' [Hrun' Hasm _]]] := PostLink.compiled_final haparams print_uprogP print_sprogP
                                       print_linearP ok_xp ok_fn hcrs Hfd Hpre Hs.
  have Ej := JasminEmbed.asmsem_det Hrun' Hrun. subst js''.
  by rewrite /PostLink.mval (Hzero hszi Hpre Hs Hasm Hp) wunsigned0.
Qed.

Corollary zero_window_clear t p : good t = true -> in_zwin (asm_reg (m0_of t) ad_rsp) p ->
  Unwinding.out_ok Unwinding.Clear (pub t) (PostLink.mval (Machine.dat t) p)
    (PostLink.mval (Machine.dat (Machine.x_post FX t)) p).
Proof. move=> Hg Hp. exact (zero_window_xpost Hg Hp). Qed.

Theorem zero_window_agree t1 t2 : good t1 = true -> good t2 = true ->
  asm_reg (m0_of t1) ad_rsp = asm_reg (m0_of t2) ad_rsp ->
  forall p, in_zwin (asm_reg (m0_of t1) ad_rsp) p ->
    PostLink.mval (Machine.dat (Machine.x_post FX t1)) p = 0%Z /\
    PostLink.mval (Machine.dat (Machine.x_post FX t2)) p = 0%Z.
Proof.
  move=> Hg1 Hg2 Hsp p Hp.
  have Hp2 : in_zwin (asm_reg (m0_of t2) ad_rsp) p by rewrite -Hsp.
  exact: (conj (zero_window_xpost Hg1 Hp) (zero_window_xpost Hg2 Hp2)).
Qed.

Corollary zero_window_agree_G (Gin : PostLink.jlabelling) t1 t2 :
  (forall m1 m2, asm_reg m1 ad_rsp = asm_reg m2 ad_rsp ->
     asm_reg (JasminEmbed.apply_basics pro m1) ad_rsp =
     asm_reg (JasminEmbed.apply_basics pro m2) ad_rsp) ->
  PostLink.jpubR Gin (ARReg ad_rsp) ->
  good t1 = true -> good t2 = true ->
  PostLink.jagree Gin (Machine.dat t1) (Machine.dat t2) ->
  forall p, in_zwin (asm_reg (m0_of t1) ad_rsp) p ->
    PostLink.mval (Machine.dat (Machine.x_post FX t1)) p =
    PostLink.mval (Machine.dat (Machine.x_post FX t2)) p.
Proof.
  move=> Hpro Hrsp Hg1 Hg2 [HaR _] p Hp.
  have Hsp : asm_reg (m0_of t1) ad_rsp = asm_reg (m0_of t2) ad_rsp.
  { apply: Hpro. apply: wunsigned_inj. exact: (HaR _ Hrsp). }
  have [E1 E2] := zero_window_agree Hg1 Hg2 Hsp Hp. by rewrite E1 E2.
Qed.

End ZERO.

Lemma nil_tail_mem {reg regx xreg rflag cond asm_op extra_op syscall_state : Type}
  {sc_sem : syscall.syscall_sem syscall_state}
  {asm_e : asm_extra reg regx xreg rflag cond asm_op extra_op} m a :
  PostLink.mval (JasminEmbed.apply_basics [::] m) a = PostLink.mval m a.
Proof. by []. Qed.

Lemma nil_pro_rsp {reg regx xreg rflag cond asm_op extra_op syscall_state : Type}
  {sc_sem : syscall.syscall_sem syscall_state}
  {asm_e : asm_extra reg regx xreg rflag cond asm_op extra_op} (m1 m2 : asmmem) :
  asm_reg m1 ad_rsp = asm_reg m2 ad_rsp ->
  asm_reg (JasminEmbed.apply_basics [::] m1) ad_rsp = asm_reg (JasminEmbed.apply_basics [::] m2) ad_rsp.
Proof. by []. Qed.
