(* This file proves Jasmin's boundary checker sound and follows the
   committed path of a checked export. [check_sound] is Theorem 4 of the
   paper, from Section 5.3. If the checker accepts an export, its code has
   the structure that Machine.v requires, and its region is closed.
   [jasmin_real_ideal] is Theorem 5, from Section 6.2. If this export also
   terminates and is SCT on its own, [exec_real] equals [exec_ideal] for
   every context. [ra_arrival] and [fexport_post] identify its exit state
   with Jasmin's final state under return-address integrity, [ra_run],
   which RaRun.v proves for compiled code as Appendix A describes.

   Checker.v does not define the checker. Its definitions are those of
   proofs/compiler/boundary_check.v in Jasmin's tree, whose extracted code
   jasminc -check-boundary runs, and every statement here is about them,
   through the notations below. InstancesX86.v and InstancesArm.v give its
   parameters the values with which jasminc runs it, from Jasmin's
   x86_boundary_check.v and armv8a_boundary_check.v.

   [fcode] is the translation of Section 6.1, in which each instruction
   that the checker treats as a fence runs as a fence. *)

From mathcomp Require Import ssreflect ssrfun ssrbool ssrnat eqtype seq.
From Stdlib Require Import ZArith Lia.
From Jasmin Require Import utils oseq word var memory_model low_memory label arch_decl
  arch_sem values.
From Jasmin Require boundary_check.
From BoundarySCT Require Boundary Machine.
From BoundarySCT Require Import JasminEmbed.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Notation addr := Boundary.addr.
Local Notation obs := Boundary.obs.
Local Notation Dstep := Boundary.Dstep.

Section CHECK.

Context {syscall_state : Type} {sc_sem : syscall.syscall_sem syscall_state}
  `{asm_d : asm} {call_conv : calling_convention} {asm_scsem : asm_syscall_sem}
  {vregs : veneer_regs_info} {avs : asm_veneer_sem}.

Local Notation instr := (Machine.instr asmmem).
Local Notation mstate := (Machine.state asmmem).

(* These parameters model Jasmin's printer and the hardware, both
   trusted. *)
Variable p : asm_prog.
Variable jmpi_ret : asm_arg -> bool.
Variables pro tail : seq ((asmmem -> asmmem) * (asmmem -> seq obs)).
Variable xret : asmmem -> addr * asmmem * seq obs.
Variable fb_dat : addr -> asmmem -> asmmem.
Variable fb_cond : addr -> asmmem -> bool.
Variable fb_tgt : addr -> asmmem -> addr.

(* [is_fence], [before_fence] and [allow_poppc] are the checker's
   architecture parameters.
   - [is_fence] recognizes a speculation barrier, or its last instruction.
     It is LFENCE on x86-64 and ISB on ARMv8-A. Since [fcode] runs it as
     Machine.Ifence, it is part of the hardware contract. [is_fence_at]
     also requires by [fence_desc_ok] that Jasmin's semantics of a fence
     does nothing, so that this contract agrees with Jasmin's sequential
     semantics.
   - [before_fence] checks the instructions before each fence of a checked
     function, in [check_instr], and before an export's final fence, in
     [last_fence]. On x86-64 it accepts any code. On ARMv8-A it asks for
     DSB SY right before ISB. So [fcode] runs an ISB of an accepted
     export's region as Machine.Ifence only if DSB SY, an ordinary
     instruction, precedes it, by [fcode_fence_before] below. Soundness
     holds for every [before_fence], which only narrows what the checker
     accepts.
   - [allow_poppc] permits POPPC when true. It is true on x86-64 and false
     on ARMv8-A.
   On ARMv8-A, Jasmin's compiler never emits POPPC. We checked this by
   reading its sources and did not prove it. POPPC comes only from Lret,
   at asm_gen.v:729, and Lret only from a subroutine with RAstack _ None,
   at linearization.v:840-844. ARMv8-A's call style is
   ByReg {call = Some R30; return = true}, at armv8a_arch_full.ml:52. So a
   subroutine that keeps its return address on the stack gets a return
   register, forced to R30 by regalloc.ml:710-747 and 933-946, which fail
   with "assert false" otherwise. It returns with JMPI (Reg R30), printed
   as ret. Leaf subroutines are ByReg R30. Exports are RAnone and have no
   Lret, by linearization.v:887, and stackAlloc.ml:343-357 sets RAstack
   only for subroutines. So rejecting POPPC loses nothing, and no proof
   depends on a mismatch between Jasmin's eval_POP, sp + 8, and the
   printed ldr x30, [sp], #16. *)
Variable is_fence : asm_i_r -> bool.
Variable before_fence : asm_code -> bool.
Variable allow_poppc : bool.

Local Notation funs := (asm_funcs p).
Local Notation jc := (jcode p jmpi_ret pro tail xret fb_dat fb_cond fb_tgt).
Local Notation lay := (layout p pro tail).
Local Notation labels := (label_in_asm_prog p).

(* Inside section CHECK, each name below stands for a definition of
   boundary_check.v applied to this section's parameters, so every statement
   here is about the definitions from which jasminc's checker is extracted.
   [check_export] rejects SysCall because both printers emit a call to
   external code for it, whereas the translation runs SysCall as a basic
   instruction. A callee must not be an export, because its printed header
   and tail would not run on an internal call. *)
Local Notation fence_desc_ok := boundary_check.fence_desc_ok.
Local Notation is_fence_at := (boundary_check.is_fence_at is_fence).
Local Notation call_fun := boundary_check.call_fun.
Local Notation callees := (boundary_check.callees p).
Local Notation grow := (boundary_check.grow p).
Local Notation reach := (boundary_check.reach p).
Local Notation hstep := (boundary_check.hstep p).
Local Notation heights := (boundary_check.heights p).
Local Notation hof := boundary_check.hof.
Local Notation local_ok := boundary_check.local_ok.
Local Notation ret_site_ok := (boundary_check.ret_site_ok p).
Local Notation callee_ok := (boundary_check.callee_ok p).
Local Notation check_instr := (boundary_check.check_instr p jmpi_ret is_fence before_fence allow_poppc).
Local Notation check_body := (boundary_check.check_body p jmpi_ret is_fence before_fence allow_poppc).
Local Notation check_fun := (boundary_check.check_fun p jmpi_ret is_fence before_fence allow_poppc).
Local Notation labels_okb := (boundary_check.labels_okb p).
Local Notation last_fence := (boundary_check.last_fence is_fence before_fence).
Local Notation check_export :=
  (boundary_check.check_export p jmpi_ret is_fence before_fence allow_poppc).

Definition fence_slot (a : addr) : bool :=
  if region pro tail funs 0 a is Some (f, fd, k) then
    (hdr pro fd <= k) &&
    (if onth (asm_fd_body fd) (k - hdr pro fd) is Some ai then is_fence_at (asmi_i ai)
     else false)
  else false.

(* [jcode] of JasminEmbed.v runs every instruction that is not a control
   transfer as Machine.Ibasic, fences included. But Machine.body_shape
   lets an export enter its exit sequence only by falling through a
   Machine.Ifence. [fcode] is [jcode] with every fence of a body run as
   Machine.Ifence. LFENCE, at x86_instr_decl.v:2077, and ISB, at
   armv8a_instr_decl.v:3038 in mk_barrier_instr, have no inputs and no
   outputs. Jasmin's x86_boundary_check.v and armv8a_boundary_check.v
   prove by computation that both pass [is_fence_at], in
   [x86_lfence_is_fence_at], and in [armv8a_isb_is_fence_at] for any
   options. *)
Definition fcode (a : addr) : option instr :=
  if fence_slot a then Some Machine.Ifence else jc a.

Definition ret_word (ai : asm_i_r) (js : asm_state) : option pointer :=
  match ai with
  | POPPC => if eval_POP js is Ok (_, w) then Some w else None
  | JMPI d =>
      if (eval_asm_arg (AK_mem Aligned) (asm_m js) d (lword Uptr) >>= to_pointer) is Ok w
      then Some w else None
  | _ => None
  end.

Definition ra_next (js : asm_state) (sg sg1 : seq pointer) : Prop :=
  match onth (asm_c js) (asm_ip js) with
  | Some ai =>
      match asmi_i ai with
      | CALL _ | JAL _ _ => exists ra, return_address_from p js = Some ra /\ sg1 = ra :: sg
      | POPPC => exists w, ret_word POPPC js = Some w /\ sg = w :: sg1
      | JMPI d =>
          if jmpi_ret d then exists w, ret_word (JMPI d) js = Some w /\ sg = w :: sg1
          else sg1 = sg
      | _ => sg1 = sg
      end
  | None => sg1 = sg
  end.

(* [ra_run ep js sg] states return-address integrity of Jasmin's run from
   [js] to [ep], with pending return words [sg]. Every return reads the
   word that its matching call wrote. A return reads its target from data,
   a stack slot for POPPC and x30 for a return JMPI, and a callee can
   overwrite it. On x86-64, the checker accepts this code, with heights 0
   for sub and 1 for main:

       main: 0 STORELABEL RAX 2     RAX := the word of (main, 2)
             1 CALL (sub, 1)
             2 LABEL External 1     return site that the RSB predicts
             3 LABEL External 2
             4 LFENCE
       sub:  0 LABEL External 1
             1 MOV [RSP], RAX       overwrites its return slot
             2 POPPC

   Jasmin's run terminates. CALL pushes the word of (main, 1), MOV replaces
   it by that of (main, 2), and POPPC continues at main 4, a fence. In the
   machine, CALL pushes layout main 2 on the RSB, but POPPC actually
   targets layout main 3. So the committed path misspeculates, and [crun]
   gives [Some None]. Since a non-empty RSB predicts every internal
   return, the machine cannot follow Jasmin's run past this point. No
   structural check can exclude this overwrite, an ordinary store through
   a computed address. So integrity is a property of runs, not of code
   structure. Jasmin's compiler maintains it. Stack allocation keeps a
   callee's writes in its frame, and linearization keeps each return
   address in its slot or in x30. RaRun.v proves it for compiled code, in
   [compiled_Hra]. *)
Inductive ra_run (ep : funname * nat) : asm_state -> seq pointer -> Prop :=
| ra_end js sg : (asm_f js, asm_ip js) = ep -> ra_run js sg
| ra_step js sg js1 sg1 :
    (asm_f js, asm_ip js) <> ep -> fetch_and_eval p js = ok js1 -> ra_next js sg sg1 ->
    ra_run js1 sg1 -> ra_run js sg.

Fixpoint stk_rel (rs : seq addr) (ws : seq pointer) : Prop :=
  match rs, ws with
  | [::], [::] => True
  | r :: rs', w :: ws' =>
      (exists f fdf lbl i, get_fundef funs f = Some fdf /\ decode_label labels w = Some (f, lbl) /\
         find_label lbl (asm_fd_body fdf) = ok i /\ r = lay f i) /\ stk_rel rs' ws'
  | _, _ => False
  end.

Definition in_fun (f : funname) (a : addr) : bool :=
  if find_fun pro tail funs 0 f is Some (fd, b) then
    (b <=? a)%Z && (a <? b + span pro tail fd - 1)%Z
  else false.

(* [inR R] covers the regions of all functions in [R]. With [R] =
   [reach fn], it is the library region L and also the export's body. This
   body is [fn]'s header, body, tail and exit, and the bodies of functions
   that [fn] reaches. *)
Definition inR (R : seq funname) (a : addr) : bool := has (fun f => in_fun f a) R.

Definition fnum (R : seq funname) (a : addr) : nat :=
  if region pro tail funs 0 a is Some (f, _, _) then seq.index f R else size R.

Definition htf (H : seq nat) (n : nat) : nat := nth 0 H n.

Definition tlx (fn : funname) (fd : asm_fundef) (a : addr) : bool :=
  has (fun j => Z.eqb a (lay fn (size (asm_fd_body fd) + j))) (iota 0 (size tail)).

Definition fx fn fd R (pre : mstate -> bool) (pub : mstate -> seq Z)
    (xleak : seq Z -> seq Boundary.directive -> seq obs)
    (xlen : seq Z -> seq Boundary.directive -> nat)
    (xok : seq Z -> seq Boundary.directive -> bool) (post : mstate -> mstate)
  : Machine.export asmmem :=
  Machine.mkExport (base p pro tail fn) (x_exit_j p pro tail fn fd) (inR R)
    pre pub xleak xlen xok post.

Lemma size0_nil {T} (s : seq T) : size s == 0 -> s = [::].
Proof. by case: s. Qed.

Lemma fence_eval o args m : fence_desc_ok o args -> eval_op o args m = ok m.
Proof.
  rewrite /fence_desc_ok /eval_op /exec_instr_op /eval_instr_op.
  set d := instr_desc_op o.
  case/and5P => Hv Hk Hin Hout Hok.
  rewrite Hv Hk /=.
  have Htin : size (id_tin d) = 0.
  { have := id_eq_size d. case/andP => /eqP <- _. exact/eqP. }
  have Htout : size (id_tout d) = 0.
  { have := id_eq_size d. case/andP => _ /eqP <-. exact/eqP. }
  rewrite /eval_args_in (size0_nil Hin).
  have -> : mapM2 ErrType (eval_arg_in_v m args) [::] (id_tin d) = ok [::].
  { by case: (id_tin d) Htin. }
  rewrite /=.
  case: (values.app_sopn _ (id_semi d) [::]) Hok => // t _ /=.
  rewrite /mem_write_vals (size0_nil Hout).
  have -> : zip [::] (id_tout d) = [::] by case: (id_tout d).
  have -> : list_ltuple t = [::].
  { have := type_of_val_ltuple t. case: (list_ltuple t) => // v vs /(f_equal size).
    by rewrite size_map Htout. }
  by [].
Qed.

Lemma fence_eval_instr ai s :
  is_fence_at ai -> eval_instr p ai s = ok (st_update_next (asm_m s) s).
Proof.
  rewrite /is_fence_at => /andP [_]. case: ai => // o args H /=. by rewrite fence_eval.
Qed.

Lemma fence_leak ai m : is_fence_at ai -> leak ai m = [::].
Proof.
  rewrite /is_fence_at => /andP [_]. case: ai => // o args /and5P [_ _ Hin Hout _] /=.
  by rewrite /leak_op (size0_nil Hin) (size0_nil Hout).
Qed.

Lemma jc_fence a :
  fence_slot a ->
  exists u lk, jc a = Some (Machine.Ibasic u lk) /\ (forall m, u m = m) /\ (forall m, lk m = [::]).
Proof.
  rewrite /fence_slot. case Hr: region => [[[f fd] k]|] //. case/andP => Hk.
  case Ho: onth => [ai|] // Hf. have Hs := onth_size Ho.
  have Hj : jc a = tr p jmpi_ret pro tail fb_dat fb_cond fb_tgt f (asm_fd_body fd)
                     (k - hdr pro fd) (asmi_i ai).
  { by rewrite /jcode Hr /code_at ltnNge Hk /= Hs Ho. }
  have Hc : ~~ is_ctl (asmi_i ai).
  { move: Hf. rewrite /is_fence_at. case/andP => _. by case: (asmi_i ai). }
  rewrite Hj (tr_data p jmpi_ret pro tail fb_dat fb_cond fb_tgt f _ _ Hc). eexists _, _. split; first reflexivity.
  split => m.
  - by rewrite fence_eval_instr.
  - exact: fence_leak.
Qed.

Lemma fcode_step inL cap s :
  Machine.ms s = false ->
  Machine.step fcode inL cap s Dstep = Machine.step jc inL cap s Dstep.
Proof.
  move=> Hm. rewrite /Machine.step /fcode. case Hf: (fence_slot (Machine.pc s)) => //.
  have [u [lk [-> [Hu Hlk]]]] := jc_fence Hf. by rewrite Hm Hu Hlk.
Qed.

Lemma all_onth {T} (P : pred T) c i x : all P c -> onth c i = Some x -> P x.
Proof. elim: c i => [|y c IH] [|i] //= /andP [Hy Hc]; [by case=> <- | exact: IH]. Qed.

Lemma all_get {T} (P : funname * T -> bool) fs f x :
  all P fs -> get_fundef fs f = Some x -> P (f, x).
Proof.
  rewrite /get_fundef. elim: fs => [|[g gd] fs IH] //= /andP [Hp Ha].
  case: eqP => [-> [<-] // | _]. exact: IH.
Qed.

Lemma static_tgt_ok g gd lbl j :
  get_fundef funs g = Some gd -> find_label lbl (asm_fd_body gd) = ok j ->
  static_tgt p pro tail (g, lbl) = Some (lay g j.+1).
Proof. by rewrite /static_tgt => -> ->. Qed.

Lemma fence_slot_lay f fdf i :
  get_fundef funs f = Some fdf -> i <= size (asm_fd_body fdf) + ftl tail fdf ->
  fence_slot (lay f i) =
  if onth (asm_fd_body fdf) i is Some ai then is_fence_at (asmi_i ai) else false.
Proof. move=> Hf Hi. by rewrite /fence_slot (region_layout pro Hf Hi) leq_addr /= addKn. Qed.

Lemma span_eq fdf :
  span pro tail fdf = Z.of_nat (hdr pro fdf + size (asm_fd_body fdf) + ftl tail fdf).+1.
Proof. by []. Qed.

Lemma in_fun_lay f fdf i :
  get_fundef funs f = Some fdf -> i < size (asm_fd_body fdf) + ftl tail fdf ->
  in_fun f (lay f i).
Proof.
  move=> Hf /ltP Hi. have [b [Hb [_ Hl]]] := layout_found pro tail Hf.
  rewrite /in_fun Hb Hl span_eq. apply/andP; split; [apply/Z.leb_le | apply/Z.ltb_lt];
    rewrite -?plusE in Hi *; lia.
Qed.

Lemma in_fun_region f a :
  in_fun f a ->
  exists fdf b, get_fundef funs f = Some fdf /\ find_fun pro tail funs 0 f = Some (fdf, b) /\
    (b <= a < b + span pro tail fdf - 1)%Z /\
    region pro tail funs 0 a = Some (f, fdf, Z.to_nat (a - b)).
Proof.
  rewrite /in_fun. case Hf: find_fun => [[fdf b]|] //. case/andP => /Z.leb_le H1 /Z.ltb_lt H2.
  exists fdf, b. split; first by rewrite (find_fun_get pro tail _ 0) Hf.
  split => //. split; first lia.
  have := region_find (k := (a - b)%Z) Hf. rewrite span_eq in H2 *.
  have -> : (b + (a - b))%Z = a by lia. apply. lia.
Qed.

Lemma find_fun_layout f fdf b :
  find_fun pro tail funs 0 f = Some (fdf, b) ->
  get_fundef funs f = Some fdf /\ base p pro tail f = b /\
  forall i, lay f i = (b + Z.of_nat (hdr pro fdf + i))%Z.
Proof.
  move=> Hb. have Hg : get_fundef funs f = Some fdf by rewrite (find_fun_get pro tail _ 0) Hb.
  have [b' [Hb' [Hbase Hl]]] := layout_found pro tail Hg. rewrite Hb in Hb'.
  have Eb : b = b' by case: Hb'.
  rewrite -Eb in Hbase Hl. split; [exact: Hg | split; [exact: Hbase | exact: Hl]].
Qed.

Lemma fnum_lay R f fdf i :
  get_fundef funs f = Some fdf -> i <= size (asm_fd_body fdf) + ftl tail fdf ->
  fnum R (lay f i) = seq.index f R.
Proof. move=> Hf Hi. by rewrite /fnum (region_layout pro Hf Hi). Qed.

Lemma lay_S f fdf i : get_fundef funs f = Some fdf -> lay f i.+1 = (lay f i + 1)%Z.
Proof. exact: layout_S. Qed.

Lemma closed_of_shape {Dt} (Lcode : addr -> option (Machine.instr Dt)) inL cap' x fn' ht' tl' :
  Machine.body_shape Lcode inL cap' x fn' ht' tl' ->
  (forall a, Machine.x_body x a = inL a) -> Machine.L_closed Lcode inL.
Proof.
  move=> [_ [[_ [Hret _]] [_ Hb]]] Hx a i HL Hc.
  case: (Z.eq_dec a (Machine.x_exit x)) => [E | Hne].
  - subst a. rewrite Hc in Hret. by case: i Hc Hret.
  - have HB : Machine.x_body x a = true by rewrite Hx.
    have := Hb a i HB Hc Hne.
    case: (tl' a); case: i Hc => [u lk|c t|t|tg|sv t|ld|] _ /=; rewrite ?Hx; tauto.
Qed.

Lemma eval_JMP_land f' fd' lbl i' s js1 :
  get_fundef funs f' = Some fd' -> find_label lbl (asm_fd_body fd') = ok i' ->
  eval_JMP p (f', lbl) s = ok js1 -> land_ret p pro tail js1 = lay f' i'.
Proof. rewrite /eval_JMP => -> -> /= [<-]. by []. Qed.

Lemma tr_iret f c i ai ld :
  tr p jmpi_ret pro tail fb_dat fb_cond fb_tgt f c i ai = Some (Machine.Iret ld) ->
  (ai = POPPC \/ exists d, ai = JMPI d /\ jmpi_ret d) /\
  forall m js1, eval_instr p ai (jst f c i m) = ok js1 -> (ld m).1.1 = land_ret p pro tail js1.
Proof.
  rewrite /tr. case: ai => [|k l|d l|rl|d|lbl ct|d rl|rl||o args|o|ty a|z ad];
    cbv beta iota zeta; try by move=> H; discriminate H.
  - by case: static_tgt.
  - case Hj: (jmpi_ret d) => // -[<-]. split; first by right; exists d.
    by move=> m js1 /= ->.
  - by case: find_label.
  - by case: static_tgt.
  - by case: static_tgt.
  - move=> [<-]. split; first by left. by move=> m js1 /= ->.
Qed.

(* A call's return word decodes to the label after that call. This fact
   rests on Jasmin's axiom decode_encode_label in label.v. [check_export]
   checks both of its conditions, that the label domain is small and that
   it contains this label. *)
Lemma ret_site_word f fdf ip m ra :
  ret_site_ok f (asm_fd_body fdf) ip -> small_dom labels ->
  return_address_from p {| asm_m := m; asm_f := f; asm_c := asm_fd_body fdf; asm_ip := ip |}
    = Some ra ->
  exists l, decode_label labels ra = Some (f, l) /\ find_label l (asm_fd_body fdf) = ok ip.+1.
Proof.
  rewrite /ret_site_ok /return_address_from /=.
  case: (onth _ ip.+1) => // -[ii r] /=. case: r => // -[] // l /andP [Hj Hin] Hsd He.
  exists l. split.
  - have := decode_encode_label Hsd Hin. by rewrite He.
  - move: Hj. by case: find_label => // j /eqP ->.
Qed.

Lemma ra_next_noctl js sg sg1 ai :
  onth (asm_c js) (asm_ip js) = Some ai -> ~~ is_ctl (asmi_i ai) -> ra_next js sg sg1 -> sg1 = sg.
Proof. rewrite /ra_next => ->. by case: (asmi_i ai). Qed.

Lemma crun_transfer {Dt} (c1 c2 : addr -> option (Machine.instr Dt)) i1 i2 cap' x
    (P : Machine.state Dt -> Prop) :
  (forall s, P s -> Machine.ms s = false -> Machine.pc s <> x ->
     Machine.step c1 i1 cap' s Dstep = Machine.step c2 i2 cap' s Dstep) ->
  (forall s s' o, P s -> Machine.ms s = false -> Machine.pc s <> x ->
     Machine.step c1 i1 cap' s Dstep = Some (s', o) -> P s') ->
  forall n s, P s -> Machine.crun c1 i1 cap' x s n = Machine.crun c2 i2 cap' x s n.
Proof.
  move=> H1 H2. elim => [|n IH] s Hp; rewrite !Machine.crun_eq //.
  case E: (_ && _) => //. case Hm: (Machine.ms s) => //.
  have Hx : Machine.pc s <> x.
  { move=> Ex. by rewrite Ex Z.eqb_refl Hm in E. }
  rewrite -(H1 s Hp Hm Hx). case Hs: (Machine.step c1 i1 cap' s Dstep) => [[s' o]|] //.
  exact: IH (H2 s s' o Hp Hm Hx Hs).
Qed.

Lemma step_inL_ext {Dt} (c : addr -> option (Machine.instr Dt)) i1 i2 cap' s d :
  i1 (Machine.pc s) = i2 (Machine.pc s) ->
  (forall sv tg, c (Machine.pc s) = Some (Machine.Icall sv tg) -> i1 tg = i2 tg) ->
  Machine.step c i1 cap' s d = Machine.step c i2 cap' s d.
Proof.
  move=> H1 H2. rewrite /Machine.step. case Hc: (c _) => [i|] //.
  case: i Hc => // [sv tg|ld] Hc.
  - by rewrite H1 (H2 _ _ Hc).
  - by rewrite H1.
Qed.

Lemma step_plain {Dt} (c : addr -> option (Machine.instr Dt)) inL cap' s s' o i :
  c (Machine.pc s) = Some i ->
  match i with Machine.Icall _ _ | Machine.Iret _ | Machine.Ijmpi _ => False | _ => True end ->
  Machine.ms s = false -> Machine.step c inL cap' s Dstep = Some (s', o) ->
  Machine.ms s' = false /\ Machine.rsb s' = Machine.rsb s.
Proof.
  move=> Hc Hi Hm. rewrite /Machine.step Hc.
  case: i Hc Hi => //= [u lk|cd tg|tg|] _ _; last rewrite Hm; by move=> [<-].
Qed.

Lemma step_icall {Dt} (c : addr -> option (Machine.instr Dt)) inL cap' s s' o sv tg :
  c (Machine.pc s) = Some (Machine.Icall sv tg) -> inL (Machine.pc s) = true -> inL tg = true ->
  (Datatypes.length (Machine.rsb s) < cap')%coq_nat ->
  Machine.step c inL cap' s Dstep = Some (s', o) ->
  Machine.ms s' = Machine.ms s /\ Machine.rsb s' = (Machine.pc s + 1)%Z :: Machine.rsb s.
Proof.
  move=> Hc H1 H2 Hl. rewrite /Machine.step Hc H1 H2 /=.
  case: (sv _ _) => t' o'.
  have -> : List.firstn cap' ((Machine.pc s + 1)%Z :: Machine.rsb s) =
            (Machine.pc s + 1)%Z :: Machine.rsb s.
  { apply: List.firstn_all2. exact: Hl. }
  by move=> [<-].
Qed.

Lemma step_iret {Dt} (c : addr -> option (Machine.instr Dt)) inL cap' s s' o ld r rest :
  c (Machine.pc s) = Some (Machine.Iret ld) -> inL (Machine.pc s) = true ->
  Machine.rsb s = r :: rest -> Machine.step c inL cap' s Dstep = Some (s', o) ->
  Machine.rsb s' = rest /\ Machine.ms s' = Machine.ms s || ~~ Z.eqb r (ld (Machine.dat s)).1.1.
Proof.
  move=> Hc HL Hr. rewrite /Machine.step Hc HL Hr.
  case: (ld _) => [[act t'] o'] /=. by move=> [<-].
Qed.

Lemma code_wf_eq {Dt} (c : addr -> option (Machine.instr Dt)) : Machine.code_wf eq c.
Proof. move=> a i _. case: i => /= *; by subst. Qed.

Section SOUND.

Variables (fn : funname) (fd : asm_fundef) (cap : nat).
Hypothesis Hfd : get_fundef funs fn = Some fd.
Hypothesis Hck : check_export fn cap = true.

Local Notation R := (reach fn).
Local Notation HH := (heights R).
Local Notation B := (inR R).
Local Notation fnm := (fnum R).
Local Notation ht := (htf HH).
Local Notation tl := (tlx fn fd).
Local Notation xe := (x_exit_j p pro tail fn fd).
Local Notation body := (asm_fd_body fd).

Lemma ck_parts :
  [/\ asm_fd_export fd, last_fence body, nth 0 HH 0 <= cap, all (check_fun R HH fn) R,
      labels_okb & small_dom labels].
Proof. move: Hck. rewrite /check_export Hfd. by case/and5P => ? ? ? ? /andP [? ?]. Qed.

Lemma ck_export : asm_fd_export fd.
Proof. by case: ck_parts. Qed.

Lemma ck_small : small_dom labels.
Proof. by case: ck_parts. Qed.

Lemma ck_body_pos : 0 < size body.
Proof.
  case: ck_parts => _ + _ _ _ _. rewrite /last_fence. by case: body.
Qed.

Lemma hdr_fd : hdr pro fd = size pro.
Proof. by rewrite /hdr ck_export. Qed.

Lemma ftl_fd : ftl tail fd = (size tail).+1.
Proof. by rewrite /ftl ck_export. Qed.

Lemma ck_labels : labels_ok p.
Proof.
  case: ck_parts => _ _ _ _ + _. rewrite /labels_okb => Hall.
  move=> f fdf i ai lbl ct Hf Hi Ea.
  have := all_onth (all_get Hall Hf) Hi. rewrite /= Ea. case: find_label => // j _. by exists j.
Qed.

Lemma fn_in : fn \in R.
Proof. by rewrite inE eqxx. Qed.

Lemma index_fn : seq.index fn R = 0.
Proof. by rewrite /reach /= eqxx. Qed.

Lemma index_ne g : g != fn -> seq.index g R <> 0.
Proof. by rewrite /reach /= eq_sym => /negbTE ->. Qed.

Lemma check_fun_at f :
  f \in R ->
  exists fdf, get_fundef funs f = Some fdf /\ ((f == fn) || ~~ asm_fd_export fdf) /\
    forall i ai, onth (asm_fd_body fdf) i = Some ai ->
      check_instr R HH fn f (asm_fd_body fdf) i (asmi_i ai).
Proof.
  case: ck_parts => _ _ _ /allP Hall _ _ Hf. have := Hall f Hf. rewrite /check_fun.
  case Hg: get_fundef => [fdf|] //. case/andP => He /allP Hb. exists fdf. do 2 split => //.
  move=> i ai Hi. have := Hb i. rewrite mem_iota add0n (onth_size Hi) Hi. by apply.
Qed.

Lemma sub_noexp f fdf :
  f \in R -> get_fundef funs f = Some fdf -> f <> fn ->
  hdr pro fdf = 0 /\ ftl tail fdf = 0.
Proof.
  move=> Hf Hg Hne. have [fdf' [Hg' [He _]]] := check_fun_at Hf. rewrite Hg in Hg'. case: Hg' => <- in He.
  move: He. have /negbTE -> : f != fn by apply/eqP. rewrite /= /hdr /ftl. by case: asm_fd_export.
Qed.

Lemma f_fn f fdf : get_fundef funs f = Some fdf -> f = fn -> fdf = fd.
Proof. move=> Hf Ef. subst f. rewrite Hfd in Hf. by case: Hf. Qed.

Lemma B_lay f fdf i :
  f \in R -> get_fundef funs f = Some fdf -> i < size (asm_fd_body fdf) + ftl tail fdf ->
  B (lay f i).
Proof. move=> Hf Hg Hi. apply/hasP. exists f => //. exact: in_fun_lay Hg Hi. Qed.

Lemma B_inv a :
  B a ->
  exists f fdf b, f \in R /\ find_fun pro tail funs 0 f = Some (fdf, b) /\
    (b <= a < b + span pro tail fdf - 1)%Z /\
    region pro tail funs 0 a = Some (f, fdf, Z.to_nat (a - b)).
Proof.
  case/hasP => f Hf /in_fun_region [fdf [b [_ [Hb [Hab Hr]]]]]. by exists f, fdf, b.
Qed.

Lemma tl_lay f fdf i :
  get_fundef funs f = Some fdf -> i < size (asm_fd_body fdf) -> tl (lay f i) = false.
Proof.
  move=> Hf Hi. apply/hasP => -[j]. rewrite mem_iota add0n => Hj /Z.eqb_eq E.
  have Hb1 : i <= size (asm_fd_body fdf) + ftl tail fdf by apply: leq_trans (ltnW Hi) (leq_addr _ _).
  have Hb2 : size body + j <= size body + ftl tail fd.
  { rewrite ftl_fd leq_add2l. exact: leq_trans (ltnW Hj) (leqnSn _). }
  have [Ef Ei] := layout_inj Hf Hfd Hb1 Hb2 E. subst f. rewrite Hfd in Hf. case: Hf => Ed.
  subst fdf. by rewrite Ei ltnNge leq_addr in Hi.
Qed.

Lemma xe_lay f fdf i :
  get_fundef funs f = Some fdf -> i < size (asm_fd_body fdf) -> Z.eqb (lay f i) xe = false.
Proof.
  move=> Hf Hi. apply/Z.eqb_neq => E.
  have Hb1 : i <= size (asm_fd_body fdf) + ftl tail fdf by apply: leq_trans (ltnW Hi) (leq_addr _ _).
  have Hb2 : size body + size tail <= size body + ftl tail fd by rewrite ftl_fd leq_add2l.
  have [Ef Ei] := layout_inj Hf Hfd Hb1 Hb2 E. subst f. rewrite Hfd in Hf. case: Hf => Ed.
  subst fdf. by rewrite Ei ltnNge leq_addr in Hi.
Qed.

Local Notation XX z := (tl z%Z || Z.eqb z%Z xe).

Lemma pos_ok f fdf j :
  f \in R -> get_fundef funs f = Some fdf -> j < size (asm_fd_body fdf) ->
  B (lay f j) /\ fnm (lay f j) = seq.index f R /\ XX (lay f j) = false.
Proof.
  move=> Hf Hg Hj. split; [|split].
  - apply: B_lay Hf Hg _. exact: leq_trans Hj (leq_addr _ _).
  - apply: fnum_lay Hg _. exact: leq_trans (ltnW Hj) (leq_addr _ _).
  - by rewrite (tl_lay Hg Hj) (xe_lay Hg Hj).
Qed.

Lemma XX_low z : (z < lay fn (size body))%Z -> XX z = false.
Proof.
  move=> Hz. have [b [Hb [_ Hl]]] := layout_found pro tail Hfd.
  rewrite Hl in Hz. apply/norP; split.
  - apply/hasP => -[j _ /Z.eqb_eq E]. rewrite E Hl in Hz. rewrite -?plusE in Hz. lia.
  - apply/negP => /Z.eqb_eq E. rewrite E /x_exit_j Hl in Hz. rewrite -?plusE in Hz. lia.
Qed.

Lemma onth_none {T} (s : seq T) i : size s <= i -> onth s i = None.
Proof. elim: s i => [|y s IH] [|i] //= H. exact: IH. Qed.

Lemma check_noctl R' H' f c i ai :
  ~~ is_ctl ai -> ~~ is_fence_at ai -> check_instr R' H' fn f c i ai -> i.+1 < size c.
Proof.
  rewrite /check_instr.
  case: ai => [|k l|d l|rl|arg|lbl ct|d rl|rl||o args|o|ty a'|z ad] //= _ Hf;
    rewrite ?(negbTE Hf) ?andbF //.
Qed.

Definition else_ok (a : addr) (ins : instr) : Prop :=
  match ins with
  | Machine.Ibasic _ _ => B (a + 1)%Z = true /\ fnm (a + 1)%Z = fnm a /\ XX (a + 1)%Z = false
  | Machine.Ifence => B (a + 1)%Z = true /\ fnm (a + 1)%Z = fnm a
  | Machine.Ibr _ t =>
      B t = true /\ fnm t = fnm a /\ XX t = false /\
      B (a + 1)%Z = true /\ fnm (a + 1)%Z = fnm a /\ XX (a + 1)%Z = false
  | Machine.Ijmp t => B t = true /\ fnm t = fnm a /\ XX t = false
  | Machine.Icall _ t =>
      B t = true /\ fnm t <> 0 /\ (ht (fnm t) < ht (fnm a))%coq_nat /\ XX t = false /\
      B (a + 1)%Z = true /\ fnm (a + 1)%Z = fnm a /\ XX (a + 1)%Z = false
  | Machine.Iret _ => fnm a <> 0
  | Machine.Ijmpi _ => False
  end.

Lemma body_case f fdf i0 ai ins :
  f \in R -> get_fundef funs f = Some fdf -> onth (asm_fd_body fdf) i0 = Some ai ->
  fcode (lay f i0) = Some ins -> else_ok (lay f i0) ins.
Proof.
  move=> Hf Hg Ho. set c := asm_fd_body fdf. have Hs := onth_size Ho.
  have [fdf' [Hg' [Hex Hck_f]]] := check_fun_at Hf. rewrite Hg in Hg'. case: Hg' => Ed. subst fdf'.
  have Hci := Hck_f _ _ Ho.
  have Hfnum : fnm (lay f i0) = seq.index f R.
  { apply: fnum_lay Hg _. exact: leq_trans (ltnW Hs) (leq_addr _ _). }
  have Hnext : i0.+1 < size c ->
      B (lay f i0 + 1)%Z /\ fnm (lay f i0 + 1)%Z = fnm (lay f i0) /\ XX (lay f i0 + 1)%Z = false.
  { move=> Hn. rewrite -(lay_S _ Hg) Hfnum. exact: pos_ok Hf Hg Hn. }
  rewrite /fcode (fence_slot_lay Hg (leq_trans (ltnW Hs) (leq_addr _ _))) Ho.
  case Hfe: (is_fence_at (asmi_i ai)).
  -
    move=> [<-] /=. move: Hci Hfe. rewrite /check_instr.
    case: (asmi_i ai) => [|k l|d l|rl|arg|lbl ct|d rl|rl||o args|o|ty a'|z ad];
      rewrite ?/is_fence_at ?andbF //= => Hci Hfe.
    move: Hci. rewrite /is_fence_at Hfe. case/andP => _ /orP [Hn | /andP [/eqP Ef /eqP En]].
    + by have [? [? _]] := Hnext Hn.
    + subst f. rewrite Hfd in Hg. case: Hg => Ed. subst fdf.
      rewrite -(lay_S _ Hfd) En Hfnum. split.
      * apply: B_lay fn_in Hfd _. by rewrite ftl_fd -addn1 leq_add2l.
      * by rewrite (fnum_lay _ Hfd) // leq_addr.
  - rewrite (jcode_body jmpi_ret pro tail xret fb_dat fb_cond fb_tgt Hg Ho).
    case Hctl: (is_ctl (asmi_i ai)).
    2: { rewrite (tr_data p jmpi_ret pro tail fb_dat fb_cond fb_tgt f c i0 (negbT Hctl)).
         move=> [<-] /=. apply: Hnext. apply: (check_noctl (negbT Hctl) (negbT Hfe) Hci). }
    move: Hci Hctl. rewrite /check_instr.
    case: (asmi_i ai) => [|k l|d l|[g lbl]|arg|lbl ct|d [g lbl]|[g lbl]||o args|o|ty a'|z ad] //= Hci _.
    +
      case/andP: Hci => /eqP Eg. subst g. rewrite /local_ok. case Hl: find_label => [j|] // Hj.
      rewrite Hg /= Hl /= => -[<-] /=. rewrite Hfnum. exact: pos_ok Hf Hg Hj.
    +
      case/andP: Hci => -> Hne /= [<-] /=. rewrite Hfnum. exact: index_ne.
    +
      case/andP: Hci => Hn. rewrite /local_ok. case Hl: find_label => [j|] // Hj [<-].
      have [H1 [H2 H3]] := pos_ok Hf Hg Hj. have [H4 [H5 H6]] := Hnext Hn.
      rewrite /else_ok Hfnum in H5 *.
      exact: (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 H6))))).
    +
      case/and5P: Hci => Hn _ HgR Hgn /andP [Hco Hh]. move: Hco. rewrite /callee_ok.
      case Hgd: get_fundef => [gd|] //. case/and3P => _ Hsz. case Hl: find_label => [j|] // /eqP Ej.
      subst j. rewrite /= => -[<-].
      have [HB1 [Hf1 HX1]] := pos_ok HgR Hgd Hsz. have [H4 [H5 H6]] := Hnext Hn.
      rewrite /else_ok Hf1 Hfnum in H5 *.
      have Hlt : (htf HH (seq.index g R) < htf HH (seq.index f R))%coq_nat by apply/ltP.
      exact: (conj HB1 (conj (index_ne Hgn) (conj Hlt (conj HX1 (conj H4 (conj H5 H6)))))).
    +
      case/and5P: Hci => Hn _ HgR Hgn /andP [Hco Hh]. move: Hco. rewrite /callee_ok.
      case Hgd: get_fundef => [gd|] //. case/and3P => _ Hsz. case Hl: find_label => [j|] // /eqP Ej.
      subst j. rewrite /= => -[<-].
      have [HB1 [Hf1 HX1]] := pos_ok HgR Hgd Hsz. have [H4 [H5 H6]] := Hnext Hn.
      rewrite /else_ok Hf1 Hfnum in H5 *.
      have Hlt : (htf HH (seq.index g R) < htf HH (seq.index f R))%coq_nat by apply/ltP.
      exact: (conj HB1 (conj (index_ne Hgn) (conj Hlt (conj HX1 (conj H4 (conj H5 H6)))))).
    +
      case/andP: Hci => _ Hne [<-] /=. rewrite Hfnum. exact: index_ne.
Qed.

Lemma check_shape pre pub xleak xlen xok post :
  Machine.body_shape fcode B cap (fx fn fd R pre pub xleak xlen xok post) fnm ht tl.
Proof.
  have [b [Hb [Hbase Hlay]]] := layout_found pro tail Hfd.
  have Hsb := ck_body_pos.
  have Hspan : span pro tail fd = Z.of_nat (size pro + size body + (size tail).+1).+1.
  { by rewrite span_eq hdr_fd ftl_fd. }
  rewrite /Machine.body_shape /fx /Machine.exit_seq.
  cbn [Machine.x_body Machine.x_entry Machine.x_exit].
  split; [|split; [|split]].
  -
    have Hr : region pro tail funs 0 b = Some (fn, fd, 0).
    { have := region_find (k := 0%Z) Hb. rewrite Z.add_0_r. apply. rewrite Hspan. lia. }
    rewrite Hbase. split; [|split].
    + apply/hasP. exists fn; first exact: fn_in. rewrite /in_fun Hb Hspan -?plusE.
      apply/andP; split; [apply/Z.leb_le | apply/Z.ltb_lt]; lia.
    + by rewrite /fnum Hr index_fn.
    + apply/leP. by case: ck_parts.
  -
    have Hx : size body + size tail <= size body + ftl tail fd by rewrite ftl_fd leq_add2l.
    split; [|split].
    + apply: B_lay fn_in Hfd _. by rewrite ftl_fd ltn_add2l ltnSn.
    + rewrite /fcode /x_exit_j (fence_slot_lay Hfd Hx) onth_none ?leq_addr //.
      by rewrite (jcode_exit jmpi_ret pro tail xret fb_dat fb_cond fb_tgt Hfd ck_export).
    + by rewrite /x_exit_j (fnum_lay _ Hfd Hx) index_fn.
  - by [].
  - move=> a i HB Hc Hne.
    have [f [fdf [bf [Hf [Hbf [Hab Hr]]]]]] := B_inv HB.
    have [Hgf [_ Hlayf]] := find_fun_layout Hbf.
    have Hspanf := span_eq fdf.
    set k := Z.to_nat (a - bf) in Hr.
    have Ha : a = (bf + Z.of_nat k)%Z by rewrite /k; lia.
    have Hk : k < hdr pro fdf + size (asm_fd_body fdf) + ftl tail fdf.
    { apply/ltP. move: Hab. rewrite Hspanf /k -?plusE. lia. }
    have Hfnum : fnm a = seq.index f R by rewrite /fnum Hr.
    have Hfn : f <> fn -> hdr pro fdf = 0 /\ ftl tail fdf = 0 := sub_noexp Hf Hgf.
    case: (ltnP k (hdr pro fdf)) => Hk1.
    +
      have Ef : f = fn. { case: (f =P fn) => // /Hfn [Hh _]. by rewrite Hh in Hk1. }
      subst f. have Ed := f_fn Hgf erefl. subst fdf. rewrite Hb in Hbf. case: Hbf => Eb. subst bf.
      have Hc' : fcode a = option_map basic_of (onth pro k).
      { by rewrite /fcode /fence_slot Hr leqNgt Hk1 /= /jcode Hr /code_at Hk1. }
      rewrite Hc' in Hc. case Hp: (onth pro k) Hc => [ul|] //= [<-].
      have Hk1' : (k < size pro)%coq_nat by apply/ltP; rewrite -hdr_fd.
      have Hlow : forall z, (z < b + Z.of_nat (size pro + 1))%Z -> XX z = false.
      { move=> z Hz. apply: XX_low. rewrite Hlay hdr_fd. move/ltP: Hsb => Hsb'.
        rewrite -?plusE in Hz *. lia. }
      have HXa : XX a = false by apply: Hlow; rewrite Ha -?plusE; lia.
      have Htl : tl a = false by move/norP: HXa => [/negbTE].
      rewrite Htl.
      change (B (a + 1)%Z = true /\ fnm (a + 1)%Z = fnm a /\ XX (a + 1)%Z = false).
      split; [|split].
      * apply/hasP. exists fn; first exact: fn_in. rewrite /in_fun Hb Hspan -?plusE.
        apply/andP; split; [apply/Z.leb_le | apply/Z.ltb_lt]; rewrite Ha -?plusE; move/ltP: Hsb; lia.
      * have Hr1 : region pro tail funs 0 (a + 1) = Some (fn, fd, k.+1).
        { have := region_find (k := (Z.of_nat k + 1)%Z) Hb.
          have -> : (b + (Z.of_nat k + 1))%Z = (a + 1)%Z by rewrite Ha; lia.
          have -> : Z.to_nat (Z.of_nat k + 1) = k.+1 by lia.
          apply. rewrite Hspan -?plusE. move/ltP: Hsb. lia. }
        by rewrite Hfnum /fnum Hr1.
      * apply: Hlow. rewrite Ha -?plusE. lia.
    + case: (ltnP k (hdr pro fdf + size (asm_fd_body fdf))) => Hk2.
      *
        set i0 := k - hdr pro fdf.
        have Hi0 : i0 < size (asm_fd_body fdf).
        { apply/ltP. move/ltP: Hk2. move/leP: Hk1. rewrite /i0 -?minusE -?plusE. lia. }
        have Ha' : a = lay f i0 by rewrite Ha Hlayf /i0 subnKC.
        have [ai Hai] := onth_lt Hi0.
        have Htl : tl a = false by rewrite Ha'; exact: tl_lay Hgf Hi0.
        rewrite Htl. rewrite Ha' in Hc *. exact: body_case Hf Hgf Hai Hc.
      *
        have Ef : f = fn.
        { case: (f =P fn) => // /Hfn [Hh Ht]. move: Hk Hk2. rewrite Ht addn0 => Hk Hk2.
          by rewrite ltnNge Hk2 in Hk. }
        subst f. have Ed := f_fn Hgf erefl. subst fdf. rewrite Hb in Hbf. case: Hbf => Eb. subst bf.
        set j := k - (hdr pro fd + size body).
        have Hj : j <= size tail.
        { apply/leP. move/ltP: Hk. move/leP: Hk2. rewrite ftl_fd /j -?minusE -?plusE. lia. }
        have Ha' : a = lay fn (size body + j) by rewrite Ha Hlay addnA /j subnKC.
        have Hjt : j < size tail.
        { rewrite ltn_neqAle Hj andbT. apply/eqP => Ejt. apply: Hne. by rewrite Ha' Ejt. }
        have Hbd : size body + j <= size body + ftl tail fd.
        { by rewrite ftl_fd leq_add2l (leq_trans Hj (leqnSn _)). }
        have Hc' : fcode a = option_map basic_of (onth tail j).
        { rewrite /fcode Ha' (fence_slot_lay Hfd Hbd) onth_none ?leq_addr //.
          exact: (jcode_tail jmpi_ret pro xret fb_dat fb_cond fb_tgt Hfd ck_export Hjt). }
        have [ul Hul] := onth_lt Hjt. rewrite Hc' Hul in Hc. case: Hc => <-.
        have Htl : tl a = true.
        { rewrite Ha'. apply/hasP. exists j; first by rewrite mem_iota add0n Hjt.
          exact: Z.eqb_refl. }
        rewrite Htl /=.
        have Ha1 : (a + 1)%Z = lay fn (size body + j).+1 by rewrite Ha' (lay_S _ Hfd).
        have Hbd1 : (size body + j).+1 <= size body + ftl tail fd.
        { by rewrite ftl_fd -addnS leq_add2l ltnS. }
        rewrite Ha1 Hfnum. split; [|split].
        -- apply: B_lay fn_in Hfd _. by rewrite ftl_fd -addnS ltn_add2l ltnS.
        -- by rewrite (fnum_lay _ Hfd Hbd1).
        -- case: (ltnP j.+1 (size tail)) => Hj1.
           ++ apply/orP; left. apply/hasP. exists j.+1; first by rewrite mem_iota add0n Hj1.
              by rewrite addnS Z.eqb_refl.
           ++ apply/orP; right. have Ej : j.+1 = size tail by apply/eqP; rewrite eqn_leq Hj1 Hjt.
              by rewrite /x_exit_j -addnS Ej Z.eqb_refl.
Qed.

(* Theorem 4 of the paper. If [check_export] accepts [fn], its export
   record meets [Machine.body_ok], WF in the paper, for every
   specification, and its region L is closed. *)
Theorem check_sound pre pub xleak xlen xok post :
  Machine.body_ok fcode B cap (fx fn fd R pre pub xleak xlen xok post) /\
  Machine.L_closed fcode B.
Proof.
  split; first by exists fnm, ht, tl; exact: check_shape.
  exact: closed_of_shape (check_shape pre pub xleak xlen xok post) (fun _ => erefl).
Qed.

Section PATH.

Variables (pre : mstate -> bool) (pub : mstate -> seq Z)
  (xleak : seq Z -> seq Boundary.directive -> seq obs)
  (xlen : seq Z -> seq Boundary.directive -> nat)
  (xok : seq Z -> seq Boundary.directive -> bool).

Local Notation xs := (fx fn fd R pre pub xleak xlen xok (fun t => t)).
Local Notation inv := (Machine.inv xs fnm ht tl).
Local Notation c1 := (Machine.isolated fcode B).
Local Notation goodj := (good p pro tail fn pre).
Local Notation inT := (fun _ : addr => true).

Lemma shape0 : Machine.body_shape fcode B cap xs fnm ht tl.
Proof. exact: check_shape. Qed.

Lemma inv_B t : inv t -> B (Machine.pc t).
Proof. by case. Qed.

Lemma inv_good t : goodj t = true -> inv t.
Proof.
  rewrite /good. case/andP => /andP [/andP [/Z.eqb_eq Hpc Hm] Hr] _.
  apply: (Machine.inv_entry fcode B cap xs fnm ht tl t shape0 Hpc); first exact/negbTE.
  by case: (Machine.rsb t) Hr.
Qed.

Lemma c1_fcode t : inv t -> c1 (Machine.pc t) = fcode (Machine.pc t).
Proof. move=> /inv_B HB. by rewrite /Machine.isolated HB. Qed.

Lemma step_c1_jc t :
  inv t -> Machine.ms t = false ->
  Machine.step c1 B cap t Dstep = Machine.step jc B cap t Dstep.
Proof.
  move=> Hi Hm. rewrite (Machine.step_code_ext c1 fcode B cap t Dstep (c1_fcode Hi)).
  exact: fcode_step.
Qed.

Lemma inv_c1 t d t' o :
  inv t -> Machine.pc t <> xe -> Machine.step c1 B cap t d = Some (t', o) -> inv t'.
Proof.
  move=> Hi Hne. exact: (Machine.inv_step eq (fun _ => None) fcode B cap xs fnm ht tl t d t' o
                           shape0 Hi Hne).
Qed.

Lemma inv_jc t t' o :
  inv t -> Machine.ms t = false -> Machine.pc t <> xe ->
  Machine.step jc B cap t Dstep = Some (t', o) -> inv t'.
Proof. move=> Hi Hm Hne Hs. apply: (inv_c1 (d := Dstep) (o := o) Hi Hne). by rewrite (step_c1_jc Hi Hm). Qed.

Lemma crun_c1_jc n t :
  inv t -> Machine.crun c1 B cap xe t n = Machine.crun jc B cap xe t n.
Proof.
  apply: (crun_transfer (P := inv)).
  - move=> s Hi Hm _. exact: step_c1_jc.
  - move=> s s' o Hi _ Hne Hs. exact: inv_c1 Hi Hne Hs.
Qed.

Lemma jc_call_B t sv tg :
  inv t -> Machine.pc t <> xe -> jc (Machine.pc t) = Some (Machine.Icall sv tg) -> B tg.
Proof.
  move=> Hi Hne Hc. case Hf: (fence_slot (Machine.pc t)).
  - have [u [lk [E _]]] := jc_fence Hf. by rewrite E in Hc.
  - have Hfc : fcode (Machine.pc t) = Some (Machine.Icall sv tg) by rewrite /fcode Hf.
    have [_ [_ [_ Hb]]] := shape0. have := Hb _ _ (inv_B Hi) Hfc Hne.
    by case: (tl _) => /= [[]|[-> _]].
Qed.

Lemma crun_c1_iso n t :
  inv t ->
  Machine.crun c1 B cap xe t n = Machine.crun (Machine.isolated jc inT) inT cap xe t n.
Proof.
  apply: (crun_transfer (P := inv)).
  - move=> s Hi Hm Hne. etransitivity; first exact: step_c1_jc.
    rewrite (Machine.step_code_ext (Machine.isolated jc inT) jc inT cap s Dstep) //.
    apply: step_inL_ext; first by rewrite (inv_B Hi).
    move=> sv tg Hc. by rewrite (jc_call_B Hi Hne Hc).
  - move=> s s' o Hi _ Hne Hs. exact: inv_c1 Hi Hne Hs.
Qed.

Definition jterm : Prop :=
  forall t, goodj t = true ->
    exists n js', asmsem_body_n p (endpc fn fd) n (jentry fn fd (m0_of pro t)) = ok (inr js').

Lemma fpath t n js' :
  goodj t = true ->
  asmsem_body_n p (endpc fn fd) n (jentry fn fd (m0_of pro t)) = ok (inr js') ->
  exists N, Machine.crun c1 B cap xe t N = Some None \/
    exists te, Machine.crun c1 B cap xe t N = Some (Some te) /\
      Machine.dat te = apply_basics tail (asm_m js').
Proof.
  move=> Hg Hrun.
  have [N HN] := export_path (jmpi_ret := jmpi_ret) (xret := xret) (fb_dat := fb_dat)
    (fb_cond := fb_cond) (fb_tgt := fb_tgt) Hfd ck_export ck_labels (inL := inT) cap
    (fun _ _ => erefl) Hg Hrun.
  exists N. by rewrite (crun_c1_iso N (inv_good Hg)).
Qed.

Lemma fsettles :
  jterm -> forall t, goodj t = true -> exists n, Machine.crun c1 B cap xe t n <> None.
Proof.
  move=> Ht t Hg. have [n [js' Hrun]] := Ht t Hg.
  by have [N [HN | [te [HN _]]]] := fpath Hg Hrun; exists N; rewrite HN.
Qed.

(* [Inv js sg t] holds along a committed path. [t] satisfies Machine's
   invariant [inv], corresponds to Jasmin's state [js], is committed, and
   its RSB agrees with shadow stack [sg]. *)
Definition Inv js sg t : Prop :=
  inv t /\ corr p pro tail js t /\ Machine.ms t = false /\ stk_rel (Machine.rsb t) sg.

Lemma lay_in_R f fdf i :
  get_fundef funs f = Some fdf -> i <= size (asm_fd_body fdf) + ftl tail fdf ->
  B (lay f i) -> f \in R.
Proof.
  move=> Hf Hi /B_inv [g [gd [bg [Hg [_ [_ Hr]]]]]].
  rewrite (region_layout pro Hf Hi) in Hr. case: Hr => Efg _ _. by rewrite Efg.
Qed.

Lemma lag' js t :
  inv t -> corr p pro tail js t -> Machine.ms t = false ->
  exists j0 t0, corr_exact p pro tail js t0 /\ Machine.ms t0 = false /\
    Machine.rsb t0 = Machine.rsb t /\ inv t0 /\
    forall k, Machine.crun jc B cap xe t (j0 + k) = Machine.crun jc B cap xe t0 k.
Proof.
  move=> Hi [Hwf [Hd [Hp | [j [ai [Eip [Hj [Hl Hp]]]]]]]] Hm.
  - exists 0, t. by do 4 split => //.
  - case: js Hwf Hd Eip Hj Hp => m f cc ip [fd' [Hf [Ec Hle]]] /= Hd Eip Hj Hp.
    rewrite /= in Hf Ec Hle. subst cc ip.
    have Hs := onth_size Hj.
    have Hjc : jc (lay f j) = tr p jmpi_ret pro tail fb_dat fb_cond fb_tgt f (asm_fd_body fd') j
                                (asmi_i ai)
      := jcode_body jmpi_ret pro tail xret fb_dat fb_cond fb_tgt Hf Hj.
    move: Hl Hjc. case Ea: (asmi_i ai) => [|lk ll|||||||||||] //= _ Hjc.
    set t1 := Machine.mkState (Machine.pc t + 1)%Z m false (Machine.rsb t).
    have Hs1 : Machine.step jc B cap t Dstep = Some (t1, [::]).
    { rewrite -Hp in Hjc. by rewrite /Machine.step Hjc /= Hd Hm. }
    have Hpx : Machine.pc t <> xe.
    { rewrite Hp. apply: (hx_exit Hfd ck_export Hf); first by apply: ltnW.
      move=> [Ef Ej]. subst f. rewrite Hfd in Hf. case: Hf => Hf. subst fd'.
      by rewrite Ej ltnn in Hs. }
    exists 1, t1. split; last split => //.
    + split; first by exists fd'.
      split => //=. by rewrite (lay_S _ Hf) Hp.
    + split => //. split; first exact: inv_jc Hi Hm Hpx Hs1.
      move=> k. exact: Machine.crun_step jc B cap xe t k t1 [::] Hpx Hm Hs1.
Qed.

(* At an internal return on a committed path, the RSB's top entry is the
   actual target, and its remaining entries agree with the shadow stack's
   remaining words. Three facts give this result. Each return reads the
   word that its call wrote. That word decodes to the label after its
   call. No earlier label of its function has that name. *)
Theorem rsb_top js sg t js1 sg1 ld r rest :
  corr_exact p pro tail js t -> stk_rel (Machine.rsb t) sg ->
  fetch_and_eval p js = ok js1 -> ra_next js sg sg1 ->
  jc (Machine.pc t) = Some (Machine.Iret ld) -> Machine.rsb t = r :: rest ->
  r = (ld (Machine.dat t)).1.1 /\ stk_rel rest sg1.
Proof.
  case: js => m f c ip [[fdf [Hf [Ec Hle]]] [Hd Hp]]. rewrite /= in Hf Ec Hle Hd Hp. subst c.
  move=> Hst Hfe Hra Hjc Hr.
  move: (Hfe). rewrite /fetch_and_eval /=. case Ho: onth => [ai|] // Hev.
  rewrite /ra_next /= Ho in Hra.
  rewrite Hp (jcode_body jmpi_ret pro tail xret fb_dat fb_cond fb_tgt Hf Ho) in Hjc.
  have [Hkind Hld] := tr_iret Hjc.
  rewrite Hd (Hld m js1 Hev).
  rewrite Hr /= in Hst. case: sg Hst Hra => [|w sg'] //.
  move=> [[f' [fd' [lbl' [i' [Hf' [Hdec [Hl' Er]]]]]]] Hst'] Hra.
  have Hland : forall s', eval_JMP p (f', lbl') s' = ok js1 -> r = land_ret p pro tail js1.
  { move=> s' H. by rewrite Er (eval_JMP_land Hf' Hl' H). }
  case: Hkind => [Ea | [d [Ea Hj]]]; rewrite Ea in Hra Hev.
  -
    case: Hra => w0 [Hw Esg]. case: Esg => Ew Esg. subst w0 sg'.
    move: Hw. rewrite /ret_word. case Hpop: eval_POP => [[s' w1]|] // [Ew]. subst w1.
    move: Hev. rewrite /= Hpop /= Hdec => Hev. split; [exact: Hland Hev | exact: Hst'].
  -
    move: Hra. rewrite Hj => -[w0 [Hw Esg]]. case: Esg => Ew Esg. subst w0 sg'.
    move: Hw. rewrite /ret_word. case Hv: (_ >>= _) => [w1|] // [Ew]. subst w1.
    move: Hev. rewrite /= Hv /= Hdec => Hev. split; [exact: Hland Hev | exact: Hst'].
Qed.

Lemma ra_one js sg t js1 sg1 :
  Inv js sg t -> (asm_f js, asm_ip js) <> endpc fn fd ->
  fetch_and_eval p js = ok js1 -> ra_next js sg sg1 ->
  exists j t1, Inv js1 sg1 t1 /\
    forall k, Machine.crun jc B cap xe t (j + k) = Machine.crun jc B cap xe t1 k.
Proof.
  move=> [Hi [Hc [Hm Hst]]] Hne Hfe Hra.
  have [j0 [t0 [Hce [Hm0 [Hr0 [Hi0 Hk0]]]]]] := lag' Hi Hc Hm.
  rewrite -Hr0 in Hst.
  have Hret : forall ld r rest, jc (Machine.pc t0) = Some (Machine.Iret ld) ->
      Machine.rsb t0 = r :: rest -> r = (ld (Machine.dat t0)).1.1 /\ stk_rel rest sg1.
  { move=> ld r rest. exact: rsb_top Hce Hst Hfe Hra. }
  clear Hc. move: Hce Hne Hfe Hra. case: js => m f c ip [[fdf [Hf [Ec Hle]]] [Hd Hp]].
  rewrite /= in Hf Ec Hle Hd Hp. subst c. move=> /= Hne Hfe Hra.
  have Hjs : wf_js p (jst f (asm_fd_body fdf) ip m) by exists fdf.
  have [t1 [o [Hs1 [Hd1 Hc1]]]] :=
    sim_step_dstep jmpi_ret xret fb_dat fb_cond fb_tgt B cap ck_labels Hjs Hp Hd Hm0 Hfe.
  move: (Hfe). rewrite /fetch_and_eval /=. case Ho: onth => [ai|] // Hev.
  rewrite /ra_next /= Ho in Hra.
  have Hs := onth_size Ho.
  have Hpx : Machine.pc t0 <> xe.
  { rewrite Hp. exact: (hx_exit Hfd ck_export Hf (ltnW Hs) Hne). }
  have Hjc : jc (Machine.pc t0) =
             tr p jmpi_ret pro tail fb_dat fb_cond fb_tgt f (asm_fd_body fdf) ip (asmi_i ai).
  { rewrite Hp. exact: (jcode_body jmpi_ret pro tail xret fb_dat fb_cond fb_tgt Hf Ho). }
  have HB0 := inv_B Hi0.
  have HfR : f \in R.
  { apply: (lay_in_R Hf (leq_trans (ltnW Hs) (leq_addr _ _))). by rewrite -Hp. }
  have [fdf' [Hf' [_ Hck_f]]] := check_fun_at HfR. rewrite Hf in Hf'. case: Hf' => Ed. subst fdf'.
  have Hci := Hck_f _ _ Ho.
  have Hfc : is_fence_at (asmi_i ai) = false -> fcode (Machine.pc t0) = jc (Machine.pc t0).
  { move=> Hnf. rewrite /fcode Hp (fence_slot_lay Hf (leq_trans (ltnW Hs) (leq_addr _ _))) Ho.
    by rewrite Hnf. }
  have Hkey : Machine.ms t1 = false /\ stk_rel (Machine.rsb t1) sg1.
  { case Hctl: (is_ctl (asmi_i ai)).
    2: { rewrite (tr_data p jmpi_ret pro tail fb_dat fb_cond fb_tgt f _ ip (negbT Hctl)) in Hjc.
         have [Hm1 Hr1] := step_plain Hjc I Hm0 Hs1. split => //.
         have Esg : sg1 = sg by move: Hra Hctl; case: (asmi_i ai).
         by rewrite Hr1 Esg. }
    have Hreturn : forall ld, jc (Machine.pc t0) = Some (Machine.Iret ld) ->
        Machine.ms t1 = false /\ stk_rel (Machine.rsb t1) sg1.
    { move=> ld Hjr.
      have Hfr : fcode (Machine.pc t0) = Some (Machine.Iret ld).
      { case Hf0: (fence_slot (Machine.pc t0)).
        - have [u [lk [E _]]] := jc_fence Hf0. by rewrite E in Hjr.
        - by rewrite /fcode Hf0. }
      have Hne0 : Machine.rsb t0 <> [::].
      { apply: (Machine.ret_rsb_nonempty fcode B cap xs fnm ht tl t0 shape0 Hi0 Hpx).
        by rewrite Hfr. }
      case Er0: (Machine.rsb t0) Hne0 => [|r rest] // _.
      have [Er Hst1] := Hret _ _ _ Hjr Er0.
      have [Hr1 Hm1] := step_iret Hjr HB0 Er0 Hs1.
      rewrite Hr1 Hm1 Hm0 -Er Z.eqb_refl. by split. }
    move: Hci Hjc Hra Hctl. rewrite /check_instr.
    case Ea: (asmi_i ai) => [|k l|d l|[g lbl]|arg|lbl ct|d [g lbl]|[g lbl]||op args|sc|ty a'|z ad]
      Hci Hjc Hra Hctl //.
    -
      move: Hci => /= /andP [/eqP Eg]. subst g. rewrite /local_ok.
      case Hl: find_label => [j|] // _.
      rewrite /tr in Hjc; cbv beta iota zeta in Hjc. rewrite (static_tgt_ok Hf Hl) in Hjc.
      have [Hm1 Hr1] := step_plain Hjc I Hm0 Hs1. move: Hra => /= ->. by rewrite Hr1.
    -
      move: Hci => /= /andP [Hj _]. rewrite /tr in Hjc; cbv beta iota zeta in Hjc. rewrite Hj in Hjc.
      exact: Hreturn Hjc.
    -
      move: Hci => /= /andP [_]. rewrite /local_ok. case Hl: find_label => [j|] // _.
      rewrite /tr in Hjc; cbv beta iota zeta in Hjc. rewrite Hl in Hjc.
      have [Hm1 Hr1] := step_plain Hjc I Hm0 Hs1. move: Hra => /= ->. by rewrite Hr1.
    -
      move: Hci => /= /and5P [_ Hrs HgR _ /andP [Hco _]]. move: Hco. rewrite /callee_ok.
      case Hgd: get_fundef => [gd|] //. case/and3P => _ Hsz. case Hl: find_label => [j|] // /eqP Ej.
      subst j. rewrite /tr in Hjc; cbv beta iota zeta in Hjc. rewrite (static_tgt_ok Hgd Hl) /= in Hjc.
      have [HBt _] := pos_ok HgR Hgd Hsz.
      have Hnf : is_fence_at (asmi_i ai) = false by rewrite Ea /is_fence_at andbF.
      have Hlen := Machine.push_no_truncate fcode B cap xs fnm ht tl t0 _ _ shape0 Hi0 Hpx
                     (etrans (Hfc Hnf) Hjc) (erefl _).
      have [Hm1 Hr1] := step_icall Hjc HB0 HBt Hlen Hs1.
      split; first by rewrite Hm1.
      case: Hra => ra [Hra Esg]. subst sg1. rewrite Hr1 /=. split => //.
      have [l [Hdec Hl1]] := ret_site_word Hrs ck_small Hra.
      exists f, fdf, l, ip.+1. do 3 split => //. by rewrite Hp (lay_S _ Hf).
    -
      move: Hci => /= /and5P [_ Hrs HgR _ /andP [Hco _]]. move: Hco. rewrite /callee_ok.
      case Hgd: get_fundef => [gd|] //. case/and3P => _ Hsz. case Hl: find_label => [j|] // /eqP Ej.
      subst j. rewrite /tr in Hjc; cbv beta iota zeta in Hjc. rewrite (static_tgt_ok Hgd Hl) /= in Hjc.
      have [HBt _] := pos_ok HgR Hgd Hsz.
      have Hnf : is_fence_at (asmi_i ai) = false by rewrite Ea /is_fence_at andbF.
      have Hlen := Machine.push_no_truncate fcode B cap xs fnm ht tl t0 _ _ shape0 Hi0 Hpx
                     (etrans (Hfc Hnf) Hjc) (erefl _).
      have [Hm1 Hr1] := step_icall Hjc HB0 HBt Hlen Hs1.
      split; first by rewrite Hm1.
      case: Hra => ra [Hra Esg]. subst sg1. rewrite Hr1 /=. split => //.
      have [l [Hdec Hl1]] := ret_site_word Hrs ck_small Hra.
      exists f, fdf, l, ip.+1. do 3 split => //. by rewrite Hp (lay_S _ Hf).
    -
      rewrite /tr in Hjc; cbv beta iota zeta in Hjc. exact: Hreturn Hjc. }
  have [Hm1 Hst1] := Hkey.
  exists (j0 + 1), t1. split.
  - split; first exact: inv_jc Hi0 Hm0 Hpx Hs1. split; first exact: Hc1 Hm1. by split.
  - move=> k. by rewrite -addnA add1n Hk0 (Machine.crun_step jc B cap xe t0 k t1 o Hpx Hm0 Hs1).
Qed.

Lemma ra_path js sg :
  ra_run (endpc fn fd) js sg -> forall t, Inv js sg t ->
  exists j te js' n, asmsem_body_n p (endpc fn fd) n js = ok (inr js') /\
    corr_exact p pro tail js' te /\ Machine.ms te = false /\ inv te /\
    forall k, Machine.crun jc B cap xe t (j + k) = Machine.crun jc B cap xe te k.
Proof.
  elim => [js0 sg0 Hend | js0 sg0 js1 sg1 Hne Hfe Hra _ IH] t HI.
  - have [Hi [Hc [Hm _]]] := HI. have [j0 [t0 [Hce [Hm0 [_ [Hi0 Hk0]]]]]] := lag' Hi Hc Hm.
    exists j0, t0, js0, 0. split => //.
    by rewrite asmsem_body_nE /asmsem_body -Hend eqxx.
  - have [j1 [t1 [HI1 Hk1]]] := ra_one HI Hne Hfe Hra.
    have [j2 [te [js' [n [Hrun [Hce [Hme [Hie Hk2]]]]]]]] := IH t1 HI1.
    exists (j1 + j2), te, js', n.+1. split.
    + rewrite asmsem_body_nE /asmsem_body. case: eqP => [E|_]; first by case: Hne; rewrite E.
      by rewrite Hfe /=.
    + do 3 (split => //). move=> k. by rewrite -addnA Hk1 Hk2.
Qed.

Lemma inv_body0 m0 : inv (Machine.mkState (lay fn 0) m0 false [::]).
Proof.
  have Hsb := ck_body_pos.
  have Hf0 : fnm (lay fn 0) = 0 by rewrite (fnum_lay _ Hfd) ?index_fn.
  apply: (Machine.inv_intro eq (fun _ => None) fcode B xs fnm ht tl).
  - exact: (B_lay fn_in Hfd (leq_trans Hsb (leq_addr _ _))).
  - by [].
  - by rewrite Hf0.
  - rewrite Hf0 /=. lia.
  - by [].
Qed.

Lemma ra_arrival_jc t n js' :
  goodj t = true ->
  ra_run (endpc fn fd) (jentry fn fd (m0_of pro t)) [::] ->
  asmsem_body_n p (endpc fn fd) n (jentry fn fd (m0_of pro t)) = ok (inr js') ->
  exists N, Machine.crun jc B cap xe t N =
    Some (Some (Machine.mkState xe (apply_basics tail (asm_m js')) false [::])).
Proof.
  case: t => pt dt mt rt. rewrite /good /=.
  case/andP => /andP [/andP [/Z.eqb_eq Hpt Hmt] Hrt] _ Hra Hrun.
  rewrite /m0_of /= in Hra Hrun.
  move: Hmt Hrt. case: mt => // _. case: rt => // _. subst pt.
  have Hh : hdr pro fd = size pro := hdr_fd.
  have Hpro : forall k, Machine.crun jc B cap xe (Machine.mkState (base p pro tail fn) dt false [::])
                (size pro + k) =
              Machine.crun jc B cap xe
                (Machine.mkState (lay fn 0) (m0_of pro (Machine.mkState (base p pro tail fn) dt false [::]))
                   false [::]) k.
  { move=> k. rewrite (crun_basics _ _ _ _ _) /=.
    - by rewrite (layout_base _ _ Hfd) Hh.
    - move=> j Hj. exact: (jcode_pro jmpi_ret tail xret fb_dat fb_cond fb_tgt Hfd ck_export Hj).
    - move=> j Hj E.
      have Hj' : (j < hdr pro fd)%nat by rewrite Hh.
      have := region_base tail Hfd Hj'. rewrite E /x_exit_j (region_layout pro Hfd).
      + move=> [Ej]. move/ltP: Hj'. rewrite -Ej -?plusE; lia.
      + by rewrite ftl_fd leq_add2l.
    - by []. }
  set tb := Machine.mkState (lay fn 0) (m0_of pro (Machine.mkState (base p pro tail fn) dt false [::]))
              false [::].
  have HI : Inv (jentry fn fd (m0_of pro (Machine.mkState (base p pro tail fn) dt false [::]))) [::] tb.
  { split; first exact: inv_body0. split; last by [].
    split; [by exists fd | split => //]. by left. }
  have [j1 [te [js'' [n' [Hrun' [[Hwf [Hd Hp]] [Hmte [Hie Hkte]]]]]]]] := ra_path Hra HI.
  have E := asmsem_det Hrun Hrun'. subst js''.
  have [Ef Eip] : asm_f js' = fn /\ asm_ip js' = size body by case: (asmsem_final Hrun).
  rewrite Ef Eip in Hp.
  have Hrte : Machine.rsb te = [::].
  { have [_ [_ [Hiff _]]] := Hie. apply/Hiff. rewrite Hp (fnum_lay _ Hfd) ?index_fn //.
    exact: leq_addr. }
  have Htl : forall k, Machine.crun jc B cap xe te (size tail + k) =
                       Machine.crun jc B cap xe
                         (Machine.mkState xe (apply_basics tail (asm_m js')) false [::]) k.
  { move=> k. rewrite (crun_basics _ _ _ _ _) /=.
    - by rewrite Hp Hd Hrte /x_exit_j (layout_add _ _ _ _ Hfd).
    - move=> j Hj. rewrite Hp -(layout_add _ _ _ _ Hfd).
      exact: (jcode_tail jmpi_ret pro xret fb_dat fb_cond fb_tgt Hfd ck_export Hj).
    - move=> j Hj. rewrite Hp -(layout_add _ _ _ _ Hfd) => E.
      have R1 : (size body + j <= size body + ftl tail fd)%nat.
      { rewrite ftl_fd leq_add2l. by apply: ltnW; apply: (leq_trans Hj). }
      have R2 : (size body + size tail <= size body + ftl tail fd)%nat.
      { by rewrite ftl_fd leq_add2l. }
      have [_ Ej] := layout_inj Hfd Hfd R1 R2 E. move/eqP: Ej. rewrite eqn_add2l => /eqP Ej.
      by rewrite Ej ltnn in Hj.
    - exact: Hmte. }
  exists (size pro + (j1 + (size tail + 0))).
  by rewrite Hpro Hkte Htl Machine.crun_eq /= Z.eqb_refl.
Qed.

Theorem ra_arrival t n js' :
  goodj t = true ->
  ra_run (endpc fn fd) (jentry fn fd (m0_of pro t)) [::] ->
  asmsem_body_n p (endpc fn fd) n (jentry fn fd (m0_of pro t)) = ok (inr js') ->
  exists N, Machine.crun c1 B cap xe t N =
    Some (Some (Machine.mkState xe (apply_basics tail (asm_m js')) false [::])).
Proof.
  move=> Hg Hra Hrun. have [N HN] := ra_arrival_jc Hg Hra Hrun.
  exists N. by rewrite (crun_c1_jc _ (inv_good Hg)).
Qed.

Section EXPORT.

Variable S : forall t, goodj t = true -> exists n, Machine.crun c1 B cap xe t n <> None.

Definition fexport : Machine.export asmmem :=
  fx fn fd R pre pub xleak xlen xok (Machine.arrival c1 B cap xe goodj S).

(* Exit correctness, Exit in the paper, holds by definition of [fexport]'s
   exit state. *)
Theorem fexport_tseq : Machine.tseq eq fcode B cap fexport.
Proof.
  apply: (Machine.tseq_arrival eq fcode B cap fexport goodj S); [by [] | | by []].
  move=> t /= Hpc Hm Hr Hp. by rewrite /good Hpc Z.eqb_refl Hm Hr Hp.
Qed.

Lemma fexport_proper : Machine.x_proper eq fexport.
Proof. move=> t1 t2 /seqv_eq <-. by repeat split. Qed.

(* Under return-address integrity, [fexport]'s exit state is Jasmin's
   final state after its printed tail, for every [S]. This result is the
   second layer of the proof in the proof outline in Appendix A of the
   paper. *)
Theorem fexport_post t n js' :
  goodj t = true ->
  ra_run (endpc fn fd) (jentry fn fd (m0_of pro t)) [::] ->
  asmsem_body_n p (endpc fn fd) n (jentry fn fd (m0_of pro t)) = ok (inr js') ->
  Machine.x_post fexport t = Machine.mkState xe (apply_basics tail (asm_m js')) false [::].
Proof.
  move=> Hg Hra Hrun. have [N HN] := ra_arrival Hg Hra Hrun.
  exact: (Machine.arrival_crun c1 B cap xe goodj S t N _ Hg HN).
Qed.

Section WORLD.

Variable C : addr -> option instr.

(* For any settling proof [S], [check_sound] and JasminEmbed.v's embedding
   discharge every hypothesis of [Machine.exec_real_ideal] except
   [fexport]'s SCT on its own, [H_sct]. They discharge structure, exit
   correctness, [x_proper] and [code_wf]. *)
Theorem jasmin_real_ideal_S (H_sct : Machine.sct_isolated fcode B cap fexport) :
  forall D s, Machine.exec_real C fcode B cap s D =
              Machine.exec_ideal C fcode B cap [:: fexport] (Datatypes.length D) s D.
Proof.
  apply: (Machine.exec_real_ideal eq C fcode B cap [:: fexport]);
    [exact: code_wf_eq | exact: code_wf_eq |].
  move=> x [<- | []]. split; first exact: fexport_proper.
  apply: Machine.implements_of_parts => //.
  - exact: (proj1 (check_sound pre pub xleak xlen xok _)).
  - exact: fexport_tseq.
Qed.

Corollary jasmin_sct_transfer_S (H_sct : Machine.sct_isolated fcode B cap fexport)
    (low : mstate -> mstate -> Prop) :
  (forall s1 s2 D, low s1 s2 ->
     Machine.exec_ideal C fcode B cap [:: fexport] (Datatypes.length D) s1 D =
     Machine.exec_ideal C fcode B cap [:: fexport] (Datatypes.length D) s2 D) ->
  forall s1 s2 D, low s1 s2 ->
    Machine.exec_real C fcode B cap s1 D = Machine.exec_real C fcode B cap s2 D.
Proof.
  apply: (Machine.sct_transfer eq C fcode B cap [:: fexport] low);
    [exact: code_wf_eq | exact: code_wf_eq |].
  move=> x [<- | []]. split; first exact: fexport_proper.
  split; first exact: (proj1 (check_sound pre pub xleak xlen xok _)).
  split; [exact: H_sct | exact: fexport_tseq].
Qed.

Corollary jasmin_boxed_reach s s1 d s2 o :
  Machine.Inv B s -> Machine.reach C fcode B cap s s1 ->
  Machine.step (Machine.link C fcode B) B cap s1 d = Some (s2, o) ->
  Machine.boxed B [:: fexport] s1 s2 = Machine.boxed_any B [:: fexport] s1 s2.
Proof.
  apply: Machine.boxed_reach.
  exact: (proj2 (check_sound pre pub xleak xlen xok (fun t => t))).
Qed.

End WORLD.

End EXPORT.

(* Theorem 5 of the paper. Suppose [check_export] accepts [fn], Jasmin's
   run of its body terminates from every good entry by [jterm], and
   [fexport] is SCT on its own by [H_sct]. Then [exec_real] equals
   [exec_ideal] for every context. [H_sct] remains a hypothesis, as in
   Section 6.3 of the paper. This theorem does not need return-address
   integrity. Exit correctness needs only a settling committed path, which
   both cases of JasminEmbed.body_path give. PostLink.v and EndToEnd.v
   need return-address integrity, for the data of an exit state. *)
Theorem jasmin_real_ideal (Ht : jterm)
    (H_sct : Machine.sct_isolated fcode B cap (fexport (fsettles Ht))) :
  forall C D s, Machine.exec_real C fcode B cap s D =
                Machine.exec_ideal C fcode B cap [:: fexport (fsettles Ht)] (Datatypes.length D) s D.
Proof. move=> C. exact: jasmin_real_ideal_S. Qed.

(* Corollary 1 of the paper, for such an export. *)
Corollary jasmin_sct_transfer (Ht : jterm)
    (H_sct : Machine.sct_isolated fcode B cap (fexport (fsettles Ht)))
    C (low : mstate -> mstate -> Prop) :
  (forall s1 s2 D, low s1 s2 ->
     Machine.exec_ideal C fcode B cap [:: fexport (fsettles Ht)] (Datatypes.length D) s1 D =
     Machine.exec_ideal C fcode B cap [:: fexport (fsettles Ht)] (Datatypes.length D) s2 D) ->
  forall s1 s2 D, low s1 s2 ->
    Machine.exec_real C fcode B cap s1 D = Machine.exec_real C fcode B cap s2 D.
Proof. exact: jasmin_sct_transfer_S. Qed.

End PATH.

Lemma fcode_fence a : fcode a = Some Machine.Ifence -> fence_slot a.
Proof.
  rewrite /fcode. case: fence_slot => //. rewrite /jcode.
  case: region => [[[f fdf] k]|] //. rewrite /code_at.
  case: ifP => _; first by case: onth.
  case: ifP => _.
  - case: onth => [ai|] //=. rewrite /tr.
    case: (asmi_i ai) => > //=; try (by case: static_tgt); try (by case: find_label);
      by case: ifP.
  - case: asm_fd_export => //. case: ifP => _; first by case: onth.
    by case: ifP.
Qed.

Lemma fence_slot_before a :
  B a -> fence_slot a ->
  exists f fdf i ai,
    [/\ f \in R, get_fundef funs f = Some fdf, a = lay f i &
        onth (asm_fd_body fdf) i = Some ai] /\
    is_fence_at (asmi_i ai) /\ before_fence (take i (asm_fd_body fdf)).
Proof.
  move=> /B_inv [f [fdf [b [Hf [Hb [Hab Hr]]]]]]. rewrite /fence_slot Hr.
  case/andP => Hk. case Ho: onth => [ai|] // Hfe.
  have [Hg [_ Hl]] := find_fun_layout Hb.
  exists f, fdf, (Z.to_nat (a - b) - hdr pro fdf), ai. split; last split => //.
  - split => //. rewrite Hl subnKC // Z2Nat.id; lia.
  - exact: (boundary_check.check_export_before_fence Hck Hf Hg Ho Hfe).
Qed.

Corollary fcode_fence_before a :
  B a -> fcode a = Some Machine.Ifence ->
  exists f fdf i ai,
    [/\ f \in R, get_fundef funs f = Some fdf, a = lay f i &
        onth (asm_fd_body fdf) i = Some ai] /\
    is_fence_at (asmi_i ai) /\ before_fence (take i (asm_fd_body fdf)).
Proof. move=> HB /fcode_fence. exact: fence_slot_before. Qed.

End SOUND.

End CHECK.

(* Outside section CHECK, each of these names stands for its definition
   in Jasmin's boundary_check.v. *)
Notation fence_desc_ok := boundary_check.fence_desc_ok.
Notation is_fence_at := boundary_check.is_fence_at.
Notation call_fun := boundary_check.call_fun.
Notation callees := boundary_check.callees.
Notation grow := boundary_check.grow.
Notation reach := boundary_check.reach.
Notation hstep := boundary_check.hstep.
Notation heights := boundary_check.heights.
Notation hof := boundary_check.hof.
Notation local_ok := boundary_check.local_ok.
Notation ret_site_ok := boundary_check.ret_site_ok.
Notation callee_ok := boundary_check.callee_ok.
Notation check_instr := boundary_check.check_instr.
Notation check_body := boundary_check.check_body.
Notation check_fun := boundary_check.check_fun.
Notation labels_okb := boundary_check.labels_okb.
Notation last_fence := boundary_check.last_fence.
Notation check_export := boundary_check.check_export.
