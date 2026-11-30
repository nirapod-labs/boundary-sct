(* Exit states of compiled exports, from Jasmin's compiler theorem
   [it_compile_prog_to_asm_ideal_regsP] in compiler/it_compiler_proof.v of
   the Jasmin tree, Theorem 3 of the paper. This file supports Section 6.2
   and the proof outline in Appendix A of the paper.

   Section FUEL relates ITree runs, as in the compiler theorem, to runs by
   fuel, as in the box. Section LINK applies the compiler theorem at a
   run's final state, and section EMBED proves [JasminEmbed.post_link]
   from it. Section FRAME gives an exit state's registers in
   [jasmin_post_regs] and proves the data part of U2 in
   [jasmin_box_agrees], which EndToEnd.v completes. Besides the hypotheses
   of the compiler theorem, these results assume [src_link] and
   [src_shape] on the source, frame conditions [Hpro] and [Htail] for the
   printed header and tail, and [stays], which EndToEnd.v discharges. *)

From mathcomp Require Import ssreflect ssrfun ssrbool ssrnat eqtype seq fintype finfun ssralg.
From Stdlib Require Import ZArith.
From ITree Require Import ITree ITreeFacts.
From ITree Require Import Props.Leaf.
From Jasmin Require Import utils word wsize var label memory_model arch_decl arch_sem arch_extra
  sem_params_of_arch_extra it_sems_core_defs compiler.
From Jasmin Require Import expr sem_params it_sems_core xrutt xrutt_facts core_logics relational_logic.
From Jasmin Require Import it_compiler_proof.
From Jasmin Require while clear_registers arch_params.
From BoundarySCT Require Boundary Machine JasminEmbed Unwinding.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(* Jasmin states its compiler theorem for its ITree semantics [iasmsem]
   and its export call [iasmsem_exportcall], whereas the box uses runs by
   fuel, [asmsem_body_n]. A run of a body by fuel that ends in [s'] gives
   [iasmsem ≈ Ret s'], and every leaf of an ITree run is the end of some
   run by fuel. An export call returns the data of that state if and only
   if its function is an export, meets the calling convention and keeps
   the values of callee-saved registers. *)
Section FUEL.

Context {syscall_state : Type} {sc_sem : syscall.syscall_sem syscall_state}
  `{asm_d : asm} {call_conv : calling_convention} {asm_scsem : asm_syscall_sem}
  {vregs : veneer_regs_info} {avs : asm_veneer_sem}
  {E E0 : Type -> Type} {wE : with_Error E E0}.

Variable p : asm_prog.

Lemma Leaf_Ret_eq R (a b : R) : Leaf (E := E) b (Ret a) -> b = a.
Proof. exact: Leaf_Ret_inv. Qed.

Lemma Leaf_iresult T (r : result error T) (a : T) :
  Leaf a (iresult (E := E) r) -> r = ok a.
Proof.
  case: r => [v | e] /= H; first by rewrite (Leaf_Ret_eq H).
  by have [x _] := Leaf_Vis_inv _ _ _ _ _ _ H; case: x.
Qed.

Lemma Leaf_ioget T err (o : option T) (a : T) :
  Leaf a (ioget (E := E) err o) -> o = Some a.
Proof.
  case: o => [v | ] /= H; first by rewrite (Leaf_Ret_eq H).
  by have [x _] := Leaf_Vis_inv _ _ _ _ _ _ H; case: x.
Qed.

Lemma iasmsem_of_fuel endpc n s s' :
  asmsem_body_n p endpc n s = ok (inr s') -> iasmsem (wE := wE) p endpc s ≈ Ret s'.
Proof.
  move=> H. rewrite /iasmsem (while.unfold_iter_n _ n s).
  rewrite (i_asmsem_body_n p endpc n s) H /= bind_ret_l. reflexivity.
Qed.

Definition fuel_inv endpc s i : Prop :=
  forall n r, asmsem_body_n p endpc n i = ok (inr r) ->
    exists m, asmsem_body_n p endpc m s = ok (inr r).

Lemma fuel_of_iasmsem endpc s r :
  Leaf r (iasmsem (wE := wE) p endpc s) -> exists n, asmsem_body_n p endpc n s = ok (inr r).
Proof.
  rewrite /iasmsem => HL.
  apply: (Leaf_iter_inv (iasmsem_body p endpc) s (fuel_inv endpc s)
            (fun r => exists n, asmsem_body_n p endpc n s = ok (inr r)) _ _ r HL);
    last by move=> n r' H; exists n.
  move=> i ir Hi. rewrite (i_asmsem_body p endpc i) => H.
  have {H} Ei := Leaf_iresult H.
  case: ir Ei => [i' | r'] Ei /=.
  - move=> n r' H'. apply: (Hi n.+1). by rewrite asmsem_body_nE Ei.
  - apply: (Hi 0). by rewrite asmsem_body_nE Ei.
Qed.

Lemma exportcall_of_fuel fn fd m n s' :
  get_fundef (asm_funcs p) fn = Some fd -> asm_fd_export fd -> check_call_conv fd ->
  asmsem_body_n p (JasminEmbed.endpc fn fd) n (JasminEmbed.jentry fn fd m) = ok (inr s') ->
  all (fun x => preserved_registerb x m (asm_m s')) callee_saved ->
  iasmsem_exportcall (wE := wE) p fn m ≈ Ret (asm_m s').
Proof.
  move=> Hfd Hexp Hcc Hrun Hcs.
  rewrite /iasmsem_exportcall Hfd /= bind_ret_l Hexp /= bind_ret_l Hcc /= bind_ret_l.
  rewrite (iasmsem_of_fuel Hrun) bind_ret_l Hcs /= bind_ret_l. reflexivity.
Qed.

Lemma fuel_of_exportcall fn m m' :
  Leaf m' (iasmsem_exportcall (wE := wE) p fn m) ->
  exists fd n s',
    [/\ get_fundef (asm_funcs p) fn = Some fd, asm_fd_export fd, check_call_conv fd,
        asmsem_body_n p (JasminEmbed.endpc fn fd) n (JasminEmbed.jentry fn fd m) = ok (inr s'),
        all (fun x => preserved_registerb x m (asm_m s')) callee_saved
      & m' = asm_m s'].
Proof.
  rewrite /iasmsem_exportcall => H.
  have [fd [H1 {}H]] := Leaf_bind_inv _ _ _ H. have Hfd := Leaf_ioget H1.
  have [[] [H2 {}H]] := Leaf_bind_inv _ _ _ H. have Hexp := assertP (Leaf_iresult H2).
  have [[] [H3 {}H]] := Leaf_bind_inv _ _ _ H. have Hcc := assertP (Leaf_iresult H3).
  have [s' [H4 {}H]] := Leaf_bind_inv _ _ _ H. have [n Hrun] := fuel_of_iasmsem H4.
  have [[] [H5 {}H]] := Leaf_bind_inv _ _ _ H. have Hcs := assertP (Leaf_iresult H5).
  have -> := Leaf_Ret_eq H.
  by exists fd, n, s'.
Qed.

Corollary iasmsem_fuel endpc s s' :
  iasmsem (wE := wE) p endpc s ≈ Ret s' <-> exists n, asmsem_body_n p endpc n s = ok (inr s').
Proof.
  split; last by move=> [n H]; exact: iasmsem_of_fuel H.
  move=> H. apply: fuel_of_iasmsem. rewrite H. exact: Leaf_Ret.
Qed.

Corollary exportcall_fuel fn fd m m' :
  get_fundef (asm_funcs p) fn = Some fd ->
  iasmsem_exportcall (wE := wE) p fn m ≈ Ret m' <->
  exists n s',
    [/\ asm_fd_export fd, check_call_conv fd,
        asmsem_body_n p (JasminEmbed.endpc fn fd) n (JasminEmbed.jentry fn fd m) = ok (inr s'),
        all (fun x => preserved_registerb x m (asm_m s')) callee_saved
      & m' = asm_m s'].
Proof.
  move=> Hfd; split.
  - move=> H.
    have HL : Leaf m' (iasmsem_exportcall (wE := wE) p fn m) by rewrite H; apply: Leaf_Ret.
    have [fd' [n [s' [Hfd' Hexp Hcc Hrun Hcs Em]]]] := fuel_of_exportcall HL.
    move: Hfd'; rewrite Hfd => -[?]; subst fd'.
    by exists n, s'.
  - move=> [n [s' [Hexp Hcc Hrun Hcs ->]]]. exact: exportcall_of_fuel Hfd Hexp Hcc Hrun Hcs.
Qed.

Lemma exportcall_cases fn fd m n s' :
  get_fundef (asm_funcs p) fn = Some fd ->
  asmsem_body_n p (JasminEmbed.endpc fn fd) n (JasminEmbed.jentry fn fd m) = ok (inr s') ->
  iasmsem_exportcall (wE := wE) p fn m ≈ Ret (asm_m s') \/
  exists e, iasmsem_exportcall (wE := wE) p fn m ≈ Exception.throw e.
Proof.
  move=> Hfd Hrun.
  case Hexp: (asm_fd_export fd); last first.
  { right; exists ErrSemUndef.
    rewrite /iasmsem_exportcall Hfd /= bind_ret_l Hexp /= bind_throw. reflexivity. }
  case Hcc: (check_call_conv (call_conv := call_conv) fd); last first.
  { right; exists ErrSemUndef.
    rewrite /iasmsem_exportcall Hfd /= bind_ret_l Hexp /= bind_ret_l Hcc /= bind_throw.
    reflexivity. }
  case Hcs: (all (fun x => preserved_registerb x m (asm_m s'))
                (callee_saved (calling_convention := call_conv))); last first.
  { right; exists ErrSemUndef.
    rewrite /iasmsem_exportcall Hfd /= bind_ret_l Hexp /= bind_ret_l Hcc /= bind_ret_l.
    rewrite (iasmsem_of_fuel Hrun) bind_ret_l Hcs /= bind_throw. reflexivity. }
  left. exact: exportcall_of_fuel Hfd Hexp Hcc Hrun Hcs.
Qed.

End FUEL.

Section PRESERVED.

Context {syscall_state : Type} {sc_sem : syscall.syscall_sem syscall_state} `{asm_d : asm}.

Lemma preservedP r (m1 m2 : asmmem) :
  reflect (preserved_register r m1 m2) (preserved_registerb r m1 m2).
Proof. case: r => r /=; exact: eqP. Qed.

Lemma preserved_trans r (m1 m2 m3 : asmmem) :
  preserved_register r m1 m2 -> preserved_register r m2 m3 -> preserved_register r m1 m3.
Proof. case: r => r /=; exact: etrans. Qed.

Lemma preserved_sym r (m1 m2 : asmmem) :
  preserved_register r m1 m2 -> preserved_register r m2 m1.
Proof. case: r => r /=; exact: esym. Qed.

Lemma basics_nil_frame m r : preserved_register r m (JasminEmbed.apply_basics [::] m).
Proof. by case: r. Qed.

End PRESERVED.

Section LINK.

Context
  {reg regx xreg rflag cond asm_op extra_op syscall_state : Type}
  {sc_sem : syscall.syscall_sem syscall_state}
  {asm_e : asm_extra reg regx xreg rflag cond asm_op extra_op}
  {call_conv : calling_convention}
  {asm_scsem : asm_syscall_sem}
  {vregs : veneer_regs_info} {avs : asm_veneer_sem}
  (aparams : arch_params.architecture_params)
  (haparams : arch_params_proof.h_architecture_params aparams)
  (cparams : compiler_params)
  (print_uprogP : forall s p, cparams.(print_uprog) s p = p)
  (print_sprogP : forall s p, cparams.(print_sprog) s p = p)
  (print_linearP : forall s p, cparams.(print_linear) s p = p).

Variables (entries : seq funname) (up : uprog (asmop := _asmop)) (xp : asm_prog).
Variables (fn : funname) (fd : asm_fundef).

Hypothesis ok_xp : compile_prog_to_asm aparams cparams entries up = ok xp.
Hypothesis ok_fn : fn \in entries.
Hypothesis hcrs : clear_registers_info cparams fn <> None.
Hypothesis Hfd : get_fundef (asm_funcs xp) fn = Some fd.

Local Notation xr := (cleared_written aparams cparams entries up fn).

Definition final_facts s m0 s' m' : Prop :=
  [/\ full_post cparams up xp fn fd s m0 s' m',
      ideal_regs aparams xr fd m'
    & all (fun r => preserved_registerb r m0 m') callee_saved].

Definition kept (r : asm_typed_reg) : bool := (r \in callee_saved) || (r \in asm_fd_res fd).
Definition cleared_reg (r : reg_t) : bool :=
  (to_var r \in clear_registers.crp_regs (arch_params.ap_crp aparams)) && ~~ kept (ARReg r).
Definition cleared_xreg (r : xreg_t) : bool :=
  (to_var r \in clear_registers.crp_regs (arch_params.ap_crp aparams)) && ~~ kept (AXReg r).
Definition cleared_regx (r : regx_t) : bool := to_var r \in xr.
Definition cleared_flag (f : rflag_t) (b : bool) : bool :=
  (to_var f, b) \in clear_registers.crp_flags (arch_params.ap_crp aparams).

Lemma ideal_regsE m' : ideal_regs aparams xr fd m' ->
  [/\ forall r, cleared_reg r -> asm_reg m' r = 0%R,
      forall r, cleared_xreg r -> asm_xreg m' r = 0%R,
      forall r, cleared_regx r -> asm_regx m' r = 0%R
    & forall f b, cleared_flag f b -> asm_flag m' f = Def b].
Proof.
  case=> HR HX HRX HF. split.
  - by move=> r /andP [h1 h2]; apply: HR.
  - by move=> r /andP [h1 h2]; apply: HX.
  - exact: HRX.
  - exact: HF.
Qed.

Lemma compiled_export : asm_fd_export fd.
Proof.
  have [xfd [Hx Hexp _]] := it_compile_prog_to_asm_ideal_regsP haparams print_uprogP
    print_sprogP print_linearP ok_xp ok_fn hcrs.
  by move: Hx Hexp; rewrite Hfd => -[<-].
Qed.

(* Jasmin's compiler theorem relates source and target by [xrutt], with
   error events of the source cut off. So it says nothing about the
   target where the source fails. Suppose [full_pre s m0] holds and the
   source terminates from [s] in [s']. Then the body's run from [m0]
   terminates by fuel, its export call returns its data, and
   [final_facts] holds. The compiler theorem gives the target's ITree
   result, and [fuel_of_exportcall] turns it into a run by fuel, as the
   box needs. *)
Theorem compiled_final s m0 s' :
  full_pre up xp fn fd s m0 -> isem_unit up fn s ≈ Ret s' ->
  exists n js',
    [/\ asmsem_body_n xp (JasminEmbed.endpc fn fd) n (JasminEmbed.jentry fn fd m0) = ok (inr js'),
        isem_asm xp fn m0 ≈ Ret (asm_m js')
      & final_facts s m0 s' (asm_m js')].
Proof.
  move=> Hpre Hsrc.
  have [xfd [Hx _ W]] := it_compile_prog_to_asm_ideal_regsP haparams print_uprogP
    print_sprogP print_linearP ok_xp ok_fn hcrs.
  move: Hx; rewrite Hfd => -[?]; subst xfd.
  have X := xrutt_cong_eutt (W s m0 Hpre) Hsrc.
  case: (xrutt_inv_Ret_l X) => [[m' [Ht [Hpost Hregs]]] | [T [e [k [Hcut _]]]]];
    last by rewrite /nocutoff in Hcut.
  have Ht' : isem_asm xp fn m0 ≈ Ret m' by apply: euttge_sub_eutt.
  have HL : Leaf m' (isem_asm xp fn m0) by rewrite Ht'; apply: Leaf_Ret.
  have [fd' [n [js' [Hfd' _ _ Hrun Hcs Em]]]] := fuel_of_exportcall HL.
  move: Hfd'; rewrite Hfd => -[?]; subst fd' m'.
  by exists n, js'.
Qed.

(* From [s], the source run raises no error. Jasmin's source semantics
   has only error events, so this run never reaches an event. Jasmin's
   predicate [safe] in core_logics.v implies it. *)
Definition src_noerr s : Prop :=
  forall T (e : ErrEvent T) k, ~ (isem_unit up fn s ≈ Vis e k).

Theorem compiled_final_safe s m0 n js' :
  full_pre up xp fn fd s m0 -> src_noerr s ->
  asmsem_body_n xp (JasminEmbed.endpc fn fd) n (JasminEmbed.jentry fn fd m0) = ok (inr js') ->
  exists s', isem_unit up fn s ≈ Ret s' /\ final_facts s m0 s' (asm_m js').
Proof.
  move=> Hpre Hne Hrun.
  have [xfd [Hx _ W]] := it_compile_prog_to_asm_ideal_regsP haparams print_uprogP
    print_sprogP print_linearP ok_xp ok_fn hcrs.
  move: Hx; rewrite Hfd => -[?]; subst xfd.
  have X := W s m0 Hpre.
  case: (exportcall_cases (wE := with_Error0) Hfd Hrun) => [HR | [e HT]].
  - have HL : Leaf (asm_m js') (isem_asm xp fn m0) by rewrite /isem_asm HR; apply: Leaf_Ret.
    have [fd' [n' [js'' [Hfd' _ _ Hrun' Hcs Em]]]] := fuel_of_exportcall HL.
    move: Hfd'; rewrite Hfd => -[?]; subst fd'.
    have Ej := JasminEmbed.asmsem_det Hrun' Hrun. subst js''.
    rewrite /isem_asm HR in X.
    case: (xrutt_inv_Ret_r X) => [[s' [Hs [Hpost Hregs]]] | [T [e' [k [_ He]]]]];
      last by case: (Hne T e' k He).
    exists s'. split; first by apply: euttge_sub_eutt.
    by split.
  - rewrite /isem_asm HT /Exception.throw in X.
    case: (xrutt_inv_Vis_r X erefl) => [[U1 [e1 [k1 [He _]]]] | [T [e' [k [_ He]]]]].
    + by case: (Hne U1 e1 k1 He).
    + by case: (Hne T e' k He).
Qed.

Definition jideal (m0 m' : asmmem) : Prop :=
  exists s s', [/\ full_pre up xp fn fd s m0, isem_unit up fn s ≈ Ret s'
                 & final_facts s m0 s' m'].

Section EMBED.

Variable jmpi_ret : asm_arg -> bool.
Variables (pro tail : seq ((asmmem -> asmmem) * (asmmem -> seq Boundary.obs))).
Variable xret : asmmem -> Boundary.addr * asmmem * seq Boundary.obs.
Variable fb_dat : Boundary.addr -> asmmem -> asmmem.
Variable fb_cond : Boundary.addr -> asmmem -> bool.
Variable fb_tgt : Boundary.addr -> asmmem -> Boundary.addr.
Variable pre : Machine.state asmmem -> bool.

Local Notation good := (JasminEmbed.good xp pro tail fn pre).
Local Notation m0_of := (JasminEmbed.m0_of pro).

(* Hypothesis on source runs, Section 6.3 of the paper. *)
Definition src_link : Prop :=
  forall t, good t = true ->
    exists s s', full_pre up xp fn fd s (m0_of t) /\ isem_unit up fn s ≈ Ret s'.

(* A weaker link, in which the source run only raises no error. It
   suffices for [post_link] but not for [jasmin_term], which needs a
   terminating source run. *)
Definition src_link_safe : Prop :=
  forall t, good t = true -> exists s, full_pre up xp fn fd s (m0_of t) /\ src_noerr s.

Theorem jasmin_post_link_safe : src_link_safe -> JasminEmbed.post_link xp pro tail fn fd pre jideal.
Proof.
  move=> Hsafe t n js' Hg Hrun.
  have [s [Hpre Hne]] := Hsafe t Hg.
  have [s' [Hs Hff]] := compiled_final_safe Hpre Hne Hrun.
  by exists s, s'.
Qed.

Hypothesis Hsrc : src_link.

Theorem jasmin_post_link : JasminEmbed.post_link xp pro tail fn fd pre jideal.
Proof.
  move=> t n js' Hg Hrun.
  have [s [s' [Hpre Hs]]] := Hsrc Hg.
  have [n' [js'' [Hrun' _ Hff]]] := compiled_final Hpre Hs.
  have Ej := JasminEmbed.asmsem_det Hrun' Hrun. subst js''.
  by exists s, s'.
Qed.

Lemma jasmin_term t : good t = true ->
  exists n js', asmsem_body_n xp (JasminEmbed.endpc fn fd) n
                  (JasminEmbed.jentry fn fd (m0_of t)) = ok (inr js').
Proof.
  move=> Hg. have [s [s' [Hpre Hs]]] := Hsrc Hg.
  have [n [js' [Hrun _ _]]] := compiled_final Hpre Hs.
  by exists n, js'.
Qed.

Variables (inL : Boundary.addr -> bool) (cap : nat).
Hypothesis Hlab : JasminEmbed.labels_ok xp.
Hypothesis HinL : forall a,
  JasminEmbed.jcode xp jmpi_ret pro tail xret fb_dat fb_cond fb_tgt a <> None -> inL a = true.

Local Notation jcode := (JasminEmbed.jcode xp jmpi_ret pro tail xret fb_dat fb_cond fb_tgt).
Local Notation x_exit := (JasminEmbed.x_exit_j xp pro tail fn fd).
Local Notation crun := (Machine.crun (Machine.isolated jcode inL) inL cap x_exit).

Lemma jasmin_settles t : good t = true -> exists n, crun t n <> None.
Proof. exact: (JasminEmbed.settles_of_term Hfd compiled_export Hlab cap HinL jasmin_term). Qed.

Variable B : Boundary.addr -> bool.
Variable pub : Machine.state asmmem -> seq BinNums.Z.
Variable xleak : seq BinNums.Z -> seq Boundary.directive -> seq Boundary.obs.
Variable xlen : seq BinNums.Z -> seq Boundary.directive -> nat.
Variable xok : seq BinNums.Z -> seq Boundary.directive -> bool.
Variable settles : forall t, good t = true -> exists n, crun t n <> None.

Local Notation X := (JasminEmbed.jexport B pub xleak xlen xok settles).

Corollary jasmin_x_post_ideal t :
  good t = true ->
  (exists N, crun t N = Some None) \/
  exists m', jideal (m0_of t) m' /\
    Machine.dat (Machine.x_post X t) = JasminEmbed.apply_basics tail m'.
Proof.
  move=> Hg. have [n [js' Hrun]] := jasmin_term Hg.
  exact: (JasminEmbed.x_post_ideal Hfd compiled_export Hlab HinL B pub xleak xlen xok
            settles jasmin_post_link Hg Hrun).
Qed.

(* [stays t] states that from [t], the machine never leaves the committed
   path. It can leave only at an internal return that the RSB
   mispredicts. Where it leaves, the exit state is the default state of
   [Machine.arrival]. EndToEnd.v proves [stays] for an export that passes
   the checker, in [EndToEnd.jasmin_stays], with return-address integrity
   from RaRun.v. *)
Definition stays t : Prop := forall N, crun t N <> Some None.

Lemma final_data t : good t = true -> stays t ->
  exists s s' m',
    [/\ full_pre up xp fn fd s (m0_of t), isem_unit up fn s ≈ Ret s',
        final_facts s (m0_of t) s' m'
      & Machine.dat (Machine.x_post X t) = JasminEmbed.apply_basics tail m'].
Proof.
  move=> Hg Hst.
  case: (jasmin_x_post_ideal Hg) => [[N HN] | [m' [[s [s' [Hpre Hs Hff]]] Hd]]].
  - by case: (Hst N).
  - by exists s, s', m'.
Qed.

Section FRAME.

(* [pro_w] and [tail_w] contain the registers that the printed header and
   tail may write. On x86-64, both sets are empty, by
   [basics_nil_frame]. ArmFrame.v proves [Hpro] and [Htail] for
   ARMv8-A. *)
Variables (pro_w tail_w : pred asm_typed_reg).
Hypothesis Hpro : forall m r, ~~ pro_w r ->
  preserved_register r m (JasminEmbed.apply_basics pro m).
Hypothesis Htail : forall m r, ~~ tail_w r ->
  preserved_register r m (JasminEmbed.apply_basics tail m).

Theorem jasmin_post_regs t : good t = true -> stays t ->
  let d := Machine.dat (Machine.x_post X t) in
  [/\ forall r, cleared_reg r -> ~~ tail_w (ARReg r) -> asm_reg d r = 0%R,
      forall r, cleared_xreg r -> ~~ tail_w (AXReg r) -> asm_xreg d r = 0%R,
      forall r, cleared_regx r -> ~~ tail_w (ARegX r) -> asm_regx d r = 0%R,
      forall f b, cleared_flag f b -> ~~ tail_w (ABReg f) -> asm_flag d f = Def b
    & forall r, r \in callee_saved -> ~~ pro_w r -> ~~ tail_w r ->
        preserved_register r (Machine.dat t) d].
Proof.
  move=> Hg Hst /=. have [s [s' [m' [_ _ [_ Hreg Hcs] ->]]]] := final_data Hg Hst.
  have [HR HX HRX HF] := ideal_regsE Hreg.
  split.
  - move=> r hc ht. have /= <- := Htail m' ht. exact: HR.
  - move=> r hc ht. have /= <- := Htail m' ht. exact: HX.
  - move=> r hc ht. have /= <- := Htail m' ht. exact: HRX.
  - move=> f b hc ht. have /= <- := Htail m' ht. exact: HF.
  - move=> r hcs hp ht.
    apply: preserved_trans (Hpro (Machine.dat t) hp) _.
    apply: preserved_trans _ (Htail m' ht).
    exact: (elimT (preservedP _ _ _) (allP Hcs r hcs)).
Qed.

(* Analogue of [Unwinding.cleared_agrees]. *)
Theorem jasmin_cleared_agrees t1 t2 :
  good t1 = true -> good t2 = true -> stays t1 -> stays t2 ->
  let d1 := Machine.dat (Machine.x_post X t1) in
  let d2 := Machine.dat (Machine.x_post X t2) in
  [/\ forall r, cleared_reg r -> ~~ tail_w (ARReg r) ->
        asm_reg d1 r = 0%R /\ asm_reg d2 r = 0%R,
      forall r, cleared_xreg r -> ~~ tail_w (AXReg r) ->
        asm_xreg d1 r = 0%R /\ asm_xreg d2 r = 0%R,
      forall r, cleared_regx r -> ~~ tail_w (ARegX r) ->
        asm_regx d1 r = 0%R /\ asm_regx d2 r = 0%R,
      forall f b, cleared_flag f b -> ~~ tail_w (ABReg f) ->
        asm_flag d1 f = Def b /\ asm_flag d2 f = Def b
    & forall r, r \in callee_saved -> ~~ pro_w r -> ~~ tail_w r ->
        preserved_register r (Machine.dat t1) (Machine.dat t2) ->
        preserved_register r d1 d2].
Proof.
  move=> Hg1 Hg2 Hs1 Hs2 /=.
  have [R1 X1 RX1 F1 K1] := jasmin_post_regs Hg1 Hs1.
  have [R2 X2 RX2 F2 K2] := jasmin_post_regs Hg2 Hs2.
  split.
  - by move=> r h1 h2; split; [exact: R1 | exact: R2].
  - by move=> r h1 h2; split; [exact: X1 | exact: X2].
  - by move=> r h1 h2; split; [exact: RX1 | exact: RX2].
  - by move=> f b h1 h2; split; [exact: F1 | exact: F2].
  - move=> r h1 h2 h3 He.
    apply: preserved_trans (preserved_sym (K1 r h1 h2 h3)) _.
    exact: preserved_trans He (K2 r h1 h2 h3).
Qed.

(* Values as integers, as in Unwinding.v. A word counts as its unsigned
   value, a flag as 0 or 1 or as -1 if undefined, and a memory byte as
   its value or as -1 if its read fails. *)
Definition rval (m : asmmem) (r : asm_typed_reg) : Z :=
  match r with
  | ARReg r => wunsigned (asm_reg m r)
  | ARegX r => wunsigned (asm_regx m r)
  | AXReg r => wunsigned (asm_xreg m r)
  | ABReg f => if asm_flag m f is Def b then Z.b2z b else (-1)%Z
  end.

Definition mval (m : asmmem) (a : pointer) : Z :=
  if read (asm_mem m) Aligned a U8 is Ok w then wunsigned w else (-1)%Z.

Lemma rval_preserved r m1 m2 : preserved_register r m1 m2 -> rval m1 r = rval m2 r.
Proof. by case: r => r /= ->. Qed.

Definition ckind (r : asm_typed_reg) : option Unwinding.output :=
  if (r \in callee_saved) && ~~ pro_w r && ~~ tail_w r then Some Unwinding.Keep
  else if tail_w r then None
  else match r with
  | ARReg r' => if cleared_reg r' then Some Unwinding.Clear else None
  | AXReg r' => if cleared_xreg r' then Some Unwinding.Clear else None
  | ARegX r' => if cleared_regx r' then Some Unwinding.Clear else None
  | ABReg f =>
      if cleared_flag f true then Some (Unwinding.PubOf (fun _ => 1%Z))
      else if cleared_flag f false then Some (Unwinding.PubOf (fun _ => 0%Z))
      else None
  end.

Theorem jasmin_ckind_ok t r o : good t = true -> stays t -> ckind r = Some o ->
  Unwinding.out_ok o (pub t) (rval (Machine.dat t) r)
    (rval (Machine.dat (Machine.x_post X t)) r).
Proof.
  move=> Hg Hst. have [HR HX HRX HF HK] := jasmin_post_regs Hg Hst.
  rewrite /ckind.
  case: ifP => [/andP [/andP [hcs hp] ht] [<-] /= | _].
  - by apply: rval_preserved; apply: preserved_sym; exact: HK.
  case: ifP => // /negbT ht.
  case: r ht => r ht /=.
  - by case: ifP => // hc [<-] /=; rewrite HR // wunsigned0.
  - by case: ifP => // hc [<-] /=; rewrite HRX // wunsigned0.
  - by case: ifP => // hc [<-] /=; rewrite HX // wunsigned0.
  - case: ifP => [hc [<-] | _]; first by rewrite /= (HF r true hc ht).
    by case: ifP => // hc [<-]; rewrite /= (HF r false hc ht).
Qed.

Definition jpost_shape (oreg : asm_typed_reg -> Unwinding.output)
    (omem : seq Z -> pointer -> Unwinding.output) : Prop :=
  forall t, good t = true -> stays t ->
    (forall r, Unwinding.out_ok (oreg r) (pub t) (rval (Machine.dat t) r)
                 (rval (Machine.dat (Machine.x_post X t)) r)) /\
    (forall a, Unwinding.out_ok (omem (pub t) a) (pub t) (mval (Machine.dat t) a)
                 (mval (Machine.dat (Machine.x_post X t)) a)).

(* [src_shape oreg omem] is the hypothesis on declared kinds from Section
   6.3 of the paper. At an exit state, memory and registers that [ckind]
   leaves open, results among them, have the kinds that [oreg] and [omem]
   give: a public result [PubOf], [Secret], or [Keep] for a location that
   a call does not touch. It is a property of the source program, not
   proved here. [full_post] supports it as follows.
   - Results. [full_post] gives [values_uincl] from the source's results,
     [drop n (fvals s')], to the result registers. For a result of full
     register width, this fixes its register to the source value. A
     narrower result leaves its upper bits free. A result register is
     [PubOf f] if its source result is [f] of the public part. Two things
     can establish that. One is noninterference of the source for that
     output, by constant-time checking with that result typed public,
     where the public part reads exactly the public arguments and public
     memory. The other is a declassification whose function is [f].
     Otherwise the result register is [Secret].
   - Memory. [mem_agreement] makes the target's memory equal to the
     source's final memory on the region valid in the source, and the
     same noninterference gives [PubOf] for a public output buffer.
     Outside that region, [zeroized_u], with -stack-zero, gives
     "unchanged or 0" for each byte and each run separately. That is
     neither [Keep] nor [Clear], since two runs may differ. A [Clear] kind
     for stack bytes needs a zeroized region that is the same in every
     run. [full_post] does not state this, and ZeroWindow.v proves it from
     [it_compile_prog_to_asm_zero_windowP]. *)
Definition src_shape (oreg : asm_typed_reg -> Unwinding.output)
    (omem : seq Z -> pointer -> Unwinding.output) : Prop :=
  forall t, good t = true -> stays t ->
    (forall r, ckind r = None ->
       Unwinding.out_ok (oreg r) (pub t) (rval (Machine.dat t) r)
         (rval (Machine.dat (Machine.x_post X t)) r)) /\
    (forall a, Unwinding.out_ok (omem (pub t) a) (pub t) (mval (Machine.dat t) a)
                 (mval (Machine.dat (Machine.x_post X t)) a)).

Theorem jasmin_post_shape oreg omem :
  (forall r o, ckind r = Some o -> oreg r = o) -> src_shape oreg omem ->
  jpost_shape oreg omem.
Proof.
  move=> Hk Hs t Hg Hst. have [HsR HsM] := Hs t Hg Hst. split => // r.
  case E: (ckind r) => [o|]; last exact: HsR.
  rewrite (Hk r o E). exact: jasmin_ckind_ok E.
Qed.

Record jlabelling := JLab { jpubR : asm_typed_reg -> bool; jpubM : pointer -> bool }.

Definition jagree (G : jlabelling) (m1 m2 : asmmem) : Prop :=
  (forall r, jpubR G r -> rval m1 r = rval m2 r) /\
  (forall a, jpubM G a -> mval m1 a = mval m2 a).

Definition jcompat (Gin Gout : jlabelling) (oreg : asm_typed_reg -> Unwinding.output)
    (omem : seq Z -> pointer -> Unwinding.output) : Prop :=
  (forall r, Unwinding.out_compat (oreg r) (jpubR Gin r) (jpubR Gout r)) /\
  (forall p a, Unwinding.out_compat (omem p a) (jpubM Gin a) (jpubM Gout a)).

Lemma out_agree o (pin pout : bool) p v1 v2 w1 w2 :
  Unwinding.out_compat o pin pout -> pout -> (pin -> v1 = v2) ->
  Unwinding.out_ok o p v1 w1 -> Unwinding.out_ok o p v2 w2 -> w1 = w2.
Proof.
  move=> hc hout hin. case: o hc => [||f|] /= hc.
  - by move=> -> ->; rewrite (hin (hc hout)).
  - by move=> -> ->.
  - by move=> -> ->.
  - by case: (hc hout).
Qed.

(* Data part of [Unwinding.box_preserves_RG]. *)
Theorem jasmin_box_agrees Gin Gout oreg omem t1 t2 :
  jpost_shape oreg omem -> jcompat Gin Gout oreg omem ->
  good t1 = true -> good t2 = true -> stays t1 -> stays t2 ->
  pub t1 = pub t2 -> jagree Gin (Machine.dat t1) (Machine.dat t2) ->
  jagree Gout (Machine.dat (Machine.x_post X t1)) (Machine.dat (Machine.x_post X t2)).
Proof.
  move=> Hsh [HcR HcM] Hg1 Hg2 Hs1 Hs2 Hp [HaR HaM].
  have [R1 M1] := Hsh t1 Hg1 Hs1. have [R2 M2] := Hsh t2 Hg2 Hs2.
  rewrite -Hp in R2 M2. split.
  - move=> r hout. exact: (out_agree (HcR r) hout (HaR r) (R1 r) (R2 r)).
  - move=> a hout. exact: (out_agree (HcM _ a) hout (HaM a) (M1 a) (M2 a)).
Qed.

End FRAME.

End EMBED.

End LINK.
