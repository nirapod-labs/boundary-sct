(* Return-address integrity of a compiled export, EndToEnd.v's hypothesis
   [Hra], proved from the compiler, for Section 5.2 of the paper.

   Jasmin's [it_compile_prog_to_asm_ra], in compiler/it_compiler_proof.v,
   states that from every assembly entry related by [full_pre] to a
   returning source run, the export's run satisfies [asm_ra_run], from
   arch/asm_ra.v, until the end of its body. Every return reads the word
   that its call wrote. Its proof replays Jasmin's linearization proof on
   a ghost semantics that carries a stack of return words, in
   lang/linear_ra.v and [linear_exportcall_ra] of
   compiler/it_linearization_proof.v. This shows that a callee's body
   never writes its return-address slot, whether that slot is a register
   or the bottom of its frame. Stack zeroization, register clearing and
   tunneling keep this discipline, by compiler/ra_passes.v, and assembly
   generation maps each linear step to a stretch of the assembly run with
   equal pushes and pops, by [iasm_gen_exportcall_ra] in
   arch/asm_gen_proof.v.

   [asm_ra_run] counts every JMPI as a return, and [Checker.ra_run] only
   those that [jmpi_ret] accepts. Section BRIDGE closes this gap for an
   export that passes the checker, in [ra_run_of_asm], and section HRA
   combines the two results into [compiled_Hra]. *)

From mathcomp Require Import ssreflect ssrfun ssrbool ssrnat eqtype seq.
From Stdlib Require Import ZArith.
From ITree Require Import ITree ITreeFacts.
From Jasmin Require Import utils oseq word var memory_model low_memory label arch_decl
  arch_extra arch_sem values sem_params_of_arch_extra compiler.
From Jasmin Require Import asm_ra.
From Jasmin Require boundary_check arch_params arch_params_proof.
From BoundarySCT Require Boundary Machine JasminEmbed Checker PostLink.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(* A JMPI that [jmpi_ret] rejects is a return for [asm_ra_run] but not for
   [Checker.ra_run]. In every function of [reach fn], the checker rejects
   such a JMPI, and each run stays in these functions, by [in_R]. A jump
   stays in its function, and a call goes to a function of the list. A
   return goes to the function of the word that it pops, which a call in
   one of these functions pushed, by [words_in_R] with
   [label.decode_encode_label]. *)

Section BRIDGE.

Context {syscall_state : Type} {sc_sem : syscall.syscall_sem syscall_state}
  `{asm_d : asm} {call_conv : calling_convention} {asm_scsem : asm_syscall_sem}
  {vregs : veneer_regs_info} {avs : asm_veneer_sem}.

Variables (p : asm_prog) (jmpi_ret : asm_arg -> bool) (is_fence : asm_i_r -> bool)
  (before_fence : asm_code -> bool) (allow_poppc : bool) (fn : funname) (fd : asm_fundef)
  (cap : nat).
Hypothesis Hfd : get_fundef (asm_funcs p) fn = Some fd.
Hypothesis Hck :
  boundary_check.check_export p jmpi_ret is_fence before_fence allow_poppc fn cap = true.

Local Notation R := (boundary_check.reach p fn).
Local Notation labels := (label_in_asm_prog p).

Definition in_R (js : asm_state) : Prop :=
  asm_f js \in R /\
  exists2 fdf, get_fundef (asm_funcs p) (asm_f js) = Some fdf & asm_c js = asm_fd_body fdf.

Definition words_in_R (sg : seq pointer) : bool :=
  all (fun w => if decode_label labels w is Some (f, _) then f \in R else false) sg.

Lemma small_labels : small_dom labels.
Proof.
  move: Hck; rewrite /boundary_check.check_export Hfd.
  by case/and5P => _ _ _ _ /andP [_ ?].
Qed.

Lemma check_at js ai :
  in_R js -> onth (asm_c js) (asm_ip js) = Some ai ->
  boundary_check.check_instr p jmpi_ret is_fence before_fence allow_poppc R
    (boundary_check.heights p R) fn (asm_f js) (asm_c js) (asm_ip js) (asmi_i ai).
Proof.
  move=> [hR [fdf hget ->]] hai.
  have [fdf' [hget' [_ hall]]] :=
    Checker.check_fun_at Hfd Hck hR.
  move: hget'; rewrite hget => -[?]; subst fdf'.
  exact: hall hai.
Qed.

Lemma eval_JMP_in_R lbl js js1 :
  lbl.1 \in R -> eval_JMP p lbl js = ok js1 -> in_R js1.
Proof.
  case: lbl => g l /= hg; rewrite /eval_JMP.
  case hget: get_fundef => [fdg | //]; t_xrbindP => i _ <- /=.
  by split => //; exists fdg.
Qed.

Lemma ret_jump js js1 ai w sg1 :
  in_R js -> words_in_R (w :: sg1) ->
  (asmi_i ai = POPPC /\ asm_ret_word POPPC js = Some w \/
   exists d, asmi_i ai = JMPI d /\ asm_ret_word (JMPI d) js = Some w) ->
  eval_instr p (asmi_i ai) js = ok js1 -> in_R js1.
Proof.
  move=> _ /andP [hw _].
  case hdec: decode_label hw => [[g l] | //] hg.
  case=> [[-> hret] | [d [-> hret]]].
  + move: hret; rewrite /asm_ret_word /=.
    case: eval_POP => // -[s' w'] [?]; subst w' => /=.
    by rewrite hdec => /(eval_JMP_in_R (lbl := (g, l))); apply.
  move: hret; rewrite /asm_ret_word /=.
  case: (eval_asm_arg _ _ _ _ >>= _) => // w' [?]; subst w' => /=.
  by rewrite hdec => /(eval_JMP_in_R (lbl := (g, l))); apply.
Qed.

Lemma step_in_R js sg js1 sg1 :
  in_R js -> words_in_R sg ->
  fetch_and_eval p js = ok js1 -> asm_ra_next p xpredT js sg sg1 ->
  [/\ in_R js1, words_in_R sg1 & Checker.ra_next p jmpi_ret js sg sg1].
Proof.
  move=> hR hsg; rewrite /fetch_and_eval /asm_ra_next /Checker.ra_next.
  case hai: onth => [ai | //] hev.
  have hck := check_at hR hai.
  have [hRf [fdf hget hc]] := hR.
  move: hck hev; rewrite /boundary_check.check_instr.
  case: (asmi_i ai) => [ | k l | d l | [g l] | arg | lbl ct | d [g l] | [g l] | | o args | o | ty a | z a ] /=.
  + by move=> _ [<-] ->; split => //; case: hR.
  + by move=> _ [<-] ->; split => //; case: hR.
  + by move=> _; case: encode_label => // w [<-] ->; split => //; case: hR.
  + move=> /andP [/eqP ? _] hj ->; subst g; split => //.
    exact: (eval_JMP_in_R (lbl := (asm_f js, l)) hRf hj).
  + move=> /andP [hret _] hj [w [hw ?]]; subst sg.
    rewrite hret; split => //; last by exists w.
    + apply: (ret_jump (ai := {| asmi_ii := asmi_ii ai; asmi_i := JMPI arg |}) hR hsg) => //.
      by right; exists arg.
    by move: hsg => /andP [].
  + move=> _; rewrite /eval_Jcc; t_xrbindP => b _.
    by case: b; [t_xrbindP => ? _ <- | move=> [<-]] => ->; split => //; case: hR.
  + move=> /and5P [_ hsite hg _ /andP [_ _]].
    case hra: return_address_from => [ra | //] hj [ra' [[?] ->]]; subst ra'.
    split; last by exists ra.
    + move: hj; case hgetg: get_fundef => [fdg | //]; t_xrbindP => ip _ <-.
      by split => //; exists fdg.
    apply/andP; split => //.
    have hjs : js = {| asm_m := asm_m js; asm_f := asm_f js; asm_c := asm_fd_body fdf;
                       asm_ip := asm_ip js |} by case: (js) hc => /= ???? ->.
    rewrite hc in hsite; rewrite hjs in hra.
    have [l' [hdec _]] := Checker.ret_site_word hsite small_labels hra.
    by rewrite hdec.
  + move=> /and5P [_ hsite hg _ /andP [_ _]].
    case hra: return_address_from => [ra | //].
    t_xrbindP => js' _ hj [ra' [[?] ->]]; subst ra'.
    split; last by exists ra.
    + move: hj; case hgetg: get_fundef => [fdg | //]; t_xrbindP => ip _ <-.
      by split => //; exists fdg.
    apply/andP; split => //.
    have hjs : js = {| asm_m := asm_m js; asm_f := asm_f js; asm_c := asm_fd_body fdf;
                       asm_ip := asm_ip js |} by case: (js) hc => /= ???? ->.
    rewrite hc in hsite; rewrite hjs in hra.
    have [l' [hdec _]] := Checker.ret_site_word hsite small_labels hra.
    by rewrite hdec.
  + move=> _ hj [w [hw ?]]; subst sg; split => //; last by exists w.
    + apply: (ret_jump (ai := {| asmi_ii := asmi_ii ai; asmi_i := POPPC |}) hR hsg) => //.
      by left.
    by move: hsg => /andP [].
  + by move=> _; t_xrbindP => m _ <- ->; split => //; case: hR.
  + by [].
  + by move=> _ [<-] ->; split => //; case: hR.
  by move=> _ [<-] ->; split => //; case: hR.
Qed.

Theorem ra_run_of_asm ep js sg :
  asm_ra_run p xpredT ep js sg -> in_R js -> words_in_R sg ->
  Checker.ra_run p jmpi_ret ep js sg.
Proof.
  elim => {js sg} [js sg hend | js sg js1 sg1 hne hs hn _ ih] hR hsg.
  + exact: Checker.ra_end.
  have [hR1 hsg1 hn'] := step_in_R hR hsg hs hn.
  exact: Checker.ra_step hne hs hn' (ih hR1 hsg1).
Qed.

Lemma in_R_entry m : in_R (JasminEmbed.jentry fn fd m).
Proof. by split; [exact: Checker.fn_in | exists fd]. Qed.

End BRIDGE.

From Jasmin Require Import expr sem_params it_compiler_proof ra_passes.

Section HRA.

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
Hypothesis Hfd : get_fundef (asm_funcs xp) fn = Some fd.

(* Code that stack zeroization and register clearing append has no
   call, no return and no jump out of it. Jasmin proves both facts for
   x86-64, by [x86_sz_cmd_ok] and [x86_cr_cmd_ok] in compiler/ra_x86.v,
   and for ARMv8-A, by [armv8a_sz_cmd_ok] and [armv8a_cr_cmd_ok] in
   compiler/ra_armv8a.v. *)
Hypothesis hsz : sz_cmd_ok (arch_params.ap_szp aparams).
Hypothesis hcr : cr_cmd_ok (arch_params.ap_crp aparams).

Variable jmpi_ret : asm_arg -> bool.
Variables (pro tail : seq ((asmmem -> asmmem) * (asmmem -> seq Boundary.obs))).
Variables (is_fence : asm_i_r -> bool) (before_fence : asm_code -> bool)
  (allow_poppc : bool) (cap : nat).
Hypothesis Hck : Checker.check_export xp jmpi_ret is_fence before_fence allow_poppc fn cap = true.

Variable pre : mstate -> bool.
Hypothesis Hsrc : PostLink.src_link up xp fn fd pro tail pre.

Local Notation good := (JasminEmbed.good xp pro tail fn pre).

Theorem compiled_ra_run t : good t = true ->
  asm_ra_run xp xpredT (JasminEmbed.endpc fn fd)
    (JasminEmbed.jentry fn fd (JasminEmbed.m0_of pro t)) [::].
Proof.
  move=> hg; have [s [s' [hpre hs]]] := Hsrc hg.
  exact: (it_compile_prog_to_asm_ra haparams print_uprogP print_sprogP print_linearP
            ok_xp ok_fn hsz hcr Hfd hpre hs).
Qed.

Theorem compiled_Hra : forall t, good t = true ->
  Checker.ra_run xp jmpi_ret (JasminEmbed.endpc fn fd)
    (JasminEmbed.jentry fn fd (JasminEmbed.m0_of pro t)) [::].
Proof.
  move=> t hg.
  apply: (ra_run_of_asm Hfd Hck (compiled_ra_run hg)) => //.
  exact: in_R_entry.
Qed.

End HRA.
