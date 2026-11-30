(* Discharge.v's zeroized stack window, proved from the compiler, for
   Section 5.2 of the paper.

   Jasmin's [it_compile_prog_to_asm_zero_windowP], in it_compiler_proof.v,
   states its end-to-end theorem for an export compiled with stack
   zeroization, with one more conjunct. Every byte of the window reads 0
   in the assembly's final memory, [zero_between]. This lemma carries the
   pass's [read_zero] from stack_zeroization_proof.v through the back end,
   in [trans_post_ovm_lin_window] and [it_compiler_back_end_windowP], and
   through assembly generation, in [it_compiler_back_end_to_asm_clearP],
   to the end-to-end theorem [it_compile_prog_to_asm_clearP]. It leaves
   [full_post] and [it_compile_prog_to_asmP] unchanged.

   Below the assembly's entry rsp, rounded down to [asm_fd_align], the
   window spans [asm_fd_stk_max] bytes. Bytes between this aligned rsp
   and rsp itself, at most wsize_size zal - 1 of them, lie outside it.
   This entry rsp is that of Jasmin's semantics, which is the rsp of
   [m0_of t], after the printed header. On ARMv8-A it lies 16 bytes below
   the caller's sp.

   [zero_window_holds] proves [Discharge.zero_window] with these bounds.
   It needs neither -clear-regs nor the checker. Section HZERO then states
   the results of section ZERO of Discharge.v without [Hzero]. *)

From mathcomp Require Import ssreflect ssrfun ssrbool ssrnat eqtype seq fintype finfun ssralg.
From Stdlib Require Import ZArith.
From ITree Require Import ITree ITreeFacts.
From Jasmin Require Import utils word wsize var memory_model low_memory arch_decl arch_sem
  arch_extra sem_params_of_arch_extra compiler.
From Jasmin Require Import expr sem_params xrutt xrutt_facts core_logics relational_logic
  it_compiler_proof.
From Jasmin Require arch_params arch_params_proof.
From BoundarySCT Require Boundary Machine JasminEmbed Checker PostLink Discharge.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section HZERO.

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

(* Discharge.v's bounds [zal] and [zmax], read off the compiled function.
   They equal [lfd_align] and [lfd_stk_max] of its linear function.
   [assemble_fd] in asm_gen.v copies the alignment. For an export,
   [lfd_total_stack] in linear.v is lfd_stk_max + wsize_size lfd_align - 1.
   So [asm_fd_stk_max], which is [asm_fd_total_stack] minus
   wsize_size asm_fd_align - 1, is [lfd_stk_max]. *)
Definition zal : wsize := asm_fd_align fd.
Definition zmax : Z := asm_fd_stk_max fd.

Theorem zero_window_holds : Discharge.zero_window cparams up xp fn fd zal zmax.
Proof.
  move=> hszi s m0 s' m' Hpre Hs Hasm p Hp.
  have [xfd [Hx _ W]] := it_compile_prog_to_asm_zero_windowP haparams print_uprogP
    print_sprogP print_linearP ok_xp ok_fn hszi.
  move: Hx; rewrite Hfd => -[?]; subst xfd.
  have X := xrutt_cong_eutt (W s m0 Hpre) Hs.
  case: (xrutt_inv_Ret_l X) => [[m'' [Ht [_ Hwin]]] | [T [e [k [Hcut _]]]]];
    last by rewrite /nocutoff in Hcut.
  have Ht' : isem_asm xp fn m0 ≈ Ret m'' by apply: euttge_sub_eutt.
  have E : m' = m''.
  { move: Ht'; rewrite Hasm. exact: eqit_inv_Ret. }
  subst m''. exact: Hwin p Hp.
Qed.

Hypothesis hcrs : clear_registers_info cparams fn <> None.

Variable jmpi_ret : asm_arg -> bool.
Variables (pro tail : seq ((asmmem -> asmmem) * (asmmem -> seq Boundary.obs))).
Variable xret : asmmem -> Boundary.addr * asmmem * seq Boundary.obs.
Variables (fb_dat : Boundary.addr -> asmmem -> asmmem)
  (fb_cond : Boundary.addr -> asmmem -> bool)
  (fb_tgt : Boundary.addr -> asmmem -> Boundary.addr).
Variables (is_fence : asm_i_r -> bool) (before_fence : asm_code -> bool)
  (allow_poppc : bool) (cap : nat).
Hypothesis Hck : Checker.check_export xp jmpi_ret is_fence before_fence allow_poppc fn cap = true.

Variables (pre : mstate -> bool) (pub : mstate -> seq Z)
  (xleak : seq Z -> seq Boundary.directive -> seq Boundary.obs)
  (xlen : seq Z -> seq Boundary.directive -> nat)
  (xok : seq Z -> seq Boundary.directive -> bool).

Local Notation fcode :=
  (Checker.fcode xp jmpi_ret pro tail xret fb_dat fb_cond fb_tgt is_fence).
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
Hypothesis hszi : cparams.(stack_zero_info) fn <> None.

Local Notation in_zwin := (Discharge.in_zwin zal zmax).

Theorem zero_window_xpost_proved t : good t = true ->
  forall p, in_zwin (asm_reg (m0_of t) ad_rsp) p ->
    PostLink.mval (Machine.dat (Machine.x_post FX t)) p = 0%Z.
Proof.
  exact: (Discharge.zero_window_xpost haparams print_uprogP print_sprogP print_linearP
            ok_xp ok_fn hcrs Hfd Hck pub xleak xlen xok S Hsrc Hra Htail_mem
            zero_window_holds hszi).
Qed.

Theorem zero_window_agree_proved t1 t2 : good t1 = true -> good t2 = true ->
  asm_reg (m0_of t1) ad_rsp = asm_reg (m0_of t2) ad_rsp ->
  forall p, in_zwin (asm_reg (m0_of t1) ad_rsp) p ->
    PostLink.mval (Machine.dat (Machine.x_post FX t1)) p = 0%Z /\
    PostLink.mval (Machine.dat (Machine.x_post FX t2)) p = 0%Z.
Proof.
  exact: (Discharge.zero_window_agree haparams print_uprogP print_sprogP print_linearP
            ok_xp ok_fn hcrs Hfd Hck pub xleak xlen xok S Hsrc Hra Htail_mem
            zero_window_holds hszi).
Qed.

Corollary zero_window_agree_G_proved (Gin : PostLink.jlabelling) t1 t2 :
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
  exact: (Discharge.zero_window_agree_G haparams print_uprogP print_sprogP print_linearP
            ok_xp ok_fn hcrs Hfd Hck pub xleak xlen xok S Hsrc Hra Htail_mem
            zero_window_holds hszi).
Qed.

End HZERO.
