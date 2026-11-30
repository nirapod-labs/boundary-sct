(* Print Assumptions for the headline theorems of Sections 4 to 6 of the
   paper, one command per theorem. README.md lists each theorem's expected
   axioms, and verification/assumptions.log holds their recorded output.
   AssumptionsMulti.v covers theorems on several exports at once. *)

From Jasmin Require it_compiler_proof x86_boundary_check armv8a_boundary_check.
From BoundarySCT Require Boundary BoundaryRSB Unwinding Machine FenceNeeded DepthNeeded
  DepthNeededLr ClearingNeeded TailCall JasminEmbed Checker PostLink EndToEnd Discharge ZeroWindow
  RaRun ArmFrame InstancesX86 InstancesArm InstanceX86 InstanceX86Clear.

Set Printing Width 100000.

(* Jasmin's compiler theorems that this development uses, from Section 5.2
   of the paper. *)
Print Assumptions Jasmin.it_compiler_proof.it_compile_prog_to_asm_ideal_regsP.
Print Assumptions Jasmin.it_compiler_proof.it_compile_prog_to_asm_zero_windowP.
Print Assumptions Jasmin.it_compiler_proof.it_compile_prog_to_asm_ra.

(* The checker's test on fences, in Jasmin's tree, from Section 5.3 of the
   paper. On ARMv8-A it accepts a body that ends with DSB SY then ISB,
   rejects a final ISB that does not follow DSB SY, and accepts an export
   only if every ISB of its checked functions comes right after DSB SY.
   On x86-64 it asks only for a final LFENCE. *)
Print Assumptions Jasmin.armv8a_boundary_check.armv8a_last_fence_dsb_isb.
Print Assumptions Jasmin.armv8a_boundary_check.armv8a_last_fence_bare_isb.
Print Assumptions Jasmin.armv8a_boundary_check.armv8a_check_export_dsb_isb.
Print Assumptions Jasmin.armv8a_boundary_check.armv8a_check_export_isb_paired.
Print Assumptions Jasmin.armv8a_boundary_check.armv8a_check_export_isb_after_dsb.
Print Assumptions Jasmin.x86_boundary_check.x86_last_fence.

(* Theorem 1, Corollary 1 and Theorem 2 of the paper, for the paper's
   machine in Machine.v and for the simpler machines. *)
Print Assumptions BoundarySCT.Boundary.exec_real_ideal.
Print Assumptions BoundarySCT.Boundary.sct_transfer.
Print Assumptions BoundarySCT.BoundaryRSB.exec_real_ideal.
Print Assumptions BoundarySCT.BoundaryRSB.sct_transfer.
Print Assumptions BoundarySCT.Unwinding.real_sct_of_unwinding.
Print Assumptions BoundarySCT.Machine.exec_real_ideal.
Print Assumptions BoundarySCT.Machine.sct_transfer.
Print Assumptions BoundarySCT.Machine.real_sct_of_unwinding.

(* Each condition is needed, as in Section 4.6 and Table 2 of the
   paper. *)
Print Assumptions BoundarySCT.FenceNeeded.fence_needed.
Print Assumptions BoundarySCT.FenceNeeded.not_implements.
Print Assumptions BoundarySCT.FenceNeeded.empty_rsb_not_sct.
Print Assumptions BoundarySCT.DepthNeeded.depth_needed.
Print Assumptions BoundarySCT.DepthNeeded.underflow_not_sct.
Print Assumptions BoundarySCT.DepthNeededLr.depth_needed_lr.
Print Assumptions BoundarySCT.DepthNeededLr.not_implements.
Print Assumptions BoundarySCT.ClearingNeeded.clearing_needed.
Print Assumptions BoundarySCT.ClearingNeeded.A_box_breaks_RG.
Print Assumptions BoundarySCT.ClearingNeeded.entry_U1_fails.

(* An export entered by a jump, through a pointer and through a linkage
   stub, from Section 4.3 of the paper. *)
Print Assumptions BoundarySCT.TailCall.tail_call.

(* Results on Jasmin's assembly, Section 6.1 and Theorems 4 and 5. *)
Print Assumptions BoundarySCT.JasminEmbed.tseq_jexport.
Print Assumptions BoundarySCT.Checker.check_sound.
Print Assumptions BoundarySCT.Checker.fcode_fence_before.
Print Assumptions BoundarySCT.Checker.jasmin_real_ideal.
Print Assumptions BoundarySCT.PostLink.jasmin_post_link.
Print Assumptions BoundarySCT.Discharge.call_agree_push_inv.
Print Assumptions BoundarySCT.Discharge.call_agree_bl.
Print Assumptions BoundarySCT.ZeroWindow.zero_window_holds.
Print Assumptions BoundarySCT.RaRun.compiled_Hra.

(* End-to-end theorems, Theorem 6 of the paper, for any architecture, for
   ARMv8-A's printed header and tail, and for Jasmin's x86-64 and ARMv8-A
   back ends. *)
Print Assumptions BoundarySCT.EndToEnd.jasmin_robust_sct.
Print Assumptions BoundarySCT.EndToEnd.jasmin_robust_sct_inv.
Print Assumptions BoundarySCT.ArmFrame.arm_robust_sct.
Print Assumptions BoundarySCT.ArmFrame.arm_robust_sct_bl.
Print Assumptions BoundarySCT.ArmFrame.arm_robust_sct_inv.
Print Assumptions BoundarySCT.InstancesX86.x86_robust_sct.
Print Assumptions BoundarySCT.InstancesX86.x86_robust_sct_push.
Print Assumptions BoundarySCT.InstancesArm.armv8a_robust_sct.
Print Assumptions BoundarySCT.InstancesArm.armv8a_robust_sct_bl.
Print Assumptions BoundarySCT.InstancesArm.armv8a_fence_dsb_isb.
Print Assumptions BoundarySCT.InstancesX86.x86_robust_sct_inv.

(* Theorem 6 at a concrete export and context on x86-64. *)
Print Assumptions BoundarySCT.InstanceX86.thm6_instance.
Print Assumptions BoundarySCT.InstanceX86.thm6_instance_rel.
Print Assumptions BoundarySCT.InstanceX86.thm6_instance_related.
Print Assumptions BoundarySCT.InstanceX86.thm6_instance_run.

(* Theorem 6 at an export whose scratch register the context observes. *)
Print Assumptions BoundarySCT.InstanceX86Clear.thm6_clear.
Print Assumptions BoundarySCT.InstanceX86Clear.thm6_clear_rel.
Print Assumptions BoundarySCT.InstanceX86Clear.thm6_clear_related.
Print Assumptions BoundarySCT.InstanceX86Clear.thm6_clear_run.
Print Assumptions BoundarySCT.InstanceX86Clear.thm6_clear_noclear_run.
Print Assumptions BoundarySCT.InstanceX86Clear.thm6_clear_needed.
