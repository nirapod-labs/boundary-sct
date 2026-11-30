(* Print Assumptions for the theorems on several exports at once, for
   Section 6.2 of the paper, from MultiExport.v, InstancesMultiX86.v and
   InstancesMultiArm.v, one command per theorem. README.md lists each
   theorem's expected axioms, and verification/assumptions-multi.log holds
   their recorded output. *)

From Jasmin Require it_compiler_proof.
From BoundarySCT Require MultiExport InstancesMultiX86 InstancesMultiArm.

Set Printing Width 100000.

(* Jasmin's compiler theorem, whose axioms serve as a reference for those
   of each theorem below. *)
Print Assumptions Jasmin.it_compiler_proof.it_compile_prog_to_asm_ideal_regsP.

(* Results that need only Machine.v, on a library region of several
   exports. *)
Print Assumptions BoundarySCT.MultiExport.run_until_region_entry.
Print Assumptions BoundarySCT.MultiExport.sct_isolated_region.
Print Assumptions BoundarySCT.MultiExport.tseq_region.
Print Assumptions BoundarySCT.MultiExport.L_closed_cover.

(* [check_export] on a list of exports, and real equals ideal with every
   listed export boxed. *)
Print Assumptions BoundarySCT.MultiExport.check_sound_multi.
Print Assumptions BoundarySCT.MultiExport.multi_parts.
Print Assumptions BoundarySCT.MultiExport.jasmin_real_ideal_multi_S.
Print Assumptions BoundarySCT.MultiExport.jasmin_real_ideal_multi.
Print Assumptions BoundarySCT.MultiExport.jasmin_boxed_reach_multi.

(* Exit states, U2 and end-to-end theorems, for any architecture. *)
Print Assumptions BoundarySCT.MultiExport.xpost_exit_multi.
Print Assumptions BoundarySCT.MultiExport.unwind_box_RG_multi.
Print Assumptions BoundarySCT.MultiExport.jasmin_robust_sct_multi.
Print Assumptions BoundarySCT.MultiExport.jasmin_robust_sct_multi_inv.

(* Call agreement for a context's calls into boxes, by x86-64 call and by
   ARMv8-A bl. *)
Print Assumptions BoundarySCT.MultiExport.call_agree_multi_push.
Print Assumptions BoundarySCT.MultiExport.call_agree_multi_push_inv.
Print Assumptions BoundarySCT.MultiExport.call_agree_multi_push_RG.
Print Assumptions BoundarySCT.MultiExport.call_agree_multi_bl.

(* End-to-end theorems with ARMv8-A's printed header and tail, for any
   architecture. *)
Print Assumptions BoundarySCT.InstancesMultiArm.arm_robust_sct_multi.
Print Assumptions BoundarySCT.InstancesMultiArm.arm_robust_sct_multi_inv.
Print Assumptions BoundarySCT.InstancesMultiArm.arm_robust_sct_multi_bl.
Print Assumptions BoundarySCT.InstancesMultiArm.arm_robust_sct_multi_inv_bl.

(* Jasmin's ARMv8-A back end. *)
Print Assumptions BoundarySCT.InstancesMultiArm.armv8a_robust_sct_multi.
Print Assumptions BoundarySCT.InstancesMultiArm.armv8a_robust_sct_multi_inv.
Print Assumptions BoundarySCT.InstancesMultiArm.armv8a_robust_sct_multi_bl.
Print Assumptions BoundarySCT.InstancesMultiArm.armv8a_robust_sct_multi_inv_bl.

(* Jasmin's x86-64 back end. *)
Print Assumptions BoundarySCT.InstancesMultiX86.x86_robust_sct_multi.
Print Assumptions BoundarySCT.InstancesMultiX86.x86_robust_sct_multi_inv.
Print Assumptions BoundarySCT.InstancesMultiX86.x86_robust_sct_multi_push.
Print Assumptions BoundarySCT.InstancesMultiX86.x86_robust_sct_multi_push_inv.
