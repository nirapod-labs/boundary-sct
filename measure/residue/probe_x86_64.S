# probe_call: call a function under a controlled machine state and record
# the state it leaves behind (x86-64, System V, ELF; needs AVX-512F).
#
#   void probe_call(void *fn, const uint64_t args[8], struct dump *d);
#
# Before the call: the STACK_N bytes below RSP, rax, rbx, rbp, r10, r11, r15,
# zmm0-zmm31 and mm0-mm7 are filled with PATTERN; the x87 unit is reset and
# left in x87 mode (EMMS, all tags empty), as the System V ABI requires at a
# call; flags and MXCSR are set to fixed values; rdi, rsi, rdx, rcx, r8, r9
# come from args[0..5]. Right after the call returns, with no other code in
# between: the 16 general registers, the arithmetic flags (LAHF + SETO, so
# nothing is pushed), MXCSR, zmm0-zmm31, the x87/MMX state (FXSAVE image:
# mm0-mm7 and the tag word, which shows whether the callee returned in MMX
# mode without EMMS) and the STACK_N bytes below RSP are copied into *d. The
# layout of struct dump is in residue.c. r12-r14 hold fn, d and args across
# the call (callee-saved). Before probe_call returns it runs EMMS, so its own
# caller gets the x87 unit in x87 mode whatever the callee did.

#ifndef STACK_N
#define STACK_N 32768
#endif
#define D_FLAGS 128
#define D_MXCSR 136
#define D_V     144
#define D_FX    2192	/* 512-byte FXSAVE image, 16-byte aligned */
#define D_STACK 2704

	.text
	.p2align 4
	.globl probe_call
	.type probe_call, @function
probe_call:
	pushq	%rbp
	movq	%rsp, %rbp
	pushq	%rbx
	pushq	%r12
	pushq	%r13
	pushq	%r14
	pushq	%r15
	subq	$8, %rsp		# RSP = 0 mod 16 at the call
	movq	%rdi, %r12
	movq	%rdx, %r13
	movq	%rsi, %r14

	movabsq	$0xa5a5a5a5a5a5a5a5, %rax

	# fill [rsp - STACK_N, rsp)
	leaq	-STACK_N(%rsp), %rdi
	movq	$(STACK_N / 8), %rcx
	cld
	rep stosq

	vpbroadcastq	%rax, %zmm0
	vmovdqa64	%zmm0, %zmm1
	vmovdqa64	%zmm0, %zmm2
	vmovdqa64	%zmm0, %zmm3
	vmovdqa64	%zmm0, %zmm4
	vmovdqa64	%zmm0, %zmm5
	vmovdqa64	%zmm0, %zmm6
	vmovdqa64	%zmm0, %zmm7
	vmovdqa64	%zmm0, %zmm8
	vmovdqa64	%zmm0, %zmm9
	vmovdqa64	%zmm0, %zmm10
	vmovdqa64	%zmm0, %zmm11
	vmovdqa64	%zmm0, %zmm12
	vmovdqa64	%zmm0, %zmm13
	vmovdqa64	%zmm0, %zmm14
	vmovdqa64	%zmm0, %zmm15
	vmovdqa64	%zmm0, %zmm16
	vmovdqa64	%zmm0, %zmm17
	vmovdqa64	%zmm0, %zmm18
	vmovdqa64	%zmm0, %zmm19
	vmovdqa64	%zmm0, %zmm20
	vmovdqa64	%zmm0, %zmm21
	vmovdqa64	%zmm0, %zmm22
	vmovdqa64	%zmm0, %zmm23
	vmovdqa64	%zmm0, %zmm24
	vmovdqa64	%zmm0, %zmm25
	vmovdqa64	%zmm0, %zmm26
	vmovdqa64	%zmm0, %zmm27
	vmovdqa64	%zmm0, %zmm28
	vmovdqa64	%zmm0, %zmm29
	vmovdqa64	%zmm0, %zmm30
	vmovdqa64	%zmm0, %zmm31

	# x87/MMX: reset, fill mm0-mm7, back to x87 mode (the data stays)
	fninit
	movq	%rax, %mm0
	movq	%rax, %mm1
	movq	%rax, %mm2
	movq	%rax, %mm3
	movq	%rax, %mm4
	movq	%rax, %mm5
	movq	%rax, %mm6
	movq	%rax, %mm7
	emms

	# MXCSR = 0x1f80 (default), through the slot made by the subq above
	movl	$0x1f80, (%rsp)
	ldmxcsr	(%rsp)
	movq	%rax, (%rsp)

	movq	%rax, %rbx
	movq	%rax, %rbp
	movq	%rax, %r10
	movq	%rax, %r11
	movq	%rax, %r15
	movq	(%r14), %rdi
	movq	8(%r14), %rsi
	movq	16(%r14), %rdx
	movq	24(%r14), %rcx
	movq	32(%r14), %r8
	movq	40(%r14), %r9
	xorl	%eax, %eax		# fixed flags: ZF=PF=1, others 0
	movabsq	$0xa5a5a5a5a5a5a5a5, %rax

	call	*%r12

	movq	%rax, 0(%r13)
	movq	%rbx, 8(%r13)
	movq	%rcx, 16(%r13)
	movq	%rdx, 24(%r13)
	movq	%rsi, 32(%r13)
	movq	%rdi, 40(%r13)
	movq	%rbp, 48(%r13)
	movq	%rsp, 56(%r13)
	movq	%r8, 64(%r13)
	movq	%r9, 72(%r13)
	movq	%r10, 80(%r13)
	movq	%r11, 88(%r13)
	movq	%r12, 96(%r13)
	movq	%r13, 104(%r13)
	movq	%r14, 112(%r13)
	movq	%r15, 120(%r13)
	lahf
	seto	%al
	movzwl	%ax, %eax
	movq	%rax, D_FLAGS(%r13)
	stmxcsr	D_MXCSR(%r13)
	fxsave64	D_FX(%r13)
	vmovdqu64	%zmm0, D_V+0*64(%r13)
	vmovdqu64	%zmm1, D_V+1*64(%r13)
	vmovdqu64	%zmm2, D_V+2*64(%r13)
	vmovdqu64	%zmm3, D_V+3*64(%r13)
	vmovdqu64	%zmm4, D_V+4*64(%r13)
	vmovdqu64	%zmm5, D_V+5*64(%r13)
	vmovdqu64	%zmm6, D_V+6*64(%r13)
	vmovdqu64	%zmm7, D_V+7*64(%r13)
	vmovdqu64	%zmm8, D_V+8*64(%r13)
	vmovdqu64	%zmm9, D_V+9*64(%r13)
	vmovdqu64	%zmm10, D_V+10*64(%r13)
	vmovdqu64	%zmm11, D_V+11*64(%r13)
	vmovdqu64	%zmm12, D_V+12*64(%r13)
	vmovdqu64	%zmm13, D_V+13*64(%r13)
	vmovdqu64	%zmm14, D_V+14*64(%r13)
	vmovdqu64	%zmm15, D_V+15*64(%r13)
	vmovdqu64	%zmm16, D_V+16*64(%r13)
	vmovdqu64	%zmm17, D_V+17*64(%r13)
	vmovdqu64	%zmm18, D_V+18*64(%r13)
	vmovdqu64	%zmm19, D_V+19*64(%r13)
	vmovdqu64	%zmm20, D_V+20*64(%r13)
	vmovdqu64	%zmm21, D_V+21*64(%r13)
	vmovdqu64	%zmm22, D_V+22*64(%r13)
	vmovdqu64	%zmm23, D_V+23*64(%r13)
	vmovdqu64	%zmm24, D_V+24*64(%r13)
	vmovdqu64	%zmm25, D_V+25*64(%r13)
	vmovdqu64	%zmm26, D_V+26*64(%r13)
	vmovdqu64	%zmm27, D_V+27*64(%r13)
	vmovdqu64	%zmm28, D_V+28*64(%r13)
	vmovdqu64	%zmm29, D_V+29*64(%r13)
	vmovdqu64	%zmm30, D_V+30*64(%r13)
	vmovdqu64	%zmm31, D_V+31*64(%r13)

	# copy [rsp - STACK_N, rsp) to d->stack
	leaq	-STACK_N(%rsp), %rsi
	leaq	D_STACK(%r13), %rdi
	movq	$(STACK_N / 8), %rcx
	cld
	rep movsq

	vzeroupper
	emms
	addq	$8, %rsp
	popq	%r15
	popq	%r14
	popq	%r13
	popq	%r12
	popq	%rbx
	popq	%rbp
	ret
	.size probe_call, .-probe_call

# Harness controls. Both read 8 secret bytes from (%rdi) and return 0.
# ctl_leak leaves them in r10, in all lanes of zmm5, in mm3 (returning in
# MMX mode, without EMMS) and at rsp-64 (inside the 128-byte red zone);
# ctl_clean leaves nothing.
	.p2align 4
	.globl ctl_leak
	.type ctl_leak, @function
ctl_leak:
	movq	(%rdi), %r10
	movq	%r10, -64(%rsp)
	vpbroadcastq	%r10, %zmm5
	movq	%r10, %mm3
	xorl	%eax, %eax
	ret
	.size ctl_leak, .-ctl_leak

	.p2align 4
	.globl ctl_clean
	.type ctl_clean, @function
ctl_clean:
	movq	(%rdi), %r10
	xorl	%r10d, %r10d
	xorl	%eax, %eax
	ret
	.size ctl_clean, .-ctl_clean

	.section .note.GNU-stack,"",@progbits
