	.file	"wrap.c"
	.text
	.globl	libjade_kyber768_avx2_dec       # -- Begin function libjade_kyber768_avx2_dec
	.p2align	4
	.type	libjade_kyber768_avx2_dec,@function
libjade_kyber768_avx2_dec:              # @libjade_kyber768_avx2_dec
# %bb.0:
	jmp	jade_kem_kyber_kyber768_amd64_avx2_dec@PLT # TAILCALL
.Lfunc_end0:
	.size	libjade_kyber768_avx2_dec, .Lfunc_end0-libjade_kyber768_avx2_dec
                                        # -- End function
	.globl	libjade_kyber768_avx2_enc       # -- Begin function libjade_kyber768_avx2_enc
	.p2align	4
	.type	libjade_kyber768_avx2_enc,@function
libjade_kyber768_avx2_enc:              # @libjade_kyber768_avx2_enc
# %bb.0:
	pushq	%r15
	pushq	%r14
	pushq	%r12
	pushq	%rbx
	subq	$40, %rsp
	movq	%rdx, %rbx
	movq	%rsi, %r14
	movq	%rdi, %r15
	movq	%rsp, %r12
	movl	$32, %esi
	movq	%r12, %rdi
	callq	OQS_randombytes@PLT
	movq	%r15, %rdi
	movq	%r14, %rsi
	movq	%rbx, %rdx
	movq	%r12, %rcx
	callq	jade_kem_kyber_kyber768_amd64_avx2_enc_derand@PLT
	addq	$40, %rsp
	popq	%rbx
	popq	%r12
	popq	%r14
	popq	%r15
	retq
.Lfunc_end1:
	.size	libjade_kyber768_avx2_enc, .Lfunc_end1-libjade_kyber768_avx2_enc
                                        # -- End function
	.ident	"Apple clang version 21.0.0 (clang-2100.4.1.1)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
