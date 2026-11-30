	.att_syntax
	.text
	.p2align	5
	.global	g
	.type	g, %function
g:
	movq	%rdi, %rax
	movq	%rdi, %rcx
	xorq	%rsi, %rcx
	xorq	%rcx, %rax
	xorq	%rdi, %rax
	xorl	%ecx, %ecx
	xorl	%edx, %edx
	xorl	%esi, %esi
	xorl	%edi, %edi
	xorl	%r8d, %r8d
	xorl	%r9d, %r9d
	xorl	%r10d, %r10d
	xorl	%r11d, %r11d
	vpxor	%ymm0, %ymm0, %ymm0
	vpxor	%ymm1, %ymm1, %ymm1
	vpxor	%ymm2, %ymm2, %ymm2
	vpxor	%ymm3, %ymm3, %ymm3
	vpxor	%ymm4, %ymm4, %ymm4
	vpxor	%ymm5, %ymm5, %ymm5
	vpxor	%ymm6, %ymm6, %ymm6
	vpxor	%ymm7, %ymm7, %ymm7
	vpxor	%ymm8, %ymm8, %ymm8
	vpxor	%ymm9, %ymm9, %ymm9
	vpxor	%ymm10, %ymm10, %ymm10
	vpxor	%ymm11, %ymm11, %ymm11
	vpxor	%ymm12, %ymm12, %ymm12
	vpxor	%ymm13, %ymm13, %ymm13
	vpxor	%ymm14, %ymm14, %ymm14
	vpxor	%ymm15, %ymm15, %ymm15
	cmpq	%rcx, %rcx
	lfence
	ret
	.size	g, .-g
	.ident	"Jasmin Compiler @VERSION@"
	.section	".note.GNU-stack", "", %progbits
