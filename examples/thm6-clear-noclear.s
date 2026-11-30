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
	ret
	.size	g, .-g
	.ident	"Jasmin Compiler @VERSION@"
	.section	".note.GNU-stack", "", %progbits
