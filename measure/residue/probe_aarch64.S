// probe_call: call a function under a controlled machine state and record
// the state it leaves behind (AArch64, AAPCS64; Mach-O and ELF).
//
//   void probe_call(void *fn, const uint64_t args[8], struct dump *d);
//
// Before the call: the STACK_N bytes below SP, x8-x17, x22-x28 and v0-v31
// are filled with PATTERN; NZCV and FPSR are cleared; x0-x7 come from args.
// Right after the call returns, with no other code in between: x0-x30, SP,
// NZCV, FPSR, v0-v31 (full 128 bits) and the STACK_N bytes below SP are
// copied into *d. The layout of struct dump is in residue.c.
//
// x18 is the platform register on Apple and is neither filled nor relied on.
// x19-x21 hold fn, d and args across the call (callee-saved).

#ifndef STACK_N
#define STACK_N 32768
#endif
#define D_NZCV  256
#define D_FPSR  264
#define D_V     272
#define D_STACK 784

#ifdef __APPLE__
#define SYM(x) _##x
#else
#define SYM(x) x
#endif

	.text
	.p2align 2
	.globl SYM(probe_call)
SYM(probe_call):
	stp	x29, x30, [sp, #-16]!
	mov	x29, sp
	stp	x19, x20, [sp, #-16]!
	stp	x21, x22, [sp, #-16]!
	stp	x23, x24, [sp, #-16]!
	stp	x25, x26, [sp, #-16]!
	stp	x27, x28, [sp, #-16]!
	stp	d8, d9, [sp, #-16]!
	stp	d10, d11, [sp, #-16]!
	stp	d12, d13, [sp, #-16]!
	stp	d14, d15, [sp, #-16]!
	mov	x19, x0
	mov	x20, x2
	mov	x21, x1

	// PATTERN = 0xa5a5a5a5a5a5a5a5
	movz	x9, #0xa5a5
	movk	x9, #0xa5a5, lsl #16
	movk	x9, #0xa5a5, lsl #32
	movk	x9, #0xa5a5, lsl #48

	// fill [sp - STACK_N, sp)
	sub	x11, sp, #(STACK_N >> 12), lsl #12
	mov	x10, #STACK_N
1:	subs	x10, x10, #8
	str	x9, [x11, x10]
	b.ne	1b

	dup	v0.2d, x9
	mov	v1.16b, v0.16b
	mov	v2.16b, v0.16b
	mov	v3.16b, v0.16b
	mov	v4.16b, v0.16b
	mov	v5.16b, v0.16b
	mov	v6.16b, v0.16b
	mov	v7.16b, v0.16b
	mov	v8.16b, v0.16b
	mov	v9.16b, v0.16b
	mov	v10.16b, v0.16b
	mov	v11.16b, v0.16b
	mov	v12.16b, v0.16b
	mov	v13.16b, v0.16b
	mov	v14.16b, v0.16b
	mov	v15.16b, v0.16b
	mov	v16.16b, v0.16b
	mov	v17.16b, v0.16b
	mov	v18.16b, v0.16b
	mov	v19.16b, v0.16b
	mov	v20.16b, v0.16b
	mov	v21.16b, v0.16b
	mov	v22.16b, v0.16b
	mov	v23.16b, v0.16b
	mov	v24.16b, v0.16b
	mov	v25.16b, v0.16b
	mov	v26.16b, v0.16b
	mov	v27.16b, v0.16b
	mov	v28.16b, v0.16b
	mov	v29.16b, v0.16b
	mov	v30.16b, v0.16b
	mov	v31.16b, v0.16b

	mov	x8, x9
	mov	x10, x9
	mov	x11, x9
	mov	x12, x9
	mov	x13, x9
	mov	x14, x9
	mov	x15, x9
	mov	x16, x9
	mov	x17, x9
	mov	x22, x9
	mov	x23, x9
	mov	x24, x9
	mov	x25, x9
	mov	x26, x9
	mov	x27, x9
	mov	x28, x9

	ldp	x0, x1, [x21]
	ldp	x2, x3, [x21, #16]
	ldp	x4, x5, [x21, #32]
	ldp	x6, x7, [x21, #48]
	msr	nzcv, xzr
	msr	fpsr, xzr

	blr	x19

	stp	x0, x1, [x20]
	stp	x2, x3, [x20, #16]
	stp	x4, x5, [x20, #32]
	stp	x6, x7, [x20, #48]
	stp	x8, x9, [x20, #64]
	stp	x10, x11, [x20, #80]
	stp	x12, x13, [x20, #96]
	stp	x14, x15, [x20, #112]
	stp	x16, x17, [x20, #128]
	stp	x18, x19, [x20, #144]
	stp	x20, x21, [x20, #160]
	stp	x22, x23, [x20, #176]
	stp	x24, x25, [x20, #192]
	stp	x26, x27, [x20, #208]
	stp	x28, x29, [x20, #224]
	mov	x9, sp
	stp	x30, x9, [x20, #240]
	mrs	x9, nzcv
	str	x9, [x20, #D_NZCV]
	mrs	x9, fpsr
	str	x9, [x20, #D_FPSR]
	add	x9, x20, #D_V
	st1	{v0.16b, v1.16b, v2.16b, v3.16b}, [x9], #64
	st1	{v4.16b, v5.16b, v6.16b, v7.16b}, [x9], #64
	st1	{v8.16b, v9.16b, v10.16b, v11.16b}, [x9], #64
	st1	{v12.16b, v13.16b, v14.16b, v15.16b}, [x9], #64
	st1	{v16.16b, v17.16b, v18.16b, v19.16b}, [x9], #64
	st1	{v20.16b, v21.16b, v22.16b, v23.16b}, [x9], #64
	st1	{v24.16b, v25.16b, v26.16b, v27.16b}, [x9], #64
	st1	{v28.16b, v29.16b, v30.16b, v31.16b}, [x9], #64

	// copy [sp - STACK_N, sp) to d->stack
	sub	x10, sp, #(STACK_N >> 12), lsl #12
	add	x11, x20, #D_STACK
	mov	x12, #STACK_N
2:	ldr	x13, [x10], #8
	str	x13, [x11], #8
	subs	x12, x12, #8
	b.ne	2b

	ldp	d14, d15, [sp], #16
	ldp	d12, d13, [sp], #16
	ldp	d10, d11, [sp], #16
	ldp	d8, d9, [sp], #16
	ldp	x27, x28, [sp], #16
	ldp	x25, x26, [sp], #16
	ldp	x23, x24, [sp], #16
	ldp	x21, x22, [sp], #16
	ldp	x19, x20, [sp], #16
	ldp	x29, x30, [sp], #16
	ret

// Harness controls. Both read 8 secret bytes from [x0] and return 0.
// ctl_leak leaves them in x9, in the upper half of v5 and at sp-64
// (inside the 128-byte red zone); ctl_clean leaves nothing.
	.p2align 2
	.globl SYM(ctl_leak)
SYM(ctl_leak):
	ldr	x9, [x0]
	str	x9, [sp, #-64]
	mov	v5.d[1], x9
	mov	x0, #0
	ret

	.p2align 2
	.globl SYM(ctl_clean)
SYM(ctl_clean):
	ldr	x9, [x0]
	mov	x9, #0
	mov	x0, #0
	ret
