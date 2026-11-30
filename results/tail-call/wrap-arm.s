	.file	"wrap.c"
	.text
	.globl	libjade_kyber768_avx2_dec       // -- Begin function libjade_kyber768_avx2_dec
	.p2align	2
	.type	libjade_kyber768_avx2_dec,@function
libjade_kyber768_avx2_dec:              // @libjade_kyber768_avx2_dec
// %bb.0:
	b	jade_kem_kyber_kyber768_amd64_avx2_dec
.Lfunc_end0:
	.size	libjade_kyber768_avx2_dec, .Lfunc_end0-libjade_kyber768_avx2_dec
                                        // -- End function
	.globl	libjade_kyber768_avx2_enc       // -- Begin function libjade_kyber768_avx2_enc
	.p2align	2
	.type	libjade_kyber768_avx2_enc,@function
libjade_kyber768_avx2_enc:              // @libjade_kyber768_avx2_enc
// %bb.0:
	sub	sp, sp, #80
	str	x21, [sp, #48]                  // 8-byte Folded Spill
	mov	x21, x0
	mov	x0, sp
	stp	x20, x19, [sp, #64]             // 16-byte Folded Spill
	mov	x20, x1
	mov	w1, #32                         // =0x20
	stp	x29, x30, [sp, #32]             // 16-byte Folded Spill
	add	x29, sp, #32
	mov	x19, x2
	bl	OQS_randombytes
	mov	x3, sp
	mov	x0, x21
	mov	x1, x20
	mov	x2, x19
	bl	jade_kem_kyber_kyber768_amd64_avx2_enc_derand
	ldp	x20, x19, [sp, #64]             // 16-byte Folded Reload
	ldr	x21, [sp, #48]                  // 8-byte Folded Reload
	ldp	x29, x30, [sp, #32]             // 16-byte Folded Reload
	add	sp, sp, #80
	ret
.Lfunc_end1:
	.size	libjade_kyber768_avx2_enc, .Lfunc_end1-libjade_kyber768_avx2_enc
                                        // -- End function
	.ident	"Apple clang version 21.0.0 (clang-2100.4.1.1)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
