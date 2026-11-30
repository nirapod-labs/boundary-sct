# A wrapper that compiles to a tail call

This record backs one sentence of §8, "For integrators": liboqs's one-line
wrapper for libjade's Kyber-768 decapsulation compiles with Clang at `-O2`
to a tail call. An export is then entered by a jump and not by a call,
which `tail_call` in [`../../rocq/TailCall.v`](../../rocq/TailCall.v)
covers.

[`wrap.c`](wrap.c) is a reduced form of
`src/kem/kyber/libjade_kyber768_avx2/api.c` of liboqs 0.16.0 that compiles
without liboqs's headers. Its decapsulation wrapper is that file's
function character for character, compared on 2026-11-28. Three
prototypes stand in for the two `#include` lines, the encapsulation
wrapper writes 32 for the size constant of its coins, and the key
generation wrapper is left out.
[`results/tail-call/`](../../results/tail-call/) holds the assembly that
Apple clang 21.0.0 gave for it on 2026-11-27, for x86-64 Linux
(`wrap-x86.s`) and for AArch64 Linux (`wrap-arm.s`). In both files the
decapsulation wrapper is one jump to the export, `jmp` with the comment
`TAILCALL` on x86-64 and `b` on AArch64. The encapsulation wrapper keeps
a buffer on its stack and calls the export.

```sh
grep -A2 '^libjade_kyber768_avx2_dec:' ../../results/tail-call/wrap-*.s
```

Both files regenerate byte for byte with that Clang, checked on
2026-11-28:

```sh
clang -O2 -S --target=x86_64-linux-gnu -fno-asynchronous-unwind-tables wrap.c -o wrap-x86.s
clang -O2 -S --target=aarch64-linux-gnu -fno-asynchronous-unwind-tables wrap.c -o wrap-arm.s
```

Without `-fno-asynchronous-unwind-tables` the output differs only by its
`.cfi` directives. Another Clang may print other comments and directives.
