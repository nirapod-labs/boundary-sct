# x87 state after an export

This experiment backs §3.3 and the x87 results of §7. libjade's x86-64
code writes MMX registers and never runs `emms`, so exports that write
them return with the x87 unit in MMX mode, against the System V ABI, and a
caller's `1.5L*3.0L` then gives NaN instead of 4.5. [Series
1](../../jasmin/1-clear-regs/) clears these registers at the exit of each
export that writes them and then runs `emms`. Every export then returns in
x87 mode, with no residue and unchanged outputs.

## Running

```sh
LIBJADE=... ./run.sh
```

`run.sh` needs `jasminc-boundary` and `jasminc-old` from
`../compilers.sh`. Part (a) runs on any host, in about 35 seconds on an
Apple M4, and the native tests need x86-64. `MC` sets the assembler of
part (a), and `CPU` a core for `taskset`.

## Method

Part (a) compiles ML-KEM-768 and ML-DSA-65 from libjade's `src/` with the
flags of its shipped assembly, `-arch=x86-64 -system linux -call-conv
linux`. NEW is `jasminc-boundary` and OLD is `jasminc-old`, series 1 up to
patch 0008, before MMX clearing. `base` uses NEW alone, `cr` and `crf` add
`-clear-regs` and `-clear-regs-fence`, and `cr0` and `crf0` use OLD with
these options. [`mmx_epilogue.c`](mmx_epilogue.c) reads the MMX
registers and `emms` of each exit, and [`mmx_writes.c`](mmx_writes.c),
from assembly text alone, the MMX registers that each export and its
callees write. [`mmx_functions.awk`](mmx_functions.awk) finds the
functions of the shipped assembly that write MMX registers.

On x86-64, [`x87_abi.c`](x87_abi.c) prints the abridged tag word and
`1.5L*3.0L` after two exports of the shipped assembly: `00` and 4.5 in x87
mode, `ff` and NaN in MMX mode. On the builds of part (a), part (b) runs
[`x87_abi_mmx.c`](x87_abi_mmx.c) on all eight exports and adds the full
tag word from FNSTENV and mm0 to mm7, part (c) runs the [residue
probe](../residue/), and part (d) compares outputs with `base` through
[`equiv.c`](../equivalence/equiv.c). In parts (b) and (c), `ctl_leak` must
return in MMX mode and `ctl_clean` in x87 mode.

## Records

[`mmx-asm-x86_64.txt`](../../results/x87/mmx-asm-x86_64.txt) holds part
(a) with the sha256 of its ten files, which all assemble. Its last section
holds the ML-KEM-768 `dec` exit sequence that Figure 4 abridges. In `cr`
and `crf`, seven of eight exports clear exactly the MMX registers they
write and end with `emms`. ML-KEM-768 `check_pk`, the eighth, writes none,
and `cr0` clears none. NEW removes no line of OLD and adds only `movq %rX,
%mmN` and `emms`, 20 and 4 lines in ML-KEM-768 and 19 and 3 in ML-DSA-65.
[`mmx-functions.txt`](../../results/x87/mmx-functions.txt) lists 17
functions that write MMX registers, 5 in ML-KEM-768 and 12 in ML-DSA-65.

[`x87-abi-x86_64.txt`](../../results/x87/x87-abi-x86_64.txt) shows tag
`ff` and `-nan` after both exports.
[`native-x86_64-mmx.txt`](../../results/x87/native-x86_64-mmx.txt) opens
with the sha256 of part (a). In part (b), 7 of 8 exports return in MMX
mode in `base` and `cr0`, and none in `cr` and `crf`. Part (c) finds
residue and tag `ff` after all five targets in `base`, and neither in `cr`
and `crf`. Part (d) finds no output difference in 40 comparisons, which
count toward the 112 of §7. Its 8 return-register differences are
ML-DSA-65 `keygen`, which returns no result: `base` leaves a pointer in
`rax`, and clearing builds leave 0.

Compare a rerun with `diff -r ../out/x87 ../../results/x87`. On ARMv8-A
only dates and compile times differ. On x86-64 a rerun also writes `.env`
files, which the native records lack, and one heading and two addresses of
`base` `keygen`, in parts (b) and (d), differ.
