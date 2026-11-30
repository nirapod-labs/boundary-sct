## Per call, ns, clean processes of all runs

Runs: barriers-aarch64, barriers-aarch64-run2, barriers-aarch64-run3, barriers-aarch64-run4. A process (one library, one round) is clean if clockprobe right before it had at least 6 of 8 samples on a performance core at 3.5 GHz or more, and at most 10% of its batches ended on an efficiency core. Paired differences per repetition: median [p10..p90] (median as % of the base median); per-process medians [min..max]; `X - cr` the barrier alone, `X - crf` the change against `dsb sy; isb`, `X / crf` the ratio of medians.

### ctl f (ctl, jasminc-boundary): 40 clean processes

Base (no clearing): 1.76 ns [1.73..1.85].

| copy | X - base, median | [p10..p90] | % of base | per-round medians [min..max] | X - cr | X - crf | X / crf | pairs |
|---|---|---|---|---|---|---|---|---|
| A/A control (no clearing, second copy) | +0.00 | [-0.05..+0.12] | +0.0% | [+0.00..+0.25] | - | - | - | 40040 |
| (0) no barrier (`-clear-regs`) | +0.25 | [+0.18..+0.35] | +14.1% | [+0.25..+0.25] | - | -13.05 | 2% | 40040 |
| (1) `dsb sy; isb` (as built) | +13.31 | [+12.99..+14.05] | +757.3% | [+12.85..+13.49] | +13.05 | - | 100% | 40040 |
| (2) `sb` | +8.78 | [+8.21..+9.30] | +500.0% | [+8.20..+8.90] | +8.53 | -4.53 | 66% | 40040 |
| (3) `dsb nsh; isb` | +13.30 | [+12.48..+14.05] | +757.2% | [+12.46..+13.50] | +13.05 | -0.02 | 100% | 40040 |
| (4) `dsb ish; isb` | +13.30 | [+12.29..+14.05] | +757.2% | [+12.29..+13.50] | +13.05 | -0.04 | 100% | 40040 |
| (5) `isb` | +7.28 | [+6.73..+7.73] | +414.4% | [+6.57..+7.50] | +7.03 | -6.04 | 55% | 40040 |
| (6) `dsb sy` | +3.01 | [+2.89..+3.19] | +171.4% | [+2.85..+3.05] | +2.76 | -10.29 | 23% | 40040 |

Processes: barriers-aarch64-run2 r2, barriers-aarch64-run2 r3, barriers-aarch64-run2 r4, barriers-aarch64-run2 r5, barriers-aarch64-run3 r1, barriers-aarch64-run3 r2, barriers-aarch64-run3 r3, barriers-aarch64-run3 r4, barriers-aarch64-run3 r5, barriers-aarch64-run3 r6, barriers-aarch64-run3 r7, barriers-aarch64-run3 r8, barriers-aarch64-run3 r9, barriers-aarch64-run3 r10, barriers-aarch64-run3 r11, barriers-aarch64-run3 r12, barriers-aarch64-run3 r13, barriers-aarch64-run3 r14, barriers-aarch64-run3 r15, barriers-aarch64-run3 r16, barriers-aarch64-run3 r17, barriers-aarch64-run3 r18, barriers-aarch64-run4 r1, barriers-aarch64-run4 r2, barriers-aarch64-run4 r3, barriers-aarch64-run4 r4, barriers-aarch64-run4 r5, barriers-aarch64-run4 r6, barriers-aarch64-run4 r7, barriers-aarch64-run4 r8, barriers-aarch64-run4 r9, barriers-aarch64-run4 r10, barriers-aarch64-run4 r11, barriers-aarch64-run4 r12, barriers-aarch64-run4 r13, barriers-aarch64-run4 r14, barriers-aarch64-run4 r15, barriers-aarch64-run4 r16, barriers-aarch64-run4 r17, barriers-aarch64-run4 r18.

### seckey_verify (secp, jasminc-boundary): 40 clean processes

Base (no clearing): 25.34 ns [22.88..27.03].

| copy | X - base, median | [p10..p90] | % of base | per-round medians [min..max] | X - cr | X - crf | X / crf | pairs |
|---|---|---|---|---|---|---|---|---|
| A/A control (no clearing, second copy) | +0.00 | [-0.97..+0.94] | +0.0% | [+0.00..+0.00] | - | - | - | 40040 |
| (0) no barrier (`-clear-regs`) | +0.00 | [-1.30..+1.31] | +0.0% | [+0.00..+0.00] | - | -13.62 | 0% | 40040 |
| (1) `dsb sy; isb` (as built) | +13.64 | [+12.00..+15.72] | +53.8% | [+12.47..+15.17] | +13.62 | - | 100% | 40040 |
| (2) `sb` | +5.21 | [+3.51..+7.27] | +20.6% | [+4.76..+5.79] | +5.21 | -8.42 | 38% | 40040 |
| (3) `dsb nsh; isb` | +13.71 | [+11.81..+15.72] | +54.1% | [+12.47..+15.17] | +13.65 | +0.00 | 101% | 40040 |
| (4) `dsb ish; isb` | +13.68 | [+11.98..+15.72] | +54.0% | [+12.47..+15.18] | +13.69 | +0.00 | 100% | 40040 |
| (5) `isb` | +7.69 | [+6.38..+9.54] | +30.3% | [+7.02..+8.56] | +7.69 | -5.95 | 56% | 40040 |
| (6) `dsb sy` | +3.48 | [+2.54..+4.68] | +13.7% | [+3.17..+3.87] | +3.48 | -10.17 | 25% | 40040 |

Processes: barriers-aarch64-run2 r1, barriers-aarch64-run2 r3, barriers-aarch64-run2 r4, barriers-aarch64-run2 r5, barriers-aarch64-run3 r1, barriers-aarch64-run3 r2, barriers-aarch64-run3 r3, barriers-aarch64-run3 r4, barriers-aarch64-run3 r5, barriers-aarch64-run3 r6, barriers-aarch64-run3 r7, barriers-aarch64-run3 r8, barriers-aarch64-run3 r9, barriers-aarch64-run3 r10, barriers-aarch64-run3 r11, barriers-aarch64-run3 r12, barriers-aarch64-run3 r13, barriers-aarch64-run3 r14, barriers-aarch64-run3 r15, barriers-aarch64-run3 r16, barriers-aarch64-run3 r17, barriers-aarch64-run3 r18, barriers-aarch64-run4 r1, barriers-aarch64-run4 r2, barriers-aarch64-run4 r3, barriers-aarch64-run4 r4, barriers-aarch64-run4 r5, barriers-aarch64-run4 r6, barriers-aarch64-run4 r7, barriers-aarch64-run4 r8, barriers-aarch64-run4 r9, barriers-aarch64-run4 r10, barriers-aarch64-run4 r11, barriers-aarch64-run4 r12, barriers-aarch64-run4 r13, barriers-aarch64-run4 r14, barriers-aarch64-run4 r15, barriers-aarch64-run4 r16, barriers-aarch64-run4 r17, barriers-aarch64-run4 r18.

### seckey_tweak_add (secp, jasminc-boundary): 40 clean processes

Base (no clearing): 37.40 ns [34.65..39.72].

| copy | X - base, median | [p10..p90] | % of base | per-round medians [min..max] | X - cr | X - crf | X / crf | pairs |
|---|---|---|---|---|---|---|---|---|
| A/A control (no clearing, second copy) | +0.03 | [-1.32..+1.63] | +0.1% | [-0.15..+0.20] | - | - | - | 40040 |
| (0) no barrier (`-clear-regs`) | +0.00 | [-1.86..+2.18] | +0.0% | [-0.21..+0.24] | - | -14.65 | 0% | 40040 |
| (1) `dsb sy; isb` (as built) | +14.79 | [+12.64..+17.77] | +39.5% | [+14.36..+19.37] | +14.65 | - | 100% | 40040 |
| (2) `sb` | +7.19 | [+4.45..+10.10] | +19.2% | [+4.96..+9.36] | +7.18 | -7.53 | 49% | 40040 |
| (3) `dsb nsh; isb` | +14.80 | [+12.55..+17.96] | +39.6% | [+14.56..+19.07] | +14.79 | +0.00 | 100% | 40040 |
| (4) `dsb ish; isb` | +14.81 | [+12.55..+17.94] | +39.6% | [+14.54..+19.14] | +14.81 | +0.00 | 100% | 40040 |
| (5) `isb` | +9.77 | [+7.85..+12.62] | +26.1% | [+9.41..+12.61] | +9.77 | -4.98 | 66% | 40040 |
| (6) `dsb sy` | +4.28 | [+2.90..+6.08] | +11.4% | [+4.01..+5.59] | +4.28 | -10.44 | 29% | 40040 |

Processes: barriers-aarch64-run2 r1, barriers-aarch64-run2 r3, barriers-aarch64-run2 r4, barriers-aarch64-run2 r5, barriers-aarch64-run3 r1, barriers-aarch64-run3 r2, barriers-aarch64-run3 r3, barriers-aarch64-run3 r4, barriers-aarch64-run3 r5, barriers-aarch64-run3 r6, barriers-aarch64-run3 r7, barriers-aarch64-run3 r8, barriers-aarch64-run3 r9, barriers-aarch64-run3 r10, barriers-aarch64-run3 r11, barriers-aarch64-run3 r12, barriers-aarch64-run3 r13, barriers-aarch64-run3 r14, barriers-aarch64-run3 r15, barriers-aarch64-run3 r16, barriers-aarch64-run3 r17, barriers-aarch64-run3 r18, barriers-aarch64-run4 r1, barriers-aarch64-run4 r2, barriers-aarch64-run4 r3, barriers-aarch64-run4 r4, barriers-aarch64-run4 r5, barriers-aarch64-run4 r6, barriers-aarch64-run4 r7, barriers-aarch64-run4 r8, barriers-aarch64-run4 r9, barriers-aarch64-run4 r10, barriers-aarch64-run4 r11, barriers-aarch64-run4 r12, barriers-aarch64-run4 r13, barriers-aarch64-run4 r14, barriers-aarch64-run4 r15, barriers-aarch64-run4 r16, barriers-aarch64-run4 r17, barriers-aarch64-run4 r18.
