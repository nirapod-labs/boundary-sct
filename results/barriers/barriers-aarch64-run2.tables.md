## Per call, ns, all batches

Paired differences per repetition: median [p10..p90] (median as % of the base median); per-round medians [min..max]. `X - cr` is the barrier alone (clearing excluded), `X - crf` the change against `dsb sy; isb`, `X / crf` the median of X - base over that of crf - base.

### ctl f (ctl, jasminc-boundary): 18 rounds, 18018 repetitions

Base (no clearing): 2.98 ns [1.73..3.89].

| copy | X - base, median | [p10..p90] | % of base | per-round medians [min..max] | X - cr | X - crf | X / crf | pairs |
|---|---|---|---|---|---|---|---|---|
| A/A control (no clearing, second copy) | +0.00 | [-0.05..+0.30] | +0.0% | [+0.00..+0.31] | - | - | - | 18018 |
| (0) no barrier (`-clear-regs`) | +0.48 | [+0.25..+1.17] | +16.2% | [+0.25..+1.07] | - | -17.77 | 3% | 18018 |
| (1) `dsb sy; isb` (as built) | +18.74 | [+13.19..+29.46] | +629.4% | [+13.14..+25.39] | +17.77 | - | 100% | 18018 |
| (2) `sb` | +13.13 | [+8.66..+19.45] | +441.1% | [+8.60..+16.77] | +12.08 | -5.60 | 70% | 18018 |
| (3) `dsb nsh; isb` | +18.72 | [+13.11..+29.46] | +629.0% | [+12.54..+25.40] | +17.78 | -0.00 | 100% | 18018 |
| (4) `dsb ish; isb` | +18.73 | [+13.10..+29.46] | +629.0% | [+12.47..+25.39] | +17.79 | -0.00 | 100% | 18018 |
| (5) `isb` | +12.88 | [+7.17..+16.23] | +432.5% | [+6.57..+14.66] | +11.95 | -7.21 | 69% | 18018 |
| (6) `dsb sy` | +3.99 | [+2.97..+6.67] | +134.0% | [+2.85..+5.75] | +3.25 | -14.53 | 21% | 18018 |

### seckey_verify (secp, jasminc-boundary): 18 rounds, 18018 repetitions

Base (no clearing): 32.76 ns [24.96..51.63].

| copy | X - base, median | [p10..p90] | % of base | per-round medians [min..max] | X - cr | X - crf | X / crf | pairs |
|---|---|---|---|---|---|---|---|---|
| A/A control (no clearing, second copy) | +0.00 | [-0.35..+0.43] | +0.0% | [+0.00..+0.00] | - | - | - | 18018 |
| (0) no barrier (`-clear-regs`) | +0.00 | [-0.78..+0.79] | +0.0% | [+0.00..+0.00] | - | -16.28 | 0% | 18018 |
| (1) `dsb sy; isb` (as built) | +16.29 | [+12.46..+30.53] | +49.7% | [+12.51..+26.34] | +16.28 | - | 100% | 18018 |
| (2) `sb` | +7.33 | [+4.73..+11.69] | +22.4% | [+4.78..+10.05] | +7.33 | -9.63 | 45% | 18018 |
| (3) `dsb nsh; isb` | +16.29 | [+12.46..+30.53] | +49.7% | [+12.68..+26.34] | +16.29 | +0.00 | 100% | 18018 |
| (4) `dsb ish; isb` | +16.32 | [+12.46..+30.53] | +49.8% | [+12.93..+26.34] | +16.32 | +0.00 | 100% | 18018 |
| (5) `isb` | +12.45 | [+7.03..+17.22] | +38.0% | [+7.05..+14.84] | +12.43 | -6.74 | 76% | 18018 |
| (6) `dsb sy` | +5.27 | [+3.17..+7.75] | +16.1% | [+3.19..+6.69] | +5.28 | -11.92 | 32% | 18018 |

### seckey_tweak_add (secp, jasminc-boundary): 18 rounds, 18018 repetitions

Base (no clearing): 53.04 ns [36.86..82.85].

| copy | X - base, median | [p10..p90] | % of base | per-round medians [min..max] | X - cr | X - crf | X / crf | pairs |
|---|---|---|---|---|---|---|---|---|
| A/A control (no clearing, second copy) | +0.00 | [-1.04..+1.36] | +0.0% | [-0.15..+0.05] | - | - | - | 18018 |
| (0) no barrier (`-clear-regs`) | +0.00 | [-1.70..+1.75] | +0.0% | [-0.21..+0.02] | - | -18.87 | 0% | 18018 |
| (1) `dsb sy; isb` (as built) | +18.84 | [+13.76..+32.81] | +35.5% | [+14.36..+28.43] | +18.87 | - | 100% | 18018 |
| (2) `sb` | +12.32 | [+5.04..+16.11] | +23.2% | [+6.91..+14.28] | +12.34 | -9.65 | 65% | 18018 |
| (3) `dsb nsh; isb` | +18.84 | [+13.82..+32.81] | +35.5% | [+14.56..+29.89] | +18.87 | +0.00 | 100% | 18018 |
| (4) `dsb ish; isb` | +18.86 | [+13.87..+32.88] | +35.6% | [+14.54..+30.73] | +18.84 | +0.00 | 100% | 18018 |
| (5) `isb` | +13.76 | [+9.05..+21.71] | +25.9% | [+9.41..+19.10] | +13.77 | -6.30 | 73% | 18018 |
| (6) `dsb sy` | +5.88 | [+3.81..+9.57] | +11.1% | [+4.01..+8.67] | +5.95 | -13.38 | 31% | 18018 |

## Per call, ns, performance cores only

Only pairs whose two batches both ended on CPU 6 or above (performance cluster).

### ctl f (ctl, jasminc-boundary)

Base (no clearing): 3.35 ns [1.73..3.89].

| copy | X - base, median | [p10..p90] | % of base | per-round medians [min..max] | X - cr | X - crf | X / crf | pairs |
|---|---|---|---|---|---|---|---|---|
| A/A control (no clearing, second copy) | +0.00 | [-0.01..+0.14] | +0.0% | [+0.00..+0.56] | - | - | - | 11964 |
| (0) no barrier (`-clear-regs`) | +0.43 | [+0.25..+0.56] | +12.8% | [+0.25..+0.56] | - | -22.74 | 2% | 11678 |
| (1) `dsb sy; isb` (as built) | +22.61 | [+13.11..+29.47] | +674.2% | [+13.14..+29.47] | +22.74 | - | 100% | 11022 |
| (2) `sb` | +14.88 | [+8.63..+19.45] | +443.9% | [+8.60..+19.45] | +14.47 | -7.38 | 66% | 10887 |
| (3) `dsb nsh; isb` | +22.53 | [+12.77..+29.46] | +672.1% | [+12.54..+29.47] | +22.11 | -0.00 | 100% | 10822 |
| (4) `dsb ish; isb` | +22.54 | [+12.64..+29.46] | +672.2% | [+12.47..+29.47] | +22.11 | -0.00 | 100% | 11033 |
| (5) `isb` | +13.24 | [+6.97..+16.16] | +395.0% | [+6.57..+16.40] | +12.13 | -9.55 | 59% | 11540 |
| (6) `dsb sy` | +5.42 | [+2.97..+6.67] | +161.8% | [+2.85..+6.67] | +4.68 | -17.43 | 24% | 11930 |

### seckey_verify (secp, jasminc-boundary)

Base (no clearing): 42.95 ns [22.90..56.13].

| copy | X - base, median | [p10..p90] | % of base | per-round medians [min..max] | X - cr | X - crf | X / crf | pairs |
|---|---|---|---|---|---|---|---|---|
| A/A control (no clearing, second copy) | +0.00 | [-0.17..+0.14] | +0.0% | [+0.00..+0.00] | - | - | - | 12697 |
| (0) no barrier (`-clear-regs`) | +0.00 | [-0.35..+0.34] | +0.0% | [+0.00..+0.00] | - | -23.18 | 0% | 12527 |
| (1) `dsb sy; isb` (as built) | +21.27 | [+12.46..+30.53] | +49.5% | [+12.51..+30.58] | +23.18 | - | 100% | 12430 |
| (2) `sb` | +8.09 | [+4.75..+11.65] | +18.8% | [+4.78..+11.69] | +8.20 | -13.56 | 38% | 12387 |
| (3) `dsb nsh; isb` | +21.13 | [+12.46..+30.50] | +49.2% | [+12.68..+30.58] | +21.23 | +0.00 | 99% | 12357 |
| (4) `dsb ish; isb` | +21.13 | [+12.46..+30.52] | +49.2% | [+12.93..+30.58] | +21.16 | +0.00 | 99% | 12418 |
| (5) `isb` | +12.21 | [+7.02..+17.20] | +28.4% | [+7.05..+17.24] | +11.96 | -9.23 | 57% | 12527 |
| (6) `dsb sy` | +5.66 | [+3.17..+7.75] | +13.2% | [+3.19..+7.78] | +5.57 | -15.77 | 27% | 12686 |

### seckey_tweak_add (secp, jasminc-boundary)

Base (no clearing): 63.38 ns [36.84..82.88].

| copy | X - base, median | [p10..p90] | % of base | per-round medians [min..max] | X - cr | X - crf | X / crf | pairs |
|---|---|---|---|---|---|---|---|---|
| A/A control (no clearing, second copy) | +0.01 | [-0.86..+1.10] | +0.0% | [-0.15..+0.52] | - | - | - | 12409 |
| (0) no barrier (`-clear-regs`) | +0.00 | [-1.07..+1.18] | +0.0% | [-0.21..+0.03] | - | -25.03 | 0% | 12247 |
| (1) `dsb sy; isb` (as built) | +24.69 | [+14.25..+32.81] | +39.0% | [+14.36..+33.16] | +25.03 | - | 100% | 12123 |
| (2) `sb` | +11.07 | [+5.16..+16.08] | +17.5% | [+6.91..+16.07] | +11.13 | -12.73 | 45% | 12111 |
| (3) `dsb nsh; isb` | +24.65 | [+14.31..+32.81] | +38.9% | [+14.56..+32.88] | +24.93 | +0.00 | 100% | 12083 |
| (4) `dsb ish; isb` | +24.74 | [+14.32..+32.85] | +39.0% | [+14.54..+33.23] | +24.76 | +0.00 | 100% | 12120 |
| (5) `isb` | +16.49 | [+9.06..+21.71] | +26.0% | [+9.41..+21.68] | +16.40 | -8.41 | 67% | 12259 |
| (6) `dsb sy` | +7.25 | [+3.88..+9.58] | +11.4% | [+4.01..+9.59] | +7.28 | -17.26 | 29% | 12421 |

## Per call, ns, clean processes only

Only rounds whose process for this target was clean: clockprobe right before it had at least 6 of 8 samples on a performance core at 3.5 GHz or more, and at most 10% of its batches ended on an efficiency core. All pairs of those rounds count.

### ctl f (ctl, jasminc-boundary): 4 clean rounds (2, 3, 4, 5)

Base (no clearing): 1.73 ns [1.73..1.81].

| copy | X - base, median | [p10..p90] | % of base | per-round medians [min..max] | X - cr | X - crf | X / crf | pairs |
|---|---|---|---|---|---|---|---|---|
| A/A control (no clearing, second copy) | +0.00 | [-0.02..+0.06] | +0.0% | [+0.00..+0.00] | - | - | - | 4004 |
| (0) no barrier (`-clear-regs`) | +0.25 | [+0.23..+0.36] | +14.4% | [+0.25..+0.25] | - | -12.96 | 2% | 4004 |
| (1) `dsb sy; isb` (as built) | +13.22 | [+12.87..+13.77] | +763.2% | [+13.14..+13.47] | +12.96 | - | 100% | 4004 |
| (2) `sb` | +8.74 | [+7.96..+9.10] | +504.5% | [+8.60..+8.89] | +8.47 | -4.55 | 66% | 4004 |
| (3) `dsb nsh; isb` | +13.19 | [+12.00..+13.67] | +761.3% | [+12.54..+13.47] | +12.92 | -0.04 | 100% | 4004 |
| (4) `dsb ish; isb` | +13.14 | [+11.96..+13.67] | +758.3% | [+12.47..+13.47] | +12.86 | -0.09 | 99% | 4004 |
| (5) `isb` | +7.18 | [+6.46..+7.48] | +414.2% | [+6.57..+7.37] | +6.93 | -6.10 | 54% | 4004 |
| (6) `dsb sy` | +2.97 | [+2.72..+3.10] | +171.3% | [+2.85..+3.05] | +2.72 | -10.29 | 22% | 4004 |

### seckey_verify (secp, jasminc-boundary): 4 clean rounds (1, 3, 4, 5)

Base (no clearing): 24.98 ns [22.87..27.92].

| copy | X - base, median | [p10..p90] | % of base | per-round medians [min..max] | X - cr | X - crf | X / crf | pairs |
|---|---|---|---|---|---|---|---|---|
| A/A control (no clearing, second copy) | +0.00 | [-0.70..+0.67] | +0.0% | [+0.00..+0.00] | - | - | - | 4004 |
| (0) no barrier (`-clear-regs`) | +0.00 | [-1.06..+1.02] | +0.0% | [+0.00..+0.00] | - | -13.73 | 0% | 4004 |
| (1) `dsb sy; isb` (as built) | +13.81 | [+11.57..+15.86] | +55.3% | [+12.51..+15.17] | +13.73 | - | 100% | 4004 |
| (2) `sb` | +5.27 | [+3.15..+7.25] | +21.1% | [+4.78..+5.79] | +5.25 | -8.50 | 38% | 4004 |
| (3) `dsb nsh; isb` | +13.83 | [+11.19..+15.85] | +55.4% | [+12.68..+15.17] | +13.81 | +0.00 | 100% | 4004 |
| (4) `dsb ish; isb` | +13.82 | [+11.63..+15.86] | +55.3% | [+12.93..+15.18] | +13.84 | +0.00 | 100% | 4004 |
| (5) `isb` | +7.79 | [+6.77..+9.45] | +31.2% | [+7.05..+8.56] | +7.80 | -6.02 | 56% | 4004 |
| (6) `dsb sy` | +3.48 | [+3.03..+4.52] | +13.9% | [+3.19..+3.87] | +3.51 | -10.31 | 25% | 4004 |

### seckey_tweak_add (secp, jasminc-boundary): 4 clean rounds (1, 3, 4, 5)

Base (no clearing): 37.45 ns [33.77..50.37].

| copy | X - base, median | [p10..p90] | % of base | per-round medians [min..max] | X - cr | X - crf | X / crf | pairs |
|---|---|---|---|---|---|---|---|---|
| A/A control (no clearing, second copy) | +0.02 | [-1.13..+1.34] | +0.0% | [-0.15..+0.05] | - | - | - | 4004 |
| (0) no barrier (`-clear-regs`) | +0.00 | [-1.53..+2.21] | +0.0% | [-0.21..+0.02] | - | -14.84 | 0% | 4004 |
| (1) `dsb sy; isb` (as built) | +15.03 | [+12.86..+20.50] | +40.1% | [+14.36..+19.37] | +14.84 | - | 100% | 4004 |
| (2) `sb` | +7.36 | [+4.58..+10.26] | +19.7% | [+6.91..+9.36] | +7.26 | -7.91 | 49% | 4004 |
| (3) `dsb nsh; isb` | +15.34 | [+12.64..+20.44] | +41.0% | [+14.56..+19.07] | +15.02 | +0.00 | 102% | 4004 |
| (4) `dsb ish; isb` | +15.29 | [+12.64..+20.50] | +40.8% | [+14.54..+19.14] | +15.25 | +0.00 | 102% | 4004 |
| (5) `isb` | +9.92 | [+7.98..+13.59] | +26.5% | [+9.41..+12.61] | +9.92 | -5.12 | 66% | 4004 |
| (6) `dsb sy` | +4.36 | [+3.05..+6.34] | +11.6% | [+4.01..+5.59] | +4.38 | -10.67 | 29% | 4004 |

## Rounds

Per round: 1-minute load average and power at its start; per process, clockprobe's median GHz over 8 samples and the cores they ended on (E below CPU 6, P from it), and the wait for the clock gate if the run had one; per target: base median (ns), share of all batches that ended on an efficiency core, and medians of A/A - base and crf - base. Flags: SLOW, base median above 1.25 x the median of all rounds' base medians; E, more than 10% of batches on efficiency cores.

| round | order | load | power | probe secp | probe ctl | ctl f: base, E, A/A, crf | seckey_verify: base, E, A/A, crf | seckey_tweak_add: base, E, A/A, crf |
|---|---|---|---|---|---|---|---|---|
| 1 | 0 | 2.92 | Battery Power | 3.62 P | 2.62 P | 2.26, 0.8%, +0.00, +17.28 | 27.88, 0.1%, +0.00, +15.17 | 48.18, 1.1%, +0.05, +19.37 |
| 2 | 1 | 2.93 | Battery Power | 2.87 P | 4.03 P | 1.73, 0.0%, +0.00, +13.19 | 25.66, 0.1%, +0.00, +14.17 | 36.87, 0.4%, +0.02, +14.61 |
| 3 | 2 | 2.77 | Battery Power | 3.98 P | 4.04 P | 1.73, 0.0%, +0.00, +13.15 | 24.60, 0.0%, +0.00, +13.23 | 36.86, 0.0%, -0.15, +14.36 |
| 4 | 3 | 2.57 | Battery Power | 3.91 P | 4.03 P | 1.73, 0.0%, +0.00, +13.14 | 22.96, 0.0%, +0.00, +12.51 | 36.00, 0.0%, +0.04, +14.60 |
| 5 | 4 | 2.85 | Battery Power | 4.00 P | 3.94 P | 1.78, 7.1%, +0.00, +13.47 | 24.96, 1.6%, +0.00, +13.55 | 37.87, 0.1%, +0.00, +14.98 |
| 6 | 5 | 3.18 | Battery Power | 2.80 E | 1.79 P | 3.35, 13.5%, +0.00, +25.39 E | 32.63, 50.7%, +0.00, +16.93 E | 79.01, 41.0%, +0.03, +28.43 SLOW E |
| 7 | 6 | 3.49 | Battery Power | 2.09 P | 2.09 P | 3.39, 39.1%, +0.00, +25.39 E | 48.38, 10.4%, +0.00, +26.33 SLOW E | 71.40, 14.5%, +0.03, +28.25 SLOW E |
| 8 | 7 | 3.73 | Battery Power | 2.09 EP | 1.80 EP | 2.97, 62.8%, +0.29, +16.51 E | 48.37, 17.8%, +0.00, +25.83 SLOW E | 53.42, 61.0%, +0.00, +16.80 E |
| 9 | 8 | 4.15 | Battery Power | 1.80 P | 2.49 E | 3.35, 15.6%, +0.00, +25.38 E | 32.83, 59.0%, +0.00, +16.47 E | 54.25, 57.7%, +0.00, +16.94 E |
| 10 | 0 | 4.38 | Battery Power | 2.35 EP | 2.34 P | 3.35, 23.6%, +0.00, +24.76 E | 38.62, 1.9%, +0.00, +21.02 | 63.38, 2.8%, +0.02, +25.10 |
| 11 | 1 | 4.47 | Battery Power | 1.81 EP | 2.25 EP | 3.35, 24.7%, +0.00, +24.49 E | 48.39, 43.0%, +0.00, +26.33 SLOW E | 71.41, 35.5%, +0.00, +28.23 SLOW E |
| 12 | 2 | 4.75 | Battery Power | 2.07 P | 2.08 P | 3.35, 25.0%, +0.00, +25.39 E | 48.37, 20.3%, +0.00, +26.31 SLOW E | 71.39, 19.1%, +0.00, +28.12 SLOW E |
| 13 | 3 | 5.25 | Battery Power | 2.09 EP | 2.35 EP | 3.35, 34.2%, +0.00, +25.28 E | 48.39, 11.1%, +0.00, +26.34 SLOW E | 68.12, 8.5%, +0.00, +25.66 SLOW |
| 14 | 4 | 5.23 | Battery Power | 2.08 P | 2.36 EP | 3.01, 64.2%, +0.00, +18.82 E | 43.05, 13.3%, +0.00, +23.44 SLOW E | 56.95, 19.1%, +0.00, +22.23 E |
| 15 | 5 | 5.13 | Battery Power | 2.45 E | 2.48 EP | 3.38, 63.9%, +0.00, +18.88 E | 32.76, 73.3%, +0.00, +16.14 E | 53.08, 64.7%, +0.03, +16.63 E |
| 16 | 6 | 5.68 | Battery Power | 2.09 EP | 1.80 P | 3.35, 62.4%, +0.00, +18.91 E | 32.69, 70.7%, +0.00, +16.13 E | 60.54, 68.5%, +0.00, +18.84 E |
| 17 | 7 | 6.67 | Battery Power | 2.04 EP | 2.49 E | 3.38, 60.8%, +0.31, +19.03 E | 32.61, 68.0%, +0.00, +16.11 E | 52.84, 68.8%, +0.00, +16.56 E |
| 18 | 8 | 6.94 | Battery Power | 2.49 E | 2.45 EP | 3.17, 66.3%, +0.00, +18.73 E | 32.92, 62.6%, +0.00, +16.28 E | 52.80, 70.2%, +0.00, +16.56 E |

Flagged: round 6 ctl f (E); round 6 seckey_verify (E); round 6 seckey_tweak_add (SLOW E); round 7 ctl f (E); round 7 seckey_verify (SLOW E); round 7 seckey_tweak_add (SLOW E); round 8 ctl f (E); round 8 seckey_verify (SLOW E); round 8 seckey_tweak_add (E); round 9 ctl f (E); round 9 seckey_verify (E); round 9 seckey_tweak_add (E); round 10 ctl f (E); round 11 ctl f (E); round 11 seckey_verify (SLOW E); round 11 seckey_tweak_add (SLOW E); round 12 ctl f (E); round 12 seckey_verify (SLOW E); round 12 seckey_tweak_add (SLOW E); round 13 ctl f (E); round 13 seckey_verify (SLOW E); round 13 seckey_tweak_add (SLOW); round 14 ctl f (E); round 14 seckey_verify (SLOW E); round 14 seckey_tweak_add (E); round 15 ctl f (E); round 15 seckey_verify (E); round 15 seckey_tweak_add (E); round 16 ctl f (E); round 16 seckey_verify (E); round 16 seckey_tweak_add (E); round 17 ctl f (E); round 17 seckey_verify (E); round 17 seckey_tweak_add (E); round 18 ctl f (E); round 18 seckey_verify (E); round 18 seckey_tweak_add (E).
