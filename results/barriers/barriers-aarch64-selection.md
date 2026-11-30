# Barrier runs on the M4: process selection

Keep rule: at least 6 of 8 probe samples on a performance core (CPU 6 or above) at 3.5 GHz or more, and at most 10% of batches on an efficiency core.

## Processes

One line per process (run, library, round). probe: median GHz of the 8 samples before the process, the number of them on a performance core at the gate clock or more, and the cores they ended on. E: largest share, over the targets of the process, of batches that ended on an efficiency core. crf: median of `dsb sy; isb` - base per target, in ns. Reason, for a dropped process: clock (probe below 6 of 8), E (share above the limit), or no data.

| run | lib | round | probe GHz | good of 8 | cores | E | kept | reason | crf ctl f | crf seckey_verify | crf seckey_tweak_add |
|---|---|---|---|---|---|---|---|---|---|---|---|
| barriers-aarch64 | ctl | 1 | - | - | - | - | no | no data | +22.54 |  |  |
| barriers-aarch64 | ctl | 2 | - | - | - | - | no | no data | +20.34 |  |  |
| barriers-aarch64 | ctl | 3 | - | - | - | - | no | no data | +20.26 |  |  |
| barriers-aarch64 | ctl | 4 | - | - | - | - | no | no data | +22.60 |  |  |
| barriers-aarch64 | ctl | 5 | - | - | - | - | no | no data | +20.33 |  |  |
| barriers-aarch64 | ctl | 6 | - | - | - | - | no | no data | +20.26 |  |  |
| barriers-aarch64 | ctl | 7 | - | - | - | - | no | no data | +20.26 |  |  |
| barriers-aarch64 | ctl | 8 | - | - | - | - | no | no data | +22.54 |  |  |
| barriers-aarch64 | ctl | 9 | - | - | - | - | no | no data | +17.12 |  |  |
| barriers-aarch64 | ctl | 10 | - | - | - | - | no | no data | +22.58 |  |  |
| barriers-aarch64 | ctl | 11 | - | - | - | - | no | no data | +22.54 |  |  |
| barriers-aarch64 | ctl | 12 | - | - | - | - | no | no data | +22.80 |  |  |
| barriers-aarch64 | ctl | 13 | - | - | - | - | no | no data | +18.55 |  |  |
| barriers-aarch64 | ctl | 14 | - | - | - | - | no | no data | +20.33 |  |  |
| barriers-aarch64 | ctl | 15 | - | - | - | - | no | no data | +20.26 |  |  |
| barriers-aarch64 | ctl | 16 | - | - | - | - | no | no data | +20.32 |  |  |
| barriers-aarch64 | ctl | 17 | - | - | - | - | no | no data | +18.51 |  |  |
| barriers-aarch64 | ctl | 18 | - | - | - | - | no | no data | +18.49 |  |  |
| barriers-aarch64 | secp | 1 | - | - | - | - | no | no data |  | +21.03 | +25.07 |
| barriers-aarch64 | secp | 2 | - | - | - | - | no | no data |  | +23.36 | +25.09 |
| barriers-aarch64 | secp | 3 | - | - | - | - | no | no data |  | +21.02 | +22.56 |
| barriers-aarch64 | secp | 4 | - | - | - | - | no | no data |  | +22.45 | +25.07 |
| barriers-aarch64 | secp | 5 | - | - | - | - | no | no data |  | +23.39 | +25.11 |
| barriers-aarch64 | secp | 6 | - | - | - | - | no | no data |  | +21.02 | +20.91 |
| barriers-aarch64 | secp | 7 | - | - | - | - | no | no data |  | +21.01 | +22.56 |
| barriers-aarch64 | secp | 8 | - | - | - | - | no | no data |  | +26.32 | +16.60 |
| barriers-aarch64 | secp | 9 | - | - | - | - | no | no data |  | +21.04 | +22.55 |
| barriers-aarch64 | secp | 10 | - | - | - | - | no | no data |  | +19.22 | +25.05 |
| barriers-aarch64 | secp | 11 | - | - | - | - | no | no data |  | +30.46 | +16.56 |
| barriers-aarch64 | secp | 12 | - | - | - | - | no | no data |  | +23.39 | +28.26 |
| barriers-aarch64 | secp | 13 | - | - | - | - | no | no data |  | +21.04 | +25.00 |
| barriers-aarch64 | secp | 14 | - | - | - | - | no | no data |  | +19.16 | +22.56 |
| barriers-aarch64 | secp | 15 | - | - | - | - | no | no data |  | +20.99 | +20.59 |
| barriers-aarch64 | secp | 16 | - | - | - | - | no | no data |  | +17.78 | +20.51 |
| barriers-aarch64 | secp | 17 | - | - | - | - | no | no data |  | +19.21 | +20.56 |
| barriers-aarch64 | secp | 18 | - | - | - | - | no | no data |  | +17.76 | +20.59 |
| barriers-aarch64-run2 | ctl | 1 | 2.62 | 0 | P | 0.8% | no | clock | +17.28 |  |  |
| barriers-aarch64-run2 | ctl | 2 | 4.03 | 8 | P | 0.0% | yes |  | +13.19 |  |  |
| barriers-aarch64-run2 | ctl | 3 | 4.04 | 8 | P | 0.0% | yes |  | +13.15 |  |  |
| barriers-aarch64-run2 | ctl | 4 | 4.03 | 8 | P | 0.0% | yes |  | +13.14 |  |  |
| barriers-aarch64-run2 | ctl | 5 | 3.94 | 8 | P | 7.1% | yes |  | +13.47 |  |  |
| barriers-aarch64-run2 | ctl | 6 | 1.79 | 0 | P | 13.5% | no | clock, E | +25.39 |  |  |
| barriers-aarch64-run2 | ctl | 7 | 2.09 | 0 | P | 39.1% | no | clock, E | +25.39 |  |  |
| barriers-aarch64-run2 | ctl | 8 | 1.80 | 0 | EP | 62.8% | no | clock/E probe, E | +16.51 |  |  |
| barriers-aarch64-run2 | ctl | 9 | 2.49 | 0 | E | 15.6% | no | clock/E probe, E | +25.38 |  |  |
| barriers-aarch64-run2 | ctl | 10 | 2.34 | 0 | P | 23.6% | no | clock, E | +24.76 |  |  |
| barriers-aarch64-run2 | ctl | 11 | 2.25 | 0 | EP | 24.7% | no | clock/E probe, E | +24.49 |  |  |
| barriers-aarch64-run2 | ctl | 12 | 2.08 | 0 | P | 25.0% | no | clock, E | +25.39 |  |  |
| barriers-aarch64-run2 | ctl | 13 | 2.35 | 0 | EP | 34.2% | no | clock/E probe, E | +25.28 |  |  |
| barriers-aarch64-run2 | ctl | 14 | 2.36 | 0 | EP | 64.2% | no | clock/E probe, E | +18.82 |  |  |
| barriers-aarch64-run2 | ctl | 15 | 2.48 | 0 | EP | 63.9% | no | clock/E probe, E | +18.88 |  |  |
| barriers-aarch64-run2 | ctl | 16 | 1.80 | 0 | P | 62.4% | no | clock, E | +18.91 |  |  |
| barriers-aarch64-run2 | ctl | 17 | 2.49 | 0 | E | 60.8% | no | clock/E probe, E | +19.03 |  |  |
| barriers-aarch64-run2 | ctl | 18 | 2.45 | 0 | EP | 66.3% | no | clock/E probe, E | +18.73 |  |  |
| barriers-aarch64-run2 | secp | 1 | 3.62 | 8 | P | 1.1% | yes |  |  | +15.17 | +19.37 |
| barriers-aarch64-run2 | secp | 2 | 2.87 | 0 | P | 0.4% | no | clock |  | +14.17 | +14.61 |
| barriers-aarch64-run2 | secp | 3 | 3.98 | 8 | P | 0.0% | yes |  |  | +13.23 | +14.36 |
| barriers-aarch64-run2 | secp | 4 | 3.91 | 8 | P | 0.0% | yes |  |  | +12.51 | +14.60 |
| barriers-aarch64-run2 | secp | 5 | 4.00 | 8 | P | 1.6% | yes |  |  | +13.55 | +14.98 |
| barriers-aarch64-run2 | secp | 6 | 2.80 | 0 | E | 50.7% | no | clock/E probe, E |  | +16.93 | +28.43 |
| barriers-aarch64-run2 | secp | 7 | 2.09 | 0 | P | 14.5% | no | clock, E |  | +26.33 | +28.25 |
| barriers-aarch64-run2 | secp | 8 | 2.09 | 0 | EP | 61.0% | no | clock/E probe, E |  | +25.83 | +16.80 |
| barriers-aarch64-run2 | secp | 9 | 1.80 | 0 | P | 59.0% | no | clock, E |  | +16.47 | +16.94 |
| barriers-aarch64-run2 | secp | 10 | 2.35 | 0 | EP | 2.8% | no | clock/E probe |  | +21.02 | +25.10 |
| barriers-aarch64-run2 | secp | 11 | 1.81 | 0 | EP | 43.0% | no | clock/E probe, E |  | +26.33 | +28.23 |
| barriers-aarch64-run2 | secp | 12 | 2.07 | 0 | P | 20.3% | no | clock, E |  | +26.31 | +28.12 |
| barriers-aarch64-run2 | secp | 13 | 2.09 | 0 | EP | 11.1% | no | clock/E probe, E |  | +26.34 | +25.66 |
| barriers-aarch64-run2 | secp | 14 | 2.08 | 0 | P | 19.1% | no | clock, E |  | +23.44 | +22.23 |
| barriers-aarch64-run2 | secp | 15 | 2.45 | 0 | E | 73.3% | no | clock/E probe, E |  | +16.14 | +16.63 |
| barriers-aarch64-run2 | secp | 16 | 2.09 | 0 | EP | 70.7% | no | clock/E probe, E |  | +16.13 | +18.84 |
| barriers-aarch64-run2 | secp | 17 | 2.04 | 0 | EP | 68.8% | no | clock/E probe, E |  | +16.11 | +16.56 |
| barriers-aarch64-run2 | secp | 18 | 2.49 | 0 | E | 70.2% | no | clock/E probe, E |  | +16.28 | +16.56 |
| barriers-aarch64-run3 | ctl | 1 | 3.96 | 7 | P | 0.2% | yes |  | +13.32 |  |  |
| barriers-aarch64-run3 | ctl | 2 | 3.93 | 8 | P | 0.3% | yes |  | +13.33 |  |  |
| barriers-aarch64-run3 | ctl | 3 | 3.98 | 8 | P | 0.3% | yes |  | +13.47 |  |  |
| barriers-aarch64-run3 | ctl | 4 | 3.98 | 8 | P | 0.0% | yes |  | +13.17 |  |  |
| barriers-aarch64-run3 | ctl | 5 | 4.02 | 8 | P | 0.0% | yes |  | +13.19 |  |  |
| barriers-aarch64-run3 | ctl | 6 | 3.95 | 8 | P | 3.3% | yes |  | +13.46 |  |  |
| barriers-aarch64-run3 | ctl | 7 | 3.95 | 7 | P | 0.6% | yes |  | +13.43 |  |  |
| barriers-aarch64-run3 | ctl | 8 | 4.04 | 8 | P | 0.6% | yes |  | +13.47 |  |  |
| barriers-aarch64-run3 | ctl | 9 | 3.95 | 7 | P | 0.2% | yes |  | +13.23 |  |  |
| barriers-aarch64-run3 | ctl | 10 | 3.91 | 7 | P | 0.2% | yes |  | +13.48 |  |  |
| barriers-aarch64-run3 | ctl | 11 | 3.90 | 7 | P | 0.7% | yes |  | +13.48 |  |  |
| barriers-aarch64-run3 | ctl | 12 | 4.00 | 8 | P | 0.4% | yes |  | +13.47 |  |  |
| barriers-aarch64-run3 | ctl | 13 | 3.94 | 8 | P | 1.4% | yes |  | +13.47 |  |  |
| barriers-aarch64-run3 | ctl | 14 | 3.92 | 7 | P | 0.1% | yes |  | +13.46 |  |  |
| barriers-aarch64-run3 | ctl | 15 | 3.87 | 8 | P | 0.4% | yes |  | +13.46 |  |  |
| barriers-aarch64-run3 | ctl | 16 | 3.92 | 8 | P | 0.3% | yes |  | +13.48 |  |  |
| barriers-aarch64-run3 | ctl | 17 | 3.93 | 8 | P | 0.3% | yes |  | +13.49 |  |  |
| barriers-aarch64-run3 | ctl | 18 | 3.91 | 8 | P | 0.2% | yes |  | +13.45 |  |  |
| barriers-aarch64-run3 | secp | 1 | 4.04 | 8 | P | 0.1% | yes |  |  | +13.63 | +14.62 |
| barriers-aarch64-run3 | secp | 2 | 3.94 | 7 | P | 0.2% | yes |  |  | +13.62 | +14.61 |
| barriers-aarch64-run3 | secp | 3 | 3.95 | 8 | P | 1.0% | yes |  |  | +13.75 | +14.63 |
| barriers-aarch64-run3 | secp | 4 | 3.98 | 8 | P | 0.0% | yes |  |  | +13.61 | +14.60 |
| barriers-aarch64-run3 | secp | 5 | 4.04 | 8 | P | 0.0% | yes |  |  | +13.52 | +14.59 |
| barriers-aarch64-run3 | secp | 6 | 4.03 | 8 | P | 0.1% | yes |  |  | +12.47 | +14.73 |
| barriers-aarch64-run3 | secp | 7 | 4.04 | 8 | P | 0.7% | yes |  |  | +13.80 | +14.79 |
| barriers-aarch64-run3 | secp | 8 | 3.92 | 7 | P | 0.2% | yes |  |  | +13.79 | +14.79 |
| barriers-aarch64-run3 | secp | 9 | 3.93 | 8 | P | 5.6% | yes |  |  | +13.65 | +14.60 |
| barriers-aarch64-run3 | secp | 10 | 3.91 | 7 | P | 1.3% | yes |  |  | +13.79 | +14.81 |
| barriers-aarch64-run3 | secp | 11 | 3.96 | 7 | P | 0.2% | yes |  |  | +13.80 | +14.73 |
| barriers-aarch64-run3 | secp | 12 | 4.03 | 8 | P | 1.4% | yes |  |  | +13.80 | +14.81 |
| barriers-aarch64-run3 | secp | 13 | 3.79 | 6 | P | 0.5% | yes |  |  | +13.78 | +14.79 |
| barriers-aarch64-run3 | secp | 14 | 3.96 | 7 | P | 0.3% | yes |  |  | +13.78 | +14.79 |
| barriers-aarch64-run3 | secp | 15 | 3.95 | 8 | P | 0.3% | yes |  |  | +13.81 | +14.77 |
| barriers-aarch64-run3 | secp | 16 | 3.99 | 8 | P | 0.3% | yes |  |  | +13.81 | +14.77 |
| barriers-aarch64-run3 | secp | 17 | 3.96 | 8 | P | 0.4% | yes |  |  | +13.80 | +14.80 |
| barriers-aarch64-run3 | secp | 18 | 4.00 | 8 | P | 0.4% | yes |  |  | +13.81 | +14.80 |
| barriers-aarch64-run4 | ctl | 1 | 3.95 | 7 | P | 0.5% | yes |  | +13.31 |  |  |
| barriers-aarch64-run4 | ctl | 2 | 3.94 | 8 | P | 0.3% | yes |  | +13.30 |  |  |
| barriers-aarch64-run4 | ctl | 3 | 3.94 | 8 | P | 0.1% | yes |  | +13.30 |  |  |
| barriers-aarch64-run4 | ctl | 4 | 3.97 | 8 | P | 3.1% | yes |  | +13.49 |  |  |
| barriers-aarch64-run4 | ctl | 5 | 3.87 | 8 | P | 1.4% | yes |  | +13.45 |  |  |
| barriers-aarch64-run4 | ctl | 6 | 4.03 | 8 | P | 0.3% | yes |  | +13.30 |  |  |
| barriers-aarch64-run4 | ctl | 7 | 3.87 | 7 | P | 0.0% | yes |  | +13.40 |  |  |
| barriers-aarch64-run4 | ctl | 8 | 3.94 | 8 | P | 0.8% | yes |  | +13.47 |  |  |
| barriers-aarch64-run4 | ctl | 9 | 4.04 | 8 | P | 0.0% | yes |  | +13.11 |  |  |
| barriers-aarch64-run4 | ctl | 10 | 3.96 | 8 | P | 1.5% | yes |  | +13.21 |  |  |
| barriers-aarch64-run4 | ctl | 11 | 3.98 | 8 | P | 0.3% | yes |  | +13.21 |  |  |
| barriers-aarch64-run4 | ctl | 12 | 3.92 | 8 | P | 0.0% | yes |  | +13.13 |  |  |
| barriers-aarch64-run4 | ctl | 13 | 4.17 | 8 | P | 0.1% | yes |  | +12.85 |  |  |
| barriers-aarch64-run4 | ctl | 14 | 4.12 | 8 | P | 0.6% | yes |  | +13.27 |  |  |
| barriers-aarch64-run4 | ctl | 15 | 3.94 | 8 | P | 0.5% | yes |  | +13.31 |  |  |
| barriers-aarch64-run4 | ctl | 16 | 4.04 | 8 | P | 0.1% | yes |  | +13.15 |  |  |
| barriers-aarch64-run4 | ctl | 17 | 3.94 | 8 | P | 0.1% | yes |  | +13.11 |  |  |
| barriers-aarch64-run4 | ctl | 18 | 3.94 | 8 | P | 0.3% | yes |  | +12.90 |  |  |
| barriers-aarch64-run4 | secp | 1 | 3.93 | 7 | P | 0.5% | yes |  |  | +13.84 | +14.80 |
| barriers-aarch64-run4 | secp | 2 | 3.93 | 8 | P | 0.7% | yes |  |  | +13.42 | +14.62 |
| barriers-aarch64-run4 | secp | 3 | 3.98 | 8 | P | 0.4% | yes |  |  | +13.44 | +14.60 |
| barriers-aarch64-run4 | secp | 4 | 3.95 | 8 | P | 0.0% | yes |  |  | +13.60 | +14.60 |
| barriers-aarch64-run4 | secp | 5 | 3.94 | 8 | P | 7.7% | yes |  |  | +13.98 | +15.03 |
| barriers-aarch64-run4 | secp | 6 | 3.90 | 7 | P | 0.2% | yes |  |  | +13.60 | +14.81 |
| barriers-aarch64-run4 | secp | 7 | 4.04 | 8 | P | 0.1% | yes |  |  | +13.60 | +14.60 |
| barriers-aarch64-run4 | secp | 8 | 3.95 | 8 | P | 3.4% | yes |  |  | +13.96 | +14.98 |
| barriers-aarch64-run4 | secp | 9 | 3.94 | 8 | P | 0.6% | yes |  |  | +13.61 | +14.59 |
| barriers-aarch64-run4 | secp | 10 | 4.04 | 8 | P | 0.1% | yes |  |  | +13.61 | +14.81 |
| barriers-aarch64-run4 | secp | 11 | 4.03 | 8 | P | 0.7% | yes |  |  | +13.61 | +14.62 |
| barriers-aarch64-run4 | secp | 12 | 4.04 | 8 | P | 0.1% | yes |  |  | +13.60 | +14.59 |
| barriers-aarch64-run4 | secp | 13 | 4.04 | 8 | P | 0.0% | yes |  |  | +12.47 | +14.82 |
| barriers-aarch64-run4 | secp | 14 | 4.11 | 8 | P | 0.1% | yes |  |  | +13.60 | +14.80 |
| barriers-aarch64-run4 | secp | 15 | 3.96 | 8 | P | 1.7% | yes |  |  | +13.97 | +14.62 |
| barriers-aarch64-run4 | secp | 16 | 4.04 | 7 | P | 0.2% | yes |  |  | +13.61 | +14.61 |
| barriers-aarch64-run4 | secp | 17 | 4.03 | 8 | P | 0.0% | yes |  |  | +12.62 | +14.84 |
| barriers-aarch64-run4 | secp | 18 | 3.98 | 8 | P | 0.6% | yes |  |  | +12.47 | +14.86 |

## Counts

| run | lib | processes | kept | dropped: probe only | dropped: E share only | dropped: both | no CPU data |
|---|---|---|---|---|---|---|---|
| barriers-aarch64 | ctl | 18 | 0 | 0 | 0 | 0 | 18 |
| barriers-aarch64 | secp | 18 | 0 | 0 | 0 | 0 | 18 |
| barriers-aarch64-run2 | ctl | 18 | 4 | 1 | 0 | 13 | 0 |
| barriers-aarch64-run2 | secp | 18 | 4 | 2 | 0 | 12 | 0 |
| barriers-aarch64-run3 | ctl | 18 | 18 | 0 | 0 | 0 | 0 |
| barriers-aarch64-run3 | secp | 18 | 18 | 0 | 0 | 0 | 0 |
| barriers-aarch64-run4 | ctl | 18 | 18 | 0 | 0 | 0 | 0 |
| barriers-aarch64-run4 | secp | 18 | 18 | 0 | 0 | 0 | 0 |

Total: 80 of 144 processes kept, counting the process of each library in each round.

## Cost over all processes and over kept ones

Median of the paired differences X - base in ns, over every repetition of the processes named, and the share of `dsb sy; isb`. "with CPU data" leaves out runs without CPU numbers.

| export | set | processes | pairs | dsb sy; isb | sb | isb | dsb sy | sb share | isb share |
|---|---|---|---|---|---|---|---|---|---|
| ctl f | all runs | 72 | 72072 | +14.03 | +9.29 | +7.72 | +3.17 | 66% | 55% |
| ctl f | with CPU data | 54 | 54054 | +13.47 | +8.89 | +7.37 | +3.05 | 66% | 55% |
| ctl f | kept | 40 | 40040 | +13.31 | +8.78 | +7.28 | +3.01 | 66% | 55% |
| ctl f | dropped (with CPU data) | 14 | 14014 | +23.28 | +15.66 | +13.89 | +5.11 | 67% | 60% |
| seckey_verify | all runs | 72 | 72072 | +15.16 | +6.14 | +8.71 | +4.07 | 41% | 57% |
| seckey_verify | with CPU data | 54 | 54054 | +13.95 | +5.31 | +7.83 | +3.52 | 38% | 56% |
| seckey_verify | kept | 40 | 40040 | +13.64 | +5.21 | +7.69 | +3.48 | 38% | 56% |
| seckey_verify | dropped (with CPU data) | 14 | 14014 | +21.09 | +8.14 | +13.08 | +5.60 | 39% | 62% |
| seckey_tweak_add | all runs | 72 | 72072 | +16.36 | +7.42 | +11.37 | +5.19 | 45% | 70% |
| seckey_tweak_add | with CPU data | 54 | 54054 | +14.98 | +7.30 | +9.90 | +4.35 | 49% | 66% |
| seckey_tweak_add | kept | 40 | 40040 | +14.79 | +7.19 | +9.77 | +4.28 | 49% | 66% |
| seckey_tweak_add | dropped (with CPU data) | 14 | 14014 | +22.91 | +12.48 | +16.18 | +6.92 | 54% | 71% |
