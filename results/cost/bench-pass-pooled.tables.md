# Cost, two runs per machine pooled

Written by measure/cost/bench-pass-pooled.py from the raw rounds of
bench-pass-<arch> and bench-pass-<arch>-run2. Times are ns per call.
Differences are medians of per-repetition paired differences.

## Table 4 of the paper

### AMD Zen 4, x86-64

| export | compiler | base | A/A | +cr | +crf | round medians of +crf | +crf, % of base |
|---|---|---|---|---|---|---|---|
| control (depth 2) | b3b90d417 | 3.06 | +0.00 | +0.36 | +3.04 | 2.97 to 3.38 | 99.3 |
| seckey_verify | b3b90d417 | 6.92 | +0.00 | +0.72 | +4.26 | 4.17 to 4.32 | 61.6 |
| seckey_tweak_add | b3b90d417 | 11.24 | +0.00 | +0.54 | +4.36 | 4.32 to 4.51 | 38.8 |
| SHA-256 | b3b90d417 | 40.39 | -0.00 | +0.63 | +4.55 | 3.78 to 4.64 | 11.3 |
| SHA-512 | b3b90d417 | 125.88 | +0.00 | +1.46 | +8.64 | 7.69 to 22.71 | 6.9 |
| HMAC-SHA-256 | b3b90d417 | 134.26 | +0.00 | +0.58 | +4.30 | 4.05 to 4.90 | 3.2 |

16 rounds and 16016 paired repetitions per cell.

### Apple M4, ARMv8-A

| export | compiler | base | A/A | +cr | +crf | round medians of +crf | +crf, % of base |
|---|---|---|---|---|---|---|---|
| control (depth 2) | check | 1.76 | +0.00 | +0.25 | +13.38 | 13.16 to 13.55 | 761.3 |
| seckey_verify | check | 25.35 | +0.00 | +0.00 | +13.80 | 13.09 to 13.95 | 54.4 |
| seckey_tweak_add | check | 37.41 | +0.02 | +0.00 | +14.80 | 14.54 to 14.99 | 39.6 |
| SHA-256 | simd | 46.10 | -0.09 | +0.16 | +14.89 | 1.71 to 15.59 | 32.3 |
| SHA-512 | simd | 104.95 | -0.09 | -0.30 | +14.50 | 13.73 to 15.02 | 13.8 |
| HMAC-SHA-256 | simd | 118.24 | -1.21 | -0.90 | +14.07 | 6.82 to 19.89 | 11.9 |

16 rounds and 16016 paired repetitions per cell.

## Short calls, every compiler

| machine | compiler | library | target | base | base, round medians | A/A | +cr | +crf | round medians of +crf | calls per batch |
|---|---|---|---|---|---|---|---|---|---|---|
| x86_64 | b3b90d417 | ctl | ctl f | 3.06 | 2.92 to 3.09 | +0.00 | +0.36 | +3.04 | 2.97 to 3.38 | 31220 to 39262 |
| x86_64 | b3b90d417 | secp | seckey_verify | 6.92 | 6.85 to 6.95 | +0.00 | +0.72 | +4.26 | 4.17 to 4.32 | 8300 to 14448 |
| x86_64 | b3b90d417 | secp | seckey_tweak_add | 11.24 | 11.18 to 11.88 | +0.00 | +0.54 | +4.36 | 4.32 to 4.51 | 6386 to 8943 |
| x86_64 | b3b90d417 | sha2 | sha256 32B | 40.39 | 40.09 to 41.15 | -0.00 | +0.63 | +4.55 | 3.78 to 4.64 | 1860 to 2428 |
| x86_64 | b3b90d417 | sha2 | sha512 32B | 125.88 | 125.69 to 229.92 | +0.00 | +1.46 | +8.64 | 7.69 to 22.71 | 674 to 807 |
| x86_64 | b3b90d417 | sha2 | hmac_sha256 32B | 134.26 | 133.40 to 149.43 | +0.00 | +0.58 | +4.30 | 4.05 to 4.90 | 663 to 741 |
| aarch64 | check | ctl | ctl f | 1.76 | 1.73 to 1.76 | +0.00 | +0.25 | +13.38 | 13.16 to 13.55 | 47148 to 57827 |
| aarch64 | check | secp | seckey_verify | 25.35 | 24.45 to 25.65 | +0.00 | +0.00 | +13.80 | 13.09 to 13.95 | 1190 to 4003 |
| aarch64 | check | secp | seckey_tweak_add | 37.41 | 36.83 to 37.86 | +0.02 | +0.00 | +14.80 | 14.54 to 14.99 | 2280 to 3619 |
| aarch64 | simd | ctl | ctl f | 1.76 | 1.71 to 1.78 | +0.00 | +0.51 | +13.62 | 13.21 to 13.84 | 47148 to 57827 |
| aarch64 | simd | secp | seckey_verify | 25.36 | 24.98 to 25.70 | +0.00 | +0.00 | +13.81 | 13.60 to 14.01 | 1190 to 4003 |
| aarch64 | simd | secp | seckey_tweak_add | 30.38 | 29.93 to 30.75 | +0.00 | +0.22 | +14.81 | 14.60 to 14.98 | 2280 to 3619 |
| aarch64 | simd | sha2 | sha256 32B | 46.10 | 45.57 to 87.23 | -0.09 | +0.16 | +14.89 | 1.71 to 15.59 | 171 to 2216 |
| aarch64 | simd | sha2 | sha512 32B | 104.95 | 103.39 to 106.61 | -0.09 | -0.30 | +14.50 | 13.73 to 15.02 | 850 to 969 |
| aarch64 | simd | sha2 | hmac_sha256 32B | 118.24 | 115.20 to 123.82 | -1.21 | -0.90 | +14.07 | 6.82 to 19.89 | 374 to 906 |

Calls per batch over all short calls: 171 to 57827.

## Whole operations, percent of the pooled base median

| machine | compiler | library | operation | base, ns | A/A, % | +cr, % | +crf, % | +crf, ns | round medians of +crf, % |
|---|---|---|---|---|---|---|---|---|---|
| x86_64 | b3b90d417 | libjade | mlkem768 enc_derand | 5779 | +0.02 | +0.01 | +0.03 | +1.5 | -0.27 to +1.04 |
| x86_64 | b3b90d417 | libjade | mlkem768 dec | 7657 | -0.03 | -0.13 | +0.06 | +4.6 | -0.14 to +0.87 |
| x86_64 | b3b90d417 | libjade | mldsa65 sign | 37745 | -0.08 | +0.14 | +0.03 | +9.9 | -0.67 to +0.58 |
| x86_64 | b3b90d417 | secp | pubkey_create | 8799 | -0.03 | -1.59 | +0.30 | +26.7 | -1.28 to +2.90 |
| x86_64 | b3b90d417 | secp | ecdsa_sign (sk) | 12006 | -0.08 | -1.16 | +0.89 | +107.0 | -0.33 to +1.77 |
| x86_64 | b3b90d417 | sha2 | sha256 16KiB | 6286 | -0.03 | +0.09 | +0.16 | +10.2 | +0.05 to +0.25 |
| x86_64 | b3b90d417 | sha2 | sha512 16KiB | 13019 | +0.02 | +0.01 | +0.05 | +6.7 | -0.47 to +0.27 |
| x86_64 | b3b90d417 | sha2 | hmac_sha256 16KiB | 6373 | -0.02 | +0.07 | +0.13 | +8.3 | +0.07 to +0.16 |
| aarch64 | check | secp | pubkey_create | 7112 | -0.05 | -0.03 | +0.34 | +24.3 | -1.01 to +2.80 |
| aarch64 | check | secp | ecdsa_sign (sk) | 11042 | +0.01 | -0.02 | +0.29 | +31.7 | -0.24 to +1.69 |
| aarch64 | simd | secp | pubkey_create | 7104 | +0.04 | +0.06 | +0.49 | +35.0 | -0.36 to +3.17 |
| aarch64 | simd | secp | ecdsa_sign (sk) | 10968 | +0.17 | +0.05 | +0.30 | +32.5 | -0.44 to +2.19 |
| aarch64 | simd | sha2 | sha256 16KiB | 5431 | +0.02 | -0.08 | +0.12 | +6.6 | -0.21 to +0.85 |
| aarch64 | simd | sha2 | sha512 16KiB | 9736 | -0.18 | -0.29 | -0.30 | -29.0 | -1.01 to +0.18 |
| aarch64 | simd | sha2 | hmac_sha256 16KiB | 5502 | +0.08 | +0.00 | +0.29 | +15.9 | -0.11 to +1.01 |

15 combinations of machine, compiler and operation, 16 rounds each. +crf changes the pooled median by -0.30% to +0.89%.
