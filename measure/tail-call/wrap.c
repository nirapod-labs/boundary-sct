#include <stdint.h>
/* Same shape as liboqs 0.16.0 src/kem/kyber/libjade_kyber768_avx2/api.c */
int jade_kem_kyber_kyber768_amd64_avx2_dec(uint8_t *ss, const uint8_t *ct, const uint8_t *sk);
int jade_kem_kyber_kyber768_amd64_avx2_enc_derand(uint8_t *ct, uint8_t *ss, const uint8_t *pk, const uint8_t *coins);
void OQS_randombytes(uint8_t *out, uint64_t n);
int libjade_kyber768_avx2_dec(uint8_t *shared_secret, const uint8_t *ciphertext, const uint8_t *secret_key) {
    return jade_kem_kyber_kyber768_amd64_avx2_dec(shared_secret, ciphertext, secret_key);
}
int libjade_kyber768_avx2_enc(uint8_t *ciphertext, uint8_t *shared_secret, const uint8_t *public_key) {
    uint8_t enc_coins[32];
    OQS_randombytes(enc_coins, 32);
    return jade_kem_kyber_kyber768_amd64_avx2_enc_derand(ciphertext, shared_secret, public_key, enc_coins);
}
