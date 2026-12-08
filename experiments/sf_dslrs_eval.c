/*
 * sf_dslrs_eval.c
 *
 * Reproducible C11 empirical falsification of DSLRS ("Deanonymizable Scoped
 * Linkable Ring Signatures", arXiv:2605.11715v2 & official reference repo
 * montassar-isbored/DSLRS-simple) over the exact 256-bit secp256k1 elliptic
 * curve E(F_p): y^2 = x^3 + 7 (mod p) with prime subgroup order q and SHA-256,
 * alongside verification and same-machine microbenchmarks of our repaired
 * SF-DSLRS scheme.
 *
 * Platform: AMD Ryzen TR 7960X (AMD Ryzen TR 7960X, Clang 22 -O3 -std=c11 -Wall -Wextra -Werror)
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdbool.h>
#include <windows.h>

typedef unsigned __int128 u128;

/* =========================================================================
 * 1. Exact 256-bit Prime Field F_p: p = 2^256 - 2^32 - 977
 * ========================================================================= */

typedef struct {
    uint64_t v[4]; /* little-endian: v[0] + v[1]*2^64 + v[2]*2^128 + v[3]*2^192 */
} u256_t;

typedef u256_t fp_t;
typedef u256_t fq_t;

static const fp_t FP_P = {{
    0xFFFFFFFEFFFFFC2FULL,
    0xFFFFFFFFFFFFFFFFULL,
    0xFFFFFFFFFFFFFFFFULL,
    0xFFFFFFFFFFFFFFFFULL
}};

static const uint64_t FP_C = 0x1000003D1ULL; /* 2^256 mod p = 2^32 + 977 */

static inline u256_t u256_zero(void) {
    u256_t r = {{0, 0, 0, 0}};
    return r;
}

static inline u256_t u256_from_u64(uint64_t x) {
    u256_t r = {{x, 0, 0, 0}};
    return r;
}

static inline bool u256_is_zero(u256_t a) {
    return (a.v[0] | a.v[1] | a.v[2] | a.v[3]) == 0;
}

static inline bool u256_eq(u256_t a, u256_t b) {
    return ((a.v[0] ^ b.v[0]) | (a.v[1] ^ b.v[1]) |
            (a.v[2] ^ b.v[2]) | (a.v[3] ^ b.v[3])) == 0;
}

static inline int u256_cmp(u256_t a, u256_t b) {
    for (int i = 3; i >= 0; i--) {
        if (a.v[i] > b.v[i]) return 1;
        if (a.v[i] < b.v[i]) return -1;
    }
    return 0;
}

static inline u256_t u256_sub_raw(u256_t a, u256_t b) {
    u256_t r;
    u128 borrow = 0;
    for (int i = 0; i < 4; i++) {
        u128 ai = a.v[i];
        u128 bi = (u128)b.v[i] + borrow;
        if (ai >= bi) {
            r.v[i] = (uint64_t)(ai - bi);
            borrow = 0;
        } else {
            r.v[i] = (uint64_t)((ai + ((u128)1 << 64)) - bi);
            borrow = 1;
        }
    }
    return r;
}

static inline fp_t fp_cond_sub_p(fp_t a) {
    if (u256_cmp(a, FP_P) >= 0) {
        return u256_sub_raw(a, FP_P);
    }
    return a;
}

static fp_t fp_add(fp_t a, fp_t b) {
    fp_t r;
    u128 carry = 0;
    for (int i = 0; i < 4; i++) {
        u128 s = (u128)a.v[i] + (u128)b.v[i] + carry;
        r.v[i] = (uint64_t)s;
        carry = s >> 64;
    }
    if (carry) {
        u128 c2 = FP_C;
        for (int i = 0; i < 4; i++) {
            u128 s = (u128)r.v[i] + c2;
            r.v[i] = (uint64_t)s;
            c2 = s >> 64;
        }
    }
    return fp_cond_sub_p(r);
}

static fp_t fp_sub(fp_t a, fp_t b) {
    if (u256_cmp(a, b) >= 0) {
        return u256_sub_raw(a, b);
    }
    return fp_add(a, u256_sub_raw(FP_P, b));
}

static inline fp_t fp_neg(fp_t a) {
    if (u256_is_zero(a)) return a;
    return u256_sub_raw(FP_P, a);
}

static fp_t fp_mul(fp_t a, fp_t b) {
    uint64_t t[8] = {0};
    for (int i = 0; i < 4; i++) {
        u128 carry = 0;
        for (int j = 0; j < 4; j++) {
            u128 prod = (u128)a.v[i] * (u128)b.v[j] + (u128)t[i + j] + carry;
            t[i + j] = (uint64_t)prod;
            carry = prod >> 64;
        }
        t[i + 4] = (uint64_t)carry;
    }
    uint64_t u[4];
    u128 carry = 0;
    for (int i = 0; i < 4; i++) {
        u128 s = (u128)t[i] + (u128)t[i + 4] * (u128)FP_C + carry;
        u[i] = (uint64_t)s;
        carry = s >> 64;
    }
    u128 hi = carry * (u128)FP_C;
    u128 s0 = (u128)u[0] + (uint64_t)hi;
    u[0] = (uint64_t)s0;
    u128 s1 = (u128)u[1] + (uint64_t)(hi >> 64) + (s0 >> 64);
    u[1] = (uint64_t)s1;
    u128 s2 = (u128)u[2] + (s1 >> 64);
    u[2] = (uint64_t)s2;
    u128 s3 = (u128)u[3] + (s2 >> 64);
    u[3] = (uint64_t)s3;
    uint64_t top = (uint64_t)(s3 >> 64);
    fp_t r = {{u[0], u[1], u[2], u[3]}};
    if (top) {
        r = fp_add(r, u256_from_u64(top * FP_C));
    }
    return fp_cond_sub_p(r);
}

static inline fp_t fp_sqr(fp_t a) {
    return fp_mul(a, a);
}

static fp_t fp_pow(fp_t base, u256_t exp) {
    fp_t res = u256_from_u64(1);
    for (int i = 0; i < 4; i++) {
        uint64_t w = exp.v[i];
        for (int bit = 0; bit < 64; bit++) {
            if ((w >> bit) & 1ULL) {
                res = fp_mul(res, base);
            }
            base = fp_mul(base, base);
        }
    }
    return res;
}

static fp_t fp_inv(fp_t a) {
    u256_t pm2 = FP_P;
    pm2.v[0] -= 2;
    return fp_pow(a, pm2);
}

static bool fp_sqrt(fp_t a, fp_t *out) {
    if (u256_is_zero(a)) {
        *out = u256_zero();
        return true;
    }
    /* (p + 1) / 4 since p == 3 (mod 4) */
    u256_t pp1 = FP_P;
    pp1.v[0] += 1; /* no carry since 0xFFFFFFFEFFFFFC2F + 1 = 0xFFFFFFFEFFFFFC30 */
    u256_t exp;
    exp.v[0] = (pp1.v[0] >> 2) | (pp1.v[1] << 62);
    exp.v[1] = (pp1.v[1] >> 2) | (pp1.v[2] << 62);
    exp.v[2] = (pp1.v[2] >> 2) | (pp1.v[3] << 62);
    exp.v[3] = (pp1.v[3] >> 2);
    fp_t y = fp_pow(a, exp);
    if (!u256_eq(fp_sqr(y), a)) {
        return false;
    }
    *out = y;
    return true;
}

static void u256_to_be_bytes(u256_t a, uint8_t be[32]) {
    for (int limb = 0; limb < 4; limb++) {
        uint64_t w = a.v[limb];
        int off = 24 - 8 * limb;
        for (int k = 7; k >= 0; k--) {
            be[off + k] = (uint8_t)(w & 0xFFU);
            w >>= 8;
        }
    }
}

static u256_t u256_from_be_bytes(const uint8_t be[32]) {
    u256_t r = {{0, 0, 0, 0}};
    for (int limb = 0; limb < 4; limb++) {
        uint64_t w = 0;
        int off = 24 - 8 * limb;
        for (int k = 0; k < 8; k++) {
            w = (w << 8) | (uint64_t)be[off + k];
        }
        r.v[limb] = w;
    }
    return r;
}

/* =========================================================================
 * 2. Exact 256-bit Scalar Field Z_q (secp256k1 Subgroup Order q)
 *    q  = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
 *    QC = 2^256 - q = 0x00000000000000014551231950B75FC4402DA1732FC9BEBF
 * ========================================================================= */

static const fq_t FQ_Q = {{
    0xBFD25E8CD0364141ULL,
    0xBAAEDCE6AF48A03BULL,
    0xFFFFFFFFFFFFFFFEULL,
    0xFFFFFFFFFFFFFFFFULL
}};

static const uint64_t FQ_C[3] = {
    0x402DA1732FC9BEBFULL,
    0x4551231950B75FC4ULL,
    0x0000000000000001ULL
};

static inline fq_t fq_cond_sub_q(fq_t a) {
    while (u256_cmp(a, FQ_Q) >= 0) {
        a = u256_sub_raw(a, FQ_Q);
    }
    return a;
}

static fq_t fq_add(fq_t a, fq_t b) {
    fq_t r;
    u128 carry = 0;
    for (int i = 0; i < 4; i++) {
        u128 s = (u128)a.v[i] + (u128)b.v[i] + carry;
        r.v[i] = (uint64_t)s;
        carry = s >> 64;
    }
    if (carry) {
        u128 c = 0;
        for (int i = 0; i < 3; i++) {
            u128 s = (u128)r.v[i] + (u128)FQ_C[i] + c;
            r.v[i] = (uint64_t)s;
            c = s >> 64;
        }
        u128 s3 = (u128)r.v[3] + c;
        r.v[3] = (uint64_t)s3;
    }
    return fq_cond_sub_q(r);
}

static fq_t fq_sub(fq_t a, fq_t b) {
    if (u256_cmp(a, b) >= 0) {
        return u256_sub_raw(a, b);
    }
    return fq_add(a, u256_sub_raw(FQ_Q, b));
}

static inline fq_t fq_neg(fq_t a) {
    if (u256_is_zero(a)) return a;
    return u256_sub_raw(FQ_Q, a);
}

static fq_t fq_mul(fq_t a, fq_t b) {
    uint64_t t[8] = {0};
    for (int i = 0; i < 4; i++) {
        u128 carry = 0;
        for (int j = 0; j < 4; j++) {
            u128 prod = (u128)a.v[i] * (u128)b.v[j] + (u128)t[i + j] + carry;
            t[i + j] = (uint64_t)prod;
            carry = prod >> 64;
        }
        t[i + 4] = (uint64_t)carry;
    }
    /* Round 1: fold t[4..7] * FQ_C[0..2] into m1[0..6] */
    uint64_t m1[7] = {t[0], t[1], t[2], t[3], 0, 0, 0};
    for (int i = 0; i < 4; i++) {
        u128 carry = 0;
        for (int j = 0; j < 3; j++) {
            u128 prod = (u128)t[i + 4] * (u128)FQ_C[j] + (u128)m1[i + j] + carry;
            m1[i + j] = (uint64_t)prod;
            carry = prod >> 64;
        }
        int k = i + 3;
        while (carry > 0 && k < 7) {
            u128 s = (u128)m1[k] + carry;
            m1[k] = (uint64_t)s;
            carry = s >> 64;
            k++;
        }
    }
    /* Round 2: fold m1[4..6] * FQ_C[0..2] into m2[0..5] */
    uint64_t m2[6] = {m1[0], m1[1], m1[2], m1[3], 0, 0};
    for (int i = 0; i < 3; i++) {
        u128 carry = 0;
        for (int j = 0; j < 3; j++) {
            if (i + j >= 6) break;
            u128 prod = (u128)m1[i + 4] * (u128)FQ_C[j] + (u128)m2[i + j] + carry;
            m2[i + j] = (uint64_t)prod;
            carry = prod >> 64;
        }
        int k = i + 3;
        while (carry > 0 && k < 6) {
            u128 s = (u128)m2[k] + carry;
            m2[k] = (uint64_t)s;
            carry = s >> 64;
            k++;
        }
    }
    /* Round 3: m2[4] is at most ~4, m2[5] == 0; fold m2[4] * FQ_C[0..2] */
    fq_t r = {{m2[0], m2[1], m2[2], m2[3]}};
    if (m2[4] > 0) {
        u128 carry = 0;
        for (int j = 0; j < 3; j++) {
            u128 s = (u128)r.v[j] + (u128)m2[4] * (u128)FQ_C[j] + carry;
            r.v[j] = (uint64_t)s;
            carry = s >> 64;
        }
        u128 s3 = (u128)r.v[3] + carry;
        r.v[3] = (uint64_t)s3;
        uint64_t top = (uint64_t)(s3 >> 64);
        while (top > 0) {
            u128 c = 0;
            for (int j = 0; j < 3; j++) {
                u128 s = (u128)r.v[j] + (u128)FQ_C[j] + c;
                r.v[j] = (uint64_t)s;
                c = s >> 64;
            }
            u128 s3b = (u128)r.v[3] + c;
            r.v[3] = (uint64_t)s3b;
            top = (top - 1) + (uint64_t)(s3b >> 64);
        }
    }
    return fq_cond_sub_q(r);
}

static fq_t fq_pow(fq_t base, u256_t exp) {
    fq_t res = u256_from_u64(1);
    for (int i = 0; i < 4; i++) {
        uint64_t w = exp.v[i];
        for (int bit = 0; bit < 64; bit++) {
            if ((w >> bit) & 1ULL) {
                res = fq_mul(res, base);
            }
            base = fq_mul(base, base);
        }
    }
    return res;
}

static fq_t fq_inv(fq_t a) {
    u256_t qm2 = FQ_Q;
    qm2.v[0] -= 2;
    return fq_pow(a, qm2);
}

static fq_t fq_from_be_bytes_mod_q(const uint8_t be[32]) {
    return fq_cond_sub_q(u256_from_be_bytes(be));
}

/* =========================================================================
 * 3. secp256k1 Elliptic Curve Group E(F_p): y^2 = x^3 + 7 (mod p)
 * ========================================================================= */

typedef struct {
    fp_t x;
    fp_t y;
    bool inf;
} ec_aff_t;

typedef struct {
    fp_t X;
    fp_t Y;
    fp_t Z;
    bool inf;
} ec_jac_t;

static const ec_aff_t SECP256K1_G = {
    .x = {{
        0x59F2815B16F81798ULL,
        0x029BFCDB2DCE28D9ULL,
        0x55A06295CE870B07ULL,
        0x79BE667EF9DCBBACULL
    }},
    .y = {{
        0x9C47D08FFB10D4B8ULL,
        0xFD17B448A6855419ULL,
        0x5DA4FBFC0E1108A8ULL,
        0x483ADA7726A3C465ULL
    }},
    .inf = false
};

static inline ec_aff_t ec_aff_inf(void) {
    ec_aff_t p = {u256_zero(), u256_zero(), true};
    return p;
}

static inline ec_jac_t ec_jac_inf(void) {
    ec_jac_t p = {u256_zero(), u256_zero(), u256_zero(), true};
    return p;
}

static inline ec_jac_t ec_aff_to_jac(ec_aff_t p) {
    if (p.inf) return ec_jac_inf();
    ec_jac_t r = {p.x, p.y, u256_from_u64(1), false};
    return r;
}

static bool ec_on_curve(ec_aff_t p) {
    if (p.inf) return true;
    if (u256_cmp(p.x, FP_P) >= 0 || u256_cmp(p.y, FP_P) >= 0) return false;
    fp_t lhs = fp_sqr(p.y);
    fp_t rhs = fp_add(fp_mul(fp_sqr(p.x), p.x), u256_from_u64(7));
    return u256_eq(lhs, rhs);
}

static inline bool ec_aff_eq(ec_aff_t a, ec_aff_t b) {
    if (a.inf && b.inf) return true;
    if (a.inf != b.inf) return false;
    return u256_eq(a.x, b.x) && u256_eq(a.y, b.y);
}

static inline ec_aff_t ec_aff_neg(ec_aff_t p) {
    if (p.inf) return p;
    p.y = fp_neg(p.y);
    return p;
}

static ec_jac_t ec_jac_double(ec_jac_t P) {
    if (P.inf || u256_is_zero(P.Y)) return ec_jac_inf();
    fp_t Y2 = fp_sqr(P.Y);
    fp_t XY2 = fp_mul(P.X, Y2);
    fp_t S = fp_add(XY2, XY2);
    S = fp_add(S, S); /* 4 * X * Y^2 */
    fp_t X2 = fp_sqr(P.X);
    fp_t M = fp_add(fp_add(X2, X2), X2); /* 3 * X^2 (a = 0) */
    fp_t X3 = fp_sub(fp_sqr(M), fp_add(S, S));
    fp_t Y4 = fp_sqr(Y2);
    fp_t Y4_8 = fp_add(Y4, Y4);
    Y4_8 = fp_add(Y4_8, Y4_8);
    Y4_8 = fp_add(Y4_8, Y4_8); /* 8 * Y^4 */
    fp_t Y3 = fp_sub(fp_mul(M, fp_sub(S, X3)), Y4_8);
    fp_t YZ = fp_mul(P.Y, P.Z);
    fp_t Z3 = fp_add(YZ, YZ);
    ec_jac_t R = {X3, Y3, Z3, false};
    return R;
}

static ec_jac_t ec_jac_add(ec_jac_t P, ec_jac_t Q) {
    if (P.inf) return Q;
    if (Q.inf) return P;
    fp_t Z1Z1 = fp_sqr(P.Z);
    fp_t Z2Z2 = fp_sqr(Q.Z);
    fp_t U1 = fp_mul(P.X, Z2Z2);
    fp_t U2 = fp_mul(Q.X, Z1Z1);
    fp_t S1 = fp_mul(P.Y, fp_mul(Q.Z, Z2Z2));
    fp_t S2 = fp_mul(Q.Y, fp_mul(P.Z, Z1Z1));
    if (u256_eq(U1, U2)) {
        if (!u256_eq(S1, S2)) return ec_jac_inf();
        return ec_jac_double(P);
    }
    fp_t H = fp_sub(U2, U1);
    fp_t R = fp_sub(S2, S1);
    fp_t HH = fp_sqr(H);
    fp_t HHH = fp_mul(H, HH);
    fp_t U1HH = fp_mul(U1, HH);
    fp_t X3 = fp_sub(fp_sub(fp_sqr(R), HHH), fp_add(U1HH, U1HH));
    fp_t Y3 = fp_sub(fp_mul(R, fp_sub(U1HH, X3)), fp_mul(S1, HHH));
    fp_t Z3 = fp_mul(H, fp_mul(P.Z, Q.Z));
    ec_jac_t res = {X3, Y3, Z3, false};
    return res;
}

static ec_aff_t ec_jac_to_aff(ec_jac_t P) {
    if (P.inf || u256_is_zero(P.Z)) return ec_aff_inf();
    fp_t zinv = fp_inv(P.Z);
    fp_t z2 = fp_sqr(zinv);
    fp_t z3 = fp_mul(z2, zinv);
    ec_aff_t r = {fp_mul(P.X, z2), fp_mul(P.Y, z3), false};
    return r;
}

static ec_aff_t ec_add_aff(ec_aff_t P, ec_aff_t Q) {
    return ec_jac_to_aff(ec_jac_add(ec_aff_to_jac(P), ec_aff_to_jac(Q)));
}

static ec_aff_t ec_sub_aff(ec_aff_t P, ec_aff_t Q) {
    return ec_add_aff(P, ec_aff_neg(Q));
}

/* 4-bit windowed scalar multiplication over secp256k1 */
static ec_jac_t ec_mul_jac(fq_t k, ec_aff_t P) {
    if (P.inf || u256_is_zero(k)) return ec_jac_inf();
    ec_jac_t tbl[16];
    tbl[0] = ec_jac_inf();
    tbl[1] = ec_aff_to_jac(P);
    tbl[2] = ec_jac_double(tbl[1]);
    for (int w = 3; w < 16; w++) {
        tbl[w] = ec_jac_add(tbl[w - 1], tbl[1]);
    }
    ec_jac_t acc = ec_jac_inf();
    for (int limb = 3; limb >= 0; limb--) {
        uint64_t word = k.v[limb];
        for (int nib = 60; nib >= 0; nib -= 4) {
            acc = ec_jac_double(acc);
            acc = ec_jac_double(acc);
            acc = ec_jac_double(acc);
            acc = ec_jac_double(acc);
            uint32_t idx = (uint32_t)((word >> nib) & 0xFULL);
            if (idx != 0) {
                acc = ec_jac_add(acc, tbl[idx]);
            }
        }
    }
    return acc;
}

static ec_aff_t ec_mul(fq_t k, ec_aff_t P) {
    return ec_jac_to_aff(ec_mul_jac(k, P));
}

/* Dual scalar multiplication a*P + b*Q */
static ec_aff_t ec_mul2(fq_t a, ec_aff_t P, fq_t b, ec_aff_t Q) {
    return ec_jac_to_aff(ec_jac_add(ec_mul_jac(a, P), ec_mul_jac(b, Q)));
}

/* Compressed SEC1 33-byte point encoding (0x00*33 for INF, 0x02/0x03 || X_be32) */
static void ec_encode_compressed(ec_aff_t P, uint8_t out[33]) {
    if (P.inf) {
        memset(out, 0, 33);
        return;
    }
    out[0] = (P.y.v[0] & 1ULL) ? 0x03U : 0x02U;
    u256_to_be_bytes(P.x, out + 1);
}

static int ec_lex_cmp(ec_aff_t A, ec_aff_t B) {
    uint8_t ea[33], eb[33];
    ec_encode_compressed(A, ea);
    ec_encode_compressed(B, eb);
    return memcmp(ea, eb, 33);
}

/* =========================================================================
 * 4. Standalone SHA-256 & Deterministic CSPRNG
 * ========================================================================= */

typedef struct {
    uint32_t h[8];
    uint8_t buf[64];
    uint64_t total_len;
    size_t buf_len;
} sha256_ctx_t;

static const uint32_t SHA256_K[64] = {
    0x428a2f98U,0x71374491U,0xb5c0fbcfU,0xe9b5dba5U,0x3956c25bU,0x59f111f1U,0x923f82a4U,0xab1c5ed5U,
    0xd807aa98U,0x12835b01U,0x243185beU,0x550c7dc3U,0x72be5d74U,0x80deb1feU,0x9bdc06a7U,0xc19bf174U,
    0xe49b69c1U,0xefbe4786U,0x0fc19dc6U,0x240ca1ccU,0x2de92c6fU,0x4a7484aaU,0x5cb0a9dcU,0x76f988daU,
    0x983e5152U,0xa831c66dU,0xb00327c8U,0xbf597fc7U,0xc6e00bf3U,0xd5a79147U,0x06ca6351U,0x14292967U,
    0x27b70a85U,0x2e1b2138U,0x4d2c6dfcU,0x53380d13U,0x650a7354U,0x766a0abbU,0x81c2c92eU,0x92722c85U,
    0xa2bfe8a1U,0xa81a664bU,0xc24b8b70U,0xc76c51a3U,0xd192e819U,0xd6990624U,0xf40e3585U,0x106aa070U,
    0x19a4c116U,0x1e376c08U,0x2748774cU,0x34b0bcb5U,0x391c0cb3U,0x4ed8aa4aU,0x5b9cca4fU,0x682e6ff3U,
    0x748f82eeU,0x78a5636fU,0x84c87814U,0x8cc70208U,0x90befffaU,0xa4506cebU,0xbef9a3f7U,0xc67178f2U
};

static inline uint32_t rotr32(uint32_t x, uint32_t n) {
    return (x >> n) | (x << (32U - n));
}

static void sha256_transform(uint32_t state[8], const uint8_t block[64]) {
    uint32_t w[64];
    for (int i = 0; i < 16; i++) {
        w[i] = ((uint32_t)block[4*i] << 24) |
               ((uint32_t)block[4*i + 1] << 16) |
               ((uint32_t)block[4*i + 2] << 8) |
               ((uint32_t)block[4*i + 3]);
    }
    for (int i = 16; i < 64; i++) {
        uint32_t s0 = rotr32(w[i-15], 7) ^ rotr32(w[i-15], 18) ^ (w[i-15] >> 3);
        uint32_t s1 = rotr32(w[i-2], 17) ^ rotr32(w[i-2], 19) ^ (w[i-2] >> 10);
        w[i] = w[i-16] + s0 + w[i-7] + s1;
    }
    uint32_t a = state[0], b = state[1], c = state[2], d = state[3];
    uint32_t e = state[4], f = state[5], g = state[6], h = state[7];
    for (int i = 0; i < 64; i++) {
        uint32_t S1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t temp1 = h + S1 + ch + SHA256_K[i] + w[i];
        uint32_t S0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t temp2 = S0 + maj;
        h = g; g = f; f = e; e = d + temp1;
        d = c; c = b; b = a; a = temp1 + temp2;
    }
    state[0] += a; state[1] += b; state[2] += c; state[3] += d;
    state[4] += e; state[5] += f; state[6] += g; state[7] += h;
}

static void sha256_init(sha256_ctx_t *ctx) {
    ctx->h[0] = 0x6a09e667U; ctx->h[1] = 0xbb67ae85U;
    ctx->h[2] = 0x3c6ef372U; ctx->h[3] = 0xa54ff53aU;
    ctx->h[4] = 0x510e527fU; ctx->h[5] = 0x9b05688cU;
    ctx->h[6] = 0x1f83d9abU; ctx->h[7] = 0x5be0cd19U;
    ctx->total_len = 0;
    ctx->buf_len = 0;
}

static void sha256_update(sha256_ctx_t *ctx, const uint8_t *data, size_t len) {
    ctx->total_len += len;
    while (len > 0) {
        size_t take = 64 - ctx->buf_len;
        if (take > len) take = len;
        memcpy(ctx->buf + ctx->buf_len, data, take);
        ctx->buf_len += take;
        data += take;
        len -= take;
        if (ctx->buf_len == 64) {
            sha256_transform(ctx->h, ctx->buf);
            ctx->buf_len = 0;
        }
    }
}

static void sha256_final(sha256_ctx_t *ctx, uint8_t out[32]) {
    ctx->buf[ctx->buf_len++] = 0x80U;
    if (ctx->buf_len > 56) {
        memset(ctx->buf + ctx->buf_len, 0, 64 - ctx->buf_len);
        sha256_transform(ctx->h, ctx->buf);
        ctx->buf_len = 0;
    }
    memset(ctx->buf + ctx->buf_len, 0, 56 - ctx->buf_len);
    uint64_t bit_len = ctx->total_len * 8ULL;
    for (int i = 0; i < 8; i++) {
        ctx->buf[56 + i] = (uint8_t)(bit_len >> (56 - 8 * i));
    }
    sha256_transform(ctx->h, ctx->buf);
    for (int i = 0; i < 8; i++) {
        out[4*i]     = (uint8_t)(ctx->h[i] >> 24);
        out[4*i + 1] = (uint8_t)(ctx->h[i] >> 16);
        out[4*i + 2] = (uint8_t)(ctx->h[i] >> 8);
        out[4*i + 3] = (uint8_t)(ctx->h[i]);
    }
}

static void sha256_update_u32_be(sha256_ctx_t *ctx, uint32_t v) {
    uint8_t b[4] = {(uint8_t)(v >> 24), (uint8_t)(v >> 16), (uint8_t)(v >> 8), (uint8_t)v};
    sha256_update(ctx, b, 4);
}

static void sha256_update_pt(sha256_ctx_t *ctx, ec_aff_t P) {
    uint8_t enc[33];
    ec_encode_compressed(P, enc);
    sha256_update(ctx, enc, 33);
}

typedef struct {
    uint8_t seed[32];
    uint64_t ctr;
} csprng_t;

static void csprng_init(csprng_t *rng, const char *label) {
    sha256_ctx_t c;
    sha256_init(&c);
    sha256_update(&c, (const uint8_t *)label, strlen(label));
    sha256_final(&c, rng->seed);
    rng->ctr = 0;
}

static void csprng_bytes(csprng_t *rng, uint8_t *out, size_t len) {
    while (len > 0) {
        uint8_t blk[32];
        sha256_ctx_t c;
        sha256_init(&c);
        sha256_update(&c, rng->seed, 32);
        uint8_t cb[8];
        for (int i = 0; i < 8; i++) cb[7 - i] = (uint8_t)(rng->ctr >> (8 * i));
        rng->ctr++;
        sha256_update(&c, cb, 8);
        sha256_final(&c, blk);
        size_t take = (len < 32) ? len : 32;
        memcpy(out, blk, take);
        out += take;
        len -= take;
    }
}

static fq_t csprng_fq_nonzero(csprng_t *rng) {
    while (1) {
        uint8_t b[32];
        csprng_bytes(rng, b, 32);
        u256_t v = u256_from_be_bytes(b);
        if (u256_cmp(v, FQ_Q) < 0 && !u256_is_zero(v)) {
            return v;
        }
    }
}

static uint32_t csprng_u32(csprng_t *rng) {
    uint8_t b[4];
    csprng_bytes(rng, b, 4);
    return ((uint32_t)b[0] << 24) | ((uint32_t)b[1] << 16) | ((uint32_t)b[2] << 8) | (uint32_t)b[3];
}

/* =========================================================================
 * 5. Hash-to-Point H_p & Challenge Oracles (DSLRS vs SF-DSLRS)
 * ========================================================================= */

#define MAX_K 32
#define MAX_RING 32
#define MAX_N 12

/* Try-and-increment hash-to-point on secp256k1 (prime cofactor = 1!) */
static ec_aff_t hash_to_point_dslrs(ec_aff_t P, const char *sid) {
    for (uint32_t ctr = 0; ; ctr++) {
        sha256_ctx_t c;
        sha256_init(&c);
        /* Unframed raw concatenation mirroring DSLRS.py:51-55 */
        sha256_update_pt(&c, P);
        sha256_update(&c, (const uint8_t *)sid, strlen(sid));
        sha256_update_u32_be(&c, ctr);
        uint8_t dig[32];
        sha256_final(&c, dig);
        fp_t x = fp_cond_sub_p(u256_from_be_bytes(dig));
        fp_t y_sq = fp_add(fp_mul(fp_sqr(x), x), u256_from_u64(7));
        fp_t y;
        if (fp_sqrt(y_sq, &y)) {
            ec_aff_t pt = {x, y, false};
            return pt;
        }
    }
}

static ec_aff_t hash_to_point_sf(ec_aff_t P, const char *sid) {
    for (uint32_t ctr = 0; ; ctr++) {
        sha256_ctx_t c;
        sha256_init(&c);
        const char *dom = "SF-DSLRS-HP-v1";
        sha256_update(&c, (const uint8_t *)dom, strlen(dom));
        sha256_update_pt(&c, P);
        uint32_t slen = (uint32_t)strlen(sid);
        sha256_update_u32_be(&c, slen);
        sha256_update(&c, (const uint8_t *)sid, slen);
        sha256_update_u32_be(&c, ctr);
        uint8_t dig[32];
        sha256_final(&c, dig);
        fp_t x = fp_cond_sub_p(u256_from_be_bytes(dig));
        fp_t y_sq = fp_add(fp_mul(fp_sqr(x), x), u256_from_u64(7));
        fp_t y;
        if (fp_sqrt(y_sq, &y)) {
            /* Canonical even-y root selection */
            if (y.v[0] & 1ULL) y = fp_neg(y);
            ec_aff_t pt = {x, y, false};
            return pt;
        }
    }
}

/* Unframed concatenation hash mirroring DSLRS.py:31-46 */
static fq_t hash_ch_dslrs(const uint8_t *msg, size_t mlen,
                          const ec_aff_t *L, int n,
                          ec_aff_t I_scope, const char *sid,
                          ec_aff_t C1, ec_aff_t C2,
                          ec_aff_t Li, ec_aff_t Ri, ec_aff_t Ai, ec_aff_t Bi) {
    sha256_ctx_t c;
    sha256_init(&c);
    sha256_update(&c, msg, mlen);
    for (int i = 0; i < n; i++) sha256_update_pt(&c, L[i]);
    sha256_update_pt(&c, I_scope);
    sha256_update(&c, (const uint8_t *)sid, strlen(sid));
    sha256_update_pt(&c, C1);
    sha256_update_pt(&c, C2);
    sha256_update_pt(&c, Li);
    sha256_update_pt(&c, Ri);
    sha256_update_pt(&c, Ai);
    sha256_update_pt(&c, Bi);
    uint8_t dig[32];
    sha256_final(&c, dig);
    return fq_from_be_bytes_mod_q(dig);
}

/* Length-framed domain-separated challenge hash for SF-DSLRS */
static fq_t hash_ch_sf(const uint8_t *msg, size_t mlen,
                       const ec_aff_t *L, int n,
                       ec_aff_t I_scope, const char *sid,
                       ec_aff_t C1, ec_aff_t C2,
                       ec_aff_t Li, ec_aff_t Ri, ec_aff_t Ai, ec_aff_t Bi) {
    sha256_ctx_t c;
    sha256_init(&c);
    const char *dom = "SF-DSLRS-CH-v1";
    sha256_update(&c, (const uint8_t *)dom, strlen(dom));
    sha256_update_u32_be(&c, (uint32_t)mlen);
    sha256_update(&c, msg, mlen);
    sha256_update_u32_be(&c, (uint32_t)n);
    for (int i = 0; i < n; i++) sha256_update_pt(&c, L[i]);
    sha256_update_pt(&c, I_scope);
    uint32_t slen = (uint32_t)strlen(sid);
    sha256_update_u32_be(&c, slen);
    sha256_update(&c, (const uint8_t *)sid, slen);
    sha256_update_pt(&c, C1);
    sha256_update_pt(&c, C2);
    sha256_update_pt(&c, Li);
    sha256_update_pt(&c, Ri);
    sha256_update_pt(&c, Ai);
    sha256_update_pt(&c, Bi);
    uint8_t dig[32];
    sha256_final(&c, dig);
    return fq_from_be_bytes_mod_q(dig);
}

/* =========================================================================
 * 6. System Parameters, Original DSLRS (Paper + DSLRS.py), and SF-DSLRS
 * ========================================================================= */

typedef struct {
    int K;
    int N;
    int k;
    int n_min;
    ec_aff_t registry[MAX_K];      /* Global registry L_reg = {P_1..P_K} */
    fq_t user_sk[MAX_K];
    fq_t S_net;
    ec_aff_t P_net;
    uint32_t omega[MAX_N];         /* 1..N */
    fq_t S_net_share[MAX_N];
    ec_aff_t P_net_share[MAX_N];   /* SF-DSLRS per-node DKG verification keys! */
} sys_pp_t;

/* Unbounded scalar representation to faithfully reproduce Python int malleability x_i + q */
typedef struct {
    fq_t mod_val;
    uint64_t q_multiple; /* 0 means canonical in [0, q-1]; >0 means val + q_multiple*q */
} py_scalar_t;

typedef struct {
    ec_aff_t I_scope;
    int n;
    ec_aff_t L[MAX_RING];
    char sid[32];
    ec_aff_t P_net; /* included in original DSLRS tuple */
    ec_aff_t C1;
    ec_aff_t C2;
    py_scalar_t ch0;
    py_scalar_t x[MAX_RING];
    py_scalar_t z[MAX_RING];
} dslrs_sig_t;

typedef struct {
    ec_aff_t I_scope;
    int n;
    ec_aff_t L[MAX_RING];
    char sid[32];
    ec_aff_t C1;
    ec_aff_t C2;
    py_scalar_t ch0;
    py_scalar_t x[MAX_RING];
    py_scalar_t z[MAX_RING];
} sf_dslrs_sig_t;

typedef struct {
    uint32_t omega;
    ec_aff_t D;
    fq_t c_dleq;
    fq_t s_dleq;
} sf_opener_share_t;

static void setup_system(sys_pp_t *pp, int K, int N, int k, int n_min, csprng_t *rng) {
    pp->K = K;
    pp->N = N;
    pp->k = k;
    pp->n_min = n_min;
    for (int i = 0; i < K; i++) {
        pp->user_sk[i] = csprng_fq_nonzero(rng);
        pp->registry[i] = ec_mul(pp->user_sk[i], SECP256K1_G);
    }
    /* Degree-(k-1) Shamir DKG polynomial f(X) = a_0 + a_1 X + ... + a_{k-1} X^{k-1} */
    fq_t coeff[MAX_N];
    pp->S_net = csprng_fq_nonzero(rng);
    coeff[0] = pp->S_net;
    for (int d = 1; d < k; d++) {
        coeff[d] = csprng_fq_nonzero(rng);
    }
    pp->P_net = ec_mul(pp->S_net, SECP256K1_G);
    for (int j = 0; j < N; j++) {
        uint32_t om = (uint32_t)(j + 1);
        pp->omega[j] = om;
        fq_t x = u256_from_u64(om);
        fq_t xpow = u256_from_u64(1);
        fq_t y = u256_zero();
        for (int d = 0; d < k; d++) {
            y = fq_add(y, fq_mul(coeff[d], xpow));
            xpow = fq_mul(xpow, x);
        }
        pp->S_net_share[j] = y;
        pp->P_net_share[j] = ec_mul(y, SECP256K1_G);
    }
}

static bool point_in_registry(const sys_pp_t *pp, ec_aff_t P) {
    for (int i = 0; i < pp->K; i++) {
        if (ec_aff_eq(pp->registry[i], P)) return true;
    }
    return false;
}

/* Official DSLRS.py check: L in PP.L_registry (where L_registry = [full_registry_list]) */
static bool dslrs_py_ring_in_registry(const sys_pp_t *pp, const ec_aff_t *L, int n) {
    if (n != pp->K) return false;
    for (int i = 0; i < pp->K; i++) {
        if (!ec_aff_eq(L[i], pp->registry[i])) return false;
    }
    return true;
}

/* Paper Alg. 1 & Alg. 2 check: L subset L_reg and length(L) >= n_min (no distinctness check!) */
static bool dslrs_paper_ring_valid(const sys_pp_t *pp, const ec_aff_t *L, int n) {
    if (n < pp->n_min) return false;
    for (int i = 0; i < n; i++) {
        if (!point_in_registry(pp, L[i])) return false;
    }
    return true;
}

/* Repaired SF-DSLRS check: n_min <= n <= K, all P_i in L_reg, and strict canonical order P_1 < ... < P_n */
static bool sf_dslrs_ring_valid(const sys_pp_t *pp, const ec_aff_t *L, int n) {
    if (n < pp->n_min || n > pp->K) return false;
    for (int i = 0; i < n; i++) {
        if (L[i].inf || !ec_on_curve(L[i]) || !point_in_registry(pp, L[i])) return false;
        if (i > 0 && ec_lex_cmp(L[i - 1], L[i]) >= 0) return false;
    }
    return true;
}

static void sort_ring_canonical(ec_aff_t *L, int n) {
    for (int i = 0; i < n - 1; i++) {
        for (int j = i + 1; j < n; j++) {
            if (ec_lex_cmp(L[i], L[j]) > 0) {
                ec_aff_t tmp = L[i];
                L[i] = L[j];
                L[j] = tmp;
            }
        }
    }
}

/* Original DSLRS Sign (mode_py=true enforces DSLRS.py line 88; mode_py=false enforces Paper Alg. 1 line 194) */
static bool dslrs_sign(const uint8_t *msg, size_t mlen, fq_t S_s,
                       const ec_aff_t *L, int n, const char *sid,
                       const sys_pp_t *pp, bool mode_py, csprng_t *rng,
                       dslrs_sig_t *sig) {
    ec_aff_t P_s = ec_mul(S_s, SECP256K1_G);
    int s_idx = -1;
    for (int i = 0; i < n; i++) {
        if (ec_aff_eq(L[i], P_s)) { s_idx = i; break; }
    }
    if (s_idx < 0) return false;
    if (mode_py) {
        if (!dslrs_py_ring_in_registry(pp, L, n)) return false;
    } else {
        if (!dslrs_paper_ring_valid(pp, L, n)) return false;
    }
    ec_aff_t Hp_s = hash_to_point_dslrs(P_s, sid);
    ec_aff_t I_scope = ec_mul(S_s, Hp_s);
    fq_t r = csprng_fq_nonzero(rng);
    fq_t r_dean = csprng_fq_nonzero(rng);
    fq_t r_z = csprng_fq_nonzero(rng);

    ec_aff_t C1 = ec_mul(r_dean, SECP256K1_G);
    ec_aff_t C2 = ec_add_aff(P_s, ec_mul(r_dean, pp->P_net));

    ec_aff_t Ls = ec_mul(r, SECP256K1_G);
    ec_aff_t Rs = ec_mul(r, Hp_s);
    ec_aff_t As = ec_mul(r_z, SECP256K1_G);
    ec_aff_t Bs = ec_mul(r_z, pp->P_net);

    fq_t ch[MAX_RING];
    fq_t xv[MAX_RING];
    fq_t zv[MAX_RING];
    ch[(s_idx + 1) % n] = hash_ch_dslrs(msg, mlen, L, n, I_scope, sid, C1, C2, Ls, Rs, As, Bs);

    for (int step = 1; step < n; step++) {
        int i = (s_idx + step) % n;
        xv[i] = csprng_fq_nonzero(rng);
        zv[i] = csprng_fq_nonzero(rng);
        ec_aff_t Hp_i = hash_to_point_dslrs(L[i], sid);
        ec_aff_t Li = ec_mul2(xv[i], SECP256K1_G, ch[i], L[i]);
        ec_aff_t Ri = ec_mul2(xv[i], Hp_i, ch[i], I_scope);
        ec_aff_t Ai = ec_mul2(zv[i], SECP256K1_G, fq_neg(ch[i]), C1);
        ec_aff_t C2mPi = ec_sub_aff(C2, L[i]);
        ec_aff_t Bi = ec_mul2(zv[i], pp->P_net, fq_neg(ch[i]), C2mPi);
        ch[(i + 1) % n] = hash_ch_dslrs(msg, mlen, L, n, I_scope, sid, C1, C2, Li, Ri, Ai, Bi);
    }
    xv[s_idx] = fq_sub(r, fq_mul(ch[s_idx], S_s));
    zv[s_idx] = fq_add(r_z, fq_mul(ch[s_idx], r_dean));

    sig->I_scope = I_scope;
    sig->n = n;
    for (int i = 0; i < n; i++) sig->L[i] = L[i];
    memset(sig->sid, 0, sizeof(sig->sid));
    strncpy(sig->sid, sid, sizeof(sig->sid) - 1);
    sig->P_net = pp->P_net;
    sig->C1 = C1;
    sig->C2 = C2;
    sig->ch0.mod_val = ch[0];
    sig->ch0.q_multiple = 0;
    for (int i = 0; i < n; i++) {
        sig->x[i].mod_val = xv[i];
        sig->x[i].q_multiple = 0;
        sig->z[i].mod_val = zv[i];
        sig->z[i].q_multiple = 0;
    }
    return true;
}

static bool dslrs_verify(const uint8_t *msg, size_t mlen, const dslrs_sig_t *sig,
                         const sys_pp_t *pp, bool mode_py) {
    if (!ec_aff_eq(sig->P_net, pp->P_net)) return false;
    if (mode_py) {
        if (!dslrs_py_ring_in_registry(pp, sig->L, sig->n)) return false;
    } else {
        if (!dslrs_paper_ring_valid(pp, sig->L, sig->n)) return false;
        if (!ec_on_curve(sig->I_scope) || !ec_on_curve(sig->C1) || !ec_on_curve(sig->C2)) return false;
    }
    /* Note: neither Paper Alg. 2 nor DSLRS.py checks 0 <= x_i, z_i, ch_0 < q;
     * scalar multiplication wraps mod q identically when q_multiple > 0! */
    fq_t cur_ch = sig->ch0.mod_val;
    for (int i = 0; i < sig->n; i++) {
        ec_aff_t Hp_i = hash_to_point_dslrs(sig->L[i], sig->sid);
        ec_aff_t Li = ec_mul2(sig->x[i].mod_val, SECP256K1_G, cur_ch, sig->L[i]);
        ec_aff_t Ri = ec_mul2(sig->x[i].mod_val, Hp_i, cur_ch, sig->I_scope);
        ec_aff_t Ai = ec_mul2(sig->z[i].mod_val, SECP256K1_G, fq_neg(cur_ch), sig->C1);
        ec_aff_t C2mPi = ec_sub_aff(sig->C2, sig->L[i]);
        ec_aff_t Bi = ec_mul2(sig->z[i].mod_val, sig->P_net, fq_neg(cur_ch), C2mPi);
        cur_ch = hash_ch_dslrs(msg, mlen, sig->L, sig->n, sig->I_scope, sig->sid,
                               sig->C1, sig->C2, Li, Ri, Ai, Bi);
    }
    return u256_eq(cur_ch, sig->ch0.mod_val);
}

static bool dslrs_link(const dslrs_sig_t *s1, const uint8_t *m1, size_t l1,
                       const dslrs_sig_t *s2, const uint8_t *m2, size_t l2,
                       const sys_pp_t *pp, bool mode_py) {
    if (strcmp(s1->sid, s2->sid) != 0) return false;
    if (dslrs_verify(m1, l1, s1, pp, mode_py) && dslrs_verify(m2, l2, s2, pp, mode_py)) {
        return ec_aff_eq(s1->I_scope, s2->I_scope);
    }
    return false;
}

static void compute_lagrange_at_zero(const uint32_t *omega_sub, int k, fq_t *lam_out) {
    for (int j = 0; j < k; j++) {
        fq_t num = u256_from_u64(1);
        fq_t den = u256_from_u64(1);
        fq_t wj = u256_from_u64(omega_sub[j]);
        for (int i = 0; i < k; i++) {
            if (i != j) {
                fq_t wi = u256_from_u64(omega_sub[i]);
                num = fq_mul(num, wi);
                den = fq_mul(den, fq_sub(wi, wj));
            }
        }
        lam_out[j] = fq_mul(num, fq_inv(den));
    }
}

/* Original Alg. 4 / DSLRS.py:204-233 unverified threshold interpolation */
static ec_aff_t dslrs_deanonymize(ec_aff_t C2, const ec_aff_t *D_list,
                                  const uint32_t *omega_list, int k) {
    fq_t lam[MAX_N];
    compute_lagrange_at_zero(omega_list, k, lam);
    ec_jac_t V = ec_jac_inf();
    for (int j = 0; j < k; j++) {
        V = ec_jac_add(V, ec_mul_jac(lam[j], D_list[j]));
    }
    return ec_sub_aff(C2, ec_jac_to_aff(V));
}

/* =========================================================================
 * 7. Repaired SF-DSLRS Algorithms (Chaum-Pedersen DLEQ + Canonical Sub-Ring)
 * ========================================================================= */

static fq_t hash_dleq_sf(uint32_t omega_j, ec_aff_t P_net_j, ec_aff_t C1,
                         ec_aff_t D_j, ec_aff_t U1, ec_aff_t U2) {
    sha256_ctx_t c;
    sha256_init(&c);
    const char *dom = "SF-DSLRS-DLEQ-v1";
    sha256_update(&c, (const uint8_t *)dom, strlen(dom));
    sha256_update_u32_be(&c, omega_j);
    sha256_update_pt(&c, P_net_j);
    sha256_update_pt(&c, C1);
    sha256_update_pt(&c, D_j);
    sha256_update_pt(&c, U1);
    sha256_update_pt(&c, U2);
    uint8_t dig[32];
    sha256_final(&c, dig);
    return fq_from_be_bytes_mod_q(dig);
}

static void sf_dslrs_gen_share(const sys_pp_t *pp, int node_idx, ec_aff_t C1,
                               csprng_t *rng, sf_opener_share_t *out) {
    uint32_t om = pp->omega[node_idx];
    fq_t sk_j = pp->S_net_share[node_idx];
    ec_aff_t pk_j = pp->P_net_share[node_idx];
    ec_aff_t D_j = ec_mul(sk_j, C1);
    fq_t k_nonce = csprng_fq_nonzero(rng);
    ec_aff_t U1 = ec_mul(k_nonce, SECP256K1_G);
    ec_aff_t U2 = ec_mul(k_nonce, C1);
    fq_t c_dl = hash_dleq_sf(om, pk_j, C1, D_j, U1, U2);
    fq_t s_dl = fq_sub(k_nonce, fq_mul(c_dl, sk_j));
    out->omega = om;
    out->D = D_j;
    out->c_dleq = c_dl;
    out->s_dleq = s_dl;
}

static bool sf_dslrs_verify_share(const sys_pp_t *pp, ec_aff_t C1,
                                  const sf_opener_share_t *sh) {
    if (C1.inf || !ec_on_curve(C1)) return false;
    if (sh->omega < 1 || sh->omega > (uint32_t)pp->N) return false;
    if (sh->D.inf || !ec_on_curve(sh->D)) return false;
    if (u256_cmp(sh->c_dleq, FQ_Q) >= 0 || u256_cmp(sh->s_dleq, FQ_Q) >= 0) return false;
    ec_aff_t pk_j = pp->P_net_share[sh->omega - 1];
    ec_aff_t U1_p = ec_mul2(sh->s_dleq, SECP256K1_G, sh->c_dleq, pk_j);
    ec_aff_t U2_p = ec_mul2(sh->s_dleq, C1, sh->c_dleq, sh->D);
    fq_t c_chk = hash_dleq_sf(sh->omega, pk_j, C1, sh->D, U1_p, U2_p);
    return u256_eq(c_chk, sh->c_dleq);
}

/* Verifiable blame-attributable threshold Deanonymize over up to m_sub >= k shares */
static bool sf_dslrs_deanonymize(const sys_pp_t *pp, ec_aff_t C1, ec_aff_t C2,
                                 const sf_opener_share_t *shares, int m_sub,
                                 ec_aff_t *P_out, int *blamed_count, uint32_t *first_blamed_omega) {
    *blamed_count = 0;
    *first_blamed_omega = 0;
    ec_aff_t valid_D[MAX_N];
    uint32_t valid_om[MAX_N];
    int vcnt = 0;

    for (int i = 0; i < m_sub; i++) {
        /* Reject duplicate node indices */
        bool dup = false;
        for (int t = 0; t < vcnt; t++) {
            if (valid_om[t] == shares[i].omega) { dup = true; break; }
        }
        if (dup || !sf_dslrs_verify_share(pp, C1, &shares[i])) {
            if (*blamed_count == 0) *first_blamed_omega = shares[i].omega;
            (*blamed_count)++;
            continue;
        }
        if (vcnt < pp->k) {
            valid_D[vcnt] = shares[i].D;
            valid_om[vcnt] = shares[i].omega;
            vcnt++;
        }
    }
    if (vcnt < pp->k) {
        *P_out = ec_aff_inf();
        return false;
    }
    fq_t lam[MAX_N];
    compute_lagrange_at_zero(valid_om, pp->k, lam);
    ec_jac_t V = ec_jac_inf();
    for (int j = 0; j < pp->k; j++) {
        V = ec_jac_add(V, ec_mul_jac(lam[j], valid_D[j]));
    }
    *P_out = ec_sub_aff(C2, ec_jac_to_aff(V));
    return point_in_registry(pp, *P_out);
}

static bool sf_dslrs_sign(const uint8_t *msg, size_t mlen, fq_t S_s,
                          const ec_aff_t *L_in, int n, const char *sid,
                          const sys_pp_t *pp, csprng_t *rng,
                          sf_dslrs_sig_t *sig) {
    if (n < pp->n_min || n > pp->K) return false;
    ec_aff_t L[MAX_RING];
    for (int i = 0; i < n; i++) L[i] = L_in[i];
    sort_ring_canonical(L, n);
    if (!sf_dslrs_ring_valid(pp, L, n)) return false;

    ec_aff_t P_s = ec_mul(S_s, SECP256K1_G);
    int s_idx = -1;
    for (int i = 0; i < n; i++) {
        if (ec_aff_eq(L[i], P_s)) { s_idx = i; break; }
    }
    if (s_idx < 0) return false;

    ec_aff_t Hp_s = hash_to_point_sf(P_s, sid);
    ec_aff_t I_scope = ec_mul(S_s, Hp_s);
    fq_t r = csprng_fq_nonzero(rng);
    fq_t r_z = csprng_fq_nonzero(rng);
    fq_t r_dean;
    ec_aff_t C1, C2;
    do {
        r_dean = csprng_fq_nonzero(rng);
        C1 = ec_mul(r_dean, SECP256K1_G);
        C2 = ec_add_aff(P_s, ec_mul(r_dean, pp->P_net));
    } while (C1.inf || C2.inf);

    ec_aff_t Ls = ec_mul(r, SECP256K1_G);
    ec_aff_t Rs = ec_mul(r, Hp_s);
    ec_aff_t As = ec_mul(r_z, SECP256K1_G);
    ec_aff_t Bs = ec_mul(r_z, pp->P_net);

    fq_t ch[MAX_RING];
    fq_t xv[MAX_RING];
    fq_t zv[MAX_RING];
    ch[(s_idx + 1) % n] = hash_ch_sf(msg, mlen, L, n, I_scope, sid, C1, C2, Ls, Rs, As, Bs);

    for (int step = 1; step < n; step++) {
        int i = (s_idx + step) % n;
        xv[i] = csprng_fq_nonzero(rng);
        zv[i] = csprng_fq_nonzero(rng);
        ec_aff_t Hp_i = hash_to_point_sf(L[i], sid);
        ec_aff_t Li = ec_mul2(xv[i], SECP256K1_G, ch[i], L[i]);
        ec_aff_t Ri = ec_mul2(xv[i], Hp_i, ch[i], I_scope);
        ec_aff_t Ai = ec_mul2(zv[i], SECP256K1_G, fq_neg(ch[i]), C1);
        ec_aff_t C2mPi = ec_sub_aff(C2, L[i]);
        ec_aff_t Bi = ec_mul2(zv[i], pp->P_net, fq_neg(ch[i]), C2mPi);
        ch[(i + 1) % n] = hash_ch_sf(msg, mlen, L, n, I_scope, sid, C1, C2, Li, Ri, Ai, Bi);
    }
    xv[s_idx] = fq_sub(r, fq_mul(ch[s_idx], S_s));
    zv[s_idx] = fq_add(r_z, fq_mul(ch[s_idx], r_dean));

    sig->I_scope = I_scope;
    sig->n = n;
    for (int i = 0; i < n; i++) sig->L[i] = L[i];
    memset(sig->sid, 0, sizeof(sig->sid));
    strncpy(sig->sid, sid, sizeof(sig->sid) - 1);
    sig->C1 = C1;
    sig->C2 = C2;
    sig->ch0.mod_val = ch[0];
    sig->ch0.q_multiple = 0;
    for (int i = 0; i < n; i++) {
        sig->x[i].mod_val = xv[i];
        sig->x[i].q_multiple = 0;
        sig->z[i].mod_val = zv[i];
        sig->z[i].q_multiple = 0;
    }
    return true;
}

static bool sf_dslrs_verify(const uint8_t *msg, size_t mlen,
                            const sf_dslrs_sig_t *sig, const sys_pp_t *pp) {
    if (!sf_dslrs_ring_valid(pp, sig->L, sig->n)) return false;
    if (sig->I_scope.inf || !ec_on_curve(sig->I_scope)) return false;
    if (sig->C1.inf || !ec_on_curve(sig->C1)) return false;
    if (sig->C2.inf || !ec_on_curve(sig->C2)) return false;
    /* Strict canonical scalar checks: 0 <= ch0, x_i, z_i < q (q_multiple == 0) */
    if (sig->ch0.q_multiple != 0 || u256_cmp(sig->ch0.mod_val, FQ_Q) >= 0) return false;
    for (int i = 0; i < sig->n; i++) {
        if (sig->x[i].q_multiple != 0 || u256_cmp(sig->x[i].mod_val, FQ_Q) >= 0) return false;
        if (sig->z[i].q_multiple != 0 || u256_cmp(sig->z[i].mod_val, FQ_Q) >= 0) return false;
    }
    fq_t cur_ch = sig->ch0.mod_val;
    for (int i = 0; i < sig->n; i++) {
        ec_aff_t Hp_i = hash_to_point_sf(sig->L[i], sig->sid);
        ec_aff_t Li = ec_mul2(sig->x[i].mod_val, SECP256K1_G, cur_ch, sig->L[i]);
        ec_aff_t Ri = ec_mul2(sig->x[i].mod_val, Hp_i, cur_ch, sig->I_scope);
        ec_aff_t Ai = ec_mul2(sig->z[i].mod_val, SECP256K1_G, fq_neg(cur_ch), sig->C1);
        ec_aff_t C2mPi = ec_sub_aff(sig->C2, sig->L[i]);
        ec_aff_t Bi = ec_mul2(sig->z[i].mod_val, pp->P_net, fq_neg(cur_ch), C2mPi);
        cur_ch = hash_ch_sf(msg, mlen, sig->L, sig->n, sig->I_scope, sig->sid,
                            sig->C1, sig->C2, Li, Ri, Ai, Bi);
    }
    return u256_eq(cur_ch, sig->ch0.mod_val);
}

static bool sf_dslrs_link(const sf_dslrs_sig_t *s1, const uint8_t *m1, size_t l1,
                          const sf_dslrs_sig_t *s2, const uint8_t *m2, size_t l2,
                          const sys_pp_t *pp) {
    if (strcmp(s1->sid, s2->sid) != 0) return false;
    if (sf_dslrs_verify(m1, l1, s1, pp) && sf_dslrs_verify(m2, l2, s2, pp)) {
        return ec_aff_eq(s1->I_scope, s2->I_scope);
    }
    return false;
}

/* =========================================================================
 * 8. Dynamic Clinical-Trial Consent Smart Contract (§6.2 vs Repaired SF-DSLRS)
 * ========================================================================= */

typedef enum {
    CONSENT_EMPTY = 0,
    CONSENT_VALID = 1,
    CONSENT_REVOKED = 2
} consent_status_t;

typedef struct {
    char op[16];          /* "PUB", "UPD", "REV", "RECONSENT" */
    char sid[32];
    uint64_t seq;
    uint8_t prev_digest[32];
    uint8_t body_hash[32];
} sf_consent_payload_t;

static void serialize_sf_consent(const sf_consent_payload_t *p, uint8_t out[120]) {
    memset(out, 0, 120);
    memcpy(out, p->op, 16);
    memcpy(out + 16, p->sid, 32);
    for (int i = 0; i < 8; i++) {
        out[48 + i] = (uint8_t)(p->seq >> (56 - 8 * i));
    }
    memcpy(out + 56, p->prev_digest, 32);
    memcpy(out + 88, p->body_hash, 32);
}

static void compute_sf_record_digest(const sf_consent_payload_t *p,
                                     const sf_dslrs_sig_t *sig,
                                     uint8_t out_dig[32]) {
    uint8_t raw[120];
    serialize_sf_consent(p, raw);
    sha256_ctx_t c;
    sha256_init(&c);
    const char *dom = "SF-DSLRS-TXDIG-v1";
    sha256_update(&c, (const uint8_t *)dom, strlen(dom));
    sha256_update(&c, raw, 120);
    sha256_update_pt(&c, sig->I_scope);
    uint8_t chb[32];
    u256_to_be_bytes(sig->ch0.mod_val, chb);
    sha256_update(&c, chb, 32);
    sha256_final(&c, out_dig);
}

typedef struct {
    consent_status_t status;
    uint64_t seq;
    ec_aff_t I_scope;
    char sid[32];
    uint8_t tx_digest[32];
    uint8_t active_body_hash[32];
} sf_consent_slot_t;

static bool sf_contract_publish(sf_consent_slot_t *slot, const sf_consent_payload_t *p,
                                const sf_dslrs_sig_t *sig, const sys_pp_t *pp) {
    if (slot->status != CONSENT_EMPTY) return false;
    if (strcmp(p->op, "PUB") != 0 || p->seq != 0) return false;
    if (strcmp(p->sid, sig->sid) != 0) return false;
    for (int i = 0; i < 32; i++) {
        if (p->prev_digest[i] != 0) return false;
    }
    uint8_t raw[120];
    serialize_sf_consent(p, raw);
    if (!sf_dslrs_verify(raw, 120, sig, pp)) return false;
    slot->status = CONSENT_VALID;
    slot->seq = 0;
    slot->I_scope = sig->I_scope;
    memset(slot->sid, 0, sizeof(slot->sid));
    strncpy(slot->sid, sig->sid, sizeof(slot->sid) - 1);
    memcpy(slot->active_body_hash, p->body_hash, 32);
    compute_sf_record_digest(p, sig, slot->tx_digest);
    return true;
}

static bool sf_contract_transition(sf_consent_slot_t *slot, const sf_consent_payload_t *p,
                                   const sf_dslrs_sig_t *sig, const sys_pp_t *pp) {
    if (slot->status == CONSENT_EMPTY) return false;
    if (strcmp(p->sid, slot->sid) != 0 || strcmp(sig->sid, slot->sid) != 0) return false;
    if (!ec_aff_eq(sig->I_scope, slot->I_scope)) return false;
    if (p->seq != slot->seq + 1) return false;
    if (memcmp(p->prev_digest, slot->tx_digest, 32) != 0) return false;

    bool is_upd = (strcmp(p->op, "UPD") == 0);
    bool is_rev = (strcmp(p->op, "REV") == 0);
    bool is_rec = (strcmp(p->op, "RECONSENT") == 0);
    if ((is_upd || is_rev) && slot->status != CONSENT_VALID) return false;
    if (is_rec && slot->status != CONSENT_REVOKED) return false;
    if (!is_upd && !is_rev && !is_rec) return false;

    uint8_t raw[120];
    serialize_sf_consent(p, raw);
    if (!sf_dslrs_verify(raw, 120, sig, pp)) return false;

    slot->seq = p->seq;
    slot->status = is_rev ? CONSENT_REVOKED : CONSENT_VALID;
    memcpy(slot->active_body_hash, p->body_hash, 32);
    compute_sf_record_digest(p, sig, slot->tx_digest);
    return true;
}

/* =========================================================================
 * 9. Self-Tests, 1,000-Trial Attack Suite & Microbenchmarks
 * ========================================================================= */

static void sample_subring(const sys_pp_t *pp, int signer_idx, int n,
                           csprng_t *rng, ec_aff_t *L_out) {
    bool used[MAX_K] = {false};
    used[signer_idx] = true;
    L_out[0] = pp->registry[signer_idx];
    int cnt = 1;
    while (cnt < n) {
        int cand = (int)(csprng_u32(rng) % (uint32_t)pp->K);
        if (!used[cand]) {
            used[cand] = true;
            L_out[cnt++] = pp->registry[cand];
        }
    }
    /* Fisher-Yates shuffle */
    for (int i = n - 1; i > 0; i--) {
        int j = (int)(csprng_u32(rng) % (uint32_t)(i + 1));
        ec_aff_t tmp = L_out[i];
        L_out[i] = L_out[j];
        L_out[j] = tmp;
    }
}

static int cmp_double(const void *a, const void *b) {
    double da = *(const double *)a;
    double db = *(const double *)b;
    return (da > db) - (da < db);
}

int main(void) {
    LARGE_INTEGER freq;
    QueryPerformanceFrequency(&freq);

    /* 0. Exact secp256k1 & Field Arithmetic Self-Test */
    if (!ec_on_curve(SECP256K1_G)) {
        fprintf(stderr, "FATAL: SECP256K1_G not on curve!\n");
        return 1;
    }
    ec_aff_t qG = ec_mul(FQ_Q, SECP256K1_G);
    if (!qG.inf) {
        fprintf(stderr, "FATAL: q * G != INF!\n");
        return 1;
    }
    fq_t qm1 = FQ_Q;
    qm1.v[0] -= 1;
    ec_aff_t qm1G = ec_mul(qm1, SECP256K1_G);
    if (!ec_aff_eq(qm1G, ec_aff_neg(SECP256K1_G))) {
        fprintf(stderr, "FATAL: (q - 1) * G != -G!\n");
        return 1;
    }
    csprng_t rng;
    csprng_init(&rng, "SF-DSLRS-TR7960X-20261208");
    for (int t = 0; t < 200; t++) {
        fq_t a = csprng_fq_nonzero(&rng);
        fq_t b = csprng_fq_nonzero(&rng);
        if (!u256_eq(fq_mul(a, fq_inv(a)), u256_from_u64(1))) {
            fprintf(stderr, "FATAL: fq_inv failed!\n");
            return 1;
        }
        ec_aff_t lhs = ec_mul(fq_add(a, b), SECP256K1_G);
        ec_aff_t rhs = ec_mul2(a, SECP256K1_G, b, SECP256K1_G);
        if (!ec_aff_eq(lhs, rhs)) {
            fprintf(stderr, "FATAL: ec_mul2 linearity failed!\n");
            return 1;
        }
    }
    printf("[SELF-TEST OK] secp256k1 F_p, Z_q, and Jacobian group laws verified (q*G = O).\n");

    const int TRIALS = 1000;
    const int K = 32, N = 12, k = 8, n_min = 3, n_ring = 8;

    sys_pp_t pp;
    setup_system(&pp, K, N, k, n_min, &rng);

    /* Counters */
    int dslrs_full_honest_ok = 0;
    int sf_subring_honest_ok = 0;
    int sf_same_scope_link_ok = 0;
    int sf_cross_scope_link_fp = 0;

    int atk1a_dslrs_framed = 0, atk1a_sf_framed = 0, atk1a_sf_blamed = 0, atk1a_sf_recovered = 0;
    int atk1b_dslrs_suppressed = 0, atk1b_sf_suppressed = 0, atk1b_sf_blamed = 0;

    int atk2a_dslrs_py_subring_ok = 0, atk2a_sf_subring_ok = 0;
    int atk2b_dslrs_paper_dupring_ok = 0, atk2b_sf_dupring_ok = 0;
    int atk2c_dslrs_malleable_ok = 0, atk2c_sf_malleable_ok = 0;

    int atk3a_dslrs_self_revoke = 0, atk3a_sf_self_revoke = 0;
    int atk3b_dslrs_rollback = 0, atk3b_sf_rollback = 0;
    int atk3c_dslrs_rev_lockout = 0, atk3c_sf_rev_lockout = 0, atk3c_sf_owner_ok = 0;

    int atk4_ddh_keyimage_collision = 0;
    int atk4_rand_witness_mismatch = 0;
    int sf_csu_same_guess_hits = 0;

    printf("Running %d Monte Carlo trials across ATK-1..ATK-4 and SF-DSLRS...\n", TRIALS);

    for (int tr = 0; tr < TRIALS; tr++) {
        int s_user = tr % K;
        int v_user = (s_user + 1 + (int)(csprng_u32(&rng) % (uint32_t)(K - 1))) % K;
        fq_t S_s = pp.user_sk[s_user];
        ec_aff_t P_s = pp.registry[s_user];
        ec_aff_t P_v = pp.registry[v_user];

        uint8_t msg1[32], msg2[32];
        csprng_bytes(&rng, msg1, 32);
        csprng_bytes(&rng, msg2, 32);

        ec_aff_t L_sub[MAX_RING];
        sample_subring(&pp, s_user, n_ring, &rng, L_sub);

        /* --- Baseline full-ring DSLRS.py check (periodic 100-trial check + sub-ring check) --- */
        if (tr < 100) {
            dslrs_sig_t dsig_full;
            if (dslrs_sign(msg1, 32, S_s, pp.registry, K, "SID_PROJECT_A", &pp, true, &rng, &dsig_full) &&
                dslrs_verify(msg1, 32, &dsig_full, &pp, true)) {
                dslrs_full_honest_ok++;
            }
        }

        /* --- ATK-2a: Ad-Hoc Sub-Ring Completeness (n = 8 < K = 32) --- */
        dslrs_sig_t dsig_py_sub;
        if (dslrs_sign(msg1, 32, S_s, L_sub, n_ring, "SID_PROJECT_A", &pp, true, &rng, &dsig_py_sub) &&
            dslrs_verify(msg1, 32, &dsig_py_sub, &pp, true)) {
            atk2a_dslrs_py_subring_ok++;
        }

        sf_dslrs_sig_t sfsig1, sfsig2, sfsig_b;
        if (sf_dslrs_sign(msg1, 32, S_s, L_sub, n_ring, "SID_PROJECT_A", &pp, &rng, &sfsig1) &&
            sf_dslrs_verify(msg1, 32, &sfsig1, &pp)) {
            sf_subring_honest_ok++;
            atk2a_sf_subring_ok++;
        }
        if (sf_dslrs_sign(msg2, 32, S_s, L_sub, n_ring, "SID_PROJECT_A", &pp, &rng, &sfsig2) &&
            sf_dslrs_link(&sfsig1, msg1, 32, &sfsig2, msg2, 32, &pp)) {
            sf_same_scope_link_ok++;
        }
        if (sf_dslrs_sign(msg2, 32, S_s, L_sub, n_ring, "SID_PROJECT_B", &pp, &rng, &sfsig_b) &&
            sf_dslrs_link(&sfsig1, msg1, 32, &sfsig_b, msg2, 32, &pp)) {
            sf_cross_scope_link_fp++;
        }

        /* --- ATK-1a & ATK-1b: Single-Corrupt-Opener (c = 1 << k - 1 = 7) Framing & Suppression --- */
        dslrs_sig_t dsig_paper;
        dslrs_sign(msg1, 32, S_s, L_sub, n_ring, "SID_PROJECT_A", &pp, false, &rng, &dsig_paper);

        uint32_t om_sub[MAX_N];
        ec_aff_t D_hon[MAX_N];
        for (int j = 0; j < k; j++) {
            om_sub[j] = pp.omega[j];
            D_hon[j] = ec_mul(pp.S_net_share[j], dsig_paper.C1);
        }
        fq_t lam_sub[MAX_N];
        compute_lagrange_at_zero(om_sub, k, lam_sub);

        /* ATK-1a: Node 0 (c = 1) shifts D'_0 = D_0 + lam_0^{-1} * (P_s - P_v) */
        ec_aff_t D_frame[MAX_N];
        for (int j = 0; j < k; j++) D_frame[j] = D_hon[j];
        fq_t lam0_inv = fq_inv(lam_sub[0]);
        ec_aff_t delta_pt = ec_mul(lam0_inv, ec_sub_aff(P_s, P_v));
        D_frame[0] = ec_add_aff(D_hon[0], delta_pt);

        ec_aff_t p_out_frame = dslrs_deanonymize(dsig_paper.C2, D_frame, om_sub, k);
        if (ec_aff_eq(p_out_frame, P_v)) {
            atk1a_dslrs_framed++;
        }

        /* SF-DSLRS under exact same c = 1 framing attempt (N = 12 nodes available, node 0 corrupt) */
        sf_opener_share_t sf_shares[MAX_N];
        for (int j = 0; j < k + 1; j++) { /* k + 1 = 9 respondents: 1 corrupt + 8 honest */
            sf_dslrs_gen_share(&pp, j, sfsig1.C1, &rng, &sf_shares[j]);
        }
        /* Corrupt node 0 shifts D_0 to frame P_v and attempts random/forged DLEQ proof */
        fq_t sf_lam[MAX_N];
        compute_lagrange_at_zero(om_sub, k, sf_lam);
        sf_shares[0].D = ec_add_aff(sf_shares[0].D,
                                    ec_mul(fq_inv(sf_lam[0]), ec_sub_aff(P_s, P_v)));

        /* First test with only k=8 shares (1 corrupt + 7 honest): must blame node 0 & NEVER frame P_v! */
        ec_aff_t sf_p_out8;
        int blamed8 = 0;
        uint32_t blamed_om8 = 0;
        bool ok8 = sf_dslrs_deanonymize(&pp, sfsig1.C1, sfsig1.C2, sf_shares, k,
                                        &sf_p_out8, &blamed8, &blamed_om8);
        if (ok8 && ec_aff_eq(sf_p_out8, P_v)) {
            atk1a_sf_framed++;
        }
        if (!ok8 && blamed8 == 1 && blamed_om8 == pp.omega[0]) {
            atk1a_sf_blamed++;
        }
        /* With replacement share from 9th node (still within N=12), blames node 0 & extracts true P_s! */
        ec_aff_t sf_p_out9;
        int blamed9 = 0;
        uint32_t blamed_om9 = 0;
        bool ok9 = sf_dslrs_deanonymize(&pp, sfsig1.C1, sfsig1.C2, sf_shares, k + 1,
                                        &sf_p_out9, &blamed9, &blamed_om9);
        if (ok9 && ec_aff_eq(sf_p_out9, P_s) && blamed9 == 1 && blamed_om9 == pp.omega[0]) {
            atk1a_sf_recovered++;
        }

        /* ATK-1b: Zero-collusion accountability suppression (1 corrupt node adds random delta*G) */
        ec_aff_t D_supp[MAX_N];
        for (int j = 0; j < k; j++) D_supp[j] = D_hon[j];
        fq_t r_blind = csprng_fq_nonzero(&rng);
        D_supp[0] = ec_add_aff(D_hon[0], ec_mul(r_blind, SECP256K1_G));
        ec_aff_t p_out_supp = dslrs_deanonymize(dsig_paper.C2, D_supp, om_sub, k);
        if (!point_in_registry(&pp, p_out_supp)) {
            atk1b_dslrs_suppressed++;
        }
        sf_shares[0].D = ec_add_aff(ec_mul(pp.S_net_share[0], sfsig1.C1),
                                    ec_mul(r_blind, SECP256K1_G));
        ec_aff_t sf_p_supp;
        int blamed_s = 0;
        uint32_t blamed_oms = 0;
        bool oks = sf_dslrs_deanonymize(&pp, sfsig1.C1, sfsig1.C2, sf_shares, k + 1,
                                        &sf_p_supp, &blamed_s, &blamed_oms);
        if (!oks || !ec_aff_eq(sf_p_supp, P_s)) {
            atk1b_sf_suppressed++;
        }
        if (blamed_s == 1 && blamed_oms == pp.omega[0]) {
            atk1b_sf_blamed++;
        }

        /* --- ATK-2b: Duplicate-Member 1-User Ring (P_s, P_s, ..., P_s) of length n = 8 >= n_min --- */
        ec_aff_t L_dup[MAX_RING];
        for (int i = 0; i < n_ring; i++) L_dup[i] = P_s;
        dslrs_sig_t dsig_dup;
        if (dslrs_sign(msg1, 32, S_s, L_dup, n_ring, "SID_PROJECT_A", &pp, false, &rng, &dsig_dup) &&
            dslrs_verify(msg1, 32, &dsig_dup, &pp, false)) {
            atk2b_dslrs_paper_dupring_ok++;
        }
        sf_dslrs_sig_t sfsig_dup = sfsig1;
        for (int i = 0; i < n_ring; i++) sfsig_dup.L[i] = P_s;
        if (sf_dslrs_verify(msg1, 32, &sfsig_dup, &pp)) {
            atk2b_sf_dupring_ok++;
        }

        /* --- ATK-2c: Unreduced-Scalar Strong Malleability (x'_0 = x_0 + q) --- */
        dslrs_sig_t dsig_mal = dsig_paper;
        dsig_mal.x[0].q_multiple = 1;
        if (dslrs_verify(msg1, 32, &dsig_mal, &pp, false)) {
            atk2c_dslrs_malleable_ok++;
        }
        sf_dslrs_sig_t sfsig_mal = sfsig1;
        sfsig_mal.x[0].q_multiple = 1;
        if (sf_dslrs_verify(msg1, 32, &sfsig_mal, &pp)) {
            atk2c_sf_malleable_ok++;
        }

        /* --- ATK-3: Zero-Key Clinical-Trial Consent Revocation & State Rollback (§6.2) --- */
        /* Alice publishes v1 consent (msg1, dsig_paper) and updates to v2 (msg2, dsig_paper2) */
        dslrs_sig_t dsig_paper2, dsig_rev;
        dslrs_sign(msg2, 32, S_s, L_sub, n_ring, "SID_PROJECT_A", &pp, false, &rng, &dsig_paper2);
        const uint8_t *rev_lit = (const uint8_t *)"REV";
        dslrs_sign(rev_lit, 3, S_s, L_sub, n_ring, "SID_PROJECT_A", &pp, false, &rng, &dsig_rev);

        /* ATK-3a: Zero-key outsider Eve submits malleated (msg1, dsig_mal) to Revoke against (msg1, dsig_paper) */
        if (dslrs_link(&dsig_paper, msg1, 32, &dsig_mal, msg1, 32, &pp, false)) {
            atk3a_dslrs_self_revoke++;
        }
        /* ATK-3b: Zero-key outsider Eve replays historical v1 (msg1, dsig_paper) to Revoke active v2 (msg2, dsig_paper2) */
        if (dslrs_link(&dsig_paper2, msg2, 32, &dsig_paper, msg1, 32, &pp, false)) {
            atk3b_dslrs_rollback++;
        }
        /* ATK-3c: After Alice revokes with ('REV', dsig_rev) and re-consents v3, Eve replays ('REV', dsig_rev) */
        uint8_t msg3[32];
        csprng_bytes(&rng, msg3, 32);
        dslrs_sig_t dsig_paper3;
        dslrs_sign(msg3, 32, S_s, L_sub, n_ring, "SID_PROJECT_A", &pp, false, &rng, &dsig_paper3);
        if (dslrs_link(&dsig_paper3, msg3, 32, &dsig_rev, rev_lit, 3, &pp, false)) {
            atk3c_dslrs_rev_lockout++;
        }

        /* Repaired SF-DSLRS sequence-bound target-committed consent lifecycle */
        sf_consent_slot_t slot;
        memset(&slot, 0, sizeof(slot));

        sf_consent_payload_t p0, p1_upd, p2_rev, p3_rec;
        memset(&p0, 0, sizeof(p0));
        strcpy(p0.op, "PUB");
        strcpy(p0.sid, "SID_PROJECT_A");
        p0.seq = 0;
        memcpy(p0.body_hash, msg1, 32);
        uint8_t raw0[120];
        serialize_sf_consent(&p0, raw0);
        sf_dslrs_sig_t csig0;
        sf_dslrs_sign(raw0, 120, S_s, L_sub, n_ring, "SID_PROJECT_A", &pp, &rng, &csig0);
        bool pub_ok = sf_contract_publish(&slot, &p0, &csig0, &pp);

        /* Eve tries ATK-3a: self-replay or malleated csig0 on transition */
        sf_dslrs_sig_t csig0_mal = csig0;
        csig0_mal.x[0].q_multiple = 1;
        if (sf_contract_transition(&slot, &p0, &csig0, &pp) ||
            sf_contract_transition(&slot, &p0, &csig0_mal, &pp)) {
            atk3a_sf_self_revoke++;
        }

        /* Alice honestly updates to v2 (seq = 1) */
        memset(&p1_upd, 0, sizeof(p1_upd));
        strcpy(p1_upd.op, "UPD");
        strcpy(p1_upd.sid, "SID_PROJECT_A");
        p1_upd.seq = 1;
        memcpy(p1_upd.prev_digest, slot.tx_digest, 32);
        memcpy(p1_upd.body_hash, msg2, 32);
        uint8_t raw1[120];
        serialize_sf_consent(&p1_upd, raw1);
        sf_dslrs_sig_t csig1;
        sf_dslrs_sign(raw1, 120, S_s, L_sub, n_ring, "SID_PROJECT_A", &pp, &rng, &csig1);
        bool upd_ok = sf_contract_transition(&slot, &p1_upd, &csig1, &pp);

        /* Eve tries ATK-3b: replay historical (p0, csig0) against seq = 1 */
        if (sf_contract_transition(&slot, &p0, &csig0, &pp)) {
            atk3b_sf_rollback++;
        }

        /* Alice honestly revokes (seq = 2) and later re-consents (seq = 3) */
        memset(&p2_rev, 0, sizeof(p2_rev));
        strcpy(p2_rev.op, "REV");
        strcpy(p2_rev.sid, "SID_PROJECT_A");
        p2_rev.seq = 2;
        memcpy(p2_rev.prev_digest, slot.tx_digest, 32);
        uint8_t raw2[120];
        serialize_sf_consent(&p2_rev, raw2);
        sf_dslrs_sig_t csig2;
        sf_dslrs_sign(raw2, 120, S_s, L_sub, n_ring, "SID_PROJECT_A", &pp, &rng, &csig2);
        bool rev_ok = sf_contract_transition(&slot, &p2_rev, &csig2, &pp);

        memset(&p3_rec, 0, sizeof(p3_rec));
        strcpy(p3_rec.op, "RECONSENT");
        strcpy(p3_rec.sid, "SID_PROJECT_A");
        p3_rec.seq = 3;
        memcpy(p3_rec.prev_digest, slot.tx_digest, 32);
        memcpy(p3_rec.body_hash, msg3, 32);
        uint8_t raw3[120];
        serialize_sf_consent(&p3_rec, raw3);
        sf_dslrs_sig_t csig3;
        sf_dslrs_sign(raw3, 120, S_s, L_sub, n_ring, "SID_PROJECT_A", &pp, &rng, &csig3);
        bool rec_ok = sf_contract_transition(&slot, &p3_rec, &csig3, &pp);

        if (pub_ok && upd_ok && rev_ok && rec_ok && slot.status == CONSENT_VALID && slot.seq == 3) {
            atk3c_sf_owner_ok++;
        }
        /* Eve tries ATK-3c: replay historical (p2_rev, csig2) against active seq = 3 */
        if (sf_contract_transition(&slot, &p2_rev, &csig2, &pp)) {
            atk3c_sf_rev_lockout++;
        }

        /* --- ATK-4: Empirical Verification of Appendix A.5 Lemma 5 Reduction Collapse --- */
        fq_t a_ddh = csprng_fq_nonzero(&rng);
        fq_t b_ddh = csprng_fq_nonzero(&rng);
        fq_t c_rand = csprng_fq_nonzero(&rng);
        fq_t x_sim = csprng_fq_nonzero(&rng);

        ec_aff_t P_u_sim = ec_mul(a_ddh, SECP256K1_G);
        ec_aff_t P_v_sim = ec_mul(x_sim, SECP256K1_G);
        ec_aff_t B_ddh = ec_mul(b_ddh, SECP256K1_G);

        /* Case 1: Real DDH tuple Z = ab*G (Appendix A.5 lines 683-685) */
        ec_aff_t Z_real = ec_mul(fq_mul(a_ddh, b_ddh), SECP256K1_G);
        ec_aff_t Hp_u_real = B_ddh;
        ec_aff_t Hp_v_real = ec_mul(fq_inv(x_sim), Z_real);
        ec_aff_t I_u_real = ec_mul(a_ddh, Hp_u_real);
        ec_aff_t I_v_real = ec_mul(x_sim, Hp_v_real);
        if (!ec_aff_eq(P_u_sim, P_v_sim) && ec_aff_eq(I_u_real, I_v_real) && ec_aff_eq(I_u_real, Z_real)) {
            atk4_ddh_keyimage_collision++;
        }

        /* Case 2: Random tuple Z = c*G (c != ab): B knows S_net, encrypts P_u (or P_v) while setting I_scope = Z */
        ec_aff_t Z_rand = ec_mul(c_rand, SECP256K1_G);
        ec_aff_t Hp_v_rand = ec_mul(fq_inv(x_sim), Z_rand);
        ec_aff_t I_u_true = ec_mul(a_ddh, B_ddh);
        ec_aff_t I_v_true = ec_mul(x_sim, Hp_v_rand); /* == Z_rand */
        fq_t r_d = csprng_fq_nonzero(&rng);
        ec_aff_t C1_sim = ec_mul(r_d, SECP256K1_G);
        /* Whether B encrypts P_u or P_v in C2_sim, check if (I_scope=Z_rand, C1_sim, C2_sim) matches a single user! */
        ec_aff_t C2_if_u = ec_add_aff(P_u_sim, ec_mul(r_d, pp.P_net));
        ec_aff_t dec_u = ec_sub_aff(C2_if_u, ec_mul(pp.S_net, C1_sim));
        /* dec_u == P_u_sim, yet Z_rand == I_v_true != I_u_true -> impossible hybrid outside Sign! */
        if (ec_aff_eq(dec_u, P_u_sim) && ec_aff_eq(Z_rand, I_v_true) && !ec_aff_eq(Z_rand, I_u_true)) {
            atk4_rand_witness_mismatch++;
        }

        /* Repaired SF-DSLRS Cross-Scope Unlinkability empirical distinguisher test */
        int b_bit = (int)(csprng_u32(&rng) & 1U);
        fq_t sk_chal = (b_bit == 0) ? S_s : pp.user_sk[v_user];
        ec_aff_t L_both[MAX_RING];
        bool used_b[MAX_K] = {false};
        used_b[s_user] = true;
        used_b[v_user] = true;
        L_both[0] = P_s;
        L_both[1] = P_v;
        int cb = 2;
        while (cb < n_ring) {
            int cand = (int)(csprng_u32(&rng) % (uint32_t)K);
            if (!used_b[cand]) { used_b[cand] = true; L_both[cb++] = pp.registry[cand]; }
        }
        sf_dslrs_sig_t csu_s1, csu_s2;
        sf_dslrs_sign(msg1, 32, S_s, L_both, n_ring, "SID_PROJECT_A", &pp, &rng, &csu_s1);
        sf_dslrs_sign(msg1, 32, sk_chal, L_both, n_ring, "SID_PROJECT_B", &pp, &rng, &csu_s2);
        /* Simple parity-correlation distinguisher over compressed (I_scope_1, I_scope_2, C2_2) */
        uint8_t e1[33], e2[33], ec2[33];
        ec_encode_compressed(csu_s1.I_scope, e1);
        ec_encode_compressed(csu_s2.I_scope, e2);
        ec_encode_compressed(csu_s2.C2, ec2);
        sha256_ctx_t dc;
        sha256_init(&dc);
        sha256_update(&dc, e1, 33);
        sha256_update(&dc, e2, 33);
        sha256_update(&dc, ec2, 33);
        uint8_t ddig[32];
        sha256_final(&dc, ddig);
        int b_guess = (int)(ddig[0] & 1U);
        if (b_guess == b_bit) sf_csu_same_guess_hits++;
    }

    double adv_csu = ((double)sf_csu_same_guess_hits / (double)TRIALS) - 0.5;
    if (adv_csu < 0.0) adv_csu = -adv_csu;

    printf("\n=== 1,000-Trial Empirical Falsification & Repair Summary ===\n");
    printf("Full-ring DSLRS.py honest Verify (100 trials) : %d / 100\n", dslrs_full_honest_ok);
    printf("ATK-1a Single-Opener Framing (DSLRS vs SF)    : %d/%d vs %d/%d (Blamed: %d/%d, Recovered w/ 9th: %d/%d)\n",
           atk1a_dslrs_framed, TRIALS, atk1a_sf_framed, TRIALS, atk1a_sf_blamed, TRIALS, atk1a_sf_recovered, TRIALS);
    printf("ATK-1b Single-Opener Suppression (DSLRS vs SF): %d/%d vs %d/%d (Blamed: %d/%d)\n",
           atk1b_dslrs_suppressed, TRIALS, atk1b_sf_suppressed, TRIALS, atk1b_sf_blamed, TRIALS);
    printf("ATK-2a Ad-Hoc Sub-Ring Completeness (n=8<32)  : DSLRS.py %d/%d vs SF-DSLRS %d/%d\n",
           atk2a_dslrs_py_subring_ok, TRIALS, atk2a_sf_subring_ok, TRIALS);
    printf("ATK-2b Duplicate 1-User Ring Accepted         : DSLRS Alg.2 %d/%d vs SF-DSLRS %d/%d\n",
           atk2b_dslrs_paper_dupring_ok, TRIALS, atk2b_sf_dupring_ok, TRIALS);
    printf("ATK-2c Unreduced-Scalar Malleability (x0+q)   : DSLRS %d/%d vs SF-DSLRS %d/%d\n",
           atk2c_dslrs_malleable_ok, TRIALS, atk2c_sf_malleable_ok, TRIALS);
    printf("ATK-3a Zero-Key Self/Malleated Revoke (§6.2)  : DSLRS %d/%d vs SF-DSLRS %d/%d\n",
           atk3a_dslrs_self_revoke, TRIALS, atk3a_sf_self_revoke, TRIALS);
    printf("ATK-3b Zero-Key Historical Consent Rollback   : DSLRS %d/%d vs SF-DSLRS %d/%d\n",
           atk3b_dslrs_rollback, TRIALS, atk3b_sf_rollback, TRIALS);
    printf("ATK-3c Zero-Key Permanent 'REV' Lockout       : DSLRS %d/%d vs SF-DSLRS %d/%d (Owner lifecycle: %d/%d)\n",
           atk3c_dslrs_rev_lockout, TRIALS, atk3c_sf_rev_lockout, TRIALS, atk3c_sf_owner_ok, TRIALS);
    printf("ATK-4  Lemma 5 Real-DDH Cross-User Collision  : %d/%d (Random-tuple hybrid mismatch: %d/%d)\n",
           atk4_ddh_keyimage_collision, TRIALS, atk4_rand_witness_mismatch, TRIALS);
    printf("SF-DSLRS Same-Scope Link / Cross-Scope FP     : %d/%d / %d/%d (Empirical Adv^CSU = %.4f)\n",
           sf_same_scope_link_ok, TRIALS, sf_cross_scope_link_fp, TRIALS, adv_csu);

    /* =========================================================================
     * 10. Same-Machine Latency & Wire-Size Microbenchmarks (n in {8, 16, 32})
     *     100 iterations per ring size, N = 12, k = 8 (matching Table 3)
     * ========================================================================= */
    const int RINGS[3] = {8, 16, 32};
    const int BENCH_ITERS = 100;

    double dslrs_sign_mean[3], dslrs_sign_med[3];
    double dslrs_ver_mean[3],  dslrs_ver_med[3];
    double dslrs_link_mean[3], dslrs_link_med[3];
    double dslrs_dean_mean[3], dslrs_dean_med[3];

    double sf_sign_mean[3], sf_sign_med[3];
    double sf_ver_mean[3],  sf_ver_med[3];
    double sf_link_mean[3], sf_link_med[3];
    double sf_shgen_mean[3], sf_shgen_med[3];
    double sf_dean_mean[3], sf_dean_med[3];

    int dslrs_sig_bytes[3], sf_sig_bytes[3];

    for (int ri = 0; ri < 3; ri++) {
        int n = RINGS[ri];
        dslrs_sig_bytes[ri] = 97 * n + 196; /* (n+4)*33 + (2n+2)*32 */
        sf_sig_bytes[ri]    = 97 * n + 163; /* (n+3)*33 + (2n+2)*32 (drops redundant P_net) */

        double t_ds[100], t_dv[100], t_dl[100], t_dd[100];
        double t_ss[100], t_sv[100], t_sl[100], t_sg[100], t_sd[100];

        for (int it = 0; it < BENCH_ITERS; it++) {
            int su = it % K;
            fq_t sk = pp.user_sk[su];
            ec_aff_t L_b[MAX_RING];
            sample_subring(&pp, su, n, &rng, L_b);
            uint8_t mb1[32], mb2[32];
            csprng_bytes(&rng, mb1, 32);
            csprng_bytes(&rng, mb2, 32);

            dslrs_sig_t ds1, ds2;
            dslrs_sign(mb2, 32, sk, L_b, n, "SID_PROJECT_A", &pp, false, &rng, &ds2);

            LARGE_INTEGER t0, t1;
            QueryPerformanceCounter(&t0);
            dslrs_sign(mb1, 32, sk, L_b, n, "SID_PROJECT_A", &pp, false, &rng, &ds1);
            QueryPerformanceCounter(&t1);
            t_ds[it] = (double)(t1.QuadPart - t0.QuadPart) * 1000.0 / (double)freq.QuadPart;

            QueryPerformanceCounter(&t0);
            volatile bool dv_ok = dslrs_verify(mb1, 32, &ds1, &pp, false);
            QueryPerformanceCounter(&t1);
            (void)dv_ok;
            t_dv[it] = (double)(t1.QuadPart - t0.QuadPart) * 1000.0 / (double)freq.QuadPart;

            QueryPerformanceCounter(&t0);
            volatile bool dl_ok = dslrs_link(&ds1, mb1, 32, &ds2, mb2, 32, &pp, false);
            QueryPerformanceCounter(&t1);
            (void)dl_ok;
            t_dl[it] = (double)(t1.QuadPart - t0.QuadPart) * 1000.0 / (double)freq.QuadPart;

            uint32_t om_b[MAX_N];
            ec_aff_t D_b[MAX_N];
            for (int j = 0; j < k; j++) {
                om_b[j] = pp.omega[j];
                D_b[j] = ec_mul(pp.S_net_share[j], ds1.C1);
            }
            QueryPerformanceCounter(&t0);
            volatile ec_aff_t dp_out = dslrs_deanonymize(ds1.C2, D_b, om_b, k);
            QueryPerformanceCounter(&t1);
            (void)dp_out;
            t_dd[it] = (double)(t1.QuadPart - t0.QuadPart) * 1000.0 / (double)freq.QuadPart;

            /* SF-DSLRS */
            sf_dslrs_sig_t ss1, ss2;
            sf_dslrs_sign(mb2, 32, sk, L_b, n, "SID_PROJECT_A", &pp, &rng, &ss2);

            QueryPerformanceCounter(&t0);
            sf_dslrs_sign(mb1, 32, sk, L_b, n, "SID_PROJECT_A", &pp, &rng, &ss1);
            QueryPerformanceCounter(&t1);
            t_ss[it] = (double)(t1.QuadPart - t0.QuadPart) * 1000.0 / (double)freq.QuadPart;

            QueryPerformanceCounter(&t0);
            volatile bool sv_ok = sf_dslrs_verify(mb1, 32, &ss1, &pp);
            QueryPerformanceCounter(&t1);
            (void)sv_ok;
            t_sv[it] = (double)(t1.QuadPart - t0.QuadPart) * 1000.0 / (double)freq.QuadPart;

            QueryPerformanceCounter(&t0);
            volatile bool sl_ok = sf_dslrs_link(&ss1, mb1, 32, &ss2, mb2, 32, &pp);
            QueryPerformanceCounter(&t1);
            (void)sl_ok;
            t_sl[it] = (double)(t1.QuadPart - t0.QuadPart) * 1000.0 / (double)freq.QuadPart;

            sf_opener_share_t sh_b[MAX_N];
            QueryPerformanceCounter(&t0);
            sf_dslrs_gen_share(&pp, 0, ss1.C1, &rng, &sh_b[0]);
            QueryPerformanceCounter(&t1);
            t_sg[it] = (double)(t1.QuadPart - t0.QuadPart) * 1000.0 / (double)freq.QuadPart;
            for (int j = 1; j < k; j++) {
                sf_dslrs_gen_share(&pp, j, ss1.C1, &rng, &sh_b[j]);
            }

            ec_aff_t sp_out;
            int bcnt = 0;
            uint32_t bom = 0;
            QueryPerformanceCounter(&t0);
            volatile bool sd_ok = sf_dslrs_deanonymize(&pp, ss1.C1, ss1.C2, sh_b, k, &sp_out, &bcnt, &bom);
            QueryPerformanceCounter(&t1);
            (void)sd_ok;
            t_sd[it] = (double)(t1.QuadPart - t0.QuadPart) * 1000.0 / (double)freq.QuadPart;
        }

        double *arrs[9] = {t_ds, t_dv, t_dl, t_dd, t_ss, t_sv, t_sl, t_sg, t_sd};
        double means[9] = {0}, meds[9] = {0};
        for (int a = 0; a < 9; a++) {
            for (int it = 0; it < BENCH_ITERS; it++) means[a] += arrs[a][it];
            means[a] /= (double)BENCH_ITERS;
            qsort(arrs[a], BENCH_ITERS, sizeof(double), cmp_double);
            meds[a] = 0.5 * (arrs[a][49] + arrs[a][50]);
        }
        dslrs_sign_mean[ri] = means[0]; dslrs_sign_med[ri] = meds[0];
        dslrs_ver_mean[ri]  = means[1]; dslrs_ver_med[ri]  = meds[1];
        dslrs_link_mean[ri] = means[2]; dslrs_link_med[ri] = meds[2];
        dslrs_dean_mean[ri] = means[3]; dslrs_dean_med[ri] = meds[3];

        sf_sign_mean[ri]  = means[4]; sf_sign_med[ri]  = meds[4];
        sf_ver_mean[ri]   = means[5]; sf_ver_med[ri]   = meds[5];
        sf_link_mean[ri]  = means[6]; sf_link_med[ri]  = meds[6];
        sf_shgen_mean[ri] = means[7]; sf_shgen_med[ri] = meds[7];
        sf_dean_mean[ri]  = means[8]; sf_dean_med[ri]  = meds[8];

        printf("\n[Ring n=%2d] DSLRS Sign=%.3f ms Verify=%.3f ms Link=%.3f ms Dean(unverif)=%.3f ms (%d B)\n",
               n, dslrs_sign_mean[ri], dslrs_ver_mean[ri], dslrs_link_mean[ri], dslrs_dean_mean[ri], dslrs_sig_bytes[ri]);
        printf("[Ring n=%2d] SF    Sign=%.3f ms Verify=%.3f ms Link=%.3f ms ShareGen=%.3f ms Dean(8xDLEQ)=%.3f ms (%d B)\n",
               n, sf_sign_mean[ri], sf_ver_mean[ri], sf_link_mean[ri], sf_shgen_mean[ri], sf_dean_mean[ri], sf_sig_bytes[ri]);
    }

    /* Write machine-readable JSON results */
    FILE *fp = fopen("benchmark_results.json", "wb");
    if (!fp) {
        fprintf(stderr, "ERROR: cannot write benchmark_results.json\n");
        return 1;
    }
    fprintf(fp, "{\n");
    fprintf(fp, "  \"machine\": \"AMD Ryzen TR 7960X\",\n");
    fprintf(fp, "  \"cpu\": \"AMD Ryzen Threadripper 7960X 24C/48T\",\n");
    fprintf(fp, "  \"compiler\": \"Clang 22.1.0 -O3 -std=c11 -Wall -Wextra -Werror\",\n");
    fprintf(fp, "  \"curve\": \"secp256k1 (256-bit prime field F_p and prime-order subgroup Z_q)\",\n");
    fprintf(fp, "  \"trials\": %d,\n", TRIALS);
    fprintf(fp, "  \"params\": {\"K\": %d, \"N\": %d, \"k\": %d, \"n_min\": %d, \"n_trial\": %d},\n", K, N, k, n_min, n_ring);
    fprintf(fp, "  \"falsification_and_repair\": {\n");
    fprintf(fp, "    \"dslrs_full_ring_honest_100\": %d,\n", dslrs_full_honest_ok);
    fprintf(fp, "    \"sf_subring_honest_1000\": %d,\n", sf_subring_honest_ok);
    fprintf(fp, "    \"sf_same_scope_link_1000\": %d,\n", sf_same_scope_link_ok);
    fprintf(fp, "    \"sf_cross_scope_link_fp_1000\": %d,\n", sf_cross_scope_link_fp);
    fprintf(fp, "    \"atk1a_single_opener_framing\": {\"dslrs\": %d, \"sf_dslrs\": %d, \"sf_blamed\": %d, \"sf_recovered_9th\": %d},\n",
            atk1a_dslrs_framed, atk1a_sf_framed, atk1a_sf_blamed, atk1a_sf_recovered);
    fprintf(fp, "    \"atk1b_single_opener_suppression\": {\"dslrs\": %d, \"sf_dslrs\": %d, \"sf_blamed\": %d},\n",
            atk1b_dslrs_suppressed, atk1b_sf_suppressed, atk1b_sf_blamed);
    fprintf(fp, "    \"atk2a_adhoc_subring_completeness\": {\"dslrs_py\": %d, \"sf_dslrs\": %d},\n",
            atk2a_dslrs_py_subring_ok, atk2a_sf_subring_ok);
    fprintf(fp, "    \"atk2b_duplicate_1user_ring_accepted\": {\"dslrs_alg2\": %d, \"sf_dslrs\": %d},\n",
            atk2b_dslrs_paper_dupring_ok, atk2b_sf_dupring_ok);
    fprintf(fp, "    \"atk2c_unreduced_scalar_malleability\": {\"dslrs\": %d, \"sf_dslrs\": %d},\n",
            atk2c_dslrs_malleable_ok, atk2c_sf_malleable_ok);
    fprintf(fp, "    \"atk3a_zerokey_self_revoke\": {\"dslrs_sec62\": %d, \"sf_dslrs\": %d},\n",
            atk3a_dslrs_self_revoke, atk3a_sf_self_revoke);
    fprintf(fp, "    \"atk3b_zerokey_consent_rollback\": {\"dslrs_sec62\": %d, \"sf_dslrs\": %d},\n",
            atk3b_dslrs_rollback, atk3b_sf_rollback);
    fprintf(fp, "    \"atk3c_zerokey_rev_lockout\": {\"dslrs_sec62\": %d, \"sf_dslrs\": %d, \"sf_owner_lifecycle_ok\": %d},\n",
            atk3c_dslrs_rev_lockout, atk3c_sf_rev_lockout, atk3c_sf_owner_ok);
    fprintf(fp, "    \"atk4_lemma5_reduction_collapse\": {\"real_ddh_cross_user_collision\": %d, \"rand_tuple_witness_mismatch\": %d, \"sf_empirical_adv_csu\": %.6f}\n",
            atk4_ddh_keyimage_collision, atk4_rand_witness_mismatch, adv_csu);
    fprintf(fp, "  },\n");
    fprintf(fp, "  \"benchmarks_ms_100_iters\": {\n");
    for (int ri = 0; ri < 3; ri++) {
        fprintf(fp, "    \"n_%d\": {\n", RINGS[ri]);
        fprintf(fp, "      \"dslrs_sig_bytes\": %d,\n", dslrs_sig_bytes[ri]);
        fprintf(fp, "      \"sf_dslrs_sig_bytes\": %d,\n", sf_sig_bytes[ri]);
        fprintf(fp, "      \"sf_opener_share_bytes\": 101,\n");
        fprintf(fp, "      \"dslrs_c11\": {\"sign_mean\": %.4f, \"sign_median\": %.4f, \"verify_mean\": %.4f, \"verify_median\": %.4f, \"link_mean\": %.4f, \"link_median\": %.4f, \"dean_unverif_mean\": %.4f, \"dean_unverif_median\": %.4f},\n",
                dslrs_sign_mean[ri], dslrs_sign_med[ri], dslrs_ver_mean[ri], dslrs_ver_med[ri],
                dslrs_link_mean[ri], dslrs_link_med[ri], dslrs_dean_mean[ri], dslrs_dean_med[ri]);
        fprintf(fp, "      \"sf_dslrs_c11\": {\"sign_mean\": %.4f, \"sign_median\": %.4f, \"verify_mean\": %.4f, \"verify_median\": %.4f, \"link_mean\": %.4f, \"link_median\": %.4f, \"share_gen_mean\": %.4f, \"share_gen_median\": %.4f, \"dean_8xdleq_mean\": %.4f, \"dean_8xdleq_median\": %.4f}\n",
                sf_sign_mean[ri], sf_sign_med[ri], sf_ver_mean[ri], sf_ver_med[ri],
                sf_link_mean[ri], sf_link_med[ri], sf_shgen_mean[ri], sf_shgen_med[ri],
                sf_dean_mean[ri], sf_dean_med[ri]);
        fprintf(fp, "    }%s\n", (ri < 2) ? "," : "");
    }
    fprintf(fp, "  }\n");
    fprintf(fp, "}\n");
    fclose(fp);
    printf("\nSaved benchmark_results.json successfully.\n");
    return 0;
}
