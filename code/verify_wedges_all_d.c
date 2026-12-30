/* Zero-libm strict C99 exact integer/rational certifier for:
 * All-Dimension Polya Inequalities for Solid Spherical Wedges.
 *
 * Uses pure 256-bit unsigned integer arithmetic (uint64_t[4], no __int128,
 * no math.h, no -lm) to certify:
 *   1. Intermediate frequency [7, 16] (90 subintervals [i/10, (i+1)/10])
 *      for d = 3, 4, 5, 6 with strict certified ratios above 1.0.
 *   2. Small-frequency boundary check at z = 7 for d = 4, 5, 6.
 *   3. Large-frequency overlap check at z = 16 for d = 4, 5, 6.
 *   4. Paired sabotage controls (--sabotage) asserting valid control passes
 *      and tampered mutants fail cleanly.
 */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    uint64_t w[4]; /* little-endian 256-bit unsigned integer */
} u256;

static u256 u256_from_u64(uint64_t x) {
    u256 r;
    r.w[0] = x;
    r.w[1] = 0;
    r.w[2] = 0;
    r.w[3] = 0;
    return r;
}

static int u256_cmp(u256 a, u256 b) {
    for (int i = 3; i >= 0; --i) {
        if (a.w[i] < b.w[i]) return -1;
        if (a.w[i] > b.w[i]) return 1;
    }
    return 0;
}

static u256 u256_add(u256 a, u256 b) {
    u256 r;
    uint64_t carry = 0;
    for (int i = 0; i < 4; ++i) {
        uint64_t s1 = a.w[i] + b.w[i];
        uint64_t c1 = (s1 < a.w[i]) ? 1ULL : 0ULL;
        uint64_t s2 = s1 + carry;
        uint64_t c2 = (s2 < s1) ? 1ULL : 0ULL;
        r.w[i] = s2;
        carry = c1 + c2;
    }
    if (carry != 0) {
        fprintf(stderr, "u256 overflow in add\n");
        exit(2);
    }
    return r;
}

static void mul64_128(uint64_t a, uint64_t b, uint64_t *lo, uint64_t *hi) {
    uint64_t a0 = a & 0xffffffffULL;
    uint64_t a1 = a >> 32;
    uint64_t b0 = b & 0xffffffffULL;
    uint64_t b1 = b >> 32;
    uint64_t p00 = a0 * b0;
    uint64_t p01 = a0 * b1;
    uint64_t p10 = a1 * b0;
    uint64_t p11 = a1 * b1;
    uint64_t mid = (p00 >> 32) + (p01 & 0xffffffffULL) + (p10 & 0xffffffffULL);
    *lo = (p00 & 0xffffffffULL) | (mid << 32);
    *hi = p11 + (p01 >> 32) + (p10 >> 32) + (mid >> 32);
}

static u256 u256_mul_u64(u256 a, uint64_t b) {
    u256 r = u256_from_u64(0);
    uint64_t carry = 0;
    for (int i = 0; i < 4; ++i) {
        uint64_t lo = 0, hi = 0;
        mul64_128(a.w[i], b, &lo, &hi);
        uint64_t s1 = lo + carry;
        uint64_t c1 = (s1 < lo) ? 1ULL : 0ULL;
        r.w[i] = s1;
        carry = hi + c1;
    }
    if (carry != 0) {
        fprintf(stderr, "u256 overflow in mul_u64\n");
        exit(2);
    }
    return r;
}

static u256 u256_pow_u64(uint64_t base, int exp) {
    u256 r = u256_from_u64(1);
    for (int i = 0; i < exp; ++i) {
        r = u256_mul_u64(r, base);
    }
    return r;
}

static void u256_print_hex(u256 x) {
    printf("0x%016" PRIx64 "%016" PRIx64 "%016" PRIx64 "%016" PRIx64,
           x.w[3], x.w[2], x.w[1], x.w[0]);
}

/* Return smallest m in [0, 200000] such that (m / 10000)^3 >= num / den.
 * That is, m^3 * den >= num * 10000^3. */
static uint64_t upper_cuberoot_10000(uint64_t num, uint64_t den) {
    uint64_t lo = 0;
    uint64_t hi = 200000ULL;
    u256 rhs = u256_mul_u64(u256_pow_u64(10000ULL, 3), num);
    u256 hi3 = u256_mul_u64(u256_pow_u64(hi, 3), den);
    if (u256_cmp(hi3, rhs) < 0) {
        fprintf(stderr, "upper_cuberoot_10000 bracket too small\n");
        exit(2);
    }
    while (hi - lo > 1ULL) {
        uint64_t mid = (lo + hi) / 2ULL;
        u256 lhs = u256_mul_u64(u256_pow_u64(mid, 3), den);
        if (u256_cmp(lhs, rhs) < 0) {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    return hi;
}

/* Verify [7, 16] exact rational interval bound for dimension d in {3,4,5,6}.
 * z = i / 10 for i = 70..159; right endpoint z_next = (i + 1) / 10.
 * Scale for L_j is D = 1000000 (10^6):
 *   z = i * 100000 / 10^6
 *   c * r = (89/100) * (m/10000) = 89 * m / 10^6
 *   h = (p - 1)/2 = (p - 1) * 500000 / 10^6
 * Note D^p = 10^(6p) fits easily for p=2..5 inside u256 (max ~ 1.15e77).
 * I_p upper bound:
 *   d=3 (p=2): I_2 = 2/(9*pi) <= 2/(9 * 3.1415) = 20000 / 282735 = 4000 / 56547
 *   d=4 (p=3): I_3 = 3/64
 *   d=5 (p=4): I_4 = 8/(75*pi) <= 8/(75 * 3.1415) = 80000 / 2356125 = 640 / 18849
 *   d=6 (p=5): I_5 = 5/192
 */
static int certify_intermediate_dim(int d, uint64_t c_num, uint64_t req_num_100000, int verbose) {
    int p = d - 1;
    uint64_t I_num = 0, I_den = 1;
    if (d == 3) { I_num = 4000ULL; I_den = 56547ULL; }
    else if (d == 4) { I_num = 3ULL; I_den = 64ULL; }
    else if (d == 5) { I_num = 640ULL; I_den = 18849ULL; }
    else if (d == 6) { I_num = 5ULL; I_den = 192ULL; }
    else return 0;

    const uint64_t D = 1000000ULL;
    u256 min_lhs = u256_from_u64(0);
    u256 min_rhs = u256_from_u64(1);
    int min_i = -1;

    for (int i = 70; i <= 159; ++i) {
        u256 sum_prod = u256_from_u64(0);
        for (int j = 0; j < 5; ++j) {
            uint64_t w = (uint64_t)(4 * j + 1);
            uint64_t t_num = w * w * (uint64_t)i;
            uint64_t r_10000 = upper_cuberoot_10000(t_num, 10ULL);
            uint64_t z_scaled = (uint64_t)i * 100000ULL;
            uint64_t sub_scaled = c_num * r_10000 + (uint64_t)(p - 1) * 500000ULL;
            if (z_scaled > sub_scaled) {
                uint64_t L_scaled = z_scaled - sub_scaled;
                u256 term = u256_from_u64(1);
                for (int m = 0; m < p; ++m) {
                    term = u256_mul_u64(term, L_scaled + (uint64_t)m * D);
                }
                sum_prod = u256_add(sum_prod, term);
            }
        }
        /* Compare sum_prod / 10^(6p) against (req_num_100000 / 100000) * (I_num / I_den) * ((i+1)/10)^d */
        /* i.e., sum_prod * 100000 * I_den * 10^d  vs  req_num_100000 * I_num * (i+1)^d * 10^(6p) */
        u256 lhs_base = u256_mul_u64(sum_prod, I_den);
        lhs_base = u256_mul_u64(lhs_base, 100000ULL);
        for (int k = 0; k < d; ++k) {
            lhs_base = u256_mul_u64(lhs_base, 10ULL);
        }

        u256 rhs_base = u256_mul_u64(u256_pow_u64((uint64_t)(i + 1), d), I_num);
        for (int k = 0; k < 6 * p; ++k) {
            rhs_base = u256_mul_u64(rhs_base, 10ULL);
        }

        u256 rhs_req = u256_mul_u64(rhs_base, req_num_100000);
        if (u256_cmp(lhs_base, rhs_req) <= 0) {
            if (verbose) {
                fprintf(stderr, "FAIL intermediate d=%d at i=%d\n", d, i);
            }
            return 0;
        }
        /* Track tightest margin via ratio sum / target at 1e-6 resolution (lhs_base already carries 10^5) */
        if (min_i < 0) {
            min_lhs = lhs_base;
            min_rhs = rhs_base;
            min_i = i;
        } else {
            uint64_t lo_r = 0, hi_r = 5000000ULL;
            u256 lhs_10 = u256_mul_u64(lhs_base, 10ULL);
            while (hi_r - lo_r > 1ULL) {
                uint64_t mid = (lo_r + hi_r) / 2ULL;
                u256 v = u256_mul_u64(rhs_base, mid);
                if (u256_cmp(lhs_10, v) < 0) hi_r = mid;
                else lo_r = mid;
            }
            uint64_t cur_lo = 0, cur_hi = 5000000ULL;
            u256 min_10 = u256_mul_u64(min_lhs, 10ULL);
            while (cur_hi - cur_lo > 1ULL) {
                uint64_t mid = (cur_lo + cur_hi) / 2ULL;
                u256 v = u256_mul_u64(min_rhs, mid);
                if (u256_cmp(min_10, v) < 0) cur_hi = mid;
                else cur_lo = mid;
            }
            if (lo_r < cur_lo) {
                min_lhs = lhs_base;
                min_rhs = rhs_base;
                min_i = i;
            }
        }
    }

    if (verbose) {
        uint64_t lo_r = 0, hi_r = 500000ULL;
        while (hi_r - lo_r > 1ULL) {
            uint64_t mid = (lo_r + hi_r) / 2ULL;
            u256 v = u256_mul_u64(min_rhs, mid);
            if (u256_cmp(min_lhs, v) < 0) hi_r = mid;
            else lo_r = mid;
        }
        printf("  [PASS] d=%d [7, 16] exact 90-interval check: min_i=%d (z=%.1f..%.1f), certified_ratio >= %.5f (req > %.5f), digest=",
               d, min_i, min_i / 10.0, (min_i + 1) / 10.0,
               (double)lo_r / 100000.0, (double)req_num_100000 / 100000.0);
        u256_print_hex(min_lhs);
        printf("\n");
    }
    return 1;
}

static int certify_small_z_boundaries(int verbose) {
    /* Verify L_ub * (2*L_ub + d) > 49 and P_p(L_ub)^2 > I_ub^2 * T_ub^d for d=4,5,6 */
    struct { int d; uint64_t L_num; uint64_t L_den; uint64_t I_num; uint64_t I_den; } cases[3] = {
        {4, 41ULL, 10ULL, 3ULL, 64ULL},
        {5, 39ULL, 10ULL, 8ULL, 225ULL},
        {6, 37ULL, 10ULL, 5ULL, 192ULL}
    };
    for (int idx = 0; idx < 3; ++idx) {
        int d = cases[idx].d;
        int p = d - 1;
        uint64_t Ln = cases[idx].L_num;
        uint64_t Ld = cases[idx].L_den;
        uint64_t T_num = Ln * (2ULL * Ln + (uint64_t)d * Ld);
        uint64_t T_den = Ld * Ld;
        if (T_num <= 49ULL * T_den) {
            if (verbose) fprintf(stderr, "FAIL small-z L_ub d=%d\n", d);
            return 0;
        }
        /* P_p(Ln/Ld) = prod_{m=0}^{p-1} (Ln + m*Ld) / Ld^p */
        u256 P_num = u256_from_u64(1);
        for (int m = 0; m < p; ++m) {
            P_num = u256_mul_u64(P_num, Ln + (uint64_t)m * Ld);
        }
        /* P_num^2 / Ld^(2p) > I_num^2 / I_den^2 * T_num^d / T_den^d */
        /* Since T_den = Ld^2, T_den^d = Ld^(2d) = Ld^(2p + 2), so multiply P_num^2 by Ld^2 * I_den^2 */
        u256 P_sq = u256_from_u64(0);
        /* P_num fits in 64 bits for d <= 6 (<= 41*51*61*71*81 = 7.3e8) */
        if (P_num.w[1] != 0 || P_num.w[2] != 0 || P_num.w[3] != 0) return 0;
        P_sq = u256_mul_u64(P_num, P_num.w[0]);
        u256 lhs = u256_mul_u64(u256_mul_u64(P_sq, Ld * Ld), cases[idx].I_den * cases[idx].I_den);
        u256 rhs = u256_mul_u64(u256_pow_u64(T_num, d), cases[idx].I_num * cases[idx].I_num);
        if (u256_cmp(lhs, rhs) <= 0) {
            if (verbose) fprintf(stderr, "FAIL small-z endpoint d=%d\n", d);
            return 0;
        }
        if (verbose) {
            printf("  [PASS] d=%d z<=7 endpoint: L_ub=%" PRIu64 "/%" PRIu64 ", P^2*Ld^2*Iden^2=",
                   d, Ln, Ld);
            u256_print_hex(lhs);
            printf(" > target\n");
        }
    }
    return 1;
}

static int certify_large_z_boundaries(int verbose) {
    /* Verify (317/50)^3 < 256 and Phi_d(16) > 0 for d=4,5,6 using X(1/4)/16 >= 545/634 */
    u256 r3 = u256_pow_u64(317ULL, 3);
    u256 rhs256 = u256_mul_u64(u256_pow_u64(50ULL, 3), 256ULL);
    if (u256_cmp(r3, rhs256) >= 0) return 0;

    /* 3*(545/634)^p - 1 > 8 * C_p * (1/256 + I_pm2_ub / 16)
     * C_p = p*(p^2-1)/24:
     *   d=4 (p=3): C=1,   I_1=1/8    => 8*C*(1/256 + 1/128) = 3/32
     *   d=5 (p=4): C=5/2, I_2<=2/27  => 8*C*(1/256 + 1/216) = 20*(1/256 + 1/216) = 5/64 + 5/54 = 295/1728
     *   d=6 (p=5): C=5,   I_3=3/64   => 8*C*(1/256 + 3/1024) = 40*(7/1024) = 35/128
     */
    struct { int d; int p; uint64_t def_num; uint64_t def_den; } cases[3] = {
        {4, 3, 3ULL, 32ULL},
        {5, 4, 295ULL, 1728ULL},
        {6, 5, 35ULL, 128ULL}
    };
    for (int idx = 0; idx < 3; ++idx) {
        int d = cases[idx].d;
        int p = cases[idx].p;
        u256 p545 = u256_pow_u64(545ULL, p);
        u256 p634 = u256_pow_u64(634ULL, p);
        u256 lhs = u256_mul_u64(u256_mul_u64(p545, 3ULL), cases[idx].def_den);
        u256 rhs = u256_mul_u64(p634, cases[idx].def_den + cases[idx].def_num);
        if (u256_cmp(lhs, rhs) <= 0) {
            if (verbose) fprintf(stderr, "FAIL large-z z>=16 d=%d\n", d);
            return 0;
        }
        if (verbose) {
            printf("  [PASS] d=%d z>=16 surplus threshold: 3*(545/634)^%d > 1 + %" PRIu64 "/%" PRIu64 "\n",
                   d, p, cases[idx].def_num, cases[idx].def_den);
        }
    }
    return 1;
}

static int run_control_all(int verbose) {
    if (!certify_intermediate_dim(3, 89ULL, 112252ULL, verbose)) return 0;
    if (!certify_intermediate_dim(4, 89ULL, 117859ULL, verbose)) return 0;
    if (!certify_intermediate_dim(5, 89ULL, 118342ULL, verbose)) return 0;
    if (!certify_intermediate_dim(6, 89ULL, 103426ULL, verbose)) return 0;
    if (!certify_small_z_boundaries(verbose)) return 0;
    if (!certify_large_z_boundaries(verbose)) return 0;
    return 1;
}

static int run_sabotage(void) {
    printf("=== C99 Paired Sabotage Controls ===\n");
    int control_ok = run_control_all(0);
    if (!control_ok) {
        fprintf(stderr, "FAIL: unsabotaged C99 control failed!\n");
        return 1;
    }
    printf("  [PASS] Positive control (unsabotaged C99 certifier): accepted\n");

    /* Mutant 1: Perturb c_num from 89 to 95 (too loose FLPS constant fails d=6 intermediate) */
    int m1 = certify_intermediate_dim(6, 95ULL, 103426ULL, 0);
    if (m1 != 0) {
        fprintf(stderr, "FAIL: sabotage mutant M1 (c=0.95) unexpectedly passed\n");
        return 1;
    }
    printf("  [PASS] Sabotage mutant M1 (c=0.95 in d=6 [7,16]): rejected as expected\n");

    /* Mutant 2: Demand impossible ratio 1.05000 in d=6 [7,16] (true min is 1.034267) */
    int m2 = certify_intermediate_dim(6, 89ULL, 105000ULL, 0);
    if (m2 != 0) {
        fprintf(stderr, "FAIL: sabotage mutant M2 (overclaimed ratio 1.05000) unexpectedly passed\n");
        return 1;
    }
    printf("  [PASS] Sabotage mutant M2 (overclaimed ratio 1.05000 in d=6 [7,16]): rejected as expected\n");

    printf("ALL C99 SABOTAGE CONTROLS PASSED\n");
    return 0;
}

int main(int argc, char **argv) {
    if (argc > 1 && strcmp(argv[1], "--sabotage") == 0) {
        return run_sabotage();
    }
    printf("=== Zero-libm Strict C99 Exact Integer/Rational Certifier ===\n");
    if (!run_control_all(1)) {
        return 1;
    }
    printf("ALL C99 EXACT CERTIFICATES PASSED\n");
    return 0;
}
