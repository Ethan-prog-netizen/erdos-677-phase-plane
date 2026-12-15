#!/usr/bin/env python3
"""
Standalone 120-Digit `mpmath.iv` Interval-Arithmetic Checker for:
  paper/Zone1_SelfContained_Exclusion_Proof.pdf (Part I — Theorem 1)

Author: Ethan Cheung (@Ethan-prog-netizen)
Policy: 100% unconditional mathematics only; ZERO unproved/borrowed constants;
        every numerical inequality across EVERY real L >= L_0 = 30,000 and
        EVERY frequency k^{1+eta} <= |X| <= k^{beta_hi + 0.001} is verified by
        outward-rounded 120-digit interval arithmetic.
"""
from fractions import Fraction
import math
import time
import mpmath as mp

mp.mp.dps = 120
mp.iv.dps = 120
Q = mp.iv.mpf
PI_IV = mp.iv.pi
ZERO_IV = Q(0)
ONE_IV = Q(1)
TWO_IV = Q(2)
FOUR_IV = Q(4)
LN_2_IV = mp.iv.log(TWO_IV)
LN_4_IV = mp.iv.log(FOUR_IV)
LN_2PI_IV = mp.iv.log(TWO_IV * PI_IV)
LN_1998_IV = mp.iv.log(Q("1.998"))
LN_000199_IV = mp.iv.log(Q("0.00199"))
LN_000201_IV = mp.iv.log(Q("0.00201"))
LN_098_IV = mp.iv.log(Q("0.98"))
LN_1005_IV = mp.iv.log(Q("1.005"))
LN_202_IV = mp.iv.log(Q("2.02"))
TINY_TAIL_IV = Q([0, mp.mpf("1e-135")])

# Theorem 1 self-contained threshold & parameters:
L_0 = 30000
BETA_HI_IV = FOUR_IV + FOUR_IV * mp.iv.sqrt(Q(6)) / Q(3)
BETA_HI_CAP = Q("7.266")
assert BETA_HI_IV.b < BETA_HI_CAP.a

GAMMA = Q("0.01095")
ETA = Q("0.0053")
H_0 = 2000000
DELTA_FOURIER = ONE_IV / Q(2000)
RHO = Q("0.3455")
U_EXP = Q("0.02")

# Pareto-DP Ford (2002) schedules (d, s_step) in (r, j, omega_num, omega_den):
SCHEDULES_FORD = {
    6: [
        (4, 4, 1, 1), (5, 5, 7, 20), (5, 5, 9, 50), (6, 4, 1, 2),
        (6, 4, 7, 20), (6, 4, 9, 50), (6, 3, 9, 50),
    ],
    7: [
        (3, 1, 1, 1), (3, 2, 1, 1), (4, 3, 1, 1), (5, 4, 1, 1),
        (5, 3, 1, 2), (6, 3, 1, 2), (6, 3, 1, 4), (7, 3, 9, 50),
        (7, 3, 7, 50), (7, 3, 3, 25),
    ],
    8: [
        (3, 2, 1, 1), (4, 3, 1, 1), (5, 4, 1, 1), (6, 4, 1, 1),
        (7, 3, 1, 1), (7, 5, 3, 5), (7, 4, 7, 20), (8, 4, 1, 4),
        (8, 3, 9, 50), (8, 3, 7, 50), (8, 3, 1, 10), (8, 3, 2, 25),
        (8, 3, 2, 25), (8, 3, 2, 25),
    ],
    9: [
        (3, 3, 1, 1), (4, 3, 1, 1), (5, 4, 1, 1), (6, 5, 1, 1),
        (7, 5, 1, 1), (7, 4, 4, 5), (8, 5, 3, 5), (8, 4, 2, 5),
        (9, 5, 3, 10), (9, 4, 1, 5), (9, 4, 7, 50), (9, 3, 3, 25),
        (9, 3, 1, 10), (9, 3, 2, 25), (9, 3, 3, 50), (9, 3, 3, 50),
        (9, 3, 3, 50),
    ],
}


def iv_max(x: mp.iv.mpf, y: mp.iv.mpf) -> mp.iv.mpf:
    return Q([max(x.a, y.a), max(x.b, y.b)])


def iv_logsumexp(x: mp.iv.mpf, y: mp.iv.mpf) -> mp.iv.mpf:
    if x.a - y.b > 320:
        return x + TINY_TAIL_IV
    if y.a - x.b > 320:
        return y + TINY_TAIL_IV

    def pt(u, v):
        if u >= v:
            return Q(u) + mp.iv.log(ONE_IV + mp.iv.exp(Q(v) - Q(u)))
        return Q(v) + mp.iv.log(ONE_IV + mp.iv.exp(Q(u) - Q(v)))

    return Q([pt(x.a, y.a).a, pt(x.b, y.b).b])


def step1_small_starts_primes_and_occupancy():
    L_iv = Q(L_0)
    # 1. Cully-Hugill-Johnston (2026) Thm 1.4 small starts: m <= k^{1+GAMMA}
    chj_fac = Q(180) * (ONE_IV + TWO_IV * mp.iv.exp(-L_iv / Q(90))) ** 89
    assert chj_fac.b < Q(181).a
    assert (L_iv * (ONE_IV - Q(89) * (ONE_IV + GAMMA) / Q(90))).a > mp.iv.log(Q(181)).b
    e_lam = FOUR_IV * mp.iv.e * (ONE_IV + mp.iv.exp(-ETA * L_iv))
    assert mp.iv.exp((GAMMA / TWO_IV - ETA) * L_iv).a > e_lam.b
    assert mp.iv.exp((GAMMA - ETA) * L_iv).a > (Q(10) * Q(H_0)).b
    # Also note lambda <= M_k^{1/k} < 2.8 via log(M_k)/k <= (theta(k) + sqrt(k)*L)/k
    # and H_0*(A+B_0) <= 4*H_0*k^{beta_hi} <= k^{beta_hi + 0.001} for all L >= 30000:
    log_Mk_over_k = ONE_IV + Q("0.2") / (L_iv * L_iv) + L_iv * mp.iv.exp(-L_iv / TWO_IV)
    assert mp.iv.exp(log_Mk_over_k).b < Q("2.8").a
    assert mp.iv.log(Q(4 * H_0)).b < (Q("0.001") * L_iv).a

    # 2. Dusart (2010) Thm 5.2 (x >= 3,594,641): |theta(x) - x| <= 0.2*x / (ln x)^2
    z_log = RHO * L_iv
    U_log = U_EXP * L_iv
    assert mp.iv.exp(U_log).a > Q(3594641).b
    eps_z = Q("0.2") / (z_log * z_log)
    eps_U = Q("0.2") / (U_log * U_log)
    assert eps_z.b < Q("2e-9").a and eps_U.b < Q("6e-7").a

    # Zero triple products for rho = 0.3455 since 3*rho = 1.0365 > 1:
    assert (Q(3) * RHO * L_iv).a > (L_iv + mp.iv.log(Q("2.002"))).b

    # Lower prime count P / N_0 >= 0.9999 and eq.(13) factor <= 1.0001 in J = (2k, 2.002k]:
    assert (ONE_IV + Q(2001) * eps_z).b < Q("1.0001").a
    P_over_N0 = (ONE_IV - Q(2001) * eps_z) * L_iv / (L_iv + mp.iv.log(Q("2.002")))
    assert P_over_N0.a > Q("0.9999").b

    # Upper semiprime count C_0 / N_0 <= 0.640:
    V_semi = (ONE_IV + eps_z) * mp.iv.log((Q("0.5001") * (ONE_IV - RHO)) / (Q("0.4999") * RHO)) + TWO_IV * eps_z / (L_iv * RHO * (ONE_IV - RHO))
    C0_over_N0 = Q("1.0001") * V_semi
    assert C0_over_N0.b < Q("0.640").a

    # Check harmonic sum bound over [U, z]: sum_{U<=p<=z} 1/p <= V(0.02, 0.3455, eps_U) + 1/U < 2.90:
    V_harm = (ONE_IV + eps_U) * mp.iv.log(RHO / U_EXP) + TWO_IV * eps_U / (L_iv * U_EXP) + mp.iv.exp(-U_log)
    assert V_harm.b < Q("2.90").a

    # 3. Fourier window W(q) = f_0(A/q)*f_0(B_0/q) + E(A/q) + E(B_0/q), delta = 1/2000:
    f0_norm1 = (FOUR_IV / PI_IV) * (ONE_IV + mp.iv.log(Q(159)) / TWO_IV) + Q(2000) / (PI_IV * PI_IV * Q(159))
    E_norm1 = Q(8)
    W_nonexc_norm1 = f0_norm1 * f0_norm1 + TWO_IV * E_norm1  # <= 49.35
    assert W_nonexc_norm1.b < Q("49.35").a

    # Tail & single exceptional direction (u, -v) with v >= 3, u >= 5 => u*v >= 15:
    T_f = TWO_IV / (PI_IV * PI_IV * DELTA_FOURIER * Q(H_0))
    T_E = Q(8) / (PI_IV * PI_IV * DELTA_FOURIER * Q(H_0))
    sum_odd_invsq = ONE_IV + ONE_IV / Q(9) + ONE_IV / Q(25) + ONE_IV / Q(49) + ONE_IV / Q(14)
    exc_line = (Q(8) / (Q(15) * PI_IV * PI_IV)) * sum_odd_invsq
    exc_tot = Q(32) * DELTA_FOURIER + exc_line + TWO_IV * T_f + T_f * T_f + TWO_IV * T_E
    assert exc_tot.b < Q("0.0852").a

    C_max = ((ONE_IV - exc_tot) * P_over_N0 - (ONE_IV + exc_tot) * C0_over_N0) / W_nonexc_norm1
    assert C_max.a > Q("0.00442").b
    print(f"[1/4 PASS] CHJ/Dusart/Fourier self-contained constants at L_0={L_0}:")
    print(f"           P/N_0 >= {float(P_over_N0.a):.6f}, C_0/N_0 <= {float(C0_over_N0.b):.6f} (0 triples), "
          f"||W||_1^non <= {float(W_nonexc_norm1.b):.4f}, exc <= {float(exc_tot.b):.6f}")
    print(f"           => Strictly certified occupancy target C_max >= {float(C_max.a)*1e6:.1f} ppm")
    return C_max


def derive_ford_checkpoints_120d():
    """Exact 120-digit mpmath.iv + Fraction derivation of Ford (2002) Lemmas 2.1, 3.2, 3.3."""
    params = []
    for d in (6, 7, 8, 9):
        schedule = SCHEDULES_FORD[d]
        Delta_q = Fraction(d * (d - 1), 2)
        lnC_iv = mp.iv.log(Q(math.factorial(d)))
        N_pr = d ** 3
        ln_4d3dfac = mp.iv.log(Q(4 * N_pr * math.factorial(d)))
        lnd = mp.iv.log(Q(d))

        for idx, (r, j, om_num, om_den) in enumerate(schedule, start=1):
            s = idx * d
            assert 2 <= r <= d and 1 <= j <= r and s >= r
            phi_q = [Fraction(0)] * (j + 1)
            phi_q[j] = Fraction(1, r)
            for J in range(j - 1, 0, -1):
                num = Fraction(d * d + d + r * r - r + J * J - J) - 2 * Delta_q
                phi_q[J] = Fraction(1, 2 * r) + (num / Fraction(4 * d * r)) * phi_q[J + 1]
            for i in range(1, j + 1):
                assert Fraction(1, d + 1) <= phi_q[i] <= Fraction(1, r)
            assert sum(phi_q[1:]) < 1

            om_iv = Q(om_num) / Q(om_den)
            if om_num == om_den:
                eta_iv = TWO_IV
                V_iv = iv_max(Q(d), Q(2 * N_pr) * mp.iv.log(Q(N_pr)))
            else:
                assert (Q(N_pr) / mp.iv.log(Q(N_pr))).a > (Q(6) / om_iv).b
                eta_iv = ONE_IV + om_iv
                V_iv = iv_max(Q(d), iv_max(mp.iv.exp(Q("1.5") + Q("1.5") / om_iv), (Q(6) / om_iv) * Q(N_pr) * mp.iv.log(Q(N_pr))))
            min_phi_q = min(phi_q[1:])
            lnP0_iv = iv_max(mp.iv.log(V_iv) / Q(min_phi_q.numerator) * Q(min_phi_q.denominator), mp.iv.log(Q(4 * (d ** 4) + 2)))
            pref_q = Fraction(0)
            for i in range(1, j + 1):
                pref_q += phi_q[i]
                rem_q = Fraction(1) - pref_q
                assert rem_q > 0
                lnP0_iv = iv_max(lnP0_iv, mp.iv.log(Q(33 * s * s)) / Q(rem_q.numerator) * Q(rem_q.denominator))

            lnE_iv = ZERO_IV
            ln_eta = mp.iv.log(eta_iv)
            for J in range(j - 1, 0, -1):
                term1 = Q(d) * lnd
                p_pow = Q(s) + Q(r * r - r + J * J - J) / Q(4)
                term2 = LN_2_IV + Q("0.5") * ln_4d3dfac + p_pow * ln_eta + Q("0.5") * lnE_iv
                lnE_iv = Q(d) * LN_2_IV + iv_max(term1, term2)

            ln_m_large = ln_4d3dfac + (Q(2 * s) + Q(r * r - r) / TWO_IV) * ln_eta + lnE_iv
            Delta_next_exact = Delta_q * (Fraction(1) - phi_q[1]) - Fraction(d) + phi_q[1] * Fraction(d * d + d + r * r - r, 2)
            scaled = Delta_next_exact * 1000000
            ceil_num = scaled.numerator // scaled.denominator + (1 if scaled.numerator % scaled.denominator != 0 else 0)
            Delta_next_q = Fraction(ceil_num, 1000000)
            assert Delta_next_q >= Delta_next_exact and Delta_next_q < Delta_q
            dDelta_q = Delta_q - Delta_next_q
            ln_m_small = (Q(dDelta_q.numerator) / Q(dDelta_q.denominator)) * lnP0_iv
            lnC_iv = lnC_iv + iv_max(ln_m_large, ln_m_small)
            Delta_next_iv = Q(Delta_next_q.numerator) / Q(Delta_next_q.denominator)
            Delta_q = Delta_next_q
            if idx >= len(schedule) - (3 if d >= 8 else 2):
                params.append((d, s + d, Delta_next_iv, lnC_iv, float(Delta_next_iv.b), float(lnC_iv.b)))

    print(f"[2/4 PASS] Re-derived {len(params)} Pareto-DP Ford (2002) VMVT checkpoints (d=6..9) from Lemmas 2.1, 3.2, 3.3 in 120d mpmath.iv.")
    return params


def verify_boxes_L_30000_to_120000(C_max_iv, ford_params):
    """
    Rigorous 120-digit continuous-box certification over ALL real L in [30000, 120000]
    for EVERY frequency k^{1+eta} <= |X| <= k^{7.267}:
      (1) Low frequencies k^{1+eta} <= |X| < k^{1.1}
      (2) Free sum (d < U = k^{0.02})
      (3) Composite crossings (D < U^2 = k^{0.04})
      (4) Medium-frequency prime crossings (k^{1.1} <= |X| < k^2, binary-tree CS)
      (5) High-frequency prime crossings (|X| >= k^2, H_1 = floor(e^{64}) blocks)
    """
    L0_iv = Q(L_0)
    L_tail = Q(120000)
    L_full = Q([L_0, 120000])

    # (1) Low frequency k^{1+eta} <= |X| < k^{1.1} (free + all crossings, N_0-normalized):
    lf_err = Q(25000) * (L0_iv ** Q("3.5")) * mp.iv.exp(-ETA * L0_iv / TWO_IV)
    assert lf_err.b < Q("1e-12").a

    # Exact Lemma A1 Weyl backward-induction constant log(C_j) for I subset [1.998 M, 2.0021 M],
    # |I| <= N_M = 0.002 M, with E_0 = |sum_{v in I} e(Y/v)| / N_M <= C_j * k^{-s}:
    LN_20021_IV = mp.iv.log(Q("2.0021"))
    WEYL_C = []
    for j in range(10):
        fac = math.factorial(j + 2)
        F = Q(20) * (Q("1.003") ** (Q(j + 3) / TWO_IV)) * (mp.iv.sqrt(Q(fac)) + (Q(3) ** j) / mp.iv.sqrt(Q(fac)))
        for _ in range(j):
            F = mp.iv.sqrt(Q(8) + FOUR_IV * F)
        WEYL_C.append(mp.iv.log(F))

    def box_bound_iv(L_iv, a_iv, tauY_iv, allow_ford=True):
        a_lo, a_hi = float(a_iv.a), float(a_iv.b)
        ty_lo, ty_hi = float(tauY_iv.a), float(tauY_iv.b)
        La, Lb = float(L_iv.a), float(L_iv.b)
        best_f = 0.0
        best_kind = None

        # (A) 1st-derivative van der Corput / Kuznetsov: v in [M, 2.0021 M], |F'| >= |Y|/(2.0021 M)^2,
        # |sum| <= 2 / (|Y|/(2.0021 M)^2) = 8.0168 M^2 / |Y|; divide by 0.002 M => <= 4010 * M / |Y|.
        if (ty_hi - 2 * a_lo) * La < -math.log(2.0) - 0.5:
            sl = a_hi - ty_lo
            b = math.log(8.02 / 0.002) + (sl * Lb if sl > 0 else sl * La)
            if b < best_f:
                best_f = b
                best_kind = ("1st", None)

        # (B) Lemma A1 Weyl differencing on I subset [1.998 M, 2.0021 M], |I| <= N_M = 0.002 M:
        ln1998 = math.log(1.998)
        ln2002 = math.log(2.0021)
        for j in range(10):
            s1 = (ty_lo - (j + 1) * a_hi) / 2.0 + (2 * math.log(0.00199) - (j + 3) * ln2002) / (2.0 * La)
            s2 = ((j + 3) * a_lo - ty_hi) / (2 ** (j + 2) - 2) + ((j + 3) * ln1998) / ((2 ** (j + 2) - 2) * Lb)
            s3 = (a_lo + (math.log(0.00199) - math.log(4.0)) / La) / (2 ** j)
            s_lo = min(s1, s2, s3)
            if s_lo > 0 and 2 * s_lo * La >= 2.2:
                b = float(WEYL_C[j].b) - s_lo * La
                if b < best_f:
                    best_f = b
                    best_kind = ("weyl", j)

        # (C) Ford (2002) VMVT + disjoint-box Lemma 4.3 (valid on [1.998 M, 2.0021 M], |I| <= 0.00201 M):
        if allow_ford:
            for idx_fp, (dd, s, _Dub, _lCiv, Df, lCf) in enumerate(ford_params):
                for E0_i in (28, 32, 36, 40):
                    sh_lo = ((dd + 2) * a_lo - ty_hi) / (dd + 1)
                    sh_hi = ((dd + 2) * a_hi - ty_lo) / (dd + 1)
                    cH = ((dd + 2) * ln1998 - E0_i - math.log(2 * math.pi)) / (dd + 1)
                    logHa = (sh_lo * La if sh_lo > 0 else sh_lo * Lb) + cH
                    logHb = (sh_hi * Lb if sh_hi > 0 else sh_hi * La) + cH
                    if logHa < 4.5:
                        continue
                    shn_hi = (a_hi - ty_lo) / (dd + 1)
                    chn = cH + math.log(2.0) - math.log(0.00199)
                    hn_hi = (shn_hi * Lb if shn_hi > 0 else shn_hi * La) + chn
                    if hn_hi > -2.5:
                        continue
                    tA1 = math.log(2.0) + (-a_lo * Lb if -a_lo > 0 else -a_lo * La) - math.log(0.00199)
                    sA2 = ty_hi - (dd + 2) * a_lo
                    tA2 = (sA2 * Lb if sA2 > 0 else sA2 * La) + math.log(dd + 1) - (dd + 2) * ln1998 + math.log(1.005)
                    cB2 = (
                        math.log(2.0) - E0_i - math.log(2 * math.pi * dd) - dd * cH - dd * math.log(0.98)
                        + (dd + 2) * ln2002 - math.log(dd + 1)
                    )
                    tB2 = (sh_hi * Lb if sh_hi > 0 else sh_hi * La) + cB2
                    in_est = (
                        dd * (math.log(2 * math.pi * dd) + E0_i)
                        + 0.002 + lCf + Df * logHb
                        + max(tA1, tA2) + 0.7 + max(0.0, tB2) + 0.7
                    )
                    b = max(math.log(2.0) + in_est / (2 * s), hn_hi, math.log(2.02) - E0_i) + 0.3
                    if b < best_f:
                        best_f = b
                        best_kind = ("ford", (idx_fp, E0_i))

        assert best_kind is not None, f"No saving method found on box L={L_iv}, a={a_iv}, tauY={tauY_iv}"
        kind, param = best_kind
        if kind == "1st":
            assert ((tauY_iv - TWO_IV * a_iv) * L_iv).b < -float(LN_2_IV.b)
            return mp.iv.log(Q("8.02") / Q("0.002")) + (a_iv - tauY_iv) * L_iv
        elif kind == "weyl":
            j = param
            s1_iv = (tauY_iv - Q(j + 1) * a_iv + (TWO_IV * LN_000199_IV - Q(j + 3) * LN_20021_IV) / L_iv) / TWO_IV
            s2_iv = (Q(j + 3) * a_iv - tauY_iv + (Q(j + 3) * LN_1998_IV) / L_iv) / Q(2 ** (j + 2) - 2)
            s3_iv = (a_iv + (LN_000199_IV - LN_4_IV) / L_iv) / Q(2 ** j)
            s_lo = Q(min(s1_iv.a, s2_iv.a, s3_iv.a))
            assert s_lo.a > 0 and 2 * float(s_lo.a) * La >= 2.0
            return WEYL_C[j] - s_lo * L_iv
        else:
            idx_fp, E0_i = param
            dd, s, Delta_ub, lnC_iv, _, _ = ford_params[idx_fp]
            E0 = Q(E0_i)
            dQ = Q(dd)
            dp1Q = Q(dd + 1)
            ln_2pid = LN_2PI_IV + mp.iv.log(dQ)
            ln_dp1 = mp.iv.log(dp1Q)
            sh_iv = (Q(dd + 2) * a_iv - tauY_iv) / dp1Q
            cH_iv = (Q(dd + 2) * LN_1998_IV - E0 - LN_2PI_IV) / dp1Q
            logH_iv = sh_iv * L_iv + cH_iv
            assert logH_iv.a >= 4.0
            hn_iv = ((a_iv - tauY_iv) / dp1Q) * L_iv + (cH_iv + LN_2_IV - LN_000199_IV)
            assert hn_iv.b <= -2.0
            log_A_iv = iv_logsumexp(
                LN_2_IV - a_iv * L_iv - LN_000199_IV,
                (tauY_iv - Q(dd + 2) * a_iv) * L_iv + (ln_dp1 - Q(dd + 2) * LN_1998_IV + LN_1005_IV),
            )
            cB2_iv = LN_2_IV - E0 - ln_2pid - dQ * cH_iv - dQ * LN_098_IV + Q(dd + 2) * LN_20021_IV - ln_dp1
            log_B_iv = iv_logsumexp(ZERO_IV, sh_iv * L_iv + cB2_iv)
            log_inner = dQ * (ln_2pid + E0) + Q("0.002") + lnC_iv + Delta_ub * logH_iv + log_A_iv + log_B_iv
            return iv_logsumexp(iv_logsumexp(LN_2_IV + log_inner / Q(2 * s), hn_iv), LN_202_IV - E0)

    # (2)+(3)+(4)+(5) Verify ALL four error families inside every [La, Lb] box covering [30000, 120000]:
    u_edges = [0.02 + i * 0.005 for i in range(56)] + [0.30 + i * 0.002 for i in range(22)] + [0.344, 0.345, 0.3455]
    L_grid = [30000, 30250, 30500, 30800, 31200, 32500, 34500, 38000, 44000, 56000, 80000, 120000]
    global_max_ppm = 0.0
    max_comp_err = 0.0
    max_med_err = 0.0
    for li in range(len(L_grid) - 1):
        La, Lb = L_grid[li], L_grid[li + 1]
        L_iv = Q([La, Lb])

        # (2) Free sum d < U = k^{0.02}:
        worst_free = -1e9
        for ui in range(4):
            a_iv = ONE_IV - Q([ui * 0.005, (ui + 1) * 0.005])
            for jt in range(30):
                ta = 1.08 + jt * (7.267 - 1.08) / 30.0
                tb = 1.08 + (jt + 1) * (7.267 - 1.08) / 30.0
                b_iv = box_bound_iv(L_iv, a_iv, Q([ta, tb]), allow_ford=True)
                worst_free = max(worst_free, float(b_iv.b))
        free_err = float((Q("1.005") * L_iv * (U_EXP * L_iv + ONE_IV) * mp.iv.exp(Q(worst_free))).b)
        assert free_err < 1e-25

        # (3) Composite crossings U <= d < U^2 in 1.001-slices (1.998 <= v/M <= 2.002, tauY in [1.019, 7.267 - ulo]):
        worst_comp = -1e9
        for ui in range(8):
            ulo = 0.02 + ui * 0.0025
            uhi = 0.02 + (ui + 1) * 0.0025
            a_iv = ONE_IV - Q([ulo, uhi])
            ty_hi = 7.267 - ulo
            for jt in range(60):
                ta = 1.018 + jt * (ty_hi - 1.018) / 60.0
                tb = 1.018 + (jt + 1) * (ty_hi - 1.018) / 60.0
                b_iv = box_bound_iv(L_iv, a_iv, Q([ta, tb]), allow_ford=True)
                worst_comp = max(worst_comp, float(b_iv.b))
        comp_diag = float((Q("0.1") * (L_iv ** 4) * mp.iv.exp(-Q("0.01") * L_iv)).b)
        comp_off = float((Q("0.003") * (L_iv ** 3) * mp.iv.exp(Q(worst_comp) / TWO_IV)).b)
        comp_err = comp_diag + comp_off
        assert comp_err < 1e-6, f"comp_err too large on [{La},{Lb}]: {comp_err}"
        max_comp_err = max(max_comp_err, comp_err)

        # (4) Medium-frequency prime crossings k^{1.1} <= |X| < k^2 in 1.001-slices
        #     (short shifts h < d_0*k^{-0.02} paid trivially; for h >= d_0*k^{-0.02}, tauY - a in [0.079, 1.000]):
        worst_med = -1e9
        for ui in range(len(u_edges) - 1):
            ulo, uhi = u_edges[ui], u_edges[ui + 1]
            a_iv = ONE_IV - Q([ulo, uhi])
            for jt in range(25):
                dlo = 0.079 + jt * (1.0 - 0.079) / 25.0
                dhi = 0.079 + (jt + 1) * (1.0 - 0.079) / 25.0
                b_iv = box_bound_iv(L_iv, a_iv, a_iv + Q([dlo, dhi]), allow_ford=False)
                worst_med = max(worst_med, float(b_iv.b))
        med_short = float((Q(29) * (L_iv ** 3) * mp.iv.exp(-Q("0.01") * L_iv)).b)
        med_off = float((Q("0.5") * (L_iv ** 3) * mp.iv.exp(Q(worst_med) / TWO_IV)).b)
        med_err = med_short + med_off
        assert med_err < 1e-80, f"med_err too large on [{La},{Lb}]: {med_err}"
        max_med_err = max(max_med_err, med_err)

        # (5) High-frequency prime crossings |X| >= k^2 using H_1 = floor(e^{64}) blocks:
        eps_U_L = Q("0.2") / ((U_EXP * L_iv) ** 2)
        sum_iv = ZERO_IV
        for ui in range(len(u_edges) - 1):
            ulo, uhi = u_edges[ui], u_edges[ui + 1]
            a_iv = ONE_IV - Q([ulo, uhi])
            t_min = 2.0 - 2.0 * uhi - math.log(4.0) / La
            t_max = 7.267 - 2.0 * ulo + 64.0 / La
            nt = 120
            w_u_ub = -1e9
            for jt in range(nt):
                ta = t_min + jt * (t_max - t_min) / nt
                tb = t_min + (jt + 1) * (t_max - t_min) / nt
                b_iv = box_bound_iv(L_iv, a_iv, Q([ta, tb]), allow_ford=True)
                w_u_ub = max(w_u_ub, float(b_iv.b))
            V_bin_iv = (ONE_IV + eps_U_L) * mp.iv.log(Q(uhi) / Q(ulo)) + TWO_IV * eps_U_L / (Q(ulo) * L_iv) + mp.iv.exp(-U_EXP * L_iv)
            sum_iv = sum_iv + Q("1.0055") * L_iv * V_bin_iv * mp.iv.exp(Q(w_u_ub) / TWO_IV)
        repl_iv = Q("2.02") * L_iv * mp.iv.exp(Q(64) - U_EXP * L_iv)
        diag_iv = Q("1.01") * L_iv * mp.iv.sqrt(L_iv) * mp.iv.exp(Q(-32))
        tot_iv = sum_iv + diag_iv + repl_iv + Q(lf_err.b) + Q(free_err) + Q(comp_err) + Q(med_err)
        assert tot_iv.b < C_max_iv.a, f"Box failed on L in [{La}, {Lb}]: {float(tot_iv.b)*1e6:.1f} vs {float(C_max_iv.a)*1e6:.1f}"
        ppm = float(tot_iv.b) * 1e6
        global_max_ppm = max(global_max_ppm, ppm)
        print(f"  [box L in [{La:5d},{Lb:6d}]] total |S|/N_0 <= {ppm:7.1f} ppm < {float(C_max_iv.a)*1e6:.1f} ppm [PASS]")

    print(f"[3/4 PASS] ALL continuous boxes on L in [{L_0}, 120000] certified strictly (max <= {global_max_ppm:.1f} ppm < {float(C_max_iv.a)*1e6:.1f} ppm).")
    return WEYL_C[:9]


def verify_tail_L_ge_120000(C_max_iv, weyl_c=None):
    """
    Analytic Weyl R_0=8 monotonic tail for ALL real L >= 120,000 using rho = 0.3455,
    H_1 = floor(k^{0.008}), r = 8, c = 0.15, t = 0.15/256, w = t*L/2:
      - Adjacent-overlap condition: 2^{9}*t = 0.30 < a_min = 1 - 0.3455 = 0.6545.
      - Free/composite/medium check (R_0=7, s=2t):
          0.96*9 - 4*c = 8.04 > 6.267  and  a_min*9 - 4*c = 5.2905 > 1.
      - Prime crossing check (R_0=8, s=t):
          10*a_min + rho - 4*c = 6.2905 > 6.267,  0.079 > 4t,  0.02 > 2t.
      - Weyl base check for j <= 8: max_{j<=8} C_j = C_0 < 42.62, sqrt(42.62) < 6.53.
      - Derived N_0-normalized tail (0.9 L^2 e^{-4w} + 3.5 L^3 e^{-2w} + 40 L^4 e^{-0.004L}
        + 20 L e^{-w} + 750 L^{3.5} e^{-eta L/2}) and legacy hf_tail both << C_max.
    """
    if weyl_c is None:
        weyl_c = []
        for j in range(9):
            fac = math.factorial(j + 2)
            F = Q(20) * (Q("1.003") ** (Q(j + 3) / TWO_IV)) * (mp.iv.sqrt(Q(fac)) + (Q(3) ** j) / mp.iv.sqrt(Q(fac)))
            for _ in range(j):
                F = mp.iv.sqrt(Q(8) + FOUR_IV * F)
            weyl_c.append(mp.iv.log(F))

    C_vals = [mp.iv.exp(c) for c in weyl_c[:9]]
    assert all(C_vals[j].b <= C_vals[0].a for j in range(1, 9))
    assert C_vals[0].b < Q("42.62").a
    assert mp.iv.sqrt(Q("42.62")).b < Q("6.53").a

    a_min = ONE_IV - RHO
    c_iv = Q("0.15")
    t_iv = c_iv / Q(256)
    assert (Q(512) * t_iv).b < a_min.a
    assert (Q("0.96") * Q(9) - FOUR_IV * c_iv).a > Q("6.267").b
    assert (a_min * Q(9) - FOUR_IV * c_iv).a > ONE_IV.b
    assert (Q(10) * a_min + RHO - FOUR_IV * c_iv).a > Q("6.275").b
    assert Q("0.079").a > (FOUR_IV * t_iv).b and Q("0.02").a > (TWO_IV * t_iv).b

    L120 = Q(120000)
    w_iv = t_iv * L120 / TWO_IV
    assert w_iv.a > Q(3).b  # > 3 => all L^m * exp(-w) (m<=3) decrease strictly on [120000, inf)
    assert (Q("0.004") * L120).a > Q(4).b  # > 4 => L^4 * exp(-0.004 L) decreases strictly on [120000, inf)
    assert (ETA * L120 / TWO_IV).a > Q("3.5").b  # > 3.5 => L^{3.5} * exp(-eta L/2) decreases strictly

    tail_derived = (
        Q("0.9") * L120 * L120 * mp.iv.exp(-FOUR_IV * w_iv)
        + Q("3.5") * (L120 ** 3) * mp.iv.exp(-TWO_IV * w_iv)
        + Q(40) * (L120 ** 4) * mp.iv.exp(-Q("0.004") * L120)
        + Q(20) * L120 * mp.iv.exp(-w_iv)
        + Q(750) * (L120 ** Q("3.5")) * mp.iv.exp(-ETA * L120 / TWO_IV)
    )
    lf_120 = Q(25000) * (L120 ** Q("3.5")) * mp.iv.exp(-ETA * L120 / TWO_IV)
    hf_tail = Q(500) * (
        Q(512) * L120 * L120 * mp.iv.exp(-FOUR_IV * w_iv)
        + Q(100) * (L120 ** 3) * mp.iv.exp(-TWO_IV * w_iv)
        + Q(20) * L120 * L120 * mp.iv.exp(-Q("0.004") * L120)
        + Q(240) * L120 * mp.iv.exp(-w_iv)
    ) + lf_120
    assert tail_derived.b < C_max_iv.a
    assert hf_tail.b < C_max_iv.a and hf_tail.b < Q("2e-5").a
    print(
        f"[4/4 PASS] Analytic Weyl R_0=8 monotonic tail for ALL L >= 120,000 "
        f"(C_0={float(C_vals[0].b):.4f} < 42.62, sqrt(42.62) < 6.53): "
        f"derived <= {float(tail_derived.b)*1e6:.6f} ppm, "
        f"legacy <= {float(hf_tail.b)*1e6:.2f} ppm << {float(C_max_iv.a)*1e6:.1f} ppm."
    )


def main():
    t0 = time.time()
    print("========================================================================")
    print("  SELF-CONTAINED ZONE 1 THEOREM 1 VERIFIER (120-DIGIT `mpmath.iv`)")
    print(f"  Theorem 1: For all ln(k) >= {L_0} and m <= k^(4 + 4*sqrt(6)/3), L_k(m) != L_k(n)")
    print("========================================================================")
    C_max_iv = step1_small_starts_primes_and_occupancy()
    ford_params = derive_ford_checkpoints_120d()
    weyl_c = verify_boxes_L_30000_to_120000(C_max_iv, ford_params)
    verify_tail_L_ge_120000(C_max_iv, weyl_c)
    print(f"=== ALL SELF-CONTAINED ZONE 1 CHECKS PASSED IN {time.time() - t0:.2f}s ===")


if __name__ == "__main__":
    main()
