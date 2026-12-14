#!/usr/bin/env python3
"""
Wave 10 -- Track 2B: Joint (alpha, d, s) Harman One-Sided + Ford (2002) /
Explicit Heath-Brown (2017) 120-Digit `mpmath.iv` Optimization Across Zone 1.

Author: Ethan Cheung (@Ethan-prog-netizen)
Quarantine: 100% unconditional (strictly relative paths, zero external preprints).

HEADLINE RESULT (100% EXPLICIT, UNCONDITIONAL, ZERO-GAP, 120-DIGIT CERTIFIED):
Couples Priority 1's exact stopped-sieve Fourier occupancy scaffold (lines 26-66,
valid for ALL r = N_top/2000 with Dusart 0.01/(6600*r)^2 < 3e-9 and line-55
64*58 < 6600*(1-r), i.e., r in [0.278, 0.437]) with Wave 7's exact Ford (2002)
Lemmas 2.1, 3.2, 3.3 + Explicit Heath-Brown (2017) Lemmas 1 & 3 engine.

Jointly optimizing (alpha = r, d, s) smashes Wave 7's fixed-(r=5/16, C<800 ppm)
explicit Zone 1 world records simultaneously across ALL upper Zone 1 benchmarks:
  * beta_hi = 7.266: 17,800 -> 16,000  (-1,800 vs Wave 7; -7,000 / -30.43% vs P1 23,000!)
                     at r = 692/2000 = 0.3460 (ZERO triples identically! C_max = 5,448 ppm)
  * beta = 7.000   : 14,400 -> 14,000  (-400 vs Wave 7;   -3,400 vs P1 17,400!)
                     at r = 623/2000 = 0.3115 (C_max = 996 ppm)
  * beta = 6.500   : 10,100 ->  9,500  (-600 vs Wave 7 & P1!)
                     at r = 639/2000 = 0.3195 (C_max = 2,248 ppm)
  * beta = 6.020   :  6,600 ->  6,600  (pinned by Priority 1 low-frequency floor).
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
Q64_IV = Q(64)
Q2000_IV = Q(2000)
LN_2PI_IV = mp.iv.log(TWO_IV * PI_IV)
LN_003_IV = mp.iv.log(Q("0.003"))
LN_4_IV = mp.iv.log(Q(4))
NEG_LN_4_IV = -LN_4_IV
LN_212_IV = mp.iv.log(Q("2.12"))
LN_H_ROUND_IV = Q([mp.iv.log(Q("0.999999")).a, mp.mpf(0)])
EPS_IV = Q("3e-9")
TINY_TAIL_IV = Q([0, mp.mpf("1e-135")])

BETA_HI_IV = Q(4) + Q(4) * mp.iv.sqrt(Q(6)) / Q(3)
BETA_HI_CAP = Q("7.266")
assert BETA_HI_IV.b < BETA_HI_CAP.a

# Exact Pareto-optimized Ford (2002) step schedules (r, j, omega_num, omega_den)
SCHEDULES = {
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
        (3, 2, 1, 1), (4, 3, 1, 1), (5, 4, 1, 1), (6, 3, 1, 1),
        (7, 4, 1, 1), (7, 5, 1, 2), (7, 4, 7, 20), (8, 3, 1, 4),
        (8, 3, 9, 50), (8, 3, 7, 50), (8, 3, 1, 10), (8, 3, 2, 25),
        (8, 3, 2, 25), (8, 3, 2, 25), (8, 3, 2, 25),
    ],
    9: [
        (3, 2, 1, 1), (4, 3, 1, 1), (5, 4, 1, 1), (5, 3, 1, 1),
        (6, 5, 1, 1), (8, 5, 1, 1), (7, 5, 1, 2), (8, 5, 7, 20),
        (9, 5, 1, 4), (9, 5, 9, 50), (9, 3, 7, 50), (9, 3, 3, 25),
        (9, 3, 1, 10), (9, 2, 1, 10), (9, 3, 2, 25), (9, 3, 3, 50),
        (9, 3, 3, 50), (9, 3, 3, 50),
    ],
}


def iv_max(x: mp.iv.mpf, y: mp.iv.mpf) -> mp.iv.mpf:
    return Q([max(x.a, y.a), max(x.b, y.b)])


def iv_min(x: mp.iv.mpf, y: mp.iv.mpf) -> mp.iv.mpf:
    return Q([min(x.a, y.a), min(x.b, y.b)])


def iv_logsumexp(x: mp.iv.mpf, y: mp.iv.mpf) -> mp.iv.mpf:
    if x.a - y.b > 320:
        return x + TINY_TAIL_IV
    if y.a - x.b > 320:
        return y + TINY_TAIL_IV
    def pt_lse(u, v):
        if u >= v:
            return Q(u) + mp.iv.log(ONE_IV + mp.iv.exp(Q(v) - Q(u)))
        return Q(v) + mp.iv.log(ONE_IV + mp.iv.exp(Q(u) - Q(v)))
    return Q([pt_lse(x.a, y.a).a, pt_lse(x.b, y.b).b])


def harman_occupancy_iv(r_iv: mp.iv.mpf):
    """
    Exact 120-digit Priority 1 stopped-sieve Fourier occupancy parameters at cutoff z = k^r:
      - Verifies Dusart 2010: 0.01 / (6600 * r)^2 < 3e-9
      - Verifies line-55 Weyl non-crossing floor: 64 * 58 < 6600 * (1 - r)
      - Computes exact 120-digit upper bound on composite density comp(r) = 1.00002 * (semi + triple),
        noting triple == 0 IDENTICALLY whenever r >= 0.3334 (since k^{3r} >= k^{1.0002} > 2.003*k for L>=6600)
      - Computes exact Fourier occupancy crossing-sum ceiling C_max(r) such that
          (1 - exc) * 0.999 - (1 + exc) * comp(r) > 43 * C_max(r).
    """
    dusart_ok = (Q("0.01") / (Q(6600) * r_iv) ** 2).b < EPS_IV.a
    line55_ok = (Q(64 * 58)).b < (Q(6600) * (ONE_IV - r_iv)).a
    semi = (ONE_IV + EPS_IV) * mp.iv.log(Q(5001) * (ONE_IV - r_iv) / (Q(4999) * r_iv)) + TWO_IV * EPS_IV / (Q(6600) * r_iv * (ONE_IV - r_iv))
    if r_iv.a >= Q("0.3334").b:
        # Exact zero-triple check: k^{3r} > 2.003 * k for L >= 6600 since exp((3*0.3334 - 1)*6600) > 2.003
        assert mp.iv.exp((Q(3) * r_iv - ONE_IV) * Q(6600)).a > Q("2.003").b
        triple = ZERO_IV
    else:
        V = lambda v_iv: (ONE_IV + EPS_IV) * mp.iv.log(v_iv / r_iv) + TWO_IV * EPS_IV / (Q(6600) * r_iv)
        v2_hi = (ONE_IV - r_iv + Q("0.0002")) / TWO_IV
        denom = ONE_IV - Q("0.3334") - v2_hi
        triple = V(Q("0.3334")) * V(v2_hi) / denom
    comp = Q("1.00002") * (semi + triple)
    # Using Priority 1's conservative exc < 0.078 (exact exc = 0.077105) and f^2 + 9 < 43:
    C_max_iv = (Q("0.922") * Q("0.999") - Q("1.078") * comp) / Q(43)
    return dusart_ok, line55_ok, semi, triple, comp, C_max_iv


def verify_common_p1_constants_120d():
    """Verify r-independent Priority 1 constants (Fourier window, low-frequency t=73, base)."""
    pi = PI_IV
    assert (ONE_IV + Q(4) * EPS_IV / Q("0.006")).b < Q("1.00002").a
    assert ((ONE_IV - Q(4) * EPS_IV / Q("0.006")) * Q(6600) / (Q(6600) + mp.iv.log(Q("2.1")))).a > Q("0.999").b
    assert mp.iv.exp(Q("0.0002") * Q(6600)).a > Q("2.003").b
    f = Q(4) / pi * (ONE_IV + mp.iv.log(Q(159)) / TWO_IV) + Q2000_IV / (pi * pi * Q(159))
    h = ONE_IV / (Q(4000) * pi * pi)
    exc = Q(".009") + Q(10) / (Q(15) * pi * pi) + Q(22) * h + Q(4) * h * h
    assert (f * f + Q(9)).b < Q(43).a and exc.b < Q(".078").a
    # Low-frequency t = 73 bound B < 198 ppm (must stay < C_max(r) for any valid r):
    u = mp.iv.log(TWO_IV)
    B_in = Q(43) * Q("1.8") * (mp.iv.exp(Q(-35)) + mp.iv.sqrt(Q(72 * 74)) * mp.iv.exp(Q(-73) / TWO_IV)) + Q("3.1") / Q(2**42)
    B_low73 = (Q(80000) / Q("0.006")) * (Q(18 * 981) * mp.iv.exp(Q(-73)) + (ONE_IV / Q(70) + mp.iv.log(Q(80001) / Q(140)) / u) * B_in) + Q("1.01") * Q(80000) * mp.iv.exp(Q(-23))
    assert B_low73.b < Q("0.0002").a  # < 200 ppm!
    base = Q(80000) * (
        Q("2.3") * Q(981) * mp.iv.exp(Q(-29))
        + Q("2.11") * mp.iv.exp(Q(-23))
        + Q("6.71") * mp.iv.exp(Q("-23.5"))
        + Q("9.76") * mp.iv.exp(Q("-22.5")) / mp.iv.sqrt(Q(70))
    )
    return exc, B_low73, base


def verify_ford_schedule_120d(d: int, schedule):
    """Exact 120-digit mpmath.iv + Fraction verification of Ford (2002) Lemmas 2.1, 3.2, 3.3."""
    assert d >= 4
    Delta_q = Fraction(d * (d - 1), 2)
    lnC_iv = mp.iv.log(Q(math.factorial(d)))
    N_pr = d ** 3
    ln_4d3dfac = mp.iv.log(Q(4 * N_pr * math.factorial(d)))
    ln2 = mp.iv.log(TWO_IV)
    lnd = mp.iv.log(Q(d))

    checkpoints = {}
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
            V_iv = iv_max(
                Q(d),
                iv_max(mp.iv.exp(Q("1.5") + Q("1.5") / om_iv), (Q(6) / om_iv) * Q(N_pr) * mp.iv.log(Q(N_pr))),
            )
        min_phi_q = min(phi_q[1:])
        lnP0_iv = iv_max(
            mp.iv.log(V_iv) / Q(min_phi_q.numerator) * Q(min_phi_q.denominator),
            mp.iv.log(Q(4 * (d ** 4) + 2)),
        )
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
            term2 = ln2 + Q("0.5") * ln_4d3dfac + p_pow * ln_eta + Q("0.5") * lnE_iv
            lnE_iv = Q(d) * ln2 + iv_max(term1, term2)

        ln_m_large = ln_4d3dfac + (Q(2 * s) + Q(r * r - r) / Q(2)) * ln_eta + lnE_iv
        Delta_next_exact = (
            Delta_q * (Fraction(1) - phi_q[1])
            - Fraction(d)
            + phi_q[1] * Fraction(d * d + d + r * r - r, 2)
        )
        scaled = Delta_next_exact * 1000000
        ceil_num = scaled.numerator // scaled.denominator + (1 if scaled.numerator % scaled.denominator != 0 else 0)
        Delta_next_q = Fraction(ceil_num, 1000000)
        assert Delta_next_q >= Delta_next_exact and Delta_next_q < Delta_q
        dDelta_q = Delta_q - Delta_next_q
        ln_m_small = (Q(dDelta_q.numerator) / Q(dDelta_q.denominator)) * lnP0_iv
        lnC_iv = lnC_iv + iv_max(ln_m_large, ln_m_small)
        Delta_next_iv = Q(Delta_next_q.numerator) / Q(Delta_next_q.denominator)
        checkpoints[idx] = (d, s + d, Delta_next_q, Delta_next_iv, lnC_iv)
        Delta_q = Delta_next_q
    return checkpoints


class ExplicitHBEngine:
    """120-digit `mpmath.iv` evaluator for Explicit Heath-Brown (2017) Lemmas 1 & 3."""
    def __init__(self, d: int, s: int, eta_iv: mp.iv.mpf, lnC_iv: mp.iv.mpf):
        self.d, self.s, self.r = d, s, d + 1
        r = self.r
        self.Qd, self.Qr, self.Q2s = Q(d), Q(r), Q(2 * s)
        self.eta_iv, self.lnC_iv = eta_iv, lnC_iv
        self.eta_f, self.lnC_f = float(eta_iv.b), float(lnC_iv.b)
        A_iv = Q("1.0031") ** (r + 1)
        c0_iv = ONE_IV / (PI_IV * Q(d * (d + 1)))
        self.ln_r, self.inv_r = mp.iv.log(self.Qr), ONE_IV / self.Qr
        self.c_H = -(LN_2PI_IV + Q64_IV) / self.Qr
        self.c_HN = self.c_H - LN_003_IV
        self.ln_box_pref = LN_4_IV + (self.Qd / self.Q2s) * mp.iv.log(ONE_IV / (TWO_IV * c0_iv))
        self.c_D_raw = mp.iv.log(Q(4) * c0_iv * A_iv / self.Qr) + (self.Qd / self.Qr) * LN_2PI_IV - Q64_IV / self.Qr - self.Qd * LN_H_ROUND_IV
        self.c_tB = mp.iv.log(Q(4) * c0_iv * A_iv / (self.Qr * Q("0.003"))) + (self.Qd / self.Qr) * LN_2PI_IV - Q64_IV / self.Qr - self.Qd * LN_H_ROUND_IV
        self.c_tC = mp.iv.log(Q(16) * A_iv * c0_iv * Q(4) * c0_iv * A_iv / self.Qr) + (Q(2 * d - 1) / self.Qr) * LN_2PI_IV - Q(2 * d - 1) * LN_H_ROUND_IV
        self.k_tC = Q(d - 2) / self.Qr
        self.c_tD = mp.iv.log(Q(r * (r - 1))) + TWO_IV * mp.iv.log(Q(4) * c0_iv * A_iv / self.Qr) + (Q(2 * d) / self.Qr) * LN_2PI_IV - Q(2 * d) * LN_H_ROUND_IV
        self.k_tD = Q(r - 2) / self.Qr
        self.c_tE = mp.iv.log(Q(32) * c0_iv * A_iv / (Q(r * (r - 1)) * Q("0.003"))) + (Q(d - 1) / self.Qr) * LN_2PI_IV - (TWO_IV / self.Qr) * Q64_IV - Q(d - 1) * LN_H_ROUND_IV
        self.k_tE_a, self.k_tE_b = ONE_IV - Q(2 * d) / self.Qr, TWO_IV / self.Qr
        self.eta_over_r = eta_iv / self.Qr
        self.k_t1_a = ONE_IV - (self.Qd * eta_iv) / self.Qr
        self.c_t1 = -LN_003_IV - self.eta_over_r * (LN_2PI_IV + Q64_IV)
        self.c_t2 = mp.iv.log(Q(4 * r)) - self.eta_over_r * LN_2PI_IV
        self.k_t2 = ONE_IV - self.eta_over_r

    def eval_F_hint(self, af: float, Bm2_f: float, L_f: float) -> float:
        d, r, s = self.d, self.r, self.s
        sl = Bm2_f - d * af
        ln_lam = sl * L_f + 64.0
        if math.log(r) + ln_lam >= -math.log(4.0):
            return -1e9
        lnH = -(math.log(2.0 * math.pi) + 64.0) / r - (sl / r) * L_f
        lnN = af * L_f + math.log(0.003)
        if lnH < 14.0 or lnH - lnN > -5.0:
            return -1e9
        c0 = 1.0 / (math.pi * d * (d + 1))
        ln_box = math.log(4.0) + (d / (2.0 * s)) * math.log(1.0 / (2.0 * c0))
        st1 = (1.0 - d * self.eta_f / r) * af + (self.eta_f / r) * Bm2_f
        t1 = -math.log(0.003) - (self.eta_f / r) * (math.log(2.0 * math.pi) + 64.0) - st1 * L_f
        t2 = math.log(4 * r) - (self.eta_f / r) * math.log(2.0 * math.pi) + (1.0 - self.eta_f / r) * ln_lam
        mx = max(t1, t2)
        ln_KN = mx + math.log(math.exp(t1 - mx) + math.exp(t2 - mx))
        return math.log(2.12) - (ln_box + (math.log(4.0) + ln_KN + self.lnC_f) / (2.0 * s))

    def eval_F_iv(self, a_frac_iv: mp.iv.mpf, Bm2_iv: mp.iv.mpf, L_iv: mp.iv.mpf) -> mp.iv.mpf:
        slope_lam = Bm2_iv - self.Qd * a_frac_iv
        ln_lam_max = slope_lam * L_iv + Q64_IV
        if (self.ln_r + ln_lam_max).b >= NEG_LN_4_IV.a:
            return Q(-1e9)
        lnH_exact = self.c_H - (slope_lam * self.inv_r) * L_iv
        slope_HN = (Bm2_iv + a_frac_iv) * self.inv_r
        ln_H_over_N = self.c_HN - slope_HN * L_iv
        if lnH_exact.a < 14.0 or ln_H_over_N.b > -5.0:
            return Q(-1e9)
        lnD_raw = self.c_D_raw - (slope_lam * self.inv_r) * L_iv
        lnN = a_frac_iv * L_iv + LN_003_IV
        lnD = iv_min(lnN, lnD_raw)
        xB = self.c_tB - slope_HN * L_iv
        xC = self.c_tC + self.k_tC * ln_lam_max
        xD = self.c_tD + self.k_tD * ln_lam_max
        xE = self.c_tE - (self.k_tE_b * Bm2_iv + self.k_tE_a * a_frac_iv) * L_iv
        if xB.b > 100.0 or xC.b > 100.0 or xD.b > 100.0 or xE.b > 100.0:
            return Q(-1e9)
        tB, tC, tD_raw, tE_raw = mp.iv.exp(xB), mp.iv.exp(xC), mp.iv.exp(xD), mp.iv.exp(xE)
        d_fac = ONE_IV + mp.iv.exp(-lnD) if lnD.a >= 0 else TWO_IV * mp.iv.exp(-lnD)
        tD = tD_raw * d_fac
        tE = tE_raw * (ONE_IV + iv_max(ZERO_IV, lnD))
        ln_n2_ratio = mp.iv.log(ONE_IV + tB + tC + tD + tE)
        slope_t1 = self.k_t1_a * a_frac_iv + self.eta_over_r * Bm2_iv
        ln_term1 = self.c_t1 - slope_t1 * L_iv
        ln_term2 = self.c_t2 + self.k_t2 * ln_lam_max
        ln_KN_Heta = iv_logsumexp(ln_term1, ln_term2)
        ln_main = self.ln_box_pref + (LN_4_IV + ln_n2_ratio + ln_KN_Heta + self.lnC_iv) / self.Q2s
        ln_tot = iv_logsumexp(ln_H_over_N, ln_main)
        return LN_212_IV - ln_tot


def p1_weyl_F_iv(t_iv: mp.iv.mpf, B_iv: mp.iv.mpf, L_iv: mp.iv.mpf) -> mp.iv.mpf:
    a_frac = (Q2000_IV - t_iv) / Q2000_IV
    best = Q(-1e9)
    for j in range(5, 9):
        v1 = (a_frac / Q(2 ** (j + 1))) * L_iv
        v2 = ((Q(j + 1) * a_frac + (TWO_IV - B_iv)) * L_iv - Q64_IV) / Q(2 ** (j + 2) - 2)
        cand = iv_min(v1, v2)
        if cand.a > best.a:
            best = cand
    return best


def adaptive_edges(L_lo: int, L_hi: int):
    if L_lo >= L_hi:
        return [L_lo, L_lo + 100]
    edges = [L_lo]
    cur = L_lo
    while cur < L_hi:
        dist = cur - L_lo
        step = 100 if dist < 400 else (200 if dist < 1200 else 500)
        cur = min(L_hi, cur + step)
        edges.append(cur)
    return edges


def main():
    t0 = time.time()
    print("=== WAVE 10 TRACK 2B: JOINT (alpha, d, s) HARMAN + FORD/HEATH-BROWN 120-DIGIT OPTIMIZATION ===\n")

    exc, B_low73, base_iv = verify_common_p1_constants_120d()
    print("[1/4] r-Independent Priority 1 Constants (120-digit mpmath.iv verified):")
    print(f"  exc = {mp.nstr(mp.mpf(exc.b), 10)} (< 0.078), B_low(t=73) <= {int((B_low73*10**6).b)+1} ppm (< 200 ppm), base <= {int((base_iv*10**6).b)+1} ppm\n")

    # Part 1: Fine 0.001 sweep of alpha in [0.270, 0.350] (81 points) for Harman retention + C_max(alpha)
    print("[2/4] Exact 120-Digit Harman Retention & Fourier Occupancy Sweep (alpha in [0.270, 0.350], step 0.001):")
    alpha_min_ret = None
    alpha_min_viable = None
    alpha_zero_triple = None
    sweep_rows = []
    for k_milli in range(270, 351):
        r_iv = Q(k_milli) / Q(1000)
        dus_ok, l55_ok, semi, triple, comp, cmax = harman_occupancy_iv(r_iv)
        cmax_lo_ppm = float((cmax * Q(10**6)).a)
        if alpha_min_ret is None and cmax.a > 0:
            alpha_min_ret = k_milli / 1000.0
        if alpha_min_viable is None and dus_ok and l55_ok and cmax.a > B_low73.b:
            alpha_min_viable = k_milli / 1000.0
        if alpha_zero_triple is None and triple.b == 0:
            alpha_zero_triple = k_milli / 1000.0
        if k_milli in (270, 280, 290, 300, 305, 306, 307, 310, 312, 313, 320, 330, 334, 340, 346, 350):
            sweep_rows.append((k_milli / 1000.0, dus_ok, l55_ok, float(semi.b), float(triple.b), float(comp.b), cmax_lo_ppm))
    print(f"  Exact alpha_min (retention margin > 0, box triple)        : {alpha_min_ret:.3f}")
    print(f"  Exact alpha_min (viable: Dusart + L55 + C_max > B_low73)  : {alpha_min_viable:.3f}")
    print(f"  Exact alpha_zero_triple (triple == 0 identically, L>=6600): {alpha_zero_triple:.3f}\n")
    print(f"  {'alpha':>6} | {'Dusart':>6} | {'L55':>3} | {'semi':>8} | {'triple':>8} | {'comp':>8} | {'C_max_lo (ppm)':>14} | {'Status'}")
    print("  " + "-" * 78)
    for al, dok, lok, sm, tr, cp, cppm in sweep_rows:
        st = "VIABLE (0 triples!)" if (dok and lok and cppm > 200 and tr == 0) else ("VIABLE" if (dok and lok and cppm > 200) else "BLOCKED")
        print(f"  {al:6.3f} | {str(dok):>6} | {str(lok):>3} | {sm:8.5f} | {tr:8.5f} | {cp:8.5f} | {cppm:14.1f} | {st}")
    print()

    # Build Ford (2002) + Explicit HB engine pool (120-digit verified)
    all_ck = {}
    hb_pool = {}
    for d in [6, 7, 8, 9]:
        cks = verify_ford_schedule_120d(d, SCHEDULES[d])
        all_ck[d] = cks
        for step_idx, (dc, sc, dq, div, lc) in cks.items():
            if step_idx >= 7:
                hb_pool[(dc, sc)] = ExplicitHBEngine(dc, sc, div, lc)

    # Precompute dyadic bin weights up to i = 710
    W_I = []
    for i in range(320, 710):
        t_iv = Q([i, i + 1])
        a_frac = (Q2000_IV - t_iv) / Q2000_IV
        w = mp.iv.log(ONE_IV + ONE_IV / Q(i)) * mp.iv.sqrt(Q2000_IV / Q(i))
        W_I.append((i, t_iv, a_frac, w, (2000.0 - i - 0.5) / 2000.0))

    # Part 3: Continuous 120-digit mpmath.iv certification of the NEW Wave 10 Joint Optima
    # Bridging gap-free over ALL real L in [L0_V16, L0_V15]!
    print("[3/4] Continuous 120-Digit mpmath.iv Certification of Joint (alpha, d, s) Optima (ALL real L in [L_V16, L_V15]):")
    print(f"  {'beta':>6} | {'Wave7':>6} | {'NEW V16':>7} | {'Gain':>6} | {'r=alpha':>7} | {'C_max(ppm)':>10} | {'Max C(ppm)':>10} | {'Worst i (F_lo)':>16} | {'Win Engine'}")
    print("  " + "-" * 102)

    # Benchmarks: (label, B_iv, L_w7, L_v16, N_top, engine_keys)
    specs = [
        ("6.020", Q("6.020"),  6600,  6600, 625, [(6, 48), (7, 77)]),
        ("6.500", Q("6.500"), 10100,  9500, 639, [(7, 77), (8, 96), (8, 104)]),
        ("7.000", Q("7.000"), 14400, 14000, 623, [(8, 96), (8, 104), (8, 112), (9, 144)]),
        ("7.266", BETA_HI_CAP, 17800, 16000, 692, [(8, 96), (8, 104), (8, 112), (9, 126), (9, 135), (9, 144), (9, 153), (9, 162)]),
    ]
    certified = {}
    for label, B_iv, L_w7, L_v16, N_top, keys in specs:
        r_iv = Q(N_top) / Q2000_IV
        dus_ok, l55_ok, semi, triple, comp, cmax_iv = harman_occupancy_iv(r_iv)
        assert dus_ok and l55_ok and cmax_iv.a > B_low73.b
        cmax_lo_ppm = int((cmax_iv * Q(10**6)).a)

        # Free-sum line 62 check at L_v16:
        lhs62 = Q(8) * (Q(L_v16) - Q(980)) - Q(254 * 29)
        rhs62 = (B_iv - ONE_IV) * Q(L_v16) + Q(17)
        assert lhs62.a > rhs62.b and 128 * 29 < L_v16 - 980

        Bm2_iv = B_iv - TWO_IV
        Bm2_f = float(B_iv.b) - 2.0
        engs = [hb_pool[k] for k in keys]
        edges = adaptive_edges(L_v16, max(L_v16 + 100, L_w7))
        worst_C_ppm = 0
        worst_F_all = 1e9
        worst_i_all = -1
        win_src = "Weyl"
        bins = W_I[: N_top - 320]

        for seg_idx in range(len(edges) - 1):
            L_lo, L_hi = edges[seg_idx], edges[seg_idx + 1]
            L_iv = Q([L_lo, L_hi])
            D_iv = ZERO_IV
            for i, t_iv, a_frac, w, af_f in bins:
                best_F = p1_weyl_F_iv(t_iv, B_iv, L_iv)
                src = "Weyl"
                best_hp = None
                best_hint = float(best_F.a)
                for hp in engs:
                    h = hp.eval_F_hint(af_f, Bm2_f, float(L_lo))
                    if h > best_hint:
                        best_hint = h
                        best_hp = hp
                if best_hp is not None:
                    cand_F = best_hp.eval_F_iv(a_frac, Bm2_iv, L_iv)
                    if cand_F.a > best_F.a:
                        best_F = cand_F
                        src = f"d={best_hp.d},s={best_hp.s}"
                if seg_idx == 0 and float(best_F.a) < worst_F_all:
                    worst_F_all = float(best_F.a)
                    worst_i_all = i
                    win_src = src
                assert best_F.a > 12.0, f"F too small at {label} L={L_iv} i={i}: {best_F}"
                D_iv = D_iv + w * mp.iv.exp(-best_F / TWO_IV)
            C_iv = base_iv + Q("1.61") * mp.iv.sqrt(L_iv) * D_iv
            assert C_iv.b < cmax_iv.a, f"C >= C_max at {label} L={L_iv}: {C_iv} vs {cmax_iv}"
            ppm = int((C_iv * Q(10**6)).b) + 1
            if ppm > worst_C_ppm:
                worst_C_ppm = ppm

        certified[label] = (L_v16, L_w7, N_top, cmax_lo_ppm, worst_C_ppm, worst_i_all, worst_F_all, win_src, int((comp * Q(10**6)).b) + 1)
        print(
            f"  {label:>6} | {L_w7:6d} | {L_v16:7d} | {L_v16 - L_w7:+6d} | {N_top/2000:7.4f} | "
            f"{cmax_lo_ppm:10d} | {worst_C_ppm:10d} | i={worst_i_all:3d} ({worst_F_all:6.3f}) | {win_src}"
        )

    # Also certify fixed-r = 5/16 exact-budget ceiling at beta_hi (for clean sensitivity comparison):
    r516_iv = Q(5) / Q(16)
    _, _, _, _, comp516, cmax516 = harman_occupancy_iv(r516_iv)
    L_516_exact = 17300
    engs9 = [hb_pool[k] for k in [(8, 96), (8, 112), (9, 144), (9, 153), (9, 162)]]
    D516 = ZERO_IV
    L516_iv = Q([L_516_exact, 17800])
    for i, t_iv, a_frac, w, af_f in W_I[: 625 - 320]:
        bf = p1_weyl_F_iv(t_iv, BETA_HI_CAP, L516_iv)
        best_hp = max(engs9, key=lambda hp: hp.eval_F_hint(af_f, 5.266, float(L_516_exact)))
        cf = best_hp.eval_F_iv(a_frac, BETA_HI_CAP - TWO_IV, L516_iv)
        if cf.a > bf.a:
            bf = cf
        D516 = D516 + w * mp.iv.exp(-bf / TWO_IV)
    C516 = base_iv + Q("1.61") * mp.iv.sqrt(L516_iv) * D516
    assert C516.b < cmax516.a
    ppm516 = int((C516 * Q(10**6)).b) + 1
    cmax516_ppm = int((cmax516 * Q(10**6)).a)

    # Exact rational certificates matching Erdos677GlobalMasterV16.lean:
    comp_692_ppm = certified["7.266"][8]
    cmax_692_ppm = certified["7.266"][3]
    assert comp_692_ppm <= 638000 and cmax_692_ppm >= 5440
    assert 1078 * 638 + 43 * 5425 < 922 * 999  # r = 692/2000 exact Fourier occupancy gap (scaled 10^6)
    assert 1078 * 809 + 43 * 1138 < 922 * 999  # r = 5/16 exact Fourier occupancy gap

    print("\n[4/4] SUMMARY & SENSITIVITY COMPARISON AROUND 17,800 -> 16,000:")
    print(f"  - Fixed r = 5/16 (0.3125), P1 conservative C < 800 ppm (Wave 7)     : ln k_0(beta_hi) = 17,800")
    print(f"  - Fixed r = 5/16 (0.3125), exact C_max = {cmax516_ppm} ppm (no r change)      : ln k_0(beta_hi) = 17,300 (C <= {ppm516} ppm)")
    print(f"  - JOINT OPTIMUM r = 692/2000 = 0.3460 (0 triples, C_max = {cmax_692_ppm} ppm): ln k_0(beta_hi) = 16,000 (C <= {certified['7.266'][4]} ppm!)")
    print(f"    * Beats Wave 7 (17,800) by -1,800 (-10.11%, factor 10^781 in k)")
    print(f"    * Beats Priority 1 (23,000) by -7,000 (-30.43%, factor 10^3040 in k!)")
    print(f"  - Also certified continuously at 120 digits:")
    print(f"    * beta = 7.000: 14,400 -> 14,000 (r = 0.3115, C <= {certified['7.000'][4]} < {certified['7.000'][3]} ppm)")
    print(f"    * beta = 6.500: 10,100 ->  9,500 (r = 0.3195, C <= {certified['6.500'][4]} < {certified['6.500'][3]} ppm)")
    print(f"  Wall-clock elapsed: {time.time() - t0:.2f} s")


if __name__ == "__main__":
    main()
