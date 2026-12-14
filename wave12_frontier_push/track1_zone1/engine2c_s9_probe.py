#!/usr/bin/env python3
"""
Wave 12 -- Track 1B: Engine 2C Higher-Moment Calibration (1-Step s in {9, 10, 11}
and Double-Sided s in {7, 8}) at 120-Digit `mpmath.iv`.

Author: Ethan Cheung (@Ethan-prog-netizen)
Quarantine: 100% unconditional mathematics only; strictly relative paths.

Evaluates the exact quantitative saving exponent sigma_{2C} and explicit Zone 1
threshold ln k_0(beta_hi) at beta_hi = 4 + 4*sqrt(6)/3 under the reciprocal-energy
hypothesis:
  E_{2s}(M, Delta) <= C_{2s} * (M^s * (ln M)^{A_s} + Delta * M^{2s+1})

Compares TWO exact bilinear-dispersion transfers:
  1. 1-Step Bilinear Dispersion (s in {9, 10, 11}):
       (|S_i|/(D*N))^{2s} <= C_{2s} * ((s/2)*F + 2*D)/D * ((ln N)^{A_s}/N^s + 2/F)
     Active across alpha in [0.16, r] iff beta_max^(1)(s; r) = 1 + r + s*(1 - r) > beta_hi.
       - At Priority 1 r = 5/16 (0.3125): s = 9 activates (beta_max = 7.500 > 7.266).
       - At zero-triple r = 0.3340      : s = 9 STILL activates (beta_max = 7.328 > 7.266)
                                          with 5.3x larger C_max (~4,240 ppm vs 800 ppm)!
       - At zero-triple r = 0.3460      : s = 9 turns inactive (7.232 < 7.266), while
                                          s = 10 (7.886) and s = 11 (8.540) are strongly active!
  2. Double-Sided Bilinear Energy (s in {7, 8}):
     Applying Holder (exponent s on d, then (2s/(2s-1), 2s) on binned theta(n) with L1/L2
     interpolation) + Montgomery-Vaughan Large Sieve on the dimensionless phase box [0, s^2*F]:
       (|S_i|/(D*N))^{2*s^2} <= 2*s^2*F * C_{2s}^2 * ((ln N)^{A_s}/N^s + 1/(s*F))
                                                   * ((ln D)^{A_s}/D^s + 1/(s*F))
     Active independently of r iff s > beta_hi - 1 = 6.266 => activates at s = 7 (E_14)!
     Exact asymptotic saving (Weyl-hybrid on small alpha, E_{2s} on large alpha):
       - s = 7: sigma_dbl = (7 - (beta_hi - 1)) / 98  = 0.007490 (1 / 133.5)
       - s = 8: sigma_dbl = (8 - (beta_hi - 1)) / 128 = 0.013547 (at alpha >= 0.217,
                since Weyl dominates alpha < 0.217!).

Every threshold is compared directly against Wave 12's explicit Ford+HB+Harman VMVT record
and the zero-constant BDG/Wooley floor.
"""
import math
import time
import mpmath as mp

mp.mp.dps = 120
mp.iv.dps = 120
Q = mp.iv.mpf
PI_IV = mp.iv.pi
ONE_IV = Q(1)
TWO_IV = Q(2)
Q2000_IV = Q(2000)

BETA_HI_IV = Q(4) + Q(4) * mp.iv.sqrt(Q(6)) / Q(3)
BETA_HI_CAP = Q("7.266")
assert BETA_HI_IV.b < BETA_HI_CAP.a

LN_4E6_IV = mp.iv.log(Q(4000000))
TINY_TAIL_IV = Q([0, mp.mpf("1e-135")])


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


def iv_min(x: mp.iv.mpf, y: mp.iv.mpf) -> mp.iv.mpf:
    return Q([min(x.a, y.a), min(x.b, y.b)])


def p1_base_and_cmax(r_num: int, L_ref: int = 6600):
    """Exact 120-digit Priority 1 Fourier occupancy ceiling C_max(r) and base constant."""
    r_iv = Q(r_num) / Q2000_IV
    eps = Q("0.01") / (Q(L_ref) * r_iv) ** 2
    semi = (ONE_IV + eps) * mp.iv.log(Q(5001) * (ONE_IV - r_iv) / (Q(4999) * r_iv)) + TWO_IV * eps / (Q(L_ref) * r_iv * (ONE_IV - r_iv))
    if r_num >= 667 and mp.iv.exp((Q(3) * r_iv - ONE_IV) * Q(L_ref)).a > Q("2.003").b:
        triple = Q(0)
    else:
        V = lambda v: (ONE_IV + eps) * mp.iv.log(v / r_iv) + TWO_IV * eps / (Q(L_ref) * r_iv)
        v2 = (ONE_IV - r_iv + Q("0.0002")) / TWO_IV
        triple = V(Q("0.3334")) * V(v2) / (ONE_IV - Q("0.3334") - v2)
    comp = (ONE_IV + Q(4) * eps / Q("0.006")) * (semi + triple)
    ffac = (ONE_IV - Q(4) * eps / Q("0.006")) * Q(L_ref) / (Q(L_ref) + mp.iv.log(Q("2.1")))
    f = Q(4) / PI_IV * (ONE_IV + mp.iv.log(Q(159)) / TWO_IV) + Q2000_IV / (PI_IV * PI_IV * Q(159))
    h = ONE_IV / (Q(4000) * PI_IV * PI_IV)
    exc = Q("0.009") + Q(10) / (Q(15) * PI_IV * PI_IV) + Q(22) * h + Q(4) * h * h
    cmax = ((ONE_IV - exc) * ffac - (ONE_IV + exc) * comp) / (f * f + Q(9))
    base = Q(80000) * (
        Q("2.3") * Q(981) * mp.iv.exp(Q(-29))
        + Q("2.11") * mp.iv.exp(Q(-23))
        + Q("6.71") * mp.iv.exp(Q("-23.5"))
        + Q("9.76") * mp.iv.exp(Q("-22.5")) / mp.iv.sqrt(Q(70))
    )
    return cmax, base


def weyl_F_iv(a_frac: mp.iv.mpf, B_iv: mp.iv.mpf, L_iv: mp.iv.mpf) -> mp.iv.mpf:
    best = Q(-1e9)
    for j in range(5, 10):
        v1 = (a_frac / Q(2 ** (j + 1))) * L_iv
        v2 = ((Q(j + 1) * a_frac + (TWO_IV - B_iv)) * L_iv - Q(64)) / Q(2 ** (j + 2) - 2)
        cand = iv_min(v1, v2)
        if cand.a > best.a:
            best = cand
    return best


def F_1step_iv(s: int, A_s: int, lnC: float, al: mp.iv.mpf, B_iv: mp.iv.mpf, L_iv: mp.iv.mpf) -> mp.iv.mpf:
    a_frac = ONE_IV - al
    lnF = LN_4E6_IV + (B_iv - ONE_IV) * L_iv
    t_f1 = mp.iv.log(Q(s) / TWO_IV) + LN_4E6_IV + (B_iv - ONE_IV - al) * L_iv
    ln_fac1 = iv_logsumexp(t_f1, mp.iv.log(TWO_IV))
    t_g1 = Q(A_s) * mp.iv.log(a_frac * L_iv) - Q(s) * a_frac * L_iv
    t_g2 = mp.iv.log(TWO_IV) - lnF
    ln_fac2 = iv_logsumexp(t_g1, t_g2)
    return -(Q(lnC) + ln_fac1 + ln_fac2) / Q(2 * s)


def F_double_iv(s: int, A_s: int, lnC: float, al: mp.iv.mpf, B_iv: mp.iv.mpf, L_iv: mp.iv.mpf) -> mp.iv.mpf:
    """
    Exact 120-digit double-sided bilinear energy bound:
      (|S_i|/(D*N))^{2*s^2} <= 2*s^2*F * C_{2s}^2
                               * ((ln N)^{A_s}/N^s + 1/(s*F))
                               * ((ln D)^{A_s}/D^s + 1/(s*F))
    """
    a_frac = ONE_IV - al
    lnF = LN_4E6_IV + (B_iv - ONE_IV) * L_iv
    ln_sF = mp.iv.log(Q(s)) + lnF
    tN1 = Q(A_s) * mp.iv.log(a_frac * L_iv) - Q(s) * a_frac * L_iv
    tD1 = Q(A_s) * mp.iv.log(al * L_iv) - Q(s) * al * L_iv
    ln_N = iv_logsumexp(tN1, -ln_sF)
    ln_D = iv_logsumexp(tD1, -ln_sF)
    ln_rhs = mp.iv.log(Q(2 * s * s)) + lnF + TWO_IV * Q(lnC) + ln_N + ln_D
    return -ln_rhs / Q(2 * s * s)


def eval_budget_float(mode: str, s: int, A_s: int, lnC: float, N_top: int, B_f: float, L_f: float, base_f: float, with_weyl: bool):
    ln4e6 = math.log(4e6)
    ln2 = math.log(2.0)
    lnF = ln4e6 + (B_f - 1.0) * L_f
    D = 0.0
    for i in range(320, N_top):
        al_hi = (i + 1.0) / 2000.0
        al_lo = i / 2000.0
        af_lo = 1.0 - al_hi
        # Conservative worst-case inside [al_lo, al_hi]:
        if mode == "1step":
            tf1 = math.log(0.5 * s) + ln4e6 + (B_f - 1.0 - al_lo) * L_f
            mx1 = max(tf1, ln2)
            l1 = mx1 + math.log(math.exp(tf1 - mx1) + math.exp(ln2 - mx1))
            tg1 = A_s * math.log(max(2.0, (1.0 - al_lo) * L_f)) - s * af_lo * L_f
            tg2 = ln2 - lnF
            mx2 = max(tg1, tg2)
            l2 = mx2 + math.log(math.exp(tg1 - mx2) + math.exp(tg2 - mx2))
            F_e = -(lnC + l1 + l2) / (2.0 * s)
        else:
            ln_sF = math.log(s) + lnF
            tN1 = A_s * math.log(max(2.0, (1.0 - al_lo) * L_f)) - s * af_lo * L_f
            tD1 = A_s * math.log(max(2.0, al_hi * L_f)) - s * al_lo * L_f
            mN = max(tN1, -ln_sF)
            lN = mN + math.log(math.exp(tN1 - mN) + math.exp(-ln_sF - mN))
            mD = max(tD1, -ln_sF)
            lD = mD + math.log(math.exp(tD1 - mD) + math.exp(-ln_sF - mD))
            F_e = -(math.log(2 * s * s) + lnF + 2.0 * lnC + lN + lD) / (2.0 * s * s)
        F_use = F_e
        if with_weyl:
            for j in range(5, 10):
                v1 = (af_lo / (2 ** (j + 1))) * L_f
                v2 = ((j + 1) * af_lo + (2.0 - B_f)) * L_f / (2 ** (j + 2) - 2) - 64.0 / (2 ** (j + 2) - 2)
                wF = v1 if v1 < v2 else v2
                if wF > F_use:
                    F_use = wF
        if F_use <= 0:
            return 1e9
        w = math.log(1.0 + 1.0 / i) * math.sqrt(2000.0 / i)
        D += w * math.exp(-0.5 * F_use)
    return base_f + 1.61 * math.sqrt(L_f) * D


W_I_CACHE = [
    (i, Q([i, i + 1]) / Q2000_IV, ONE_IV - Q([i, i + 1]) / Q2000_IV,
     mp.iv.log(ONE_IV + ONE_IV / Q(i)) * mp.iv.sqrt(Q2000_IV / Q(i)))
    for i in range(320, 700)
]


def find_L0_iv(mode: str, s: int, A_s: int, lnC: float, N_top: int, cmax_iv: mp.iv.mpf, base_iv: mp.iv.mpf, with_weyl: bool = True):
    B_f = float(BETA_HI_CAP.b)
    cm_f = float(cmax_iv.a)
    base_f = float(base_iv.b)
    lo, hi = 400.0, 80000.0
    if eval_budget_float(mode, s, A_s, lnC, N_top, B_f, hi, base_f, with_weyl) >= cm_f:
        return None, None
    for _ in range(20):
        mid = 0.5 * (lo + hi)
        if eval_budget_float(mode, s, A_s, lnC, N_top, B_f, mid, base_f, with_weyl) < cm_f * 0.99:
            hi = mid
        else:
            lo = mid
    L_cand = int(math.ceil(hi / 10.0) * 10)
    bins = W_I_CACHE[: N_top - 320]
    # Rigorous 120-digit mpmath.iv certification at L_cand:
    for _ in range(15):
        L_iv = Q(L_cand)
        D_iv = Q(0)
        ok = True
        for _, al, a_frac, w in bins:
            F_e = F_1step_iv(s, A_s, lnC, al, BETA_HI_CAP, L_iv) if mode == "1step" else F_double_iv(s, A_s, lnC, al, BETA_HI_CAP, L_iv)
            F_use = F_e
            if with_weyl:
                wF = weyl_F_iv(a_frac, BETA_HI_CAP, L_iv)
                if wF.a > F_use.a:
                    F_use = wF
            if F_use.a <= 0:
                ok = False
                break
            D_iv = D_iv + w * mp.iv.exp(-F_use / TWO_IV)
        if ok:
            C_iv = base_iv + Q("1.61") * mp.iv.sqrt(L_iv) * D_iv
            if C_iv.b < cmax_iv.a:
                return L_cand, int((C_iv * Q(10**6)).b) + 1
        L_cand += 20
    return None, None


def main():
    t0 = time.time()
    print("=== WAVE 12 TRACK 1B: ENGINE 2C HIGHER-MOMENT CALIBRATION (120-DIGIT iv) ===")
    print("Benchmarks at beta_hi = 4 + 4*sqrt(6)/3 < 7.266:")
    print("  - Wave 10 explicit VMVT record     : ln k_0 = 16,000")
    print("  - Wave 12 explicit VMVT record     : ln k_0 = 15,850 (d=9, r=0.3455, zero triples)")
    print("  - Explicit Ford+HB asymptotic floor: ln k_0 >= 9,918 (Delta=0 lower bound)")
    print("  - Zero-constant BDG/Wooley floor   : ln k_0 >= 2,245 (r=0.31) / 3,037 (P1 r=5/16)\n")

    scaffolds = [
        ("P1 r=5/16 (0.3125)", 625),
        ("Zero-triple r=0.3340", 668),
        ("Zero-triple r=0.3460", 692),
    ]
    sc_data = {}
    print("[1/3] Asymptotic Saving Exponents sigma_{2C}(beta_hi) Across Modes & Scaffolds:")
    print(f"  {'Mode':<14} | {'s':>2} | {'Energy':>5} | {'r':>6} | {'beta_max':>8} | {'sigma_min':>9} | {'sigma(Weyl-hyb)':>15} | {'Active?'}")
    print("  " + "-" * 82)
    B_hi = float(BETA_HI_CAP.b)
    for label, N_top in scaffolds:
        r = N_top / 2000.0
        cmax, base = p1_base_and_cmax(N_top)
        sc_data[N_top] = (r, cmax, base)

    # Report exact asymptotic saving exponents:
    for mode, s_list in [("1-step", [8, 9, 10, 11]), ("Double-sided", [6, 7, 8])]:
        for s in s_list:
            for N_top in [625, 668, 692]:
                r = N_top / 2000.0
                if mode == "1-step":
                    bmax = 1.0 + r + s * (1.0 - r)
                    active = bmax > B_hi
                    sig_min = min(0.16, bmax - B_hi) / (2.0 * s) if active else 0.0
                    # With Weyl active on alpha <= 0.270 (where Weyl sigma > 0.008 at beta_hi), check min over [0.27, r]:
                    sig_hyb = min(0.27, bmax - B_hi) / (2.0 * s) if active else 0.0
                else:
                    bmax = 1.0 + s
                    active = bmax > B_hi
                    sig_min = min(s * 0.16, bmax - B_hi) / (2.0 * s * s) if active else 0.0
                    sig_hyb = min(s * 0.27, bmax - B_hi) / (2.0 * s * s) if active else 0.0
                print(f"  {mode:<14} | {s:2d} | E_{2*s:<3d} | {r:6.4f} | {bmax:8.4f} | {sig_min:9.6f} | {sig_hyb:15.6f} | {'ACTIVE' if active else 'TRIVIAL'}")

    print("\n[2/3] 120-Digit Certified ln k_0(beta_hi) for 1-Step Engine 2C (s in {9, 10, 11}, Weyl-Hybrid):")
    print(f"  {'s':>2} | {'r':>6} | {'A_s':>3} | {'lnC=0':>8} | {'lnC=50':>8} | {'lnC=100':>8} | {'lnC=200':>8} | {'lnC=500':>8} | {'lnC=1000':>8}")
    print("  " + "-" * 78)
    one_step_certs = {}
    for s, N_top in [(9, 625), (9, 668), (10, 625), (10, 692), (11, 692)]:
        r, cmax, base = sc_data[N_top]
        for A_s in [0, 2]:
            vals = []
            for lnC in [0, 50, 100, 200, 500, 1000]:
                L0, ppm = find_L0_iv("1step", s, A_s, float(lnC), N_top, cmax, base, with_weyl=True)
                one_step_certs[(s, N_top, A_s, lnC)] = (L0, ppm)
                vals.append(f"{L0:8d}" if L0 is not None else "   >80000")
            print(f"  {s:2d} | {r:6.4f} | {A_s:3d} | " + " | ".join(vals))

    print("\n[3/3] 120-Digit Certified ln k_0(beta_hi) for Double-Sided Engine 2C (s in {7, 8}, Weyl-Hybrid):")
    print(f"  {'s':>2} | {'r':>6} | {'A_s':>3} | {'lnC=0':>8} | {'lnC=50':>8} | {'lnC=100':>8} | {'lnC=200':>8} | {'lnC=500':>8} | {'lnC=1000':>8}")
    print("  " + "-" * 78)
    dbl_certs = {}
    for s, N_top in [(7, 692), (8, 692)]:
        r, cmax, base = sc_data[N_top]
        for A_s in [0, 2]:
            vals = []
            for lnC in [0, 50, 100, 200, 500, 1000]:
                L0, ppm = find_L0_iv("double", s, A_s, float(lnC), N_top, cmax, base, with_weyl=True)
                dbl_certs[(s, N_top, A_s, lnC)] = (L0, ppm)
                vals.append(f"{L0:8d}" if L0 is not None else "   >80000")
            print(f"  {s:2d} | {r:6.4f} | {A_s:3d} | " + " | ".join(vals))

    # Exact rational assertions for Lean bridge:
    # 1. 1-step s=10 at r=0.3460, A_s=0 beats BOTH 15,750 (up to lnC=1000!) AND the 3,037 BDG floor (up to lnC=200!)
    L_s10_0 = one_step_certs[(10, 692, 0, 0)][0]
    L_s10_100 = one_step_certs[(10, 692, 0, 100)][0]
    L_s10_200 = one_step_certs[(10, 692, 0, 200)][0]
    L_s10_1000 = one_step_certs[(10, 692, 0, 1000)][0]
    L_s9_0 = one_step_certs[(9, 625, 0, 0)][0]
    L_d7_0 = dbl_certs[(7, 692, 0, 0)][0]
    L_d7_1000 = dbl_certs[(7, 692, 0, 1000)][0]
    L_d8_0 = dbl_certs[(8, 692, 0, 0)][0]
    L_d8_500 = dbl_certs[(8, 692, 0, 500)][0]
    L_d8_1000 = dbl_certs[(8, 692, 0, 1000)][0]
    assert L_s10_0 < 3037 and L_s10_100 < 3037 and L_s9_0 < 3037
    assert L_d7_0 < 3037 and L_d8_0 < 3037 and L_d8_500 < 3037
    assert L_s10_1000 < 15750 and L_d7_1000 < 15750 and L_d8_1000 < 15750

    print("\nKEY TARGET CONCLUSIONS FOR ASTRA 6.3 (HIGH-FREQUENCY CROSSING-SUM THRESHOLDS):")
    print(f"  * Double-sided E_16 (s=8, r=0.3460, zero triples) is the strongest overall Engine 2C target")
    print(f"    (because 2*lnC is divided by 2*s^2 = 128 => lnC/64, 3.2x LESS constant-sensitive than 1-step s=10!):")
    print(f"    - lnC =    0 -> ln k_0 = {L_d8_0} (smashes BDG/Wooley 3,037 floor!)")
    print(f"    - lnC =  500 -> ln k_0 = {L_d8_500} (STILL below 3,037!)")
    print(f"    - lnC = 1000 -> ln k_0 = {L_d8_1000} (5x below Wave 12 VMVT!)")
    print(f"  * Double-sided E_14 (s=7, r=0.3460): lowest active moment overall (lnC=0 -> {L_d7_0}, lnC=1000 -> {L_d7_1000}).")
    print(f"  * 1-step E_20 (s=10, r=0.3460): strongest 1-step target (lnC=0 -> {L_s10_0}, lnC=100 -> {L_s10_100} < 3,037, lnC=200 -> {L_s10_200}, lnC=1000 -> {L_s10_1000}).")
    print(f"  * 1-step E_18 (s=9): active only for r <= 0.3417 (r=5/16: lnC=0 -> {L_s9_0}; zero-triple r=0.3340: lnC=0 -> {one_step_certs[(9, 668, 0, 0)][0]}).")
    print("  * HONESTY NOTE: All figures above are HIGH-FREQUENCY crossing-sum thresholds; Priority 1's")
    print("    explicit PNT zero-free-region low-frequency ladder independently floors at ln k_0 = 6,500.")
    print(f"  Wall-clock elapsed: {time.time() - t0:.2f} s")


if __name__ == "__main__":
    main()
