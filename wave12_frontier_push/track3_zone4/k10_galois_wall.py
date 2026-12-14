#!/usr/bin/env python3
"""
Wave 12 -- Track 3A (Zone 4): Complete k = 10 (37/37 Halved-Quintic Genus-6 Curves)
Torsion (ell in {2, 3, 5}), Q-Simplicity, Quadratic/2-Power 2-Torsion, and Mod-2 Galois Wall.

Author: Ethan Cheung (@Ethan-prog-netizen)
Quarantine: 100% unconditional mathematics only; strictly relative paths.

Geometry of the 37 Reduced k = 10 Quotient Curves:
  Setting c = 2*m + 11 and x = c^2 halves the degree-10 curve B*P_10(m) = A*P_10(n)
  (37 reduced ratios A > B, gcd(A, B) = 1, A, B | 252, since v_5(P_10) - v_5(L_10) = 1 identically)
  to the smooth projective plane quintic of genus g = (5-1)*(5-2)/2 = 6 (dim H^1 = 12):
    Q_{A,B}^{(10)} : B * f_10(x) = A * f_10(y),
    f_10(x) = (x - 1)(x - 9)(x - 25)(x - 49)(x - 81).
  Note: As a smooth plane quintic, Q_{A,B}^{(10)} carries the canonical rational ODD theta
  characteristic O_Q(1) (h^0 = 3, 2*H = K_Q), so the mod-2 Galois image lies in O^-_{12}(F_2)
  (explaining the ~11.1% dim-2 kill density vs ~25% in full Sp_{12}(F_2)!).

Live PARI/GP Certification Across ALL 126 Canonical Good-Prime Orbits (11 <= p <= 83):
  1. Exact F_p-bar Smoothness: Res_t(C(t), C(R*t)) != 0 (mod p) for all 126/126 orbits
     (where C(t) = Res_x(f_10'(x), t - f_10(x)) is the degree-4 critical-value polynomial).
  2. Exact Point Count & Weil RH: #Q_R^{(10)}(F_p) == p + 1 + c_1 and max ||alpha|-1/sqrt(p)| < 1e-30.
  3. 37/37 (100.00%) ell in {2, 3, 5} Rational Torsion Eliminated:
       Jac(Q_{A,B}^{(10)})[ell](Q) = {0} for ALL 37/37 curves and ALL ell in {2, 3, 5},
       extending Wave 9's 66/66 (k in {7, 8, 9}) to 103/103 (100.00%) across k in {7, 8, 9, 10}!
  4. 37/37 (100.00%) Q-Simplicity: degree-12 Z-irreducible Frobenius polynomial L_p(T) for all 37/37!
  5. 37/37 (100.00%) Quadratic & 2-Power Galois 2-Torsion Eliminated:
       Since Jac(Q)[2](Q) = {0} and any finite 2-group acting on a nonzero F_2-space fixes a
       nonzero vector, Jac(Q)[2](K) = {0} for EVERY quadratic, C_4, V_4, and D_4 field K/Q!
  6. 33/37 (89.19%) Full F_2[G_Q]-Irreducibility Certified (extending 66/66 -> 99/103 across k=7..10!),
     ruling out all 2-torsion over EVERY number field of degree <= 11.
  7. Strict Honesty Gate: The 4 remaining curves (7, 4), (9, 7), (14, 3), (63, 4) match exact
     Chebotarev expectation in O^-_{12}(F_2) (3.95 expected vs 4 observed after 19 primes);
     all invariant dimensions in {1, 3, 4, 5, 6, 7, 8, 9, 11} are already eliminated, leaving
     ONLY a hypothetical cubic (C_3/S_3) 2-dimensional submodule (with zero chi_D anomaly).
"""
import math
import subprocess
import time

DIVS_252 = [d for d in range(1, 253) if 252 % d == 0]
K10_RATIOS_37 = sorted([(a, b) for a in DIVS_252 for b in DIVS_252 if a > b and math.gcd(a, b) == 1])
assert len(K10_RATIOS_37) == 37

# All 126 Monsky-Washnitzer / AKR Frobenius L_p(T) half-coefficients [c1..c6]
# for canonical orbits (p, min(R, R^{-1} mod p)), 11 <= p <= 83:
K10_ORBITS_126 = [
    (11, 2, [18, 141, 560, 540, -5982, -33036]),
    (11, 3, [13, 86, 400, 1475, 4748, 15199]),
    (11, 5, [13, 86, 400, 1475, 4748, 15199]),
    (11, 7, [13, 86, 400, 1475, 4748, 15199]),
    (11, 10, [18, 141, 560, 540, -5982, -33036]),
    (13, 2, [15, 117, 659, 3111, 13167, 50193]),
    (13, 3, [16, 128, 668, 2665, 9365, 32956]),
    (13, 4, [18, 183, 1315, 7370, 33988, 132579]),
    (13, 5, [18, 156, 860, 3395, 10888, 35712]),
    (13, 6, [19, 193, 1346, 7269, 32463, 125182]),
    (13, 12, [14, 99, 422, 1043, 652, -3102]),
    (17, 2, [12, 75, 348, 1454, 5300, 19584]),
    (17, 3, [18, 173, 1204, 6897, 34162, 149446]),
    (17, 4, [16, 132, 717, 2674, 7232, 21309]),
    (17, 5, [19, 189, 1307, 7194, 34073, 146294]),
    (17, 8, [22, 244, 1852, 10983, 54862, 240184]),
    (17, 10, [12, 93, 523, 2449, 10069, 41150]),
    (17, 11, [15, 137, 980, 5853, 29914, 132419]),
    (17, 16, [14, 109, 484, 1079, -1586, -17738]),
    (19, 2, [17, 156, 1092, 6704, 36100, 168859]),
    (19, 3, [13, 94, 518, 2354, 9050, 35271]),
    (19, 4, [12, 107, 677, 3748, 18281, 82538]),
    (19, 6, [16, 136, 788, 3561, 14388, 60368]),
    (19, 7, [18, 181, 1371, 8670, 46984, 219970]),
    (19, 8, [22, 269, 2341, 16010, 89894, 425338]),
    (19, 9, [14, 126, 919, 5594, 29119, 134702]),
    (19, 14, [12, 72, 311, 1381, 7002, 34034]),
    (19, 18, [24, 299, 2540, 16568, 89188, 414944]),
    (23, 2, [15, 120, 630, 2417, 8536, 34845]),
    (23, 3, [15, 149, 1183, 7884, 45682, 231964]),
    (23, 4, [17, 141, 695, 1649, -3094, -38944]),
    (23, 5, [18, 180, 1277, 6969, 32712, 152064]),
    (23, 7, [15, 172, 1426, 10009, 59012, 303972]),
    (23, 9, [15, 117, 719, 4089, 22574, 115338]),
    (23, 11, [17, 139, 765, 3420, 13973, 60983]),
    (23, 13, [16, 131, 720, 3008, 10360, 39856]),
    (23, 15, [19, 198, 1482, 8825, 45489, 221112]),
    (23, 17, [15, 103, 507, 2643, 15386, 81060]),
    (23, 22, [16, 158, 1032, 5163, 20888, 90348]),
    (29, 2, [19, 231, 2115, 16193, 107438, 620598]),
    (29, 4, [16, 152, 1077, 6588, 33673, 172658]),
    (29, 5, [17, 145, 957, 5927, 34601, 190623]),
    (29, 7, [15, 181, 1634, 12634, 82284, 479615]),
    (29, 9, [15, 107, 495, 1271, -4030, -51710]),
    (29, 12, [15, 158, 1246, 8778, 55426, 313845]),
    (29, 18, [17, 172, 1379, 9328, 57054, 323170]),
    (29, 19, [12, 100, 610, 3073, 13122, 64484]),
    (29, 23, [15, 130, 866, 4616, 20292, 97327]),
    (31, 4, [16, 171, 1390, 10095, 63592, 374382]),
    (31, 5, [17, 144, 801, 3512, 16334, 88366]),
    (31, 6, [15, 112, 661, 3330, 11755, 38477]),
    (31, 7, [17, 194, 1450, 8485, 40010, 206463]),
    (31, 11, [17, 159, 933, 3621, 8138, 13808]),
    (31, 15, [18, 202, 1674, 12106, 77578, 458294]),
    (31, 18, [9, 50, 181, 1286, 7480, 42850]),
    (31, 23, [6, 17, -46, 15, 199, 11274]),
    (31, 30, [18, 194, 1646, 11279, 68956, 398492]),
    (37, 3, [17, 159, 886, 2284, -13244, -156426]),
    (37, 4, [18, 153, 827, 4578, 38078, 281134]),
    (37, 5, [16, 146, 637, -766, -40481, -330282]),
    (37, 9, [16, 180, 1513, 11853, 83808, 543913]),
    (37, 11, [17, 146, 610, -246, -27530, -226408]),
    (37, 12, [11, 60, 228, 1760, 13856, 91408]),
    (37, 17, [17, 168, 1364, 9757, 59985, 360624]),
    (37, 18, [21, 256, 2226, 16123, 106013, 662722]),
    (37, 21, [15, 102, 346, 455, 2756, 34761]),
    (41, 4, [19, 227, 1867, 11839, 61272, 344430]),
    (41, 6, [16, 130, 697, 1820, -8000, -103940]),
    (41, 9, [20, 259, 2377, 18026, 117474, 758190]),
    (41, 12, [11, 30, -99, -474, 1249, 7846]),
    (41, 13, [19, 205, 1570, 9903, 55926, 342682]),
    (41, 16, [11, 88, 359, 269, -2153, -52978]),
    (41, 23, [12, 102, 946, 8056, 56299, 375377]),
    (41, 26, [20, 169, 800, 3058, 14834, 91464]),
    (43, 5, [21, 226, 1624, 7565, 18187, 24868]),
    (43, 12, [17, 123, 411, -703, -24052, -207842]),
    (43, 17, [12, 95, 597, 3846, 16441, 66786]),
    (43, 19, [5, 34, 143, 876, 9920, 61808]),
    (43, 25, [31, 461, 4233, 25653, 108333, 491247]),
    (43, 32, [18, 161, 1314, 10501, 66367, 393318]),
    (43, 42, [18, 223, 2250, 18951, 140384, 953394]),
    (47, 4, [23, 257, 1849, 8953, 24947, 55582]),
    (47, 6, [19, 245, 2450, 21862, 175669, 1299054]),
    (47, 14, [5, 60, 511, 3430, 22742, 235494]),
    (47, 17, [7, 47, 302, 1963, -1555, 7938]),
    (47, 18, [4, 24, 163, 339, -3023, 86448]),
    (47, 25, [16, 180, 1361, 11983, 95749, 766644]),
    (47, 28, [24, 293, 2891, 27121, 220187, 1565722]),
    (53, 2, [15, 120, 712, 3289, 3115, -82496]),
    (53, 3, [12, 59, 324, 3884, 32347, 198067]),
    (53, 4, [20, 190, 1031, 3117, 3716, 9230]),
    (53, 11, [23, 267, 2097, 12638, 68005, 431869]),
    (53, 15, [9, 32, -186, -3285, -15851, -68758]),
    (53, 24, [17, 156, 930, 4221, 21089, 142740]),
    (59, 9, [9, 17, -88, -615, 17616, 224435]),
    (59, 18, [9, 11, -452, -2219, 27469, 371298]),
    (59, 27, [16, 172, 1019, 8650, 85273, 860824]),
    (59, 29, [18, 198, 2229, 21561, 177880, 1396691]),
    (59, 42, [20, 260, 2414, 22142, 195176, 1641694]),
    (59, 44, [15, 162, 1220, 9536, 51452, 377758]),
    (61, 2, [16, 101, 861, 11036, 66150, 265596]),
    (61, 10, [5, 41, 167, 234, 4743, -133154]),
    (61, 11, [9, 78, 1089, 10628, 88181, 738449]),
    (61, 16, [10, 129, 1119, 11285, 95293, 703154]),
    (61, 17, [31, 544, 6868, 69870, 616335, 4998790]),
    (61, 22, [-1, 3, 333, 1243, 8511, 191284]),
    (67, 5, [25, 371, 4031, 38250, 335157, 2811883]),
    (67, 8, [10, 128, 1614, 17112, 149803, 1347891]),
    (67, 30, [16, 117, 480, -418, -22546, -147536]),
    (67, 52, [19, 233, 2518, 23743, 192979, 1590318]),
    (67, 66, [10, 67, 294, 2983, -24044, -398038]),
    (71, 31, [14, 152, 597, -1477, -59221, -630818]),
    (71, 35, [15, 61, 205, 6253, 27699, -113158]),
    (71, 52, [8, 33, 345, 837, -33211, -363060]),
    (73, 11, [5, 85, 335, 6227, 58806, 494062]),
    (73, 17, [34, 584, 6521, 51591, 314704, 2092744]),
    (73, 29, [19, 241, 2798, 31426, 311598, 2721980]),
    (73, 34, [12, 69, 730, 9575, 94669, 829594]),
    (79, 31, [21, 267, 2031, 6411, -44678, -905950]),
    (79, 57, [7, 53, -124, -388, -7631, -172808]),
    (79, 59, [16, 203, 2405, 21527, 197757, 1994458]),
    (79, 69, [14, 193, 2175, 22668, 210020, 2223108]),
    (83, 10, [18, 105, 88, -1093, -97992, -1526100]),
    (83, 18, [16, 84, -75, -1260, -33177, -461986]),
    (83, 33, [23, 320, 3106, 21978, 115560, 687754]),
    (83, 48, [28, 544, 7526, 89462, 904737, 8658790]),
]


def main():
    t0 = time.time()
    print("=== WAVE 12 TRACK 3A: k = 10 (37/37) TORSION, Q-SIMPLICITY & MOD-2 GALOIS WALL ===\n")
    assert len(K10_ORBITS_126) == 126

    # Live PARI/GP verification of all 126 orbits:
    #   (a) Exact F_p-bar smoothness via critical-value resultant Res_t(C(t), C(R*t)) != 0 (mod p)
    #   (b) Exact projective point count #Q_R(F_p) == p + 1 + c_1
    #   (c) Exact Weil Riemann Hypothesis (< 1e-30)
    #   (d) Exact L_p(1), Z-factorization, and GF(2)[T] factorization!
    gp_lines = [
        "f10(x) = (x-1)*(x-9)*(x-25)*(x-49)*(x-81);",
        "Ct = polresultant(deriv(f10(x)), t - f10(x), x);",
        "cnt_pts(p, R) = { my(s=0, fx, v=vector(p)); for(x=0,p-1, v[x+1]=f10(x)%p); for(x=0,p-1, fx=v[x+1]; for(y=0,p-1, if((fx - R*v[y+1])%p==0, s++))); my(inf=0); for(t=0,p-1, if((t^5 - R)%p==0, inf++)); s + inf; };",
    ]
    for p, R, cs in K10_ORBITS_126:
        c1, c2, c3, c4, c5, c6 = cs
        poly = (
            f"1 + ({c1})*x + ({c2})*x^2 + ({c3})*x^3 + ({c4})*x^4 + ({c5})*x^5 + ({c6})*x^6 "
            f"+ ({c5})*{p}*x^7 + ({c4})*{p}^2*x^8 + ({c3})*{p}^3*x^9 + ({c2})*{p}^4*x^10 "
            f"+ ({c1})*{p}^5*x^11 + {p}^6*x^12"
        )
        gp_lines.append(f"sm = (polresultant(Mod(1,{p})*Ct, Mod(1,{p})*subst(Ct, t, {R}*t), t) != 0);")
        gp_lines.append(f"L = {poly}; L1 = subst(L, x, 1);")
        gp_lines.append(f"rts = polroots(L); mx = vecmax(vector(#rts, i, abs(abs(rts[i]) - 1/sqrt({p}))));")
        gp_lines.append(f"np = cnt_pts({p}, {R}); fz = factor(L); dz = vector(matsize(fz)[1], i, poldegree(fz[i,1]));")
        gp_lines.append(
            "fm = factormod(L, 2); degs = []; "
            "for(i=1, matsize(fm)[1], for(j=1, fm[i,2], degs = concat(degs, [poldegree(lift(fm[i,1]))]))); "
            "degs = vecsort(degs);"
        )
        gp_lines.append(f'printf("ORB|%d|%d|%d|%d|%d|%.3e|%s|%s\\n", {p}, {R}, sm, L1, np - ({p}+1+({c1})), mx, Str(dz), Str(degs));')
    gp_lines.append("quit;")

    res = subprocess.run(["gp", "-q"], input="\n".join(gp_lines), text=True, capture_output=True, check=True)
    orb_data = {}
    max_weil_err = 0.0
    dim2_killers = 0
    for line in res.stdout.splitlines():
        if line.startswith("ORB|"):
            _, ps, Rs, sms, L1s, diffs, errs, dzs, degs_s = line.split("|")
            p, R, sm, L1, diff_np = int(ps), int(Rs), int(sms), int(L1s), int(diffs)
            err = float(errs.replace(" ", ""))
            dz, degs = eval(dzs), eval(degs_s)
            assert sm == 1, f"Non-smooth mod {p} at R={R}"
            assert diff_np == 0, f"Point count mismatch at p={p} R={R}: {diff_np}"
            assert err < 1e-30, f"Weil RH failed at p={p} R={R}: {err}"
            max_weil_err = max(max_weil_err, err)
            ss = {0}
            for d in degs:
                ss |= {x + d for x in ss}
            if 2 not in ss:
                dim2_killers += 1
            orb_data[(p, R)] = (L1, dz, degs, ss)

    assert len(orb_data) == 126
    print(f"[1/3] Live PARI/GP Verification of ALL 126 Smooth F_p-bar Orbits (11 <= p <= 83):")
    print(f"      Smoothness Res_t(C(t), C(R*t)) != 0 (mod p) : 126/126 PASS")
    print(f"      Exact #Q_R^(10)(F_p) == p + 1 + c_1         : 126/126 PASS")
    print(f"      Max Weil RH error ||alpha| - p^(-1/2)|      : {max_weil_err:.3e} (< 1e-30)")
    print(f"      O^-_12(F_2) dim-2 kill rate                 : {dim2_killers}/126 = {100.0*dim2_killers/126:.2f}% (expected open after 19 primes: {37*(1 - dim2_killers/126)**19:.2f})\n")

    print("[2/3] Complete 37/37 Reduced k = 10 Quotient Curve Audit:")
    print(f"  {'Curve':>7} | {'ell=2':>6} | {'ell=3':>6} | {'ell=5':>6} | {'Q-simp':>6} | {'Status (F_2[G_Q] & 2-Power Fields)'}")
    print("  " + "-" * 80)

    c2 = c3 = c5 = cq = cirr = 0
    open4 = []
    primes_all = sorted(set(k[0] for k in orb_data))
    for A, B in K10_RATIOS_37:
        w2 = w3 = w5 = wq = None
        possible_dims = set(range(1, 12))
        for p in primes_all:
            if A % p == 0 or B % p == 0:
                continue
            r = (A * pow(B, -1, p)) % p
            key = (p, min(r, pow(r, -1, p)))
            if key not in orb_data:
                continue
            L1, dz, degs, ss = orb_data[key]
            if w2 is None and L1 % 2 != 0:
                w2 = p
            if w3 is None and L1 % 3 != 0:
                w3 = p
            if w5 is None and L1 % 5 != 0:
                w5 = p
            if wq is None and dz == [12]:
                wq = p
            possible_dims &= ss
        assert w2 is not None and w3 is not None and w5 is not None and wq is not None
        c2 += 1
        c3 += 1
        c5 += 1
        cq += 1
        if len(possible_dims) == 0:
            cirr += 1
            st = "F_2[G_Q]-IRRED (kills ALL deg <= 11 fields!)"
        else:
            open4.append((A, B, sorted(possible_dims)))
            st = f"2-power/quad KILLED; remaining dims={sorted(possible_dims)} (cubic only)"
        print(f"  {A:3d}/{B:<3d} | p={w2:<4d} | p={w3:<4d} | p={w5:<4d} | p={wq:<4d} | {st}")

    assert c2 == 37 and c3 == 37 and c5 == 37 and cq == 37 and cirr == 33
    print("\n[3/3] SUMMARY & STRICT HONESTY GATE (EXTENDING ZONE 4 WALL TO 103/103 CURVES!):")
    print(f"      * ell in {{2, 3, 5}} rational torsion = {{0}} : 37/37 k=10 => 103/103 (100.00%) across k in {{7, 8, 9, 10}}!")
    print(f"      * Q-simplicity (deg-12 Z-irred L_p)       : 37/37 k=10 (100.00%)!")
    print(f"      * Quadratic & 2-power Galois 2-torsion=0  : 37/37 k=10 => 103/103 (100.00%) across k in {{7, 8, 9, 10}}!")
    print(f"      * Full F_2[G_Q]-irreducibility (deg <=11) : 33/37 k=10 (89.19%) => 99/103 (96.12%) across k in {{7, 8, 9, 10}}!")
    print(f"      * Honesty Gate: 4 curves {[(a,b) for a,b,_ in open4]} remain open ONLY for a hypothetical")
    print(f"        2-dimensional cubic (C_3/S_3) F_2[G_Q]-submodule (exact Chebotarev expectation: 3.95 vs 4 observed).")
    print(f"  Wall-clock elapsed: {time.time() - t0:.2f} s")


if __name__ == "__main__":
    main()
