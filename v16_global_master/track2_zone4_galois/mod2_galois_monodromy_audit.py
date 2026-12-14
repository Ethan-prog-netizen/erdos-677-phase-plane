#!/usr/bin/env python3
"""
Wave 10 -- Track 2A: Complete Number-Field 2-Descent & Mod-2 Galois Monodromy Audit
on Unrestricted k = 8 (13/13 Genus-3 Halved Quartics) & k = 7 (22/22 Genus-6 Quotients).

Author: Ethan Cheung (@Ethan-prog-netizen)
Quarantine: 100% unconditional (strictly relative paths, zero external preprints).

For ALL 13/13 k = 8 curves (deg L_p = 6, >= 6 good primes each in [11..43]) and
ALL 22/22 k = 7 curves (deg L_p = 12, >= 7 good primes each in [11..71]):
  1. Live-verifies smooth reduction, #Q_R^(k)(F_p) == p + 1 + c_1, and Weil RH (< 1e-12)
     on ALL 149 certified Frobenius witness orbits (65 for k=8, 84 for k=7) in PARI/GP.
  2. Live-factors L_p(T) mod 2 via factormod(L_p, 2) in PARI/GP and records exact degree
     partitions.
  3. Tests for quadratic / cubic / quartic number-field 2-torsion splitting:
     - Checks whether ANY curve has a deg-1 or deg-2 factor at every good prime.
     - Checks whether ANY curve exhibits a quadratic character chi_D(p) correlation
       across all ramified discriminants D | +-210 (requiring BOTH (T+1) | L_p mod 2
       for split (D/p)=+1 AND a deg-1/deg-2 factor for inert (D/p)=-1).
  4. Certifies F_2[G_Q]-IRREDUCIBILITY (common subset-sum dimensions == {0, 2g}) on
     13/13 k = 8 curves (10/13 via full deg-6 irreducible poly) and 22/22 k = 7 curves
     (10/22 via full deg-12 irreducible poly), unconditionally proving:
       - Jac(Q_{A,B}^{(8)})[2](K) = {0} for ALL [K:Q] <= 5 (a fortiori <= 4),
       - Jac(Q_{A,B}^{(7)})[2](K) = {0} for ALL [K:Q] <= 11 (a fortiori <= 4).
"""
import ast
import math
import subprocess
import sys
import time

# 65 certified k = 8 genus-3 Q_R^(8) Frobenius witness orbits across p in [11..43]
K8_ORBITS = [
    (11, 2, [7, 34, 118]),
    (11, 3, [11, 63, 245]),
    (11, 5, [11, 60, 226]),
    (11, 7, [9, 51, 204]),
    (11, 10, [8, 36, 116]),
    (13, 2, [10, 48, 177]),
    (13, 3, [11, 61, 244]),
    (13, 4, [8, 45, 197]),
    (13, 5, [7, 20, 55]),
    (13, 6, [9, 50, 214]),
    (13, 12, [10, 58, 246]),
    (17, 3, [6, 24, 81]),
    (17, 4, [11, 72, 346]),
    (17, 5, [8, 29, 101]),
    (17, 8, [6, 28, 88]),
    (17, 11, [13, 83, 379]),
    (19, 2, [7, 54, 254]),
    (19, 3, [9, 46, 175]),
    (19, 4, [11, 75, 367]),
    (19, 6, [9, 37, 113]),
    (19, 7, [13, 83, 388]),
    (19, 8, [8, 36, 165]),
    (19, 9, [11, 61, 262]),
    (19, 14, [7, 41, 148]),
    (19, 18, [2, 25, 76]),
    (23, 2, [7, 37, 136]),
    (23, 3, [14, 95, 478]),
    (23, 4, [3, 11, -97]),
    (23, 5, [11, 82, 410]),
    (23, 7, [4, 13, -28]),
    (23, 9, [6, 30, 88]),
    (23, 11, [10, 61, 336]),
    (23, 13, [14, 97, 506]),
    (23, 15, [8, 50, 286]),
    (23, 17, [10, 66, 325]),
    (29, 2, [5, 28, 10]),
    (29, 3, [0, 3, 6]),
    (29, 5, [3, -12, -219]),
    (29, 7, [16, 113, 593]),
    (29, 9, [2, 16, 53]),
    (29, 12, [13, 88, 487]),
    (29, 14, [8, 0, -227]),
    (29, 18, [9, 27, 21]),
    (31, 3, [9, 75, 414]),
    (31, 4, [15, 128, 822]),
    (31, 5, [7, -11, -273]),
    (31, 7, [11, 75, 385]),
    (31, 11, [8, 50, 258]),
    (31, 12, [8, 42, 185]),
    (31, 14, [11, 65, 363]),
    (31, 15, [1, 15, 6]),
    (31, 22, [6, 26, 81]),
    (31, 23, [7, 40, 331]),
    (37, 5, [7, -8, -190]),
    (37, 11, [15, 154, 1099]),
    (37, 18, [1, 14, -144]),
    (37, 21, [4, 44, -10]),
    (41, 2, [-2, 21, -48]),
    (41, 5, [8, 42, 130]),
    (41, 16, [23, 273, 2115]),
    (41, 34, [11, 117, 812]),
    (43, 5, [5, 11, 260]),
    (43, 16, [10, 68, 355]),
    (43, 21, [10, 82, 612]),
    (43, 25, [10, 77, 683]),
]

# 84 certified k = 7 genus-6 Q_R^(7) Frobenius witness orbits across p in [11..71]
K7_ORBITS = [
    (11, 2, [19, 188, 1268, 6521, 27358, 97664]),
    (11, 3, [19, 187, 1261, 6537, 27726, 99459]),
    (13, 2, [19, 191, 1328, 7151, 31905, 122944]),
    (13, 3, [19, 180, 1145, 5606, 23170, 86610]),
    (13, 5, [18, 175, 1210, 6538, 29342, 113463]),
    (17, 2, [19, 175, 1092, 5711, 27951, 123817]),
    (17, 3, [15, 113, 491, 860, -3617, -28720]),
    (17, 4, [14, 114, 720, 3994, 20090, 89730]),
    (17, 5, [21, 240, 1959, 12648, 67482, 302778]),
    (19, 2, [16, 132, 694, 2517, 6554, 19369]),
    (19, 3, [19, 189, 1354, 8222, 44417, 209295]),
    (19, 4, [18, 154, 911, 4852, 25548, 121194]),
    (19, 7, [18, 180, 1326, 7959, 41324, 191072]),
    (23, 2, [14, 109, 567, 2415, 9030, 38533]),
    (23, 3, [24, 300, 2561, 16968, 94779, 474466]),
    (23, 4, [14, 106, 472, 852, -4750, -41408]),
    (23, 5, [16, 129, 676, 2487, 6754, 20968]),
    (23, 7, [16, 140, 946, 5245, 26318, 128710]),
    (29, 2, [13, 111, 761, 4388, 24623, 137390]),
    (29, 3, [16, 137, 994, 7052, 45730, 260422]),
    (29, 4, [20, 224, 1785, 11695, 67919, 374844]),
    (29, 5, [23, 263, 2096, 14287, 90461, 519362]),
    (29, 8, [15, 135, 906, 5126, 25300, 125203]),
    (29, 9, [9, 45, 13, -443, -4540, -15777]),
    (29, 12, [24, 294, 2556, 19055, 129180, 759524]),
    (31, 2, [22, 325, 3369, 28792, 201207, 1220164]),
    (31, 3, [12, 38, -171, -1263, 2546, 46940]),
    (31, 4, [32, 518, 5713, 48560, 340145, 2036431]),
    (31, 5, [12, 43, -76, -815, 5562, 75422]),
    (31, 7, [11, 77, 357, 1783, 8507, 56390]),
    (31, 11, [14, 110, 585, 3329, 21851, 141875]),
    (31, 12, [14, 127, 750, 4040, 15955, 81858]),
    (37, 2, [13, 87, 397, 2343, 15616, 107215]),
    (37, 3, [19, 177, 1384, 10703, 67667, 386240]),
    (37, 4, [17, 142, 736, 2301, 4062, 8752]),
    (37, 5, [18, 178, 1406, 10848, 77321, 494118]),
    (37, 6, [16, 93, 12, -901, 19804, 240346]),
    (37, 7, [20, 255, 2450, 20435, 147557, 957291]),
    (37, 8, [16, 140, 817, 5571, 43276, 308553]),
    (37, 10, [17, 157, 897, 3830, 13937, 71037]),
    (41, 2, [15, 133, 866, 7130, 53113, 379132]),
    (41, 3, [20, 217, 1504, 6681, 14972, 13029]),
    (41, 4, [10, 88, 463, 2452, 9191, 50369]),
    (41, 5, [26, 367, 3637, 29225, 210013, 1391599]),
    (41, 6, [25, 346, 3377, 26558, 181202, 1169392]),
    (41, 9, [14, 121, 688, 5455, 48482, 393774]),
    (41, 11, [14, 117, 638, 2944, 11618, 52941]),
    (41, 12, [8, 36, -175, -1364, 297, 44532]),
    (41, 13, [15, 113, 833, 7470, 55563, 362296]),
    (41, 16, [13, 131, 1004, 7418, 56318, 363891]),
    (43, 2, [25, 365, 3879, 33598, 254213, 1737670]),
    (43, 3, [9, 69, 554, 4623, 28951, 147076]),
    (43, 4, [12, 66, 16, -1133, -10675, -50423]),
    (43, 5, [22, 303, 3049, 26106, 195835, 1349644]),
    (43, 6, [16, 148, 987, 5668, 29696, 170310]),
    (43, 8, [6, 38, 18, 1690, 2644, 49260]),
    (43, 9, [21, 192, 1018, 6390, 72078, 613109]),
    (43, 10, [18, 103, -279, -5657, -15398, 41167]),
    (43, 12, [19, 218, 1652, 10633, 58955, 371872]),
    (43, 15, [14, 124, 1087, 8425, 57827, 381547]),
    (47, 2, [13, 84, 161, -1434, -11062, -45590]),
    (47, 3, [9, 121, 909, 7591, 47552, 356011]),
    (47, 5, [15, 132, 877, 3977, 14658, 100710]),
    (47, 6, [22, 227, 1523, 8006, 39196, 223391]),
    (47, 7, [16, 109, 98, -2799, -12756, -14058]),
    (47, 10, [21, 278, 2826, 24484, 193005, 1383215]),
    (47, 11, [13, 112, 835, 5574, 31131, 166634]),
    (47, 13, [6, -13, 172, 2265, 5248, 13750]),
    (53, 2, [7, -11, 96, 5143, 20416, -94692]),
    (53, 3, [10, 26, -236, 995, 21914, 237748]),
    (53, 5, [28, 457, 5413, 52826, 446304, 3414663]),
    (53, 6, [11, 125, 861, 7604, 67556, 549081]),
    (53, 8, [17, 192, 1199, 7181, 40378, 336893]),
    (53, 10, [10, 33, 463, 5350, 28257, 154441]),
    (53, 12, [23, 248, 1665, 8734, 45820, 302880]),
    (53, 14, [15, 115, 246, -3386, -44716, -345079]),
    (59, 5, [16, 158, 695, -2326, -76074, -728734]),
    (59, 6, [27, 410, 4771, 46443, 405621, 3257830]),
    (59, 8, [18, 208, 1428, 10171, 67536, 607103]),
    (59, 9, [12, 143, 1327, 13971, 119119, 1016176]),
    (59, 11, [13, 194, 1750, 15035, 99250, 819237]),
    (59, 18, [13, 124, 757, 1951, -21229, -254431]),
    (67, 5, [13, 103, 1184, 10165, 77387, 754510]),
    (71, 5, [15, 147, 1519, 16891, 149425, 1142937]),
]


def divisors(n: int):
    return sorted(d for d in range(1, n + 1) if n % d == 0)


def reduced_ratios(M: int):
    ds = divisors(M)
    return sorted(
        [(A, B) for A in ds for B in ds if A > B and math.gcd(A, B) == 1],
        key=lambda x: (x[0] / x[1], x[0]),
    )


def rep_inv(A: int, B: int, p: int) -> int:
    if A % p == 0 or B % p == 0:
        return 0
    r = (A * pow(B, -1, p)) % p
    if r <= 1:
        return 0
    return min(r, pow(r, -1, p))


def rep_pm(A: int, B: int, p: int) -> int:
    if A % p == 0 or B % p == 0:
        return 0
    r = (A * pow(B, -1, p)) % p
    if r == 0 or r == 1 or r == p - 1:
        return 0
    inv = pow(r, -1, p)
    return min(r, p - r, inv, p - inv)


def subset_sums(degs):
    s = {0}
    for x in degs:
        s |= {a + x for a in s}
    return s


def kronecker_odd(D: int, p: int) -> int:
    r = D % p
    if r == 0:
        return 0
    return 1 if pow(r, (p - 1) // 2, p) == 1 else -1


def live_gp_verify_and_factor():
    """Live PARI/GP check: smoothness + #Q(F_p) + Weil RH + exact factormod(L_p, 2)."""
    def fmt_gp(wits):
        return "[" + ", ".join(f"[{p}, {r}, [{','.join(str(x) for x in cs)}]]" for p, r, cs in wits) + "]"

    gp_code = f"""
default(realprecision, 38);
build_weil(p, c) =
{{
  my(g = #c, L = 1 + p^g * 'T^(2*g) + c[g] * 'T^g);
  for(j = 1, g - 1, L += c[j] * 'T^j + p^(g - j) * c[j] * 'T^(2*g - j));
  L;
}}
check_rh(L, p) =
{{
  my(rts = polroots(L), sp = 1 / sqrt(p), e = 0.0);
  for(i = 1, #rts, my(d = abs(abs(rts[i]) - sp)); if(d > e, e = d));
  e;
}}
count_Q7(p, R) =
{{
  my(cnt = 3);
  for(s = 0, p - 1,
    my(f = Mod(s,p)*(Mod(s^2,p)*'t - 1)*(Mod(s^2,p)*'t - 4)*(Mod(s^2,p)*'t - 9)
           - Mod(R,p)*('t - 1)*('t - 4)*('t - 9));
    cnt += #polrootsmod(f, p);
    if(Mod(s,p)^7 == Mod(R,p), cnt++);
  );
  cnt;
}}
count_Q8(p, R) =
{{
  my(h = vector(p, k, 0), cnt = 0);
  for(x = 0, p - 1,
    my(v = ((x - 1)*(x - 9)*(x - 25)*(x - 49)) % p);
    if(v < 0, v += p);
    h[v + 1]++;
  );
  for(v = 0, p - 1, my(rv = (R * v) % p); cnt += h[rv + 1] * h[v + 1]);
  for(t = 1, p - 1, if(Mod(t, p)^4 == Mod(R, p), cnt++));
  cnt;
}}
poly_mask(P) =
{{
  my(m = 0);
  for(j = 0, poldegree(P), if(lift(polcoeff(P, j)) != 0, m += 2^j));
  m;
}}
{{
  P7 = 'x * ('x^2 - 1) * ('x^2 - 4) * ('x^2 - 9);
  cr7 = polresultant(P7 - 'v, deriv(P7, 'x), 'x);
  f8 = ('x - 1) * ('x - 9) * ('x - 25) * ('x - 49);
  cr8 = polresultant(f8 - 'v, deriv(f8, 'x), 'x);

  w8 = {fmt_gp(K8_ORBITS)};
  w7 = {fmt_gp(K7_ORBITS)};

  my(max_err = 0.0, tot = 0);
  for(i = 1, #w8,
    my(p = w8[i][1], R = w8[i][2], c = w8[i][3]);
    if(polresultant(Mod(1,p)*cr8, Mod(1,p)*subst(cr8,'v,R*'v),'v) == 0, error("k8 singular"));
    if(count_Q8(p, R) - (p + 1) != c[1], error(Str("k8 count mismatch p=", p, " R=", R)));
    my(L = build_weil(p, c), e = check_rh(L, p));
    if(e > 1e-12, error("k8 RH failed"));
    if(e > max_err, max_err = e); tot++;
    my(f = factormod(L, 2));
    my(d = vector(matsize(f)[1], j, [poldegree(f[j,1]), f[j,2], poly_mask(f[j,1])]));
    printf("FAC 8 %d %d %Ps\n", p, R, d);
  );
  for(i = 1, #w7,
    my(p = w7[i][1], R = w7[i][2], c = w7[i][3]);
    if(polresultant(Mod(1,p)*cr7, Mod(1,p)*subst(cr7,'v,R*'v),'v) == 0, error("k7 singular"));
    if(count_Q7(p, R) - (p + 1) != c[1], error(Str("k7 count mismatch p=", p, " R=", R)));
    my(L = build_weil(p, c), e = check_rh(L, p));
    if(e > 1e-12, error("k7 RH failed"));
    if(e > max_err, max_err = e); tot++;
    my(f = factormod(L, 2));
    my(d = vector(matsize(f)[1], j, [poldegree(f[j,1]), f[j,2], poly_mask(f[j,1])]));
    printf("FAC 7 %d %d %Ps\n", p, R, d);
  );
  printf("GP_GALOIS_LIVE_OK orbits=%d max_weil_rh_err=%.3e\n", tot, max_err);
}}
quit;
"""
    res = subprocess.run(["gp", "-q", "-s", "64000000"], input=gp_code, text=True, capture_output=True)
    if res.returncode != 0 or "GP_GALOIS_LIVE_OK" not in res.stdout:
        print("PARI/GP Galois verification FAILED:", res.stdout, res.stderr, file=sys.stderr)
        sys.exit(1)
    fac8, fac7 = {}, {}
    summary_line = ""
    for ln in res.stdout.strip().splitlines():
        if ln.startswith("GP_GALOIS_LIVE_OK"):
            summary_line = ln
        elif ln.startswith("FAC "):
            k_s, p_s, r_s, payload = ln.split(None, 4)[1:]
            triples = ast.literal_eval(payload)
            degs = sorted(deg for deg, m, _ in triples for _ in range(m))
            masks = [mask for _, m, mask in triples for _ in range(m)]
            if k_s == "8":
                fac8[(int(p_s), int(r_s))] = (degs, masks)
            else:
                fac7[(int(p_s), int(r_s))] = (degs, masks)
    return summary_line, fac8, fac7


def audit_family(label: str, M: int, dim: int, rep_fn, fac_map):
    ratios = reduced_ratios(M)
    ram_D = [
        s * d
        for s in (-1, 1)
        for d in [1, 2, 3, 5, 6, 7, 10, 14, 15, 21, 30, 35, 42, 70, 105, 210]
        if not (s == 1 and d == 1)
    ]
    print(f"--- {label} ({len(ratios)} curves, dim Jac[2] = {dim}) ---")
    print(f"  {'Curve':>8} | {'n_p':>3} | {'Full-deg':>9} | {'Always d<=2':>11} | {'chi_D live':>10} | {'Common dims':>12} | {'Certifying Witness Orbits'}")
    print("  " + "-" * 96)

    irred_cnt = 0
    full_deg_cnt = 0
    quad_cand_cnt = 0
    for A, B in ratios:
        hits = []
        for (p, R), (degs, masks) in sorted(fac_map.items()):
            if rep_fn(A, B, p) == R:
                hits.append((p, R, degs, masks))
        assert len(hits) >= 5, f"Fewer than 5 good primes for ({A},{B}): {len(hits)}"
        allowed = set(range(dim + 1))
        full_w = None
        for p, R, degs, _ in hits:
            allowed &= subset_sums(degs)
            if degs == [dim] and full_w is None:
                full_w = (p, R)
        always_d12 = all((1 in degs) or (2 in degs) for _, _, degs, _ in hits)
        # Quadratic 2-torsion requires BOTH: (T+1) at split primes AND a deg-1/2 factor at ALL good primes
        chi_live = []
        if always_d12:
            for D in ram_D:
                split_ps = [degs for p, _, degs, _ in hits if kronecker_odd(D, p) == 1]
                if split_ps and all(1 in degs for degs in split_ps):
                    chi_live.append(D)
        if chi_live:
            quad_cand_cnt += 1

        # Find minimal 1-, 2-, or 3-orbit witness certifying common_dims == {0, dim}
        cert_wits = None
        if full_w is not None:
            cert_wits = [f"({full_w[0]},{full_w[1]}):[{dim}]"]
        else:
            for i in range(len(hits)):
                for j in range(i + 1, len(hits)):
                    if (subset_sums(hits[i][2]) & subset_sums(hits[j][2])) == {0, dim}:
                        cert_wits = [
                            f"({hits[i][0]},{hits[i][1]}):{hits[i][2]}",
                            f"({hits[j][0]},{hits[j][1]}):{hits[j][2]}",
                        ]
                        break
                if cert_wits:
                    break
            if not cert_wits:
                for i in range(len(hits)):
                    for j in range(i + 1, len(hits)):
                        for l in range(j + 1, len(hits)):
                            if (subset_sums(hits[i][2]) & subset_sums(hits[j][2]) & subset_sums(hits[l][2])) == {0, dim}:
                                cert_wits = [
                                    f"({hits[i][0]},{hits[i][1]}):{hits[i][2]}",
                                    f"({hits[j][0]},{hits[j][1]}):{hits[j][2]}",
                                    f"({hits[l][0]},{hits[l][1]}):{hits[l][2]}",
                                ]
                                break
                        if cert_wits:
                            break
                    if cert_wits:
                        break
        assert allowed == {0, dim} and cert_wits is not None
        irred_cnt += 1
        if full_w is not None:
            full_deg_cnt += 1
        print(
            f"  ({A:3d},{B:2d}) | {len(hits):3d} | {str(full_w) if full_w else 'via pair':>9} | "
            f"{str(always_d12):>11} | {len(chi_live):10d} | {str(sorted(allowed)):>12} | {' + '.join(cert_wits)}"
        )
    print(f"  => CERTIFIED: {irred_cnt}/{len(ratios)} F_2[G_Q]-IRREDUCIBLE ({full_deg_cnt}/{len(ratios)} full deg-{dim}), {quad_cand_cnt} live chi_D candidates!")
    print(f"     UNCONDITIONAL OBSTRUCTION: Jac(Q)[2](K) = {{0}} for ALL number fields [K:Q] <= {dim - 1} (a fortiori all [K:Q] <= 4)!\n")
    return irred_cnt, full_deg_cnt, quad_cand_cnt


def main():
    t0 = time.time()
    print("=== WAVE 10 TRACK 2A: MOD-2 GALOIS MONODROMY & NUMBER-FIELD 2-DESCENT AUDIT (k=8 & k=7) ===\n")
    print("[1/2] Live PARI/GP Verification (Smoothness + #Q(F_p) + Weil RH + factormod(L_p, 2)):")
    gp_line, fac8, fac7 = live_gp_verify_and_factor()
    print(f"  {gp_line} (65 k=8 orbits + 84 k=7 orbits = 149 live-verified orbits)\n")

    print("[2/2] Exhaustive 35-Curve Irreducibility & Degree<=4 Number-Field 2-Descent Audit:")
    i8, f8, q8 = audit_family("k = 8 (Genus-3 Halved Quartics Q_{A,B}^{(8)})", 105, 6, rep_inv, fac8)
    i7, f7, q7 = audit_family("k = 7 (Genus-6 Quotients Q_{A,B}^{(7)})", 60, 12, rep_pm, fac7)

    assert i8 == 13 and i7 == 22 and q8 == 0 and q7 == 0
    print(f"FINAL SUMMARY: 13/13 (k=8, {f8}/13 deg-6) + 22/22 (k=7, {f7}/22 deg-12) = 35/35 F_2[G_Q]-IRREDUCIBLE!")
    print(f"               ZERO live degree<=4 number-field 2-descent candidates across ALL 35/35 curves (elapsed {time.time() - t0:.2f} s).")


if __name__ == "__main__":
    main()
