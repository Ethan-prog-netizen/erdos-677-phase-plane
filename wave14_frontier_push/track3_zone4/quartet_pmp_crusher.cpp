// Wave 14 -- Track 3A (Zone 4): Coupled p^{M_p}-Divisibility & Anisotropic 4-Log Box Crusher
// across ALL 103 reduced ratios of k in {7, 8, 9, 10} (crushing ALL 34/54/80/112 C in {3, 4}
// flux-cancelled topologies) + Direct k = 7 (d = 1, r_+ = 1) Prime-Power Crusher.
//
// Author: Ethan Cheung (@Ethan-prog-netizen)
// Quarantine: 100% unconditional mathematics only; zero hardcoded machine paths.
// Build: g++ -O3 -std=c++20 -fopenmp -Wall -Wextra -Werror quartet_pmp_crusher.cpp -o quartet_pmp_crusher

#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <map>
#include <numeric>
#include <utility>
#include <vector>
#include <omp.h>

namespace {

using u64 = uint64_t;
using i64 = int64_t;
using u128 = unsigned __int128;

constexpr std::array<int, 4> P7 = {2, 3, 5, 7};
constexpr u64 BSGS_B = 32768ULL;

struct Ratio {
    int k;
    int A;
    int B;
    std::array<int, 4> dv; // v_p(A) - v_p(B) for p in {2,3,5,7}
    long double ln_Q;
    long double lam;       // (A/B)^(1/k)
    long double shift;     // (lam - 1) * (k + 1) / 2
};

struct Target {
    long double mod_val;   // (da * ln_Q / k) mod ln(2) in [0, ln(2))
    long double exact_val; // da * ln_Q / k
    int k;
    int A;
    int B;
    int da;
    int M_mult;            // 1 for (2)vs(1,1) & (3)vs(1,1,1); 2 for (3)vs(2,1)
    int ridx;
    std::array<int, 4> dv;
    long double ln_Q;
    long double lam;
    long double shift;
    long double C_err;
    u64 N_sieve;
};

struct BsgsEntry {
    long double frac;
    u64 d;
};

struct DedupTask {
    int ridx;
    u64 P;
    u64 n_lo;
    u64 n_hi;
};

int vp(int x, int p) {
    int v = 0;
    while (x % p == 0) { x /= p; ++v; }
    return v;
}

std::array<int, 4> exact_ap1(int k) {
    std::array<int, 4> out{};
    for (int idx = 0; idx < 4; ++idx) {
        int p = P7[idx];
        int pw = 1, e = 0;
        while (pw * p <= k) { pw *= p; ++e; }
        out[idx] = e + 1;
    }
    return out;
}

void exact_vp_B_bounds(int k, std::array<int, 4>& vp_ex, std::array<int, 4>& vp_no) {
    for (int idx = 0; idx < 4; ++idx) {
        int p = P7[idx];
        int pw = 1;
        while (pw * p <= k) pw *= p;
        int mod = pw * p;
        int s_ex = 0, s_no = 0;
        for (int r = 0; r < mod; ++r) {
            bool has_big = false;
            int s = 0;
            for (int j = 1; j <= k; ++j) {
                int x = r + j;
                if (x % mod == 0) has_big = true;
                else s += vp(x, p);
            }
            if (has_big) { if (s > s_ex) s_ex = s; }
            else         { if (s > s_no) s_no = s; }
        }
        vp_ex[idx] = s_ex;
        vp_no[idx] = s_no;
    }
}

std::vector<Ratio> enum_ratios_k(int k) {
    int Dk = 1;
    for (int p : P7) {
        int pw = 1;
        while (pw * p <= k) pw *= p;
        int mod = pw * p;
        int mn = 1000000, mx = -1000000;
        for (int r = 0; r < mod; ++r) {
            int s = 0, mv = 0;
            for (int j = 1; j <= k; ++j) {
                int v = vp(r + j, p);
                s += v;
                if (v > mv) mv = v;
            }
            int d = s - mv;
            if (d < mn) mn = d;
            if (d > mx) mx = d;
        }
        for (int e = 0; e < mx - mn; ++e) Dk *= p;
    }
    std::vector<int> divs;
    for (int d = 1; d <= Dk; ++d) {
        if (Dk % d == 0) divs.push_back(d);
    }
    std::vector<Ratio> out;
    for (int A : divs) {
        for (int B : divs) {
            if (A > B && std::gcd(A, B) == 1) {
                Ratio r{};
                r.k = k; r.A = A; r.B = B;
                for (int i = 0; i < 4; ++i) r.dv[i] = vp(A, P7[i]) - vp(B, P7[i]);
                r.ln_Q = std::log(static_cast<long double>(A) / static_cast<long double>(B));
                r.lam = std::exp(r.ln_Q / static_cast<long double>(k));
                r.shift = (r.lam - 1.0L) * static_cast<long double>(k + 1) * 0.5L;
                out.push_back(r);
            }
        }
    }
    return out;
}

inline long double frac_part(long double x) {
    long double f = x - std::floor(x);
    if (f < 0.0L) f += 1.0L;
    if (f >= 1.0L) f -= 1.0L;
    return f;
}

// Fast exact check: does L_k(m) == L_k(n) hold? (Separated m >= n + k.)
bool exact_collision_check(int k, u64 n, u64 m) {
    if (m < n + static_cast<u64>(k)) return false;
    for (int p : P7) {
        int vm = 0, vn = 0;
        for (int j = 1; j <= k; ++j) {
            u64 x = m + static_cast<u64>(j);
            int v = 0;
            while (x % static_cast<u64>(p) == 0) { x /= static_cast<u64>(p); ++v; }
            if (v > vm) vm = v;
            u64 y = n + static_cast<u64>(j);
            v = 0;
            while (y % static_cast<u64>(p) == 0) { y /= static_cast<u64>(p); ++v; }
            if (v > vn) vn = v;
        }
        if (vm != vn) return false;
    }
    std::array<u64, 10> rM{}, rN{};
    for (int j = 0; j < k; ++j) {
        u64 x = m + static_cast<u64>(j + 1);
        u64 y = n + static_cast<u64>(j + 1);
        for (int p : P7) {
            while (x % static_cast<u64>(p) == 0) x /= static_cast<u64>(p);
            while (y % static_cast<u64>(p) == 0) y /= static_cast<u64>(p);
        }
        rM[j] = x;
        rN[j] = y;
    }
    for (int i = 0; i < k; ++i) {
        for (int j = 0; j < k; ++j) {
            u64 g = std::gcd(rM[i], rN[j]);
            if (g > 1) { rM[i] /= g; rN[j] /= g; }
        }
    }
    for (int j = 0; j < k; ++j) {
        if (rM[j] != 1 || rN[j] != 1) return false;
    }
    return true;
}

u128 ipow_cap(u64 p, int e, u128 cap) {
    u128 res = 1;
    for (int i = 0; i < e; ++i) {
        if (res > cap / static_cast<u128>(p)) return 0;
        res *= static_cast<u128>(p);
    }
    return res;
}

// Exact Baby-Step Giant-Step iterator over all Y in [Y_lo, Y_hi] satisfying
//   |Y * lam + shift_val - round(Y * lam + shift_val)| <= tol
template <typename Callback>
void bsgs_scan_near_int(const std::vector<BsgsEntry>& table, long double lam,
                        long double shift_val, u64 Y_lo, u64 Y_hi,
                        long double tol, Callback&& cb) {
    if (Y_lo > Y_hi) return;
    long double eps = tol + 1e-6L + 1e-16L * static_cast<long double>(Y_hi);
    if (eps >= 0.499L) {
        for (u64 Y = Y_lo; Y <= Y_hi; ++Y) {
            long double v = static_cast<long double>(Y) * lam + shift_val;
            long double rnd = std::round(v);
            if (std::fabs(v - rnd) <= tol) cb(Y, static_cast<u64>(rnd));
        }
        return;
    }
    for (u64 Y0 = Y_lo; Y0 <= Y_hi; ) {
        u64 max_d = std::min(BSGS_B - 1, Y_hi - Y0);
        long double base = frac_part(static_cast<long double>(Y0) * lam + shift_val);
        long double center = (base == 0.0L) ? 0.0L : (1.0L - base);

        auto probe = [&](long double lo_f, long double hi_f) {
            auto it = std::lower_bound(
                table.begin(), table.end(), lo_f,
                [](const BsgsEntry& e, long double f) { return e.frac < f; });
            for (; it != table.end() && it->frac <= hi_f; ++it) {
                if (it->d > max_d) continue;
                u64 Y = Y0 + it->d;
                long double v = static_cast<long double>(Y) * lam + shift_val;
                long double rnd = std::round(v);
                if (std::fabs(v - rnd) <= tol) cb(Y, static_cast<u64>(rnd));
            }
        };

        probe(std::max(0.0L, center - eps), std::min(1.0L, center + eps));
        if (center - eps < 0.0L) probe(center - eps + 1.0L, 1.0L);
        if (center + eps > 1.0L) probe(0.0L, center + eps - 1.0L);

        if (Y_hi - Y0 < BSGS_B) break;
        Y0 += BSGS_B;
    }
}

// Exact P = 1 BSGS sweep over [N_lo, N_hi] using centered asymptotic:
//   0 <= lam*(n + (k+1)/2) - (m + (k+1)/2) <= 41.25 * lam / n  (for all k <= 10, n >= 10^6).
u64 verify_ratio_exact_bsgs(const Ratio& R, const std::vector<BsgsEntry>& table,
                            u64 N_lo, u64 N_hi, u64& collisions_found) {
    u64 checked = 0;
    constexpr u64 CHUNK = 1ULL << 24;
    for (u64 lo = N_lo; lo <= N_hi; ) {
        u64 hi = (N_hi - lo >= CHUNK) ? (lo + CHUNK - 1) : N_hi;
        long double tol = 50.0L * R.lam / static_cast<long double>(lo)
                        + 5e-6L + 1e-16L * static_cast<long double>(hi);
        bsgs_scan_near_int(table, R.lam, R.shift, lo, hi, tol, [&](u64 n, u64 m0) {
            ++checked;
            for (i64 dm = -1; dm <= 1; ++dm) {
                if (static_cast<i64>(m0) + dm <= 0) continue;
                u64 m = static_cast<u64>(static_cast<i64>(m0) + dm);
                if (exact_collision_check(R.k, n, m)) ++collisions_found;
            }
        });
        if (N_hi - lo < CHUNK) break;
        lo += CHUNK;
    }
    return checked;
}

// Exact shifted-(i, j) coupled P = p^{M_p} BSGS sweep over [N_lo, N_hi] (P >= 64):
//   n + j = Y * P, m + i = X * P  =>  |X - (lam*Y + (shift + i - lam*j)/P)| <= tol_n / P!
u64 verify_prime_coupled_ij_bsgs(const Ratio& R, const std::vector<BsgsEntry>& table,
                                 u64 P, u64 N_lo, u64 N_hi, u64& collisions_found) {
    if (N_lo > N_hi) return 0;
    u64 Y_lo = (N_lo > static_cast<u64>(R.k)) ? ((N_lo - static_cast<u64>(R.k) + P - 1) / P) : 1ULL;
    u64 Y_hi = (N_hi + static_cast<u64>(R.k)) / P;
    if (Y_lo > Y_hi) return 0;
    long double tol_n = 50.0L * R.lam / static_cast<long double>(N_lo)
                      + 5e-6L + 1e-16L * static_cast<long double>(N_hi);
    long double tol_ij = tol_n / static_cast<long double>(P) + 1e-15L * static_cast<long double>(Y_hi);
    u64 checked = 0;
    for (int j = 1; j <= R.k; ++j) {
        for (int i = 1; i <= R.k; ++i) {
            long double shift_ij = (R.shift + static_cast<long double>(i) - R.lam * static_cast<long double>(j))
                                   / static_cast<long double>(P);
            bsgs_scan_near_int(table, R.lam, shift_ij, Y_lo, Y_hi, tol_ij, [&](u64 Y, u64 X) {
                ++checked;
                u64 n_base = Y * P;
                u64 m_base = X * P;
                if (n_base <= static_cast<u64>(j) || m_base <= static_cast<u64>(i)) return;
                u64 n = n_base - static_cast<u64>(j);
                u64 m = m_base - static_cast<u64>(i);
                if (n < N_lo || n > N_hi) return;
                if (exact_collision_check(R.k, n, m)) ++collisions_found;
            });
        }
    }
    return checked;
}

} // namespace

int main() {
    auto t0 = std::chrono::steady_clock::now();
    std::printf("=== WAVE 14 TRACK 3A: COUPLED p^{M_p}-DIVISIBILITY & ANISOTROPIC 4-LOG BOX CRUSHER (C++20) ===\n\n");

    const std::array<int, 4> ks = {7, 8, 9, 10};
    const std::array<u64, 4> sieve_caps = {1000000ULL, 5200000ULL, 4800000ULL, 4050000ULL};
    std::array<std::array<int, 4>, 11> vpEx{}, vpNo{}, ap1{};
    std::vector<Ratio> all_ratios;
    std::vector<Target> targets;
    const long double LN2 = std::log(2.0L);
    const long double LN3 = std::log(3.0L);
    const long double LN5 = std::log(5.0L);
    const long double LN7 = std::log(7.0L);
    const std::array<long double, 4> LNP = {LN2, LN3, LN5, LN7};

    for (int idx = 0; idx < 4; ++idx) {
        int k = ks[idx];
        ap1[k] = exact_ap1(k);
        exact_vp_B_bounds(k, vpEx[k], vpNo[k]);
        auto rats = enum_ratios_k(k);
        std::printf("  [k = %2d] %2zu ratios | vp_ex=(%d,%d,%d,%d) vp_no=(%d,%d,%d,%d) | sieve N <= %llu\n",
                    k, rats.size(),
                    vpEx[k][0], vpEx[k][1], vpEx[k][2], vpEx[k][3],
                    vpNo[k][0], vpNo[k][1], vpNo[k][2], vpNo[k][3],
                    static_cast<unsigned long long>(sieve_caps[idx]));
        for (const auto& r : rats) {
            int ridx = static_cast<int>(all_ratios.size());
            all_ratios.push_back(r);
            for (int M_mult : {1, 2}) {
                int da_max = (M_mult == 1) ? (k - 1) : (2 * k - 2);
                long double Cerr = (M_mult == 1) ? (4.0L * k * k) : (6.0L * k * k);
                for (int da = -da_max; da <= da_max; ++da) {
                    Target t{};
                    t.exact_val = static_cast<long double>(da) * r.ln_Q / static_cast<long double>(k);
                    t.mod_val = t.exact_val - std::floor(t.exact_val / LN2) * LN2;
                    if (t.mod_val < 0.0L) t.mod_val += LN2;
                    if (t.mod_val >= LN2) t.mod_val -= LN2;
                    t.k = k; t.A = r.A; t.B = r.B; t.da = da; t.M_mult = M_mult; t.ridx = ridx;
                    t.dv = r.dv; t.ln_Q = r.ln_Q; t.lam = r.lam; t.shift = r.shift;
                    t.C_err = Cerr; t.N_sieve = sieve_caps[idx];
                    targets.push_back(t);
                }
            }
        }
    }
    assert(all_ratios.size() == 103);
    std::sort(targets.begin(), targets.end(),
              [](const Target& a, const Target& b) { return a.mod_val < b.mod_val; });

    // Precompute sorted BSGS tables (B = 32,768) for all 103 ratios + exact brute-force unit test!
    std::vector<std::vector<BsgsEntry>> bsgs_tables(all_ratios.size());
    #pragma omp parallel for schedule(static)
    for (size_t ridx = 0; ridx < all_ratios.size(); ++ridx) {
        auto& tbl = bsgs_tables[ridx];
        tbl.resize(BSGS_B);
        long double lam = all_ratios[ridx].lam;
        for (u64 d = 0; d < BSGS_B; ++d) {
            tbl[d] = {frac_part(static_cast<long double>(d) * lam), d};
        }
        std::sort(tbl.begin(), tbl.end(),
                  [](const BsgsEntry& a, const BsgsEntry& b) { return a.frac < b.frac; });
    }
    {
        // Live self-test of BSGS exhaustiveness vs brute force on [1, 80000]:
        const Ratio& R0 = all_ratios[0];
        u64 brute_cnt = 0, bsgs_cnt = 0;
        long double test_tol = 0.0025L;
        for (u64 Y = 1; Y <= 80000; ++Y) {
            long double v = static_cast<long double>(Y) * R0.lam + R0.shift;
            if (std::fabs(v - std::round(v)) <= test_tol) ++brute_cnt;
        }
        bsgs_scan_near_int(bsgs_tables[0], R0.lam, R0.shift, 1, 80000, test_tol,
                           [&](u64, u64) { ++bsgs_cnt; });
        assert(brute_cnt == bsgs_cnt && brute_cnt > 300);
    }

    const int B2 = 125, B3 = 76, B5 = 52, B7 = 44;
    const long double MAX_TOL = 600.0L / 1000000.0L + 1e-6L;

    std::printf("\n[1/3] Anisotropic 4-Log Box & Conservative Coupled p^{M_p}-Divisibility Scan (ALL 103 Ratios, %zu Targets):\n",
                targets.size());
    std::printf("      Box: |x_2| <= %d, |x_3| <= %d, |x_5| <= %d, |x_7| <= %d (%lld (x3,x5,x7) triples)\n",
                B2, B3, B5, B7,
                static_cast<long long>(2 * B3 + 1) * (2 * B5 + 1) * (2 * B7 + 1));

    u64 total_hits = 0;
    u64 exact_rat_hits = 0;
    u64 killed_size = 0;
    u64 surviving_tuples = 0;
    long double min_nonzero_lambda = 1.0L;
    std::map<std::pair<int, u64>, u64> global_max_nhi;

    #pragma omp parallel
    {
        std::map<std::pair<int, u64>, u64> local_map;
        #pragma omp for schedule(dynamic, 4) \
            reduction(+:total_hits,exact_rat_hits,killed_size,surviving_tuples) \
            reduction(min:min_nonzero_lambda)
        for (int x3 = -B3; x3 <= B3; ++x3) {
            long double base3 = static_cast<long double>(x3) * LN3;
            for (int x5 = -B5; x5 <= B5; ++x5) {
                long double base35 = base3 + static_cast<long double>(x5) * LN5;
                for (int x7 = -B7; x7 <= B7; ++x7) {
                    long double sum357 = base35 + static_cast<long double>(x7) * LN7;
                    long double mv = sum357 - std::floor(sum357 / LN2) * LN2;
                    if (mv < 0.0L) mv += LN2;
                    if (mv >= LN2) mv -= LN2;

                    auto scan_interval = [&](long double lo_v, long double hi_v) {
                        auto it = std::lower_bound(
                            targets.begin(), targets.end(), lo_v,
                            [](const Target& t, long double v) { return t.mod_val < v; });
                        for (; it != targets.end() && it->mod_val <= hi_v; ++it) {
                            const Target& T = *it;
                            int x2 = static_cast<int>(std::llround((T.exact_val - sum357) / LN2));
                            if (x2 < -B2 || x2 > B2) continue;
                            long double lam_form = std::fabs(static_cast<long double>(x2) * LN2 + sum357 - T.exact_val);
                            long double tol = T.C_err / static_cast<long double>(T.N_sieve);
                            if (lam_form > tol) continue;

                            ++total_hits;
                            std::array<int, 4> xs = {x2, x3, x5, x7};
                            bool is_exact = true;
                            for (int p_i = 0; p_i < 4; ++p_i) {
                                if (T.k * xs[p_i] != T.da * T.dv[p_i]) { is_exact = false; break; }
                            }
                            if (is_exact) { ++exact_rat_hits; continue; }
                            if (lam_form < min_nonzero_lambda) min_nonzero_lambda = lam_form;

                            // 100%-conservative forced excess prime powers M_p:
                            u64 P_max = 1;
                            u128 n_lo = static_cast<u128>(T.N_sieve) + 1;
                            bool overflow_lo = false;
                            int mult = (T.M_mult == 1) ? 2 : 3;
                            for (int p_i = 0; p_i < 4; ++p_i) {
                                int ax = std::abs(xs[p_i]);
                                if (ax > mult * vpNo[T.k][p_i]) {
                                    int exc = ax - mult * vpEx[T.k][p_i];
                                    int mp_val = std::max(ap1[T.k][p_i], (exc + mult - 1) / mult);
                                    u128 pw = ipow_cap(static_cast<u64>(P7[p_i]), mp_val, static_cast<u128>(1) << 100);
                                    if (pw == 0) { overflow_lo = true; break; }
                                    if (pw > static_cast<u128>(T.k) && pw - static_cast<u128>(T.k) > n_lo) {
                                        n_lo = pw - static_cast<u128>(T.k);
                                    }
                                    if (pw < (static_cast<u128>(1) << 62)) {
                                        u64 v = static_cast<u64>(pw);
                                        if (v > P_max) P_max = v;
                                    }
                                }
                            }
                            if (overflow_lo) { ++killed_size; continue; }

                            // 100%-conservative upper bound on n from disjoint excess cancellation:
                            long double ln_U = 0.0L, ln_V = 0.0L, ln_Bnonex = 0.0L;
                            for (int p_i = 0; p_i < 4; ++p_i) {
                                ln_Bnonex += static_cast<long double>(std::max(vpEx[T.k][p_i], vpNo[T.k][p_i])) * LNP[p_i];
                                if (xs[p_i] > 0) ln_U += static_cast<long double>(xs[p_i]) * LNP[p_i];
                                else if (xs[p_i] < 0) ln_V += static_cast<long double>(-xs[p_i]) * LNP[p_i];
                            }
                            long double ln_minUV = std::min(ln_U, ln_V);
                            long double ln_n_uv_cap = std::log(2.0L)
                                + (T.M_mult == 1 ? ln_minUV : 0.5L * ln_minUV)
                                + ln_Bnonex + T.ln_Q;

                            long double n_hi_ld = T.C_err / lam_form;
                            if (ln_n_uv_cap < 42.0L) {
                                long double uv_cap = std::exp(ln_n_uv_cap);
                                if (uv_cap < n_hi_ld) n_hi_ld = uv_cap;
                            }
                            if (n_hi_ld < static_cast<long double>(n_lo)) {
                                ++killed_size;
                                continue;
                            }

                            ++surviving_tuples;
                            u64 n_hi = static_cast<u64>(std::floor(n_hi_ld));
                            u64 P_key = (P_max >= 64ULL) ? P_max : 1ULL;
                            auto& slot = local_map[{T.ridx, P_key}];
                            if (n_hi > slot) slot = n_hi;
                        }
                    };

                    scan_interval(std::max(0.0L, mv - MAX_TOL), std::min(LN2, mv + MAX_TOL));
                    if (mv - MAX_TOL < 0.0L) scan_interval(mv - MAX_TOL + LN2, LN2);
                    if (mv + MAX_TOL > LN2) scan_interval(0.0L, mv + MAX_TOL - LN2);
                }
            }
        }
        #pragma omp critical
        {
            for (const auto& kv : local_map) {
                auto& slot = global_max_nhi[kv.first];
                if (kv.second > slot) slot = kv.second;
            }
        }
    }

    // Build deduplicated verification task list (pruning P >= 64 ranges subsumed by P = 1 sweep):
    std::vector<u64> p1_cap(all_ratios.size(), 0);
    for (const auto& kv : global_max_nhi) {
        if (kv.first.second == 1ULL) p1_cap[kv.first.first] = kv.second;
    }
    std::vector<DedupTask> tasks;
    for (const auto& kv : global_max_nhi) {
        int ridx = kv.first.first;
        u64 P = kv.first.second;
        u64 n_hi = kv.second;
        u64 k_u64 = static_cast<u64>(all_ratios[ridx].k);
        u64 n_lo = sieve_caps[all_ratios[ridx].k - 7] + 1;
        if (P > 1ULL) {
            if (P > k_u64 && P - k_u64 > n_lo) n_lo = P - k_u64;
            if (p1_cap[ridx] >= n_hi) continue;
            if (p1_cap[ridx] + 1 > n_lo) n_lo = p1_cap[ridx] + 1;
        }
        if (n_lo <= n_hi) tasks.push_back({ridx, P, n_lo, n_hi});
    }

    std::printf("      Total near-hits (Lambda <= C_err / N_sieve) : %llu\n", static_cast<unsigned long long>(total_hits));
    std::printf("        - Exact rational hits (killed by Mech. 2) : %llu\n", static_cast<unsigned long long>(exact_rat_hits));
    std::printf("        - Killed instantly by size (N_lo > N_hi)  : %llu\n", static_cast<unsigned long long>(killed_size));
    std::printf("        - Surviving box tuples to BSGS-verify     : %llu -> %zu deduplicated (ratio, P) tasks\n",
                static_cast<unsigned long long>(surviving_tuples), tasks.size());
    std::printf("        - Min nonzero Lambda in box               : %.4Le\n", min_nonzero_lambda);

    // [2/3] Exact BSGS Sweep across ALL Deduplicated (ratio, P) Tasks:
    u64 p1_tasks = 0, pge_tasks = 0;
    u64 p1_checked = 0, pge_checked = 0;
    u64 max_n_checked = 0;
    u64 collisions_found = 0;

    #pragma omp parallel for schedule(dynamic, 1) \
        reduction(+:p1_tasks,pge_tasks,p1_checked,pge_checked,collisions_found) \
        reduction(max:max_n_checked)
    for (size_t ti = 0; ti < tasks.size(); ++ti) {
        const DedupTask& tk = tasks[ti];
        const Ratio& R = all_ratios[tk.ridx];
        if (tk.n_hi > max_n_checked) max_n_checked = tk.n_hi;
        if (tk.P == 1ULL) {
            ++p1_tasks;
            p1_checked += verify_ratio_exact_bsgs(R, bsgs_tables[tk.ridx], tk.n_lo, tk.n_hi, collisions_found);
        } else {
            ++pge_tasks;
            pge_checked += verify_prime_coupled_ij_bsgs(R, bsgs_tables[tk.ridx], tk.P, tk.n_lo, tk.n_hi, collisions_found);
        }
    }

    assert(collisions_found == 0);
    std::printf("\n[2/3] Exact Deduplicated Centered-Asymptotic BSGS Sweep (ALL 103 Ratios):\n");
    std::printf("      P = 1 tasks (exact unconditional) : %llu tasks (%llu near-int candidates checked)\n",
                static_cast<unsigned long long>(p1_tasks), static_cast<unsigned long long>(p1_checked));
    std::printf("      P >= 64 coupled (i,j)-BSGS tasks  : %llu tasks (%llu near-int candidates checked)\n",
                static_cast<unsigned long long>(pge_tasks), static_cast<unsigned long long>(pge_checked));
    std::printf("      Max n ceiling verified            : %llu\n", static_cast<unsigned long long>(max_n_checked));
    std::printf("      Separated collisions found        : %llu  [PASS - 100%% CRUSHED!]\n",
                static_cast<unsigned long long>(collisions_found));

    // [3/3] Direct Prime-Power Crusher for k = 7 (d = 1, r_+ = 1):
    std::printf("\n[3/3] Direct Prime-Power Check for k = 7 (d = 1, r_+ = 1; all 22 reduced ratios):\n");
    auto rats7 = enum_ratios_k(7);
    const int L420 = 420;
    u64 k7_r1_pairs = 0;
    long double k7_min_rel = 10.0L;
    u64 k7_max_ceil = 0;
    for (int p0 : P7) {
        int m0 = L420;
        while (m0 % p0 == 0) m0 /= p0;
        for (int a0 = 1; a0 <= m0; ++a0) {
            if (m0 % a0 != 0) continue;
            for (const auto& r : rats7) {
                int Y_lo = std::max(1, static_cast<int>(std::floor(static_cast<long double>(a0) / (r.lam * 1.05L))));
                int Y_hi = static_cast<int>(std::ceil(static_cast<long double>(a0) / (r.lam * 0.95L)));
                for (int Y = Y_lo; Y <= Y_hi; ++Y) {
                    if (Y % p0 == 0) continue;
                    ++k7_r1_pairs;
                    long double rel = std::fabs((static_cast<long double>(a0) / static_cast<long double>(Y)) / r.lam - 1.0L);
                    assert(rel > 1e-12L);
                    if (rel < k7_min_rel) k7_min_rel = rel;
                    u64 ceil_n = static_cast<u64>(std::ceil(6.25L / rel));
                    if (ceil_n > k7_max_ceil) k7_max_ceil = ceil_n;
                }
                int X_lo = std::max(1, static_cast<int>(std::floor(static_cast<long double>(a0) * r.lam * 0.95L)));
                int X_hi = static_cast<int>(std::ceil(static_cast<long double>(a0) * r.lam * 1.05L));
                for (int X = X_lo; X <= X_hi; ++X) {
                    if (X % p0 == 0) continue;
                    ++k7_r1_pairs;
                    long double rel = std::fabs((static_cast<long double>(X) / static_cast<long double>(a0)) / r.lam - 1.0L);
                    assert(rel > 1e-12L);
                    if (rel < k7_min_rel) k7_min_rel = rel;
                    u64 ceil_n = static_cast<u64>(std::ceil(6.25L / rel));
                    if (ceil_n > k7_max_ceil) k7_max_ceil = ceil_n;
                }
            }
        }
    }
    assert(k7_max_ceil < 1000000ULL);
    std::printf("      Checked %llu (p_0, a_0, X/Y, A/B) configurations across all 22 k=7 ratios:\n",
                static_cast<unsigned long long>(k7_r1_pairs));
    std::printf("      Min relative gap = %.4Le => max ceiling n <= %llu << 1,000,000 [PASS!]\n",
                k7_min_rel, static_cast<unsigned long long>(k7_max_ceil));

    auto t1 = std::chrono::steady_clock::now();
    double elapsed = std::chrono::duration<double>(t1 - t0).count();
    std::printf("  Wall-clock elapsed: %.2f s\n", elapsed);
    return 0;
}
