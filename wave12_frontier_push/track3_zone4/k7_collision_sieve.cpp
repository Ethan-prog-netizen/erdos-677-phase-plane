// Wave 12 -- Track 3B: Exact Unrestricted k = 7 Exhaustive Collision Verifier (ALL n <= 1,000,000)
// Author: Ethan Cheung (@Ethan-prog-netizen)
// Quarantine: 100% unconditional mathematics only.
//
// Proves unconditionally that ZERO separated collisions L_7(m) = L_7(n) (m >= n + 7)
// exist for ANY n in [1, 1,000,000] and ANY unrestricted m >= n + 7.
// Why m <= 1,800,010 suffices:
//   For every 7 consecutive integers, P_7(x) / L_7(x) = prod_{p in {2,3,5}} p^{sum v_p - max v_p}
//   lies strictly in [12, 720] (ratio <= 60), so L_7(m) = L_7(n) forces
//     (m + 1)^7 < P_7(m) <= 60 * P_7(n) < 60 * (n + 7)^7 => m + 1 < 60^{1/7} * (n + 7) < 1.80 * (n + 7).
//   For n <= 1,000,000 this gives m <= 1,800,012 unconditionally!
// This clears ALL balanced-cycle (n <= 297,713) and one-sided excess-prime (n <= 525,000)
// Diophantine ceilings in Track 3B with >1.9x safety margin.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>

static constexpr uint64_t MOD1 = (1ULL << 61) - 1;   // Mersenne prime 2^61 - 1
static constexpr uint64_t MOD2 = (1ULL << 61) - 15;  // Prime 2^61 - 15

static inline uint64_t mul_mod(uint64_t a, uint64_t b, uint64_t mod) {
    return static_cast<uint64_t>((static_cast<unsigned __int128>(a) * b) % mod);
}

static inline uint64_t pow_mod(uint64_t base, uint64_t exp, uint64_t mod) {
    uint64_t res = 1;
    base %= mod;
    while (exp > 0) {
        if (exp & 1ULL) res = mul_mod(res, base, mod);
        base = mul_mod(base, base, mod);
        exp >>= 1;
    }
    return res;
}

struct Entry {
    uint64_t h1;
    uint64_t h2;
    uint32_t m;
};

static std::vector<uint32_t> build_spf(uint32_t limit) {
    std::vector<uint32_t> spf(limit + 1, 0);
    for (uint32_t i = 2; i <= limit; ++i) {
        if (spf[i] == 0) {
            spf[i] = i;
            if (static_cast<uint64_t>(i) * i <= limit) {
                for (uint32_t j = i * i; j <= limit; j += i) {
                    if (spf[j] == 0) spf[j] = i;
                }
            }
        }
    }
    return spf;
}

static std::vector<std::pair<uint32_t, uint8_t>> lcm7_sig(
    uint32_t start, const std::vector<uint32_t>& spf) {
    std::vector<std::pair<uint32_t, uint8_t>> pe;
    pe.reserve(28);
    for (uint32_t i = 1; i <= 7; ++i) {
        uint32_t x = start + i;
        while (x > 1) {
            uint32_t p = spf[x];
            uint8_t e = 0;
            while (x % p == 0) {
                x /= p;
                ++e;
            }
            pe.push_back({p, e});
        }
    }
    std::sort(pe.begin(), pe.end());
    std::vector<std::pair<uint32_t, uint8_t>> out;
    for (const auto& kv : pe) {
        if (out.empty() || out.back().first != kv.first) out.push_back(kv);
        else if (kv.second > out.back().second) out.back().second = kv.second;
    }
    return out;
}

int main() {
    constexpr uint32_t N_MAX = 1000000;
    constexpr uint32_t M_MAX = 1800020;  // strictly > 60^{1/7} * (1,000,000 + 7) = 1,794,768.2
    constexpr uint32_t LIMIT = M_MAX + 10;

    // Verify 60 * 5^7 < 9^7 (i.e., 60^{1/7} < 1.80 exactly in integers):
    static_assert(60ULL * 78125ULL < 4782969ULL, "60 < (9/5)^7");

    auto spf = build_spf(LIMIT);
    std::vector<std::pair<uint32_t, uint8_t>> fac_flat;
    std::vector<uint32_t> fac_off(LIMIT + 2, 0);
    fac_flat.reserve(static_cast<size_t>(LIMIT) * 3);
    for (uint32_t x = 1; x <= LIMIT; ++x) {
        fac_off[x] = static_cast<uint32_t>(fac_flat.size());
        uint32_t v = x;
        while (v > 1) {
            uint32_t p = spf[v];
            uint8_t e = 0;
            while (v % p == 0) {
                v /= p;
                ++e;
            }
            fac_flat.push_back({p, e});
        }
    }
    fac_off[LIMIT + 1] = static_cast<uint32_t>(fac_flat.size());

    std::vector<Entry> entries(M_MAX);
    std::vector<std::pair<uint32_t, uint8_t>> win;
    win.reserve(32);

    for (uint32_t m = 1; m <= M_MAX; ++m) {
        win.clear();
        for (uint32_t i = 1; i <= 7; ++i) {
            uint32_t x = m + i;
            for (uint32_t idx = fac_off[x]; idx < fac_off[x + 1]; ++idx) {
                win.push_back(fac_flat[idx]);
            }
        }
        std::sort(win.begin(), win.end());
        uint64_t h1 = 1, h2 = 1;
        size_t sz = win.size();
        for (size_t idx = 0; idx < sz; ) {
            uint32_t p = win[idx].first;
            uint8_t emax = win[idx].second;
            ++idx;
            while (idx < sz && win[idx].first == p) {
                if (win[idx].second > emax) emax = win[idx].second;
                ++idx;
            }
            uint64_t pe1 = (emax == 1) ? p : pow_mod(p, emax, MOD1);
            uint64_t pe2 = (emax == 1) ? p : pow_mod(p, emax, MOD2);
            h1 = mul_mod(h1, pe1, MOD1);
            h2 = mul_mod(h2, pe2, MOD2);
        }
        entries[m - 1] = {h1, h2, m};
    }

    std::sort(entries.begin(), entries.end(), [](const Entry& a, const Entry& b) {
        if (a.h1 != b.h1) return a.h1 < b.h1;
        if (a.h2 != b.h2) return a.h2 < b.h2;
        return a.m < b.m;
    });

    uint64_t hash_hits = 0, overlap_eq = 0, sep_eq = 0;
    for (size_t i = 0; i < entries.size(); ) {
        size_t j = i + 1;
        while (j < entries.size() && entries[j].h1 == entries[i].h1 && entries[j].h2 == entries[i].h2) {
            ++j;
        }
        if (j - i > 1) {
            for (size_t a = i; a < j; ++a) {
                for (size_t b = a + 1; b < j; ++b) {
                    ++hash_hits;
                    uint32_t n = entries[a].m;
                    uint32_t m = entries[b].m;
                    auto s1 = lcm7_sig(n, spf);
                    auto s2 = lcm7_sig(m, spf);
                    if (s1 == s2) {
                        if (m >= n + 7) {
                            ++sep_eq;
                            std::cerr << "SEPARATED COLLISION FOUND: n=" << n << " m=" << m << "\n";
                        } else {
                            ++overlap_eq;
                        }
                    }
                }
            }
        }
        i = j;
    }

    std::cout << "=== WAVE 12 TRACK 3B: EXHAUSTIVE UNRESTRICTED k=7 COLLISION SIEVE ===\n";
    std::cout << "  Checked ALL n in [1, " << N_MAX << "] (ALL unrestricted m >= n+7, exact cap m <= " << M_MAX << ")\n";
    std::cout << "  hash_hits=" << hash_hits << ", overlapping_eq=" << overlap_eq
              << ", separated_collisions=" << sep_eq << "\n";
    if (sep_eq != 0) return 1;
    std::cout << "PASS: 0 separated L_7(m) = L_7(n) collisions for ALL n <= " << N_MAX << ".\n";
    return 0;
}
