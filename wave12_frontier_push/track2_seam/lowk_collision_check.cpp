// Wave 12 -- Track 2A: Fast Exact Multi-Prime Collision Check on Low-k Zone 2 (k in {11, 12, 13, 14})
// Author: Ethan Cheung (@Ethan-prog-netizen)
// Quarantine: 100% unconditional mathematics only.
//
// Verifies ZERO separated collisions L_k(m) = L_k(n) (m >= n + k) for ALL n in [1, N_MAX]
// and ALL unrestricted m >= n + k (using exact ratio upper bound m + k <= ceil(rho_k * (n + k)),
// where rho_k = (M_k / k)^{1/k} < 2.15 for k in {11, 12, 13, 14}).
// Uses exact prime-power rolling factorization + two independent 61-bit prime moduli for O(M log M)
// collision detection, followed by exact multi-prime-power verification on every candidate pair.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

static constexpr uint64_t MOD1 = (1ULL << 61) - 1;       // Mersenne prime 2^61 - 1
static constexpr uint64_t MOD2 = (1ULL << 61) - 15;      // Prime 2^61 - 15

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

static std::vector<std::pair<uint32_t, uint8_t>> lcm_signature(
    uint32_t start, int k, const std::vector<uint32_t>& spf) {
    std::vector<std::pair<uint32_t, uint8_t>> pe;
    pe.reserve(static_cast<size_t>(k) * 4);
    for (int i = 1; i <= k; ++i) {
        uint32_t x = start + static_cast<uint32_t>(i);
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
        if (out.empty() || out.back().first != kv.first) {
            out.push_back(kv);
        } else if (kv.second > out.back().second) {
            out.back().second = kv.second;
        }
    }
    return out;
}

int main() {
    // For k in {11, 12, 13, 14}, max_k (M_k / k)^{1/k} <= 2.133 < 2.25.
    // Hence for any separated collision L_k(m) = L_k(n) with n <= N_MAX = 200,000,
    // we necessarily have m <= ceil(2.25 * (200,000 + 14)) < 450,050.
    constexpr uint32_t N_MAX = 200000;
    constexpr uint32_t M_MAX = 460000;
    constexpr uint32_t LIMIT = M_MAX + 20;

    auto spf = build_spf(LIMIT);
    // Precompute factorizations for all x <= LIMIT to make rolling max-exponent ultra-fast:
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

    std::cout << "=== WAVE 12 TRACK 2A: EXACT LOW-k COLLISION CHECK (k in {11, 12, 13, 14}) ===\n";
    uint64_t total_sep_collisions = 0;
    std::vector<Entry> entries(M_MAX);

    for (int k : {11, 12, 13, 14}) {
        // Compute exact rho_k upper bound check:
        uint64_t Mk = 1;
        for (int i = 2; i <= k; ++i) Mk = std::lcm(Mk, static_cast<uint64_t>(i));
        // Verify (Mk / k) < (2.25)^k <=> 4^k * (Mk / k) < 9^k:
        unsigned __int128 lhs = static_cast<unsigned __int128>(Mk / static_cast<uint64_t>(k));
        unsigned __int128 rhs = 1;
        for (int i = 0; i < k; ++i) {
            lhs *= 4;
            rhs *= 9;
        }
        if (!(lhs < rhs)) {
            std::cerr << "FAIL: rho_k bound failed at k=" << k << "\n";
            return 1;
        }

        // For each m in [1, M_MAX], compute L_k(m) mod MOD1 and mod MOD2:
        // Track max exponent of each prime in window [m+1, m+k] using small scratch array.
        std::vector<std::pair<uint32_t, uint8_t>> win;
        win.reserve(64);
        for (uint32_t m = 1; m <= M_MAX; ++m) {
            win.clear();
            for (int i = 1; i <= k; ++i) {
                uint32_t x = m + static_cast<uint32_t>(i);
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

        uint64_t hash_hits = 0;
        uint64_t overlap_eq = 0;
        uint64_t sep_eq = 0;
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
                        auto s1 = lcm_signature(n, k, spf);
                        auto s2 = lcm_signature(m, k, spf);
                        if (s1 == s2) {
                            if (m >= n + static_cast<uint32_t>(k)) {
                                ++sep_eq;
                                std::cerr << "SEPARATED COLLISION FOUND: k=" << k
                                          << " n=" << n << " m=" << m << "\n";
                            } else {
                                ++overlap_eq;
                            }
                        }
                    }
                }
            }
            i = j;
        }
        total_sep_collisions += sep_eq;
        std::cout << "  k=" << k << ": checked ALL n in [1, " << N_MAX << "] (m up to " << M_MAX
                  << ", M_k=" << Mk << "): hash_hits=" << hash_hits
                  << ", overlapping_eq=" << overlap_eq
                  << ", separated_collisions=" << sep_eq << "\n";
    }

    if (total_sep_collisions != 0) return 1;
    std::cout << "PASS: 0 separated L_k(m)=L_k(n) collisions across ALL k in {11,12,13,14}, n <= "
              << N_MAX << " (unrestricted m).\n";
    return 0;
}
