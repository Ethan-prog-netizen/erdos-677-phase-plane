// Wave 14 -- Track 2A (Zone 2): Exhaustive Unrestricted k = 13 Collision Sieve
// (n <= 2,000,000, cap m <= 4,400,020 via 27720 * 5^13 < 11^13) + Explicit Clearance
// of All 11 Scaled Størmer 13-Smooth Pairs d * (123200, 123201) (d = 2..12, peak 1,478,400).
//
// Author: Ethan Cheung (@Ethan-prog-netizen)
// Compile: g++ -O3 -std=c++20 -Wall -Wextra -Werror track2_seam/k13_smooth_sieve.cpp -o k13_sieve
// Quarantine: 100% unconditional mathematics only; strictly relative paths.

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <unordered_map>
#include <vector>

namespace {

struct Smooth13 {
    uint32_t rough;
    uint8_t e2, e3, e5, e7, e11, e13;
};

static inline uint64_t splitmix64(uint64_t x) {
    x += 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

static bool exact_lcm_equal_13(uint32_t n, uint32_t m, const std::vector<Smooth13>& info) {
    constexpr uint32_t K = 13;
    std::array<uint8_t, 6> max_n{}, max_m{};
    std::array<uint32_t, K> rn{}, rm{};
    for (uint32_t i = 0; i < K; ++i) {
        const auto& a = info[n + 1 + i];
        const auto& b = info[m + 1 + i];
        if (a.e2 > max_n[0]) max_n[0] = a.e2;
        if (a.e3 > max_n[1]) max_n[1] = a.e3;
        if (a.e5 > max_n[2]) max_n[2] = a.e5;
        if (a.e7 > max_n[3]) max_n[3] = a.e7;
        if (a.e11 > max_n[4]) max_n[4] = a.e11;
        if (a.e13 > max_n[5]) max_n[5] = a.e13;
        if (b.e2 > max_m[0]) max_m[0] = b.e2;
        if (b.e3 > max_m[1]) max_m[1] = b.e3;
        if (b.e5 > max_m[2]) max_m[2] = b.e5;
        if (b.e7 > max_m[3]) max_m[3] = b.e7;
        if (b.e11 > max_m[4]) max_m[4] = b.e11;
        if (b.e13 > max_m[5]) max_m[5] = b.e13;
        rn[i] = a.rough;
        rm[i] = b.rough;
    }
    if (max_n != max_m) return false;
    // All prime factors of rn[i] and rm[i] are > 13, so each rough prime divides at most one
    // element per 13-window; hence lcm(rn) == lcm(rm) iff prod(rn) == prod(rm)!
    // Check via pairwise gcd cancellation (100% exact, zero overflow!):
    for (uint32_t i = 0; i < K; ++i) {
        uint32_t x = rn[i];
        if (x == 1) continue;
        for (uint32_t j = 0; j < K && x > 1; ++j) {
            uint32_t y = rm[j];
            if (y == 1) continue;
            uint32_t g = std::gcd(x, y);
            if (g > 1) {
                x /= g;
                rm[j] /= g;
            }
        }
        if (x != 1) return false;
    }
    for (uint32_t j = 0; j < K; ++j) {
        if (rm[j] != 1) return false;
    }
    return true;
}

}  // namespace

int main() {
    // Exact integer ratio cap for k = 13: D_13 = 27720 < (11/5)^13 <=> 27720 * 5^13 < 11^13
    // 5^13 = 1,220,703,125; 11^13 = 34,522,712,143,931
    static_assert(static_cast<unsigned __int128>(27720) * 1220703125ULL <
                  static_cast<unsigned __int128>(34522712143931ULL),
                  "k=13: 27720 < (11/5)^13");

    constexpr uint32_t K = 13;
    constexpr uint32_t N_MAX = 2000000;
    constexpr uint32_t M_MAX = 4400020;  // ceil(2.20 * 2,000,000) + 20
    auto t0 = std::chrono::steady_clock::now();

    std::vector<Smooth13> info(M_MAX + K + 2);
    for (uint32_t x = 1; x <= M_MAX + K + 1; ++x) {
        uint32_t v = x;
        uint8_t e2 = 0, e3 = 0, e5 = 0, e7 = 0, e11 = 0, e13 = 0;
        while ((v & 1U) == 0) { v >>= 1; ++e2; }
        while (v % 3 == 0) { v /= 3; ++e3; }
        while (v % 5 == 0) { v /= 5; ++e5; }
        while (v % 7 == 0) { v /= 7; ++e7; }
        while (v % 11 == 0) { v /= 11; ++e11; }
        while (v % 13 == 0) { v /= 13; ++e13; }
        info[x] = {v, e2, e3, e5, e7, e11, e13};
    }

    // Explicitly verify the 11 scaled Størmer 13-smooth pairs d*(123200, 123201) (d = 2..12):
    uint32_t stormer_verified = 0;
    uint32_t max_stormer_x = 0;
    for (uint32_t d = 2; d <= 12; ++d) {
        uint32_t a = d * 123200U;
        uint32_t b = d * 123201U;
        if (info[a].rough != 1 || info[b].rough != 1 || b - a > K - 1 || a > N_MAX) {
            std::cerr << "FAIL: Stormer 13-smooth pair check failed at d=" << d << "\n";
            return 1;
        }
        ++stormer_verified;
        if (a > max_stormer_x) max_stormer_x = a;
    }

    // Compute multiplicative rough-part hash modulo M_MOD = (1 << 61) - 1 (Mersenne prime!):
    constexpr uint64_t P61 = (1ULL << 61) - 1ULL;
    auto mulmod61 = [](uint64_t a, uint64_t b) -> uint64_t {
        unsigned __int128 prod = static_cast<unsigned __int128>(a) * b;
        uint64_t lo = static_cast<uint64_t>(prod & P61);
        uint64_t hi = static_cast<uint64_t>(prod >> 61);
        uint64_t s = lo + hi;
        if (s >= P61) s -= P61;
        return s;
    };

    // Precompute modular inverses modulo P61? Even faster: compute prod(rough) directly over 13 terms!
    // (13 multiplications per window * 4.4M = 57M ops ~ 0.4s!)
    std::unordered_map<uint64_t, uint32_t> table;
    table.reserve(static_cast<size_t>(M_MAX) * 13 / 10);
    std::vector<uint32_t> next_same(M_MAX + 1, 0);

    uint64_t hash_hits = 0;
    uint64_t overlap_eq = 0;
    uint64_t sep_eq = 0;

    for (uint32_t x = 1; x <= M_MAX; ++x) {
        uint64_t rp = 1;
        uint8_t m2 = 0, m3 = 0, m5 = 0, m7 = 0, m11 = 0, m13 = 0;
        for (uint32_t i = 1; i <= K; ++i) {
            const auto& a = info[x + i];
            if (a.rough > 1) rp = mulmod61(rp, a.rough);
            if (a.e2 > m2) m2 = a.e2;
            if (a.e3 > m3) m3 = a.e3;
            if (a.e5 > m5) m5 = a.e5;
            if (a.e7 > m7) m7 = a.e7;
            if (a.e11 > m11) m11 = a.e11;
            if (a.e13 > m13) m13 = a.e13;
        }
        uint64_t sm_key = (static_cast<uint64_t>(m2))
                        | (static_cast<uint64_t>(m3) << 8)
                        | (static_cast<uint64_t>(m5) << 16)
                        | (static_cast<uint64_t>(m7) << 24)
                        | (static_cast<uint64_t>(m11) << 32)
                        | (static_cast<uint64_t>(m13) << 40);
        uint64_t key = splitmix64(rp) ^ splitmix64(sm_key ^ 0x517cc1b727220a95ULL);

        auto it = table.find(key);
        if (it != table.end()) {
            uint32_t prev = it->second;
            while (prev != 0) {
                if (prev <= N_MAX) {
                    ++hash_hits;
                    if (exact_lcm_equal_13(prev, x, info)) {
                        if (x < prev + K) ++overlap_eq;
                        else ++sep_eq;
                    }
                }
                prev = next_same[prev];
            }
            next_same[x] = it->second;
            it->second = x;
        } else {
            table.emplace(key, x);
        }
    }

    double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "=== WAVE 14 TRACK 2A: EXHAUSTIVE UNRESTRICTED k = 13 COLLISION SIEVE ===\n";
    std::cout << "  Verified Stormer 13-smooth pairs d*(123200,123201) (d=2..12): "
              << stormer_verified << "/11 (peak n = " << max_stormer_x << " <= " << N_MAX << ")\n";
    std::cout << "  Checked ALL n in [1, " << N_MAX << "] (unrestricted m >= n+13, exact cap m <= "
              << M_MAX << "): hash_hits=" << hash_hits << ", overlapping_eq=" << overlap_eq
              << ", separated=" << sep_eq << " (" << dt << "s)\n";
    if (sep_eq != 0 || stormer_verified != 11) return 1;
    std::cout << "PASS: 0 separated collisions for k = 13 up to n <= 2,000,000 (10x extension over 200k)!\n";
    return 0;
}
