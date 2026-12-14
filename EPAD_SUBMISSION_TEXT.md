# Erdős Problem a Day — Submission Draft (`erdosproblemaday.com/submit`)

Use the fields below when submitting Release `v1.1` as a **verified partial result** on [erdosproblemaday.com/submit](https://erdosproblemaday.com/submit).

## Problem Number
`677`

## Result Type
`Verified Partial Result (Unconditional 4-Zone Phase-Plane Bounds + Pure-Init Lean 4.14.0 Library)`

## Author
`Ethan Cheung (@Ethan-prog-netizen)`

## Links
- **GitHub Repository / Release `v1.1`:** `https://github.com/Ethan-prog-netizen/erdos-677-phase-plane/releases/tag/v1.1`
- **Summary Paper (included in release):** `paper/erdos677_phase_plane_v1.pdf`

## Summary of Claimed Partial Results (100% Unconditional)
This submission does **not** claim a full solution to Erdős Problem #677. It provides a self-contained, 100% unconditional verification archive (zero ABC, zero GRH, zero external axioms) organizing separated collisions $L_k(m) = L_k(n)$ ($m \ge n + k$, $m = k^\beta$) into a 4-Zone $(k, \beta)$ phase-plane framework, backed by **231 pure-`Init` Lean `4.14.0` theorems** (`0` Mathlib, `0` external imports, `0` `sorry`, `0` `native_decide`, `0` `Classical.choice`, `0` `Quot.sound`; strictly `127 []` and `104 [propext]`, `0` warnings under `-DwarningAsError=true`), 120-digit `mpmath.iv` interval certificates, live PARI/GP Frobenius orbit verifiers, and C++20 sieves / BSGS crushers:

1. **Statement Bridge (`lean/Erdos677StatementBridge.lean`, 7 theorems):** Defines `blockLcm n k` via `Nat.lcm`, proves equivalence to the list-fold LCM over $[n+1, \dots, n+k]$, formalizes `Erdos677Conjecture`, and proves the $k = 1, 2$ base closures directly.
2. **Zone 1 — Asymptotic Threshold Optimization (120-digit `mpmath.iv` + Lean, using cited Bombieri–Iwaniec / Ford 2002 / BTY26 / Priority 1 PNT bounds):** Combining decoupled Harman + Enlarged-Window Exact-Diagonal BI, Ford (2002) / Heath-Brown (2017) VMVT, and Bellotti–Trudgian–Yang (2026) low-frequency PNT bounds, 120-digit `mpmath.iv` certifies $\ln k_0(\beta_{\mathrm{hi}}) = 12{,}800$, $\ln k_0(7.000) = 13{,}800$, $\ln k_0(6.500) = 9{,}420$, and $\ln k_0(6.020) = 5{,}750$ (drop-in) / $6{,}000$ ($5\times$-conservative), plus the `[2.85, 3.10]` vdC $d=3$ seam `95/(4-beta)`.
3. **Zone 2 — Centered Sylvester Onset, Per-Signature $P_3$, & C++20 Sieves:** Centered $P_3$ cancellation reduces the Sylvester modulus constant from $8$ to $18/5 = 3.60$, closes **`r = 3` for all `k >= 12`** ($k = 12, 13$ closed; $k = 11$ closed at $r = 4$), and proves $\beta_{\mathrm{on}}(k) \le 4.65k + 23$ ($k \ge 53$). Exhaustive C++20 sieves verify zero separated collisions for $k \in \{11, 12, 13, 14\}$ ($n \le 200{,}000$) and $k = 13$ ($n \le 2{,}000{,}000$, including all 11/11 Størmer 13-smooth pairs).
4. **Zone 3 — Mod-30 / Mod-30030 CRT & Weighted Minkowski $d \ge 3$:** Kernel-verified mod-30 floor $25|E| \ge 9k^2 - 10k + 46$ ($k \ge 11$), zero-table mod-30030 CRT (`273,347/715,715 = 0.381922`), weighted Minkowski $d \ge 3$ bound $\beta_{\mathrm{irr}}^{(d\ge 3)}(k) \le \frac{1}{\sqrt{2}} k^{3/2}$, and $d = 2$ ceiling $\beta_{\mathrm{irr}}(k) < 1.15k^2$ ($k \ge 11$).
5. **Zone 4 — Fixed $k \in \{7, 8, 9, 10\}$ Square-Class, Galois Wall, & Unrestricted Quartet Collapse:**
   - *Even-rough square-class stratum ($p > k \implies 2 \mid v_p(m+i)$):* Complete unconditional closure of all $103/103$ reduced ratios across $k \in \{7, 8, 9, 10\}$.
   - *Unconditional Galois torsion/irreducibility on $Q_{A,B}^{(k)}$:* Live PARI/GP Frobenius orbits (max Weil RH error $< 10^{-30}$) + kernel-checked Rabin `GF(2)[T]` proofs certify $\operatorname{Jac}(Q_{A,B}^{(k)})[\ell](\mathbb{Q}) = \{0\}$ ($\ell \in \{2,3,5\}$) for $103/103$ curves, $\mathbb{Q}$-simplicity for $37/37$ $k=10$ curves, and $\mathbb{F}_2[G_{\mathbb{Q}}]$-irreducibility for $99/103$ curves ($66/66$ for $k \in \{7,8,9\}$, $33/37$ for $k = 10$).
   - *Unrestricted quartet ($k \in \{7, 8, 9, 10\}$):* Exhaustive C++20 sieving ($k = 7$ to $n \le 10^6$), Matveev + 2-round 4D LLL, and `quartet_pmp_crusher.cpp` BSGS ($2,923$ tasks up to $n = 440{,}221{,}312{,}312$, $0$ separated collisions) collapse all $280$ $C \in \{3,4\}$ topologies and universally certify **`|E(H_k^rough)| >= 2k - 2 = 12, 14, 16, 18`** across $k \in \{7, 8, 9, 10\}$.

## Reproduction Instructions
Clone Release `v1.1` in a clean directory with Lean `4.14.0`, Python 3 (`mpmath`), `g++`, and `gp` (PARI/GP), then run:
```bash
./verify_all.sh
```

## AI / Human Provenance Disclosure
Human-directed research program designed, audited, and maintained by Ethan Cheung (`@Ethan-prog-netizen`), using AI-assisted theorem proving, formalization, and computational scripting (Gemini + Antigravity). Every theorem, axiom dependency, interval-arithmetic bound, PARI/GP Frobenius orbit, and C++20 sieve/BSGS run is independently machine-checked from scratch by `./verify_all.sh` with zero unverified claims.
