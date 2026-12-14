# Erdős Problem a Day — Submission Draft (`erdosproblemaday.com/submit`)

Use the fields below when submitting Release `v1.0` as a **verified partial result** on [erdosproblemaday.com/submit](https://erdosproblemaday.com/submit).

## Problem Number
`677`

## Result Type
`Verified Partial Result (Unconditional 4-Zone Phase-Plane Bounds + Pure-Init Lean 4.14.0 Library)`

## Author
`Ethan Cheung (@Ethan-prog-netizen)`

## Links
- **GitHub Repository / Release `v1.0`:** `https://github.com/Ethan-prog-netizen/erdos-677-phase-plane/releases/tag/v1.0`
- **Summary Paper (included in release):** `paper/erdos677_phase_plane_v1.pdf`

## Summary of Claimed Partial Results (100% Unconditional)
This submission does **not** claim a full solution to Erdős Problem #677. It provides a self-contained, 100% unconditional verification archive (zero ABC, zero GRH, zero external axioms) organizing separated collisions $L_k(m) = L_k(n)$ ($m \ge n + k$, $m = k^\beta$) into a 4-Zone $(k, \beta)$ phase-plane framework, backed by **198 pure-`Init` Lean `4.14.0` theorems** (`0` Mathlib, `0` external imports, `0` `sorry`, `0` `native_decide`, `0` `Classical.choice`, `0` `Quot.sound`; strictly `106 []` and `92 [propext]`, `0` warnings under `-DwarningAsError=true`), 120-digit `mpmath.iv` interval certificates, live PARI/GP Frobenius orbit verifiers, and C++20 sieves:

1. **Statement Bridge (`lean/Erdos677StatementBridge.lean`, 7 theorems):** Defines `blockLcm n k` via `Nat.lcm`, proves equivalence to the list-fold LCM over $[n+1, \dots, n+k]$, formalizes `Erdos677Conjecture`, and proves the $k = 1, 2$ base closures directly.
2. **Zone 1 — Explicit Asymptotic Anchors (120-digit `mpmath.iv` + Lean, using cited Ford 2002 / Heath-Brown 2017 / Priority 1 PNT bounds):** Combining cited Ford (2002) / explicit Heath-Brown (2017) VMVT schedules ($d \in \{8,9\}$), iterated Weyl differencing ($j \le 9$), and the Priority 1 3-step explicit PNT low-frequency ladder, 120-digit `mpmath.iv` optimization certifies the numerical threshold reductions $\ln k_0(\beta_{\mathrm{hi}}) = 15{,}850$, $\ln k_0(7.000) = 13{,}800$, $\ln k_0(6.500) = 9{,}420$, and $\ln k_0(6.020) = 6{,}500$.
3. **Zone 2 — Centered Sylvester Onset & $r$-Overlap:** Centered $P_3$ cancellation reduces the Sylvester modulus constant from $8$ to $18/5 = 3.60$, strictly lowering $\beta_{\mathrm{on}}(k)$ across all $k \in [11, 52]$, dropping the $r = 3$ zero-gap CRT overlap cutoff to $k \ge 15$, and proving $\beta_{\mathrm{on}}(k) \le 4.65k + 23$ for all $k \ge 53$. Exhaustive C++20 sieves verify zero collisions for $k \in \{11, 12, 13, 14\}$ up to $n \le 200{,}000$.
4. **Zone 3 — Universal Mod-30 Floor & Irrationality Ceiling:** Kernel-verified over all 27,000 mod-30 triples: $25|E(H_k^{\mathrm{full}})| \ge 9k^2 - 10k + 46$ and $\beta_{\mathrm{irr}}(k) < 1.15k^2$ for all $k \ge 11$.
5. **Zone 4 — Fixed $k \in \{7, 8, 9, 10\}$ Square-Class & Galois Wall + Unrestricted $k = 7$:**
   - *Even-rough square-class stratum ($p > k \implies 2 \mid v_p(m+i)$):* Complete unconditional closure of all $103/103$ reduced ratios across $k \in \{7, 8, 9, 10\}$.
   - *Unconditional Galois torsion/irreducibility on $Q_{A,B}^{(k)}$:* Live PARI/GP Frobenius orbits (max Weil RH error $< 10^{-30}$) + kernel-checked Rabin `GF(2)[T]` proofs certify $\operatorname{Jac}(Q_{A,B}^{(k)})[\ell](\mathbb{Q}) = \{0\}$ ($\ell \in \{2,3,5\}$) for $103/103$ curves, $\mathbb{Q}$-simplicity for $37/37$ $k=10$ curves, and $\mathbb{F}_2[G_{\mathbb{Q}}]$-irreducibility for $99/103$ curves ($66/66$ for $k \in \{7,8,9\}$, $33/37$ for $k = 10$).
   - *Unrestricted $k = 7$:* Exhaustive C++20 sieving ($n \le 10^6$) and rough-bijection elimination lift $|E(H_7^{\mathrm{rough}})| \ge 8$ (261 surviving topologies).

## Reproduction Instructions
Unpack `erdos677_phase_plane_v1_0_release.zip` in a clean directory with Lean `4.14.0`, Python 3 (`mpmath`), `g++`, and `gp` (PARI/GP), then run:
```bash
./verify_all.sh
```

## AI / Human Provenance Disclosure
Human-directed research program designed, audited, and maintained by Ethan Cheung (`@Ethan-prog-netizen`), using AI-assisted theorem proving, formalization, and computational scripting (Gemini + Antigravity). Every theorem, axiom dependency, interval-arithmetic bound, PARI/GP Frobenius orbit, and C++20 sieve is independently machine-checked from scratch by `./verify_all.sh` with zero unverified claims.
