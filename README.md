# Erdős Problem #677 — Unconditional Four-Zone $(k, \beta)$ Phase-Plane Bounds & Self-Contained Zone 1 Exclusion (`v1.4`)

**Author:** Ethan Cheung (`@Ethan-prog-netizen`)  
**Release:** `v1.4` (Global Master V16 + Waves 11–14 + Statement Bridge + Line-by-Line Self-Contained Zone 1 Exclusion Proof, December 2026)  
**Scope:** Strictly a **verified partial result** — 100% unconditional mathematics only (zero unproved conjectures, zero external axioms).


## Release `v1.4` Updates (Responding Directly to EPAD Review `q9mw3a`)
- **Fixed Lemma 4.1 & Lemma 4.2 typos:** Corrected the two Abel-summation typos in Lemma 4.1 (`e(F(v_K))`, `g(v_K-1)e(F(v_K)) - g(v_1)e(F(v_1))`) and replaced the `Lambda_min >= 1/4` overstatement in Lemma 4.2 with the exact 1-line trivial bound `|I'| <= 2|I'| sqrt(Lambda_min) <= 2|I'| Lambda_max / sqrt(Lambda_min)`.
- **Written Proof of the `m_step` Absorption Lemma (`Proposition 4.4`):** Explicitly quotes Ford (2002, Lemmas 2.1, 3.2, 3.3) and proves `m_step = max(m_large, P_0^(Delta_prev - Delta_next))` unconditionally for all `H >= 1`.
- **All 14 Ford (2002) Checkpoints & Recursion Schedules (`Table 2`):** Prints all 48 recursion steps `(r, j, omega)` across `d in {6,7,8,9}` and all 14 checkpoints with exact `(phi_1, ln P_0, ln m_large, ln m_small, Delta_ub, ln C_d)`.
- **Per-Box Chosen-Lemma Summary (`Table 3`):** Reports exact Weyl (`j=0..8`) vs. Ford sub-box counts and the bottleneck lemma + `(u, tau_Y)` cell for all 11 boxes on `[30,000, 120,000]`, noting explicitly that both `[80,000, 120,000]` (9,600/9,600 Weyl, 0 Ford) and the entire analytic tail `ln k >= 120,000` (§5.6) use **only Lemma A1 and zero Ford input**.

## Overview

Erdős Problem #677 asks whether $L_k(m) = \operatorname{lcm}(m+1, \dots, m+k)$ can ever equal $L_k(n)$ for separated blocks $m \ge n + k$. Writing $m = k^\beta$ ($\beta > 1$), Release `v1.4` provides:

- **Complete self-contained proof monograph** in `paper/Zone1_SelfContained_Exclusion_Proof.pdf` (sources `.tex` & `.md`), plus the tightened live 120-digit `mpmath.iv` checker `verify_zone1_selfcontained.py`:
  - **Part I (Theorem 1):** Proves unconditionally from first principles that no separated collision exists for any $\ln k \ge 30{,}000$ and $m \le k^{4 + 4\sqrt{6}/3}$, deriving every exponential-sum bound across all five regimes line by line in-text (stopped Buchstab lemma, Kushnirevich summation by parts, Lemma A1 Weyl differencing with $C_0 = 42.6175 < 42.62$, Lemma A2 Ford periodic tiling with `1.005` wrap and `2.02 e^{-E_0}`, binary-tree rank decoupling, $1.001$-sliced Cauchy–Schwarz, Regime 4 explicit short/long-shift derivation, Regime 5 block diagonal, and analytic monotonic tail) and citing only CHJ (2026, Thm. 1.4), Dusart (2010, Thm. 5.2), and Ford (2002, Lemmas 2.1, 3.2, 3.3). Certified peak continuous box error: **$\le 2{,}214.7\text{ ppm} < 4{,}477.9\text{ ppm}$** on $L \in [30{,}000, 120{,}000]$, derived monotonic tail **$\le 0.001294\text{ ppm}$** (legacy $\le 7.77\text{ ppm} \ll 4{,}477.9\text{ ppm}$) for all $L \ge 120{,}000$.
  - **Part II (Zones 2–3):** Formally defines $H_k^{\mathrm{full}}, H_k^{\mathrm{excess}}, H_k^{\mathrm{rough}}, B_{\mathrm{exact}}(k), D_k = M_k/k, \beta_{\mathrm{on}}(k), \beta_{\mathrm{irr}}(k)$ directly from $L_k(m) = L_k(n)$ and proves the centered $P_3$ Sylvester `18/5` cancellation, $4.65k + 23$ onset envelope, mod-30 / mod-30030 CRT edge floors, $d=2$ cut-equality ceiling ($< 1.15k^2$), and weighted Minkowski $d \ge 3$ bound ($\frac{1}{\sqrt{2}} k^{3/2}$).
- **231 pure-`Init` Lean `4.14.0` theorems** across 11 modules (`127` with `[]`, `104` with `[propext]`): zero Mathlib, zero external imports, zero `sorry`, zero `native_decide`, zero `Classical.choice`, zero `Quot.sound`, zero warnings under `lean -DwarningAsError=true`.
- **120-digit `mpmath.iv` Wave 14 anchors** (`12,800` at $\beta_{\mathrm{hi}}$ via decoupled Harman + Enlarged-Window BI; `5,750`/`6,000` at $\beta=6.020$ via BTY26; `[2.85, 3.10]` vdC $d=3$ seam).
- **Live PARI/GP Frobenius orbit verifiers** (max Weil RH error $< 10^{-30}$) and kernel-checked Rabin `GF(2)[T]` irreducibility proofs for Zone 4 curves $Q_{A,B}^{(k)}$ ($k \in \{7, 8, 9, 10\}$).
- **C++20 BSGS & finite searches** ($k = 7$ to $n \le 10^6$ independently confirming Julsgaard 2026; $k \in \{11, 12, 13, 14\}$ to $n \le 200{,}000$ and $k = 13$ to $n \le 2{,}000{,}000$ independently confirming our partial-results paper `3d69qb`/`p6s2tb`; plus `quartet_pmp_crusher` BSGS up to $n = 440{,}221{,}312{,}312$).
- **Updated technical overview:** `paper/erdos677_phase_plane_v1.pdf` (with source `.tex`).

## Explicit Honesty & Verification Boundary

1. **What Lean 4.14.0 kernel-checks:** `Erdos677StatementBridge.lean` proves official `blockLcm` equivalence and the base cases $k = 1, 2$; the remaining 224 Lean theorems check exact arithmetic inequalities, CRT tables, weighted Minkowski SOS (`weighted_minkowski_d3_sos`), LLL Gram determinant chains, and Galois-Rabin finite-field algebra. Lean does **not** prove the analytic Zone 1 exponential-sum theorems or Zones 2–4 collision exclusions beyond $k = 1, 2$.
2. **What prose + interval arithmetic + C++20 verify:** Theorem 1 ($\ln k \ge 30{,}000$) and the Zones 2–3 structural reductions rest unconditionally on `Zone1_SelfContained_Exclusion_Proof.pdf` + 120-digit `mpmath.iv` + C++20.
3. **Curve-to-orbit link:** In Zone 4, Lean verifies stored orbit and Rabin data, while curve polynomial generation and Frobenius point counting are verified live by the PARI/GP scripts.
4. **Overlapping search credit:** Finite C++20 collision confirmations for $k = 7$ ($n \le 10^6$) and $k = 11\text{–}14$ ($n \le 200{,}000$) explicitly confirm published/submitted bounds of Julsgaard (2026) and `3d69qb`.

## Quickstart Verification

Prerequisites: Lean `4.14.0` (`leanprover/lean4:v4.14.0`), Python 3 with `mpmath`, `g++` (C++20), and PARI/GP (`gp`).

```bash
PYTHONDONTWRITEBYTECODE=1 ./verify_all.sh
```

`verify_all.sh` executes all 7/7 gates:
1. Master `SHA256SUMS` & `lean-toolchain` check
2. `lean/Erdos677StatementBridge.lean` (`7/7` theorems, `-DwarningAsError=true`)
3. `v16_global_master/verify_all.sh` (`117/117` theorems)
4. `wave11_overlap_rigidity_k10/verify_all.sh` (`43/43` theorems)
5. `wave12_frontier_push/verify_all.sh` (`31/31` theorems)
6. `wave14_frontier_push/verify_all.sh` (`33/33` theorems)
7. `verify_zone1_selfcontained.py` (120-digit `mpmath.iv` certification of Theorem 1 for all $\ln k \ge 30{,}000$)

## Pure-`Init` Lean 4.14.0 Theorem Inventory (231 Theorems)

| Module | Path | Theorems | Axioms | Summary |
|---|---|---:|---|---|
| `Erdos677StatementBridge.lean` | `lean/` | 7 | `7 [propext]` | Official `blockLcm` equivalence, `Erdos677Conjecture`, $k = 1, 2$ exclusions |
| `Erdos677GlobalMasterV16.lean` | `v16_global_master/lean/` | 117 | `72 [], 45 [propext]` | Unified 4-zone arithmetic/CRT/mod-2 Galois data (V15+W9+W10+V16) |
| `Zone2OverlapBridge.lean` | `wave11_overlap_rigidity_k10/track1_zone2/` | 18 | `7 [], 11 [propext]` | Markov $P_3$, $r$-witness CRT dichotomy, $B_{\mathrm{exact}}(k)$ tables |
| `Zone3EdgeFloor.lean` | `wave11_overlap_rigidity_k10/track2_zone3/` | 11 | `5 [], 6 [propext]` | Mod-6 full-graph floor $3|E(H_k^{\mathrm{full}})| \ge k^2 - 2k + 18$ |
| `Zone4K10AndK9Mod2.lean` | `wave11_overlap_rigidity_k10/track3_zone4/` | 14 | `7 [], 7 [propext]` | $k = 10$ smooth/CRT & 66/66 mod-2 Rabin irreducibility certs |
| `Zone1Wave12Record.lean` | `wave12_frontier_push/lean/` | 8 | `5 [], 3 [propext]` | Wave 12 Zone 1 numeric anchor certs & Engine 2C calibration |
| `Zone23SeamPush.lean` | `wave12_frontier_push/lean/` | 12 | `5 [], 7 [propext]` | Sylvester `18/5`, $r=3$ ($k=15..17$), `4.65k+23`, mod-30, $<1.15k^2$ |
| `Zone4K10AndUnrestrictedK7.lean` | `wave12_frontier_push/lean/` | 11 | `5 [], 6 [propext]` | $k = 10$ 37/37 torsion & 33/37 irred; $k = 7$ rough inequalities |
| `Zone1Wave14BIAndPNT.lean` | `wave14_frontier_push/lean/` | 13 | `11 [], 2 [propext]` | Wave 14 BI constant, Harman `12,800`, BTY26 `5,750`, vdC $d=3$ |
| `Zone23Wave14MinkowskiMod30030.lean` | `wave14_frontier_push/lean/` | 12 | `5 [], 7 [propext]` | Weighted Minkowski $d\ge 3$ SOS, zero-table mod-30030 CRT, $k=11..13$ LLL |
| `Zone4Wave14QuartetCollapse.lean` | `wave14_frontier_push/lean/` | 8 | `5 [], 3 [propext]` | Quartet collapse arithmetic ($2k-2 = 12, 14, 16, 18$) |
| **Total** | | **231** | **127 `[]`, 104 `[propext]`** | **0 imports, 0 warnings, 0 `sorry`, 0 `Classical.choice`, 0 `Quot.sound`** |

## License

MIT License (see `LICENSE`).
