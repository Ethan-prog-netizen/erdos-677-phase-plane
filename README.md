# Erdős Problem #677 — Unconditional Four-Zone $(k, \beta)$ Phase-Plane Bounds & Pure-`Init` Lean 4.14.0 Library (`v1.0`)

**Author:** Ethan Cheung (`@Ethan-prog-netizen`)  
**Release:** `v1.0` (Global Master V16 + Wave 11 + Wave 12 + Statement Bridge, December 2026)  
**Scope:** Explicitly scoped **verified partial result** — 100% unconditional mathematics only (zero ABC, zero GRH, zero external axioms).

## Overview

Erdős Problem #677 asks whether $L_k(m) = \operatorname{lcm}(m+1, \dots, m+k)$ can ever equal $L_k(n)$ for separated blocks $m \ge n + k$. Writing $m = k^\beta$ ($\beta > 1$), this release packages a self-contained, independently reproducible verification archive spanning all four zones of the $(k, \beta)$ phase plane:

- **198 pure-`Init` Lean `4.14.0` theorems** across 8 modules (`106` with `[]`, `92` with `[propext]`): zero Mathlib, zero external imports, zero `sorry`, zero `native_decide`, zero `Classical.choice`, zero `Quot.sound`, zero warnings under `lean -DwarningAsError=true`.
- **120-digit `mpmath.iv` interval-arithmetic certificates** for Zone 1 explicit asymptotic anchors.
- **Live PARI/GP Frobenius orbit verifiers** (max Weil RH error $< 10^{-30}$) and kernel-checked Rabin `GF(2)[T]` irreducibility proofs for Zone 4 curves $Q_{A,B}^{(k)}$ ($k \in \{7, 8, 9, 10\}$).
- **Exhaustive C++20 collision sieves** ($k = 7$ to $n \le 10^6$; $k \in \{11, 12, 13, 14\}$ to $n \le 200{,}000$).
- **Publication-grade technical summary** in `paper/erdos677_phase_plane_v1.pdf` (with source `paper/erdos677_phase_plane_v1.tex`).

## Quickstart Verification

Prerequisites: Lean `4.14.0` (`leanprover/lean4:v4.14.0`), Python 3 with `mpmath`, `g++` (C++20), and PARI/GP (`gp`).

```bash
./verify_all.sh
```

`verify_all.sh` verifies `SHA256SUMS`, compiles `lean/Erdos677StatementBridge.lean` under `-DwarningAsError=true` with a strict axiom audit, and sequentially runs the standalone verification gates in:
1. `v16_global_master/verify_all.sh`
2. `wave11_overlap_rigidity_k10/verify_all.sh`
3. `wave12_frontier_push/verify_all.sh`

## Pure-`Init` Lean 4.14.0 Theorem Inventory (198 Theorems)

| Module | Path | Theorems | Axioms | Summary |
|---|---|---:|---|---|
| `Erdos677StatementBridge.lean` | `lean/` | 7 | `7 [propext]` | Official `blockLcm` equivalence to list-fold LCM, `Erdos677Conjecture`, $k = 1, 2$ closures |
| `Erdos677GlobalMasterV16.lean` | `v16_global_master/lean/` | 117 | `72 [], 45 [propext]` | Unified 4-zone master (V15+W9+W10), $k \in \{7,8,9\}$ square-class, $k \in \{7,8\}$ mod-2 Galois, V16 Zone 1 |
| `Zone2OverlapBridge.lean` | `wave11_overlap_rigidity_k10/track1_zone2/` | 18 | `7 [], 11 [propext]` | Wave 11 Zone 2 $B_{\mathrm{exact}}(k)$ & $r$-witness CRT overlap bridge |
| `Zone3EdgeFloor.lean` | `wave11_overlap_rigidity_k10/track2_zone3/` | 11 | `5 [], 6 [propext]` | Wave 11 mod-6 full-graph edge floor $3|E(H_k^{\mathrm{full}})| \ge k^2 - 2k + 18$ |
| `Zone4K10AndK9Mod2.lean` | `wave11_overlap_rigidity_k10/track3_zone4/` | 14 | `7 [], 7 [propext]` | Wave 11 $k = 10$ square-class & 66/66 $k \in \{7,8,9\}$ $\mathbb{F}_2[G_{\mathbb{Q}}]$-irreducibility |
| `Zone1Wave12Record.lean` | `wave12_frontier_push/lean/` | 8 | `5 [], 3 [propext]` | Wave 12 Zone 1 anchors (`15,850 / 13,800 / 9,420 / 6,500`) & Engine 2C calibration |
| `Zone23SeamPush.lean` | `wave12_frontier_push/lean/` | 12 | `5 [], 7 [propext]` | Wave 12 Sylvester `18/5`, $r=3$ at $k \ge 15$, `4.65k+23`, mod-30 `25|E| >= 9k^2-10k+46`, $\beta_{\mathrm{irr}} < 1.15k^2$ |
| `Zone4K10AndUnrestrictedK7.lean` | `wave12_frontier_push/lean/` | 11 | `5 [], 6 [propext]` | Wave 12 $k = 10$ 37/37 torsion & 33/37 $\mathbb{F}_2[G_{\mathbb{Q}}]$-irred; unrestricted $k = 7$ $|E(H_7^{\mathrm{rough}})| \ge 8$ |
| **Total** | | **198** | **106 `[]`, 92 `[propext]`** | **0 imports, 0 warnings, 0 `sorry`, 0 `Classical.choice`, 0 `Quot.sound`** |

## Key Unconditional Milestones & Honesty Gates

- **Zone 1 (Asymptotic large $k$):** Certified 120-digit `mpmath.iv` thresholds $\ln k_0(\beta)$ at $\beta_{\mathrm{hi}} = 4 + \frac{4\sqrt{6}}{3} \mapsto \mathbf{15{,}850}$, $7.000 \mapsto \mathbf{13{,}800}$, $6.500 \mapsto \mathbf{9{,}420}$, and $6.020 \mapsto \mathbf{6{,}500}$. *Honesty gate:* explicit Ford+Heath-Brown VMVT hits its unique optimum at $d = 9$ ($\Delta = 0$ lower floor `9,917.6`); breaking below `6,500` requires replacing VMVT with reciprocal energy $E_{16}$ and upgrading the explicit PNT low-frequency ladder.
- **Zone 2 (Intermediate $k$):** Centered $P_3$ Sylvester constant reduced from `8` to `18/5 = 3.60`, strictly lowering $\beta_{\mathrm{on}}(k)$ at all 42 integers $k \in [11, 52]$, dropping the $r = 3$ zero-gap overlap cutoff to $k \ge 15$, and proving $\beta_{\mathrm{on}}(k) \le 4.65k + 23$ for all $k \ge 53$. C++20 sieves certify zero collisions for $k \in \{11, 12, 13, 14\}$ up to $n \le 200{,}000$.
- **Zone 3 (High-$\beta$ rigidity):** Kernel-verified mod-30 universal full-graph edge floor $25|E(H_k^{\mathrm{full}})| \ge 9k^2 - 10k + 46$ ($k \ge 11$) and tightened cut-equality irrationality ceiling $\beta_{\mathrm{irr}}(k) < 1.15k^2$ ($k \ge 11$, asymptote $1.00k^2$).
- **Zone 4 (Fixed $k \in \{7, 8, 9, 10\}$):** Complete 103/103 even-rough square-class closure (`22 + 13 + 31 + 37` reduced ratios) and unconditional Galois torsion wall (`103/103` $\ell \in \{2,3,5\}$ trivial rational torsion, `37/37` $k=10$ $\mathbb{Q}$-simple, `99/103` $\mathbb{F}_2[G_{\mathbb{Q}}]$-irreducible). For *unrestricted* $k = 7$, exhaustive C++20 sieving ($n \le 10^6$) and rough-bijection elimination lift $|E(H_7^{\mathrm{rough}})| \ge 8$ (`261` surviving topologies). *Honesty gate:* even-rough square-class closures are strictly distinct from full unrestricted closures for $k \in \{7, 8, 9, 10\}$.

## Repository Structure

```text
.
├── README.md
├── LICENSE
├── EPAD_SUBMISSION_TEXT.md
├── SHA256SUMS
├── lean-toolchain
├── verify_all.sh
├── lean/
│   └── Erdos677StatementBridge.lean
├── logs/
│   └── Erdos677StatementBridge.axioms.log
├── paper/
│   ├── erdos677_phase_plane_v1.tex
│   └── erdos677_phase_plane_v1.pdf
├── v16_global_master/
├── wave11_overlap_rigidity_k10/
└── wave12_frontier_push/
```

## License

MIT License (see `LICENSE`).
