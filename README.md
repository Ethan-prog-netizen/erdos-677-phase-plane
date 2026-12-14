# Erdős Problem #677 — Unconditional Four-Zone $(k, \beta)$ Phase-Plane Bounds & Pure-`Init` Lean 4.14.0 Library (`v1.1`)

**Author:** Ethan Cheung (`@Ethan-prog-netizen`)  
**Release:** `v1.1` (Global Master V16 + Waves 11, 12, & 14 + Statement Bridge, December 2026)  
**Scope:** Explicitly scoped **verified partial result** — 100% unconditional mathematics only (zero ABC, zero GRH, zero external axioms).

## Overview

Erdős Problem #677 asks whether $L_k(m) = \operatorname{lcm}(m+1, \dots, m+k)$ can ever equal $L_k(n)$ for separated blocks $m \ge n + k$. Writing $m = k^\beta$ ($\beta > 1$), this release packages a self-contained, independently reproducible verification archive spanning all four zones of the $(k, \beta)$ phase plane:

- **231 pure-`Init` Lean `4.14.0` theorems** across 11 modules (`127` with `[]`, `104` with `[propext]`): zero Mathlib, zero external imports, zero `sorry`, zero `native_decide`, zero `Classical.choice`, zero `Quot.sound`, zero warnings under `lean -DwarningAsError=true`.
- **120-digit `mpmath.iv` interval-arithmetic certificates** for Zone 1 explicit asymptotic anchors (`12,800` at $\beta_{\mathrm{hi}}$, `5,750`/`6,000` at $\beta=6.020$, `[2.85, 3.10]` vdC $d=3$ seam).
- **Live PARI/GP Frobenius orbit verifiers** (max Weil RH error $< 10^{-30}$) and kernel-checked Rabin `GF(2)[T]` irreducibility proofs for Zone 4 curves $Q_{A,B}^{(k)}$ ($k \in \{7, 8, 9, 10\}$).
- **Exhaustive C++20 collision sieves & BSGS crushers** ($k = 7$ to $n \le 10^6$; $k \in \{11, 12, 13, 14\}$ to $n \le 200{,}000$; $k = 13$ to $n \le 2{,}000{,}000$; `quartet_pmp_crusher` BSGS up to $n = 440{,}221{,}312{,}312$).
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
4. `wave14_frontier_push/verify_all.sh`

## Pure-`Init` Lean 4.14.0 Theorem Inventory (231 Theorems)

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
| `Zone1Wave14BIAndPNT.lean` | `wave14_frontier_push/lean/` | 13 | `11 [], 2 [propext]` | Wave 14 combined BI+Harman `12,800`, BTY26 `5,750`/`6,000`, vdC $d=3$ `[2.85, 3.10]` seam |
| `Zone23Wave14MinkowskiMod30030.lean` | `wave14_frontier_push/lean/` | 12 | `5 [], 7 [propext]` | Wave 14 $k=12,13$ $r=3$ & $k=11$ $r=4$ $P_3$ overlap, weighted Minkowski $d\ge 3$, mod-30030 CRT |
| `Zone4Wave14QuartetCollapse.lean` | `wave14_frontier_push/lean/` | 8 | `5 [], 3 [propext]` | Wave 14 $k \in \{7..10\}$ quartet collapse $|E(H_k^{\mathrm{rough}})| \ge 2k-2 = 12, 14, 16, 18$ |
| **Total** | | **231** | **127 `[]`, 104 `[propext]`** | **0 imports, 0 warnings, 0 `sorry`, 0 `Classical.choice`, 0 `Quot.sound`** |

## Key Unconditional Milestones & Honesty Gates

- **Zone 1 (Asymptotic large $k$, using cited Bombieri–Iwaniec / Ford 2002 / BTY26 / Priority 1 PNT inputs):** Certified 120-digit `mpmath.iv` thresholds $\ln k_0(\beta)$ at $\beta_{\mathrm{hi}} = 4 + \frac{4\sqrt{6}}{3} \mapsto \mathbf{12{,}800}$ (combined decoupled Harman + Enlarged-Window Exact-Diagonal BI), $7.000 \mapsto \mathbf{13{,}800}$, $6.500 \mapsto \mathbf{9{,}420}$, and $6.020 \mapsto \mathbf{5{,}750}$ (drop-in) / $\mathbf{6{,}000}$ ($5\times$-conservative), plus `[2.85, 3.10]` vdC $d=3$ seam `95/(4-beta)`.
- **Zone 2 (Intermediate $k$):** Centered $P_3$ Sylvester constant `18/5 = 3.60`, per-signature $P_3$ CRT closing **`r = 3` for all `k >= 12`** (`k = 12, 13` closed, `k = 11` closed at `r = 4`), and $\beta_{\mathrm{on}}(k) \le 4.65k + 23$ ($k \ge 53$). C++20 sieves certify zero collisions for $k \in \{11..14\}$ up to $n \le 200{,}000$ and $k = 13$ up to $n \le 2{,}000{,}000$.
- **Zone 3 (High-$\beta$ rigidity):** Mod-30 floor $25|E| \ge 9k^2 - 10k + 46$ ($k \ge 11$), zero-table mod-30030 CRT (`273,347/715,715 = 0.381922`), weighted Minkowski $d \ge 3$ $\beta_{\mathrm{irr}}^{(d\ge 3)}(k) \le \frac{1}{\sqrt{2}} k^{3/2}$, and $d=2$ $\beta_{\mathrm{irr}}(k) < 1.15k^2$.
- **Zone 4 (Fixed $k \in \{7, 8, 9, 10\}$):** Complete 103/103 even-rough square-class closure (`22 + 13 + 31 + 37`), Galois torsion wall (`103/103` trivial $\ell \in \{2,3,5\}$ torsion, `99/103` $\mathbb{F}_2[G_{\mathbb{Q}}]$-irreducible), and unrestricted quartet collapse (`quartet_pmp_crusher.cpp` BSGS up to $n = 440{,}221{,}312{,}312$, $0$ collisions) certifying **`|E(H_k^rough)| >= 2k - 2 = 12, 14, 16, 18`** across $k \in \{7, 8, 9, 10\}$.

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
├── wave12_frontier_push/
└── wave14_frontier_push/
```

## License

MIT License (see `LICENSE`).
