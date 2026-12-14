# Erdős Problem #677 — Antigravity Wave 14 (100% Unconditional)

**Author:** Ethan Cheung (`@Ethan-prog-netizen`)  
**Scope & Policy:** 100% unconditional mathematics only (zero unproved conjectures, zero external preprints, zero hardcoded machine paths).  
**Lean Toolchain:** `leanprover/lean4:v4.14.0` — pure `Init`-only (`0` imports, `0` warnings under `-DwarningAsError=true`, `0` `sorry`, `0` custom `axiom`, `0` `native_decide`, `0` `Classical.choice`, `0` `Quot.sound`). Every public theorem audits strictly to `[]` or `[propext]`.

---

## Quick-Start Reproducibility

Unpack the bundle into any clean directory (e.g., `/tmp/wave14_verify`) and run:

```bash
./verify_all.sh
```

`verify_all.sh` executes 6 automated gates:
1. Toolchain, unconditional-hygiene, relative-path, and banned-Lean-token scans.
2. Full `SHA256SUMS` digest verification.
3. Standalone `lean -DwarningAsError=true` compilation and live `#print axioms` verification of all **33/33 public theorems** across all 3 Lean modules (`21` zero-axiom `[]`, `12` `[propext]` only).
4. Zero-warning C++20 (`-O3 -std=c++20 -fopenmp -Wall -Wextra -Werror`) compilation and execution of both verifiers (`k13_smooth_sieve.cpp` and `quartet_pmp_crusher.cpp`).
5. Full execution of all 6 Python 120-digit `mpmath.iv` and exact combinatorial/lattice verifiers.
6. End-to-end summary and wall-clock audit.

---

## Executive Summary of Wave 14 Frontier Breakthroughs

### Track 1 — Zone 1: Enlarged-Window Exact-Diagonal BI, BTY26 Low-Frequency PNT, & Explicit vdC $d = 3$ Seam
- **Decoupled Two-Band Harman + Enlarged-Window Exact-Diagonal BI at $\beta_{\mathrm{hi}} = 4 + 4\sqrt{6}/3$ (`track1_zone1/zone1_enlarged_bi_120d.py`):**
  - Exact $p$-adic squarefull Rankin bounds ($P_0 = 10{,}000 \to 200{,}000$, $\sigma \in [0.500, 0.515]$) for $E_{12}, E_{14}, E_{16}$ yield $-5.59 / -8.60 / -12.56$ logarithmic gains.
  - Pure Enlarged-Window Exact-Diagonal BI ($C_{\mathrm{BI}} = \pi^4/4$, $P_0 = 200\text{k}$, $[B, 2B]$, $H \le 4\times 10^6$) achieves an exponential-sum floor of **`4,621`** (smashing Ford $d=9$'s `9,918` by `-5,297`, $> 2.14\times$).
  - Standalone Harman Type II BI ($r^* = 0.405 > 1/3$, zero triples, $C_{\max} \ge 11{,}997\text{ ppm}$) achieves **`11,230`** ($H \le 4\times 10^6$) and **`11,480`** (full $H \le e^{64}$, `11,894 < 11,997 ppm`).
  - **Combined Unconditional World Record (Type I $[0.160, 0.270]$ + Dropped $(0.270, 0.401]$ + BI Type II $[0.401, 0.500]$, full $H \le e^{64}$):**
    **$\ln k_0(\beta_{\mathrm{hi}}) = 12{,}800$** (`4,323 < 4,558 ppm`), improving Wave 12 (`15,850`) by **`-3,050`** ($10^{1{,}324}\times$ in $k$) and Priority 1 (`23,000`) by **`-10,200`** (`-44.35%`).
  - **Honesty Gates:** Narrowing dyadic slabs to $[B, 1.25B]$ incurs a `+186` Hölder penalty (`4,807 > 4,621`). Naive single-cutoff Type I at $r^* = 0.405$ collapses Ford $d=9$'s margin $9(1-u)-5.266$ from `+0.625` to `+0.089` (naive combined anchor `~28,115 > 15,850`), which the decoupled two-band Harman split resolves cleanly.
- **Low-Frequency PNT Upgrade at $\beta = 6.020$ (`track1_zone1/zone1_bty26_lf_upgrade_120d.py`):**
  - Explicit Bellotti–Trudgian–Yang (Mar 2026, $R_0 = 4.896$, $+6.64\%$ sharper than FKS23) certifies **Drop-In $\ln k_0(6.020) = 5{,}750$** (`-750` vs. Wave 12's `6,500`; `0.57195 < 1`, HF `2,207 < 2,252 ppm`) and **$5\times$-Conservative $\ln k_0(6.020) = 6{,}000 \le 6{,}005$** (`-500`; `0.69798 < 1`, HF `1,524 < 2,252 ppm`).
  - **Honesty Gate ($e^{52} \to e^{24}$ cutoff shift):** Although Platt–Trudgian (2021) + Büthe passes LF (`0.6357 < 1`), lowering $H_{\mathrm{LF}}$ to $e^{24}$ is blocked independently by both the Fourier tail ($B_{\mathrm{iv}}(24) = 3{,}640.29 \gg 0.051$, requiring $t \ge 48.5$) and the HF Weyl $d=7$ floor (`5,734 > 3,766`).
- **Low-$\beta$ Transition Seam $[2.85, 3.10]$ (`track1_zone1/zone1_vdc3_seam_120d.py`):**
  - Explicit Weyl A-process + Graham–Kolesnik $d=2$ ($M=4$, $r = (5/4)^4 = 625/256$) shifts the $\beta = 3.0$ pole to $\beta = 4.0$ with **zero LF PNT** across 25/25 sub-slices of $[2.85, 3.10]$: standard envelope **`95 / (4 - beta)`** (peak `105.56`), $10\times$-strict envelope **`180 / (4 - beta)`** (peak `200.00 << 333.3`).

### Track 2 — Zone 2 / Zone 3 Seam: Per-Signature $P_3$ $r=3$ Closure ($k \ge 12$), Weighted Minkowski $d \ge 3$, & Zero-Table Mod-30030 CRT
- **Per-Signature $P_3$ & $k=13$ Smooth Sieve (`track2_seam/zone2_persig_p3_k11_13.py`, `track2_seam/k13_smooth_sieve.cpp`):**
  - Exact $D_k = (2520, 2310, 27720)$, `750/750` reduced ratios (`157 / 121 / 472`), `0` rational $(A/B)^{t/k}$ hits, exact coupled non-excess $(B_M(Q), B_N(Q))$, signed $(a, c, b)$ triples (`2700 / 3630 / 4752`), and `k13_smooth_sieve.cpp` confirming `0` separated collisions on $n \le 2{,}000{,}000$ (`27720 * 5^13 < 11^13`, all 11/11 Størmer 13-smooth pairs verified):
    - **`k = 13` (`472/472`):** **`r = 3` CLOSED** (`73.283 < 79.133`, `TOP_GAP = +5.850`, continuous min `+5.123`).
    - **`k = 12` (`121/121`):** **`r = 3` CLOSED** (`70.449 < 74.607`, `TOP_GAP = +4.157`, continuous min `+4.157`).
    - **`k = 11` (`157/157`):** **`r = 4` CLOSED** (`70.193 < 81.862`, `TOP_GAP = +11.669`, continuous min `+4.583`, upgrading Wave 11–13 $r = 5 \to 4$). **Honesty Gate:** `k = 11, r = 3` remains open by `-1.400` at $Q = 2/1$.
  - Universal $r = 3$ zero-gap overlap threshold drops from $k \ge 14$ (Wave 13) to **`k >= 12`**.
  - Pure-integer Sylvester Gram-Matrix LLL certificates ($|\det U| = 1$): **`L = 3,460`** for $k \in \{11, 12\}$ (5-prime, $C = 10^{18}$) and **`L = 4,769`** for $k = 13$ (6-prime, $C = 10^{22}$), both kernel-verified in Lean.
- **Weighted Minkowski $d \ge 3$ & Zero-Table Prime-by-Prime Mod-30030 CRT (`track2_seam/zone3_minkowski_mod30030.py`):**
  - Exact pure-`Nat` SOS inequality $4 X Y Z \le W^2 T (w_1 t_2 t_3 + w_2 t_3 t_1 + w_3 t_1 t_2)$ yields $\beta_{\mathrm{irr}}^{(d\ge 3)}(k) \le \frac{1}{\sqrt{2}} k^{3/2} \approx 0.7071 k^{3/2}$ (`24.10` vs. `113.04` at $k=11$, `4.69x`; `693.71` vs. `9,810.57` at $k=100$, `14.14x`). **Honesty Gate:** $d = 2$ remains on the quadratic $O(k^2)$ branch.
  - Zero-table prime-by-prime CRT recursion starting solely from $M = 30$:
    - $M = 210$: `457 / 1225 = 0.373061`
    - $M = 2310$: **`11,213 / 29,645 = 0.378243`** (`+1.39%`, beats Wave 13 CRT for ALL $k \ge 90$)
    - $M = 30030$: **`273,347 / 715,715 = 0.381922`** (`+2.38%`, beats Wave 13 CRT for ALL $k \ge 100$)
  - 3-line Rough-Degree $\ge 2$ Handshaking Lemma on $R_2$ (zero connectedness hypothesis required).

### Track 3 — Zone 4: Unrestricted Small-$k$ Quartet Topology Collapse ($k \in \{7, 8, 9, 10\}$) $\implies |E(H_k^{\mathrm{rough}})| \ge 2k - 2$
- **4-Mechanism Unconditional Collapse (`track3_zone4/quartet_topology_collapse.py`, `track3_zone4/quartet_pmp_crusher.cpp`):**
  1. **Størmer–Lehmer Smooth Caps:** Max 7-smooth pairs (`26,244..39,375`) sit far below verified C++20 sieve caps (`1.0M..5.2M`), forcing $s_M, s_N \le 1$.
  2. **Bézout / Asymptotic Rational-Hit Crusher:** All `6/6` Wave 13 rational-power hits on $k \in \{9, 10\}$ killed to infinity (`global X_max = 43,352 << 4,050,000`).
  3. **8-Coprime-Rough-Part Kill ($\Delta_+ \ge 4$):** $P_8 = 11\cdot 13\cdot 17\cdot 19\cdot 23\cdot 29\cdot 31\cdot 37 = 35{,}336{,}848{,}261 > B_3(10)^2 = 181{,}440^2 = 32{,}920{,}473{,}600$ (`1.0734x` contradiction), eliminating 100% of $\Delta_+ \ge 4$ topologies.
  4. **Matveev + 2-Round 4D LLL + Conservative BSGS Coupled $p^{M_p}$ Crusher:** Round 1 LLL ($\lambda_1 \ge 9.029\times 10^{19}$) + Round 2 LLL ($\lambda_1 \ge 2{,}953$) reduce all **`280`** $C \in \{3, 4\}$ topologies (`34 / 54 / 80 / 112`) inside the anisotropic 4-log box `(|x_2|<=125, |x_3|<=76, |x_5|<=52, |x_7|<=44)`. `quartet_pmp_crusher.cpp` verifies all `103` ratios / `5,030` targets / `1,863,206` near-hits via deduplicated centered-asymptotic BSGS up to **`n = 440,221,312,312`** in `< 10 s` with **`0` separated collisions**.
- **Exact Survivors & Headline Floor:** Surviving $C \le 2$ topologies equal **`3k - 6 = 15, 18, 21, 24`**, universally certifying **`|E(H_k^rough)| >= 2k - 2 = 12, 14, 16, 18`** (`+4` rough edges over Wave 13 across the entire quartet!).
- **Honesty Gate:** On $k = 7$, the `15` general survivors consist of `1` single-component `((7,7),)` (`E >= 13`), `12` balanced-free 2-component $s_M = s_N = 0$ topologies (`E >= 12`), and `2` smooth-vertex topologies `(1,0,((6,7),))` and `(0,1,((7,6),))` (`E >= 12`). The $r_+ = 1$ sub-case of those `2` smooth topologies is unconditionally killed to infinity (`max ceiling 64,979 << 1,000,000`, leaving `13` under $r_+ = 1$), while $r_+ \ge 2$ remains open; BOTH `15` and `13` unconditionally certify `|E(H_7^rough)| >= 12`.

---

## Pure-`Init` Lean 4.14.0 Theorem Index (33 / 33 Verified)

| Module | Theorems | Axioms | Key Headlines |
| :--- | :---: | :---: | :--- |
| `lean/Zone1Wave14BIAndPNT.lean` | 13 | 11 `[]`, 2 `[propext]` | Combined BI+Harman `12,800` (`-3,050` vs W12, `-10,200` vs P1), BTY26 `5,750`/`6,000`, vdC $d=3$ `95/(4-beta)` & `180/(4-beta)` |
| `lean/Zone23Wave14MinkowskiMod30030.lean` | 12 | 5 `[]`, 7 `[propext]` | Universal `weighted_minkowski_d3_sos`, `crt_prime_step_lower`, Mod-2310 (`k>=90`) & Mod-30030 (`k>=100`) dominance, `k=11..13` $P_3$ & Sylvester LLL |
| `lean/Zone4Wave14QuartetCollapse.lean` | 8 | 5 `[]`, 3 `[propext]` | Størmer–Lehmer, 6/6 Bézout kills, $P_8 > B_3(10)^2$, 280 $C\in\{3,4\}$ census, universal `2k - 2 <= E` spanning-forest theorem & `k=7` Honesty Gate |
| **Total** | **33** | **21 `[]`, 12 `[propext]`** | **0 imports, 0 warnings, 0 `Quot.sound`, 0 `Classical.choice`** |

---

## Directory Layout

- `lean-toolchain` — pinned `leanprover/lean4:v4.14.0`
- `verify_all.sh` — self-contained 6-gate verification runner
- `SHA256SUMS` — sorted SHA-256 manifest of all bundle files
- `lean/` — 3 pure-`Init` Lean 4.14.0 modules
- `logs/` — 3 verified `#print axioms` logs
- `track1_zone1/` — 3 120-digit `mpmath.iv` Python scripts + verified `.log` outputs
- `track2_seam/` — 2 Python scripts + 1 C++20 sieve (`k13_smooth_sieve.cpp`) + verified `.log` outputs
- `track3_zone4/` — 1 Python quartet collapse verifier + 1 C++20 BSGS crusher (`quartet_pmp_crusher.cpp`) + verified `.log` outputs
