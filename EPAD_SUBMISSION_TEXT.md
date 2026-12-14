# Erdős Problem a Day — Submission Draft (`erdosproblemaday.com/submit`)

Use the fields below when submitting Release `v1.2` as a **verified partial result** on [erdosproblemaday.com/submit](https://erdosproblemaday.com/submit) (superseding `ep5sb4`).

## Problem Number
`677`

## Result Type
`Verified Partial Result (Self-Contained Zone 1 Exclusion Proof for ln k >= 30,000 + Zones 2-4 Bounds + 231-Theorem Pure-Init Lean 4.14.0 Library)`

## Author
`Ethan Cheung (@Ethan-prog-netizen)`

## Links
- **GitHub Repository / Release `v1.2`:** `https://github.com/Ethan-prog-netizen/erdos-677-phase-plane/releases/tag/v1.2`
- **Self-Contained Theorem 1 & Zones 2–3 Proof Monograph (new in `v1.2`):** `paper/Zone1_SelfContained_Exclusion_Proof.pdf` (`.tex` / `.md` + live checker `verify_zone1_selfcontained.py`)
- **Four-Zone Technical Summary:** `paper/erdos677_phase_plane_v1.pdf`

## Summary of Claimed Partial Results (100% Unconditional, Responds to `ep5sb4`)
This submission does **not** claim a full solution to Erdős Problem #677, and supersedes `ep5sb4` by supplying a **single complete, self-contained proof document** (`paper/Zone1_SelfContained_Exclusion_Proof.pdf`) together with formal definitions connecting $L_k(m) = L_k(n)$ to Zones 2 and 3 and an explicit separation of what Lean checks:

1. **Self-Contained Theorem 1 (`paper/Zone1_SelfContained_Exclusion_Proof.pdf`, Part I + `verify_zone1_selfcontained.py`):**
   - *Statement:* For every integer $k$ with $\ln k \ge 30{,}000$ and every $m \le k^{4 + 4\sqrt{6}/3}$, there is no $n \le m - k$ with $L_k(m) = L_k(n)$.
   - *Proof:* Complete, line-by-line first-principles derivation of the Fourier occupancy window ($P/N_0 \ge 0.999973$, $C_0/N_0 \le 0.639343$, zero triples, single exceptional line $uv \ge 15$, $C_{\max} \ge 4{,}477.9\text{ ppm}$), Kushnirevich 1st-derivative, Lemma A1 iterated Weyl differencing ($j \le 9$), Lemma A2 degree-$d$ Taylor + periodic tiling + Ford VMVT multiplicity, $1.001$-sliced Cauchy–Schwarz with trivial $h < d_0 k^{-0.02}$ short shifts, and $H_1 = \lfloor e^{64} \rfloor$ blocks—citing strictly CHJ (2026, Thm. 1.4), Dusart (2010, Thm. 5.2), and Ford (2002, Lemmas 2.1, 3.2, 3.3).
   - *Live 120-digit `mpmath.iv` audit (`verify_zone1_selfcontained.py`, `56.18s`):* All 11 continuous boxes covering $[30{,}000, 120{,}000]$ pass strictly ($\le 2{,}213.2\text{ ppm} < 4{,}477.9\text{ ppm}$), and the monotonic $R_0 = 8, c = 0.15$ Weyl tail certifies all $\ln k \ge 120{,}000$ ($\le 7.77\text{ ppm}$).
2. **Wave 14 Tighter Zone 1 Anchors (120-digit `mpmath.iv`):** Decoupled two-band Harman + Enlarged-Window Bombieri--Iwaniec (`12,800` at $\beta_{\mathrm{hi}}$) and BTY26 PNT (`5,750`/`6,000` at $\beta = 6.020$).
3. **Zones 2 and 3 — Formal Definitions & Self-Contained Proofs (`paper/Zone1_SelfContained_Exclusion_Proof.pdf`, Part II):** Formally defines $H_k^{\mathrm{full}}, H_k^{\mathrm{excess}}, H_k^{\mathrm{rough}}, B_{\mathrm{exact}}(k), D_k = M_k/k, \beta_{\mathrm{on}}(k), \beta_{\mathrm{irr}}(k)$ from $L_k(m) = L_k(n)$ and proves the `18/5` centered $P_3$ Sylvester cancellation, $\beta_{\mathrm{on}}(k) \le 4.65k + 23$ ($k \ge 53$), $r = 3$ overlap closure for $k \ge 12$ ($k = 11$ at $r = 4$), mod-30 (`25|E| >= 9k^2 - 10k + 46`) and zero-table mod-30030 (`273,347/715,715`) CRT floors, $d=2$ $\beta_{\mathrm{irr}}(k) < 1.15 k^2$, and weighted Minkowski $d \ge 3$ $\frac{1}{\sqrt{2}} k^{3/2}$.
4. **Pure-`Init` Lean 4.14.0 Library (231 theorems, 0 external axioms beyond `[propext]`) & Zone 4:** `Erdos677StatementBridge.lean` proves `blockLcm` equivalence and $k = 1, 2$ exclusions; the remaining 224 Lean theorems verify arithmetic inequalities, CRT bounds, weighted Minkowski SOS (`weighted_minkowski_d3_sos`), LLL determinants, and Galois/Rabin finite-field data. Lean does **not** prove the analytic Zone 1 bounds or collision exclusions beyond $k = 1, 2$; Zone 4 curve-to-orbit links use the PARI/GP scripts; and finite searches ($k = 7$ to $10^6$; $k = 11\text{–}14$ to $200{,}000$) are labeled explicitly as independent confirmations of Julsgaard (2026) and `3d69qb`.

## Reproduction Instructions
Clone Release `v1.2` in a clean directory with Lean `4.14.0`, Python 3 (`mpmath`), `g++`, and `gp` (PARI/GP), then run:
```bash
PYTHONDONTWRITEBYTECODE=1 ./verify_all.sh
```

## AI / Human Provenance Disclosure
Human-directed research program designed, audited, and maintained by Ethan Cheung (`@Ethan-prog-netizen`), using AI-assisted theorem proving, formalization, and computational scripting (Gemini + Antigravity). Every Lean proof, 120-digit `mpmath.iv` interval check (including `verify_zone1_selfcontained.py`), PARI/GP Frobenius orbit check, and C++20 run is independently executed from scratch by `./verify_all.sh`.
