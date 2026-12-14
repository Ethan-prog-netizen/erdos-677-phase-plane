# Erdős Problem #677 — Antigravity Wave 11 (100% Unconditional)

**Author:** Ethan Cheung (`@Ethan-prog-netizen`)  
**Toolchain:** `leanprover/lean4:v4.14.0` (pure `Init`-only: `0` imports, `0` warnings under `-DwarningAsError=true`, `0` `sorry`, `0` custom `axiom`, `0` `native_decide`, `0` `Classical.choice`, `0` `Quot.sound`)  
**Policy:** 100% unconditional mathematics only; strictly relative paths throughout.

---

## Quick Start (Standalone Verification)

Unpack in any clean directory (e.g. `/tmp/wave11_verify`) and run:

```bash
./verify_all.sh
```

The 8-gate verification script checks `SHA256SUMS`, enforces the path/quarantine audit, checks `lean-toolchain`, compiles and `#print axioms`-verifies all `43/43` theorems across the three pure `Init`-only Lean `4.14.0` modules (`Zone2OverlapBridge.lean`, `Zone3EdgeFloor.lean`, `Zone4K10AndK9Mod2.lean`), and re-runs all four Python / 120-digit `mpmath.iv` / live PARI/GP audit scripts end-to-end.

---

## Summary of Unconditional Results

### Track 1 — Zone 2: Tightening $\beta_{\mathrm{on}}(k)$ & $r$-Witness Overlap Bridge (`track1_zone2/`)
- **Files:** `track1_zone2/zone2_overlap_tightening.py`, `track1_zone2/zone2_overlap_tightening.log`, `track1_zone2/Zone2OverlapBridge.lean` (`18/18` theorems: `[] = 7`, `[propext] = 11`).
- **Analytic tightening (120-digit `mpmath.iv`):** Replacing Stirling/coarse bounds with the exact $k$-bounded smooth-part budget $B_{\mathrm{exact}}(k) \le (k-1)! M_k$, centered $P_3$ Sylvester modulus ($< 8 Q_0^2 k^2$, empirical max `2.1989`), and centered remainder ($< 8 Q_0^2 k^3 / n$, empirical max `0.5814`) strictly lowers $\beta_{\mathrm{on}}(k)$ below V14's `5k + 40` for **every** $k \in [11, 52]$ (`85..271` vs. `95..300`) and proves `beta_on_V17(k) = 4.80k + 26 < 5k + 40` for **all** $k \ge 53$.
- **Cumulative Zone 2 width reduction on $[11, 52]$:** `7989.83 -> 7042.83` (**`-947.00`**, **`-11.85%`**).
- **Sharper kernel-checked $r$-transition cutoffs:**
  - $k = 11$: drops from $r = 6$ ($N_w = 51$) to **$r = 5$** ($N_w = 49$, `11^85 < P_49`),
  - $r = 4$: drops from $k_0 = 14$ to **$k_0 = 12$** (`12^86 < P_50`, `13^92 < P_55`),
  - $r = 3$: drops from $k_0 = 25$ to **$k_0 = 18$** (`-7` integers, `18^111 < P_67`).

### Track 2 — Zone 3: Universal Edge Floor Upgrade (`track2_zone3/`)
- **Files:** `track2_zone3/zone3_edge_floor_audit.py`, `track2_zone3/zone3_edge_floor_audit.log`, `track2_zone3/Zone3EdgeFloor.lean` (`11/11` theorems: `[] = 5`, `[propext] = 6`).
- **Total collision graph $H_k^{\mathrm{full}}$ ($\gcd(n+i, m+j) > 1$):** Exact per-$k$ mod-6 + disjoint excess (`40..919`) and mod-210 + disjoint excess (`40..1002`, `3.64k..19.27k`) lower bounds across all $k \in [11, 52]$, plus a universal symbolic mod-6 proof over all `216` residue triples establishing:
  $$3\,|E(H_k^{\mathrm{full}})| \ge k^2 - 2k + 18 \quad\text{and}\quad |E(H_k^{\mathrm{full}})| \ge 3k + 6 \quad (\ge 3k + 10 \text{ for } k \ge 12;\; 40 = 3\cdot 11 + 7 \text{ at } k = 11)$$
  for **all** $k \ge 11$ already at $\beta > \beta_{\mathrm{on}}(k)$.
- **Excess-only graph $H_k^{\mathrm{excess}}$ ($u_{ij} > 1$) & Honesty Gate:** Above $\beta > 2k^2$ (exact $\beta_{\mathrm{irr}} \le 1.501\,k^2 < 2k^2$, retiring Wave 3's `H_250(12)` cut-equality witness), cut-equality irrationality upgrades the global balance inequality from `5k <= 2E + 2h_1 + h_2 + 1` to `5k <= 2E + 2h_1 + h_2` ($m_2 \le 1$) and `5k + 1 <= 2E + 2h_1 + h_2` ($m_2 = 0$). However, an explicit balanced multiplicative realization `H_{2.50k+1}(14)` (`36` edges, girth `6`, `0` $K_2$ in $V_2$, spread `1.706x`) certifies that `2.50` remains the exact asymptotic slope limit of cut-collapse on $H_k^{\mathrm{excess}}$ below $\beta = 2k^4$.

### Track 3 — Zone 4: $k = 10$ Square-Class Closure (`103/103` Quartet) & Complete `66/66` Mod-2 Galois Irreducibility (`track3_zone4/`)
- **Files:** `track3_zone4/k10_square_class_audit.py`, `track3_zone4/k10_square_class_audit.log`, `track3_zone4/k9_mod2_galois_audit.py`, `track3_zone4/k9_mod2_galois_audit.log`, `track3_zone4/Zone4K10AndK9Mod2.lean` (`14/14` theorems: `[] = 7`, `[propext] = 7`).
- **Part 3A ($k = 10$ even-rough-exponent square-class stratum):** Exact CRT sieve mod `(2^4, 3^2, 5^2, 7) = 25,200` leaves `5 / 25,200` classes and `17` locally admissible 10-tuple signatures (`17/17` survive mod `{11, 13, 17, 19}`). Every single one (`17/17 = 100.00%`) closes via `y^2 - x^2 = 3`, forcing the singleton solution set `{0}` in $\mathbb{N}$ (independently brute-force checked on $m \in [0, 100{,}000]$) and closing `670/670` compatible `(c, d)` pairs across all `37/37` reduced ratios ($A, B \mid 252$). Combined with Waves 7, 9, and 10, this closes the complete Zone 4 quartet $k \in \{7, 8, 9, 10\}$: **`103/103` reduced ratios (`22 + 13 + 31 + 37`), `74` signatures, `2,156` pairs**.
  - **Honest scope note:** This closure applies strictly to the *even-rough-exponent square-class stratum* ($p > 10 \implies 2 \mid v_p(m+i)$). General unrestricted $k \in \{7, 8, 9, 10\}$ remains open on Zone 4.
- **Part 3B & 3C (`31/31` $k = 9$ and `66/66` $k \in \{7, 8, 9\}$ $\mathbb{F}_2[G_{\mathbb{Q}}]$-irreducibility):** Live PARI/GP verification of `42` genus-12 $k = 9$ Frobenius orbits ($p \in [11, 67]$, smooth reduction, `#Q_R^{(9)}(F_p) == p + 1 + c_1`, Weil RH `< 1e-12`, `factormod(L_p, 2)`) proves all **`31/31` (`100.00%`)** $k = 9$ quotient curves have $\mathbb{F}_2[G_{\mathbb{Q}}]$-irreducible 2-torsion (`common_dims = {0, 24}`, `0` live $\chi_D$ candidates, with `(8, 1)` closed by `(17, 2)` `[2, 2, 20]` + `(67, 8)` `[12, 12]`). Using a pure structural `List Bool` `GF(2)[T]` **Rabin irreducibility tester** in `Zone4K10AndK9Mod2.lean`, `50` minimal certifying orbits (`17` for $k = 7$, `12` for $k = 8$, `21` for $k = 9$) kernel-certify all **`66/66` (`100.00%`)** curves across $k \in \{7, 8, 9\}$, unconditionally ruling out nonzero $K$-rational 2-torsion for all $[K : \mathbb{Q}] \le 11$ ($k = 7$), $\le 5$ ($k = 8$), and $\le 23$ ($k = 9$).

---

## Bundle Layout

```
lean-toolchain
README.md
SHA256SUMS
verify_all.sh
logs/
  Zone2OverlapBridge.axioms.log
  Zone3EdgeFloor.axioms.log
  Zone4K10AndK9Mod2.axioms.log
track1_zone2/
  zone2_overlap_tightening.py
  zone2_overlap_tightening.log
  Zone2OverlapBridge.lean
track2_zone3/
  zone3_edge_floor_audit.py
  zone3_edge_floor_audit.log
  Zone3EdgeFloor.lean
track3_zone4/
  k10_square_class_audit.py
  k10_square_class_audit.log
  k9_mod2_galois_audit.py
  k9_mod2_galois_audit.log
  Zone4K10AndK9Mod2.lean
```
