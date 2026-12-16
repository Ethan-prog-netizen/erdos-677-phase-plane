# Self-Contained Zone 1 Exclusion Proof ($\ln k \ge 30{,}000$) & Zones 2–3 Formal Structural Reductions

Companion Markdown edition of `paper/Zone1_SelfContained_Exclusion_Proof.pdf` (`v1.4`), expanded with complete line-by-line Section 4–5 derivations of all five exponential-sum regimes and verified end-to-end in 120-digit `mpmath.iv` by `verify_zone1_selfcontained.py`.

---

## Part I — Theorem 1 (Self-Contained Zone 1 Exclusion)

**Theorem 1.** Let $L = \ln k$ and $\beta_{\mathrm{hi}} = 4 + \frac{4\sqrt{6}}{3} \approx 7.2659863 < 7.266$. For every $k$ with $L \ge 30{,}000$ and every $m \le k^{\beta_{\mathrm{hi}}}$, no $n \le m - k$ satisfies $L_k(m) = L_k(n)$.

**External Literature Used (Exactly Three Results):**
1. **Cully-Hugill & Johnston (2026), Thm. 1.4** (`arXiv:2402.04272v3`): prime in $(z_0^{90}, (z_0+1)^{90})$ for all $z_0 \ge 1$.
2. **Dusart (2010), Thm. 5.2 ($j=2, \eta_2=0.2$)** (`arXiv:1002.0442`): $|\vartheta(x) - x| \le 0.2 x / (\ln x)^2$ for $x \ge 3{,}594{,}641$.
3. **Ford (2002), Lemmas 2.1, 3.2, 3.3** (*Proc. LMS* 85, 565–633): re-derived from exact rational recurrences across 14 Pareto-DP checkpoints ($d \in \{6,7,8,9\}$) in 120-digit `mpmath.iv`.

**Self-Contained Parameters & Certified Constants ($L_0 = 30{,}000$):**
- $\gamma = 0.01095$, $\eta = 0.0053$, $H_0 = 2{,}000{,}000$, $\delta = 1/2000$, $\rho = 0.3455$, $u_0 = 0.02$ ($U = k^{0.02}$, $z = k^{0.3455}$), $J = (2k, 2.002k]$, $N_0 = 0.002k/L$.
- Small starts $m \le k^{1+\gamma}$ contradict CHJ Thm 1.4; remaining collisions satisfy $m > k^{1+\gamma}$, $\lambda < 2.8$, $d = m - n > k^{1+\eta}$, $A > 2 H_0 k^{1+\eta}$, and $H_0(A + B_0) \le k^{\beta_{\mathrm{hi}} + 0.001}$.
- Since $3\rho = 1.0365 > 1$, $\mathcal{R} = \{q \in J : p_{\min}(q) > z\}$ contains **zero triple products**; Dusart gives $P/N_0 \ge 0.999973$ and $C_0/N_0 \le 0.639343$.
- Fourier window $W(q) = f_0(A/q)f_0(B_0/q) + E(A/q) + E(B_0/q)$ has $\|W\|_1^{\mathrm{non}} \le 49.3470$ and single-exceptional-line ($u \ge 5, v \ge 3 \implies uv \ge 15$) constant $\mathrm{exc} \le 0.085193$, forcing contradiction whenever $|S|/N_0 < C_{\max} = 4{,}477.9\text{ ppm}$.
- Every regime has a full line-by-line proof in Sections 4–5 (stopped Buchstab lemma; Kushnirevich summation by parts; Lemma A1 Weyl differencing with $C_0 = 42.6175 < 42.62$; tightened Lemma A2 Ford periodic tiling with `1.005` wrap and `2.02 e^{-E_0}`; binary-tree rank decoupling $2r(d) < 2r(v)+1$; $1.001$-sliced Cauchy–Schwarz; Regime 1 $\le 282 L^{3.5} e^{-\eta L/2} < 750 L^{3.5} e^{-\eta L/2}$; Regime 4 spotlight with $\le 326L$ slices, $\le 0.50L$ levels, $\le 13.04 L^3 k^{-0.01} < 29$, $\tau_Y - a \in [0.079, 1.000]$, and $\le 0.2364 L^3 e^{w/2} < 0.5$; and $H_1 = \lfloor e^{64} \rfloor$ Regime 5 blocks with Cauchy–Schwarz-over-blocks diagonal):
  - Peak continuous box on $L \in [30{,}000, 120{,}000]$: **$\le 2{,}214.7\text{ ppm} < 4{,}477.9\text{ ppm}$** (all 11 boxes pass).
  - Monotonic Weyl $R_0 = 8, c = 0.15$ tail for **all $L \ge 120{,}000$**: derived tail **$\le 0.001294\text{ ppm}$** (legacy ungrouped $\le 7.77\text{ ppm} \ll 4{,}477.9\text{ ppm}$).

---

## Part II — Zones 2 & 3 Formal Definitions and Proofs

- **$H_k^{\mathrm{full}}$:** Bipartite graph on $\{1,\dots,k\} \sqcup \{1,\dots,k\}$ with edge $(i,j)$ iff $\gcd(n+i, m+j) > 1$.
- **$H_k^{\mathrm{excess}}$:** Spanning subgraph with edge $(i,j)$ iff $u_{ij} = g_{ij}/\gcd(g_{ij}, M_k) > 1$, satisfying $\prod_j u_{ij} = \frac{n+i}{\gcd(n+i, M_k)}$ and $\prod_i u_{ij} = \frac{m+j}{\gcd(m+j, M_k)}$.
- **$H_k^{\mathrm{rough}}$:** Spanning subgraph retaining only shared primes $p > k$.
- **$D_k = M_k / k$:** Collision ratio $R = b/a > 1$ satisfies $a, b \mid D_k$.
- **$\beta_{\mathrm{on}}(k)$ & $B_{\mathrm{exact}}(k)$:** Zone 2/3 onset exponent above which centered Sylvester bounds force $n_0 = 0, n_1 \le 2$ in $H_k^{\mathrm{excess}}$. Centered $P_3$ cancellation drops the Sylvester modulus constant from $8$ to $18/5 = 3.60$ ($\le 3.5204$), tightening $\beta_{\mathrm{on}}(k)$ on $[11, 52]$, establishing $\beta_{\mathrm{on}}(k) \le 4.65k + 23$ ($k \ge 53$), closing $r = 3$ zero-gap CRT overlap for all $k \ge 12$ ($k = 11$ at $r = 4$), and certifying $18k \le 8|E(H_k^{\mathrm{excess}})| + 6n_1 + (p_M + p_N)$.
- **Mod-30 & Zero-Table Mod-30030 Floors:** $25|E(H_k^{\mathrm{full}})| \ge 9k^2 - 10k + 46$ ($k \ge 11$), lifted by exact inclusion-exclusion $E_{pM} + E_{\mathrm{sub}} = E_M + n_1 n_2$ ($30 \to 210 \to 2310 \to 30030$, density $273{,}347/715{,}715 = 0.381922$) plus 3-line rough-degree $\ge 2$ handshaking $2|E_{>M}| \ge 2|R_2|$.
- **Irrationality Ceilings $\beta_{\mathrm{irr}}(k)$:** Coprime-span $B^2 < A B \le D_k$ yields $\beta_{\mathrm{irr}}(k) < 1.15 k^2$ ($d = 2$); weighted Minkowski $d \ge 3$ hexagon area + pure-`Nat` SOS $4XYZ \le W^2 T S$ certifies $\beta_{\mathrm{irr}}^{(d\ge 3)}(k) \le \frac{1}{\sqrt{2}} k^{3/2}$.

---

## Honesty Gate & Verification Boundary

- **Lean 4.14.0 (`231` pure-`Init` theorems):** Formalizes `blockLcm_eq_listLcm`, $k=1,2$ exclusions (`erdos677_k1`, `erdos677_k2`), arithmetic/algebraic bounds (`exact_integer_markov_general`, `crt_prime_step_lower`, `mod30_all_27000_triples_cert`, `weighted_minkowski_d3_sos`), and discrete witness/LLL/Galois-Rabin certificates. Analytic Zone 1 bounds and Zones 2–4 curve/collision exclusions above $k=1,2$ rest on the self-contained proofs above plus 120-digit `mpmath.iv`, C++20, and PARI/GP verifiers.
- **Overlapping finite search attribution:** Finite searches ($k=7$ to $n \le 10^6$; $k=11\text{–}14$ to $n \le 200{,}000$) independently confirm ranges previously closed by Julsgaard (2026) and `ep677`/`3d69qb`.


---


## Release `v1.4` Updates (Responding Directly to EPAD Review `q9mw3a`)
- **Fixed Lemma 4.1 & Lemma 4.2 typos:** Corrected the two Abel-summation typos in Lemma 4.1 (`e(F(v_K))`, `g(v_K-1)e(F(v_K)) - g(v_1)e(F(v_1))`) and replaced the `Lambda_min >= 1/4` overstatement in Lemma 4.2 with the exact 1-line trivial bound `|I'| <= 2|I'| sqrt(Lambda_min) <= 2|I'| Lambda_max / sqrt(Lambda_min)`.
- **Written Proof of the `m_step` Absorption Lemma (`Proposition 4.4`):** Explicitly quotes Ford (2002, Lemmas 2.1, 3.2, 3.3) and proves `m_step = max(m_large, P_0^(Delta_prev - Delta_next))` unconditionally for all `H >= 1`.
- **All 14 Ford (2002) Checkpoints & Recursion Schedules (`Table 2`):** Prints all 48 recursion steps `(r, j, omega)` across `d in {6,7,8,9}` and all 14 checkpoints with exact `(phi_1, ln P_0, ln m_large, ln m_small, Delta_ub, ln C_d)`.
- **Per-Box Chosen-Lemma Summary (`Table 3`):** Reports exact Weyl (`j=0..8`) vs. Ford sub-box counts and the bottleneck lemma + `(u, tau_Y)` cell for all 11 boxes on `[30,000, 120,000]`, noting explicitly that both `[80,000, 120,000]` (9,600/9,600 Weyl, 0 Ford) and the entire analytic tail `ln k >= 120,000` (§5.6) use **only Lemma A1 and zero Ford input**.
