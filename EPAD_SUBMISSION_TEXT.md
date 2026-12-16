# EPAD Submission Text — Erdős Problem #677 (Zone 1 & Phase Plane Release `v1.5`)

Use the fields below when submitting Release `v1.5` as a **verified partial result** on [erdosproblemaday.com/submit](https://erdosproblemaday.com/submit) (superseding `q9mw3a`, `fpeyu7`, and `ep5sb4`).

- **GitHub Repository / Release `v1.5`:** `https://github.com/Ethan-prog-netizen/erdos-677-phase-plane/releases/tag/v1.5`
- **Self-Contained Theorem 1 & Zones 2–3 Proof Monograph (`v1.5`):** `paper/Zone1_SelfContained_Exclusion_Proof.pdf` (`.tex` / `.md` + live 120-digit `mpmath.iv` checker `verify_zone1_selfcontained.py`)
- **Four-Zone Summary Paper (`v1.5`):** `paper/erdos677_phase_plane_v1.pdf`

### What `v1.5` Fixes (Responding Directly to `q9mw3a`)
1. **Lemma 4.1 & Lemma 4.2 Typos Fixed:**
   - Corrected the two Abel-summation typos in Lemma 4.1 (`lem:vdc1`): leftover term `e(F(v_K))`, boundary term `g(v_K-1)e(F(v_K)) - g(v_1)e(F(v_1))`, and variation `|g(v_K-1) - g(v_1)|`.
   - Replaced the harmless overstatement in the $\Lambda_{\min} \ge 1/4$ case of Lemma 4.2 (`lem:weylA1`) with the exact 1-line trivial bound $|\sum_{v\in I'} e(F(v))| \le |I'| \le 2|I'|\sqrt{\Lambda_{\min}} \le 2|I'|\Lambda_{\max}/\sqrt{\Lambda_{\min}} < 16(|I'|\Lambda_{\max}+1)/\sqrt{\Lambda_{\min}}$.
2. **Complete Written Proof of the $m_{\mathrm{step}}$ Absorption Lemma (`Proposition 4.4`):** Explicitly quotes Ford (2002, Lemmas 2.1, 3.2, 3.3) against our recursion parameters and proves $m_{\mathrm{step}} = \max(m_{\mathrm{large}}, P_0^{\Delta_{\mathrm{prev}} - \Delta_{\mathrm{next}}})$ unconditionally for all $H \ge 1$.
3. **All 14 Ford (2002) Checkpoints & Recursion Schedules Printed (`Table 2`):** Prints all 48 recursion steps $(r, j, \omega)$ across $d \in \{6, 7, 8, 9\}$ and all 14 checkpoints with exact $(\phi_1, \ln P_0, \ln m_{\mathrm{large}}, \ln m_{\mathrm{small}}, \Delta_{\mathrm{ub}}, \ln C_d)$.
4. **Per-Box Chosen-Lemma Summary (`Table 3`) & Zero-Ford Range:** Lists for every one of the 11 continuous $L$-boxes on $[30{,}000, 120{,}000]$ the certified $|S|/N_0$ ppm, exact Weyl ($j=0\dots 8$) vs. Ford sub-box counts (out of 9,600 high-frequency cells), and the exact bottleneck lemma and $(u, \tau_Y)$ cell. Explicitly notes that both $[80{,}000, 120{,}000]$ (`9,600/9,600` Weyl, `0` Ford) and the entire analytic tail $\ln k \ge 120{,}000$ (§5.6, $\le 0.0012943\text{ ppm}$) use **only Lemma A1 and zero Ford input**.

### Replay Command
Clone Release `v1.5` in a clean directory with Lean `4.14.0`, Python 3 (`mpmath`), `g++`, and `gp` (PARI/GP), then run:
```bash
PYTHONDONTWRITEBYTECODE=1 ./verify_all.sh && sha256sum -c --strict SHA256SUMS
```
All 7/7 gates pass (including 231/231 pure-`Init` Lean 4.14.0 theorems, 120-digit `verify_zone1_selfcontained.py`, PARI/GP Frobenius orbit verifiers, C++20 finite confirmations, hygiene gate, and 16/16 `SHA256SUMS`).
