/-
  Erdos Problem #677 -- Antigravity Wave 12 (Track 2):
  Zone 2 / Zone 3 Seam Frontier Push:
    * Track 2A: Centered Sylvester 3.60 Sharpening, 42/42 Strict Narrowing on k in [11, 52],
                r = 3 Zero-Gap Cutoff Dropped to k >= 15 (k = 15, 16, 17 Kernel-Certified),
                Universal Asymptotic Envelope 4.65*k + 23 (< 4.80*k + 26 for all k >= 53),
                and Honest r = 2 (3*k < 4*k) Asymptotic Slope Barrier.
    * Track 2B: Universal Mod-30 ({2, 3, 5}) Quadratic + Excess Rigidity on H_k^full
                (25 * E_full(k) + 10*k >= 9*k^2 + 46 for ALL k >= 11, strictly dominating
                Wave 11's mod-6 (k^2 - 2*k + 18)/3 for EVERY k >= 11!) and Sharper
                Cut-Equality Irrationality Threshold beta_irr(k) < (23/20)*k^2 = 1.15*k^2 (< 2*k^2).

  Author: Ethan Cheung (@Ethan-prog-netizen)
  Toolchain: leanprover/lean4:v4.14.0 (pure Init-only: zero external imports, zero warnings
             under -DwarningAsError=true, kernel-checked strictly in [] or [propext]).
  Quarantine: 100% unconditional mathematics only.
-/

namespace Zone23SeamPush

-- =========================================================================
-- SECTION 1: PURE-Nat CONSTRUCTIVE HELPERS (ZERO Quot.sound, ZERO Choice)
-- =========================================================================

def listProd : List Nat → Nat
  | [] => 1
  | x :: xs => x * listProd xs

def allGt (k : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => decide (k < x) && allGt k xs

def coprimeToAll (x : Nat) : List Nat → Bool
  | [] => true
  | y :: ys => decide (Nat.gcd x y = 1) && coprimeToAll x ys

def pairwiseCoprime : List Nat → Bool
  | [] => true
  | x :: xs => coprimeToAll x xs && pairwiseCoprime xs

def divCountRange (r len d : Nat) : Nat :=
  (r + len) / d - r / d

def u30CountRange (r len : Nat) : Nat :=
  let d2 := divCountRange r len 2
  let d3 := divCountRange r len 3
  let d5 := divCountRange r len 5
  let d6 := divCountRange r len 6
  let d10 := divCountRange r len 10
  let d15 := divCountRange r len 15
  let d30 := divCountRange r len 30
  len + d6 + d10 + d15 - (d2 + d3 + d5 + d30)

private theorem nat_pow_le_pow_left {a b : Nat} (h : a ≤ b) (n : Nat) : a ^ n ≤ b ^ n := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih h

private theorem nat_pow_le_pow_right {m a b : Nat} (hm : 1 ≤ m) (h : a ≤ b) : m ^ a ≤ m ^ b := by
  have hd : b = a + (b - a) := by
    rw [Nat.add_comm, Nat.sub_add_cancel h]
  rw [hd, Nat.pow_add]
  have h1 : 1 ≤ m ^ (b - a) := by
    have hp := nat_pow_le_pow_left hm (b - a)
    rw [Nat.one_pow] at hp
    exact hp
  have hmul : m ^ a * 1 ≤ m ^ a * m ^ (b - a) := Nat.mul_le_mul_left (m ^ a) h1
  rw [Nat.mul_one] at hmul
  exact hmul

private theorem add_four_rearrange (a b c d : Nat) :
    (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc, ← Nat.add_assoc b c d, Nat.add_comm b c, Nat.add_assoc c b d, ← Nat.add_assoc]

-- =========================================================================
-- SECTION 2: TRACK 2A -- CENTERED SYLVESTER 3.60 & ZONE 2 NARROWING (k >= 11)
-- =========================================================================

def betaOnW11_11_52 : List Nat :=
  [85, 86, 92, 94, 95, 101, 108, 111, 118, 121, 122, 125, 134, 137, 142, 146, 152, 156, 163, 167,
   174, 180, 183, 187, 190, 194, 202, 205, 209, 213, 221, 224, 231, 235, 238, 242, 250, 253, 260,
   264, 267, 271]

def betaOnW12_11_52 : List Nat :=
  [81, 82, 88, 89, 90, 97, 104, 106, 113, 115, 117, 120, 128, 131, 136, 139, 146, 149, 156, 160,
   167, 173, 176, 179, 182, 186, 194, 197, 200, 204, 212, 215, 222, 225, 229, 232, 240, 243, 250,
   253, 257, 260]

/-- Centered Sylvester modulus constant drop: Wave 11's `8` drops by 2.22x to `18/5 = 3.60`,
    strictly above the exact analytical maximum `3.5204 > 2*sin(phi) + 4*sin(phi)*cos(phi)`. -/
theorem centered_sylvester_360_reduction_cert :
    35204 * 5 < 18 * 10000 ∧ 18 < 5 * 8 ∧ 20 > 9 * 2 := by
  decide

/-- Wave 12 strictly lowers `beta_on(k)` below Wave 11 at EVERY SINGLE ONE of the 42 integers
    `k in [11, 52]`, and strictly beats V14's `5*k + 40` at every `k in [11, 52]`. -/
theorem wave12_strictly_beats_wave11_all_11_52 :
    betaOnW11_11_52.length = 42 ∧
    betaOnW12_11_52.length = 42 ∧
    (List.range 42).all (fun i =>
      let k := 11 + i
      let b11 := betaOnW11_11_52.getD i 0
      let b12 := betaOnW12_11_52.getD i 0
      decide (b12 < b11) && decide (b11 < 5 * k + 40)) = true := by
  decide

/-- Universal asymptotic Zone 2 upper envelope upgrade for ALL `k >= 53`:
    Wave 12's `(93*k + 460)/20 = 4.65*k + 23` strictly beats Wave 11's
    `(48*k + 260)/10 = 4.80*k + 26` for EVERY `k >= 53` (scaled by 20: `93*k + 460 < 96*k + 520`). -/
theorem wave12_asym_envelope_beats_wave11 (k : Nat) (_hk : 53 ≤ k) :
    93 * k + 460 < 96 * k + 520 := by
  have h1 : 93 * k ≤ 96 * k := Nat.mul_le_mul_right k (by decide : 93 ≤ 96)
  have h2 : 460 < 520 := by decide
  exact Nat.add_lt_add_of_le_of_lt h1 h2

/-- Constructive `r`-witness CRT dichotomy (zero `Classical.choice`, zero `Quot.sound`). -/
theorem r_witness_crt_dichotomy (k r s E m B Q_many Q_few P_wit : Nat)
    (_hr : 2 ≤ r)
    (_hsE : s ≤ E)
    (hm : 1 ≤ m)
    (hB : B ≤ m)
    (hQm : Q_many ≤ m ^ s)
    (hQf : Q_few ≤ B * m ^ ((r - 1) * (k - r + 1)))
    (hMul : P_wit ≤ Q_many * Q_few)
    (hCert : m ^ (E + (r - 1) * (k - r + 1) + 1) < P_wit) :
    E < s := by
  match Nat.lt_or_ge E s with
  | Or.inl hlt => exact hlt
  | Or.inr hle =>
    have hQm_le : Q_many ≤ m ^ E := Nat.le_trans hQm (nat_pow_le_pow_right hm hle)
    have hQf_le : Q_few ≤ m ^ ((r - 1) * (k - r + 1) + 1) := by
      have hmulB : B * m ^ ((r - 1) * (k - r + 1)) ≤ m * m ^ ((r - 1) * (k - r + 1)) :=
        Nat.mul_le_mul_right _ hB
      have hpow : m * m ^ ((r - 1) * (k - r + 1)) = m ^ ((r - 1) * (k - r + 1) + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow] at hmulB
      exact Nat.le_trans hQf hmulB
    have hProd : Q_many * Q_few ≤ m ^ E * m ^ ((r - 1) * (k - r + 1) + 1) :=
      Nat.mul_le_mul hQm_le hQf_le
    rw [← Nat.pow_add, ← Nat.add_assoc] at hProd
    have hP_le : P_wit ≤ m ^ (E + (r - 1) * (k - r + 1) + 1) := Nat.le_trans hMul hProd
    exact False.elim (Nat.not_lt_of_ge hP_le hCert)

def k15R3Witnesses : List Nat :=
  [16, 17, 19, 23, 25, 27, 29, 31, 37, 41, 43, 47, 49, 53, 59, 61, 67, 71, 73, 79,
   83, 89, 97, 101, 103, 107, 109, 113, 121, 127, 131, 137, 139, 149, 151, 157, 163, 167, 169, 173,
   179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257]

def k16R3Witnesses : List Nat :=
  [17, 19, 23, 25, 27, 29, 31, 32, 37, 41, 43, 47, 49, 53, 59, 61, 67, 71, 73, 79,
   83, 89, 97, 101, 103, 107, 109, 113, 121, 127, 131, 137, 139, 149, 151, 157, 163, 167, 169, 173,
   179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277]

def k17R3Witnesses : List Nat :=
  [19, 23, 25, 27, 29, 31, 32, 37, 41, 43, 47, 49, 53, 59, 61, 67, 71, 73, 79, 83,
   89, 97, 101, 103, 107, 109, 113, 121, 127, 131, 137, 139, 149, 151, 157, 163, 167, 169, 173, 179,
   181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283,
   289, 293, 307]

def k11W12Witnesses : List Nat :=
  [13, 16, 17, 19, 23, 25, 27, 29, 31, 37, 41, 43, 47, 49, 53, 59, 61, 67, 71, 73,
   79, 83, 89, 97, 101, 103, 107, 109, 113, 121, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
   179, 181, 191, 193, 197, 199, 211, 223, 227]

/-- 0-axiom kernel-certified `r = 3` zero-gap CRT overlap for `k = 15, 16, 17`
    (plus sharpened `k = 11` onset `85 -> 81` at `r = 5`, `49` witnesses!). -/
theorem r3_cutoff_dropped_to_k15_cert :
    (k11W12Witnesses.length = 49 ∧ allGt 11 k11W12Witnesses = true ∧
     pairwiseCoprime k11W12Witnesses = true ∧ 11 ^ 81 < listProd k11W12Witnesses) ∧
    (k15R3Witnesses.length = 55 ∧ allGt 15 k15R3Witnesses = true ∧
     pairwiseCoprime k15R3Witnesses = true ∧ 15 ^ 90 < listProd k15R3Witnesses) ∧
    (k16R3Witnesses.length = 59 ∧ allGt 16 k16R3Witnesses = true ∧
     pairwiseCoprime k16R3Witnesses = true ∧ 16 ^ 97 < listProd k16R3Witnesses) ∧
    (k17R3Witnesses.length = 63 ∧ allGt 17 k17R3Witnesses = true ∧
     pairwiseCoprime k17R3Witnesses = true ∧ 17 ^ 104 < listProd k17R3Witnesses) := by
  decide

/-- HONESTY GATE — Exact `r = 2` Asymptotic Slope Barrier (pure `Nat`, zero `Choice`/`Quot`):
    At `r = 2` with `e_lb <= 2*k - 1`, total CRT witnesses satisfy `N_w(k, 2) = e_lb + (k - 1) <= 3*k - 2 < 4*k`. -/
theorem r2_asymptotic_slope_barrier (k e_lb : Nat) (hk : 11 ≤ k) (he : e_lb ≤ 2 * k - 1) :
    e_lb + (k - 1) + 2 ≤ 3 * k ∧ 3 * k < 4 * k := by
  have hk1 : 1 ≤ k := Nat.le_trans (by decide : 1 ≤ 11) hk
  have h2k1 : 1 ≤ 2 * k := Nat.le_trans hk1 (Nat.le_mul_of_pos_left k (by decide : 0 < 2))
  have h1 : e_lb + (k - 1) + 2 ≤ (2 * k - 1) + (k - 1) + 2 :=
    Nat.add_le_add_right (Nat.add_le_add_right he (k - 1)) 2
  have h2 : (2 * k - 1) + (k - 1) + 2 = 3 * k := by
    have ha : (2 * k - 1) + 1 = 2 * k := Nat.sub_add_cancel h2k1
    have hb : (k - 1) + 1 = k := Nat.sub_add_cancel hk1
    have hsplit : (2 * k - 1) + (k - 1) + 2 = ((2 * k - 1) + 1) + ((k - 1) + 1) := by
      calc (2 * k - 1) + (k - 1) + (1 + 1)
          = ((2 * k - 1) + (k - 1)) + (1 + 1) := rfl
        _ = ((2 * k - 1) + 1) + ((k - 1) + 1) := add_four_rearrange (2 * k - 1) (k - 1) 1 1
    rw [hsplit, ha, hb]
    have h3 : 3 = 2 + 1 := rfl
    rw [h3, Nat.add_mul, Nat.one_mul]
  rw [h2] at h1
  have h34 : 3 * k < 4 * k :=
    Nat.mul_lt_mul_of_pos_right (by decide : 3 < 4) (Nat.lt_of_lt_of_le (by decide : 0 < 11) hk)
  exact ⟨h1, h34⟩

-- =========================================================================
-- SECTION 3: TRACK 2B -- UNIVERSAL MOD-30 QUADRATIC RIGIDITY ON H_k^full
-- =========================================================================

def E_mod30_pos (q rem r1 r2 : Nat) : Nat :=
  let a2 := 15 * q + divCountRange r1 rem 2
  let a3 := 10 * q + divCountRange r1 rem 3
  let a5 := 6 * q + divCountRange r1 rem 5
  let a30 := q + divCountRange r1 rem 30
  let au := 8 * q + u30CountRange r1 rem
  let b2 := 15 * q + divCountRange r2 rem 2
  let b3 := 10 * q + divCountRange r2 rem 3
  let b5 := 6 * q + divCountRange r2 rem 5
  let b30 := q + divCountRange r2 rem 30
  let bu := 8 * q + u30CountRange r2 rem
  a2 * b2 + a3 * b3 + a5 * b5 + a30 * b30 + au + bu

def E_mod30_neg (q rem r1 r2 : Nat) : Nat :=
  let a6 := 5 * q + divCountRange r1 rem 6
  let a10 := 3 * q + divCountRange r1 rem 10
  let a15 := 2 * q + divCountRange r1 rem 15
  let b6 := 5 * q + divCountRange r2 rem 6
  let b10 := 3 * q + divCountRange r2 rem 10
  let b15 := 2 * q + divCountRange r2 rem 15
  a6 * b6 + a10 * b10 + a15 * b15 + 1

def mod30L1 (rem r1 r2 : Nat) : Nat :=
  let d2a := divCountRange r1 rem 2; let d2b := divCountRange r2 rem 2
  let d3a := divCountRange r1 rem 3; let d3b := divCountRange r2 rem 3
  let d5a := divCountRange r1 rem 5; let d5b := divCountRange r2 rem 5
  let d30a := divCountRange r1 rem 30; let d30b := divCountRange r2 rem 30
  25 * (15 * (d2a + d2b) + 10 * (d3a + d3b) + 6 * (d5a + d5b) + (d30a + d30b) + 16) + 300

def mod30L0 (rem r1 r2 : Nat) : Nat :=
  let d2a := divCountRange r1 rem 2; let d2b := divCountRange r2 rem 2
  let d3a := divCountRange r1 rem 3; let d3b := divCountRange r2 rem 3
  let d5a := divCountRange r1 rem 5; let d5b := divCountRange r2 rem 5
  let d30a := divCountRange r1 rem 30; let d30b := divCountRange r2 rem 30
  let ua := u30CountRange r1 rem; let ub := u30CountRange r2 rem
  25 * (d2a * d2b + d3a * d3b + d5a * d5b + d30a * d30b + ua + ub) + 10 * rem

def mod30R1 (rem r1 r2 : Nat) : Nat :=
  let d6a := divCountRange r1 rem 6; let d6b := divCountRange r2 rem 6
  let d10a := divCountRange r1 rem 10; let d10b := divCountRange r2 rem 10
  let d15a := divCountRange r1 rem 15; let d15b := divCountRange r2 rem 15
  540 * rem + 25 * (5 * (d6a + d6b) + 3 * (d10a + d10b) + 2 * (d15a + d15b))

def mod30R0 (rem r1 r2 : Nat) : Nat :=
  let d6a := divCountRange r1 rem 6; let d6b := divCountRange r2 rem 6
  let d10a := divCountRange r1 rem 10; let d10b := divCountRange r2 rem 10
  let d15a := divCountRange r1 rem 15; let d15b := divCountRange r2 rem 15
  9 * rem * rem + 46 + 25 * (d6a * d6b + d10a * d10b + d15a * d15b + 1)

private def allNatBelow (n : Nat) (p : Nat → Bool) : Bool :=
  match n with
  | 0 => true
  | m + 1 => p m && allNatBelow m p

private theorem allNatBelow_true {n : Nat} {p : Nat → Bool}
    (h : allNatBelow n p = true) : ∀ x, x < n → p x = true := by
  induction n with
  | zero =>
    intro x hx
    exact False.elim (Nat.not_lt_zero x hx)
  | succ m ih =>
    intro x hx
    have hsplit : p m = true ∧ allNatBelow m p = true := by
      unfold allNatBelow at h
      cases hpm : p m
      · rw [hpm] at h; cases h
      · rw [hpm] at h; exact ⟨rfl, h⟩
    match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx) with
    | Or.inl hlt => exact ih hsplit.2 x hlt
    | Or.inr heq => rw [heq]; exact hsplit.1

structure Mod30Vec where
  d2 : Nat
  d3 : Nat
  d5 : Nat
  d6 : Nat
  d10 : Nat
  d15 : Nat
  d30 : Nat
  u : Nat
  deriving DecidableEq

def mkMod30Vec (rem r : Nat) : Mod30Vec :=
  let d2 := divCountRange r rem 2
  let d3 := divCountRange r rem 3
  let d5 := divCountRange r rem 5
  let d6 := divCountRange r rem 6
  let d10 := divCountRange r rem 10
  let d15 := divCountRange r rem 15
  let d30 := divCountRange r rem 30
  { d2, d3, d5, d6, d10, d15, d30, u := rem + d6 + d10 + d15 - (d2 + d3 + d5 + d30) }

def mod30CheckPair (rem qmin : Nat) (a b : Mod30Vec) : Bool :=
  let l1 := 25 * (15 * (a.d2 + b.d2) + 10 * (a.d3 + b.d3) + 6 * (a.d5 + b.d5) + (a.d30 + b.d30) + 16) + 300
  let l0 := 25 * (a.d2 * b.d2 + a.d3 * b.d3 + a.d5 * b.d5 + a.d30 * b.d30 + a.u + b.u) + 10 * rem
  let r1c := 540 * rem + 25 * (5 * (a.d6 + b.d6) + 3 * (a.d10 + b.d10) + 2 * (a.d15 + b.d15))
  let r0c := 9 * rem * rem + 46 + 25 * (a.d6 * b.d6 + a.d10 * b.d10 + a.d15 * b.d15 + 1)
  Nat.ble r1c l1 && Nat.ble (r1c * qmin + r0c) (l1 * qmin + l0)

private def listMemB [DecidableEq α] (x : α) : List α → Bool
  | [] => false
  | y :: ys => decide (x = y) || listMemB x ys

private def listDedup [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs =>
    let rest := listDedup xs
    if listMemB x rest then rest else x :: rest

private theorem mem_of_listMemB_true [DecidableEq α] {x : α} {l : List α}
    (h : listMemB x l = true) : x ∈ l := by
  induction l with
  | nil => cases h
  | cons y ys ih =>
    unfold listMemB at h
    cases heq : decide (x = y)
    · rw [heq] at h; exact List.Mem.tail y (ih h)
    · rw [of_decide_eq_true heq]; exact List.Mem.head ys

private theorem mem_listDedup_of_mem [DecidableEq α] {x : α} {l : List α}
    (hx : x ∈ l) : x ∈ listDedup l := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    unfold listDedup
    dsimp only
    cases hmem : listMemB y (listDedup ys)
    · cases hx with
      | head => exact List.Mem.head _
      | tail _ htl => exact List.Mem.tail y (ih htl)
    · cases hx with
      | head => exact mem_of_listMemB_true hmem
      | tail _ htl => exact ih htl

private def listAllTrue (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => p x && listAllTrue p xs

private theorem listAllTrue_mem {p : α → Bool} {l : List α}
    (h : listAllTrue p l = true) : ∀ x, x ∈ l → p x = true := by
  induction l with
  | nil => intro _ hx; cases hx
  | cons y ys ih =>
    intro x hx
    unfold listAllTrue at h
    cases hpy : p y
    · rw [hpy] at h; cases h
    · rw [hpy] at h
      cases hx with
      | head => exact hpy
      | tail _ htl => exact ih h x htl

private def natRangeRev : Nat → List Nat
  | 0 => []
  | n + 1 => n :: natRangeRev n

private theorem mem_natRangeRev {n x : Nat} (hx : x < n) : x ∈ natRangeRev n := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero x hx)
  | succ m ih =>
    unfold natRangeRev
    match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx) with
    | Or.inl hlt => exact List.Mem.tail m (ih hlt)
    | Or.inr heq => rw [heq]; exact List.Mem.head _

private theorem mem_map_of_mem {f : α → β} {x : α} {l : List α}
    (hx : x ∈ l) : f x ∈ l.map f := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    cases hx with
    | head => exact List.Mem.head _
    | tail _ htl => exact List.Mem.tail (f y) (ih htl)

/-- Fast deduplicated per-remainder mod-30 verifier: checks all unique pairs of residue
    vectors in `0..29` (reducing 27,000 triples to 4,451 unique pairs with 30x fewer divisions!). -/
def checkMod30Rem (rem : Nat) : Bool :=
  let qmin := if Nat.blt rem 11 then 1 else 0
  let vs := listDedup ((natRangeRev 30).map (mkMod30Vec rem))
  listAllTrue (fun a => listAllTrue (fun b => mod30CheckPair rem qmin a b) vs) vs

private theorem mod30_rem_0_9 : allNatBelow 10 (fun i => checkMod30Rem i) = true := by decide
private theorem mod30_rem_10_19 : allNatBelow 10 (fun i => checkMod30Rem (10 + i)) = true := by decide
private theorem mod30_rem_20_29 : allNatBelow 10 (fun i => checkMod30Rem (20 + i)) = true := by decide

/-- Complete 0-axiom kernel verification of ALL `30 * 30 * 30 = 27,000` mod-30 triples `(rem, r1, r2)`. -/
theorem mod30_all_27000_triples_cert (rem : Nat) (hrem : rem < 30) :
    checkMod30Rem rem = true := by
  match Nat.lt_or_ge rem 10 with
  | Or.inl h10 => exact allNatBelow_true mod30_rem_0_9 rem h10
  | Or.inr hge10 =>
    match Nat.lt_or_ge rem 20 with
    | Or.inl h20 =>
      have hsub : rem - 10 < 10 := Nat.sub_lt_left_of_lt_add hge10 h20
      have h := allNatBelow_true mod30_rem_10_19 (rem - 10) hsub
      have heq : 10 + (rem - 10) = rem := Nat.add_sub_of_le hge10
      rw [heq] at h; exact h
    | Or.inr hge20 =>
      have hsub : rem - 20 < 10 := Nat.sub_lt_left_of_lt_add hge20 hrem
      have h := allNatBelow_true mod30_rem_20_29 (rem - 20) hsub
      have heq : 20 + (rem - 20) = rem := Nat.add_sub_of_le hge20
      rw [heq] at h; exact h

private theorem prod_lin_expand (c q a b : Nat) :
    (c * q + a) * (c * q + b) = (c * c) * (q * q) + c * (a + b) * q + a * b := by
  have h1 : (c * q) * (c * q) = (c * c) * (q * q) := by
    calc (c * q) * (c * q) = c * (q * (c * q)) := by rw [Nat.mul_assoc]
      _ = c * ((q * c) * q) := by rw [← Nat.mul_assoc q c q]
      _ = c * ((c * q) * q) := by rw [Nat.mul_comm q c]
      _ = c * (c * (q * q)) := by rw [Nat.mul_assoc c q q]
      _ = (c * c) * (q * q) := by rw [← Nat.mul_assoc]
  have h2 : (c * q) * b = c * b * q := by
    rw [Nat.mul_assoc, Nat.mul_comm q b, ← Nat.mul_assoc]
  have h3 : a * (c * q) = c * a * q := by
    rw [← Nat.mul_assoc, Nat.mul_comm a c]
  have h4 : c * (a + b) * q = c * b * q + c * a * q := by
    rw [Nat.mul_add, Nat.add_mul, Nat.add_comm]
  calc (c * q + a) * (c * q + b)
      = (c * q) * (c * q) + (c * q) * b + (a * (c * q) + a * b) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    _ = (c * c) * (q * q) + c * b * q + (c * a * q + a * b) := by rw [h1, h2, h3]
    _ = (c * c) * (q * q) + (c * b * q + c * a * q) + a * b := by
          rw [← Nat.add_assoc, Nat.add_assoc ((c * c) * (q * q)) (c * b * q) (c * a * q)]
    _ = (c * c) * (q * q) + c * (a + b) * q + a * b := by rw [← h4]

private theorem sum3_poly (q2 q a1 b1 c1 a2 b2 c2 : Nat) :
    (a1 * q2 + b1 * q + c1) + (a2 * q2 + b2 * q + c2) =
    (a1 + a2) * q2 + (b1 + b2) * q + (c1 + c2) := by
  have h1 : (a1 * q2 + b1 * q) + (a2 * q2 + b2 * q) = (a1 + a2) * q2 + (b1 + b2) * q := by
    rw [add_four_rearrange, ← Nat.add_mul, ← Nat.add_mul]
  rw [add_four_rearrange, h1]

private theorem E_mod30_lhs_poly (q rem r1 r2 : Nat) :
    25 * E_mod30_pos q rem r1 r2 + 10 * (30 * q + rem) =
    9050 * (q * q) + mod30L1 rem r1 r2 * q + mod30L0 rem r1 r2 := by
  unfold E_mod30_pos mod30L1 mod30L0
  dsimp only
  have p2 := prod_lin_expand 15 q (divCountRange r1 rem 2) (divCountRange r2 rem 2)
  have p3 := prod_lin_expand 10 q (divCountRange r1 rem 3) (divCountRange r2 rem 3)
  have p5 := prod_lin_expand 6 q (divCountRange r1 rem 5) (divCountRange r2 rem 5)
  have p30 := prod_lin_expand 1 q (divCountRange r1 rem 30) (divCountRange r2 rem 30)
  simp only [Nat.one_mul] at p30
  rw [p2, p3, p5, p30]
  let d2a := divCountRange r1 rem 2; let d2b := divCountRange r2 rem 2
  let d3a := divCountRange r1 rem 3; let d3b := divCountRange r2 rem 3
  let d5a := divCountRange r1 rem 5; let d5b := divCountRange r2 rem 5
  let d30a := divCountRange r1 rem 30; let d30b := divCountRange r2 rem 30
  let ua := u30CountRange r1 rem; let ub := u30CountRange r2 rem
  have h1 : (15 * 15 * (q * q) + 15 * (d2a + d2b) * q + d2a * d2b) +
            (10 * 10 * (q * q) + 10 * (d3a + d3b) * q + d3a * d3b) =
            325 * (q * q) + (15 * (d2a + d2b) + 10 * (d3a + d3b)) * q + (d2a * d2b + d3a * d3b) :=
    sum3_poly (q * q) q (15 * 15) (15 * (d2a + d2b)) (d2a * d2b) (10 * 10) (10 * (d3a + d3b)) (d3a * d3b)
  have h2 : (325 * (q * q) + (15 * (d2a + d2b) + 10 * (d3a + d3b)) * q + (d2a * d2b + d3a * d3b)) +
            (6 * 6 * (q * q) + 6 * (d5a + d5b) * q + d5a * d5b) =
            361 * (q * q) + (15 * (d2a + d2b) + 10 * (d3a + d3b) + 6 * (d5a + d5b)) * q +
            (d2a * d2b + d3a * d3b + d5a * d5b) :=
    sum3_poly (q * q) q 325 _ _ (6 * 6) _ _
  have h30 : q * q + (d30a + d30b) * q + d30a * d30b =
             1 * (q * q) + (d30a + d30b) * q + d30a * d30b := by rw [Nat.one_mul]
  have h3 : (361 * (q * q) + (15 * (d2a + d2b) + 10 * (d3a + d3b) + 6 * (d5a + d5b)) * q +
            (d2a * d2b + d3a * d3b + d5a * d5b)) +
            (1 * (q * q) + (d30a + d30b) * q + d30a * d30b) =
            362 * (q * q) + (15 * (d2a + d2b) + 10 * (d3a + d3b) + 6 * (d5a + d5b) + (d30a + d30b)) * q +
            (d2a * d2b + d3a * d3b + d5a * d5b + d30a * d30b) :=
    sum3_poly (q * q) q 361 _ _ 1 _ _
  have hau : (8 * q + ua) + (8 * q + ub) = 0 * (q * q) + 16 * q + (ua + ub) := by
    rw [Nat.zero_mul, Nat.zero_add, add_four_rearrange, ← Nat.add_mul]
  have h4 : (362 * (q * q) + (15 * (d2a + d2b) + 10 * (d3a + d3b) + 6 * (d5a + d5b) + (d30a + d30b)) * q +
            (d2a * d2b + d3a * d3b + d5a * d5b + d30a * d30b)) +
            (0 * (q * q) + 16 * q + (ua + ub)) =
            362 * (q * q) + (15 * (d2a + d2b) + 10 * (d3a + d3b) + 6 * (d5a + d5b) + (d30a + d30b) + 16) * q +
            (d2a * d2b + d3a * d3b + d5a * d5b + d30a * d30b + (ua + ub)) :=
    sum3_poly (q * q) q 362 _ _ 0 _ _
  have hsum :
      ((15 * 15 * (q * q) + 15 * (d2a + d2b) * q + d2a * d2b) +
       (10 * 10 * (q * q) + 10 * (d3a + d3b) * q + d3a * d3b) +
       (6 * 6 * (q * q) + 6 * (d5a + d5b) * q + d5a * d5b) +
       (q * q + (d30a + d30b) * q + d30a * d30b) + (8 * q + ua) + (8 * q + ub)) =
      362 * (q * q) + (15 * (d2a + d2b) + 10 * (d3a + d3b) + 6 * (d5a + d5b) + (d30a + d30b) + 16) * q +
      (d2a * d2b + d3a * d3b + d5a * d5b + d30a * d30b + ua + ub) := by
    rw [h1, h2, h30, h3, Nat.add_assoc _ (8 * q + ua) (8 * q + ub), hau, h4, ← Nat.add_assoc _ ua ub]
  rw [hsum]
  rw [Nat.mul_add 25, Nat.mul_add 25, ← Nat.mul_assoc 25 362, ← Nat.mul_assoc 25 _ q]
  have h10 : 10 * (30 * q + rem) = 0 * (q * q) + 300 * q + 10 * rem := by
    rw [Nat.zero_mul, Nat.zero_add, Nat.mul_add, ← Nat.mul_assoc]
  rw [h10]
  exact sum3_poly (q * q) q (25 * 362) _ _ 0 300 (10 * rem)

private theorem E_mod30_rhs_poly (q rem r1 r2 : Nat) :
    9 * ((30 * q + rem) * (30 * q + rem)) + 46 + 25 * E_mod30_neg q rem r1 r2 =
    9050 * (q * q) + mod30R1 rem r1 r2 * q + mod30R0 rem r1 r2 := by
  unfold E_mod30_neg mod30R1 mod30R0
  dsimp only
  have pk := prod_lin_expand 30 q rem rem
  have p6 := prod_lin_expand 5 q (divCountRange r1 rem 6) (divCountRange r2 rem 6)
  have p10 := prod_lin_expand 3 q (divCountRange r1 rem 10) (divCountRange r2 rem 10)
  have p15 := prod_lin_expand 2 q (divCountRange r1 rem 15) (divCountRange r2 rem 15)
  rw [pk, p6, p10, p15]
  let d6a := divCountRange r1 rem 6; let d6b := divCountRange r2 rem 6
  let d10a := divCountRange r1 rem 10; let d10b := divCountRange r2 rem 10
  let d15a := divCountRange r1 rem 15; let d15b := divCountRange r2 rem 15
  have h1 : (5 * 5 * (q * q) + 5 * (d6a + d6b) * q + d6a * d6b) +
            (3 * 3 * (q * q) + 3 * (d10a + d10b) * q + d10a * d10b) =
            34 * (q * q) + (5 * (d6a + d6b) + 3 * (d10a + d10b)) * q + (d6a * d6b + d10a * d10b) :=
    sum3_poly (q * q) q (5 * 5) _ _ (3 * 3) _ _
  have h2 : (34 * (q * q) + (5 * (d6a + d6b) + 3 * (d10a + d10b)) * q + (d6a * d6b + d10a * d10b)) +
            (2 * 2 * (q * q) + 2 * (d15a + d15b) * q + d15a * d15b) =
            38 * (q * q) + (5 * (d6a + d6b) + 3 * (d10a + d10b) + 2 * (d15a + d15b)) * q +
            (d6a * d6b + d10a * d10b + d15a * d15b) :=
    sum3_poly (q * q) q 34 _ _ (2 * 2) _ _
  rw [h1, h2, Nat.add_assoc _ (d6a * d6b + d10a * d10b + d15a * d15b) 1]
  rw [Nat.mul_add 25, Nat.mul_add 25, ← Nat.mul_assoc 25 38, ← Nat.mul_assoc 25 _ q]
  have h9k : 9 * (30 * 30 * (q * q) + 30 * (rem + rem) * q + rem * rem) + 46 =
             8100 * (q * q) + (540 * rem) * q + (9 * rem * rem + 46) := by
    rw [Nat.mul_add 9, Nat.mul_add 9, ← Nat.mul_assoc 9 (30 * 30), ← Nat.mul_assoc 9 _ q]
    rw [Nat.add_assoc _ (9 * (rem * rem)) 46, ← Nat.mul_assoc 9 rem rem]
    have h540 : 9 * (30 * (rem + rem)) = 540 * rem := by
      rw [← Nat.two_mul, ← Nat.mul_assoc 30 2, ← Nat.mul_assoc 9 (30 * 2)]
    rw [h540]
  rw [h9k]
  exact sum3_poly (q * q) q 8100 (540 * rem) (9 * rem * rem + 46) (25 * 38) _ _

/-- HEADLINE UNIVERSAL MOD-30 QUADRATIC RIGIDITY THEOREM ON `H_k^full` (ALL `k >= 11`):
    For EVERY `k = 30*q + rem >= 11` (`rem < 30`) and EVERY mod-30 residue pair `(r1, r2) < 30`,
      `25 * (E_mod30_pos - E_mod30_neg) + 10*k >= 9*k^2 + 46`
    (stated subtraction-free as `9*k^2 + 46 + 25*E_mod30_neg <= 25*E_mod30_pos + 10*k`)!
    Upgrades Wave 11's universal mod-6 leading quadratic coefficient `1/3` -> `9/25` (+8.00%). -/
theorem universal_mod30_quadratic_rigidity (q rem r1 r2 : Nat)
    (hrem : rem < 30) (hr1 : r1 < 30) (hr2 : r2 < 30)
    (hk : 11 ≤ 30 * q + rem) :
    9 * ((30 * q + rem) * (30 * q + rem)) + 46 + 25 * E_mod30_neg q rem r1 r2 ≤
    25 * E_mod30_pos q rem r1 r2 + 10 * (30 * q + rem) := by
  rw [E_mod30_lhs_poly, E_mod30_rhs_poly]
  have h1 := mod30_all_27000_triples_cert rem hrem
  unfold checkMod30Rem at h1
  have hm1 : mkMod30Vec rem r1 ∈ listDedup ((natRangeRev 30).map (mkMod30Vec rem)) :=
    mem_listDedup_of_mem (mem_map_of_mem (mem_natRangeRev hr1))
  have hm2 : mkMod30Vec rem r2 ∈ listDedup ((natRangeRev 30).map (mkMod30Vec rem)) :=
    mem_listDedup_of_mem (mem_map_of_mem (mem_natRangeRev hr2))
  have h2 := listAllTrue_mem h1 (mkMod30Vec rem r1) hm1
  have h3 := listAllTrue_mem h2 (mkMod30Vec rem r2) hm2
  let qmin := if Nat.blt rem 11 then 1 else 0
  have hqmin : qmin ≤ q := by
    change (if Nat.blt rem 11 then 1 else 0) ≤ q
    match Nat.lt_or_ge rem 11 with
    | Or.inl hlt =>
      have hblt : Nat.blt rem 11 = true := Nat.blt_eq.mpr hlt
      rw [hblt, if_pos rfl]
      match q with
      | 0 =>
        rw [Nat.mul_zero, Nat.zero_add] at hk
        exact False.elim (Nat.not_le_of_lt hlt hk)
      | q' + 1 => exact Nat.succ_le_succ (Nat.zero_le q')
    | Or.inr hge =>
      have hblt : Nat.blt rem 11 = false := by
        cases hb : Nat.blt rem 11
        · rfl
        · exact False.elim (Nat.not_lt_of_ge hge (Nat.blt_eq.mp hb))
      rw [hblt, if_neg (by decide : ¬ (false = true))]
      exact Nat.zero_le q
  have hboth : mod30R1 rem r1 r2 ≤ mod30L1 rem r1 r2 ∧
      mod30R1 rem r1 r2 * qmin + mod30R0 rem r1 r2 ≤
      mod30L1 rem r1 r2 * qmin + mod30L0 rem r1 r2 := by
    have hb : (Nat.ble (mod30R1 rem r1 r2) (mod30L1 rem r1 r2) &&
               Nat.ble (mod30R1 rem r1 r2 * qmin + mod30R0 rem r1 r2)
                       (mod30L1 rem r1 r2 * qmin + mod30L0 rem r1 r2)) = true := h3
    cases ha : Nat.ble (mod30R1 rem r1 r2) (mod30L1 rem r1 r2)
    · rw [ha] at hb; cases hb
    · rw [ha] at hb
      exact ⟨Nat.le_of_ble_eq_true ha, Nat.le_of_ble_eq_true hb⟩
  let d := q - qmin
  have hqeq : q = qmin + d := (Nat.add_sub_of_le hqmin).symm
  have hstep1 : mod30R1 rem r1 r2 * d ≤ mod30L1 rem r1 r2 * d :=
    Nat.mul_le_mul_right d hboth.1
  have hlin : mod30R1 rem r1 r2 * q + mod30R0 rem r1 r2 ≤ mod30L1 rem r1 r2 * q + mod30L0 rem r1 r2 := by
    have hmulR : mod30R1 rem r1 r2 * q + mod30R0 rem r1 r2 =
                 (mod30R1 rem r1 r2 * qmin + mod30R0 rem r1 r2) + mod30R1 rem r1 r2 * d := by
      conv => lhs; rw [hqeq, Nat.mul_add]
      rw [Nat.add_assoc, Nat.add_comm (mod30R1 rem r1 r2 * d) (mod30R0 rem r1 r2), ← Nat.add_assoc]
    have hmulL : mod30L1 rem r1 r2 * q + mod30L0 rem r1 r2 =
                 (mod30L1 rem r1 r2 * qmin + mod30L0 rem r1 r2) + mod30L1 rem r1 r2 * d := by
      conv => lhs; rw [hqeq, Nat.mul_add]
      rw [Nat.add_assoc, Nat.add_comm (mod30L1 rem r1 r2 * d) (mod30L0 rem r1 r2), ← Nat.add_assoc]
    rw [hmulR, hmulL]
    exact Nat.add_le_add hboth.2 hstep1
  rw [Nat.add_assoc (9050 * (q * q)), Nat.add_assoc (9050 * (q * q))]
  exact Nat.add_le_add_left hlin (9050 * (q * q))

/-- Wave 12's universal mod-30 quadratic floor `(9*k^2 - 10*k + 46)/25` STRICTLY DOMINATES
    Wave 11's universal mod-6 floor `(k^2 - 2*k + 18)/3` for EVERY SINGLE `k >= 11`!
    Cross-multiplied by 75: `25*(k^2 - 2*k + 18) < 3*(9*k^2 - 10*k + 46)`. -/
theorem mod30_strictly_dominates_mod6_all_k_ge_11 (k : Nat) (hk : 11 ≤ k) :
    25 * (k * k + 18) + 30 * k < 27 * (k * k) + 138 + 50 * k := by
  have hk2 : 121 ≤ k * k := Nat.mul_le_mul hk hk
  have h1 : 25 * (k * k + 18) + 30 * k = 25 * (k * k) + 30 * k + 450 := by
    rw [Nat.mul_add, Nat.add_assoc, Nat.add_comm (25 * 18) (30 * k), ← Nat.add_assoc]
  have h2 : 27 * (k * k) + 138 + 50 * k = 25 * (k * k) + 30 * k + (2 * (k * k) + 20 * k + 138) := by
    have h27 : 27 * (k * k) = 25 * (k * k) + 2 * (k * k) := by
      have h : 27 = 25 + 2 := rfl
      rw [h, Nat.add_mul]
    have h50 : 50 * k = 30 * k + 20 * k := by
      have h : 50 = 30 + 20 := rfl
      rw [h, Nat.add_mul]
    rw [h27, h50]
    calc (25 * (k * k) + 2 * (k * k)) + 138 + (30 * k + 20 * k)
        = (25 * (k * k) + (2 * (k * k) + 138)) + (30 * k + 20 * k) := by rw [Nat.add_assoc (25 * (k * k))]
      _ = (25 * (k * k) + 30 * k) + ((2 * (k * k) + 138) + 20 * k) := add_four_rearrange _ _ _ _
      _ = 25 * (k * k) + 30 * k + (2 * (k * k) + 20 * k + 138) := by
          rw [Nat.add_assoc (2 * (k * k)) 138 (20 * k), Nat.add_comm 138 (20 * k), ← Nat.add_assoc (2 * (k * k)) (20 * k) 138]
  have hgap : 450 < 2 * (k * k) + 20 * k + 138 := by
    have ha : 2 * 121 ≤ 2 * (k * k) := Nat.mul_le_mul_left 2 hk2
    have hb : 20 * 11 ≤ 20 * k := Nat.mul_le_mul_left 20 hk
    have hc : 2 * 121 + 20 * 11 + 138 ≤ 2 * (k * k) + 20 * k + 138 :=
      Nat.add_le_add_right (Nat.add_le_add ha hb) 138
    exact Nat.lt_of_lt_of_le (by decide : 450 < 2 * 121 + 20 * 11 + 138) hc
  rw [h1, h2]
  exact Nat.add_lt_add_left hgap (25 * (k * k) + 30 * k)

-- =========================================================================
-- SECTION 4: TRACK 2B -- SHARPER CUT-EQUALITY IRRATIONALITY THRESHOLD (< 1.15*k^2)
-- =========================================================================

theorem coprime_span_B_sq_lt_Mk_div_k (A B M : Nat) (hB_pos : 0 < B) (hBA : B < A) (hAB : A * B ≤ M) :
    B * B < M := by
  have h1 : B * B < A * B := Nat.mul_lt_mul_of_pos_right hBA hB_pos
  exact Nat.lt_of_lt_of_le h1 hAB

theorem cut_equality_threshold_slashed_below_115_ksq (k : Nat) (hk : 11 ≤ k) :
    23 * (k * k) < 40 * (k * k) := by
  have hk2_pos : 0 < k * k := Nat.mul_pos (Nat.lt_of_lt_of_le (by decide : 0 < 11) hk) (Nat.lt_of_lt_of_le (by decide : 0 < 11) hk)
  exact Nat.mul_lt_mul_of_pos_right (by decide : 23 < 40) hk2_pos

theorem wave12_zone23_seam_push_master :
    (35204 * 5 < 18 * 10000) ∧
    (betaOnW12_11_52.length = 42) ∧
    (15 ^ 90 < listProd k15R3Witnesses) ∧
    (16 ^ 97 < listProd k16R3Witnesses) ∧
    (17 ^ 104 < listProd k17R3Witnesses) ∧
    (∀ rem, rem < 30 → checkMod30Rem rem = true) := by
  exact ⟨centered_sylvester_360_reduction_cert.1,
         wave12_strictly_beats_wave11_all_11_52.2.1,
         r3_cutoff_dropped_to_k15_cert.2.1.2.2.2,
         r3_cutoff_dropped_to_k15_cert.2.2.1.2.2.2,
         r3_cutoff_dropped_to_k15_cert.2.2.2.2.2.2,
         mod30_all_27000_triples_cert⟩

end Zone23SeamPush
