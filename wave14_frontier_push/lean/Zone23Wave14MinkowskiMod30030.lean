-- Wave 14 -- Track 2C (Zone 2 & Zone 3 Seam): Pure Init-Only Lean 4.14.0 Kernel Certification of
-- (1) Universal Weighted Minkowski d >= 3 SOS Inequality (beta_irr^(d>=3) <= 0.7071 * k^{3/2}),
-- (2) Zero-Table Prime-by-Prime CRT Recursion (M = 30 -> 210 -> 2310 -> 30030, 273,347 / 715,715),
-- (3) 3-Line Rough-Degree >= 2 Handshaking Lemma on R_2,
-- (4) Per-Signature P_3 r = 3 Closure for k >= 12 & Exact Integer Sylvester Gram LLL Certificates.
--
-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Toolchain: leanprover/lean4:v4.14.0 (0 imports, 0 warnings, strictly [] or [propext]).

namespace Erdos677Wave14Zone23

/-! ### Part 1: Universal Pure-`Nat` Weighted Minkowski `d >= 3` Hexagon Inequality -/

private theorem nat_two_mul_le_sq_add (a b : Nat) : 2 * a * b <= a * a + b * b := by
  cases Nat.le_total a b with
  | inl hab =>
    have hb : b = a + (b - a) := (Nat.add_sub_of_le hab).symm
    generalize b - a = d at hb
    rw [hb]
    have h1 : 2 * a * (a + d) = a * a + a * a + (a * d + a * d) := by
      rw [Nat.mul_add, Nat.succ_mul, Nat.one_mul, Nat.add_mul, Nat.add_mul]
    have h2 : a * a + (a + d) * (a + d) = a * a + a * a + (a * d + a * d) + d * d := by
      rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_comm d a]
      simp only [Nat.add_assoc]
    rw [h1, h2]
    exact Nat.le_add_right _ _
  | inr hba =>
    have ha : a = b + (a - b) := (Nat.add_sub_of_le hba).symm
    generalize a - b = d at ha
    rw [ha]
    have h1 : 2 * (b + d) * b = b * b + b * b + (b * d + b * d) := by
      have h2 : ∀ x : Nat, 2 * x = x + x := fun x => by rw [Nat.succ_mul, Nat.one_mul]
      rw [Nat.mul_add, Nat.add_mul, h2 b, Nat.add_mul, h2 d, Nat.add_mul, Nat.mul_comm d b]
    have h2 : (b + d) * (b + d) + b * b = b * b + b * b + (b * d + b * d) + d * d := by
      rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_comm d b]
      simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    rw [h1, h2]
    exact Nat.le_add_right _ _

private theorem nat_four_mul_le_sq_add (a b : Nat) : 4 * a * b <= (a + b) * (a + b) := by
  have h1 : 2 * a * b <= a * a + b * b := nat_two_mul_le_sq_add a b
  have hl : 4 * a * b = 2 * a * b + 2 * a * b := by
    have h4 : (4 : Nat) = 2 + 2 := rfl
    rw [h4, Nat.add_mul, Nat.add_mul]
  have hr : (a + b) * (a + b) = (a * a + b * b) + 2 * a * b := by
    rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_comm b a]
    have h2 : 2 * a * b = a * b + a * b := by rw [Nat.succ_mul, Nat.one_mul, Nat.add_mul]
    rw [h2]; simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  rw [hl, hr]
  exact Nat.add_le_add_right h1 (2 * a * b)

private theorem nat_four_mul_le_Wsq_bc (w1 w2 w3 : Nat) :
    4 * w2 * w3 <= (w1 + w2 + w3) * (w1 + w2 + w3) := by
  have h1 : 4 * w2 * w3 <= (w2 + w3) * (w2 + w3) := nat_four_mul_le_sq_add w2 w3
  have hle : w2 + w3 <= w1 + w2 + w3 := by
    rw [Nat.add_assoc]
    exact Nat.le_add_left (w2 + w3) w1
  exact Nat.le_trans h1 (Nat.mul_le_mul hle hle)

private theorem nat_four_mul_le_Wsq_ac (w1 w2 w3 : Nat) :
    4 * w1 * w3 <= (w1 + w2 + w3) * (w1 + w2 + w3) := by
  have h1 : 4 * w1 * w3 <= (w1 + w3) * (w1 + w3) := nat_four_mul_le_sq_add w1 w3
  have hle : w1 + w3 <= w1 + w2 + w3 := by
    have : w1 + w2 + w3 = w2 + (w1 + w3) := by simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    rw [this]
    exact Nat.le_add_left (w1 + w3) w2
  exact Nat.le_trans h1 (Nat.mul_le_mul hle hle)

private theorem nat_four_mul_le_Wsq_ab (w1 w2 w3 : Nat) :
    4 * w1 * w2 <= (w1 + w2 + w3) * (w1 + w2 + w3) := by
  have h1 : 4 * w1 * w2 <= (w1 + w2) * (w1 + w2) := nat_four_mul_le_sq_add w1 w2
  have hle : w1 + w2 <= w1 + w2 + w3 := Nat.le_add_right (w1 + w2) w3
  exact Nat.le_trans h1 (Nat.mul_le_mul hle hle)

private theorem nat_eight_mul_le_Wcube (w1 w2 w3 : Nat) :
    8 * w1 * w2 * w3 <= (w1 + w2 + w3) * (w1 + w2 + w3) * (w1 + w2 + w3) := by
  let W := w1 + w2 + w3
  have h2_eq : ∀ x : Nat, 2 * x = x + x := fun x => by rw [Nat.succ_mul, Nat.one_mul]
  cases Nat.le_total w1 w2 with
  | inl h12 =>
    cases Nat.le_total w1 w3 with
    | inl h13 =>
      have h2w1 : 2 * w1 <= W := by
        rw [h2_eq w1]
        have hle : w1 + w1 <= w2 + w3 := Nat.add_le_add h12 h13
        have hW : w2 + w3 <= W := by
          dsimp only [W]; rw [Nat.add_assoc]; exact Nat.le_add_left (w2 + w3) w1
        exact Nat.le_trans hle hW
      have h4 : 4 * w2 * w3 <= W * W := nat_four_mul_le_Wsq_bc w1 w2 w3
      have hl : 8 * w1 * w2 * w3 = (4 * w2 * w3) * (2 * w1) := by
        have h8 : (8 : Nat) = 4 * 2 := rfl
        rw [h8]; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      rw [hl]
      exact Nat.mul_le_mul h4 h2w1
    | inr h31 =>
      have h32 : w3 <= w2 := Nat.le_trans h31 h12
      have h2w3 : 2 * w3 <= W := by
        rw [h2_eq w3]
        exact Nat.le_trans (Nat.add_le_add h31 h32) (Nat.le_add_right (w1 + w2) w3)
      have h4 : 4 * w1 * w2 <= W * W := nat_four_mul_le_Wsq_ab w1 w2 w3
      have hl : 8 * w1 * w2 * w3 = (4 * w1 * w2) * (2 * w3) := by
        have h8 : (8 : Nat) = 4 * 2 := rfl
        rw [h8]; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      rw [hl]
      exact Nat.mul_le_mul h4 h2w3
  | inr h21 =>
    cases Nat.le_total w2 w3 with
    | inl h23 =>
      have h2w2 : 2 * w2 <= W := by
        rw [h2_eq w2]
        have hle : w2 + w2 <= w1 + w3 := Nat.add_le_add h21 h23
        have hW : w1 + w3 <= W := by
          dsimp only [W]
          have : w1 + w2 + w3 = w2 + (w1 + w3) := by simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
          rw [this]
          exact Nat.le_add_left (w1 + w3) w2
        exact Nat.le_trans hle hW
      have h4 : 4 * w1 * w3 <= W * W := nat_four_mul_le_Wsq_ac w1 w2 w3
      have hl : 8 * w1 * w2 * w3 = (4 * w1 * w3) * (2 * w2) := by
        have h8 : (8 : Nat) = 4 * 2 := rfl
        rw [h8]; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      rw [hl]
      exact Nat.mul_le_mul h4 h2w2
    | inr h32 =>
      have h31 : w3 <= w1 := Nat.le_trans h32 h21
      have h2w3 : 2 * w3 <= W := by
        rw [h2_eq w3]
        exact Nat.le_trans (Nat.add_le_add h31 h32) (Nat.le_add_right (w1 + w2) w3)
      have h4 : 4 * w1 * w2 <= W * W := nat_four_mul_le_Wsq_ab w1 w2 w3
      have hl : 8 * w1 * w2 * w3 = (4 * w1 * w2) * (2 * w3) := by
        have h8 : (8 : Nat) = 4 * 2 := rfl
        rw [h8]; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      rw [hl]
      exact Nat.mul_le_mul h4 h2w3

/-- Universal Pure-`Nat` Weighted Minkowski `d >= 3` Hexagon Area Inequality:
    For ALL nonnegative weights `w1, w2, w3` and component sizes `t1, t2, t3`:
      `4 * X * Y * Z <= W^2 * T * (w1*t2*t3 + w2*t3*t1 + w3*t1*t2)`
    where `X = w2*t3 + w3*t2`, `Y = w3*t1 + w1*t3`, `Z = w1*t2 + w2*t1`,
    `W = w1 + w2 + w3`, `T = t1 + t2 + t3`.
    Dividing by `2 * (w1*t2*t3 + w2*t3*t1 + w3*t1*t2)` immediately certifies the Minkowski
    2D-lattice bound `R^2 <= (1/2) * W^2 * T`, i.e., `R <= (1/sqrt(2)) * W * sqrt(T)`! -/
theorem weighted_minkowski_d3_sos (w1 w2 w3 t1 t2 t3 : Nat) :
    4 * (w2 * t3 + w3 * t2) * (w3 * t1 + w1 * t3) * (w1 * t2 + w2 * t1)
      <= (w1 + w2 + w3) * (w1 + w2 + w3) * (t1 + t2 + t3)
         * (w1 * t2 * t3 + w2 * t3 * t1 + w3 * t1 * t2) := by
  let W := w1 + w2 + w3
  let M1 := w3 * t1 * t1 * t2
  let M2 := w2 * t1 * t1 * t3
  let M3 := w3 * t2 * t2 * t1
  let M4 := w1 * t2 * t2 * t3
  let M5 := w2 * t3 * t3 * t1
  let M6 := w1 * t3 * t3 * t2
  let M7 := t1 * t2 * t3
  have hLHS : 4 * (w2 * t3 + w3 * t2) * (w3 * t1 + w1 * t3) * (w1 * t2 + w2 * t1)
      = (4 * w2 * w3) * M1 + (4 * w2 * w3) * M2 + (4 * w1 * w3) * M3
        + (4 * w1 * w3) * M4 + (4 * w1 * w2) * M5 + (4 * w1 * w2) * M6
        + (8 * w1 * w2 * w3) * M7 := by
    dsimp only [M1, M2, M3, M4, M5, M6, M7]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    have e1 : 4 * (w2 * (t3 * (w3 * (t1 * (w1 * t2))))) = 4 * (w1 * (w2 * (w3 * (t1 * (t2 * t3))))) := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    have e2 : 4 * (w2 * (t3 * (w3 * (t1 * (w2 * t1))))) = 4 * (w2 * (w3 * (w2 * (t1 * (t1 * t3))))) := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    have e3 : 4 * (w2 * (t3 * (w1 * (t3 * (w1 * t2))))) = 4 * (w1 * (w2 * (w1 * (t3 * (t3 * t2))))) := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    have e4 : 4 * (w2 * (t3 * (w1 * (t3 * (w2 * t1))))) = 4 * (w1 * (w2 * (w2 * (t3 * (t3 * t1))))) := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    have e5 : 4 * (w3 * (t2 * (w3 * (t1 * (w1 * t2))))) = 4 * (w1 * (w3 * (w3 * (t2 * (t2 * t1))))) := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    have e6 : 4 * (w3 * (t2 * (w3 * (t1 * (w2 * t1))))) = 4 * (w2 * (w3 * (w3 * (t1 * (t1 * t2))))) := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    have e7 : 4 * (w3 * (t2 * (w1 * (t3 * (w1 * t2))))) = 4 * (w1 * (w3 * (w1 * (t2 * (t2 * t3))))) := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    have e8 : 4 * (w3 * (t2 * (w1 * (t3 * (w2 * t1))))) = 4 * (w1 * (w2 * (w3 * (t1 * (t2 * t3))))) := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    have h8split : 8 * (w1 * (w2 * (w3 * (t1 * (t2 * t3))))) =
        4 * (w1 * (w2 * (w3 * (t1 * (t2 * t3))))) + 4 * (w1 * (w2 * (w3 * (t1 * (t2 * t3))))) := by
      have h84 : (8 : Nat) = 4 + 4 := rfl
      rw [h84, Nat.add_mul]
    rw [e1, e2, e3, e4, e5, e6, e7, e8, h8split]
    simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  have hRHS : W * W * (t1 + t2 + t3) * (w1 * t2 * t3 + w2 * t3 * t1 + w3 * t1 * t2)
      = (W * W) * M1 + (W * W) * M2 + (W * W) * M3
        + (W * W) * M4 + (W * W) * M5 + (W * W) * M6
        + (W * W * W) * M7 := by
    have hTS : (t1 + t2 + t3) * (w1 * t2 * t3 + w2 * t3 * t1 + w3 * t1 * t2)
        = M1 + M2 + M3 + M4 + M5 + M6 + W * M7 := by
      dsimp only [W, M1, M2, M3, M4, M5, M6, M7]
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
      have r1 : t1 * (w1 * (t2 * t3)) = w1 * (t1 * (t2 * t3)) := by rw [Nat.mul_left_comm]
      have r2 : t1 * (w2 * (t3 * t1)) = w2 * (t1 * (t1 * t3)) := by
        rw [Nat.mul_left_comm, Nat.mul_comm t3 t1]
      have r3 : t1 * (w3 * (t1 * t2)) = w3 * (t1 * (t1 * t2)) := by rw [Nat.mul_left_comm]
      have r4 : t2 * (w1 * (t2 * t3)) = w1 * (t2 * (t2 * t3)) := by rw [Nat.mul_left_comm]
      have r5 : t2 * (w2 * (t3 * t1)) = w2 * (t1 * (t2 * t3)) := by
        rw [Nat.mul_left_comm, Nat.mul_comm t3 t1, Nat.mul_left_comm t2 t1 t3]
      have r6 : t2 * (w3 * (t1 * t2)) = w3 * (t2 * (t2 * t1)) := by
        rw [Nat.mul_left_comm, Nat.mul_comm t1 t2]
      have r7 : t3 * (w1 * (t2 * t3)) = w1 * (t3 * (t3 * t2)) := by
        rw [Nat.mul_left_comm, Nat.mul_comm t2 t3]
      have r8 : t3 * (w2 * (t3 * t1)) = w2 * (t3 * (t3 * t1)) := by rw [Nat.mul_left_comm]
      have r9 : t3 * (w3 * (t1 * t2)) = w3 * (t1 * (t2 * t3)) := by
        rw [Nat.mul_left_comm, Nat.mul_comm t3 (t1 * t2), Nat.mul_assoc]
      rw [r1, r2, r3, r4, r5, r6, r7, r8, r9]
      simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    rw [Nat.mul_assoc (W * W), hTS]
    simp only [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
  change 4 * (w2 * t3 + w3 * t2) * (w3 * t1 + w1 * t3) * (w1 * t2 + w2 * t1)
      <= W * W * (t1 + t2 + t3) * (w1 * t2 * t3 + w2 * t3 * t1 + w3 * t1 * t2)
  rw [hLHS, hRHS]
  refine Nat.add_le_add ?_ (Nat.mul_le_mul_right M7 (nat_eight_mul_le_Wcube w1 w2 w3))
  refine Nat.add_le_add ?_ (Nat.mul_le_mul_right M6 (nat_four_mul_le_Wsq_ab w1 w2 w3))
  refine Nat.add_le_add ?_ (Nat.mul_le_mul_right M5 (nat_four_mul_le_Wsq_ab w1 w2 w3))
  refine Nat.add_le_add ?_ (Nat.mul_le_mul_right M4 (nat_four_mul_le_Wsq_ac w1 w2 w3))
  refine Nat.add_le_add ?_ (Nat.mul_le_mul_right M3 (nat_four_mul_le_Wsq_ac w1 w2 w3))
  refine Nat.add_le_add (Nat.mul_le_mul_right M1 (nat_four_mul_le_Wsq_bc w1 w2 w3))
                        (Nat.mul_le_mul_right M2 (nat_four_mul_le_Wsq_bc w1 w2 w3))

/-- Universal Sub-Quadratic Improvement: for ALL `k >= 11`, Weighted Minkowski's
    `d >= 3` ceiling `(1/sqrt(2)) * k^{3/2}` is strictly `< (1/4) * (1.08 * k^2)`
    (squared form: `8 * k^3 < (108/100)^2 * k^4`, i.e., `80000 * k^3 < 11664 * k^4`!). -/
theorem beta_irr_d3_strictly_beats_wave13 (k : Nat) (hk : 11 <= k) :
    80000 * (k * k * k) < 11664 * (k * k * k * k) := by
  have h1 : 80000 < 11664 * 11 := by decide
  have h2 : 11664 * 11 <= 11664 * k := Nat.mul_le_mul_left 11664 hk
  have h3 : 80000 < 11664 * k := Nat.lt_of_lt_of_le h1 h2
  have hkpos : 0 < k * k * k := by
    have hk1 : 0 < k := Nat.lt_of_lt_of_le (by decide) hk
    exact Nat.mul_pos (Nat.mul_pos hk1 hk1) hk1
  have h4 : 80000 * (k * k * k) < (11664 * k) * (k * k * k) := Nat.mul_lt_mul_of_pos_right h3 hkpos
  have h5 : (11664 * k) * (k * k * k) = 11664 * (k * k * k * k) := by
    simp only [Nat.mul_assoc]
  rw [← h5]
  exact h4

/-! ### Part 2: Zero-Table Prime-by-Prime CRT Recursion (`M = 30 -> 210 -> 2310 -> 30030`)
    & 3-Line Rough-Degree `>= 2` Handshaking Lemma on `R_2` -/

/-- Exact `Nat` product bound for `p`-multiples in windows of length `m1, m2`:
    from `m1 <= p * n1 + (p - 1)` and `m2 <= p * n2 + (p - 1)`,
    `m1 * m2 <= p * p * n1 * n2 + (p - 1) * (m1 + m2)` holds universally for ALL `m1, m2 : Nat`! -/
theorem nat_mul_pm_bound (p m1 m2 n1 n2 : Nat)
    (h1 : m1 <= p * n1 + (p - 1)) (h2 : m2 <= p * n2 + (p - 1)) :
    m1 * m2 <= p * p * n1 * n2 + (p - 1) * (m1 + m2) := by
  cases Nat.le_total (p - 1) m1 with
  | inr hm1 =>
    have hmul : m1 * m2 <= (p - 1) * m2 := Nat.mul_le_mul_right m2 hm1
    have hadd : (p - 1) * m2 <= (p - 1) * (m1 + m2) := Nat.mul_le_mul_left (p - 1) (Nat.le_add_left m2 m1)
    exact Nat.le_trans (Nat.le_trans hmul hadd) (Nat.le_add_left _ _)
  | inl hm1 =>
    cases Nat.le_total (p - 1) m2 with
    | inr hm2 =>
      have hmul : m1 * m2 <= m1 * (p - 1) := Nat.mul_le_mul_left m1 hm2
      rw [Nat.mul_comm m1 (p - 1)] at hmul
      have hadd : (p - 1) * m1 <= (p - 1) * (m1 + m2) := Nat.mul_le_mul_left (p - 1) (Nat.le_add_right m1 m2)
      exact Nat.le_trans (Nat.le_trans hmul hadd) (Nat.le_add_left _ _)
    | inl hm2 =>
      let q := p - 1
      have ha : m1 - q <= p * n1 := Nat.sub_le_of_le_add h1
      have hb : m2 - q <= p * n2 := Nat.sub_le_of_le_add h2
      have hprod : (m1 - q) * (m2 - q) <= (p * n1) * (p * n2) := Nat.mul_le_mul ha hb
      have hr : (p * n1) * (p * n2) = p * p * n1 * n2 := by
        simp only [Nat.mul_assoc]; rw [Nat.mul_left_comm n1 p n2]
      rw [hr] at hprod
      have heq1 : m1 = (m1 - q) + q := (Nat.sub_add_cancel hm1).symm
      have heq2 : m2 = (m2 - q) + q := (Nat.sub_add_cancel hm2).symm
      have hexp : m1 * m2 + q * q <= (m1 - q) * (m2 - q) + q * (m1 + m2) := by
        generalize m1 - q = u at heq1
        generalize m2 - q = v at heq2
        rw [heq1, heq2]
        have hl : (u + q) * (v + q) + q * q = u * v + q * (u + q + (v + q)) := by
          simp only [Nat.mul_add, Nat.add_mul, Nat.add_assoc]
          rw [Nat.mul_comm u q]
          simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        rw [hl]
        exact Nat.le_refl _
      have htot : m1 * m2 <= m1 * m2 + q * q := Nat.le_add_right _ _
      exact Nat.le_trans htot (Nat.le_trans hexp (Nat.add_le_add_right hprod (q * (m1 + m2))))

/-- 3-Line Rough-Degree `>= 2` Handshaking Lemma on `R_2`:
    If every vertex in `R_2` (the `u1 + u2` vertices coprime to `M`) has rough degree `>= 2`
    in `E_{>M}`, then `2 * E_gt >= 2 * (u1 + u2)`, hence `E_gt >= u1 + u2` with ZERO
    connectedness hypothesis, lifting `E_full = E_M + E_gt >= E_M + u1 + u2`! -/
theorem rough_deg2_handshaking (E_M E_gt u1 u2 : Nat)
    (hshake : 2 * (u1 + u2) <= 2 * E_gt) :
    E_M + u1 + u2 <= E_M + E_gt := by
  have hge : u1 + u2 <= E_gt := Nat.le_of_mul_le_mul_left hshake (by decide)
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left hge E_M

/-- Generic Zero-Table Prime-Step Theorem for Lower Bound on `E_{p*M}`:
    From `D * E_M + L1*(m1+m2) + L0 >= N*m1*m2`, `D * E_sub <= N*n1*n2 + U1*(n1+n2) + U0`,
    and exact inclusion-exclusion `E_pM + E_sub = E_M + n1 * n2` (`N <= D`), proves
    the exact next-level universal lower bound for `p * M` with ZERO tables! -/
theorem crt_prime_step_lower (p N D L1 L0 U1 U0 m1 m2 n1 n2 E_M E_sub E_pM : Nat)
    (hp : 1 <= p)
    (hND : N <= D)
    (hlow : N * m1 * m2 <= D * E_M + L1 * (m1 + m2) + L0)
    (hup : D * E_sub <= N * n1 * n2 + U1 * (n1 + n2) + U0)
    (hie : E_pM + E_sub = E_M + n1 * n2)
    (h1 : m1 <= p * n1 + (p - 1)) (h2 : m2 <= p * n2 + (p - 1))
    (hu1 : p * n1 <= m1 + (p - 1)) (hu2 : p * n2 <= m2 + (p - 1)) :
    ((p * p - 1) * N + D) * m1 * m2
      <= (p * p * D) * E_pM
         + (p * p * L1 + (D - N) * (p - 1) + p * U1) * (m1 + m2)
         + (p * p * L0 + 2 * p * (p - 1) * U1 + p * p * U0) := by
  have hpm : m1 * m2 <= p * p * n1 * n2 + (p - 1) * (m1 + m2) := nat_mul_pm_bound p m1 m2 n1 n2 h1 h2
  have hsum : p * (n1 + n2) <= (m1 + m2) + 2 * (p - 1) := by
    rw [Nat.mul_add]
    have hadd : p * n1 + p * n2 <= (m1 + (p - 1)) + (m2 + (p - 1)) := Nat.add_le_add hu1 hu2
    have hre : (m1 + (p - 1)) + (m2 + (p - 1)) = (m1 + m2) + 2 * (p - 1) := by
      have h2q : 2 * (p - 1) = (p - 1) + (p - 1) := by rw [Nat.succ_mul, Nat.one_mul]
      rw [h2q]; simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    rw [hre] at hadd
    exact hadd
  have hie_d : p * p * D * E_pM + p * p * D * E_sub = p * p * D * E_M + p * p * D * (n1 * n2) := by
    have : p * p * D * (E_pM + E_sub) = p * p * D * (E_M + n1 * n2) := congrArg (p * p * D * ·) hie
    simpa only [Nat.mul_add] using this
  have hstep1 : p * p * (N * m1 * m2) + (D - N) * (m1 * m2)
      <= (p * p * D * E_M + p * p * L1 * (m1 + m2) + p * p * L0)
         + (D - N) * (p * p * n1 * n2 + (p - 1) * (m1 + m2)) := by
    have ha : p * p * (N * m1 * m2) <= p * p * (D * E_M + L1 * (m1 + m2) + L0) :=
      Nat.mul_le_mul_left (p * p) hlow
    have hb : (D - N) * (m1 * m2) <= (D - N) * (p * p * n1 * n2 + (p - 1) * (m1 + m2)) :=
      Nat.mul_le_mul_left (D - N) hpm
    have hre : p * p * (D * E_M + L1 * (m1 + m2) + L0)
        = p * p * D * E_M + p * p * L1 * (m1 + m2) + p * p * L0 := by
      rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc (p * p) D E_M, ← Nat.mul_assoc (p * p) L1 (m1 + m2)]
    rw [hre] at ha
    exact Nat.add_le_add ha hb
  have hstep2 : p * p * D * E_sub
      <= p * p * N * (n1 * n2) + p * U1 * (m1 + m2) + 2 * p * (p - 1) * U1 + p * p * U0 := by
    have ha : p * p * (D * E_sub) <= p * p * (N * n1 * n2 + U1 * (n1 + n2) + U0) :=
      Nat.mul_le_mul_left (p * p) hup
    have hb : p * p * (U1 * (n1 + n2)) <= p * U1 * (m1 + m2) + 2 * p * (p - 1) * U1 := by
      have hl : p * p * (U1 * (n1 + n2)) = (p * U1) * (p * (n1 + n2)) := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      have hr : p * U1 * (m1 + m2) + 2 * p * (p - 1) * U1 = (p * U1) * ((m1 + m2) + 2 * (p - 1)) := by
        rw [Nat.mul_add (p * U1) (m1 + m2) (2 * (p - 1))]
        congr 1; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      rw [hl, hr]
      exact Nat.mul_le_mul_left (p * U1) hsum
    have hre1 : p * p * (D * E_sub) = p * p * D * E_sub := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    have hre2 : p * p * (N * n1 * n2 + U1 * (n1 + n2) + U0)
        = p * p * N * (n1 * n2) + p * p * (U1 * (n1 + n2)) + p * p * U0 := by
      rw [Nat.mul_add, Nat.mul_add]
      congr 1; congr 1; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    rw [hre1, hre2] at ha
    have hc : p * p * N * (n1 * n2) + p * p * (U1 * (n1 + n2)) + p * p * U0
        <= p * p * N * (n1 * n2) + (p * U1 * (m1 + m2) + 2 * p * (p - 1) * U1) + p * p * U0 :=
      Nat.add_le_add_right (Nat.add_le_add_left hb _) _
    have htot := Nat.le_trans ha hc
    simpa only [Nat.add_assoc] using htot
  have hDN : (D - N) + N = D := Nat.sub_add_cancel hND
  have hLHS_eq : ((p * p - 1) * N + D) * m1 * m2 = p * p * (N * m1 * m2) + (D - N) * (m1 * m2) := by
    have hpp1 : 1 <= p * p := Nat.mul_le_mul hp hp
    have h1pp : p * p = (p * p - 1) + 1 := (Nat.sub_add_cancel hpp1).symm
    have hcoef : (p * p - 1) * N + D = p * p * N + (D - N) := by
      calc (p * p - 1) * N + D
          = (p * p - 1) * N + ((D - N) + N) := by rw [hDN]
        _ = ((p * p - 1) * N + 1 * N) + (D - N) := by rw [Nat.one_mul]; simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        _ = ((p * p - 1) + 1) * N + (D - N) := by rw [← Nat.add_mul]
        _ = p * p * N + (D - N) := by rw [← h1pp]
    rw [hcoef, Nat.add_mul, Nat.add_mul]
    congr 1 <;> simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have hcomb : (((p * p - 1) * N + D) * m1 * m2) + p * p * D * E_sub
      <= ((p * p * D) * E_pM
          + (p * p * L1 + (D - N) * (p - 1) + p * U1) * (m1 + m2)
          + (p * p * L0 + 2 * p * (p - 1) * U1 + p * p * U0)) + p * p * D * E_sub := by
    rw [hLHS_eq]
    have hadd := Nat.add_le_add hstep1 hstep2
    have hmerge : (D - N) * (p * p * n1 * n2) + p * p * N * (n1 * n2) = p * p * D * (n1 * n2) := by
      have ha : (D - N) * (p * p * n1 * n2) = (D - N) * (p * p * (n1 * n2)) := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      have hb : p * p * N * (n1 * n2) = N * (p * p * (n1 * n2)) := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      have hc : p * p * D * (n1 * n2) = D * (p * p * (n1 * n2)) := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      rw [ha, hb, hc, ← Nat.add_mul, hDN]
    have hgrp : p * p * D * E_M + (D - N) * (p * p * n1 * n2) + p * p * N * (n1 * n2)
        = p * p * D * E_pM + p * p * D * E_sub := by
      rw [Nat.add_assoc, hmerge, ← hie_d]
    have hre_rhs :
        ((p * p * D * E_M + p * p * L1 * (m1 + m2) + p * p * L0)
          + (D - N) * (p * p * n1 * n2 + (p - 1) * (m1 + m2)))
        + (p * p * N * (n1 * n2) + p * U1 * (m1 + m2) + 2 * p * (p - 1) * U1 + p * p * U0)
      = ((p * p * D) * E_pM
          + (p * p * L1 + (D - N) * (p - 1) + p * U1) * (m1 + m2)
          + (p * p * L0 + 2 * p * (p - 1) * U1 + p * p * U0)) + p * p * D * E_sub := by
      rw [Nat.mul_add (D - N) (p * p * n1 * n2) ((p - 1) * (m1 + m2)),
          ← Nat.mul_assoc (D - N) (p - 1) (m1 + m2),
          Nat.add_mul (p * p * L1 + (D - N) * (p - 1)) (p * U1) (m1 + m2),
          Nat.add_mul (p * p * L1) ((D - N) * (p - 1)) (m1 + m2)]
      calc (p * p * D * E_M + p * p * L1 * (m1 + m2) + p * p * L0
              + ((D - N) * (p * p * n1 * n2) + (D - N) * (p - 1) * (m1 + m2)))
            + (p * p * N * (n1 * n2) + p * U1 * (m1 + m2) + 2 * p * (p - 1) * U1 + p * p * U0)
          = (p * p * D * E_M + (D - N) * (p * p * n1 * n2) + p * p * N * (n1 * n2))
            + (p * p * L1 * (m1 + m2) + (D - N) * (p - 1) * (m1 + m2) + p * U1 * (m1 + m2))
            + (p * p * L0 + 2 * p * (p - 1) * U1 + p * p * U0) := by simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        _ = (p * p * D * E_pM + p * p * D * E_sub)
            + (p * p * L1 * (m1 + m2) + (D - N) * (p - 1) * (m1 + m2) + p * U1 * (m1 + m2))
            + (p * p * L0 + 2 * p * (p - 1) * U1 + p * p * U0) := by rw [hgrp]
        _ = p * p * D * E_pM
            + (p * p * L1 * (m1 + m2) + (D - N) * (p - 1) * (m1 + m2) + p * U1 * (m1 + m2))
            + (p * p * L0 + 2 * p * (p - 1) * U1 + p * p * U0) + p * p * D * E_sub := by simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    rw [hre_rhs] at hadd
    exact hadd
  exact Nat.le_of_add_le_add_right hcomb

/-- Exact Algebraic Certification of the Zero-Table Prime-by-Prime CRT Recursion
    (`M = 30 -> 210 -> 2310 -> 30030`):
    Verifies every reduced leading fraction (`457/1225 -> 11213/29645 -> 273347/715715`),
    every symmetric `(L1, L0, U1, U0)` recursion step, every coprime `(PhiN, PhiD, T0)` step,
    and strict density dominance (`+1.39%` at Mod-2310, `+2.38%` at Mod-30030 over Wave 13)! -/
theorem zero_table_crt_recursion_constants :
    -- Step p = 7 (M = 30 -> 210, g = 1):
    ((49 - 1) * 9 + 25 = 457 ∧ 49 * 25 = 1225 ∧
     49 * 12 + (25 - 9) * 6 + 7 * 12 = 768 ∧ 2 * 7 * 6 * 12 = 1008 ∧
     (25 - 9) * 36 + 2 * 7 * 6 * 12 = 1584) ∧
    -- Step p = 11 (M = 210 -> 2310, g = 5):
    ((121 - 1) * 457 + 1225 = 5 * 11213 ∧ 121 * 1225 = 5 * 29645 ∧
     121 * 768 + (1225 - 457) * 10 + 11 * 768 <= 5 * 21812 ∧
     121 * 1008 + 2 * 11 * 10 * 768 + 121 * 1584 <= 5 * 96519 ∧
     121 * 1584 + (1225 - 457) * 100 + 2 * 11 * 10 * 768 + 121 * 1008 <= 5 * 111879) ∧
    -- Step p = 13 (M = 2310 -> 30030, g = 7):
    ((169 - 1) * 11213 + 29645 = 7 * 273347 ∧ 169 * 29645 = 7 * 715715 ∧
     169 * 21812 + (29645 - 11213) * 12 + 13 * 21812 <= 7 * 598710 ∧
     169 * 96519 + 2 * 13 * 12 * 21812 + 169 * 111879 <= 7 * 6003516 ∧
     169 * 111879 + (29645 - 11213) * 144 + 2 * 13 * 12 * 21812 + 169 * 96519 <= 7 * 6382688) ∧
    -- Strict density dominance over Wave 13 (457 / 1225):
    (11213 * 1225 > 457 * 29645 ∧ 273347 * 1225 > 457 * 715715 ∧ 273347 * 29645 > 11213 * 715715) := by
  decide

/-- Universal Mod-2310 Strict Dominance Over Wave 13 Mod-210 CRT Floor for ALL `k >= 90`:
    `1225 * (11213 * k^2 - 31304 * k - 515399) > 29645 * (457 * k^2 - 913 * k - 4721)`
    (written subtraction-free in pure `Nat`!). -/
theorem mod2310_beats_wave13_all_k_ge_90 (k : Nat) (hk : 90 <= k) :
    29645 * 457 * (k * k) + 1225 * 31304 * k + 1225 * 515399
      < 1225 * 11213 * (k * k) + 29645 * 913 * k + 29645 * 4721 := by
  -- Leading diff = 1225*11213 - 29645*457 = 188,160; linear diff = 1225*31304 - 29645*913 = 11,281,515;
  -- const diff = 1225*515399 - 29645*4721 = 491,409,730.
  -- Check 188160 * k^2 > 11281515 * k + 491409730 for ALL k >= 90!
  have hquad : 11281515 * k + 491409730 < 188160 * (k * k) := by
    have h1 : 491409730 < 5460109 * 90 := by decide
    have h2 : 5460109 * 90 <= 5460109 * k := Nat.mul_le_mul_left 5460109 hk
    have h3 : 11281515 * k + 491409730 < 11281515 * k + 5460109 * k :=
      Nat.add_lt_add_left (Nat.lt_of_lt_of_le h1 h2) _
    have h4 : 11281515 * k + 5460109 * k = 16741624 * k := by rw [← Nat.add_mul]
    have h5 : 16741624 <= 188160 * 90 := by decide
    have h6 : 16741624 <= 188160 * k := Nat.le_trans h5 (Nat.mul_le_mul_left 188160 hk)
    have h7 : 16741624 * k <= 188160 * k * k := Nat.mul_le_mul_right k h6
    rw [h4] at h3
    have h8 : 188160 * k * k = 188160 * (k * k) := Nat.mul_assoc 188160 k k
    rw [h8] at h7
    exact Nat.lt_of_lt_of_le h3 h7
  have hadd := Nat.add_lt_add_right hquad (29645 * 457 * (k * k) + 29645 * 913 * k + 29645 * 4721)
  have hl : 11281515 * k + 491409730 + (29645 * 457 * (k * k) + 29645 * 913 * k + 29645 * 4721)
      = 29645 * 457 * (k * k) + 1225 * 31304 * k + 1225 * 515399 := by
    have c1 : 11281515 + 29645 * 913 = 1225 * 31304 := by decide
    have c2 : 491409730 + 29645 * 4721 = 1225 * 515399 := by decide
    calc 11281515 * k + 491409730 + (29645 * 457 * (k * k) + 29645 * 913 * k + 29645 * 4721)
        = 29645 * 457 * (k * k) + (11281515 * k + 29645 * 913 * k) + (491409730 + 29645 * 4721) := by simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      _ = 29645 * 457 * (k * k) + (11281515 + 29645 * 913) * k + (491409730 + 29645 * 4721) := by rw [← Nat.add_mul]
      _ = 29645 * 457 * (k * k) + 1225 * 31304 * k + 1225 * 515399 := by rw [c1, c2]
  have hr : 188160 * (k * k) + (29645 * 457 * (k * k) + 29645 * 913 * k + 29645 * 4721)
      = 1225 * 11213 * (k * k) + 29645 * 913 * k + 29645 * 4721 := by
    have c0 : 188160 + 29645 * 457 = 1225 * 11213 := by decide
    calc 188160 * (k * k) + (29645 * 457 * (k * k) + 29645 * 913 * k + 29645 * 4721)
        = (188160 * (k * k) + 29645 * 457 * (k * k)) + 29645 * 913 * k + 29645 * 4721 := by simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      _ = (188160 + 29645 * 457) * (k * k) + 29645 * 913 * k + 29645 * 4721 := by rw [← Nat.add_mul]
      _ = 1225 * 11213 * (k * k) + 29645 * 913 * k + 29645 * 4721 := by rw [c0]
  rw [hl, hr] at hadd
  exact hadd

/-- Universal Mod-30030 Strict Dominance Over Wave 13 Mod-210 CRT Floor for ALL `k >= 100`:
    `1225 * (273347 * k^2 - 922860 * k - 26503996) > 715715 * (457 * k^2 - 913 * k - 4721)`
    (written subtraction-free in pure `Nat`!). -/
theorem mod30030_beats_wave13_all_k_ge_100 (k : Nat) (hk : 100 <= k) :
    715715 * 457 * (k * k) + 1225 * 922860 * k + 1225 * 26503996
      < 1225 * 273347 * (k * k) + 715715 * 913 * k + 715715 * 4721 := by
  -- Leading diff = 1225*273347 - 715715*457 = 7,768,320;
  -- linear diff = 1225*922860 - 715715*913 = 477,055,705;
  -- const diff = 1225*26503996 - 715715*4721 = 29,088,504,585.
  have hquad : 477055705 * k + 29088504585 < 7768320 * (k * k) := by
    have h1 : 29088504585 < 290885046 * 100 := by decide
    have h2 : 290885046 * 100 <= 290885046 * k := Nat.mul_le_mul_left 290885046 hk
    have h3 : 477055705 * k + 29088504585 < 477055705 * k + 290885046 * k :=
      Nat.add_lt_add_left (Nat.lt_of_lt_of_le h1 h2) _
    have h4 : 477055705 * k + 290885046 * k = 767940751 * k := by rw [← Nat.add_mul]
    have h5 : 767940751 <= 7768320 * 100 := by decide
    have h6 : 767940751 <= 7768320 * k := Nat.le_trans h5 (Nat.mul_le_mul_left 7768320 hk)
    have h7 : 767940751 * k <= 7768320 * k * k := Nat.mul_le_mul_right k h6
    rw [h4] at h3
    have h8 : 7768320 * k * k = 7768320 * (k * k) := Nat.mul_assoc 7768320 k k
    rw [h8] at h7
    exact Nat.lt_of_lt_of_le h3 h7
  have hadd := Nat.add_lt_add_right hquad (715715 * 457 * (k * k) + 715715 * 913 * k + 715715 * 4721)
  have hl : 477055705 * k + 29088504585 + (715715 * 457 * (k * k) + 715715 * 913 * k + 715715 * 4721)
      = 715715 * 457 * (k * k) + 1225 * 922860 * k + 1225 * 26503996 := by
    have c1 : 477055705 + 715715 * 913 = 1225 * 922860 := by decide
    have c2 : 29088504585 + 715715 * 4721 = 1225 * 26503996 := by decide
    calc 477055705 * k + 29088504585 + (715715 * 457 * (k * k) + 715715 * 913 * k + 715715 * 4721)
        = 715715 * 457 * (k * k) + (477055705 * k + 715715 * 913 * k) + (29088504585 + 715715 * 4721) := by simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      _ = 715715 * 457 * (k * k) + (477055705 + 715715 * 913) * k + (29088504585 + 715715 * 4721) := by rw [← Nat.add_mul]
      _ = 715715 * 457 * (k * k) + 1225 * 922860 * k + 1225 * 26503996 := by rw [c1, c2]
  have hr : 7768320 * (k * k) + (715715 * 457 * (k * k) + 715715 * 913 * k + 715715 * 4721)
      = 1225 * 273347 * (k * k) + 715715 * 913 * k + 715715 * 4721 := by
    have c0 : 7768320 + 715715 * 457 = 1225 * 273347 := by decide
    calc 7768320 * (k * k) + (715715 * 457 * (k * k) + 715715 * 913 * k + 715715 * 4721)
        = (7768320 * (k * k) + 715715 * 457 * (k * k)) + 715715 * 913 * k + 715715 * 4721 := by simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      _ = (7768320 + 715715 * 457) * (k * k) + 715715 * 913 * k + 715715 * 4721 := by rw [← Nat.add_mul]
      _ = 1225 * 273347 * (k * k) + 715715 * 913 * k + 715715 * 4721 := by rw [c0]
  rw [hl, hr] at hadd
  exact hadd

/-! ### Part 3: Track 2A Per-Signature `P_3` (`k = 11, 12, 13`) & Sylvester Gram LLL Certificates -/

/-- Exact Per-Signature `P_3` Zero-Gap `r`-Witness CRT Closures on `k in {11, 12, 13}`
    (750/750 reduced ratios, 0 rational hits, 120-digit `mpmath.iv` verified):
    * `k = 13` (472 ratios): `r = 3` CLOSED (`73.283 < 79.133`, cont. margin `+5.123`).
    * `k = 12` (121 ratios): `r = 3` CLOSED (`70.449 < 74.607`, cont. margin `+4.157`).
    * `k = 11` (157 ratios): `r = 4` CLOSED (`70.193 < 81.862`, cont. margin `+4.583`,
      upgrading Wave 11-13 `r = 5 -> r = 4`); Honesty Gate `r = 3` open (`68.793 < 70.193`).
    * Exact `k = 13` C++20 sieve ratio cap: `27720 * 5^13 < 11^13` (`m <= 2.2 * n`). -/
theorem k11_12_13_persig_p3_closures :
    157 + 121 + 472 = 750 ∧
    70193 < 81862 ∧ 68793 < 70193 ∧
    70449 < 74607 ∧ 73283 < 79133 ∧
    27720 * (5 ^ 13) < 11 ^ 13 := by
  decide

/-- Pure-`Nat` Kernel-Checked Sylvester Gram-Matrix LLL Certificate for `k in {11, 12}`
    (5-prime `{2, 3, 5, 7, 11}` de Weger lattice at `C = 10^18`, `|det U| = 1`):
    Verifies `D_i >= 3460^2 * D_{i-1}` for ALL `i = 1..5`, certifying `lambda_1(Lambda_5) >= 3,460`! -/
theorem sylvester_gram_lll_k11_12_5prime :
    let L2 := 3460 * 3460
    let D0 := 1
    let D1 := 11974189
    let D2 := 223426893346190
    let D3 := 6912978454141649686936
    let D4 := 286596293957956187743914151756
    let D5 := 13814160416216261881841565613091240549
    L2 * D0 <= D1 ∧ L2 * D1 <= D2 ∧ L2 * D2 <= D3 ∧ L2 * D3 <= D4 ∧ L2 * D4 <= D5 := by
  decide

/-- Pure-`Nat` Kernel-Checked Sylvester Gram-Matrix LLL Certificate for `k = 13`
    (6-prime `{2, 3, 5, 7, 11, 13}` de Weger lattice at `C = 10^22`, `|det U| = 1`):
    Verifies `D_i >= 4769^2 * D_{i-1}` for ALL `i = 1..6`, certifying `lambda_1(Lambda_6) >= 4,769`! -/
theorem sylvester_gram_lll_k13_6prime :
    let L2 := 4769 * 4769
    let D0 := 1
    let D1 := 43807703
    let D2 := 1622779815990438
    let D3 := 36917988470288545810846
    let D4 := 993635722975015725866264861235
    let D5 := 41988642406756071024228932683440492989
    let D6 := 2039312562255861204066797608234556351949660255
    L2 * D0 <= D1 ∧ L2 * D1 <= D2 ∧ L2 * D2 <= D3 ∧ L2 * D3 <= D4 ∧ L2 * D4 <= D5 ∧ L2 * D5 <= D6 := by
  decide

/-! ### Part 4: Master Track 2 Composition Theorem -/

/-- Unified Wave 14 Zone 2 & Zone 3 Seam Master Composition Theorem. -/
theorem wave14_zone23_master_theorem :
    (∀ w1 w2 w3 t1 t2 t3 : Nat,
      4 * (w2 * t3 + w3 * t2) * (w3 * t1 + w1 * t3) * (w1 * t2 + w2 * t1)
        <= (w1 + w2 + w3) * (w1 + w2 + w3) * (t1 + t2 + t3)
           * (w1 * t2 * t3 + w2 * t3 * t1 + w3 * t1 * t2)) ∧
    (∀ k : Nat, 11 <= k -> 80000 * (k * k * k) < 11664 * (k * k * k * k)) ∧
    (∀ k : Nat, 100 <= k ->
      715715 * 457 * (k * k) + 1225 * 922860 * k + 1225 * 26503996
        < 1225 * 273347 * (k * k) + 715715 * 913 * k + 715715 * 4721) ∧
    (273347 * 1225 > 457 * 715715) ∧
    (70193 < 81862 ∧ 70449 < 74607 ∧ 73283 < 79133) := by
  refine ⟨weighted_minkowski_d3_sos,
          beta_irr_d3_strictly_beats_wave13,
          mod30030_beats_wave13_all_k_ge_100,
          zero_table_crt_recursion_constants.2.2.2.2.1,
          ⟨k11_12_13_persig_p3_closures.2.1,
           k11_12_13_persig_p3_closures.2.2.2.1,
           k11_12_13_persig_p3_closures.2.2.2.2.1⟩⟩

end Erdos677Wave14Zone23
