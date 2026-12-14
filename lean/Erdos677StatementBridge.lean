/-
  Erdos Problem #677 -- Pure-Init Statement Bridge & Base Closure

  Author: Ethan Cheung (@Ethan-prog-netizen)
  Toolchain: leanprover/lean4:v4.14.0 (pure Init-only: 0 imports, 0 warnings,
             0 sorry, 0 axiom, 0 native_decide, 0 Classical.choice, 0 Quot.sound --
             every theorem depends strictly on [] or [propext]).

  Establishes the exact definitional equivalence between the recursive block LCM
  `blockLcm n k := lcm(n+1, ..., n+k)` and the list-fold LCM over
  `[n+1, n+2, ..., n+k]`, matching the official statement of Erdos Problem #677
  (erdosproblems.com/677; Google DeepMind Formal Conjectures):
    For all k >= 1 and all m >= n + k, M(m, k) != M(n, k).
-/

namespace Erdos677StatementBridge

/-- Recursive definition of M(n, k) = lcm(n + 1, ..., n + k). -/
def blockLcm (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => Nat.lcm (blockLcm n k) (n + k + 1)

/-- Explicit list [n + 1, n + 2, ..., n + k]. -/
def blockList (n : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => blockList n k ++ [n + k + 1]

/-- Left-fold LCM over a list of natural numbers. -/
def listLcm (xs : List Nat) : Nat :=
  xs.foldl Nat.lcm 1

private theorem foldl_lcm_append (init : Nat) (xs ys : List Nat) :
    (xs ++ ys).foldl Nat.lcm init = ys.foldl Nat.lcm (xs.foldl Nat.lcm init) := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih => exact ih (Nat.lcm init x)

/-- Exact equivalence: recursive `blockLcm n k` equals `listLcm [n+1, ..., n+k]`. -/
theorem blockLcm_eq_listLcm (n k : Nat) :
    blockLcm n k = listLcm (blockList n k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold blockLcm blockList listLcm
    rw [foldl_lcm_append]
    unfold listLcm at ih
    rw [← ih]
    rfl

/-- Official statement of Erdos Problem #677 (disjoint blocks, m >= n + k). -/
def Erdos677Conjecture : Prop :=
  ∀ (k m n : Nat), 1 ≤ k → n + k ≤ m → blockLcm m k ≠ blockLcm n k

/-- Symmetry/formulation equivalence matching M(m, k) != M(n, k) <-> L_k(m) != L_k(n). -/
theorem erdos677_statement_iff :
    Erdos677Conjecture ↔
      (∀ (k m n : Nat), 1 ≤ k → n + k ≤ m →
        listLcm (blockList m k) ≠ listLcm (blockList n k)) := by
  constructor
  · intro h k m n hk hmn
    rw [← blockLcm_eq_listLcm, ← blockLcm_eq_listLcm]
    exact h k m n hk hmn
  · intro h k m n hk hmn
    rw [blockLcm_eq_listLcm, blockLcm_eq_listLcm]
    exact h k m n hk hmn

/-- Base case k = 1: M(n, 1) = n + 1. -/
theorem blockLcm_one (n : Nat) : blockLcm n 1 = n + 1 := by
  unfold blockLcm blockLcm
  exact Nat.lcm_one_left (n + 1)

/-- Base case k = 1: M(m, 1) != M(n, 1) for m >= n + 1. -/
theorem erdos677_k1 (m n : Nat) (h : n + 1 ≤ m) :
    blockLcm m 1 ≠ blockLcm n 1 := by
  rw [blockLcm_one, blockLcm_one]
  exact Nat.ne_of_gt (Nat.add_lt_add_right h 1)

/-- Consecutive natural numbers are coprime: gcd(a, a + 1) = 1. -/
theorem gcd_succ_self (a : Nat) : Nat.gcd a (a + 1) = 1 := by
  rw [Nat.gcd_rec]
  cases a with
  | zero => rfl
  | succ b =>
    have hlt : 1 < b + 1 + 1 := Nat.succ_lt_succ (Nat.zero_lt_succ b)
    cases b with
    | zero => rfl
    | succ c =>
      have h1 : 1 < c + 2 := Nat.succ_lt_succ (Nat.zero_lt_succ c)
      have hmod : (c + 2 + 1) % (c + 2) = 1 := by
        rw [Nat.add_comm (c + 2) 1, Nat.add_mod_right, Nat.mod_eq_of_lt h1]
      rw [hmod]
      exact Nat.gcd_one_left (c + 2)

/-- Base case k = 2: M(n, 2) = (n + 1) * (n + 2). -/
theorem blockLcm_two (n : Nat) : blockLcm n 2 = (n + 1) * (n + 2) := by
  unfold blockLcm
  rw [blockLcm_one]
  unfold Nat.lcm
  rw [gcd_succ_self (n + 1), Nat.div_one]

/-- Base case k = 2: M(m, 2) != M(n, 2) for m >= n + 2. -/
theorem erdos677_k2 (m n : Nat) (h : n + 2 ≤ m) :
    blockLcm m 2 ≠ blockLcm n 2 := by
  rw [blockLcm_two, blockLcm_two]
  have hlt_nm : n < m := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_succ (n + 1))) h
  have h1 : n + 1 < m + 1 := Nat.add_lt_add_right hlt_nm 1
  have h2 : n + 2 < m + 2 := Nat.add_lt_add_right hlt_nm 2
  have hpos : 0 < n + 2 := Nat.zero_lt_succ (n + 1)
  have hprod : (n + 1) * (n + 2) < (m + 1) * (m + 2) :=
    Nat.lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right h1 hpos)
      (Nat.mul_le_mul_left (m + 1) (Nat.le_of_lt h2))
  exact Nat.ne_of_gt hprod

#print axioms blockLcm_eq_listLcm
#print axioms erdos677_statement_iff
#print axioms blockLcm_one
#print axioms erdos677_k1
#print axioms gcd_succ_self
#print axioms blockLcm_two
#print axioms erdos677_k2

end Erdos677StatementBridge
