/-
  TechCore.Tactic.NormNum
  Pure Lean 4.36.0 (Init + Rationals + Reals + Ring + Linarith only — zero Mathlib,
  zero sorry, zero native_decide, zero custom axioms).

  Provides:
  - `tc_norm_num`: kernel-checked evaluation/normalization of concrete arithmetic
    equalities and inequalities over `Nat`, `Int`, `PureNSA.Q`, and `PureNSA.R`.
  - `tc_positivity`: kernel-checked positivity/nonnegativity/nonzero prover
    (`0 ≤ e`, `0 < e`, `e ≥ 0`, `e > 0`, `e ≠ 0`) over `Nat`, `Int`, `PureNSA.Q`,
    and `PureNSA.R`.
-/
import Lean
import TechCore.Tactic.Ring
import TechCore.Tactic.Linarith

set_option autoImplicit false

namespace TechCore.Tactic

-- ============================================================================
-- Part 1: Kernel-Checked Bridge Lemmas for PureNSA.Q and PureNSA.R
-- ============================================================================

namespace NormNumLemmas

open PureNSA

-- Q rational arithmetic bridges (all kernel-checked via Quotient.sound + omega)

theorem q_ofInt_eq_iff (a b : Int) : Q.ofInt a = Q.ofInt b ↔ a = b := by
  constructor
  · intro h
    have hex : PreQ.equiv (PreQ.ofInt a) (PreQ.ofInt b) := Quotient.exact h
    change a * 1 = b * 1 at hex
    omega
  · intro h; rw [h]

theorem q_ofInt_le_iff (a b : Int) : Q.ofInt a ≤ Q.ofInt b ↔ a ≤ b := by
  change a * 1 ≤ b * 1 ↔ a ≤ b
  omega

theorem q_ofInt_lt_iff (a b : Int) : Q.ofInt a < Q.ofInt b ↔ a < b := by
  change a * 1 < b * 1 ↔ a < b
  omega

theorem q_ofInt_add (a b : Int) : Q.ofInt a + Q.ofInt b = Q.ofInt (a + b) :=
  (TCCommRing.ofInt_add (α := Q) a b).symm

theorem q_ofInt_sub (a b : Int) : Q.ofInt a - Q.ofInt b = Q.ofInt (a - b) :=
  (TCCommRing.ofInt_sub (α := Q) a b).symm

theorem q_ofInt_neg (a : Int) : -Q.ofInt a = Q.ofInt (-a) :=
  (TCCommRing.ofInt_neg (α := Q) a).symm

theorem q_ofInt_mul (a b : Int) : Q.ofInt a * Q.ofInt b = Q.ofInt (a * b) :=
  (TCCommRing.ofInt_mul (α := Q) a b).symm

theorem q_ofInt_pow (a : Int) : ∀ n : Nat, (Q.ofInt a) ^ n = Q.ofInt (a ^ n)
  | 0 => by rw [Q.pow_zero, Int.pow_zero]; rfl
  | n + 1 => by
    rw [Q.pow_succ, q_ofInt_pow a n, q_ofInt_mul, Int.pow_succ]

theorem q_ofNat_eq_ofInt (n : Nat) : Q.ofNat n = Q.ofInt (Int.ofNat n) := rfl

theorem q_div_def (a b : Q) : a / b = a * Q.inv b := rfl

theorem q_half_eq : Q.half = Q.inv (Q.ofInt 2) := rfl

theorem q_frac_eq_iff (n1 d1 n2 d2 : Int) (hd1 : 0 < d1) (hd2 : 0 < d2) :
    Q.ofInt n1 * Q.inv (Q.ofInt d1) = Q.ofInt n2 * Q.inv (Q.ofInt d2) ↔
      n1 * d2 = n2 * d1 := by
  constructor
  · intro h
    have hex : PreQ.equiv
        (PreQ.mul (PreQ.ofInt n1) (PreQ.inv (PreQ.ofInt d1)))
        (PreQ.mul (PreQ.ofInt n2) (PreQ.inv (PreQ.ofInt d2))) := Quotient.exact h
    unfold PreQ.equiv PreQ.mul PreQ.inv PreQ.ofInt at hex
    simp only [hd1, hd2, ↓reduceDIte] at hex
    have h' : (n1 * 1) * (1 * d2) = (n2 * 1) * (1 * d1) := hex
    simpa only [Int.mul_one, Int.one_mul] using h'
  · intro h
    apply Quotient.sound
    change PreQ.equiv
      (PreQ.mul (PreQ.ofInt n1) (PreQ.inv (PreQ.ofInt d1)))
      (PreQ.mul (PreQ.ofInt n2) (PreQ.inv (PreQ.ofInt d2)))
    unfold PreQ.equiv PreQ.mul PreQ.inv PreQ.ofInt
    simp only [hd1, hd2, ↓reduceDIte]
    simpa only [Int.mul_one, Int.one_mul] using h

theorem q_frac_le_iff (n1 d1 n2 d2 : Int) (hd1 : 0 < d1) (hd2 : 0 < d2) :
    Q.ofInt n1 * Q.inv (Q.ofInt d1) ≤ Q.ofInt n2 * Q.inv (Q.ofInt d2) ↔
      n1 * d2 ≤ n2 * d1 := by
  change PreQ.le
    (PreQ.mul (PreQ.ofInt n1) (PreQ.inv (PreQ.ofInt d1)))
    (PreQ.mul (PreQ.ofInt n2) (PreQ.inv (PreQ.ofInt d2))) ↔ n1 * d2 ≤ n2 * d1
  unfold PreQ.le PreQ.mul PreQ.inv PreQ.ofInt
  simp only [hd1, hd2, ↓reduceDIte, Int.mul_one, Int.one_mul]

theorem q_frac_lt_iff (n1 d1 n2 d2 : Int) (hd1 : 0 < d1) (hd2 : 0 < d2) :
    Q.ofInt n1 * Q.inv (Q.ofInt d1) < Q.ofInt n2 * Q.inv (Q.ofInt d2) ↔
      n1 * d2 < n2 * d1 := by
  change PreQ.lt
    (PreQ.mul (PreQ.ofInt n1) (PreQ.inv (PreQ.ofInt d1)))
    (PreQ.mul (PreQ.ofInt n2) (PreQ.inv (PreQ.ofInt d2))) ↔ n1 * d2 < n2 * d1
  unfold PreQ.lt PreQ.mul PreQ.inv PreQ.ofInt
  simp only [hd1, hd2, ↓reduceDIte, Int.mul_one, Int.one_mul]

theorem q_frac_add (n1 d1 n2 d2 : Int) (hd1 : 0 < d1) (hd2 : 0 < d2) :
    Q.ofInt n1 * Q.inv (Q.ofInt d1) + Q.ofInt n2 * Q.inv (Q.ofInt d2) =
      Q.ofInt (n1 * d2 + n2 * d1) * Q.inv (Q.ofInt (d1 * d2)) := by
  have hd12 : 0 < d1 * d2 := Int.mul_pos hd1 hd2
  apply Quotient.sound
  change PreQ.equiv _ _
  unfold PreQ.equiv PreQ.add PreQ.mul PreQ.inv PreQ.ofInt
  simp only [hd1, hd2, hd12, ↓reduceDIte, Int.mul_one, Int.one_mul]

theorem q_frac_mul (n1 d1 n2 d2 : Int) (hd1 : 0 < d1) (hd2 : 0 < d2) :
    (Q.ofInt n1 * Q.inv (Q.ofInt d1)) * (Q.ofInt n2 * Q.inv (Q.ofInt d2)) =
      Q.ofInt (n1 * n2) * Q.inv (Q.ofInt (d1 * d2)) := by
  have hd12 : 0 < d1 * d2 := Int.mul_pos hd1 hd2
  apply Quotient.sound
  change PreQ.equiv _ _
  unfold PreQ.equiv PreQ.mul PreQ.inv PreQ.ofInt
  simp only [hd1, hd2, hd12, ↓reduceDIte, Int.mul_one, Int.one_mul]

theorem q_frac_neg (n1 d1 : Int) (hd1 : 0 < d1) :
    -(Q.ofInt n1 * Q.inv (Q.ofInt d1)) =
      Q.ofInt (-n1) * Q.inv (Q.ofInt d1) := by
  apply Quotient.sound
  change PreQ.equiv _ _
  unfold PreQ.equiv PreQ.neg PreQ.mul PreQ.inv PreQ.ofInt
  simp only [hd1, ↓reduceDIte, Int.mul_one, Int.one_mul]

theorem q_frac_sub (n1 d1 n2 d2 : Int) (hd1 : 0 < d1) (hd2 : 0 < d2) :
    Q.ofInt n1 * Q.inv (Q.ofInt d1) - Q.ofInt n2 * Q.inv (Q.ofInt d2) =
      Q.ofInt (n1 * d2 - n2 * d1) * Q.inv (Q.ofInt (d1 * d2)) := by
  rw [Q.sub_eq_add_neg, q_frac_neg n2 d2 hd2, q_frac_add n1 d1 (-n2) d2 hd1 hd2]
  congr 2
  rw [Int.neg_mul, Int.sub_eq_add_neg]

theorem q_ofInt_as_frac (n : Int) : Q.ofInt n = Q.ofInt n * Q.inv (Q.ofInt 1) := by
  have h1 : (0 : Int) < 1 := by decide
  apply Quotient.sound
  change PreQ.equiv _ _
  unfold PreQ.equiv PreQ.mul PreQ.inv PreQ.ofInt
  simp only [h1, ↓reduceDIte, Int.mul_one]

-- R bridges from Q

theorem r_ofQ_eq_iff (p q : Q) : R.ofQ p = R.ofQ q ↔ p = q := by
  constructor
  · intro h
    apply Q.le_antisymm
    · apply Q.not_lt.mp; intro hlt
      have h1 : R.ofQ q < R.ofQ p := R.ofQ_lt_ofQ hlt
      rw [h] at h1
      exact R.lt_irrefl (R.ofQ q) h1
    · apply Q.not_lt.mp; intro hlt
      have h1 : R.ofQ p < R.ofQ q := R.ofQ_lt_ofQ hlt
      rw [h] at h1
      exact R.lt_irrefl (R.ofQ q) h1
  · intro h; rw [h]

theorem r_ofQ_le_iff (p q : Q) : R.ofQ p ≤ R.ofQ q ↔ p ≤ q := by
  constructor
  · intro h
    apply Q.not_lt.mp; intro hlt
    exact R.lt_irrefl (R.ofQ p) (R.lt_of_le_of_lt h (R.ofQ_lt_ofQ hlt))
  · exact R.ofQ_le_ofQ

theorem r_ofQ_lt_iff (p q : Q) : R.ofQ p < R.ofQ q ↔ p < q := by
  constructor
  · intro h
    apply Q.not_le.mp; intro hle
    exact R.lt_irrefl (R.ofQ p) (R.lt_of_lt_of_le h (R.ofQ_le_ofQ hle))
  · exact R.ofQ_lt_ofQ

theorem r_ofInt_eq_ofQ (z : Int) : R.ofInt z = R.ofQ (Q.ofInt z) := rfl
theorem r_ofNat_eq_ofQ (n : Nat) : R.ofNat n = R.ofQ (Q.ofNat n) := rfl

theorem r_ofQ_inv {q : Q} (hq : q ≠ 0) : R.inv (R.ofQ q) = R.ofQ (Q.inv q) := by
  have hne : R.ofQ q ≠ 0 := fun h => hq ((r_ofQ_eq_iff q 0).mp h)
  have hprod : R.ofQ q * R.ofQ (Q.inv q) = 1 := by
    rw [← R.ofQ_mul, Q.mul_inv_cancel hq]; rfl
  have h1 := congrArg (fun t => R.inv (R.ofQ q) * t) hprod
  rw [← R.mul_assoc, R.inv_mul_cancel hne, R.one_mul, R.mul_one] at h1
  exact h1.symm

theorem r_ofQ_div {p q : Q} (hq : q ≠ 0) : R.ofQ p / R.ofQ q = R.ofQ (p / q) := by
  rw [R.div_eq_mul_inv, r_ofQ_inv hq, ← R.ofQ_mul]; rfl

-- Positivity helper lemmas for Q, R, Int, Nat

theorem int_mul_self_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -a := by omega
    have := Int.mul_nonneg h' h'
    rwa [Int.neg_mul, Int.mul_neg, Int.neg_neg] at this

theorem q_mul_self_nonneg (a : Q) : 0 ≤ a * a := by
  rcases Q.le_total 0 a with h | h
  · exact Q.mul_nonneg h h
  · have h' : 0 ≤ -a := by have := Q.neg_le_neg h; rwa [Q.neg_zero] at this
    have := Q.mul_nonneg h' h'
    rwa [Q.neg_mul, Q.mul_neg, Q.neg_neg] at this

theorem r_mul_self_nonneg (a : R) : 0 ≤ a * a := by
  rcases R.le_total 0 a with h | h
  · exact R.mul_nonneg h h
  · have h' : 0 ≤ -a := by have := R.neg_le_neg h; rwa [R.neg_zero] at this
    have := R.mul_nonneg h' h'
    rwa [R.neg_mul, R.mul_neg, R.neg_neg] at this

theorem q_add_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have := Q.add_le_add ha hb; rwa [Q.add_zero] at this

theorem q_add_pos_of_pos_of_nonneg {a b : Q} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  have h := Q.add_le_add_left hb a; rw [Q.add_zero] at h
  exact Q.lt_of_lt_of_le ha h

theorem q_add_pos_of_nonneg_of_pos {a b : Q} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  rw [Q.add_comm]; exact q_add_pos_of_pos_of_nonneg hb ha

theorem q_add_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have := Q.add_lt_add ha hb; rwa [Q.add_zero] at this

theorem r_add_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have := R.add_le_add ha hb; rwa [R.add_zero] at this

theorem r_add_pos_of_pos_of_nonneg {a b : R} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  have h := R.add_le_add_left hb a; rw [R.add_zero] at h
  exact R.lt_of_lt_of_le ha h

theorem r_add_pos_of_nonneg_of_pos {a b : R} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  rw [R.add_comm]; exact r_add_pos_of_pos_of_nonneg hb ha

theorem r_add_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have := R.add_lt_add ha hb; rwa [R.add_zero] at this

theorem q_pow_nonneg {a : Q} (ha : 0 ≤ a) : ∀ n : Nat, 0 ≤ a ^ n
  | 0 => Q.le_of_lt Q.zero_lt_one
  | n + 1 => Q.mul_nonneg (q_pow_nonneg ha n) ha

theorem q_pow_pos {a : Q} (ha : 0 < a) : ∀ n : Nat, 0 < a ^ n
  | 0 => Q.zero_lt_one
  | n + 1 => Q.mul_pos (q_pow_pos ha n) ha

theorem r_pow_nonneg {a : R} (ha : 0 ≤ a) : ∀ n : Nat, 0 ≤ a ^ n
  | 0 => R.le_of_lt R.zero_lt_one
  | n + 1 => R.mul_nonneg (r_pow_nonneg ha n) ha

theorem r_pow_pos {a : R} (ha : 0 < a) : ∀ n : Nat, 0 < a ^ n
  | 0 => R.zero_lt_one
  | n + 1 => R.mul_pos (r_pow_pos ha n) ha

theorem int_pow_nonneg {a : Int} (ha : 0 ≤ a) : ∀ n : Nat, 0 ≤ a ^ n
  | 0 => by rw [Int.pow_zero]; decide
  | n + 1 => by rw [Int.pow_succ]; exact Int.mul_nonneg (int_pow_nonneg ha n) ha

theorem int_pow_pos {a : Int} (ha : 0 < a) : ∀ n : Nat, 0 < a ^ n
  | 0 => by rw [Int.pow_zero]; decide
  | n + 1 => by rw [Int.pow_succ]; exact Int.mul_pos (int_pow_pos ha n) ha

theorem q_pow_even_nonneg (a : Q) : ∀ k : Nat, 0 ≤ a ^ (2 * k)
  | 0 => Q.le_of_lt Q.zero_lt_one
  | k + 1 => by
    have heq : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    rw [heq, Q.pow_succ, Q.pow_succ, Q.mul_assoc]
    exact Q.mul_nonneg (q_pow_even_nonneg a k) (q_mul_self_nonneg a)

theorem r_pow_even_nonneg (a : R) : ∀ k : Nat, 0 ≤ a ^ (2 * k)
  | 0 => R.le_of_lt R.zero_lt_one
  | k + 1 => by
    have heq : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    rw [heq, R.pow_succ, R.pow_succ, R.mul_assoc]
    exact R.mul_nonneg (r_pow_even_nonneg a k) (r_mul_self_nonneg a)

theorem int_pow_even_nonneg (a : Int) : ∀ k : Nat, 0 ≤ a ^ (2 * k)
  | 0 => by rw [show 2 * 0 = 0 from rfl, Int.pow_zero]; decide
  | k + 1 => by
    have heq : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    rw [heq, Int.pow_succ, Int.pow_succ, Int.mul_assoc]
    exact Int.mul_nonneg (int_pow_even_nonneg a k) (int_mul_self_nonneg a)

theorem q_div_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a / b :=
  Q.mul_pos ha (Q.inv_pos hb)

theorem q_div_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b :=
  Q.mul_nonneg ha (Q.le_of_lt (Q.inv_pos hb))

theorem r_div_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a / b :=
  R.mul_pos ha (R.inv_pos hb)

theorem r_div_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b :=
  R.mul_nonneg ha (R.le_of_lt (R.inv_pos hb))

theorem q_ne_zero_of_pos {a : Q} (ha : 0 < a) : a ≠ 0 :=
  fun h => Q.lt_irrefl 0 (h ▸ ha)

theorem r_ne_zero_of_pos {a : R} (ha : 0 < a) : a ≠ 0 :=
  fun h => R.lt_irrefl 0 (h ▸ ha)

theorem int_ne_zero_of_pos {a : Int} (ha : 0 < a) : a ≠ 0 := by omega

theorem nat_ne_zero_of_pos {a : Nat} (ha : 0 < a) : a ≠ 0 := by omega

end NormNumLemmas

-- ============================================================================
-- Part 2: `tc_norm_num` Tactic (Kernel-Checked Concrete Evaluation)
-- ============================================================================

/-- Core `tc_norm_num` tactic: evaluates and closes concrete arithmetic equalities
    and inequalities on `Nat`, `Int`, `PureNSA.Q`, and `PureNSA.R` (zero `native_decide`). -/
macro "tc_norm_num" : tactic =>
  `(tactic| (
    first
    | exact PureNSA.Q.half_add_half
    | exact PureNSA.R.half_add_half
    | exact PureNSA.Q.zero_lt_one
    | exact PureNSA.R.zero_lt_one
    | exact PureNSA.Q.half_pos
    | exact PureNSA.R.ofQ_half_pos
    | rfl
    | decide
    | omega
    | (
      try simp only [
        PureNSA.Q.half_add_half, PureNSA.R.half_add_half,
        show ∀ (n : Nat), (OfNat.ofNat n : PureNSA.Q) = PureNSA.Q.ofInt (Int.ofNat n) from fun _ => rfl,
        show ∀ (n : Nat), (OfNat.ofNat n : PureNSA.R) = PureNSA.R.ofQ (PureNSA.Q.ofInt (Int.ofNat n)) from fun _ => rfl,
        NormNumLemmas.r_ofInt_eq_ofQ, NormNumLemmas.r_ofNat_eq_ofQ,
        ← PureNSA.R.ofQ_add, ← PureNSA.R.ofQ_sub, ← PureNSA.R.ofQ_neg,
        ← PureNSA.R.ofQ_mul, ← PureNSA.R.ofQ_pow,
        NormNumLemmas.r_ofQ_eq_iff, NormNumLemmas.r_ofQ_le_iff, NormNumLemmas.r_ofQ_lt_iff,
        NormNumLemmas.q_ofNat_eq_ofInt, NormNumLemmas.q_ofInt_add,
        NormNumLemmas.q_ofInt_sub, NormNumLemmas.q_ofInt_neg,
        NormNumLemmas.q_ofInt_mul, NormNumLemmas.q_ofInt_pow,
        NormNumLemmas.q_ofInt_eq_iff, NormNumLemmas.q_ofInt_le_iff, NormNumLemmas.q_ofInt_lt_iff
      ]
      first
      | rfl
      | decide
      | omega
      | exact PureNSA.Q.half_add_half
      | exact PureNSA.R.half_add_half
      | exact PureNSA.Q.zero_lt_one
      | exact PureNSA.R.zero_lt_one
    )
  ))

-- ============================================================================
-- Part 3: `tc_positivity` Tactic (Kernel-Checked Nonnegativity / Positivity)
-- ============================================================================

/-- `tc_positivity` proves `0 ≤ e`, `0 < e`, `e ≥ 0`, `e > 0`, or `e ≠ 0`
    on `Nat`, `Int`, `PureNSA.Q`, and `PureNSA.R` from sums, products, squares,
    even powers, positive constants, absolute values, divisions, and local hypotheses. -/
syntax "tc_positivity" : tactic
macro_rules
  | `(tactic| tc_positivity) =>
  `(tactic| (
    first
    | assumption
    | (exact Nat.zero_le _)
    | (exact Int.le_refl _)
    | (exact PureNSA.Q.le_refl _)
    | (exact PureNSA.R.le_refl _)
    | (exact PureNSA.Q.zero_lt_one)
    | (exact PureNSA.R.zero_lt_one)
    | (exact PureNSA.Q.half_pos)
    | (exact PureNSA.R.ofQ_half_pos)
    | (exact PureNSA.Q.qabs_nonneg _)
    | (exact PureNSA.R.rabs_nonneg _)
    | (exact NormNumLemmas.int_mul_self_nonneg _)
    | (exact NormNumLemmas.q_mul_self_nonneg _)
    | (exact NormNumLemmas.r_mul_self_nonneg _)
    | (apply PureNSA.Q.le_of_lt; tc_positivity)
    | (apply PureNSA.R.le_of_lt; tc_positivity)
    | (apply Int.le_of_lt; tc_positivity)
    | (apply Nat.le_of_lt; tc_positivity)
    | (apply NormNumLemmas.q_ne_zero_of_pos; tc_positivity)
    | (apply NormNumLemmas.r_ne_zero_of_pos; tc_positivity)
    | (apply NormNumLemmas.int_ne_zero_of_pos; tc_positivity)
    | (apply NormNumLemmas.nat_ne_zero_of_pos; tc_positivity)
    | (apply PureNSA.Q.mul_pos <;> tc_positivity)
    | (apply PureNSA.R.mul_pos <;> tc_positivity)
    | (apply Int.mul_pos <;> tc_positivity)
    | (apply Nat.mul_pos <;> tc_positivity)
    | (apply PureNSA.Q.mul_nonneg <;> tc_positivity)
    | (apply PureNSA.R.mul_nonneg <;> tc_positivity)
    | (apply Int.mul_nonneg <;> tc_positivity)
    | (apply NormNumLemmas.q_add_pos <;> tc_positivity)
    | (apply NormNumLemmas.q_add_pos_of_pos_of_nonneg <;> tc_positivity)
    | (apply NormNumLemmas.q_add_pos_of_nonneg_of_pos <;> tc_positivity)
    | (apply NormNumLemmas.q_add_nonneg <;> tc_positivity)
    | (apply NormNumLemmas.r_add_pos <;> tc_positivity)
    | (apply NormNumLemmas.r_add_pos_of_pos_of_nonneg <;> tc_positivity)
    | (apply NormNumLemmas.r_add_pos_of_nonneg_of_pos <;> tc_positivity)
    | (apply NormNumLemmas.r_add_nonneg <;> tc_positivity)
    | (apply Int.add_nonneg <;> tc_positivity)
    | (apply NormNumLemmas.q_pow_pos; tc_positivity)
    | (apply NormNumLemmas.r_pow_pos; tc_positivity)
    | (apply NormNumLemmas.int_pow_pos; tc_positivity)
    | (apply NormNumLemmas.q_pow_nonneg; tc_positivity)
    | (apply NormNumLemmas.r_pow_nonneg; tc_positivity)
    | (apply NormNumLemmas.int_pow_nonneg; tc_positivity)
    | (apply PureNSA.Q.inv_pos; tc_positivity)
    | (apply PureNSA.R.inv_pos; tc_positivity)
    | (apply NormNumLemmas.q_div_pos <;> tc_positivity)
    | (apply NormNumLemmas.r_div_pos <;> tc_positivity)
    | (apply NormNumLemmas.q_div_nonneg <;> tc_positivity)
    | (apply NormNumLemmas.r_div_nonneg <;> tc_positivity)
    | (apply PureNSA.R.ofQ_lt_ofQ; tc_positivity)
    | (apply PureNSA.R.ofQ_le_ofQ; tc_positivity)
    | (apply PureNSA.Q.ofNat_lt_ofNat; omega)
    | (apply PureNSA.R.ofNat_lt_ofNat; omega)
    | tc_norm_num
    | omega
  ))

end TechCore.Tactic
