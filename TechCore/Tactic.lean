/-
  TechCore.Tactic
  Zero-Mathlib Lightweight Automation Tactics Suite (Epic Issue #101, Phase 1 / Tier 2)
  Pure Lean 4.36.0 (`Init` + `PureNSA.Q` + `PureNSA.R`, zero Mathlib, zero sorry,
  zero native_decide, zero custom axioms).

  Exports:
  - `tc_ring`       (TechCore.Tactic.Ring)     — reflective commutative ring normalizer
  - `tc_linarith`   (TechCore.Tactic.Linarith) — Fourier-Motzkin linear inequality solver
  - `tc_norm_num`   (TechCore.Tactic.NormNum)  — kernel-checked concrete arithmetic evaluator
  - `tc_positivity` (TechCore.Tactic.NormNum)  — kernel-checked positivity/nonnegativity prover
-/
import TechCore.Tactic.Ring
import TechCore.Tactic.Linarith
import TechCore.Tactic.NormNum

set_option autoImplicit false

namespace TechCore.Tactic.Examples

open PureNSA

-- ============================================================================
-- 1. `tc_ring` verified examples (Nat, Int, PureNSA.Q, PureNSA.R)
-- ============================================================================

theorem ring_nat_add_comm (a b : Nat) : a + b = b + a := by tc_ring
theorem ring_nat_distrib (a b c : Nat) : (a + b) * c = a * c + b * c := by tc_ring
theorem ring_nat_sq_expand (a b : Nat) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by tc_ring

theorem ring_int_diff_sq (a b : Int) : (a + b) * (a - b) = a * a - b * b := by tc_ring
theorem ring_int_cube_expand (a b : Int) :
    (a + b) ^ 3 = a ^ 3 + 3 * a ^ 2 * b + 3 * a * b ^ 2 + b ^ 3 := by tc_ring
theorem ring_int_rearrange (x y z : Int) :
    (x - y) * (y - z) + (y - z) * (z - x) + (z - x) * (x - y) =
      -(x * x + y * y + z * z) + x * y + y * z + z * x := by tc_ring

theorem ring_q_diff_sq (a b : Q) : (a + b) * (a - b) = a * a - b * b := by tc_ring
theorem ring_q_cube_expand (a b : Q) :
    (a + b) ^ 3 = a ^ 3 + 3 * a ^ 2 * b + 3 * a * b ^ 2 + b ^ 3 := by tc_ring
theorem ring_q_cancel (a b : Q) : (a + b) - a = b := by tc_ring

theorem ring_r_diff_sq (a b : R) : (a + b) * (a - b) = a * a - b * b := by tc_ring
theorem ring_r_cube_expand (a b : R) :
    (a + b) ^ 3 = a ^ 3 + 3 * a ^ 2 * b + 3 * a * b ^ 2 + b ^ 3 := by tc_ring
theorem ring_r_mul_swap (a b c d : R) :
    (a * b) * (c * d) = (a * c) * (b * d) := by tc_ring
theorem ring_r_binom_sub (x y : R) :
    (x - y) ^ 2 = x ^ 2 - 2 * x * y + y ^ 2 := by tc_ring

-- ============================================================================
-- 2. `tc_linarith` verified examples (Int, PureNSA.Q, PureNSA.R)
-- ============================================================================

theorem linarith_int_trans {a b c : Int} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  tc_linarith

theorem linarith_int_combo {x y : Int} (h1 : 2 * x + y ≤ 5) (h2 : x ≥ 1) : y ≤ 3 := by
  tc_linarith

theorem linarith_int_contra {x : Int} (h1 : x < 0) (h2 : 0 ≤ x) : False := by
  tc_linarith

theorem linarith_q_trans {a b c : Q} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  tc_linarith

theorem linarith_q_combo {x y : Q} (h1 : 2 * x + y ≤ 5) (h2 : x ≥ 1) : y ≤ 3 := by
  tc_linarith

theorem linarith_q_weighted {a b c : Q}
    (h1 : a + b ≤ 4) (h2 : b + c ≤ 6) (h3 : a + c ≤ 8) :
    a + b + c ≤ 9 := by
  tc_linarith

theorem linarith_r_trans {a b c : R} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  tc_linarith

theorem linarith_r_combo {x y : R} (h1 : 2 * x + y ≤ 5) (h2 : x ≥ 1) : y ≤ 3 := by
  tc_linarith

theorem linarith_r_weighted {a b c : R}
    (h1 : a + b ≤ 4) (h2 : b + c ≤ 6) (h3 : a + c ≤ 8) :
    a + b + c ≤ 9 := by
  tc_linarith

theorem linarith_r_eq_of_le {x y : R} (h1 : x ≤ y) (h2 : y ≤ x) : x = y := by
  tc_linarith

-- ============================================================================
-- 3. `tc_norm_num` verified examples (Nat, Int, PureNSA.Q, PureNSA.R)
-- ============================================================================

theorem norm_num_nat_add : (17 : Nat) + 25 = 42 := by tc_norm_num
theorem norm_num_nat_pow : (2 : Nat) ^ 10 = 1024 := by tc_norm_num
theorem norm_num_nat_lt : (3 : Nat) * 4 < 13 := by tc_norm_num

theorem norm_num_int_arith : (3 : Int) * (7 - 12) + 5 = -10 := by tc_norm_num
theorem norm_num_int_pow : (-2 : Int) ^ 5 = -32 := by tc_norm_num
theorem norm_num_int_le : (-5 : Int) ≤ 2 := by tc_norm_num

theorem norm_num_q_add : (2 : Q) + 3 = 5 := by tc_norm_num
theorem norm_num_q_mul_sub : (4 : Q) * 3 - 5 = 7 := by tc_norm_num
theorem norm_num_q_lt : (1 : Q) < 3 := by tc_norm_num
theorem norm_num_q_half : Q.half + Q.half = 1 := by tc_norm_num

theorem norm_num_r_add : (2 : R) + 3 = 5 := by tc_norm_num
theorem norm_num_r_pow : (3 : R) ^ 3 = 27 := by tc_norm_num
theorem norm_num_r_lt : (2 : R) < 5 := by tc_norm_num
theorem norm_num_r_half : R.ofQ Q.half + R.ofQ Q.half = 1 := by tc_norm_num

-- ============================================================================
-- 4. `tc_positivity` verified examples (Nat, Int, PureNSA.Q, PureNSA.R)
-- ============================================================================

theorem positivity_nat_add (a b : Nat) : 0 ≤ a + b := by tc_positivity
theorem positivity_int_sq (a : Int) : 0 ≤ a * a := by tc_positivity
theorem positivity_q_one : (0 : Q) < 1 := by tc_positivity
theorem positivity_q_half : (0 : Q) < Q.half := by tc_positivity
theorem positivity_q_sq_add_one (a : Q) : 0 < a * a + 1 := by tc_positivity
theorem positivity_q_mul_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  tc_positivity
theorem positivity_q_abs (a : Q) : 0 ≤ Q.qabs a := by tc_positivity
theorem positivity_r_sq_add_one (a : R) : 0 < a * a + 1 := by tc_positivity
theorem positivity_r_div_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  tc_positivity
theorem positivity_r_pow_pos {a : R} (ha : 0 < a) (n : Nat) : 0 < a ^ n := by
  tc_positivity
theorem positivity_r_ne_zero {a : R} (ha : 0 < a) : a ≠ 0 := by
  tc_positivity

end TechCore.Tactic.Examples
