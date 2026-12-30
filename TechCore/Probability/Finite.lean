/-
  TechCore.Probability.Finite
  Pure-Init finite probability spaces over `PureNSA.R`:
  probability measure properties (complement, monotonicity, union bound,
  inclusion-exclusion), conditional probability & Bayes' theorem,
  linearity of expectation, and Markov's inequality.
-/
import TechCore.Analysis.Nonstandard.Reals

set_option autoImplicit false

namespace TechCore
namespace Probability

open PureNSA

-- ============================================================================
-- Finite Sums over `Fin n` valued in `PureNSA.R`
-- ============================================================================

def finSum : {n : Nat} → (Fin n → R) → R
  | 0, _ => 0
  | _ + 1, f => f 0 + finSum (fun i => f i.succ)

theorem finSum_zero {n : Nat} : finSum (fun _ : Fin n => (0 : R)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [finSum, ih, R.zero_add]

theorem finSum_add {n : Nat} (f g : Fin n → R) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => simp [finSum, R.zero_add]
  | succ k ih =>
    simp only [finSum, ih]
    nsa_ring

theorem finSum_sub {n : Nat} (f g : Fin n → R) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  induction n with
  | zero => simp [finSum, R.sub_self]
  | succ k ih =>
    change (f 0 - g 0) + finSum (fun i => f i.succ - g i.succ) =
      (f 0 + finSum (fun i => f i.succ)) - (g 0 + finSum (fun i => g i.succ))
    rw [ih]
    simp only [R.sub_eq_add_neg, R.neg_add]
    ac_rfl

theorem finSum_smul {n : Nat} (c : R) (f : Fin n → R) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => simp [finSum, R.mul_zero]
  | succ k ih =>
    simp only [finSum, ih, R.left_distrib]

theorem finSum_nonneg {n : Nat} {f : Fin n → R} (hf : ∀ i : Fin n, 0 ≤ f i) :
    0 ≤ finSum f := by
  induction n with
  | zero => exact R.le_refl 0
  | succ k ih =>
    simp only [finSum]
    have h := R.add_le_add (hf 0) (ih (fun i => hf i.succ))
    rwa [R.zero_add] at h

theorem finSum_le_finSum {n : Nat} {f g : Fin n → R} (h : ∀ i : Fin n, f i ≤ g i) :
    finSum f ≤ finSum g := by
  induction n with
  | zero => exact R.le_refl 0
  | succ k ih =>
    simp only [finSum]
    exact R.add_le_add (h 0) (ih (fun i => h i.succ))

-- ============================================================================
-- Finite Probability Space & Events
-- ============================================================================

structure FinProbSpace (n : Nat) where
  weight : Fin n → R
  weight_nonneg : ∀ i : Fin n, 0 ≤ weight i
  weight_sum_one : finSum weight = 1

namespace FinProbSpace

variable {n : Nat} (P : FinProbSpace n)

/-- Classical indicator function of an event `E : Fin n → Prop`. -/
noncomputable def ind (E : Fin n → Prop) (i : Fin n) : R :=
  if Classical.propDecidable (E i) |>.decide then 1 else 0

/-- Event probability `P(E) = ∑_{i ∈ E} weight(i)`. -/
noncomputable def prob (E : Fin n → Prop) : R :=
  finSum (fun i => P.weight i * ind E i)

/-- Conditional probability `P(A | B) = P(A ∩ B) / P(B)`. -/
noncomputable def condProb (A B : Fin n → Prop) : R :=
  P.prob (fun i => A i ∧ B i) / P.prob B

/-- Expectation `E[X] = ∑_i weight(i) * X(i)`. -/
def expect (X : Fin n → R) : R :=
  finSum (fun i => P.weight i * X i)

private theorem ind_eq_one {E : Fin n → Prop} {i : Fin n} (h : E i) : ind E i = 1 := by
  classical
  unfold ind
  split
  · rfl
  · rename_i hd; exact absurd (decide_eq_true h) hd

private theorem ind_eq_zero {E : Fin n → Prop} {i : Fin n} (h : ¬ E i) : ind E i = 0 := by
  classical
  unfold ind
  split
  · rename_i hd; exact absurd (of_decide_eq_true hd) h
  · rfl

private theorem ind_nonneg (E : Fin n → Prop) (i : Fin n) : 0 ≤ ind E i := by
  by_cases h : E i
  · rw [ind_eq_one h]; exact R.le_of_lt R.zero_lt_one
  · rw [ind_eq_zero h]; exact R.le_refl 0

theorem prob_empty : P.prob (fun _ => False) = 0 := by
  unfold prob
  have heq : (fun i => P.weight i * ind (fun _ => False) i) = (fun _ => (0 : R)) := by
    funext i
    rw [ind_eq_zero id, R.mul_zero]
  rw [heq, finSum_zero]

theorem prob_univ : P.prob (fun _ => True) = 1 := by
  unfold prob
  have heq : (fun i => P.weight i * ind (fun _ => True) i) = P.weight := by
    funext i
    rw [ind_eq_one trivial, R.mul_one]
  rw [heq, P.weight_sum_one]

theorem prob_nonneg (E : Fin n → Prop) : 0 ≤ P.prob E :=
  finSum_nonneg (fun i => R.mul_nonneg (P.weight_nonneg i) (ind_nonneg E i))

theorem prob_mono {E F : Fin n → Prop} (h : ∀ i, E i → F i) : P.prob E ≤ P.prob F := by
  apply finSum_le_finSum
  intro i
  apply R.mul_le_mul_of_nonneg_left _ (P.weight_nonneg i)
  by_cases he : E i
  · rw [ind_eq_one he, ind_eq_one (h i he)]; exact R.le_refl 1
  · rw [ind_eq_zero he]; exact ind_nonneg F i

theorem prob_le_one (E : Fin n → Prop) : P.prob E ≤ 1 := by
  calc
    P.prob E ≤ P.prob (fun _ => True) := P.prob_mono (fun _ _ => trivial)
    _ = 1 := P.prob_univ

theorem prob_compl (E : Fin n → Prop) : P.prob (fun i => ¬ E i) = 1 - P.prob E := by
  unfold prob
  rw [← P.weight_sum_one, ← finSum_sub]
  congr 1
  funext i
  by_cases h : E i
  · rw [ind_eq_zero (fun hn => hn h), ind_eq_one h, R.mul_zero, R.mul_one, R.sub_self]
  · rw [ind_eq_one h, ind_eq_zero h, R.mul_one, R.mul_zero, R.sub_eq_add_neg, R.neg_zero, R.add_zero]

/-- Inclusion-exclusion: `P(E ∪ F) + P(E ∩ F) = P(E) + P(F)`. -/
theorem prob_union_add_inter (E F : Fin n → Prop) :
    P.prob (fun i => E i ∨ F i) + P.prob (fun i => E i ∧ F i) = P.prob E + P.prob F := by
  unfold prob
  rw [← finSum_add, ← finSum_add]
  congr 1
  funext i
  by_cases hE : E i <;> by_cases hF : F i
  · rw [ind_eq_one (Or.inl hE), ind_eq_one ⟨hE, hF⟩, ind_eq_one hE, ind_eq_one hF]
  · rw [ind_eq_one (Or.inl hE), ind_eq_zero (fun h => hF h.2), ind_eq_one hE, ind_eq_zero hF]
  · rw [ind_eq_one (Or.inr hF), ind_eq_zero (fun h => hE h.1), ind_eq_zero hE, ind_eq_one hF]
    exact R.add_comm _ _
  · rw [ind_eq_zero (fun h => h.elim hE hF), ind_eq_zero (fun h => hE h.1), ind_eq_zero hE, ind_eq_zero hF]

/-- Union bound (Boole's inequality): `P(E ∪ F) ≤ P(E) + P(F)`. -/
theorem prob_union_le (E F : Fin n → Prop) :
    P.prob (fun i => E i ∨ F i) ≤ P.prob E + P.prob F := by
  have h := P.prob_union_add_inter E F
  have hnn : 0 ≤ P.prob (fun i => E i ∧ F i) := P.prob_nonneg _
  rw [← h]
  have := R.add_le_add_left hnn (P.prob (fun i => E i ∨ F i))
  rwa [R.add_zero] at this

theorem prob_inter_eq_condProb_mul {A B : Fin n → Prop} (hB : P.prob B ≠ 0) :
    P.prob (fun i => A i ∧ B i) = P.condProb A B * P.prob B := by
  unfold condProb
  rw [R.div_eq_mul_inv, R.mul_assoc, R.inv_mul_cancel hB, R.mul_one]

/-- Bayes' Theorem: `P(A | B) = P(B | A) * P(A) / P(B)`. -/
theorem bayes_theorem {A B : Fin n → Prop} (hA : P.prob A ≠ 0) (_hB : P.prob B ≠ 0) :
    P.condProb A B = P.condProb B A * P.prob A / P.prob B := by
  unfold condProb
  have hcomm : P.prob (fun i => A i ∧ B i) = P.prob (fun i => B i ∧ A i) := by
    unfold prob
    congr 1
    funext i
    by_cases h1 : A i <;> by_cases h2 : B i
    · rw [ind_eq_one ⟨h1, h2⟩, ind_eq_one ⟨h2, h1⟩]
    · rw [ind_eq_zero (fun h => h2 h.2), ind_eq_zero (fun h => h2 h.1)]
    · rw [ind_eq_zero (fun h => h1 h.1), ind_eq_zero (fun h => h1 h.2)]
    · rw [ind_eq_zero (fun h => h1 h.1), ind_eq_zero (fun h => h2 h.1)]
  rw [hcomm, R.div_eq_mul_inv (P.prob (fun i => B i ∧ A i)) (P.prob A),
      R.div_eq_mul_inv (P.prob (fun i => B i ∧ A i)) (P.prob B),
      R.div_eq_mul_inv _ (P.prob B),
      R.mul_assoc (P.prob (fun i => B i ∧ A i)) (R.inv (P.prob A)) (P.prob A),
      R.inv_mul_cancel hA, R.mul_one]

-- ============================================================================
-- Expectation Linearity & Markov's Inequality
-- ============================================================================

theorem expect_const (c : R) : P.expect (fun _ => c) = c := by
  unfold expect
  have heq : (fun i => P.weight i * c) = (fun i => c * P.weight i) := by
    funext i; exact R.mul_comm _ _
  rw [heq, finSum_smul, P.weight_sum_one, R.mul_one]

theorem expect_add (X Y : Fin n → R) :
    P.expect (fun i => X i + Y i) = P.expect X + P.expect Y := by
  unfold expect
  have heq : (fun i => P.weight i * (X i + Y i)) =
      (fun i => P.weight i * X i + P.weight i * Y i) := by
    funext i; exact R.left_distrib _ _ _
  rw [heq, finSum_add]

theorem expect_smul (a : R) (X : Fin n → R) :
    P.expect (fun i => a * X i) = a * P.expect X := by
  unfold expect
  have heq : (fun i => P.weight i * (a * X i)) = (fun i => a * (P.weight i * X i)) := by
    funext i; exact R.mul_left_comm _ _ _
  rw [heq, finSum_smul]

/-- Linearity of expectation: `E[aX + bY] = aE[X] + bE[Y]`. -/
theorem expect_linear (a b : R) (X Y : Fin n → R) :
    P.expect (fun i => a * X i + b * Y i) = a * P.expect X + b * P.expect Y := by
  rw [P.expect_add, P.expect_smul, P.expect_smul]

theorem expect_mono {X Y : Fin n → R} (h : ∀ i, X i ≤ Y i) :
    P.expect X ≤ P.expect Y :=
  finSum_le_finSum (fun i => R.mul_le_mul_of_nonneg_left (h i) (P.weight_nonneg i))

/-- Markov's inequality (multiplicative form): `a * P(X ≥ a) ≤ E[X]`. -/
theorem markov_ineq {X : Fin n → R} {a : R}
    (hX : ∀ i : Fin n, 0 ≤ X i) :
    a * P.prob (fun i => a ≤ X i) ≤ P.expect X := by
  unfold prob expect
  rw [← finSum_smul]
  apply finSum_le_finSum
  intro i
  rw [R.mul_left_comm a (P.weight i)]
  apply R.mul_le_mul_of_nonneg_left _ (P.weight_nonneg i)
  by_cases hi : a ≤ X i
  · rw [ind_eq_one hi, R.mul_one]; exact hi
  · rw [ind_eq_zero hi, R.mul_zero]; exact hX i

/-- Markov's inequality (ratio form): `P(X ≥ a) ≤ E[X] / a`. -/
theorem markov_ineq_div {X : Fin n → R} {a : R}
    (hX : ∀ i : Fin n, 0 ≤ X i) (ha : 0 < a) :
    P.prob (fun i => a ≤ X i) ≤ P.expect X / a := by
  have h := P.markov_ineq (a := a) hX
  have hinv_nn : 0 ≤ R.inv a := R.le_of_lt (R.inv_pos ha)
  have hne : a ≠ 0 := fun heq => R.lt_irrefl 0 (heq ▸ ha)
  have h1 := R.mul_le_mul_of_nonneg_right h hinv_nn
  rw [R.mul_comm a, R.mul_assoc, R.mul_inv_cancel hne, R.mul_one] at h1
  rwa [← R.div_eq_mul_inv] at h1

end FinProbSpace

end Probability
end TechCore
