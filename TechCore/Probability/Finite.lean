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

theorem finSum_congr {n : Nat} {f g : Fin n → R} (h : ∀ i : Fin n, f i = g i) :
    finSum f = finSum g := by
  congr 1
  funext i
  exact h i

theorem finSum_const {n : Nat} (c : R) :
    finSum (fun _ : Fin n => c) = R.ofNat n * c := by
  induction n with
  | zero =>
    simp only [finSum]
    change (0 : R) = (0 : R) * c
    exact (R.zero_mul c).symm
  | succ k ih =>
    simp only [finSum, ih]
    have hsucc : R.ofNat (k + 1) = R.ofNat k + 1 := R.ofNat_add k 1
    rw [hsucc, R.right_distrib, R.one_mul, R.add_comm]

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

-- ============================================================================
-- Congruence, Complement, Monotonicity & Disjoint Additivity
-- ============================================================================

private theorem prob_pos_of_ne_zero {E : Fin n → Prop} (hE : P.prob E ≠ 0) :
    0 < P.prob E := by
  rcases P.prob_nonneg E with hlt | heq
  · exact hlt
  · exact absurd heq.symm hE

private theorem inv_prob_nonneg (E : Fin n → Prop) : 0 ≤ R.inv (P.prob E) := by
  by_cases hE : P.prob E = 0
  · rw [hE]
    unfold R.inv
    simp only [↓reduceDIte]
    exact R.le_refl 0
  · exact R.le_of_lt (R.inv_pos (P.prob_pos_of_ne_zero hE))

/-- Extensionality of probability under pointwise equivalent events. -/
theorem prob_congr {E F : Fin n → Prop} (h : ∀ i : Fin n, E i ↔ F i) :
    P.prob E = P.prob F := by
  unfold prob
  apply finSum_congr
  intro i
  congr 1
  by_cases hE : E i
  · rw [ind_eq_one hE, ind_eq_one ((h i).mp hE)]
  · rw [ind_eq_zero hE, ind_eq_zero (fun hF => hE ((h i).mpr hF))]

/-- `P(E) + P(Eᶜ) = 1`. -/
theorem prob_add_prob_compl (E : Fin n → Prop) :
    P.prob E + P.prob (fun i => ¬ E i) = 1 := by
  rw [P.prob_compl E, R.sub_eq_add_neg, R.add_comm 1, ← R.add_assoc, R.add_neg_cancel, R.zero_add]

/-- Double complement: `P((Eᶜ)ᶜ) = P(E)`. -/
theorem prob_compl_compl (E : Fin n → Prop) :
    P.prob (fun i => ¬ ¬ E i) = P.prob E := by
  rw [P.prob_compl (fun i => ¬ E i), P.prob_compl E, R.sub_eq_add_neg, R.sub_eq_add_neg,
      R.neg_add, R.neg_neg, ← R.add_assoc, R.add_neg_cancel, R.zero_add]

/-- Set difference probability: `P(E \ F) = P(E) - P(E ∩ F)`. -/
theorem prob_diff (E F : Fin n → Prop) :
    P.prob (fun i => E i ∧ ¬ F i) = P.prob E - P.prob (fun i => E i ∧ F i) := by
  unfold prob
  rw [← finSum_sub]
  apply finSum_congr
  intro i
  by_cases hE : E i <;> by_cases hF : F i
  · rw [ind_eq_zero (fun h => h.2 hF), ind_eq_one hE, ind_eq_one ⟨hE, hF⟩,
        R.mul_zero, R.mul_one, R.sub_self]
  · rw [ind_eq_one ⟨hE, hF⟩, ind_eq_one hE, ind_eq_zero (fun h => hF h.2),
        R.mul_one, R.mul_zero, R.sub_eq_add_neg, R.neg_zero, R.add_zero]
  · rw [ind_eq_zero (fun h => hE h.1), ind_eq_zero hE, ind_eq_zero (fun h => hE h.1),
        R.mul_zero, R.sub_self]
  · rw [ind_eq_zero (fun h => hE h.1), ind_eq_zero hE, ind_eq_zero (fun h => hE h.1),
        R.mul_zero, R.sub_self]

/-- Subset difference: if `F ⊆ E`, then `P(E \ F) = P(E) - P(F)`. -/
theorem prob_diff_of_subset {E F : Fin n → Prop} (h : ∀ i : Fin n, F i → E i) :
    P.prob (fun i => E i ∧ ¬ F i) = P.prob E - P.prob F := by
  rw [P.prob_diff E F]
  congr 1
  exact P.prob_congr (fun i => ⟨fun hEF => hEF.2, fun hF => ⟨h i hF, hF⟩⟩)

/-- `P(Eᶜ) = 0 ↔ P(E) = 1`. -/
theorem prob_compl_eq_zero_iff (E : Fin n → Prop) :
    P.prob (fun i => ¬ E i) = 0 ↔ P.prob E = 1 := by
  rw [P.prob_compl E, R.sub_eq_iff_eq_add, R.zero_add, eq_comm]

/-- `P(Eᶜ) = 1 ↔ P(E) = 0`. -/
theorem prob_compl_eq_one_iff (E : Fin n → Prop) :
    P.prob (fun i => ¬ E i) = 1 ↔ P.prob E = 0 := by
  rw [P.prob_compl E]
  constructor
  · intro h
    have h1 : (1 : R) = 1 + P.prob E := R.sub_eq_iff_eq_add.mp h
    have h2 : P.prob E = 1 - 1 :=
      R.eq_sub_iff_add_eq.mpr (by rw [R.add_comm]; exact h1.symm)
    rwa [R.sub_self] at h2
  · intro h
    rw [h, R.sub_eq_add_neg, R.neg_zero, R.add_zero]

/-- Antitonicity of complement: if `E ⊆ F`, then `P(Fᶜ) ≤ P(Eᶜ)`. -/
theorem prob_compl_anti {E F : Fin n → Prop} (h : ∀ i : Fin n, E i → F i) :
    P.prob (fun i => ¬ F i) ≤ P.prob (fun i => ¬ E i) :=
  P.prob_mono (fun i hF hE => hF (h i hE))

/-- `P(E ∩ F) ≤ P(E)`. -/
theorem prob_inter_le_left (E F : Fin n → Prop) :
    P.prob (fun i => E i ∧ F i) ≤ P.prob E :=
  P.prob_mono (fun _ h => h.1)

/-- `P(E ∩ F) ≤ P(F)`. -/
theorem prob_inter_le_right (E F : Fin n → Prop) :
    P.prob (fun i => E i ∧ F i) ≤ P.prob F :=
  P.prob_mono (fun _ h => h.2)

/-- `P(E) ≤ P(E ∪ F)`. -/
theorem prob_le_union_left (E F : Fin n → Prop) :
    P.prob E ≤ P.prob (fun i => E i ∨ F i) :=
  P.prob_mono (fun _ h => Or.inl h)

/-- `P(F) ≤ P(E ∪ F)`. -/
theorem prob_le_union_right (E F : Fin n → Prop) :
    P.prob F ≤ P.prob (fun i => E i ∨ F i) :=
  P.prob_mono (fun _ h => Or.inr h)

/-- Disjoint events have intersection probability `0`. -/
theorem prob_inter_of_disjoint {E F : Fin n → Prop} (hd : ∀ i : Fin n, ¬ (E i ∧ F i)) :
    P.prob (fun i => E i ∧ F i) = 0 := by
  rw [P.prob_congr (fun i => ⟨fun h => absurd h (hd i), False.elim⟩), P.prob_empty]

/-- Finite additivity for disjoint events: if `E ∩ F = ∅`, then `P(E ∪ F) = P(E) + P(F)`. -/
theorem prob_union_of_disjoint {E F : Fin n → Prop} (hd : ∀ i : Fin n, ¬ (E i ∧ F i)) :
    P.prob (fun i => E i ∨ F i) = P.prob E + P.prob F := by
  have h := P.prob_union_add_inter E F
  rw [P.prob_inter_of_disjoint hd, R.add_zero] at h
  exact h

/-- Two-way partition identity: `P(E) = P(E ∩ B) + P(E ∩ Bᶜ)`. -/
theorem prob_partition_two (E B : Fin n → Prop) :
    P.prob E = P.prob (fun i => E i ∧ B i) + P.prob (fun i => E i ∧ ¬ B i) := by
  have hd : ∀ i : Fin n, ¬ ((E i ∧ B i) ∧ (E i ∧ ¬ B i)) := fun _ h => h.2.2 h.1.2
  rw [← P.prob_union_of_disjoint hd]
  apply P.prob_congr
  intro i
  constructor
  · intro hE
    by_cases hB : B i
    · exact Or.inl ⟨hE, hB⟩
    · exact Or.inr ⟨hE, hB⟩
  · intro h
    rcases h with ⟨hE, _⟩ | ⟨hE, _⟩ <;> exact hE

/-- Inclusion-exclusion solved form: `P(E ∪ F) = P(E) + P(F) - P(E ∩ F)`. -/
theorem prob_union_eq_sub_inter (E F : Fin n → Prop) :
    P.prob (fun i => E i ∨ F i) = P.prob E + P.prob F - P.prob (fun i => E i ∧ F i) := by
  apply R.eq_sub_iff_add_eq.mpr
  exact P.prob_union_add_inter E F

/-- Three-event union bound: `P(E ∪ F ∪ G) ≤ P(E) + P(F) + P(G)`. -/
theorem prob_union_three_le (E F G : Fin n → Prop) :
    P.prob (fun i => E i ∨ F i ∨ G i) ≤ P.prob E + P.prob F + P.prob G := by
  calc
    P.prob (fun i => E i ∨ F i ∨ G i)
      ≤ P.prob E + P.prob (fun i => F i ∨ G i) := P.prob_union_le E (fun i => F i ∨ G i)
    _ ≤ P.prob E + (P.prob F + P.prob G) :=
        R.add_le_add_left (P.prob_union_le F G) (P.prob E)
    _ = P.prob E + P.prob F + P.prob G := (R.add_assoc _ _ _).symm

/-- Finite countable/indexed additivity for pairwise disjoint events over `Fin m`. -/
theorem prob_iUnion_of_pairwise_disjoint {m : Nat} (E : Fin m → Fin n → Prop)
    (hd : ∀ j k : Fin m, j ≠ k → ∀ i : Fin n, ¬ (E j i ∧ E k i)) :
    P.prob (fun i => ∃ j : Fin m, E j i) = finSum (fun j => P.prob (E j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    rw [P.prob_congr (fun _ => ⟨fun ⟨j, _⟩ => j.elim0, False.elim⟩), P.prob_empty]
  | succ k ih =>
    have hsplit : ∀ i : Fin n,
        (∃ j : Fin (k + 1), E j i) ↔ E 0 i ∨ ∃ j : Fin k, E j.succ i := by
      intro i
      constructor
      · rintro ⟨j, hj⟩
        revert hj
        exact Fin.cases (fun h0 => Or.inl h0) (fun j' hj' => Or.inr ⟨j', hj'⟩) j
      · rintro (h0 | ⟨j, hj⟩)
        · exact ⟨0, h0⟩
        · exact ⟨j.succ, hj⟩
    have hdisj : ∀ i : Fin n, ¬ (E 0 i ∧ ∃ j : Fin k, E j.succ i) := by
      rintro i ⟨h0, j, hj⟩
      have hne : (0 : Fin (k + 1)) ≠ j.succ :=
        fun heq => Nat.succ_ne_zero j.val (congrArg Fin.val heq).symm
      exact hd 0 j.succ hne i ⟨h0, hj⟩
    have hd_succ : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → ∀ i : Fin n, ¬ (E j₁.succ i ∧ E j₂.succ i) := by
      intro j₁ j₂ hne i
      exact hd j₁.succ j₂.succ (fun heq => hne (Fin.ext (Nat.succ.inj (congrArg Fin.val heq)))) i
    rw [P.prob_congr hsplit, P.prob_union_of_disjoint hdisj, ih (fun j => E j.succ) hd_succ]
    rfl

/-- Finite union bound (Boole's inequality): `P(⋃_{j : Fin m} E_j) ≤ ∑_{j : Fin m} P(E_j)`. -/
theorem prob_iUnion_le {m : Nat} (E : Fin m → Fin n → Prop) :
    P.prob (fun i => ∃ j : Fin m, E j i) ≤ finSum (fun j => P.prob (E j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    rw [P.prob_congr (fun _ => ⟨fun ⟨j, _⟩ => j.elim0, False.elim⟩), P.prob_empty]
    exact R.le_refl 0
  | succ k ih =>
    have hsplit : ∀ i : Fin n,
        (∃ j : Fin (k + 1), E j i) ↔ E 0 i ∨ ∃ j : Fin k, E j.succ i := by
      intro i
      constructor
      · rintro ⟨j, hj⟩
        revert hj
        exact Fin.cases (fun h0 => Or.inl h0) (fun j' hj' => Or.inr ⟨j', hj'⟩) j
      · rintro (h0 | ⟨j, hj⟩)
        · exact ⟨0, h0⟩
        · exact ⟨j.succ, hj⟩
    rw [P.prob_congr hsplit]
    calc
      P.prob (fun i => E 0 i ∨ ∃ j : Fin k, E j.succ i)
        ≤ P.prob (E 0) + P.prob (fun i => ∃ j : Fin k, E j.succ i) :=
          P.prob_union_le (E 0) (fun i => ∃ j : Fin k, E j.succ i)
      _ ≤ P.prob (E 0) + finSum (fun j : Fin k => P.prob (E j.succ)) :=
          R.add_le_add_left (ih (fun j => E j.succ)) (P.prob (E 0))
      _ = finSum (fun j : Fin (k + 1) => P.prob (E j)) := rfl

-- ============================================================================
-- Conditional Probability, Law of Total Probability & Bayes' Rule
-- ============================================================================

/-- Conditional probability is nonnegative (unconditionally, since `R.inv 0 = 0`). -/
theorem condProb_nonneg (A B : Fin n → Prop) : 0 ≤ P.condProb A B := by
  unfold condProb
  rw [R.div_eq_mul_inv]
  exact R.mul_nonneg (P.prob_nonneg _) (P.inv_prob_nonneg B)

/-- Conditional probability is at most `1` when `P(B) ≠ 0`. -/
theorem condProb_le_one {A B : Fin n → Prop} (hB : P.prob B ≠ 0) :
    P.condProb A B ≤ 1 := by
  unfold condProb
  rw [R.div_eq_mul_inv]
  have h1 := R.mul_le_mul_of_nonneg_right (P.prob_inter_le_right A B) (P.inv_prob_nonneg B)
  rwa [R.mul_inv_cancel hB] at h1

/-- `P(B | B) = 1` when `P(B) ≠ 0`. -/
theorem condProb_self {B : Fin n → Prop} (hB : P.prob B ≠ 0) :
    P.condProb B B = 1 := by
  unfold condProb
  rw [P.prob_congr (fun _ => ⟨fun h => h.1, fun h => ⟨h, h⟩⟩), R.div_eq_mul_inv, R.mul_inv_cancel hB]

/-- `P(∅ | B) = 0`. -/
theorem condProb_empty (B : Fin n → Prop) :
    P.condProb (fun _ => False) B = 0 := by
  unfold condProb
  rw [P.prob_congr (fun _ => ⟨fun h => h.1, False.elim⟩), P.prob_empty, R.div_eq_mul_inv, R.zero_mul]

/-- `P(Ω | B) = 1` when `P(B) ≠ 0`. -/
theorem condProb_univ {B : Fin n → Prop} (hB : P.prob B ≠ 0) :
    P.condProb (fun _ => True) B = 1 := by
  unfold condProb
  rw [P.prob_congr (fun _ => ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩), R.div_eq_mul_inv, R.mul_inv_cancel hB]

/-- Monotonicity of conditional probability: if `A₁ ⊆ A₂`, then `P(A₁ | B) ≤ P(A₂ | B)`. -/
theorem condProb_mono {A₁ A₂ B : Fin n → Prop} (h : ∀ i : Fin n, A₁ i → A₂ i) :
    P.condProb A₁ B ≤ P.condProb A₂ B := by
  unfold condProb
  rw [R.div_eq_mul_inv, R.div_eq_mul_inv]
  exact R.mul_le_mul_of_nonneg_right
    (P.prob_mono (fun i h1 => ⟨h i h1.1, h1.2⟩))
    (P.inv_prob_nonneg B)

/-- Complement rule for conditional probability: `P(Aᶜ | B) = 1 - P(A | B)` when `P(B) ≠ 0`. -/
theorem condProb_compl {A B : Fin n → Prop} (hB : P.prob B ≠ 0) :
    P.condProb (fun i => ¬ A i) B = 1 - P.condProb A B := by
  unfold condProb
  have hpart := P.prob_partition_two B A
  have hdiff : P.prob (fun i => ¬ A i ∧ B i) = P.prob B - P.prob (fun i => A i ∧ B i) := by
    apply R.eq_sub_iff_add_eq.mpr
    have hc1 : P.prob (fun i => ¬ A i ∧ B i) = P.prob (fun i => B i ∧ ¬ A i) :=
      P.prob_congr (fun _ => And.comm)
    have hc2 : P.prob (fun i => A i ∧ B i) = P.prob (fun i => B i ∧ A i) :=
      P.prob_congr (fun _ => And.comm)
    rw [hc1, hc2, R.add_comm]
    exact hpart.symm
  rw [hdiff, R.div_eq_mul_inv, R.div_eq_mul_inv, R.sub_eq_add_neg, R.right_distrib,
      R.mul_inv_cancel hB, R.neg_mul, ← R.sub_eq_add_neg]

/-- Disjoint additivity for conditional probability. -/
theorem condProb_union_of_disjoint {A₁ A₂ B : Fin n → Prop}
    (hd : ∀ i : Fin n, ¬ (A₁ i ∧ A₂ i)) :
    P.condProb (fun i => A₁ i ∨ A₂ i) B = P.condProb A₁ B + P.condProb A₂ B := by
  unfold condProb
  have heq : P.prob (fun i => (A₁ i ∨ A₂ i) ∧ B i) =
      P.prob (fun i => (A₁ i ∧ B i) ∨ (A₂ i ∧ B i)) :=
    P.prob_congr (fun _ => ⟨fun ⟨h12, hB⟩ => h12.elim (fun h1 => Or.inl ⟨h1, hB⟩) (fun h2 => Or.inr ⟨h2, hB⟩),
      fun h => h.elim (fun ⟨h1, hB⟩ => ⟨Or.inl h1, hB⟩) (fun ⟨h2, hB⟩ => ⟨Or.inr h2, hB⟩)⟩)
  have hd' : ∀ i : Fin n, ¬ ((A₁ i ∧ B i) ∧ (A₂ i ∧ B i)) := fun i h => hd i ⟨h.1.1, h.2.1⟩
  rw [heq, P.prob_union_of_disjoint hd', R.div_eq_mul_inv, R.div_eq_mul_inv, R.div_eq_mul_inv,
      R.right_distrib]

/-- Union bound for conditional probability. -/
theorem condProb_union_le (A₁ A₂ B : Fin n → Prop) :
    P.condProb (fun i => A₁ i ∨ A₂ i) B ≤ P.condProb A₁ B + P.condProb A₂ B := by
  unfold condProb
  have heq : P.prob (fun i => (A₁ i ∨ A₂ i) ∧ B i) =
      P.prob (fun i => (A₁ i ∧ B i) ∨ (A₂ i ∧ B i)) :=
    P.prob_congr (fun _ => ⟨fun ⟨h12, hB⟩ => h12.elim (fun h1 => Or.inl ⟨h1, hB⟩) (fun h2 => Or.inr ⟨h2, hB⟩),
      fun h => h.elim (fun ⟨h1, hB⟩ => ⟨Or.inl h1, hB⟩) (fun ⟨h2, hB⟩ => ⟨Or.inr h2, hB⟩)⟩)
  rw [heq, R.div_eq_mul_inv, R.div_eq_mul_inv, R.div_eq_mul_inv, ← R.right_distrib]
  exact R.mul_le_mul_of_nonneg_right (P.prob_union_le _ _) (P.inv_prob_nonneg B)

/-- Law of total probability for a binary partition `{B, Bᶜ}`. -/
theorem law_of_total_probability {A B : Fin n → Prop}
    (hB : P.prob B ≠ 0) (hBc : P.prob (fun i => ¬ B i) ≠ 0) :
    P.prob A = P.condProb A B * P.prob B +
      P.condProb A (fun i => ¬ B i) * P.prob (fun i => ¬ B i) := by
  rw [← P.prob_inter_eq_condProb_mul hB, ← P.prob_inter_eq_condProb_mul hBc]
  exact P.prob_partition_two A B

/-- Law of total probability for a finite pairwise-disjoint covering partition. -/
theorem law_of_total_probability_partition {m : Nat} (A : Fin n → Prop)
    (B : Fin m → Fin n → Prop)
    (hd : ∀ j k : Fin m, j ≠ k → ∀ i : Fin n, ¬ (B j i ∧ B k i))
    (hcov : ∀ i : Fin n, ∃ j : Fin m, B j i)
    (hpos : ∀ j : Fin m, P.prob (B j) ≠ 0) :
    P.prob A = finSum (fun j => P.condProb A (B j) * P.prob (B j)) := by
  have heq : P.prob A = P.prob (fun i => ∃ j : Fin m, A i ∧ B j i) :=
    P.prob_congr (fun i => ⟨fun hA => let ⟨j, hj⟩ := hcov i; ⟨j, hA, hj⟩, fun ⟨_, hA, _⟩ => hA⟩)
  have hd' : ∀ j k : Fin m, j ≠ k → ∀ i : Fin n, ¬ ((A i ∧ B j i) ∧ (A i ∧ B k i)) :=
    fun j k hne i h => hd j k hne i ⟨h.1.2, h.2.2⟩
  rw [heq, P.prob_iUnion_of_pairwise_disjoint (fun j i => A i ∧ B j i) hd']
  apply finSum_congr
  intro j
  exact P.prob_inter_eq_condProb_mul (hpos j)

/-- Bayes' Theorem with denominator expanded via the law of total probability. -/
theorem bayes_theorem_compl {A B : Fin n → Prop}
    (hA : P.prob A ≠ 0) (hAc : P.prob (fun i => ¬ A i) ≠ 0) (hB : P.prob B ≠ 0) :
    P.condProb A B =
      P.condProb B A * P.prob A /
        (P.condProb B A * P.prob A + P.condProb B (fun i => ¬ A i) * P.prob (fun i => ¬ A i)) := by
  rw [← P.law_of_total_probability hA hAc]
  exact P.bayes_theorem hA hB

end FinProbSpace

-- ============================================================================
-- Concrete Finite Sample Space Sanity Theorems
-- ============================================================================

/-- Uniform probability distribution on `Fin (m + 1)`. -/
noncomputable def uniformProb (m : Nat) : FinProbSpace (m + 1) where
  weight := fun _ => R.inv (R.ofNat (m + 1))
  weight_nonneg := fun _ =>
    R.le_of_lt (R.inv_pos (R.ofNat_lt_ofNat (Nat.zero_lt_succ m)))
  weight_sum_one := by
    rw [finSum_const]
    have hpos : (0 : R) < R.ofNat (m + 1) := R.ofNat_lt_ofNat (Nat.zero_lt_succ m)
    exact R.mul_inv_cancel (fun h => R.lt_irrefl 0 (h ▸ hpos))

/-- Fair coin probability space on `Fin 2` with weight `1/2` on each outcome. -/
def fairCoin : FinProbSpace 2 where
  weight := fun _ => R.ofQ Q.half
  weight_nonneg := fun _ => R.le_of_lt R.ofQ_half_pos
  weight_sum_one := by
    change R.ofQ Q.half + (R.ofQ Q.half + 0) = 1
    rw [R.add_zero, R.half_add_half]

private theorem fairCoin_ind_zero_true :
    FinProbSpace.ind (fun i : Fin 2 => i.val = 0) 0 = 1 :=
  FinProbSpace.ind_eq_one rfl

private theorem fairCoin_ind_zero_false :
    FinProbSpace.ind (fun i : Fin 2 => i.val = 0) 1 = 0 :=
  FinProbSpace.ind_eq_zero (by decide)

private theorem fairCoin_ind_one_false :
    FinProbSpace.ind (fun i : Fin 2 => i.val = 1) 0 = 0 :=
  FinProbSpace.ind_eq_zero (by decide)

private theorem fairCoin_ind_one_true :
    FinProbSpace.ind (fun i : Fin 2 => i.val = 1) 1 = 1 :=
  FinProbSpace.ind_eq_one rfl

theorem fairCoin_prob_zero :
    fairCoin.prob (fun i => i.val = 0) = R.ofQ Q.half := by
  change R.ofQ Q.half * FinProbSpace.ind (fun i : Fin 2 => i.val = 0) 0 +
      (R.ofQ Q.half * FinProbSpace.ind (fun i : Fin 2 => i.val = 0) 1 + 0) = R.ofQ Q.half
  rw [fairCoin_ind_zero_true, fairCoin_ind_zero_false, R.mul_one, R.mul_zero, R.add_zero, R.add_zero]

theorem fairCoin_prob_one :
    fairCoin.prob (fun i => i.val = 1) = R.ofQ Q.half := by
  change R.ofQ Q.half * FinProbSpace.ind (fun i : Fin 2 => i.val = 1) 0 +
      (R.ofQ Q.half * FinProbSpace.ind (fun i : Fin 2 => i.val = 1) 1 + 0) = R.ofQ Q.half
  rw [fairCoin_ind_one_false, fairCoin_ind_one_true, R.mul_zero, R.mul_one, R.add_zero, R.zero_add]

theorem fairCoin_prob_compl_zero :
    fairCoin.prob (fun i => ¬ (i.val = 0)) = R.ofQ Q.half := by
  rw [fairCoin.prob_compl, fairCoin_prob_zero]
  have h : (1 : R) = R.ofQ Q.half + R.ofQ Q.half := R.half_add_half.symm
  rw [h, R.sub_eq_add_neg, R.add_assoc, R.add_neg_cancel, R.add_zero]

theorem fairCoin_prob_union_both :
    fairCoin.prob (fun i => i.val = 0 ∨ i.val = 1) = 1 := by
  have hd : ∀ i : Fin 2, ¬ (i.val = 0 ∧ i.val = 1) := fun _ ⟨h0, h1⟩ => by omega
  rw [fairCoin.prob_union_of_disjoint hd, fairCoin_prob_zero, fairCoin_prob_one, R.half_add_half]

theorem fairCoin_condProb_zero_univ :
    fairCoin.condProb (fun i => i.val = 0) (fun _ => True) = R.ofQ Q.half := by
  unfold FinProbSpace.condProb
  have huniv : fairCoin.prob (fun _ => True) = 1 := fairCoin.prob_univ
  have hinter : fairCoin.prob (fun i => i.val = 0 ∧ True) = R.ofQ Q.half := by
    rw [fairCoin.prob_congr (fun _ => ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩), fairCoin_prob_zero]
  rw [hinter, huniv, R.div_eq_mul_inv]
  have hinv1 : R.inv (1 : R) = 1 := by
    have h := R.mul_inv_cancel (fun heq => R.zero_ne_one heq.symm)
    rwa [R.one_mul] at h
  rw [hinv1, R.mul_one]

theorem fairCoin_bayes_sanity :
    fairCoin.condProb (fun i => i.val = 0) (fun _ => True) =
      fairCoin.condProb (fun _ => True) (fun i => i.val = 0) *
        fairCoin.prob (fun i => i.val = 0) / fairCoin.prob (fun _ => True) := by
  have h0 : fairCoin.prob (fun i => i.val = 0) ≠ 0 := by
    rw [fairCoin_prob_zero]
    exact fun h => R.lt_irrefl 0 (h ▸ R.ofQ_half_pos)
  have hu : fairCoin.prob (fun _ => True) ≠ 0 := by
    rw [fairCoin.prob_univ]
    exact fun h => R.zero_ne_one h.symm
  exact fairCoin.bayes_theorem h0 hu

/-- Fair six-sided die probability space on `Fin 6`. -/
noncomputable def fairDie : FinProbSpace 6 := uniformProb 5

private theorem fairDie_ind_even_val (i : Fin 6) :
    FinProbSpace.ind (fun j : Fin 6 => j.val % 2 = 0) i = if i.val % 2 = 0 then 1 else 0 := by
  classical
  unfold FinProbSpace.ind
  by_cases h : i.val % 2 = 0 <;> simp [h]

theorem fairDie_prob_even :
    fairDie.prob (fun i => i.val % 2 = 0) = R.ofQ Q.half := by
  change finSum (fun i : Fin 6 =>
    R.inv (R.ofNat 6) * FinProbSpace.ind (fun j : Fin 6 => j.val % 2 = 0) i) = R.ofQ Q.half
  simp only [finSum, fairDie_ind_even_val, Fin.val_succ, Fin.val_zero]
  simp only [Nat.reduceAdd, Nat.reduceMod, Nat.reduceEqDiff, ↓reduceIte, R.mul_one, R.mul_zero,
    R.add_zero, R.zero_add]
  have h6_pos : (0 : R) < R.ofNat 6 := R.ofNat_lt_ofNat (by decide)
  have h6_ne : R.ofNat 6 ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ h6_pos)
  have h2_pos : (0 : R) < R.ofNat 2 := R.ofNat_lt_ofNat (by decide)
  have h2_ne : R.ofNat 2 ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ h2_pos)
  have hsum :
      R.inv (R.ofNat 6) + (R.inv (R.ofNat 6) + R.inv (R.ofNat 6)) =
        R.ofNat 3 * R.inv (R.ofNat 6) := by
    have h3eq : R.ofNat 3 = 1 + (1 + 1) := by
      have ha : R.ofNat 3 = R.ofNat 2 + 1 := R.ofNat_add 2 1
      have hb : R.ofNat 2 = 1 + 1 := R.ofNat_add 1 1
      rw [ha, hb, R.add_assoc]
    rw [h3eq, R.right_distrib, R.right_distrib, R.one_mul]
  rw [hsum]
  have hmul : R.ofNat 2 * (R.ofNat 3 * R.inv (R.ofNat 6)) = 1 := by
    rw [← R.mul_assoc, ← R.ofNat_mul]
    exact R.mul_inv_cancel h6_ne
  have hhalf : R.ofNat 2 * R.ofQ Q.half = 1 := by
    have hb : R.ofNat 2 = 1 + 1 := R.ofNat_add 1 1
    rw [hb, R.right_distrib, R.one_mul, R.half_add_half]
  have heq : R.ofNat 2 * (R.ofNat 3 * R.inv (R.ofNat 6)) = R.ofNat 2 * R.ofQ Q.half := by
    rw [hmul, hhalf]
  have hcancel := congrArg (fun x => R.inv (R.ofNat 2) * x) heq
  rw [← R.mul_assoc, R.inv_mul_cancel h2_ne, R.one_mul,
      ← R.mul_assoc, R.inv_mul_cancel h2_ne, R.one_mul] at hcancel
  exact hcancel

theorem fairDie_union_bound_sanity :
    fairDie.prob (fun i => i.val = 0 ∨ i.val = 1) ≤
      fairDie.prob (fun i => i.val = 0) + fairDie.prob (fun i => i.val = 1) :=
  fairDie.prob_union_le (fun i => i.val = 0) (fun i => i.val = 1)

end Probability
end TechCore
