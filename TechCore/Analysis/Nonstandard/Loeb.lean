/-
  TechCore.Analysis.Nonstandard.Loeb
  Pure Lean 4.36.0 (Init-only, zero Mathlib, zero sorry, zero custom axioms).

  Expanded Nonstandard Analysis Suite — Hyperfinite Sample Space {0, ..., N-1},
  Internal Algebra of Subsets, Internal Uniform Counting Measure μ*(A) = |A| / N,
  and the Loeb Pre-Measure loebPreMeasure A = st (μ*(A)).
-/
import TechCore.Analysis.Nonstandard.InternalTransfer

set_option autoImplicit false

namespace PureNSA

namespace Loeb

open PureNSA.Hyperreal
open PureNSA.InternalTransfer

-- ============================================================================
-- Finite Counting Function on ℕ (Classical.propDecidable)
-- ============================================================================

/-- Number of indices `i < n` satisfying `P i`. -/
noncomputable def finCard (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n + 1 => finCard P n + @ite Nat (P n) (Classical.propDecidable _) 1 0

theorem finCard_le (P : Nat → Prop) : ∀ n : Nat, finCard P n ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    unfold finCard
    have ih := finCard_le P n
    by_cases h : P n
    · rw [ite_eq_left h]; omega
    · rw [ite_eq_right h]; omega

theorem finCard_empty : ∀ n : Nat, finCard (fun _ => False) n = 0
  | 0 => rfl
  | n + 1 => by
    unfold finCard
    rw [finCard_empty n, ite_eq_right id]

theorem finCard_univ : ∀ n : Nat, finCard (fun _ => True) n = n
  | 0 => rfl
  | n + 1 => by
    unfold finCard
    rw [finCard_univ n, ite_eq_left trivial]

theorem finCard_mono {P Q : Nat → Prop} : ∀ n : Nat,
    (∀ i : Nat, i < n → P i → Q i) → finCard P n ≤ finCard Q n
  | 0, _ => Nat.le_refl 0
  | n + 1, h => by
    unfold finCard
    have ih := finCard_mono n (fun i hi hp => h i (Nat.lt_trans hi (Nat.lt_succ_self n)) hp)
    by_cases hP : P n
    · have hQ : Q n := h n (Nat.lt_succ_self n) hP
      rw [ite_eq_left hP, ite_eq_left hQ]; omega
    · rw [ite_eq_right hP]
      by_cases hQ : Q n
      · rw [ite_eq_left hQ]; omega
      · rw [ite_eq_right hQ]; omega

theorem finCard_union_disjoint {P Q : Nat → Prop} : ∀ n : Nat,
    (∀ i : Nat, i < n → ¬ (P i ∧ Q i)) →
    finCard (fun i => P i ∨ Q i) n = finCard P n + finCard Q n
  | 0, _ => rfl
  | n + 1, hdisj => by
    unfold finCard
    have ih := finCard_union_disjoint n
      (fun i hi => hdisj i (Nat.lt_trans hi (Nat.lt_succ_self n)))
    rw [ih]
    have hd := hdisj n (Nat.lt_succ_self n)
    by_cases hP : P n
    · have hQ : ¬ Q n := fun hq => hd ⟨hP, hq⟩
      rw [ite_eq_left (Or.inl hP), ite_eq_left hP, ite_eq_right hQ]; omega
    · by_cases hQ : Q n
      · rw [ite_eq_left (Or.inr hQ), ite_eq_right hP, ite_eq_left hQ]; omega
      · rw [ite_eq_right (by rintro (hp | hq) <;> contradiction), ite_eq_right hP, ite_eq_right hQ]; omega

theorem finCard_union_le (P Q : Nat → Prop) : ∀ n : Nat,
    finCard (fun i => P i ∨ Q i) n ≤ finCard P n + finCard Q n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    unfold finCard
    have ih := finCard_union_le P Q n
    by_cases hP : P n
    · rw [ite_eq_left (Or.inl hP), ite_eq_left hP]
      by_cases hQ : Q n
      · rw [ite_eq_left hQ]; omega
      · rw [ite_eq_right hQ]; omega
    · by_cases hQ : Q n
      · rw [ite_eq_left (Or.inr hQ), ite_eq_right hP, ite_eq_left hQ]; omega
      · rw [ite_eq_right (by rintro (hp | hq) <;> contradiction), ite_eq_right hP, ite_eq_right hQ]; omega

theorem finCard_compl (P : Nat → Prop) : ∀ n : Nat,
    finCard (fun i => ¬ P i) n + finCard P n = n
  | 0 => rfl
  | n + 1 => by
    unfold finCard
    have ih := finCard_compl P n
    by_cases hP : P n
    · rw [ite_eq_right (fun hn => hn hP), ite_eq_left hP]; omega
    · rw [ite_eq_left hP, ite_eq_right hP]; omega

-- ============================================================================
-- Hyperfinite Sample Space {0, ..., N-1} & Internal Algebra
-- ============================================================================

/-- A hyperfinite sample space `Ω = {0, ..., N-1}` for an infinite hypernatural `N > 0`. -/
structure HyperfiniteSpace where
  N : Hypernat
  hInf : Hypernat.IsInfinite N
  hPos : Hypernat.lt (Hypernat.ofNat 0) N

/-- Construct a hyperfinite sample space from any infinite hypernatural `N`. -/
def HyperfiniteSpace.ofInfinite (N : Hypernat) (hInf : Hypernat.IsInfinite N) : HyperfiniteSpace :=
  { N := N, hInf := hInf, hPos := hInf 0 }

/-- Canonical hyperfinite sample space `Ω_ω = {0, ..., ω-1}`. -/
def canonicalSpace : HyperfiniteSpace :=
  HyperfiniteSpace.ofInfinite Hypernat.omega Hypernat.omega_isInfinite

/-- Membership in the hyperfinite sample space `Ω`. -/
def inSampleSpace (Ω : HyperfiniteSpace) (k : Hypernat) : Prop :=
  Hypernat.lt k Ω.N

/-- Internal events are internal subsets of `*ℕ` (evaluated inside `Ω = {0, ..., N-1}`). -/
abbrev InternalEvent : Type := InternalNatSet

def eventEmpty : InternalEvent := emptyNatSet
def eventUniv : InternalEvent := univNatSet
def eventCompl (A : InternalEvent) : InternalEvent := complNatSet A
def eventUnion (A B : InternalEvent) : InternalEvent := unionNatSet A B
def eventInter (A B : InternalEvent) : InternalEvent := interNatSet A B
def eventDiff (A B : InternalEvent) : InternalEvent := diffNatSet A B

/-- Internal subset relation on `Ω`. -/
def eventSubset (Ω : HyperfiniteSpace) (A B : InternalEvent) : Prop :=
  ∀ k : Hypernat, inSampleSpace Ω k → memNatSet A k → memNatSet B k

/-- Internal disjointness on `Ω`. -/
def eventDisjoint (Ω : HyperfiniteSpace) (A B : InternalEvent) : Prop :=
  ∀ k : Hypernat, inSampleSpace Ω k → ¬ (memNatSet A k ∧ memNatSet B k)

private theorem eventSubset_ae (Ω : HyperfiniteSpace) {A B : InternalEvent}
    (h : eventSubset Ω A B) :
    ∀ f : Nat → Nat, Ω.N = Hypernat.mk f →
      Ultrafilter.U (fun m => ∀ i : Nat, i < f m → A m i → B m i) := by
  intro f hN
  apply Classical.byContradiction
  intro hnot
  have hnotU : Ultrafilter.U (fun m => ¬ ∀ i : Nat, i < f m → A m i → B m i) :=
    Ultrafilter.U_not_mem_iff.mp hnot
  have hex : ∀ m : Nat, (¬ ∀ i : Nat, i < f m → A m i → B m i) →
      ∃ i : Nat, i < f m ∧ A m i ∧ ¬ B m i := by
    intro m hm
    apply Classical.byContradiction
    intro hnone
    apply hm
    intro i hi hAi
    apply Classical.byContradiction
    intro hBi
    exact hnone ⟨i, hi, hAi, hBi⟩
  let g : Nat → Nat := fun m =>
    @dite Nat (¬ ∀ i : Nat, i < f m → A m i → B m i) (Classical.propDecidable _)
      (fun hm => Classical.choose (hex m hm))
      (fun _ => 0)
  have hlt : inSampleSpace Ω (Hypernat.mk g) := by
    unfold inSampleSpace; rw [hN]
    refine Ultrafilter.U_upward hnotU fun m hm => ?_
    dsimp only [g]; rw [dite_eq_left hm]
    exact (Classical.choose_spec (hex m hm)).1
  have hAg : memNatSet A (Hypernat.mk g) := by
    refine Ultrafilter.U_upward hnotU fun m hm => ?_
    dsimp only [g]; rw [dite_eq_left hm]
    exact (Classical.choose_spec (hex m hm)).2.1
  have hBg : memNatSet B (Hypernat.mk g) := h (Hypernat.mk g) hlt hAg
  have hNotBg : Ultrafilter.U (fun m => ¬ B m (g m)) := by
    refine Ultrafilter.U_upward hnotU fun m hm => ?_
    dsimp only [g]; rw [dite_eq_left hm]
    exact (Classical.choose_spec (hex m hm)).2.2
  exact Ultrafilter.U_empty_not_mem
    (Ultrafilter.U_upward (Ultrafilter.U_inter hBg hNotBg) (fun _ ⟨hb, hnb⟩ => hnb hb))

private theorem eventDisjoint_ae (Ω : HyperfiniteSpace) {A B : InternalEvent}
    (h : eventDisjoint Ω A B) :
    ∀ f : Nat → Nat, Ω.N = Hypernat.mk f →
      Ultrafilter.U (fun m => ∀ i : Nat, i < f m → ¬ (A m i ∧ B m i)) := by
  intro f hN
  apply Classical.byContradiction
  intro hnot
  have hnotU : Ultrafilter.U (fun m => ¬ ∀ i : Nat, i < f m → ¬ (A m i ∧ B m i)) :=
    Ultrafilter.U_not_mem_iff.mp hnot
  have hex : ∀ m : Nat, (¬ ∀ i : Nat, i < f m → ¬ (A m i ∧ B m i)) →
      ∃ i : Nat, i < f m ∧ A m i ∧ B m i := by
    intro m hm
    apply Classical.byContradiction
    intro hnone
    apply hm
    intro i hi ⟨hAi, hBi⟩
    exact hnone ⟨i, hi, hAi, hBi⟩
  let g : Nat → Nat := fun m =>
    @dite Nat (¬ ∀ i : Nat, i < f m → ¬ (A m i ∧ B m i)) (Classical.propDecidable _)
      (fun hm => Classical.choose (hex m hm))
      (fun _ => 0)
  have hlt : inSampleSpace Ω (Hypernat.mk g) := by
    unfold inSampleSpace; rw [hN]
    refine Ultrafilter.U_upward hnotU fun m hm => ?_
    dsimp only [g]; rw [dite_eq_left hm]
    exact (Classical.choose_spec (hex m hm)).1
  have hAg : memNatSet A (Hypernat.mk g) := by
    refine Ultrafilter.U_upward hnotU fun m hm => ?_
    dsimp only [g]; rw [dite_eq_left hm]
    exact (Classical.choose_spec (hex m hm)).2.1
  have hBg : memNatSet B (Hypernat.mk g) := by
    refine Ultrafilter.U_upward hnotU fun m hm => ?_
    dsimp only [g]; rw [dite_eq_left hm]
    exact (Classical.choose_spec (hex m hm)).2.2
  exact h (Hypernat.mk g) hlt ⟨hAg, hBg⟩

-- ============================================================================
-- Internal Uniform Counting Measure μ*(A) = |A| / N in *ℝ
-- ============================================================================

private theorem internalCard_resp (A : InternalEvent) {f g : Nat → Nat} (h : HypNatEquiv f g) :
    HypEquiv (fun k => R.ofNat (finCard (A k) (f k))) (fun k => R.ofNat (finCard (A k) (g k))) :=
  Ultrafilter.U_upward h (fun k hk => congrArg (fun n => R.ofNat (finCard (A k) n)) hk)

/-- Internal hyperfinite cardinality `|A ∩ {0, ..., N-1}|` in `*ℝ`. -/
noncomputable def internalCardOf (A : InternalEvent) : Hypernat → *ℝ :=
  Quotient.lift (fun f => Hyperreal.mk (fun k => R.ofNat (finCard (A k) (f k))))
    (fun _ _ h => Quotient.sound (internalCard_resp A h))

/-- Internal hyperfinite cardinality `|A ∩ {0, ..., Ω.N-1}|` in `*ℝ`. -/
noncomputable def internalCard (Ω : HyperfiniteSpace) (A : InternalEvent) : *ℝ :=
  internalCardOf A Ω.N

/-- Internal hyperfinite uniform counting measure `μ*(A) = |A| / N` in `*ℝ`. -/
noncomputable def internalMeasure (Ω : HyperfiniteSpace) (A : InternalEvent) : *ℝ :=
  internalCard Ω A / Hypernat.toHyperreal Ω.N

private theorem toHyperreal_pos_of_pos (Ω : HyperfiniteSpace) :
    (0 : *ℝ) < Hypernat.toHyperreal Ω.N := by
  have hpos := Ω.hPos
  generalize hN : Ω.N = N at hpos ⊢
  induction N using Quotient.ind with
  | _ f =>
    exact Ultrafilter.U_upward hpos (fun k hk => R.ofNat_lt_ofNat hk)

private theorem toHyperreal_ne_zero (Ω : HyperfiniteSpace) :
    Hypernat.toHyperreal Ω.N ≠ 0 := by
  intro h0
  have h := toHyperreal_pos_of_pos Ω
  rw [h0] at h
  exact lt_irrefl 0 h

private theorem inv_toHyperreal_pos (Ω : HyperfiniteSpace) :
    (0 : *ℝ) < inv (Hypernat.toHyperreal Ω.N) := by
  have hpos := toHyperreal_pos_of_pos Ω
  apply not_le.mp
  intro hle
  have hmul : (0 : *ℝ) ≤ (-inv (Hypernat.toHyperreal Ω.N)) * Hypernat.toHyperreal Ω.N :=
    Hyperreal.mul_nonneg (by
      have := Hyperreal.neg_le_neg hle
      rwa [Hyperreal.neg_zero] at this) (le_of_lt hpos)
  rw [Hyperreal.neg_mul, Hyperreal.inv_mul_cancel (toHyperreal_ne_zero Ω)] at hmul
  have hneg1 : (0 : *ℝ) < 1 := ofReal_lt_ofReal R.zero_lt_one
  have h1 := Hyperreal.add_le_add_right hmul 1
  rw [Hyperreal.zero_add, Hyperreal.neg_add_cancel] at h1
  exact lt_irrefl 0 (lt_of_lt_of_le hneg1 h1)

theorem internalMeasure_nonneg (Ω : HyperfiniteSpace) (A : InternalEvent) :
    (0 : *ℝ) ≤ internalMeasure Ω A := by
  unfold internalMeasure internalCard
  have hcard : (0 : *ℝ) ≤ internalCardOf A Ω.N := by
    generalize hN : Ω.N = N
    induction N using Quotient.ind with
    | _ f => exact Ultrafilter.U_upward Ultrafilter.U_univ_mem (fun k _ => R.ofNat_le_ofNat (Nat.zero_le _))
  rw [Hyperreal.div_eq_mul_inv]
  exact Hyperreal.mul_nonneg hcard (le_of_lt (inv_toHyperreal_pos Ω))

theorem internalMeasure_le_one (Ω : HyperfiniteSpace) (A : InternalEvent) :
    internalMeasure Ω A ≤ 1 := by
  unfold internalMeasure internalCard
  have hle : internalCardOf A Ω.N ≤ Hypernat.toHyperreal Ω.N := by
    generalize hN : Ω.N = N
    induction N using Quotient.ind with
    | _ f => exact Ultrafilter.U_upward Ultrafilter.U_univ_mem (fun k _ => R.ofNat_le_ofNat (finCard_le (A k) (f k)))
  rw [Hyperreal.div_eq_mul_inv]
  calc internalCardOf A Ω.N * inv (Hypernat.toHyperreal Ω.N)
      ≤ Hypernat.toHyperreal Ω.N * inv (Hypernat.toHyperreal Ω.N) :=
        Hyperreal.mul_le_mul_of_nonneg_right hle (le_of_lt (inv_toHyperreal_pos Ω))
    _ = 1 := Hyperreal.mul_inv_cancel (toHyperreal_ne_zero Ω)

theorem internalMeasure_finite (Ω : HyperfiniteSpace) (A : InternalEvent) :
    Hyperreal.Finite (internalMeasure Ω A) := by
  refine ⟨2, ?_⟩
  rw [habs_of_nonneg (internalMeasure_nonneg Ω A)]
  have h12 : (1 : *ℝ) < 2 := ofReal_lt_ofReal (R.ofNat_lt_ofNat (Nat.lt_succ_self 1))
  exact lt_of_le_of_lt (internalMeasure_le_one Ω A) h12

theorem internalMeasure_empty (Ω : HyperfiniteSpace) :
    internalMeasure Ω eventEmpty = 0 := by
  unfold internalMeasure internalCard
  have h0 : internalCardOf eventEmpty Ω.N = 0 := by
    generalize hN : Ω.N = N
    induction N using Quotient.ind with
    | _ f =>
      apply Quotient.sound
      exact Ultrafilter.U_upward Ultrafilter.U_univ_mem (fun k _ => by
        change R.ofNat (finCard (fun _ => False) (f k)) = R.ofNat 0
        rw [finCard_empty])
  rw [h0, Hyperreal.div_eq_mul_inv, Hyperreal.zero_mul]

theorem internalMeasure_univ (Ω : HyperfiniteSpace) :
    internalMeasure Ω eventUniv = 1 := by
  unfold internalMeasure internalCard
  have h1 : internalCardOf eventUniv Ω.N = Hypernat.toHyperreal Ω.N := by
    generalize hN : Ω.N = N
    induction N using Quotient.ind with
    | _ f =>
      apply Quotient.sound
      exact Ultrafilter.U_upward Ultrafilter.U_univ_mem (fun k _ => by
        change R.ofNat (finCard (fun _ => True) (f k)) = R.ofNat (f k)
        rw [finCard_univ])
  rw [h1, Hyperreal.div_eq_mul_inv, Hyperreal.mul_inv_cancel (toHyperreal_ne_zero Ω)]

theorem internalMeasure_mono (Ω : HyperfiniteSpace) {A B : InternalEvent}
    (hsub : eventSubset Ω A B) :
    internalMeasure Ω A ≤ internalMeasure Ω B := by
  unfold internalMeasure internalCard
  have hle : internalCardOf A Ω.N ≤ internalCardOf B Ω.N := by
    generalize hN : Ω.N = N
    induction N using Quotient.ind with
    | _ f =>
      have hae := eventSubset_ae Ω hsub f hN
      exact Ultrafilter.U_upward hae (fun k hk => R.ofNat_le_ofNat (finCard_mono (f k) hk))
  rw [Hyperreal.div_eq_mul_inv, Hyperreal.div_eq_mul_inv]
  exact Hyperreal.mul_le_mul_of_nonneg_right hle (le_of_lt (inv_toHyperreal_pos Ω))

theorem internalMeasure_add_disjoint (Ω : HyperfiniteSpace) {A B : InternalEvent}
    (hdisj : eventDisjoint Ω A B) :
    internalMeasure Ω (eventUnion A B) = internalMeasure Ω A + internalMeasure Ω B := by
  unfold internalMeasure internalCard
  have hcard : internalCardOf (eventUnion A B) Ω.N = internalCardOf A Ω.N + internalCardOf B Ω.N := by
    generalize hN : Ω.N = N
    induction N using Quotient.ind with
    | _ f =>
      have hae := eventDisjoint_ae Ω hdisj f hN
      apply Quotient.sound
      exact Ultrafilter.U_upward hae (fun k hk => by
        change R.ofNat (finCard (fun i => A k i ∨ B k i) (f k)) =
               R.ofNat (finCard (A k) (f k)) + R.ofNat (finCard (B k) (f k))
        rw [finCard_union_disjoint (f k) hk, R.ofNat_add])
  rw [hcard, Hyperreal.div_eq_mul_inv, Hyperreal.div_eq_mul_inv, Hyperreal.div_eq_mul_inv,
      Hyperreal.right_distrib]

theorem internalMeasure_union_le (Ω : HyperfiniteSpace) (A B : InternalEvent) :
    internalMeasure Ω (eventUnion A B) ≤ internalMeasure Ω A + internalMeasure Ω B := by
  unfold internalMeasure internalCard
  have hle : internalCardOf (eventUnion A B) Ω.N ≤ internalCardOf A Ω.N + internalCardOf B Ω.N := by
    generalize hN : Ω.N = N
    induction N using Quotient.ind with
    | _ f =>
      exact Ultrafilter.U_upward Ultrafilter.U_univ_mem (fun k _ => by
        change R.ofNat (finCard (fun i => A k i ∨ B k i) (f k)) ≤
               R.ofNat (finCard (A k) (f k)) + R.ofNat (finCard (B k) (f k))
        rw [← R.ofNat_add]
        exact R.ofNat_le_ofNat (finCard_union_le (A k) (B k) (f k)))
  rw [Hyperreal.div_eq_mul_inv, Hyperreal.div_eq_mul_inv, Hyperreal.div_eq_mul_inv,
      ← Hyperreal.right_distrib]
  exact Hyperreal.mul_le_mul_of_nonneg_right hle (le_of_lt (inv_toHyperreal_pos Ω))

theorem internalMeasure_compl (Ω : HyperfiniteSpace) (A : InternalEvent) :
    internalMeasure Ω (eventCompl A) = 1 - internalMeasure Ω A := by
  have hdisj : eventDisjoint Ω (eventCompl A) A := fun k _ ⟨hc, ha⟩ =>
    (memNatSet_compl A k).mp hc ha
  have hunion : internalMeasure Ω (eventUnion (eventCompl A) A) = 1 := by
    unfold internalMeasure internalCard
    have hcard : internalCardOf (eventUnion (eventCompl A) A) Ω.N = Hypernat.toHyperreal Ω.N := by
      generalize hN : Ω.N = N
      induction N using Quotient.ind with
      | _ f =>
        apply Quotient.sound
        exact Ultrafilter.U_upward Ultrafilter.U_univ_mem (fun k _ => by
          change R.ofNat (finCard (fun i => ¬ A k i ∨ A k i) (f k)) = R.ofNat (f k)
          have h1 : finCard (fun i => ¬ A k i ∨ A k i) (f k) =
                    finCard (fun i => ¬ A k i) (f k) + finCard (A k) (f k) :=
            finCard_union_disjoint (f k) (fun _ _ ⟨hnc, ha⟩ => hnc ha)
          rw [h1, finCard_compl (A k) (f k)])
    rw [hcard, Hyperreal.div_eq_mul_inv, Hyperreal.mul_inv_cancel (toHyperreal_ne_zero Ω)]
  have hadd := internalMeasure_add_disjoint Ω hdisj
  rw [hunion] at hadd
  rw [Hyperreal.eq_sub_iff_add_eq]
  exact hadd.symm

-- ============================================================================
-- Loeb Pre-Measure `loebPreMeasure A = st (μ*(A))` in PureNSA.R
-- ============================================================================

/-- The **Loeb pre-measure** on the internal algebra of a hyperfinite sample space `Ω`. -/
noncomputable def loebPreMeasure (Ω : HyperfiniteSpace) (A : InternalEvent) : R :=
  st (internalMeasure Ω A)

theorem loebPreMeasure_nonneg (Ω : HyperfiniteSpace) (A : InternalEvent) :
    (0 : R) ≤ loebPreMeasure Ω A :=
  st_nonneg (internalMeasure_nonneg Ω A)

theorem loebPreMeasure_le_one (Ω : HyperfiniteSpace) (A : InternalEvent) :
    loebPreMeasure Ω A ≤ 1 := by
  have h := st_le_of_le (internalMeasure_finite Ω A) finite_one (internalMeasure_le_one Ω A)
  rwa [st_one] at h

theorem loebPreMeasure_empty (Ω : HyperfiniteSpace) :
    loebPreMeasure Ω eventEmpty = 0 := by
  unfold loebPreMeasure
  rw [internalMeasure_empty, st_zero]

theorem loebPreMeasure_univ (Ω : HyperfiniteSpace) :
    loebPreMeasure Ω eventUniv = 1 := by
  unfold loebPreMeasure
  rw [internalMeasure_univ, st_one]

theorem loebPreMeasure_mono (Ω : HyperfiniteSpace) {A B : InternalEvent}
    (hsub : eventSubset Ω A B) :
    loebPreMeasure Ω A ≤ loebPreMeasure Ω B :=
  st_le_of_le (internalMeasure_finite Ω A) (internalMeasure_finite Ω B)
    (internalMeasure_mono Ω hsub)

theorem loebPreMeasure_add_disjoint (Ω : HyperfiniteSpace) {A B : InternalEvent}
    (hdisj : eventDisjoint Ω A B) :
    loebPreMeasure Ω (eventUnion A B) = loebPreMeasure Ω A + loebPreMeasure Ω B := by
  unfold loebPreMeasure
  rw [internalMeasure_add_disjoint Ω hdisj,
      st_add (internalMeasure_finite Ω A) (internalMeasure_finite Ω B)]

theorem loebPreMeasure_union_le (Ω : HyperfiniteSpace) (A B : InternalEvent) :
    loebPreMeasure Ω (eventUnion A B) ≤ loebPreMeasure Ω A + loebPreMeasure Ω B := by
  unfold loebPreMeasure
  rw [← st_add (internalMeasure_finite Ω A) (internalMeasure_finite Ω B)]
  exact st_le_of_le (internalMeasure_finite Ω (eventUnion A B))
    (finite_add (internalMeasure_finite Ω A) (internalMeasure_finite Ω B))
    (internalMeasure_union_le Ω A B)

theorem loebPreMeasure_compl (Ω : HyperfiniteSpace) (A : InternalEvent) :
    loebPreMeasure Ω (eventCompl A) = 1 - loebPreMeasure Ω A := by
  unfold loebPreMeasure
  rw [internalMeasure_compl, st_sub finite_one (internalMeasure_finite Ω A), st_one]

end Loeb

end PureNSA
