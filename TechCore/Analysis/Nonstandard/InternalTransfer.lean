/-
  TechCore.Analysis.Nonstandard.InternalTransfer
  Pure Lean 4.36.0 (Init-only, zero Mathlib, zero sorry, zero custom axioms).

  Expanded Nonstandard Analysis Suite — Internal Sets, Induction,
  Overspill/Underspill, Robinson's Sequential Lemma, and Transfer Principle.
-/
import TechCore.Analysis.Nonstandard.Calculus

set_option autoImplicit false

namespace PureNSA

namespace Hypernat

private theorem le_resp_aux {f₁ f₂ g₁ g₂ : Nat → Nat}
    (hf : HypNatEquiv f₁ f₂) (hg : HypNatEquiv g₁ g₂)
    (h : Ultrafilter.U (fun k => f₁ k ≤ g₁ k)) :
    Ultrafilter.U (fun k => f₂ k ≤ g₂ k) :=
  Ultrafilter.U_upward (Ultrafilter.U_inter (Ultrafilter.U_inter hf hg) h)
    (fun _ ⟨⟨hfe, hge⟩, hle⟩ => hfe ▸ hge ▸ hle)

/-- Order `≤` on `*ℕ` induced by the ultrafilter `𝒰`. -/
def hnat_le : Hypernat → Hypernat → Prop :=
  Quotient.lift₂ (fun f g => Ultrafilter.U (fun k => f k ≤ g k))
    (fun _ _ _ _ hf hg => propext ⟨le_resp_aux hf hg, le_resp_aux (hypNatEquiv_symm hf) (hypNatEquiv_symm hg)⟩)

/-- Addition on `*ℕ` induced by the ultrafilter `𝒰`. -/
def hnat_add : Hypernat → Hypernat → Hypernat :=
  Quotient.lift₂ (fun f g => mk (fun k => f k + g k))
    (fun _ _ _ _ hf hg => Quotient.sound
      (Ultrafilter.U_upward (Ultrafilter.U_inter hf hg)
        (fun _ ⟨hfe, hge⟩ => by dsimp only; omega)))

/-- Successor on `*ℕ`. -/
def hnat_succ (n : Hypernat) : Hypernat := hnat_add n (ofNat 1)

/-- Embedding `*ℕ → *ℝ`. -/
def toHyperreal : Hypernat → *ℝ :=
  Quotient.lift (fun f => Hyperreal.mk (fun k => R.ofNat (f k)))
    (fun _ _ h => Quotient.sound
      (Ultrafilter.U_upward h (fun _ hk => congrArg R.ofNat hk)))

theorem hnat_le_refl (n : Hypernat) : hnat_le n n := by
  induction n using Quotient.ind with
  | _ f => exact Ultrafilter.U_upward Ultrafilter.U_univ_mem (fun _ _ => Nat.le_refl _)

theorem hnat_le_trans {a b c : Hypernat} (h1 : hnat_le a b) (h2 : hnat_le b c) : hnat_le a c := by
  induction a using Quotient.ind with
  | _ f =>
    induction b using Quotient.ind with
    | _ g =>
      induction c using Quotient.ind with
      | _ h =>
        exact Ultrafilter.U_upward (Ultrafilter.U_inter h1 h2)
          (fun _ ⟨hfg, hgh⟩ => Nat.le_trans hfg hgh)

theorem hnat_le_antisymm {a b : Hypernat} (h1 : hnat_le a b) (h2 : hnat_le b a) : a = b := by
  induction a using Quotient.ind with
  | _ f =>
    induction b using Quotient.ind with
    | _ g =>
      apply Quotient.sound
      exact Ultrafilter.U_upward (Ultrafilter.U_inter h1 h2)
        (fun _ ⟨hfg, hgf⟩ => Nat.le_antisymm hfg hgf)

theorem hnat_le_total (a b : Hypernat) : hnat_le a b ∨ hnat_le b a := by
  induction a using Quotient.ind with
  | _ f =>
    induction b using Quotient.ind with
    | _ g =>
      rcases Ultrafilter.U_ultra (fun k => f k ≤ g k) with h | h
      · exact Or.inl h
      · exact Or.inr (Ultrafilter.U_upward h (fun _ hk => Nat.le_of_not_le hk))

theorem hnat_le_of_lt {a b : Hypernat} (h : lt a b) : hnat_le a b := by
  induction a using Quotient.ind with
  | _ f =>
    induction b using Quotient.ind with
    | _ g => exact Ultrafilter.U_upward h (fun _ hk => Nat.le_of_lt hk)

theorem hnat_lt_irrefl (a : Hypernat) : ¬ lt a a := by
  induction a using Quotient.ind with
  | _ f =>
    intro h
    exact Ultrafilter.U_empty_not_mem (Ultrafilter.U_upward h (fun _ hk => Nat.lt_irrefl _ hk))

theorem hnat_lt_trans {a b c : Hypernat} (h1 : lt a b) (h2 : lt b c) : lt a c := by
  induction a using Quotient.ind with
  | _ f =>
    induction b using Quotient.ind with
    | _ g =>
      induction c using Quotient.ind with
      | _ h =>
        exact Ultrafilter.U_upward (Ultrafilter.U_inter h1 h2)
          (fun _ ⟨hfg, hgh⟩ => Nat.lt_trans hfg hgh)

theorem hnat_lt_of_lt_of_le {a b c : Hypernat} (h1 : lt a b) (h2 : hnat_le b c) : lt a c := by
  induction a using Quotient.ind with
  | _ f =>
    induction b using Quotient.ind with
    | _ g =>
      induction c using Quotient.ind with
      | _ h =>
        exact Ultrafilter.U_upward (Ultrafilter.U_inter h1 h2)
          (fun _ ⟨hfg, hgh⟩ => Nat.lt_of_lt_of_le hfg hgh)

theorem hnat_lt_of_le_of_lt {a b c : Hypernat} (h1 : hnat_le a b) (h2 : lt b c) : lt a c := by
  induction a using Quotient.ind with
  | _ f =>
    induction b using Quotient.ind with
    | _ g =>
      induction c using Quotient.ind with
      | _ h =>
        exact Ultrafilter.U_upward (Ultrafilter.U_inter h1 h2)
          (fun _ ⟨hfg, hgh⟩ => Nat.lt_of_le_of_lt hfg hgh)

theorem hnat_not_le {a b : Hypernat} : ¬ hnat_le a b ↔ lt b a := by
  induction a using Quotient.ind with
  | _ f =>
    induction b using Quotient.ind with
    | _ g =>
      change ¬ Ultrafilter.U (fun k => f k ≤ g k) ↔ Ultrafilter.U (fun k => g k < f k)
      rw [Ultrafilter.U_not_mem_iff]
      constructor
      · intro h; exact Ultrafilter.U_upward h (fun _ hk => Nat.lt_of_not_le hk)
      · intro h; exact Ultrafilter.U_upward h (fun _ hk => Nat.not_le_of_gt hk)

theorem hnat_not_lt {a b : Hypernat} : ¬ lt a b ↔ hnat_le b a := by
  induction a using Quotient.ind with
  | _ f =>
    induction b using Quotient.ind with
    | _ g =>
      change ¬ Ultrafilter.U (fun k => f k < g k) ↔ Ultrafilter.U (fun k => g k ≤ f k)
      rw [Ultrafilter.U_not_mem_iff]
      constructor
      · intro h; exact Ultrafilter.U_upward h (fun _ hk => Nat.le_of_not_lt hk)
      · intro h; exact Ultrafilter.U_upward h (fun _ hk => Nat.not_lt_of_ge hk)

theorem hnat_ofNat_lt_ofNat {m n : Nat} (h : m < n) : lt (ofNat m) (ofNat n) :=
  Ultrafilter.U_upward Ultrafilter.U_univ_mem (fun _ _ => h)

theorem hnat_ofNat_le_ofNat {m n : Nat} (h : m ≤ n) : hnat_le (ofNat m) (ofNat n) :=
  Ultrafilter.U_upward Ultrafilter.U_univ_mem (fun _ _ => h)

theorem hnat_ofNat_succ (n : Nat) : hnat_succ (ofNat n) = ofNat (n + 1) := rfl

theorem hnat_isInfinite_pos {N : Hypernat} (hN : IsInfinite N) : lt (ofNat 0) N :=
  hN 0

theorem hnat_isInfinite_of_le {M N : Hypernat} (hM : IsInfinite M) (hMN : hnat_le M N) :
    IsInfinite N :=
  fun n => hnat_lt_of_lt_of_le (hM n) hMN

end Hypernat

namespace InternalTransfer

-- ============================================================================
-- Internal Subsets of *ℕ and *ℝ (via sequence representatives mod 𝒰)
-- ============================================================================

/-- Internal subset of `*ℕ`, represented by a sequence of standard subsets `A_k ⊆ ℕ`. -/
def InternalNatSet : Type := Nat → Nat → Prop

/-- Well-definedness of membership in an `InternalNatSet` under `HypNatEquiv`. -/
theorem memNatSet_resp (A : InternalNatSet) {f g : Nat → Nat} (h : HypNatEquiv f g) :
    Ultrafilter.U (fun k => A k (f k)) = Ultrafilter.U (fun k => A k (g k)) :=
  propext ⟨
    fun hf => Ultrafilter.U_upward (Ultrafilter.U_inter h hf) (fun _ ⟨heq, ha⟩ => heq ▸ ha),
    fun hg => Ultrafilter.U_upward (Ultrafilter.U_inter h hg) (fun _ ⟨heq, ha⟩ => heq.symm ▸ ha)
  ⟩

/-- Membership predicate for an internal subset of `*ℕ`. -/
def memNatSet (A : InternalNatSet) : Hypernat → Prop :=
  Quotient.lift (fun f => Ultrafilter.U (fun k => A k (f k)))
    (fun _ _ h => memNatSet_resp A h)

/-- Ultrafilter equivalence of two internal subsets of `*ℕ`. -/
def InternalNatSetEquiv (A B : InternalNatSet) : Prop :=
  Ultrafilter.U (fun k => ∀ n : Nat, A k n ↔ B k n)

/-- Extensionally equivalent internal subsets of `*ℕ` have identical membership on `*ℕ`. -/
theorem internalNatSet_mem_congr {A B : InternalNatSet} (h : InternalNatSetEquiv A B)
    (x : Hypernat) : memNatSet A x ↔ memNatSet B x := by
  induction x using Quotient.ind with
  | _ f =>
    constructor
    · intro hA
      exact Ultrafilter.U_upward (Ultrafilter.U_inter h hA) (fun k ⟨heq, ha⟩ => (heq (f k)).mp ha)
    · intro hB
      exact Ultrafilter.U_upward (Ultrafilter.U_inter h hB) (fun k ⟨heq, hb⟩ => (heq (f k)).mpr hb)

def emptyNatSet : InternalNatSet := fun _ _ => False
def univNatSet : InternalNatSet := fun _ _ => True
def complNatSet (A : InternalNatSet) : InternalNatSet := fun k n => ¬ A k n
def interNatSet (A B : InternalNatSet) : InternalNatSet := fun k n => A k n ∧ B k n
def unionNatSet (A B : InternalNatSet) : InternalNatSet := fun k n => A k n ∨ B k n
def diffNatSet (A B : InternalNatSet) : InternalNatSet := fun k n => A k n ∧ ¬ B k n
def starNatSet (S : Nat → Prop) : InternalNatSet := fun _ n => S n

theorem memNatSet_empty (x : Hypernat) : ¬ memNatSet emptyNatSet x := by
  induction x using Quotient.ind with
  | _ f => exact Ultrafilter.U_empty_not_mem

theorem memNatSet_univ (x : Hypernat) : memNatSet univNatSet x := by
  induction x using Quotient.ind with
  | _ f => exact Ultrafilter.U_univ_mem

theorem memNatSet_compl (A : InternalNatSet) (x : Hypernat) :
    memNatSet (complNatSet A) x ↔ ¬ memNatSet A x := by
  induction x using Quotient.ind with
  | _ f => exact Ultrafilter.U_not_mem_iff.symm

theorem memNatSet_inter (A B : InternalNatSet) (x : Hypernat) :
    memNatSet (interNatSet A B) x ↔ memNatSet A x ∧ memNatSet B x := by
  induction x using Quotient.ind with
  | _ f =>
    constructor
    · intro h
      exact ⟨Ultrafilter.U_upward h (fun _ hk => hk.1),
             Ultrafilter.U_upward h (fun _ hk => hk.2)⟩
    · intro ⟨hA, hB⟩; exact Ultrafilter.U_inter hA hB

theorem memNatSet_union (A B : InternalNatSet) (x : Hypernat) :
    memNatSet (unionNatSet A B) x ↔ memNatSet A x ∨ memNatSet B x := by
  induction x using Quotient.ind with
  | _ f =>
    constructor
    · intro h
      by_cases hA : Ultrafilter.U (fun k => A k (f k))
      · exact Or.inl hA
      · right
        have hAc : Ultrafilter.U (fun k => ¬ A k (f k)) := Ultrafilter.U_not_mem_iff.mp hA
        exact Ultrafilter.U_upward (Ultrafilter.U_inter h hAc)
          (fun _ ⟨hab, hna⟩ => hab.resolve_left hna)
    · rintro (hA | hB)
      · exact Ultrafilter.U_upward hA (fun _ => Or.inl)
      · exact Ultrafilter.U_upward hB (fun _ => Or.inr)

theorem memNatSet_diff (A B : InternalNatSet) (x : Hypernat) :
    memNatSet (diffNatSet A B) x ↔ memNatSet A x ∧ ¬ memNatSet B x := by
  change memNatSet (interNatSet A (complNatSet B)) x ↔ _
  rw [memNatSet_inter, memNatSet_compl]

theorem memNatSet_starNatSet_ofNat (S : Nat → Prop) (n : Nat) :
    memNatSet (starNatSet S) (Hypernat.ofNat n) ↔ S n := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    exact Ultrafilter.U_empty_not_mem (Ultrafilter.U_upward h (fun _ hs => hn hs))
  · intro hn
    exact Ultrafilter.U_upward Ultrafilter.U_univ_mem (fun _ _ => hn)

-- ============================================================================
-- Internal Subsets of *ℝ
-- ============================================================================

/-- Internal subset of `*ℝ`, represented by a sequence of standard subsets `A_k ⊆ R`. -/
def InternalRealSet : Type := Nat → R → Prop

/-- Well-definedness of membership in an `InternalRealSet` under `HypEquiv`. -/
theorem memRealSet_resp (A : InternalRealSet) {f g : Nat → R} (h : HypEquiv f g) :
    Ultrafilter.U (fun k => A k (f k)) = Ultrafilter.U (fun k => A k (g k)) :=
  propext ⟨
    fun hf => Ultrafilter.U_upward (Ultrafilter.U_inter h hf) (fun _ ⟨heq, ha⟩ => heq ▸ ha),
    fun hg => Ultrafilter.U_upward (Ultrafilter.U_inter h hg) (fun _ ⟨heq, ha⟩ => heq.symm ▸ ha)
  ⟩

/-- Membership predicate for an internal subset of `*ℝ`. -/
def memRealSet (A : InternalRealSet) : *ℝ → Prop :=
  Quotient.lift (fun g => Ultrafilter.U (fun k => A k (g k)))
    (fun _ _ h => memRealSet_resp A h)

/-- Ultrafilter equivalence of two internal subsets of `*ℝ`. -/
def InternalRealSetEquiv (A B : InternalRealSet) : Prop :=
  Ultrafilter.U (fun k => ∀ r : R, A k r ↔ B k r)

/-- Extensionally equivalent internal subsets of `*ℝ` have identical membership on `*ℝ`. -/
theorem internalRealSet_mem_congr {A B : InternalRealSet} (h : InternalRealSetEquiv A B)
    (x : *ℝ) : memRealSet A x ↔ memRealSet B x := by
  induction x using Quotient.ind with
  | _ g =>
    constructor
    · intro hA
      exact Ultrafilter.U_upward (Ultrafilter.U_inter h hA) (fun k ⟨heq, ha⟩ => (heq (g k)).mp ha)
    · intro hB
      exact Ultrafilter.U_upward (Ultrafilter.U_inter h hB) (fun k ⟨heq, hb⟩ => (heq (g k)).mpr hb)

def emptyRealSet : InternalRealSet := fun _ _ => False
def univRealSet : InternalRealSet := fun _ _ => True
def complRealSet (A : InternalRealSet) : InternalRealSet := fun k r => ¬ A k r
def interRealSet (A B : InternalRealSet) : InternalRealSet := fun k r => A k r ∧ B k r
def unionRealSet (A B : InternalRealSet) : InternalRealSet := fun k r => A k r ∨ B k r
def diffRealSet (A B : InternalRealSet) : InternalRealSet := fun k r => A k r ∧ ¬ B k r
def starRealSet (S : R → Prop) : InternalRealSet := fun _ r => S r

theorem memRealSet_empty (x : *ℝ) : ¬ memRealSet emptyRealSet x := by
  induction x using Quotient.ind with
  | _ g => exact Ultrafilter.U_empty_not_mem

theorem memRealSet_univ (x : *ℝ) : memRealSet univRealSet x := by
  induction x using Quotient.ind with
  | _ g => exact Ultrafilter.U_univ_mem

theorem memRealSet_compl (A : InternalRealSet) (x : *ℝ) :
    memRealSet (complRealSet A) x ↔ ¬ memRealSet A x := by
  induction x using Quotient.ind with
  | _ g => exact Ultrafilter.U_not_mem_iff.symm

theorem memRealSet_inter (A B : InternalRealSet) (x : *ℝ) :
    memRealSet (interRealSet A B) x ↔ memRealSet A x ∧ memRealSet B x := by
  induction x using Quotient.ind with
  | _ g =>
    constructor
    · intro h
      exact ⟨Ultrafilter.U_upward h (fun _ hk => hk.1),
             Ultrafilter.U_upward h (fun _ hk => hk.2)⟩
    · intro ⟨hA, hB⟩; exact Ultrafilter.U_inter hA hB

theorem memRealSet_union (A B : InternalRealSet) (x : *ℝ) :
    memRealSet (unionRealSet A B) x ↔ memRealSet A x ∨ memRealSet B x := by
  induction x using Quotient.ind with
  | _ g =>
    constructor
    · intro h
      by_cases hA : Ultrafilter.U (fun k => A k (g k))
      · exact Or.inl hA
      · right
        have hAc : Ultrafilter.U (fun k => ¬ A k (g k)) := Ultrafilter.U_not_mem_iff.mp hA
        exact Ultrafilter.U_upward (Ultrafilter.U_inter h hAc)
          (fun _ ⟨hab, hna⟩ => hab.resolve_left hna)
    · rintro (hA | hB)
      · exact Ultrafilter.U_upward hA (fun _ => Or.inl)
      · exact Ultrafilter.U_upward hB (fun _ => Or.inr)

theorem memRealSet_diff (A B : InternalRealSet) (x : *ℝ) :
    memRealSet (diffRealSet A B) x ↔ memRealSet A x ∧ ¬ memRealSet B x := by
  change memRealSet (interRealSet A (complRealSet B)) x ↔ _
  rw [memRealSet_inter, memRealSet_compl]

theorem memRealSet_starRealSet_ofReal (S : R → Prop) (r : R) :
    memRealSet (starRealSet S) (Hyperreal.ofReal r) ↔ S r := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hr
    exact Ultrafilter.U_empty_not_mem (Ultrafilter.U_upward h (fun _ hs => hr hs))
  · intro hr
    exact Ultrafilter.U_upward Ultrafilter.U_univ_mem (fun _ _ => hr)

-- ============================================================================
-- Internal Sequences `*ℕ → *ℝ`
-- ============================================================================

/-- Internal sequence of hyperreals, represented by `a : Nat → Nat → R`. -/
def InternalRealSeq : Type := Nat → Nat → R

private theorem evalSeq_resp (a : InternalRealSeq) {f g : Nat → Nat} (h : HypNatEquiv f g) :
    HypEquiv (fun k => a k (f k)) (fun k => a k (g k)) :=
  Ultrafilter.U_upward h (fun k hk => congrArg (a k) hk)

/-- Evaluation of an internal sequence at a hypernatural `n : Hypernat`. -/
def evalSeq (a : InternalRealSeq) : Hypernat → *ℝ :=
  Quotient.lift (fun f => Hyperreal.mk (fun k => a k (f k)))
    (fun _ _ h => Quotient.sound (evalSeq_resp a h))

theorem evalSeq_ofNat (a : InternalRealSeq) (n : Nat) :
    evalSeq a (Hypernat.ofNat n) = Hyperreal.mk (fun k => a k n) := rfl

theorem evalSeq_starSeq (s : Nat → R) (n : Hypernat) :
    evalSeq (fun _ => s) n = Hyperreal.seqExt s n := by
  induction n using Quotient.ind with
  | _ f => rfl

-- ============================================================================
-- Internal Induction on `*ℕ`
-- ============================================================================

private theorem exists_induction_break (P : Nat → Prop) :
    ∀ n : Nat, P 0 → ¬ P n → ∃ m : Nat, P m ∧ ¬ P (m + 1)
  | 0, h0, hn => absurd h0 hn
  | n + 1, h0, hn1 => by
    by_cases hn : P n
    · exact ⟨n, hn, hn1⟩
    · exact exists_induction_break P n h0 hn

/-- **Internal Induction** on `*ℕ`: if an internal subset `A` contains `0` and is closed
    under `hnat_succ`, then it contains every hypernatural. -/
theorem internal_induction (A : InternalNatSet)
    (h0 : memNatSet A (Hypernat.ofNat 0))
    (hstep : ∀ n : Hypernat, memNatSet A n → memNatSet A (Hypernat.hnat_succ n)) :
    ∀ n : Hypernat, memNatSet A n := by
  intro n
  induction n using Quotient.ind with
  | _ f =>
    apply Classical.byContradiction
    intro hnot
    have hnotU : Ultrafilter.U (fun k => ¬ A k (f k)) := Ultrafilter.U_not_mem_iff.mp hnot
    have hboth : Ultrafilter.U (fun k => A k 0 ∧ ¬ A k (f k)) :=
      Ultrafilter.U_inter h0 hnotU
    have hex : ∀ k : Nat, A k 0 ∧ ¬ A k (f k) → ∃ m : Nat, A k m ∧ ¬ A k (m + 1) :=
      fun k ⟨hk0, hkf⟩ => exists_induction_break (A k) (f k) hk0 hkf
    let m : Nat → Nat := fun k =>
      @dite Nat (A k 0 ∧ ¬ A k (f k)) (Classical.propDecidable _)
        (fun h => Classical.choose (hex k h))
        (fun _ => 0)
    have hAm : memNatSet A (Hypernat.mk m) := by
      change Ultrafilter.U (fun k => A k (m k))
      refine Ultrafilter.U_upward hboth fun k hk => ?_
      dsimp only [m]
      rw [dite_eq_left hk]
      exact (Classical.choose_spec (hex k hk)).1
    have hNotSucc : ¬ memNatSet A (Hypernat.hnat_succ (Hypernat.mk m)) := by
      intro hS
      have hBothBad : Ultrafilter.U (fun k => A k (m k + 1) ∧ ¬ A k (m k + 1)) := by
        refine Ultrafilter.U_upward (Ultrafilter.U_inter hboth hS) fun k ⟨hk, hsk⟩ => ?_
        refine ⟨hsk, ?_⟩
        dsimp only [m]
        rw [dite_eq_left hk]
        exact (Classical.choose_spec (hex k hk)).2
      exact Ultrafilter.U_empty_not_mem (Ultrafilter.U_upward hBothBad (fun _ ⟨ha, hna⟩ => hna ha))
    exact hNotSucc (hstep (Hypernat.mk m) hAm)

-- ============================================================================
-- Overspill & Underspill Principles
-- ============================================================================

private noncomputable def maxPrefix (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    @dite Nat (∀ j : Nat, j ≤ n + 1 → P j) (Classical.propDecidable _)
      (fun _ => n + 1)
      (fun _ => maxPrefix P n)

private theorem maxPrefix_spec (P : Nat → Prop) :
    ∀ k : Nat, P 0 → ∀ j : Nat, j ≤ maxPrefix P k → P j
  | 0, h0, j, hj => by
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    rw [hj0]; exact h0
  | k + 1, h0, j, hj => by
    unfold maxPrefix at hj
    by_cases hall : ∀ i : Nat, i ≤ k + 1 → P i
    · rw [dite_eq_left hall] at hj
      exact hall j hj
    · rw [dite_eq_right hall] at hj
      exact maxPrefix_spec P k h0 j hj

private theorem maxPrefix_ge (P : Nat → Prop) :
    ∀ k n : Nat, n ≤ k → (∀ j : Nat, j ≤ n → P j) → n ≤ maxPrefix P k
  | 0, n, hnk, _ => Nat.le_trans hnk (Nat.le_refl 0)
  | k + 1, n, hnk, hP => by
    unfold maxPrefix
    by_cases hall : ∀ i : Nat, i ≤ k + 1 → P i
    · rw [dite_eq_left hall]; exact hnk
    · rw [dite_eq_right hall]
      have hne : n ≠ k + 1 := by
        intro heq; subst heq; exact hall hP
      have hle : n ≤ k := by omega
      exact maxPrefix_ge P k n hle hP

private theorem U_forall_le {P : Nat → Nat → Prop}
    (h : ∀ j : Nat, Ultrafilter.U (fun k => P k j)) :
    ∀ n : Nat, Ultrafilter.U (fun k => ∀ j : Nat, j ≤ n → P k j)
  | 0 => Ultrafilter.U_upward (h 0) (fun _ h0 j hj => (Nat.eq_zero_of_le_zero hj) ▸ h0)
  | n + 1 =>
    Ultrafilter.U_upward (Ultrafilter.U_inter (U_forall_le h n) (h (n + 1)))
      (fun _ ⟨hprev, hsucc⟩ j hj => by
        by_cases heq : j = n + 1
        · rw [heq]; exact hsucc
        · exact hprev j (by omega))

/-- Strong **Overspill Principle**: if an internal subset `A` of `*ℕ` contains every
    standard `ofNat n`, then there exists an infinite hypernatural `ω` such that `A`
    contains every hypernatural `k ≤ ω`. -/
theorem overspill_nat_prefix (A : InternalNatSet)
    (hstd : ∀ n : Nat, memNatSet A (Hypernat.ofNat n)) :
    ∃ ω : Hypernat, Hypernat.IsInfinite ω ∧
      ∀ k : Hypernat, Hypernat.hnat_le k ω → memNatSet A k := by
  let f : Nat → Nat := fun k => maxPrefix (A k) k
  let ω : Hypernat := Hypernat.mk f
  have hprefix_all : ∀ n : Nat, Ultrafilter.U (fun k => ∀ j : Nat, j ≤ n → A k j) :=
    U_forall_le (fun j => hstd j)
  have hω_inf : Hypernat.IsInfinite ω := by
    intro n
    change Ultrafilter.U (fun k => n < maxPrefix (A k) k)
    have hcof : Ultrafilter.U (fun k => n + 1 ≤ k) :=
      Ultrafilter.U_cofinite ⟨n + 1, fun _ hk => hk⟩
    exact Ultrafilter.U_upward (Ultrafilter.U_inter hcof (hprefix_all (n + 1)))
      (fun k ⟨hnk, hpre⟩ => Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (maxPrefix_ge (A k) k (n + 1) hnk hpre))
  refine ⟨ω, hω_inf, fun k hk => ?_⟩
  induction k using Quotient.ind with
  | _ g =>
    change Ultrafilter.U (fun m => A m (g m))
    have h0 : Ultrafilter.U (fun m => A m 0) := hstd 0
    exact Ultrafilter.U_upward (Ultrafilter.U_inter h0 hk)
      (fun m ⟨hm0, hgm⟩ => maxPrefix_spec (A m) m hm0 (g m) hgm)

/-- **Overspill Principle**: if an internal subset `A` of `*ℕ` contains every standard
    `ofNat n`, then it contains some infinite hypernatural `ω`. -/
theorem overspill_nat (A : InternalNatSet)
    (hstd : ∀ n : Nat, memNatSet A (Hypernat.ofNat n)) :
    ∃ ω : Hypernat, Hypernat.IsInfinite ω ∧ memNatSet A ω := by
  obtain ⟨ω, hω, hpre⟩ := overspill_nat_prefix A hstd
  exact ⟨ω, hω, hpre ω (Hypernat.hnat_le_refl ω)⟩

/-- **Underspill Principle**: if an internal subset `A` of `*ℕ` contains every infinite
    hypernatural, then it contains some standard `ofNat n`. -/
theorem underspill_nat (A : InternalNatSet)
    (hinf : ∀ ω : Hypernat, Hypernat.IsInfinite ω → memNatSet A ω) :
    ∃ n : Nat, memNatSet A (Hypernat.ofNat n) := by
  apply Classical.byContradiction
  intro hno
  have hcomp : ∀ n : Nat, memNatSet (complNatSet A) (Hypernat.ofNat n) := fun n =>
    (memNatSet_compl A (Hypernat.ofNat n)).mpr (fun hn => hno ⟨n, hn⟩)
  obtain ⟨ω, hωinf, hωc⟩ := overspill_nat (complNatSet A) hcomp
  exact (memNatSet_compl A ω).mp hωc (hinf ω hωinf)

-- ============================================================================
-- Robinson's Sequential Lemma
-- ============================================================================

/-- **Robinson's Sequential Lemma**: if an internal sequence `a` of hyperreals has
    `a (ofNat n) ≈ 0` for all standard `n : Nat`, then there exists an infinite
    `ν : Hypernat` such that `a k ≈ 0` for all `k ≤ ν`. -/
theorem robinson_sequential_lemma (a : InternalRealSeq)
    (hstd : ∀ n : Nat, Hyperreal.Infinitesimal (evalSeq a (Hypernat.ofNat n))) :
    ∃ ν : Hypernat, Hypernat.IsInfinite ν ∧
      ∀ k : Hypernat, Hypernat.hnat_le k ν → Hyperreal.Infinitesimal (evalSeq a k) := by
  let A : InternalNatSet := fun m j =>
    ∀ i : Nat, i ≤ j → R.rabs (a m i) < R.inv (R.ofNat (j + 1))
  have hAstd : ∀ n : Nat, memNatSet A (Hypernat.ofNat n) := by
    intro n
    change Ultrafilter.U (fun m => ∀ i : Nat, i ≤ n → R.rabs (a m i) < R.inv (R.ofNat (n + 1)))
    have hpos : (0 : R) < R.inv (R.ofNat (n + 1)) :=
      R.inv_pos (R.ofNat_lt_ofNat (Nat.zero_lt_succ n))
    have hpoint : ∀ i : Nat, Ultrafilter.U (fun m => R.rabs (a m i) < R.inv (R.ofNat (n + 1))) := by
      intro i
      have hi := hstd i (R.inv (R.ofNat (n + 1))) hpos
      rw [evalSeq_ofNat, Hyperreal.habs_mk] at hi
      exact hi
    exact U_forall_le hpoint n
  obtain ⟨ν, hνinf, hνA⟩ := overspill_nat A hAstd
  refine ⟨ν, hνinf, fun k hk r hr => ?_⟩
  obtain ⟨N, hN⟩ := R.archimedean_inv hr
  induction ν using Quotient.ind with
  | _ f =>
    induction k using Quotient.ind with
    | _ g =>
      have hU_inf : Ultrafilter.U (fun m => N < f m) := hνinf N
      have hU_A : Ultrafilter.U (fun m => ∀ i : Nat, i ≤ f m → R.rabs (a m i) < R.inv (R.ofNat (f m + 1))) := hνA
      have hU_le : Ultrafilter.U (fun m => g m ≤ f m) := hk
      change Hyperreal.habs (Hyperreal.mk (fun m => a m (g m))) < Hyperreal.ofReal r
      rw [Hyperreal.habs_mk]
      refine Ultrafilter.U_upward (Ultrafilter.U_inter (Ultrafilter.U_inter hU_inf hU_A) hU_le) ?_
      intro m ⟨⟨hNlt, hAm⟩, hgmf⟩
      have h1 : R.rabs (a m (g m)) < R.inv (R.ofNat (f m + 1)) := hAm (g m) hgmf
      have h2 : R.inv (R.ofNat (f m + 1)) ≤ R.inv (R.ofNat (N + 1)) :=
        R.inv_le_inv_of_le (R.ofNat_lt_ofNat (Nat.zero_lt_succ N))
          (R.ofNat_le_ofNat (Nat.succ_le_succ (Nat.le_of_lt hNlt)))
      exact R.lt_trans (R.lt_of_lt_of_le h1 h2) hN

-- ============================================================================
-- Core First-Order Transfer Principle Lemmas
-- ============================================================================

/-- Universal transfer on `ℕ` vs `*ℕ`. -/
theorem transfer_forall_nat (P : Nat → Prop) :
    (∀ n : Nat, P n) ↔ (∀ n : Hypernat, memNatSet (starNatSet P) n) := by
  constructor
  · intro h n
    induction n using Quotient.ind with
    | _ f => exact Ultrafilter.U_upward Ultrafilter.U_univ_mem (fun k _ => h (f k))
  · intro h n
    exact (memNatSet_starNatSet_ofNat P n).mp (h (Hypernat.ofNat n))

/-- Existential transfer on `ℕ` vs `*ℕ`. -/
theorem transfer_exists_nat (P : Nat → Prop) :
    (∃ n : Nat, P n) ↔ (∃ n : Hypernat, memNatSet (starNatSet P) n) := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨Hypernat.ofNat n, (memNatSet_starNatSet_ofNat P n).mpr hn⟩
  · rintro ⟨n, hn⟩
    induction n using Quotient.ind with
    | _ f =>
      apply Classical.byContradiction
      intro hno
      exact Ultrafilter.U_empty_not_mem (Ultrafilter.U_upward hn (fun k hk => hno ⟨f k, hk⟩))

/-- Universal transfer on `R` vs `*ℝ`. -/
theorem transfer_forall_real (P : R → Prop) :
    (∀ r : R, P r) ↔ (∀ x : *ℝ, memRealSet (starRealSet P) x) := by
  constructor
  · intro h x
    induction x using Quotient.ind with
    | _ g => exact Ultrafilter.U_upward Ultrafilter.U_univ_mem (fun k _ => h (g k))
  · intro h r
    exact (memRealSet_starRealSet_ofReal P r).mp (h (Hyperreal.ofReal r))

/-- Existential transfer on `R` vs `*ℝ`. -/
theorem transfer_exists_real (P : R → Prop) :
    (∃ r : R, P r) ↔ (∃ x : *ℝ, memRealSet (starRealSet P) x) := by
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨Hyperreal.ofReal r, (memRealSet_starRealSet_ofReal P r).mpr hr⟩
  · rintro ⟨x, hx⟩
    induction x using Quotient.ind with
    | _ g =>
      apply Classical.byContradiction
      intro hno
      exact Ultrafilter.U_empty_not_mem (Ultrafilter.U_upward hx (fun k hk => hno ⟨g k, hk⟩))

/-- Bounded universal transfer on a closed interval `[a, b]`. -/
theorem transfer_forall_real_interval (a b : R) (P : R → Prop) :
    (∀ r : R, a ≤ r → r ≤ b → P r) ↔
    (∀ x : *ℝ, Hyperreal.ofReal a ≤ x → x ≤ Hyperreal.ofReal b → memRealSet (starRealSet P) x) := by
  constructor
  · intro h x hax hxb
    induction x using Quotient.ind with
    | _ g =>
      exact Ultrafilter.U_upward (Ultrafilter.U_inter hax hxb)
        (fun k ⟨ha, hb⟩ => h (g k) ha hb)
  · intro h r ha hb
    exact (memRealSet_starRealSet_ofReal P r).mp
      (h (Hyperreal.ofReal r) (Hyperreal.ofReal_le_ofReal ha) (Hyperreal.ofReal_le_ofReal hb))

/-- Bounded existential transfer on a closed interval `[a, b]`. -/
theorem transfer_exists_real_interval (a b : R) (P : R → Prop) :
    (∃ r : R, a ≤ r ∧ r ≤ b ∧ P r) ↔
    (∃ x : *ℝ, Hyperreal.ofReal a ≤ x ∧ x ≤ Hyperreal.ofReal b ∧ memRealSet (starRealSet P) x) := by
  constructor
  · rintro ⟨r, ha, hb, hr⟩
    exact ⟨Hyperreal.ofReal r, Hyperreal.ofReal_le_ofReal ha, Hyperreal.ofReal_le_ofReal hb,
      (memRealSet_starRealSet_ofReal P r).mpr hr⟩
  · rintro ⟨x, hax, hxb, hx⟩
    induction x using Quotient.ind with
    | _ g =>
      apply Classical.byContradiction
      intro hno
      exact Ultrafilter.U_empty_not_mem
        (Ultrafilter.U_upward (Ultrafilter.U_inter (Ultrafilter.U_inter hax hxb) hx)
          (fun k ⟨⟨ha, hb⟩, hp⟩ => hno ⟨g k, ha, hb, hp⟩))

end InternalTransfer

end PureNSA
