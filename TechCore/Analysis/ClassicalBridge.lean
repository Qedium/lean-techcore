/-
  TechCore.Analysis.ClassicalBridge
  Bidirectional bridge between classical Weierstrass ε-δ definitions
  (continuity and derivative over `PureNSA.R`) and nonstandard analysis
  definitions (`NSAContinuousAt`, `HasNSADerivAt`) over `PureNSA.Hyperreal`.
-/
import TechCore.Analysis.Nonstandard.Calculus

set_option autoImplicit false

namespace PureNSA
namespace ClassicalBridge

/-- Classical Weierstrass ε-δ continuity of `f : R → R` at `a : R`. -/
def ClassicalContinuousAt (f : R → R) (a : R) : Prop :=
  ∀ ε : R, 0 < ε → ∃ δ : R, 0 < δ ∧
    ∀ x : R, R.rabs (x - a) < δ → R.rabs (f x - f a) < ε

/-- Classical ε-δ derivative of `f : R → R` at `a : R` equals `L : R`. -/
def HasClassicalDerivAt (f : R → R) (a L : R) : Prop :=
  ∀ ε : R, 0 < ε → ∃ δ : R, 0 < δ ∧
    ∀ h : R, h ≠ 0 → R.rabs h < δ → R.rabs ((f (a + h) - f a) / h - L) < ε

private theorem inv_succ_pos (k : Nat) : (0 : R) < R.inv (R.ofNat (k + 1)) :=
  R.inv_pos (R.ofNat_lt_ofNat (Nat.succ_pos k))

private theorem habs_sub_mk_of_starExt (f : R → R) (a : R) (g : Nat → R) :
    Hyperreal.habs (Hyperreal.starExt f (Hyperreal.mk g) - Hyperreal.ofReal (f a)) =
    Hyperreal.mk (fun k => R.rabs (f (g k) - f a)) := by
  change Hyperreal.habs (Hyperreal.mk (fun k => f (g k) - f a)) = _
  exact Hyperreal.habs_mk (fun k => f (g k) - f a)

private theorem starExt_mk_div (f : R → R) (a : R) (h : Nat → R) :
    (Hyperreal.starExt f (Hyperreal.ofReal a + Hyperreal.mk h) - Hyperreal.ofReal (f a)) /
      Hyperreal.mk h =
    Hyperreal.mk (fun k => (f (a + h k) - f a) / h k) := by
  change Hyperreal.mk (fun k => (f (a + h k) - f a) * R.inv (h k)) =
         Hyperreal.mk (fun k => (f (a + h k) - f a) / h k)
  rfl

/-- Classical ε-δ continuity at `a` implies NSA continuity of `starExt f` at `ofReal a`. -/
theorem nsaContinuousAt_of_classicalContinuousAt {f : R → R} {a : R}
    (hf : ClassicalContinuousAt f a) :
    Hyperreal.NSAContinuousAt (Hyperreal.starExt f) (Hyperreal.ofReal a) := by
  intro x hx ε hε
  obtain ⟨δ, hδ, hstep⟩ := hf ε hε
  have hdx : Hyperreal.habs (x - Hyperreal.ofReal a) < Hyperreal.ofReal δ := hx δ hδ
  rw [Hyperreal.starExt_ofReal]
  induction x using Quotient.ind with
  | _ g =>
    have hU : Ultrafilter.U (fun k => R.rabs (g k - a) < δ) := by
      have h1 : Hyperreal.mk (fun k => R.rabs (g k - a)) < Hyperreal.ofReal δ := by
        rw [← Hyperreal.habs_mk (fun k => g k - a)]
        exact hdx
      exact h1
    change Hyperreal.habs (Hyperreal.starExt f (Hyperreal.mk g) - Hyperreal.ofReal (f a)) <
      Hyperreal.ofReal ε
    rw [habs_sub_mk_of_starExt]
    exact Ultrafilter.U_upward hU (fun k hk => hstep (g k) hk)

/-- NSA continuity of `starExt f` at `ofReal a` implies classical ε-δ continuity at `a`. -/
theorem classicalContinuousAt_of_nsaContinuousAt {f : R → R} {a : R}
    (hf : Hyperreal.NSAContinuousAt (Hyperreal.starExt f) (Hyperreal.ofReal a)) :
    ClassicalContinuousAt f a := by
  apply Classical.byContradiction
  intro hnot
  have hex : ∃ ε : R, 0 < ε ∧ ∀ δ : R, 0 < δ →
      ∃ x : R, R.rabs (x - a) < δ ∧ ε ≤ R.rabs (f x - f a) := by
    apply Classical.byContradiction
    intro hno
    apply hnot
    intro ε hε
    apply Classical.byContradiction
    intro hnoδ
    apply hno
    refine ⟨ε, hε, fun δ hδ => ?_⟩
    apply Classical.byContradiction
    intro hnox
    apply hnoδ
    refine ⟨δ, hδ, fun x hx => ?_⟩
    apply R.not_le.mp
    intro hle
    exact hnox ⟨x, hx, hle⟩
  obtain ⟨ε, hε, hstep⟩ := hex
  let g : Nat → R := fun k => Classical.choose (hstep (R.inv (R.ofNat (k + 1))) (inv_succ_pos k))
  have hg_lt : ∀ k, R.rabs (g k - a) < R.inv (R.ofNat (k + 1)) :=
    fun k => (Classical.choose_spec (hstep (R.inv (R.ofNat (k + 1))) (inv_succ_pos k))).1
  have hg_ge : ∀ k, ε ≤ R.rabs (f (g k) - f a) :=
    fun k => (Classical.choose_spec (hstep (R.inv (R.ofNat (k + 1))) (inv_succ_pos k))).2
  let x : Hyperreal := Hyperreal.mk g
  have hx_close : x ≈ Hyperreal.ofReal a := by
    intro η hη
    obtain ⟨n, hn⟩ := R.archimedean_inv hη
    change Hyperreal.habs (Hyperreal.mk (fun k => g k - a)) < Hyperreal.ofReal η
    rw [Hyperreal.habs_mk]
    exact Ultrafilter.U_cofinite ⟨n, fun k hk =>
      R.lt_trans (hg_lt k) (R.lt_of_le_of_lt
        (R.inv_le_inv_of_le (R.ofNat_lt_ofNat (Nat.succ_pos n))
          (R.ofNat_le_ofNat (Nat.succ_le_succ hk))) hn)⟩
  have hcl : Hyperreal.habs (Hyperreal.starExt f x - Hyperreal.ofReal (f a)) <
      Hyperreal.ofReal ε := by
    have := hf x hx_close ε hε
    rwa [Hyperreal.starExt_ofReal] at this
  have hge : Hyperreal.ofReal ε ≤
      Hyperreal.habs (Hyperreal.starExt f x - Hyperreal.ofReal (f a)) := by
    rw [habs_sub_mk_of_starExt]
    exact Ultrafilter.U_upward Ultrafilter.U_univ_mem (fun k _ => hg_ge k)
  exact Hyperreal.lt_irrefl (Hyperreal.ofReal ε) (Hyperreal.lt_of_le_of_lt hge hcl)

/-- Bidirectional equivalence between classical Weierstrass ε-δ continuity
    and nonstandard continuity of `starExt f` at `ofReal a`. -/
theorem classicalContinuousAt_iff_nsaContinuousAt (f : R → R) (a : R) :
    ClassicalContinuousAt f a ↔
    Hyperreal.NSAContinuousAt (Hyperreal.starExt f) (Hyperreal.ofReal a) :=
  ⟨nsaContinuousAt_of_classicalContinuousAt, classicalContinuousAt_of_nsaContinuousAt⟩

/-- Classical ε-δ derivative implies `Hyperreal.NSADiffAt` of `starExt f` at `ofReal a`. -/
theorem nsaDiffAt_of_hasClassicalDerivAt {f : R → R} {a L : R}
    (hf : HasClassicalDerivAt f a L) :
    Hyperreal.NSADiffAt (Hyperreal.starExt f) (Hyperreal.ofReal a) L := by
  have hclose : ∀ dx : Hyperreal, Hyperreal.Infinitesimal dx → dx ≠ 0 →
      ((Hyperreal.starExt f (Hyperreal.ofReal a + dx) -
        Hyperreal.starExt f (Hyperreal.ofReal a)) / dx) ≈ Hyperreal.ofReal L := by
    intro dx hdx hdx_ne ε hε
    obtain ⟨δ, hδ, hstep⟩ := hf ε hε
    have hdx_lt : Hyperreal.habs dx < Hyperreal.ofReal δ := hdx δ hδ
    rw [Hyperreal.starExt_ofReal]
    induction dx using Quotient.ind with
    | _ h =>
      have hU_lt : Ultrafilter.U (fun k => R.rabs (h k) < δ) := by
        have h1 : Hyperreal.mk (fun k => R.rabs (h k)) < Hyperreal.ofReal δ := by
          rw [← Hyperreal.habs_mk h]
          exact hdx_lt
        exact h1
      have hU_ne : Ultrafilter.U (fun k => h k ≠ 0) := by
        apply Classical.byContradiction
        intro hnot
        have hzero : Ultrafilter.U (fun k => ¬ h k ≠ 0) :=
          (Ultrafilter.U_ultra (fun k => h k ≠ 0)).resolve_left hnot
        apply hdx_ne
        apply Quotient.sound
        exact Ultrafilter.U_upward hzero (fun k hk => Classical.byContradiction (fun hne => hk hne))
      have hU_both : Ultrafilter.U (fun k => h k ≠ 0 ∧ R.rabs (h k) < δ) :=
        Ultrafilter.U_inter hU_ne hU_lt
      change Hyperreal.habs
        ((Hyperreal.starExt f (Hyperreal.ofReal a + Hyperreal.mk h) - Hyperreal.ofReal (f a)) /
          Hyperreal.mk h - Hyperreal.ofReal L) < Hyperreal.ofReal ε
      rw [starExt_mk_div]
      change Hyperreal.habs (Hyperreal.mk (fun k => (f (a + h k) - f a) / h k - L)) <
        Hyperreal.ofReal ε
      rw [Hyperreal.habs_mk]
      exact Ultrafilter.U_upward hU_both (fun k hk => hstep (h k) hk.1 hk.2)
  refine ⟨fun dx hdx hdx_ne => Hyperreal.st_eq_of_infClose (hclose dx hdx hdx_ne),
          fun dx hdx hdx_ne =>
            Hyperreal.finite_of_infClose (hclose dx hdx hdx_ne) (Hyperreal.finite_ofReal L)⟩

/-- Classical ε-δ derivative implies `Hyperreal.HasNSADerivAt` of `starExt f` at `ofReal a`. -/
theorem hasNSADerivAt_of_hasClassicalDerivAt {f : R → R} {a L : R}
    (hf : HasClassicalDerivAt f a L) :
    Hyperreal.HasNSADerivAt (Hyperreal.starExt f) (Hyperreal.ofReal a) L :=
  (nsaDiffAt_of_hasClassicalDerivAt hf).1

/-- `Hyperreal.NSADiffAt` of `starExt f` at `ofReal a` implies classical ε-δ derivative. -/
theorem hasClassicalDerivAt_of_nsaDiffAt {f : R → R} {a L : R}
    (hf : Hyperreal.NSADiffAt (Hyperreal.starExt f) (Hyperreal.ofReal a) L) :
    HasClassicalDerivAt f a L := by
  apply Classical.byContradiction
  intro hnot
  have hex : ∃ ε : R, 0 < ε ∧ ∀ δ : R, 0 < δ →
      ∃ h : R, h ≠ 0 ∧ R.rabs h < δ ∧ ε ≤ R.rabs ((f (a + h) - f a) / h - L) := by
    apply Classical.byContradiction
    intro hno
    apply hnot
    intro ε hε
    apply Classical.byContradiction
    intro hnoδ
    apply hno
    refine ⟨ε, hε, fun δ hδ => ?_⟩
    apply Classical.byContradiction
    intro hnoh
    apply hnoδ
    refine ⟨δ, hδ, fun h hne hlt => ?_⟩
    apply R.not_le.mp
    intro hle
    exact hnoh ⟨h, hne, hlt, hle⟩
  obtain ⟨ε, hε, hstep⟩ := hex
  let h : Nat → R := fun k => Classical.choose (hstep (R.inv (R.ofNat (k + 1))) (inv_succ_pos k))
  have hh_ne : ∀ k, h k ≠ 0 :=
    fun k => (Classical.choose_spec (hstep (R.inv (R.ofNat (k + 1))) (inv_succ_pos k))).1
  have hh_lt : ∀ k, R.rabs (h k) < R.inv (R.ofNat (k + 1)) :=
    fun k => (Classical.choose_spec (hstep (R.inv (R.ofNat (k + 1))) (inv_succ_pos k))).2.1
  have hh_ge : ∀ k, ε ≤ R.rabs ((f (a + h k) - f a) / h k - L) :=
    fun k => (Classical.choose_spec (hstep (R.inv (R.ofNat (k + 1))) (inv_succ_pos k))).2.2
  let dx : Hyperreal := Hyperreal.mk h
  have hdx_inf : Hyperreal.Infinitesimal dx := by
    intro η hη
    obtain ⟨n, hn⟩ := R.archimedean_inv hη
    change Hyperreal.habs (Hyperreal.mk h) < Hyperreal.ofReal η
    rw [Hyperreal.habs_mk]
    exact Ultrafilter.U_cofinite ⟨n, fun k hk =>
      R.lt_trans (hh_lt k) (R.lt_of_le_of_lt
        (R.inv_le_inv_of_le (R.ofNat_lt_ofNat (Nat.succ_pos n))
          (R.ofNat_le_ofNat (Nat.succ_le_succ hk))) hn)⟩
  have hdx_ne : dx ≠ 0 := by
    intro heq
    have hU : Ultrafilter.U (fun k => h k = 0) := Quotient.exact heq
    have hbot : Ultrafilter.U (fun _ : Nat => False) :=
      Ultrafilter.U_upward hU (fun k hk => hh_ne k hk)
    exact Ultrafilter.U_empty_not_mem hbot
  have hst : Hyperreal.st
      ((Hyperreal.starExt f (Hyperreal.ofReal a + dx) -
        Hyperreal.starExt f (Hyperreal.ofReal a)) / dx) = L :=
    hf.1 dx hdx_inf hdx_ne
  have hfin : Hyperreal.Finite
      ((Hyperreal.starExt f (Hyperreal.ofReal a + dx) -
        Hyperreal.starExt f (Hyperreal.ofReal a)) / dx) :=
    hf.2 dx hdx_inf hdx_ne
  have hcl : Hyperreal.habs
      ((Hyperreal.starExt f (Hyperreal.ofReal a + dx) - Hyperreal.ofReal (f a)) / dx -
        Hyperreal.ofReal L) < Hyperreal.ofReal ε := by
    have hspec := Hyperreal.st_spec hfin
    rw [hst, Hyperreal.starExt_ofReal] at hspec
    exact hspec ε hε
  have hge : Hyperreal.ofReal ε ≤ Hyperreal.habs
      ((Hyperreal.starExt f (Hyperreal.ofReal a + dx) - Hyperreal.ofReal (f a)) / dx -
        Hyperreal.ofReal L) := by
    rw [starExt_mk_div]
    change Hyperreal.ofReal ε ≤
      Hyperreal.habs (Hyperreal.mk (fun k => (f (a + h k) - f a) / h k - L))
    rw [Hyperreal.habs_mk]
    exact Ultrafilter.U_upward Ultrafilter.U_univ_mem (fun k _ => hh_ge k)
  exact Hyperreal.lt_irrefl (Hyperreal.ofReal ε) (Hyperreal.lt_of_le_of_lt hge hcl)

/-- Bidirectional equivalence between classical ε-δ derivative and `Hyperreal.NSADiffAt`. -/
theorem hasClassicalDerivAt_iff_nsaDiffAt (f : R → R) (a L : R) :
    HasClassicalDerivAt f a L ↔
    Hyperreal.NSADiffAt (Hyperreal.starExt f) (Hyperreal.ofReal a) L :=
  ⟨nsaDiffAt_of_hasClassicalDerivAt, hasClassicalDerivAt_of_nsaDiffAt⟩

/-- Uniqueness of classical derivative at a point. -/
theorem hasClassicalDerivAt_unique {f : R → R} {a L₁ L₂ : R}
    (h1 : HasClassicalDerivAt f a L₁) (h2 : HasClassicalDerivAt f a L₂) : L₁ = L₂ := by
  have hd1 := hasNSADerivAt_of_hasClassicalDerivAt h1 Hyperreal.eps Hyperreal.eps_infinitesimal
    (fun heq => Hyperreal.lt_irrefl 0 (heq ▸ Hyperreal.eps_pos))
  have hd2 := hasNSADerivAt_of_hasClassicalDerivAt h2 Hyperreal.eps Hyperreal.eps_infinitesimal
    (fun heq => Hyperreal.lt_irrefl 0 (heq ▸ Hyperreal.eps_pos))
  exact hd1.symm.trans hd2

/-- Classical differentiability at `a` implies classical continuity at `a`. -/
theorem classicalContinuousAt_of_hasClassicalDerivAt {f : R → R} {a L : R}
    (hf : HasClassicalDerivAt f a L) : ClassicalContinuousAt f a := by
  rw [classicalContinuousAt_iff_nsaContinuousAt]
  intro x hx
  by_cases heq : x = Hyperreal.ofReal a
  · rw [heq]; exact Hyperreal.infClose_refl _
  · let dx := x - Hyperreal.ofReal a
    have hdx_inf : Hyperreal.Infinitesimal dx := hx
    have hdx_ne : dx ≠ 0 := by
      intro hz
      exact heq ((Hyperreal.sub_eq_iff_eq_add.mp hz).trans (Hyperreal.zero_add _))
    have hdiff := nsaDiffAt_of_hasClassicalDerivAt hf
    have hfin := hdiff.2 dx hdx_inf hdx_ne
    have hadd : Hyperreal.ofReal a + dx = x := by
      change Hyperreal.ofReal a + (x - Hyperreal.ofReal a) = x
      rw [Hyperreal.sub_eq_add_neg, Hyperreal.add_comm x (-Hyperreal.ofReal a),
          ← Hyperreal.add_assoc, Hyperreal.add_neg_cancel, Hyperreal.zero_add]
    rw [hadd] at hfin
    have hprod :
        ((Hyperreal.starExt f x - Hyperreal.starExt f (Hyperreal.ofReal a)) / dx) * dx =
        Hyperreal.starExt f x - Hyperreal.starExt f (Hyperreal.ofReal a) := by
      rw [Hyperreal.div_eq_mul_inv, Hyperreal.mul_assoc, Hyperreal.inv_mul_cancel hdx_ne,
          Hyperreal.mul_one]
    change Hyperreal.Infinitesimal (Hyperreal.starExt f x - Hyperreal.starExt f (Hyperreal.ofReal a))
    rw [← hprod]
    exact Hyperreal.finite_mul_infinitesimal hfin hdx_inf

end ClassicalBridge
end PureNSA
