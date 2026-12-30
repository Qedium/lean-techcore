/-
  TechCore.Analysis.Nonstandard.SContinuity
  Pure Lean 4.36.0 (Init-only, zero Mathlib, zero sorry, zero custom axioms).

  Expanded Nonstandard Analysis Suite — Internal Functions, S-Continuity &
  Standard Shadow Theorem (via Underspill), Hyperfinite Sums, Nonstandard Series
  Convergence & Cauchy Tail Criterion, and Second-Order Nonstandard Taylor
  Linear-Quadratic Expansions.
-/
import TechCore.Analysis.Nonstandard.Topology

set_option autoImplicit false

namespace PureNSA

namespace SContinuity

open PureNSA.Hyperreal
open PureNSA.InternalTransfer
open PureNSA.Topology

-- ============================================================================
-- Internal Functions `*ℝ → *ℝ` and S-Continuity
-- ============================================================================

/-- An internal function `*ℝ → *ℝ`, represented by a sequence of standard functions `R → R`. -/
def InternalRealFun : Type := Nat → R → R

private theorem evalFun_resp (f : InternalRealFun) {g₁ g₂ : Nat → R} (h : HypEquiv g₁ g₂) :
    HypEquiv (fun k => f k (g₁ k)) (fun k => f k (g₂ k)) :=
  Ultrafilter.U_upward h (fun k hk => congrArg (f k) hk)

/-- Evaluation of an internal function at a hyperreal `x : *ℝ`. -/
def evalFun (f : InternalRealFun) : *ℝ → *ℝ :=
  Quotient.lift (fun g => mk (fun k => f k (g k)))
    (fun _ _ h => Quotient.sound (evalFun_resp f h))

theorem evalFun_starExt (h : R → R) (x : *ℝ) :
    evalFun (fun _ => h) x = starExt h x := by
  induction x using Quotient.ind with
  | _ g => rfl

/-- **S-continuity** of a function `f : *ℝ → *ℝ` at `x : *ℝ`. -/
def SContinuousAt (f : *ℝ → *ℝ) (x : *ℝ) : Prop :=
  ∀ y : *ℝ, y ≈ x → f y ≈ f x

/-- **S-continuity** on a subset `D : *ℝ → Prop`. -/
def SContinuousOn (f : *ℝ → *ℝ) (D : *ℝ → Prop) : Prop :=
  ∀ x : *ℝ, D x → SContinuousAt f x

theorem sContinuousAt_iff_nsaContinuousAt (f : *ℝ → *ℝ) (x : *ℝ) :
    SContinuousAt f x ↔ NSAContinuousAt f x :=
  Iff.rfl

/-- Classical ε-δ continuity of a standard function `g : R → R` at `x : R`. -/
def ClassicalContinuousAt (g : R → R) (x : R) : Prop :=
  ∀ ε : R, 0 < ε → ∃ δ : R, 0 < δ ∧ ∀ y : R, R.rabs (y - x) < δ → R.rabs (g y - g x) < ε

/-- **Standard Shadow Theorem** (proved via Underspill): if an internal function `f` is
    S-continuous at `ofReal x` and `evalFun f (ofReal x)` is finite, then its standard
    shadow `y ↦ st (evalFun f (ofReal y))` is classically ε-δ continuous at `x`. -/
theorem shadow_continuousAt (f : InternalRealFun) (x : R)
    (hfin : Hyperreal.Finite (evalFun f (ofReal x)))
    (hS : SContinuousAt (evalFun f) (ofReal x)) :
    ClassicalContinuousAt (fun y => st (evalFun f (ofReal y))) x := by
  intro ε hε
  let halfEps : R := ε * R.ofQ Q.half
  have hhalf_pos : 0 < halfEps := R.mul_pos hε R.ofQ_half_pos
  have hhalf_lt : halfEps < ε := by
    have hsum : halfEps + halfEps = ε := R.mul_half_add_mul_half ε
    rw [← hsum]
    have h := R.add_lt_add_left hhalf_pos halfEps
    rwa [R.add_zero] at h
  let A : InternalNatSet := fun k n =>
    ∀ y : R, R.rabs (y - x) < R.inv (R.ofNat (n + 1)) →
      R.rabs (f k y - f k x) < halfEps
  have hA_inf : ∀ ω : Hypernat, Hypernat.IsInfinite ω → memNatSet A ω := by
    intro ω hωinf
    induction ω using Quotient.ind with
    | _ φ =>
      apply Classical.byContradiction
      intro hnot
      have hnotU : Ultrafilter.U (fun k => ¬ A k (φ k)) := Ultrafilter.U_not_mem_iff.mp hnot
      have hex : ∀ k : Nat, ¬ A k (φ k) →
          ∃ y : R, R.rabs (y - x) < R.inv (R.ofNat (φ k + 1)) ∧
            halfEps ≤ R.rabs (f k y - f k x) := by
        intro k hk
        apply Classical.byContradiction
        intro hnone
        apply hk
        intro y hy
        apply R.not_le.mp
        intro hge
        exact hnone ⟨y, hy, hge⟩
      let g : Nat → R := fun k =>
        @dite R (¬ A k (φ k)) (Classical.propDecidable _)
          (fun hk => Classical.choose (hex k hk))
          (fun _ => x)
      have hgx : mk g ≈ ofReal x := by
        intro r hr
        obtain ⟨N, hN⟩ := R.archimedean_inv hr
        have hU_inf : Ultrafilter.U (fun k => N < φ k) := hωinf N
        change habs (mk (fun k => g k - x)) < ofReal r
        rw [habs_mk]
        refine Ultrafilter.U_upward (Ultrafilter.U_inter hU_inf hnotU) ?_
        intro k ⟨hNlt, hnk⟩
        dsimp only [g]
        rw [dite_eq_left hnk]
        have h1 : R.rabs (Classical.choose (hex k hnk) - x) < R.inv (R.ofNat (φ k + 1)) :=
          (Classical.choose_spec (hex k hnk)).1
        have h2 : R.inv (R.ofNat (φ k + 1)) ≤ R.inv (R.ofNat (N + 1)) :=
          R.inv_le_inv_of_le (R.ofNat_lt_ofNat (Nat.zero_lt_succ N))
            (R.ofNat_le_ofNat (Nat.succ_le_succ (Nat.le_of_lt hNlt)))
        exact R.lt_trans (R.lt_of_lt_of_le h1 h2) hN
      have hfg : evalFun f (mk g) ≈ evalFun f (ofReal x) := hS (mk g) hgx
      have hlt : habs (evalFun f (mk g) - evalFun f (ofReal x)) < ofReal halfEps :=
        hfg halfEps hhalf_pos
      change habs (mk (fun k => f k (g k) - f k x)) < ofReal halfEps at hlt
      rw [habs_mk] at hlt
      have hge : Ultrafilter.U (fun k => halfEps ≤ R.rabs (f k (g k) - f k x)) := by
        refine Ultrafilter.U_upward hnotU fun k hnk => ?_
        dsimp only [g]
        rw [dite_eq_left hnk]
        exact (Classical.choose_spec (hex k hnk)).2
      exact Ultrafilter.U_empty_not_mem
        (Ultrafilter.U_upward (Ultrafilter.U_inter hlt hge)
          (fun _ ⟨hl, hg⟩ => R.lt_irrefl halfEps (R.lt_of_le_of_lt hg hl)))
  obtain ⟨n, hn⟩ := underspill_nat A hA_inf
  refine ⟨R.inv (R.ofNat (n + 1)), R.inv_pos (R.ofNat_lt_ofNat (Nat.zero_lt_succ n)), ?_⟩
  intro y hy
  have hU_y : Ultrafilter.U (fun k => R.rabs (f k y - f k x) < halfEps) :=
    Ultrafilter.U_upward hn (fun k hk => hk y hy)
  have hdiff_le : habs (evalFun f (ofReal y) - evalFun f (ofReal x)) ≤ ofReal halfEps := by
    change habs (mk (fun k => f k y - f k x)) ≤ ofReal halfEps
    rw [habs_mk]
    exact Ultrafilter.U_upward hU_y (fun _ hk => R.le_of_lt hk)
  have hy_fin : Hyperreal.Finite (evalFun f (ofReal y)) := by
    obtain ⟨B, hB⟩ := hfin
    refine ⟨B + halfEps, ?_⟩
    have h1 : evalFun f (ofReal y) =
        (evalFun f (ofReal y) - evalFun f (ofReal x)) + evalFun f (ofReal x) := by
      rw [Hyperreal.sub_eq_add_neg, Hyperreal.add_assoc, Hyperreal.neg_add_cancel,
          Hyperreal.add_zero]
    rw [h1]
    calc habs ((evalFun f (ofReal y) - evalFun f (ofReal x)) + evalFun f (ofReal x))
        ≤ habs (evalFun f (ofReal y) - evalFun f (ofReal x)) + habs (evalFun f (ofReal x)) :=
          habs_add_le _ _
      _ ≤ ofReal halfEps + habs (evalFun f (ofReal x)) :=
          add_le_add_right hdiff_le _
      _ < ofReal halfEps + ofReal B :=
          add_lt_add_left hB _
      _ = ofReal (B + halfEps) := by rw [← ofReal_add, R.add_comm]
  have hst_sub : st (evalFun f (ofReal y)) - st (evalFun f (ofReal x)) =
      st (evalFun f (ofReal y) - evalFun f (ofReal x)) :=
    (st_sub hy_fin hfin).symm
  rw [hst_sub]
  have hle_pos : st (evalFun f (ofReal y) - evalFun f (ofReal x)) ≤ halfEps := by
    have h := st_le_of_le (finite_sub hy_fin hfin) (finite_ofReal halfEps)
      (le_trans (le_habs_self _) hdiff_le)
    rwa [st_ofReal] at h
  have hle_neg : -halfEps ≤ st (evalFun f (ofReal y) - evalFun f (ofReal x)) := by
    have hneg : ofReal (-halfEps) ≤ evalFun f (ofReal y) - evalFun f (ofReal x) := by
      rw [ofReal_neg]
      have h1 := (habs_le.mp hdiff_le).1
      exact h1
    have h := st_le_of_le (finite_ofReal (-halfEps)) (finite_sub hy_fin hfin) hneg
    rwa [st_ofReal] at h
  exact R.lt_of_le_of_lt (R.rabs_le.mpr ⟨hle_neg, hle_pos⟩) hhalf_lt

/-- **Standard Shadow Theorem (Global)**: if an internal function `f` is limited and
    S-continuous at every standard real, then its shadow `x ↦ st (evalFun f (ofReal x))`
    is continuous everywhere on `R`. -/
theorem shadow_continuous (f : InternalRealFun)
    (hfin : ∀ x : R, Hyperreal.Finite (evalFun f (ofReal x)))
    (hS : ∀ x : R, SContinuousAt (evalFun f) (ofReal x)) :
    ∀ x : R, ClassicalContinuousAt (fun y => st (evalFun f (ofReal y))) x :=
  fun x => shadow_continuousAt f x (hfin x) (hS x)

-- ============================================================================
-- Hyperfinite Sums & Nonstandard Series Convergence
-- ============================================================================

/-- Partial sum `∑_{k=0}^{n-1} a_k` extended to hypernaturals `N : Hypernat`. -/
def partialSum (a : Nat → R) : Hypernat → *ℝ :=
  seqExt (fun n => rsum a n)

/-- Hyperfinite sum `∑_{k=M}^{N-1} a_k` in `*ℝ`. -/
def hyperfiniteSum (a : Nat → R) (M N : Hypernat) : *ℝ :=
  partialSum a N - partialSum a M

/-- Inclusive hyperfinite sum `∑_{k=M}^{N} a_k` in `*ℝ`. -/
def hyperfiniteSumIncl (a : Nat → R) (M N : Hypernat) : *ℝ :=
  partialSum a (Hypernat.hnat_succ N) - partialSum a M

/-- Nonstandard definition of series convergence: `∑_{k=0}^{N-1} a_k ≈ S` for all infinite `N`. -/
def nsaSeriesConverges (a : Nat → R) (S : R) : Prop :=
  NSASeqLim (fun n => rsum a n) S

/-- Every convergent series has infinitesimal terms at infinite indices. -/
theorem nsaSeriesConverges_term_infinitesimal {a : Nat → R} {S : R}
    (hconv : nsaSeriesConverges a S) (ω : Hypernat) (hω : Hypernat.IsInfinite ω) :
    Infinitesimal (seqExt a ω) := by
  have h1 : partialSum a ω ≈ ofReal S := hconv ω hω
  have hsucc_inf : Hypernat.IsInfinite (Hypernat.hnat_succ ω) := fun n =>
    Hypernat.hnat_lt_of_lt_of_le (hω n)
      (by
        induction ω using Quotient.ind with
        | _ f => exact Ultrafilter.U_upward Ultrafilter.U_univ_mem (fun _ _ => Nat.le_succ _))
  have h2 : partialSum a (Hypernat.hnat_succ ω) ≈ ofReal S := hconv (Hypernat.hnat_succ ω) hsucc_inf
  have heq : seqExt a ω = partialSum a (Hypernat.hnat_succ ω) - partialSum a ω := by
    induction ω using Quotient.ind with
    | _ f =>
      change mk (fun k => a (f k)) = mk (fun k => (rsum a (f k) + a (f k)) - rsum a (f k))
      apply Quotient.sound
      exact Ultrafilter.U_upward Ultrafilter.U_univ_mem (fun k _ => by
        dsimp only
        have h : rsum a (f k) + a (f k) - rsum a (f k) = a (f k) := by nsa_ring
        exact h.symm)
  rw [heq]
  exact infClose_trans h2 (infClose_symm h1)

/-- **Nonstandard Cauchy Tail Criterion** for infinite series:
    `∑ a_k` converges iff every hyperfinite tail `∑_{k=M}^{N} a_k` for infinite `M ≤ N`
    is infinitesimal. -/
theorem nsaSeriesConverges_cauchy_iff (a : Nat → R) :
    (∃ S : R, nsaSeriesConverges a S) ↔
      ∀ M N : Hypernat, Hypernat.IsInfinite M → Hypernat.hnat_le M N →
        Infinitesimal (hyperfiniteSumIncl a M N) := by
  constructor
  · rintro ⟨S, hS⟩ M N hMinf hMN
    have hNinf : Hypernat.IsInfinite N := Hypernat.hnat_isInfinite_of_le hMinf hMN
    have hN1inf : Hypernat.IsInfinite (Hypernat.hnat_succ N) := fun n =>
      Hypernat.hnat_lt_of_lt_of_le (hNinf n)
        (by
          induction N using Quotient.ind with
          | _ f => exact Ultrafilter.U_upward Ultrafilter.U_univ_mem (fun _ _ => Nat.le_succ _))
    exact infClose_trans (hS (Hypernat.hnat_succ N) hN1inf) (infClose_symm (hS M hMinf))
  · intro hcauchy
    -- Show partial sums form a standard Cauchy sequence in R
    have hstd_cauchy : ∀ ε : R, 0 < ε →
        ∃ K : Nat, ∀ m n : Nat, K ≤ m → m ≤ n → R.rabs (rsum a n - rsum a m) < ε := by
      intro ε hε
      apply Classical.byContradiction
      intro hno
      have hstep : ∀ K : Nat, ∃ m n : Nat, K ≤ m ∧ m ≤ n ∧ ε ≤ R.rabs (rsum a n - rsum a m) := by
        intro K
        apply Classical.byContradiction
        intro hnone
        apply hno
        refine ⟨K, fun m n hKm hmn => ?_⟩
        apply R.not_le.mp
        intro hge
        exact hnone ⟨m, n, hKm, hmn, hge⟩
      let fm : Nat → Nat := fun K => Classical.choose (hstep K)
      let fn : Nat → Nat := fun K => Classical.choose (Classical.choose_spec (hstep K))
      have hfm_ge : ∀ K, K ≤ fm K := fun K =>
        (Classical.choose_spec (Classical.choose_spec (hstep K))).1
      have hmn : ∀ K, fm K ≤ fn K := fun K =>
        (Classical.choose_spec (Classical.choose_spec (hstep K))).2.1
      have herr : ∀ K, ε ≤ R.rabs (rsum a (fn K) - rsum a (fm K)) := fun K =>
        (Classical.choose_spec (Classical.choose_spec (hstep K))).2.2
      let M : Hypernat := Hypernat.mk fm
      let N' : Hypernat := Hypernat.mk (fun K => fn K - 1)
      have hMinf : Hypernat.IsInfinite M := fun n =>
        Ultrafilter.U_cofinite ⟨n + 1, fun k hk => Nat.lt_of_lt_of_le hk (hfm_ge k)⟩
      -- Handle the case fm K = fn K (impossible since ε > 0 and |0| = 0 < ε)
      have hlt : ∀ K, fm K < fn K := by
        intro K
        have hle := hmn K
        by_cases heq : fm K = fn K
        · exfalso
          have h0 := herr K
          rw [heq, R.sub_self, R.rabs_zero] at h0
          exact R.lt_irrefl 0 (R.lt_of_lt_of_le hε h0)
        · omega
      have hMN' : Hypernat.hnat_le M N' :=
        Ultrafilter.U_upward Ultrafilter.U_univ_mem (fun k _ => by
          dsimp only
          have := hlt k; omega)
      have htail : Infinitesimal (hyperfiniteSumIncl a M N') := hcauchy M N' hMinf hMN'
      have hlt_eps : habs (hyperfiniteSumIncl a M N') < ofReal ε := htail ε hε
      have hsum_eq : hyperfiniteSumIncl a M N' = mk (fun k => rsum a (fn k) - rsum a (fm k)) := by
        change mk (fun k => rsum a ((fn k - 1) + 1) - rsum a (fm k)) =
               mk (fun k => rsum a (fn k) - rsum a (fm k))
        apply Quotient.sound
        exact Ultrafilter.U_upward Ultrafilter.U_univ_mem (fun k _ => by
          dsimp only
          have hk : (fn k - 1) + 1 = fn k := by have := hlt k; omega
          rw [hk])
      rw [hsum_eq, habs_mk] at hlt_eps
      have hge_eps : ofReal ε ≤ mk (fun k => R.rabs (rsum a (fn k) - rsum a (fm k))) :=
        Ultrafilter.U_upward Ultrafilter.U_univ_mem (fun k _ => herr k)
      exact lt_irrefl (ofReal ε) (lt_of_le_of_lt hge_eps hlt_eps)
    -- Partial sums are bounded, so by Bolzano-Weierstrass they have a cluster point S
    have hbdd : ∃ B : R, ∀ n : Nat, R.rabs (rsum a n) ≤ B := by
      obtain ⟨K, hK⟩ := hstd_cauchy 1 R.zero_lt_one
      let initBound : Nat → R :=
        Nat.rec (R.rabs (rsum a 0)) (fun i acc => acc + R.rabs (rsum a (i + 1)))
      have hinit_nonneg : ∀ m : Nat, (0 : R) ≤ initBound m := by
        intro m
        induction m with
        | zero => exact R.rabs_nonneg _
        | succ m ih =>
          change 0 ≤ initBound m + R.rabs (rsum a (m + 1))
          have h := R.add_le_add ih (R.rabs_nonneg (rsum a (m + 1)))
          rwa [R.add_zero] at h
      have hinit : ∀ n : Nat, n ≤ K → R.rabs (rsum a n) ≤ initBound K := by
        have haux : ∀ m n : Nat, n ≤ m → R.rabs (rsum a n) ≤ initBound m := by
          intro m
          induction m with
          | zero =>
            intro n hn
            have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
            rw [hn0]; exact R.le_refl _
          | succ m ih =>
            intro n hn
            change R.rabs (rsum a n) ≤ initBound m + R.rabs (rsum a (m + 1))
            by_cases heq : n = m + 1
            · rw [heq]
              have h := R.add_le_add_right (hinit_nonneg m) (R.rabs (rsum a (m + 1)))
              rwa [R.zero_add] at h
            · have hle : n ≤ m := by omega
              have h1 := ih n hle
              have h2 := R.add_le_add_left (R.rabs_nonneg (rsum a (m + 1))) (initBound m)
              rw [R.add_zero] at h2
              exact R.le_trans h1 h2
        exact fun n hn => haux K n hn
      refine ⟨initBound K + R.rabs (rsum a K) + 1, fun n => ?_⟩
      by_cases hle : n ≤ K
      · have h1 := hinit n hle
        have h2 : (0 : R) ≤ R.rabs (rsum a K) + 1 := by
          have h := R.add_le_add (R.rabs_nonneg (rsum a K)) (R.le_of_lt R.zero_lt_one)
          rwa [R.add_zero] at h
        have h3 := R.add_le_add_left h2 (initBound K)
        rw [R.add_zero, ← R.add_assoc] at h3
        exact R.le_trans h1 h3
      · have hKn : K ≤ n := by omega
        have hdist : R.rabs (rsum a n - rsum a K) < 1 := hK K n (Nat.le_refl K) hKn
        have htri : R.rabs (rsum a n) ≤ R.rabs (rsum a n - rsum a K) + R.rabs (rsum a K) := by
          have heq : (rsum a n - rsum a K) + rsum a K = rsum a n := by
            rw [R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero]
          have h := R.rabs_add_le (rsum a n - rsum a K) (rsum a K)
          rwa [heq] at h
        have h1 : R.rabs (rsum a n - rsum a K) + R.rabs (rsum a K) ≤ R.rabs (rsum a K) + 1 := by
          rw [R.add_comm (R.rabs (rsum a K)) 1]
          exact R.add_le_add_right (R.le_of_lt hdist) _
        have h2 : R.rabs (rsum a K) + 1 ≤ initBound K + R.rabs (rsum a K) + 1 := by
          rw [R.add_assoc]
          have h := R.add_le_add_right (hinit_nonneg K) (R.rabs (rsum a K) + 1)
          rwa [R.zero_add] at h
        exact R.le_trans (R.le_trans htri h1) h2
    obtain ⟨S, _, hcluster⟩ := nsa_bolzano_weierstrass (fun n => rsum a n) hbdd
    refine ⟨S, (nsaSeqLim_iff_seqLim (fun n => rsum a n) S).mpr ?_⟩
    intro ε hε
    let halfEps : R := ε * R.ofQ Q.half
    have hhalf_pos : 0 < halfEps := R.mul_pos hε R.ofQ_half_pos
    have hhalf_sum : halfEps + halfEps = ε := R.mul_half_add_mul_half ε
    obtain ⟨K, hK⟩ := hstd_cauchy halfEps hhalf_pos
    obtain ⟨m, hKm, hmS⟩ := hcluster halfEps hhalf_pos K
    refine ⟨m, fun n hmn => ?_⟩
    have h1 : R.rabs (rsum a n - rsum a m) < halfEps := hK m n hKm hmn
    have htri : R.rabs (rsum a n - S) ≤ R.rabs (rsum a n - rsum a m) + R.rabs (rsum a m - S) :=
      R.rabs_sub_le (rsum a n) (rsum a m) S
    rw [← hhalf_sum]
    exact R.lt_of_le_of_lt htri (R.add_lt_add h1 hmS)

-- ============================================================================
-- Nonstandard First- and Second-Order Taylor Expansions
-- ============================================================================

/-- First-order nonstandard Taylor expansion: `f(a + dx) = f(a) + f'·dx + o(dx)`. -/
def HasNSATaylor1At (f : *ℝ → *ℝ) (a f' : R) : Prop :=
  ∀ dx : *ℝ, Infinitesimal dx → dx ≠ 0 →
    Infinitesimal ((f (ofReal a + dx) - f (ofReal a) - ofReal f' * dx) / dx)

/-- Equivalence between first-order NSA Taylor expansion and `NSADiffAt`. -/
theorem hasNSATaylor1At_iff_nsaDiffAt (f : *ℝ → *ℝ) (a f' : R) :
    HasNSATaylor1At f a f' ↔ NSADiffAt f (ofReal a) f' := by
  have heq_fn : ∀ dx : *ℝ, dx ≠ 0 →
      (f (ofReal a + dx) - f (ofReal a) - ofReal f' * dx) / dx =
      (f (ofReal a + dx) - f (ofReal a)) / dx - ofReal f' := by
    intro dx hne
    rw [Hyperreal.div_eq_mul_inv, Hyperreal.div_eq_mul_inv,
        Hyperreal.sub_eq_add_neg ((f (ofReal a + dx) - f (ofReal a)) * inv dx),
        Hyperreal.sub_eq_add_neg (f (ofReal a + dx) - f (ofReal a)),
        Hyperreal.right_distrib, Hyperreal.neg_mul,
        Hyperreal.mul_assoc (ofReal f') dx (inv dx), Hyperreal.mul_inv_cancel hne,
        Hyperreal.mul_one]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro dx hdx hne
      have hcl : (f (ofReal a + dx) - f (ofReal a)) / dx ≈ ofReal f' := by
        change Infinitesimal ((f (ofReal a + dx) - f (ofReal a)) / dx - ofReal f')
        rw [← heq_fn dx hne]
        exact h dx hdx hne
      exact st_eq_of_infClose hcl
    · intro dx hdx hne
      have hcl : (f (ofReal a + dx) - f (ofReal a)) / dx ≈ ofReal f' := by
        change Infinitesimal ((f (ofReal a + dx) - f (ofReal a)) / dx - ofReal f')
        rw [← heq_fn dx hne]
        exact h dx hdx hne
      exact finite_of_infClose hcl (finite_ofReal f')
  · rintro ⟨hderiv, hfin⟩ dx hdx hne
    rw [heq_fn dx hne]
    have hst := hderiv dx hdx hne
    have hspec := st_spec (hfin dx hdx hne)
    rw [hst] at hspec
    exact hspec

/-- First-order NSA Taylor expansion implies `HasNSADerivAt`. -/
theorem hasNSADerivAt_of_taylor1 {f : *ℝ → *ℝ} {a f' : R}
    (h : HasNSATaylor1At f a f') : HasNSADerivAt f (ofReal a) f' :=
  ((hasNSATaylor1At_iff_nsaDiffAt f a f').mp h).1

/-- Second-order nonstandard Taylor expansion:
    `f(a + dx) = f(a) + f'·dx + ½·f''·dx² + o(dx²)`. -/
def HasNSATaylor2At (f : *ℝ → *ℝ) (a f' f'' : R) : Prop :=
  ∀ dx : *ℝ, Infinitesimal dx → dx ≠ 0 →
    Infinitesimal
      ((f (ofReal a + dx) - f (ofReal a) - ofReal f' * dx -
        ofReal (R.ofQ Q.half * f'') * (dx * dx)) / (dx * dx))

/-- Remainder decomposition for a second-order NSA Taylor expansion:
    `f(a + dx) = f(a) + f'·dx + ½·f''·dx² + η·dx²` with `η ≈ 0`. -/
theorem taylor2_remainder_decomp {f : *ℝ → *ℝ} {a f' f'' : R}
    (h : HasNSATaylor2At f a f' f'') (dx : *ℝ) (hdx : Infinitesimal dx) (hne : dx ≠ 0) :
    ∃ η : *ℝ, Infinitesimal η ∧
      f (ofReal a + dx) =
        f (ofReal a) + ofReal f' * dx + ofReal (R.ofQ Q.half * f'') * (dx * dx) + η * (dx * dx) := by
  have hdx2_ne : dx * dx ≠ 0 := by
    intro h0
    have hmul : inv dx * (dx * dx) = 0 := by rw [h0, Hyperreal.mul_zero]
    rw [← Hyperreal.mul_assoc, Hyperreal.inv_mul_cancel hne, Hyperreal.one_mul] at hmul
    exact hne hmul
  let rem := f (ofReal a + dx) - f (ofReal a) - ofReal f' * dx -
      ofReal (R.ofQ Q.half * f'') * (dx * dx)
  refine ⟨rem / (dx * dx), h dx hdx hne, ?_⟩
  have hcancel : (rem / (dx * dx)) * (dx * dx) = rem := by
    rw [Hyperreal.div_eq_mul_inv, Hyperreal.mul_assoc, Hyperreal.inv_mul_cancel hdx2_ne,
        Hyperreal.mul_one]
  rw [hcancel]
  dsimp only [rem]
  rw [Hyperreal.sub_eq_add_neg, Hyperreal.sub_eq_add_neg, Hyperreal.sub_eq_add_neg]
  generalize f (ofReal a + dx) = A
  generalize f (ofReal a) = B
  generalize ofReal f' * dx = C
  generalize ofReal (R.ofQ Q.half * f'') * (dx * dx) = D
  have hrearr : (B + C + D) + (A + -B + -C + -D) = A + (B + -B) + (C + -C) + (D + -D) := by
    ac_rfl
  rw [hrearr, Hyperreal.add_neg_cancel, Hyperreal.add_neg_cancel, Hyperreal.add_neg_cancel,
      Hyperreal.add_zero, Hyperreal.add_zero, Hyperreal.add_zero]

theorem hasNSATaylor2At_const (c a : R) :
    HasNSATaylor2At (fun _ => ofReal c) a 0 0 := by
  intro dx _ _
  have hzero : (ofReal c - ofReal c - ofReal 0 * dx -
      ofReal (R.ofQ Q.half * 0) * (dx * dx)) / (dx * dx) = 0 := by
    have h0 : ofReal (0 : R) = 0 := rfl
    have hmul0 : R.ofQ Q.half * 0 = 0 := R.mul_zero _
    rw [hmul0, h0, Hyperreal.sub_self, Hyperreal.zero_mul, Hyperreal.zero_mul,
        Hyperreal.sub_self, Hyperreal.sub_self, Hyperreal.div_eq_mul_inv, Hyperreal.zero_mul]
  rw [hzero]
  exact infinitesimal_zero

theorem hasNSATaylor2At_id (a : R) :
    HasNSATaylor2At (fun x => x) a 1 0 := by
  intro dx _ _
  have hzero : ((ofReal a + dx) - ofReal a - ofReal 1 * dx -
      ofReal (R.ofQ Q.half * 0) * (dx * dx)) / (dx * dx) = 0 := by
    have h0 : ofReal (0 : R) = 0 := rfl
    have h1 : ofReal (1 : R) = 1 := rfl
    have hmul0 : R.ofQ Q.half * 0 = 0 := R.mul_zero _
    have hsub1 : (ofReal a + dx) - ofReal a = dx := by
      rw [Hyperreal.sub_eq_add_neg, Hyperreal.add_comm (ofReal a) dx,
          Hyperreal.add_assoc, Hyperreal.add_neg_cancel, Hyperreal.add_zero]
    rw [hmul0, h0, h1, hsub1, Hyperreal.one_mul, Hyperreal.sub_self, Hyperreal.zero_mul,
        Hyperreal.sub_self, Hyperreal.div_eq_mul_inv, Hyperreal.zero_mul]
  rw [hzero]
  exact infinitesimal_zero

theorem hasNSATaylor2At_sq (a : R) :
    HasNSATaylor2At (fun x => x * x) a (a + a) 2 := by
  intro dx _ _
  have hzero : ((ofReal a + dx) * (ofReal a + dx) - ofReal a * ofReal a -
      ofReal (a + a) * dx - ofReal (R.ofQ Q.half * 2) * (dx * dx)) / (dx * dx) = 0 := by
    have hhalf2 : R.ofQ Q.half * 2 = 1 := by
      have h2 : (2 : R) = 1 + 1 := rfl
      rw [h2, R.left_distrib, R.mul_one, R.half_add_half]
    have h1 : ofReal (1 : R) = 1 := rfl
    have hexp : (ofReal a + dx) * (ofReal a + dx) =
        ofReal a * ofReal a + (ofReal a + ofReal a) * dx + dx * dx := by
      rw [Hyperreal.left_distrib, Hyperreal.right_distrib, Hyperreal.right_distrib,
          Hyperreal.mul_comm dx (ofReal a), Hyperreal.right_distrib]
      ac_rfl
    rw [hhalf2, h1, Hyperreal.one_mul, ofReal_add, hexp]
    have hnum : (ofReal a * ofReal a + (ofReal a + ofReal a) * dx + dx * dx) -
        ofReal a * ofReal a - (ofReal a + ofReal a) * dx - dx * dx = 0 := by
      rw [Hyperreal.sub_eq_add_neg, Hyperreal.sub_eq_add_neg, Hyperreal.sub_eq_add_neg]
      generalize ofReal a * ofReal a = A
      generalize (ofReal a + ofReal a) * dx = B
      generalize dx * dx = C
      have hrearr : A + B + C + -A + -B + -C = (A + -A) + (B + -B) + (C + -C) := by ac_rfl
      rw [hrearr, Hyperreal.add_neg_cancel, Hyperreal.add_neg_cancel, Hyperreal.add_neg_cancel,
          Hyperreal.add_zero, Hyperreal.add_zero]
    rw [hnum, Hyperreal.div_eq_mul_inv, Hyperreal.zero_mul]
  rw [hzero]
  exact infinitesimal_zero

theorem hasNSATaylor2At_add {f g : *ℝ → *ℝ} {a f' f'' g' g'' : R}
    (hf : HasNSATaylor2At f a f' f'') (hg : HasNSATaylor2At g a g' g'') :
    HasNSATaylor2At (fun x => f x + g x) a (f' + g') (f'' + g'') := by
  intro dx hdx hne
  change Infinitesimal
    (((f (ofReal a + dx) + g (ofReal a + dx)) - (f (ofReal a) + g (ofReal a)) -
      ofReal (f' + g') * dx - ofReal (R.ofQ Q.half * (f'' + g'')) * (dx * dx)) / (dx * dx))
  have heq : ((f (ofReal a + dx) + g (ofReal a + dx)) - (f (ofReal a) + g (ofReal a)) -
      ofReal (f' + g') * dx - ofReal (R.ofQ Q.half * (f'' + g'')) * (dx * dx)) / (dx * dx) =
      (f (ofReal a + dx) - f (ofReal a) - ofReal f' * dx -
        ofReal (R.ofQ Q.half * f'') * (dx * dx)) / (dx * dx) +
      (g (ofReal a + dx) - g (ofReal a) - ofReal g' * dx -
        ofReal (R.ofQ Q.half * g'') * (dx * dx)) / (dx * dx) := by
    rw [Hyperreal.div_eq_mul_inv, Hyperreal.div_eq_mul_inv, Hyperreal.div_eq_mul_inv,
        ← Hyperreal.right_distrib]
    congr 1
    rw [R.left_distrib, ofReal_add, ofReal_add, Hyperreal.right_distrib, Hyperreal.right_distrib]
    rw [Hyperreal.sub_eq_add_neg, Hyperreal.sub_eq_add_neg, Hyperreal.sub_eq_add_neg,
        Hyperreal.sub_eq_add_neg, Hyperreal.sub_eq_add_neg, Hyperreal.sub_eq_add_neg,
        Hyperreal.sub_eq_add_neg, Hyperreal.sub_eq_add_neg, Hyperreal.sub_eq_add_neg,
        Hyperreal.neg_add, Hyperreal.neg_add, Hyperreal.neg_add]
    ac_rfl
  rw [heq]
  exact infinitesimal_add (hf dx hdx hne) (hg dx hdx hne)

theorem hasNSATaylor2At_smul (c : R) {f : *ℝ → *ℝ} {a f' f'' : R}
    (hf : HasNSATaylor2At f a f' f'') :
    HasNSATaylor2At (fun x => ofReal c * f x) a (c * f') (c * f'') := by
  intro dx hdx hne
  change Infinitesimal
    ((ofReal c * f (ofReal a + dx) - ofReal c * f (ofReal a) -
      ofReal (c * f') * dx - ofReal (R.ofQ Q.half * (c * f'')) * (dx * dx)) / (dx * dx))
  have heq : (ofReal c * f (ofReal a + dx) - ofReal c * f (ofReal a) -
      ofReal (c * f') * dx - ofReal (R.ofQ Q.half * (c * f'')) * (dx * dx)) / (dx * dx) =
      ofReal c * ((f (ofReal a + dx) - f (ofReal a) - ofReal f' * dx -
        ofReal (R.ofQ Q.half * f'') * (dx * dx)) / (dx * dx)) := by
    have hnum : ofReal c * f (ofReal a + dx) - ofReal c * f (ofReal a) -
        ofReal (c * f') * dx - ofReal (R.ofQ Q.half * (c * f'')) * (dx * dx) =
        ofReal c * (f (ofReal a + dx) - f (ofReal a) - ofReal f' * dx -
          ofReal (R.ofQ Q.half * f'') * (dx * dx)) := by
      have hc_half : R.ofQ Q.half * (c * f'') = c * (R.ofQ Q.half * f'') :=
        R.mul_left_comm _ _ _
      rw [hc_half, ofReal_mul, ofReal_mul,
          Hyperreal.sub_eq_add_neg, Hyperreal.sub_eq_add_neg, Hyperreal.sub_eq_add_neg,
          Hyperreal.sub_eq_add_neg, Hyperreal.sub_eq_add_neg, Hyperreal.sub_eq_add_neg,
          Hyperreal.left_distrib, Hyperreal.left_distrib, Hyperreal.left_distrib,
          Hyperreal.mul_neg, Hyperreal.mul_neg, Hyperreal.mul_neg]
      simp only [Hyperreal.mul_assoc]
    rw [Hyperreal.div_eq_mul_inv, Hyperreal.div_eq_mul_inv, hnum, Hyperreal.mul_assoc]
  rw [heq]
  exact finite_mul_infinitesimal (finite_ofReal c) (hf dx hdx hne)

end SContinuity

end PureNSA
