/-
  TechCore.Analysis.Nonstandard.Topology
  Pure Lean 4.36.0 (Init-only, zero Mathlib, zero sorry, zero custom axioms).

  Expanded Nonstandard Analysis Suite — Monads, Galaxies, Nonstandard Open/Closed
  Set Characterizations, Robinson's Compactness Theorem, and Bolzano-Weierstrass.
-/
import TechCore.Analysis.Nonstandard.InternalTransfer

set_option autoImplicit false

namespace PureNSA

namespace Topology

open PureNSA.Hyperreal
open PureNSA.InternalTransfer

-- ============================================================================
-- Monads (Halos) and Galaxies
-- ============================================================================

/-- The monad (halo) of a hyperreal `x`: all hyperreals infinitely close to `x`. -/
def monad (x : *ℝ) : *ℝ → Prop := fun y => y ≈ x

/-- The galaxy of a hyperreal `x`: all hyperreals at limited (finite) distance from `x`. -/
def galaxy (x : *ℝ) : *ℝ → Prop := fun y => Hyperreal.Finite (y - x)

theorem mem_monad_self (x : *ℝ) : monad x x := infClose_refl x

theorem monad_symm {x y : *ℝ} (h : monad x y) : monad y x := infClose_symm h

theorem monad_trans {x y z : *ℝ} (h1 : monad x y) (h2 : monad y z) : monad x z :=
  infClose_trans h2 h1

theorem monad_eq_of_mem {x y : *ℝ} (h : monad x y) : monad x = monad y := by
  funext z
  apply propext
  constructor
  · intro hzx; exact infClose_trans hzx (infClose_symm h)
  · intro hzy; exact infClose_trans hzy h

theorem monad_disjoint_of_not_infClose {x y : *ℝ} (h : ¬ x ≈ y) :
    ∀ z : *ℝ, ¬ (monad x z ∧ monad y z) := by
  rintro z ⟨hzx, hzy⟩
  exact h (infClose_trans (infClose_symm hzx) hzy)

theorem mem_galaxy_self (x : *ℝ) : galaxy x x := by
  change Hyperreal.Finite (x - x)
  rw [Hyperreal.sub_self]
  exact finite_zero

theorem galaxy_symm {x y : *ℝ} (h : galaxy x y) : galaxy y x := by
  change Hyperreal.Finite (x - y)
  rw [← Hyperreal.neg_sub y x]
  exact finite_neg h

theorem galaxy_trans {x y z : *ℝ} (h1 : galaxy x y) (h2 : galaxy y z) : galaxy x z := by
  change Hyperreal.Finite (z - x)
  have heq : z - x = (z - y) + (y - x) := by
    rw [Hyperreal.sub_eq_add_neg, Hyperreal.sub_eq_add_neg, Hyperreal.sub_eq_add_neg,
        Hyperreal.add_assoc, Hyperreal.neg_add_cancel_left]
  rw [heq]
  exact finite_add h2 h1

theorem galaxy_eq_of_mem {x y : *ℝ} (h : galaxy x y) : galaxy x = galaxy y := by
  funext z
  apply propext
  constructor
  · intro hzx; exact galaxy_trans (galaxy_symm h) hzx
  · intro hzy; exact galaxy_trans h hzy

theorem galaxy_disjoint_of_not_mem {x y : *ℝ} (h : ¬ galaxy x y) :
    ∀ z : *ℝ, ¬ (galaxy x z ∧ galaxy y z) := by
  rintro z ⟨hzx, hzy⟩
  exact h (galaxy_trans hzx (galaxy_symm hzy))

theorem monad_subset_galaxy (x y : *ℝ) (h : monad x y) : galaxy x y :=
  finite_of_infinitesimal h

-- Halo / Galaxy arithmetic
theorem monad_add {x y a b : *ℝ} (hx : monad a x) (hy : monad b y) :
    monad (a + b) (x + y) :=
  infClose_add hx hy

theorem monad_neg {x a : *ℝ} (hx : monad a x) : monad (-a) (-x) :=
  infClose_neg hx

theorem monad_sub {x y a b : *ℝ} (hx : monad a x) (hy : monad b y) :
    monad (a - b) (x - y) :=
  infClose_sub hx hy

theorem monad_mul_limited {a x y : *ℝ} (hlim : Hyperreal.Finite y) (hx : monad a x) :
    monad (a * y) (x * y) := by
  change Infinitesimal (x * y - a * y)
  have heq : x * y - a * y = (x - a) * y := by
    rw [Hyperreal.sub_eq_add_neg, Hyperreal.sub_eq_add_neg, Hyperreal.right_distrib, Hyperreal.neg_mul]
  rw [heq]
  exact infinitesimal_mul_finite hx hlim

theorem galaxy_add {x y a b : *ℝ} (hx : galaxy a x) (hy : galaxy b y) :
    galaxy (a + b) (x + y) := by
  change Hyperreal.Finite ((x + y) - (a + b))
  have heq : (x + y) - (a + b) = (x - a) + (y - b) := by
    rw [Hyperreal.sub_eq_add_neg, Hyperreal.sub_eq_add_neg, Hyperreal.sub_eq_add_neg,
        Hyperreal.neg_add, Hyperreal.add_assoc x y (-a + -b),
        Hyperreal.add_left_comm y (-a) (-b), ← Hyperreal.add_assoc x (-a) (y + -b)]
  rw [heq]
  exact finite_add hx hy

theorem galaxy_neg {x a : *ℝ} (hx : galaxy a x) : galaxy (-a) (-x) := by
  change Hyperreal.Finite (-x - -a)
  have heq : -x - -a = -(x - a) := by
    rw [Hyperreal.sub_eq_add_neg, Hyperreal.sub_eq_add_neg, Hyperreal.neg_add]
  rw [heq]
  exact finite_neg hx

theorem galaxy_sub {x y a b : *ℝ} (hx : galaxy a x) (hy : galaxy b y) :
    galaxy (a - b) (x - y) := by
  change Hyperreal.Finite ((x - y) - (a - b))
  have heq : (x - y) - (a - b) = (x - a) + -(y - b) := by
    rw [Hyperreal.sub_eq_add_neg x y, Hyperreal.sub_eq_add_neg a b,
        Hyperreal.sub_eq_add_neg (x + -y) (a + -b), Hyperreal.sub_eq_add_neg x a,
        Hyperreal.sub_eq_add_neg y b, Hyperreal.neg_add a (-b), Hyperreal.neg_add y (-b),
        Hyperreal.neg_neg b]
    ac_rfl
  rw [heq]
  exact finite_add hx (finite_neg hy)

theorem galaxy_mul {x y : *ℝ} (hx : galaxy 0 x) (hy : galaxy 0 y) :
    galaxy 0 (x * y) := by
  change Hyperreal.Finite (x * y - 0)
  rw [Hyperreal.sub_eq_add_neg, Hyperreal.neg_zero, Hyperreal.add_zero]
  have hx' : Hyperreal.Finite x := by
    change Hyperreal.Finite (x - 0) at hx
    rw [Hyperreal.sub_eq_add_neg, Hyperreal.neg_zero, Hyperreal.add_zero] at hx
    exact hx
  have hy' : Hyperreal.Finite y := by
    change Hyperreal.Finite (y - 0) at hy
    rw [Hyperreal.sub_eq_add_neg, Hyperreal.neg_zero, Hyperreal.add_zero] at hy
    exact hy
  exact finite_mul hx' hy'

-- ============================================================================
-- Nonstandard Extension of Standard Subsets of R
-- ============================================================================

/-- Nonstandard extension `*S ⊆ *ℝ` of a standard subset `S ⊆ R`. -/
def starSetExt (S : R → Prop) : *ℝ → Prop := memRealSet (starRealSet S)

theorem starSetExt_ofReal (S : R → Prop) (r : R) :
    starSetExt S (ofReal r) ↔ S r :=
  memRealSet_starRealSet_ofReal S r

theorem starSetExt_compl (S : R → Prop) (x : *ℝ) :
    starSetExt (fun r => ¬ S r) x ↔ ¬ starSetExt S x :=
  memRealSet_compl (starRealSet S) x

theorem starSetExt_inter (S T : R → Prop) (x : *ℝ) :
    starSetExt (fun r => S r ∧ T r) x ↔ starSetExt S x ∧ starSetExt T x :=
  memRealSet_inter (starRealSet S) (starRealSet T) x

theorem starSetExt_union (S T : R → Prop) (x : *ℝ) :
    starSetExt (fun r => S r ∨ T r) x ↔ starSetExt S x ∨ starSetExt T x :=
  memRealSet_union (starRealSet S) (starRealSet T) x

-- ============================================================================
-- Open and Closed Sets in R & Nonstandard Characterizations
-- ============================================================================

/-- Classical ε-definition of an open subset of `R`. -/
def IsOpen (S : R → Prop) : Prop :=
  ∀ x : R, S x → ∃ δ : R, 0 < δ ∧ ∀ y : R, R.rabs (y - x) < δ → S y

/-- Classical definition of a closed subset of `R` (complement is open). -/
def IsClosed (S : R → Prop) : Prop :=
  IsOpen (fun x => ¬ S x)

/-- **Nonstandard Characterization of Open Sets**: `S ⊆ R` is open iff for every
    `x ∈ S`, the entire monad of `ofReal x` is contained in `*S`. -/
theorem isOpen_iff_monad_subset (S : R → Prop) :
    IsOpen S ↔ ∀ x : R, S x → ∀ y : *ℝ, y ≈ ofReal x → starSetExt S y := by
  constructor
  · intro hopen x hx y hyx
    obtain ⟨δ, hδ, hball⟩ := hopen x hx
    have hlt : habs (y - ofReal x) < ofReal δ := hyx δ hδ
    induction y using Quotient.ind with
    | _ g =>
      change Ultrafilter.U (fun k => S (g k))
      have hlt' : Ultrafilter.U (fun k => R.rabs (g k - x) < δ) := by
        change habs (mk (fun k => g k - x)) < ofReal δ at hlt
        rw [habs_mk] at hlt
        exact hlt
      exact Ultrafilter.U_upward hlt' (fun k hk => hball (g k) hk)
  · intro hmon x hx
    apply Classical.byContradiction
    intro hno
    have hstep : ∀ n : Nat, ∃ y : R, R.rabs (y - x) < R.inv (R.ofNat (n + 1)) ∧ ¬ S y := by
      intro n
      apply Classical.byContradiction
      intro hnone
      apply hno
      refine ⟨R.inv (R.ofNat (n + 1)), R.inv_pos (R.ofNat_lt_ofNat (Nat.zero_lt_succ n)), ?_⟩
      intro y hy
      apply Classical.byContradiction
      intro hny
      exact hnone ⟨y, hy, hny⟩
    let g : Nat → R := fun n => Classical.choose (hstep n)
    have hg_dist : ∀ n : Nat, R.rabs (g n - x) < R.inv (R.ofNat (n + 1)) :=
      fun n => (Classical.choose_spec (hstep n)).1
    have hg_notS : ∀ n : Nat, ¬ S (g n) :=
      fun n => (Classical.choose_spec (hstep n)).2
    let y : *ℝ := mk g
    have hyx : y ≈ ofReal x := by
      intro r hr
      obtain ⟨N, hN⟩ := R.archimedean_inv hr
      change habs (mk (fun k => g k - x)) < ofReal r
      rw [habs_mk]
      exact Ultrafilter.U_upward (Ultrafilter.U_cofinite ⟨N, fun k hk => hk⟩)
        (fun k hk =>
          R.lt_trans (hg_dist k)
            (R.lt_of_le_of_lt
              (R.inv_le_inv_of_le (R.ofNat_lt_ofNat (Nat.zero_lt_succ N))
                (R.ofNat_le_ofNat (Nat.succ_le_succ hk)))
              hN))
    have hyS : starSetExt S y := hmon x hx y hyx
    exact Ultrafilter.U_empty_not_mem (Ultrafilter.U_upward hyS (fun k hk => hg_notS k hk))

/-- **Nonstandard Characterization of Closed Sets**: `S ⊆ R` is closed iff whenever
    `y ∈ *S` is infinitely close to `ofReal x`, we have `x ∈ S`. -/
theorem isClosed_iff_infinitesimal_closed (S : R → Prop) :
    IsClosed S ↔ ∀ x : R, ∀ y : *ℝ, starSetExt S y → y ≈ ofReal x → S x := by
  unfold IsClosed
  rw [isOpen_iff_monad_subset]
  constructor
  · intro h x y hyS hyx
    apply Classical.byContradiction
    intro hx
    have hnot : starSetExt (fun r => ¬ S r) y := h x hx y hyx
    exact (starSetExt_compl S y).mp hnot hyS
  · intro h x hx y hyx
    rw [starSetExt_compl]
    intro hyS
    exact hx (h x y hyS hyx)

/-- Alternative form of closedness: every finite `y ∈ *S` has `st y ∈ S`. -/
theorem isClosed_iff_st_mem (S : R → Prop) :
    IsClosed S ↔ ∀ y : *ℝ, Hyperreal.Finite y → starSetExt S y → S (st y) := by
  rw [isClosed_iff_infinitesimal_closed]
  constructor
  · intro h y hyfin hyS
    exact h (st y) y hyS (st_spec hyfin)
  · intro h x y hyS hyx
    have hyfin : Hyperreal.Finite y := finite_of_infClose hyx (finite_ofReal x)
    have hst : st y = x := st_eq_of_infClose hyx
    rw [← hst]
    exact h y hyfin hyS

-- ============================================================================
-- Robinson's Compactness Theorem for Closed Bounded Intervals [a, b]
-- ============================================================================

/-- **Robinson's Compactness Theorem**: every hyperreal `x ∈ *[a, b]` is
    nearstandard to some standard point `c ∈ [a, b]`. -/
theorem robinson_compact_interval (a b : R) (_hab : a ≤ b) (x : *ℝ)
    (hax : ofReal a ≤ x) (hxb : x ≤ ofReal b) :
    ∃ c : R, a ≤ c ∧ c ≤ b ∧ x ≈ ofReal c := by
  have hfin : Hyperreal.Finite x := by
    let M : R := R.rabs a + R.rabs b + 1
    refine ⟨M, ?_⟩
    rw [habs_lt]
    have ha_ge : -M < a := by
      have h1 : -R.rabs a ≤ a := by
        have h := R.neg_le_neg (R.neg_le_rabs_self a)
        rwa [R.neg_neg] at h
      have h2 : (0 : R) ≤ R.rabs b := R.rabs_nonneg b
      have h3 : (0 : R) < 1 := R.zero_lt_one
      have h4 : R.rabs a < M := by
        dsimp only [M]
        have hsum : (0 : R) < R.rabs b + 1 := R.lt_of_le_of_lt h2 (by
          have := R.add_lt_add_left h3 (R.rabs b)
          rwa [R.add_zero] at this)
        rw [R.add_assoc]
        have := R.add_lt_add_left hsum (R.rabs a)
        rwa [R.add_zero] at this
      exact R.lt_of_lt_of_le (R.neg_lt_neg h4) h1
    have hb_le : b < M := by
      have h1 : b ≤ R.rabs b := R.le_rabs_self b
      have h2 : (0 : R) ≤ R.rabs a := R.rabs_nonneg a
      have h3 : (0 : R) < 1 := R.zero_lt_one
      have h4 : R.rabs b < M := by
        dsimp only [M]
        have hsum : (0 : R) < R.rabs a + 1 := R.lt_of_le_of_lt h2 (by
          have := R.add_lt_add_left h3 (R.rabs a)
          rwa [R.add_zero] at this)
        rw [R.add_assoc, R.add_left_comm]
        have := R.add_lt_add_left hsum (R.rabs b)
        rwa [R.add_zero] at this
      exact R.lt_of_le_of_lt h1 h4
    exact ⟨lt_of_lt_of_le (ofReal_lt_ofReal ha_ge) hax,
           lt_of_le_of_lt hxb (ofReal_lt_ofReal hb_le)⟩
  refine ⟨st x, ?_, ?_, st_spec hfin⟩
  · have h := st_le_of_le (finite_ofReal a) hfin hax
    rwa [st_ofReal] at h
  · have h := st_le_of_le hfin (finite_ofReal b) hxb
    rwa [st_ofReal] at h

-- ============================================================================
-- Nonstandard Bolzano-Weierstrass Theorem
-- ============================================================================

/-- **Nonstandard Bolzano-Weierstrass**: every bounded sequence `s : Nat → R` has a
    limit point `L = st (seqExt s Hypernat.omega)` such that `seqExt s ω ≈ ofReal L`
    and `s` visits every `ε`-neighborhood of `L` infinitely often. -/
theorem nsa_bolzano_weierstrass (s : Nat → R)
    (hbdd : ∃ M : R, ∀ n : Nat, R.rabs (s n) ≤ M) :
    ∃ L : R,
      seqExt s Hypernat.omega ≈ ofReal L ∧
      (∀ ε : R, 0 < ε → ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ R.rabs (s n - L) < ε) := by
  obtain ⟨M, hM⟩ := hbdd
  have hfin : Hyperreal.Finite (seqExt s Hypernat.omega) := by
    refine ⟨M + 1, ?_⟩
    change habs (mk (fun k => s k)) < ofReal (M + 1)
    rw [habs_mk]
    exact Ultrafilter.U_upward Ultrafilter.U_univ_mem
      (fun k _ => R.lt_of_le_of_lt (hM k) (by
        have := R.add_lt_add_left R.zero_lt_one M
        rwa [R.add_zero] at this))
  let L : R := st (seqExt s Hypernat.omega)
  have hcl : seqExt s Hypernat.omega ≈ ofReal L := st_spec hfin
  refine ⟨L, hcl, fun ε hε N => ?_⟩
  have hlt : habs (seqExt s Hypernat.omega - ofReal L) < ofReal ε := hcl ε hε
  change habs (mk (fun k => s k - L)) < ofReal ε at hlt
  rw [habs_mk] at hlt
  have hU_eps : Ultrafilter.U (fun k => R.rabs (s k - L) < ε) := hlt
  have hU_ge : Ultrafilter.U (fun k => N ≤ k) := Ultrafilter.U_cofinite ⟨N, fun _ hk => hk⟩
  have hU_both : Ultrafilter.U (fun k => N ≤ k ∧ R.rabs (s k - L) < ε) :=
    Ultrafilter.U_inter hU_ge hU_eps
  apply Classical.byContradiction
  intro hno
  exact Ultrafilter.U_empty_not_mem (Ultrafilter.U_upward hU_both (fun k hk => hno ⟨k, hk.1, hk.2⟩))

end Topology

end PureNSA
