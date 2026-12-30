/-
  TechCore.Topology.Metric
  Pure-Init metric space topology valued in `PureNSA.R`:
  open balls, open/closed sets, arbitrary unions & finite intersections,
  equivalence of ε-δ continuity and open-set preimage continuity,
  Cauchy sequences, and `PureNSA.R` metric space instance + completeness.
-/
import TechCore.Analysis.Nonstandard.Reals

set_option autoImplicit false

namespace TechCore
namespace Topology

open PureNSA

universe u v

class TCMetricSpace (X : Type u) where
  dist : X → X → R
  dist_self : ∀ x : X, dist x x = 0
  dist_nonneg : ∀ x y : X, 0 ≤ dist x y
  dist_eq_zero : ∀ {x y : X}, dist x y = 0 → x = y
  dist_comm : ∀ x y : X, dist x y = dist y x
  dist_triangle : ∀ x y z : X, dist x z ≤ dist x y + dist y z

section MetricTopology

variable {X : Type u} [TCMetricSpace X]

def openBall (x : X) (r : R) : X → Prop :=
  fun y => TCMetricSpace.dist x y < r

def IsOpen (U : X → Prop) : Prop :=
  ∀ x : X, U x → ∃ r : R, 0 < r ∧ ∀ y : X, openBall x r y → U y

def IsClosed (F : X → Prop) : Prop :=
  IsOpen (fun x => ¬ F x)

theorem isOpen_empty : IsOpen (fun _ : X => False) :=
  fun _ h => False.elim h

theorem isOpen_univ : IsOpen (fun _ : X => True) :=
  fun _ _ => ⟨1, R.zero_lt_one, fun _ _ => trivial⟩

theorem isOpen_openBall (x : X) (r : R) : IsOpen (openBall x r) := by
  intro y hy
  have hpos : 0 < r - TCMetricSpace.dist x y := R.sub_pos.mpr hy
  refine ⟨r - TCMetricSpace.dist x y, hpos, fun z hz => ?_⟩
  change TCMetricSpace.dist x z < r
  have htri : TCMetricSpace.dist x z ≤ TCMetricSpace.dist x y + TCMetricSpace.dist y z :=
    TCMetricSpace.dist_triangle x y z
  have hlt : TCMetricSpace.dist x y + TCMetricSpace.dist y z <
      TCMetricSpace.dist x y + (r - TCMetricSpace.dist x y) :=
    R.add_lt_add_left hz (TCMetricSpace.dist x y)
  have heq : TCMetricSpace.dist x y + (r - TCMetricSpace.dist x y) = r := by
    rw [R.add_comm, R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero]
  rw [heq] at hlt
  exact R.lt_of_le_of_lt htri hlt

/-- Arbitrary union of open sets is open. -/
theorem isOpen_sUnion {ι : Type v} (U : ι → X → Prop) (hU : ∀ i : ι, IsOpen (U i)) :
    IsOpen (fun x => ∃ i : ι, U i x) := by
  intro x ⟨i, hxi⟩
  obtain ⟨r, hr, hball⟩ := hU i x hxi
  exact ⟨r, hr, fun y hy => ⟨i, hball y hy⟩⟩

/-- Finite (binary) intersection of open sets is open. -/
theorem isOpen_inter {U V : X → Prop} (hU : IsOpen U) (hV : IsOpen V) :
    IsOpen (fun x => U x ∧ V x) := by
  intro x ⟨hxU, hxV⟩
  obtain ⟨r1, hr1, hb1⟩ := hU x hxU
  obtain ⟨r2, hr2, hb2⟩ := hV x hxV
  rcases R.le_total r1 r2 with h12 | h21
  · exact ⟨r1, hr1, fun y hy => ⟨hb1 y hy, hb2 y (R.lt_of_lt_of_le hy h12)⟩⟩
  · exact ⟨r2, hr2, fun y hy => ⟨hb1 y (R.lt_of_lt_of_le hy h21), hb2 y hy⟩⟩

theorem isClosed_empty : IsClosed (fun _ : X => False) :=
  fun _ _ => ⟨1, R.zero_lt_one, fun _ _ h => h⟩

theorem isClosed_univ : IsClosed (fun _ : X => True) :=
  fun _ h => False.elim (h trivial)

theorem isClosed_union {F G : X → Prop} (hF : IsClosed F) (hG : IsClosed G) :
    IsClosed (fun x => F x ∨ G x) := by
  intro x hx
  have h1 : ¬ F x := fun hf => hx (Or.inl hf)
  have h2 : ¬ G x := fun hg => hx (Or.inr hg)
  obtain ⟨r, hr, hb⟩ := isOpen_inter hF hG x ⟨h1, h2⟩
  exact ⟨r, hr, fun y hy hfg => by
    have ⟨hnf, hng⟩ := hb y hy
    rcases hfg with hf | hg
    · exact hnf hf
    · exact hng hg⟩

/-- Arbitrary intersection of closed sets is closed. -/
theorem isClosed_sInter {ι : Type v} (F : ι → X → Prop) (hF : ∀ i : ι, IsClosed (F i)) :
    IsClosed (fun x => ∀ i : ι, F i x) := by
  intro x hx
  have hex : ∃ i : ι, ¬ F i x := by
    apply Classical.byContradiction
    intro hno
    apply hx
    intro i
    apply Classical.byContradiction
    intro hni
    exact hno ⟨i, hni⟩
  obtain ⟨i, hni⟩ := hex
  obtain ⟨r, hr, hb⟩ := hF i x hni
  exact ⟨r, hr, fun y hy hall => hb y hy (hall i)⟩

end MetricTopology

-- ============================================================================
-- Metric Continuity ↔ Open-Set Preimage Continuity
-- ============================================================================

section MetricContinuity

variable {X : Type u} {Y : Type v} [TCMetricSpace X] [TCMetricSpace Y]

def MetricContinuousAt (f : X → Y) (x : X) : Prop :=
  ∀ ε : R, 0 < ε → ∃ δ : R, 0 < δ ∧
    ∀ y : X, TCMetricSpace.dist x y < δ → TCMetricSpace.dist (f x) (f y) < ε

def MetricContinuous (f : X → Y) : Prop :=
  ∀ x : X, MetricContinuousAt f x

def OpenPreimageContinuous (f : X → Y) : Prop :=
  ∀ U : Y → Prop, IsOpen U → IsOpen (fun x => U (f x))

/-- ε-δ continuity is equivalent to open-set preimage continuity. -/
theorem metricContinuous_iff_openPreimage (f : X → Y) :
    MetricContinuous f ↔ OpenPreimageContinuous f := by
  constructor
  · intro hf U hU x hx
    obtain ⟨ε, hε, hball⟩ := hU (f x) hx
    obtain ⟨δ, hδ, hstep⟩ := hf x ε hε
    exact ⟨δ, hδ, fun y hy => hball (f y) (hstep y hy)⟩
  · intro hf x ε hε
    have hopen : IsOpen (fun z => openBall (f x) ε (f z)) :=
      hf (openBall (f x) ε) (isOpen_openBall (f x) ε)
    have hmem : openBall (f x) ε (f x) := by
      change TCMetricSpace.dist (f x) (f x) < ε
      rwa [TCMetricSpace.dist_self]
    obtain ⟨δ, hδ, hball⟩ := hopen x hmem
    exact ⟨δ, hδ, fun y hy => hball y hy⟩

end MetricContinuity

-- ============================================================================
-- Cauchy Sequences & Completeness
-- ============================================================================

section Completeness

variable {X : Type u} [TCMetricSpace X]

def IsCauchySeq (s : Nat → X) : Prop :=
  ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n →
    TCMetricSpace.dist (s m) (s n) < ε

def Tendsto (s : Nat → X) (L : X) : Prop :=
  ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n →
    TCMetricSpace.dist (s n) L < ε

def IsComplete (X : Type u) [TCMetricSpace X] : Prop :=
  ∀ s : Nat → X, IsCauchySeq s → ∃ L : X, Tendsto s L

theorem isCauchy_of_tendsto {s : Nat → X} {L : X} (h : Tendsto s L) : IsCauchySeq s := by
  intro ε hε
  have hhalf : 0 < ε * R.ofQ Q.half := R.mul_pos hε R.ofQ_half_pos
  obtain ⟨N, hN⟩ := h (ε * R.ofQ Q.half) hhalf
  refine ⟨N, fun m n hm hn => ?_⟩
  have h1 := hN m hm
  have h2 := hN n hn
  have htri : TCMetricSpace.dist (s m) (s n) ≤
      TCMetricSpace.dist (s m) L + TCMetricSpace.dist L (s n) :=
    TCMetricSpace.dist_triangle (s m) L (s n)
  rw [TCMetricSpace.dist_comm L (s n)] at htri
  have hsum : TCMetricSpace.dist (s m) L + TCMetricSpace.dist (s n) L <
      ε * R.ofQ Q.half + ε * R.ofQ Q.half := R.add_lt_add h1 h2
  rw [R.mul_half_add_mul_half] at hsum
  exact R.lt_of_le_of_lt htri hsum

theorem tendsto_unique {s : Nat → X} {L₁ L₂ : X}
    (h1 : Tendsto s L₁) (h2 : Tendsto s L₂) : L₁ = L₂ := by
  apply TCMetricSpace.dist_eq_zero
  apply R.le_antisymm _ (TCMetricSpace.dist_nonneg L₁ L₂)
  apply Classical.byContradiction
  intro hnot
  have hpos : 0 < TCMetricSpace.dist L₁ L₂ := R.not_le.mp hnot
  have hhalf : 0 < TCMetricSpace.dist L₁ L₂ * R.ofQ Q.half := R.mul_pos hpos R.ofQ_half_pos
  obtain ⟨N1, hN1⟩ := h1 _ hhalf
  obtain ⟨N2, hN2⟩ := h2 _ hhalf
  let N := Nat.max N1 N2
  have hlt1 := hN1 N (Nat.le_max_left N1 N2)
  have hlt2 := hN2 N (Nat.le_max_right N1 N2)
  have htri : TCMetricSpace.dist L₁ L₂ ≤
      TCMetricSpace.dist L₁ (s N) + TCMetricSpace.dist (s N) L₂ :=
    TCMetricSpace.dist_triangle L₁ (s N) L₂
  rw [TCMetricSpace.dist_comm L₁ (s N)] at htri
  have hsum := R.add_lt_add hlt1 hlt2
  rw [R.mul_half_add_mul_half] at hsum
  exact R.lt_irrefl _ (R.lt_of_le_of_lt htri hsum)

end Completeness

-- ============================================================================
-- PureNSA.R Metric Space Instance & Completeness
-- ============================================================================

noncomputable instance instTCMetricSpaceReal : TCMetricSpace R where
  dist := fun x y => R.rabs (x - y)
  dist_self := fun x => by rw [R.sub_self, R.rabs_zero]
  dist_nonneg := fun x y => R.rabs_nonneg (x - y)
  dist_eq_zero := fun {x y} h => by
    have hxy : x - y = 0 := by
      apply Classical.byContradiction
      intro hne
      have hpos := R.rabs_pos_of_ne_zero hne
      rw [h] at hpos
      exact R.lt_irrefl 0 hpos
    exact R.sub_eq_iff_eq_add.mp hxy |>.trans (R.zero_add y)
  dist_comm := fun x y => R.rabs_sub_comm x y
  dist_triangle := fun x y z => R.rabs_sub_le x y z

private theorem add_sub_cancel_r (a b : R) : b + (a - b) = a := by
  rw [R.sub_eq_add_neg, R.add_comm a (-b), ← R.add_assoc, R.add_neg_cancel, R.zero_add]

private theorem sub_add_cancel_r (a b : R) : (a - b) + b = a := by
  rw [R.add_comm, add_sub_cancel_r]

private theorem sub_add_sub_cancel_r (a b c : R) : (a - b) + (b - c) = a - c := by
  rw [R.sub_eq_add_neg a b, R.sub_eq_add_neg b c, R.sub_eq_add_neg a c,
      R.add_assoc, ← R.add_assoc (-b) b (-c), R.neg_add_cancel, R.zero_add]

private theorem sub_sub_self_r (a b : R) : a - (a - b) = b := by
  rw [R.sub_eq_add_neg, R.neg_sub, R.add_comm, sub_add_cancel_r]

/-- Every Cauchy sequence in `PureNSA.R` converges (completeness via `R.exists_lub`). -/
theorem real_isComplete : IsComplete R := by
  intro s hs
  obtain ⟨N0, hN0⟩ := hs 1 R.zero_lt_one
  let S : R → Prop := fun x => ∃ N : Nat, ∀ n : Nat, N ≤ n → x ≤ s n
  have hne : ∃ x : R, S x := by
    refine ⟨s N0 - 1, N0, fun n hn => ?_⟩
    have hlt : R.rabs (s N0 - s n) < 1 := hN0 N0 n (Nat.le_refl N0) hn
    have ⟨_, hr⟩ := R.rabs_lt.mp hlt
    apply R.le_of_lt
    have := R.add_lt_add_right hr (s n - 1)
    rwa [sub_add_sub_cancel_r, add_sub_cancel_r] at this
  have hbdd : ∃ B : R, ∀ x : R, S x → x ≤ B := by
    refine ⟨s N0 + 1, fun x ⟨N, hN⟩ => ?_⟩
    let m := Nat.max N0 N
    have h1 : x ≤ s m := hN m (Nat.le_max_right N0 N)
    have hlt : R.rabs (s m - s N0) < 1 := hN0 m N0 (Nat.le_max_left N0 N) (Nat.le_refl N0)
    have ⟨_, hr⟩ := R.rabs_lt.mp hlt
    have h2 : s m ≤ s N0 + 1 := by
      apply R.le_of_lt
      have := R.add_lt_add_right hr (s N0)
      rw [sub_add_cancel_r, R.add_comm 1 (s N0)] at this
      exact this
    exact R.le_trans h1 h2
  obtain ⟨L, hL_ub, hL_lub⟩ := R.exists_lub S hne hbdd
  refine ⟨L, fun ε hε => ?_⟩
  have hhalf : 0 < ε * R.ofQ Q.half := R.mul_pos hε R.ofQ_half_pos
  obtain ⟨N1, hN1⟩ := hs (ε * R.ofQ Q.half) hhalf
  have hmem : S (s N1 - ε * R.ofQ Q.half) := by
    refine ⟨N1, fun n hn => ?_⟩
    have hlt := hN1 N1 n (Nat.le_refl N1) hn
    have ⟨_, hr⟩ := R.rabs_lt.mp hlt
    apply R.le_of_lt
    have := R.add_lt_add_right hr (s n - ε * R.ofQ Q.half)
    rwa [sub_add_sub_cancel_r, add_sub_cancel_r] at this
  have hex_x : ∃ x : R, S x ∧ L - ε * R.ofQ Q.half < x := by
    apply Classical.byContradiction
    intro hno
    have hub : ∀ x : R, S x → x ≤ L - ε * R.ofQ Q.half := fun x hx =>
      R.not_lt.mp (fun hlt => hno ⟨x, hx, hlt⟩)
    have hle := hL_lub (L - ε * R.ofQ Q.half) hub
    have hlt : L - ε * R.ofQ Q.half < L := by
      apply R.sub_pos.mp
      rwa [sub_sub_self_r]
    exact R.lt_irrefl L (R.lt_of_le_of_lt hle hlt)
  obtain ⟨x, ⟨N2, hN2⟩, hx_gt⟩ := hex_x
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left N1 N2) hn
  have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_max_right N1 N2) hn
  change R.rabs (s n - L) < ε
  rw [R.rabs_lt]
  constructor
  · have h1 : L - ε * R.ofQ Q.half < s n := R.lt_of_lt_of_le hx_gt (hN2 n hn2)
    have h2 : -ε < -(ε * R.ofQ Q.half) := by
      apply R.neg_lt_neg
      have := R.add_lt_add_left hhalf (ε * R.ofQ Q.half)
      rw [R.add_zero, R.mul_half_add_mul_half] at this
      exact this
    have h3 : -(ε * R.ofQ Q.half) < s n - L := by
      have := R.add_lt_add_right h1 (-L)
      have heq1 : (L - ε * R.ofQ Q.half) + -L = -(ε * R.ofQ Q.half) := by
        rw [R.sub_eq_add_neg, R.add_comm L (-(ε * R.ofQ Q.half)), R.add_assoc,
            R.add_neg_cancel, R.add_zero]
      rwa [heq1, ← R.sub_eq_add_neg] at this
    exact R.lt_trans h2 h3
  · have hN1_le : s N1 - ε * R.ofQ Q.half ≤ L := hL_ub _ hmem
    have hsn_lt : s n < s N1 + ε * R.ofQ Q.half := by
      have hlt := hN1 n N1 hn1 (Nat.le_refl N1)
      have ⟨_, hr⟩ := R.rabs_lt.mp hlt
      have := R.add_lt_add_right hr (s N1)
      rw [sub_add_cancel_r, R.add_comm (ε * R.ofQ Q.half) (s N1)] at this
      exact this
    have h1 : s n - L < (s N1 + ε * R.ofQ Q.half) - (s N1 - ε * R.ofQ Q.half) :=
      R.lt_of_lt_of_le (R.add_lt_add_right hsn_lt (-L))
        (R.add_le_add_left (R.neg_le_neg hN1_le) (s N1 + ε * R.ofQ Q.half))
    have heq : (s N1 + ε * R.ofQ Q.half) - (s N1 - ε * R.ofQ Q.half) = ε := by
      rw [R.sub_eq_add_neg (s N1 + ε * R.ofQ Q.half), R.neg_sub, R.add_assoc,
          R.sub_eq_add_neg (ε * R.ofQ Q.half) (s N1),
          R.add_comm (ε * R.ofQ Q.half) (-s N1),
          ← R.add_assoc (ε * R.ofQ Q.half) (-s N1) (ε * R.ofQ Q.half),
          R.add_comm (ε * R.ofQ Q.half) (-s N1),
          R.add_assoc (-s N1) (ε * R.ofQ Q.half) (ε * R.ofQ Q.half),
          ← R.add_assoc (s N1) (-s N1) (ε * R.ofQ Q.half + ε * R.ofQ Q.half),
          R.add_neg_cancel, R.zero_add, R.mul_half_add_mul_half]
    rwa [heq] at h1

end Topology
end TechCore
