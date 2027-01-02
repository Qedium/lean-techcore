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

universe u v w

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

theorem dist_eq_zero_iff (x y : X) : TCMetricSpace.dist x y = 0 ↔ x = y := by
  constructor
  · exact TCMetricSpace.dist_eq_zero
  · rintro rfl; exact TCMetricSpace.dist_self x

theorem dist_pos_of_ne {x y : X} (h : x ≠ y) : 0 < TCMetricSpace.dist x y := by
  rcases TCMetricSpace.dist_nonneg x y with hpos | heq
  · exact hpos
  · exact absurd (TCMetricSpace.dist_eq_zero heq.symm) h

theorem dist_sub_dist_le (x y z : X) :
    TCMetricSpace.dist x z - TCMetricSpace.dist y z ≤ TCMetricSpace.dist x y := by
  have h := R.add_le_add_right (TCMetricSpace.dist_triangle x y z) (-TCMetricSpace.dist y z)
  rwa [R.add_assoc, R.add_neg_cancel, R.add_zero, ← R.sub_eq_add_neg] at h

/-- Reverse triangle inequality: `|d(x, z) - d(y, z)| ≤ d(x, y)`. -/
theorem abs_dist_sub_le (x y z : X) :
    R.rabs (TCMetricSpace.dist x z - TCMetricSpace.dist y z) ≤ TCMetricSpace.dist x y := by
  apply R.rabs_le.mpr
  constructor
  · have h := dist_sub_dist_le y x z
    rw [TCMetricSpace.dist_comm y x] at h
    have hneg := R.neg_le_neg h
    rwa [R.neg_sub] at hneg
  · exact dist_sub_dist_le x y z

theorem dist_triangle4 (x y z w : X) :
    TCMetricSpace.dist x w ≤
      TCMetricSpace.dist x y + TCMetricSpace.dist y z + TCMetricSpace.dist z w := by
  have h1 := TCMetricSpace.dist_triangle x z w
  have h2 := R.add_le_add_right (TCMetricSpace.dist_triangle x y z) (TCMetricSpace.dist z w)
  exact R.le_trans h1 h2

theorem mem_openBall_self {x : X} {r : R} (hr : 0 < r) : openBall x r x := by
  change TCMetricSpace.dist x x < r
  rwa [TCMetricSpace.dist_self]

theorem openBall_eq_empty_of_nonpos {x : X} {r : R} (hr : r ≤ 0) (y : X) :
    ¬ openBall x r y := fun hy =>
  R.lt_irrefl 0 (R.lt_of_le_of_lt (TCMetricSpace.dist_nonneg x y) (R.lt_of_lt_of_le hy hr))

theorem openBall_subset_openBall {x : X} {r₁ r₂ : R} (h : r₁ ≤ r₂)
    {y : X} (hy : openBall x r₁ y) : openBall x r₂ y :=
  R.lt_of_lt_of_le hy h

theorem openBall_subset_openBall_of_dist_add_le {x y : X} {r₁ r₂ : R}
    (h : TCMetricSpace.dist x y + r₁ ≤ r₂) {z : X} (hz : openBall y r₁ z) :
    openBall x r₂ z := by
  change TCMetricSpace.dist x z < r₂
  have htri := TCMetricSpace.dist_triangle x y z
  have hlt := R.add_lt_add_left hz (TCMetricSpace.dist x y)
  exact R.lt_of_le_of_lt htri (R.lt_of_lt_of_le hlt h)

/-- Every point in the intersection of two open balls admits an open ball inside both. -/
theorem exists_openBall_subset_openBall_inter {x y z : X} {r₁ r₂ : R}
    (hz1 : openBall x r₁ z) (hz2 : openBall y r₂ z) :
    ∃ r : R, 0 < r ∧ ∀ w : X, openBall z r w → openBall x r₁ w ∧ openBall y r₂ w := by
  have hopen : IsOpen (fun w => openBall x r₁ w ∧ openBall y r₂ w) :=
    isOpen_inter (isOpen_openBall x r₁) (isOpen_openBall y r₂)
  exact hopen z ⟨hz1, hz2⟩

def closedBall (x : X) (r : R) : X → Prop :=
  fun y => TCMetricSpace.dist x y ≤ r

theorem openBall_subset_closedBall {x y : X} {r : R} (hy : openBall x r y) :
    closedBall x r y :=
  R.le_of_lt hy

theorem isClosed_closedBall (x : X) (r : R) : IsClosed (closedBall x r) := by
  intro y hy
  have hlt : r < TCMetricSpace.dist x y := R.not_le.mp hy
  have hpos : 0 < TCMetricSpace.dist x y - r := R.sub_pos.mpr hlt
  refine ⟨TCMetricSpace.dist x y - r, hpos, fun z hz hmem => ?_⟩
  have htri : TCMetricSpace.dist x y ≤ TCMetricSpace.dist x z + TCMetricSpace.dist y z := by
    have h := TCMetricSpace.dist_triangle x z y
    rwa [TCMetricSpace.dist_comm z y] at h
  have hsum : TCMetricSpace.dist x z + TCMetricSpace.dist y z <
      r + (TCMetricSpace.dist x y - r) :=
    R.lt_of_le_of_lt (R.add_le_add_right hmem (TCMetricSpace.dist y z))
      (R.add_lt_add_left hz r)
  have heq : r + (TCMetricSpace.dist x y - r) = TCMetricSpace.dist x y := by
    rw [R.add_comm, R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero]
  rw [heq] at hsum
  exact R.lt_irrefl _ (R.lt_of_le_of_lt htri hsum)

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

theorem metricContinuous_id : MetricContinuous (fun x : X => x) :=
  fun _ ε hε => ⟨ε, hε, fun _ hy => hy⟩

theorem metricContinuous_const (c : Y) : MetricContinuous (fun _ : X => c) :=
  fun _ ε hε => ⟨1, R.zero_lt_one, fun _ _ => by rwa [TCMetricSpace.dist_self]⟩

theorem metricContinuousAt_comp {Z : Type w} [TCMetricSpace Z]
    {g : Y → Z} {f : X → Y} {x : X}
    (hg : MetricContinuousAt g (f x)) (hf : MetricContinuousAt f x) :
    MetricContinuousAt (fun a => g (f a)) x := by
  intro ε hε
  obtain ⟨η, hη, hstep_g⟩ := hg ε hε
  obtain ⟨δ, hδ, hstep_f⟩ := hf η hη
  exact ⟨δ, hδ, fun y hy => hstep_g (f y) (hstep_f y hy)⟩

theorem metricContinuous_comp {Z : Type w} [TCMetricSpace Z]
    {g : Y → Z} {f : X → Y}
    (hg : MetricContinuous g) (hf : MetricContinuous f) :
    MetricContinuous (fun a => g (f a)) :=
  fun x => metricContinuousAt_comp (hg (f x)) (hf x)

def IsLipschitz (K : R) (f : X → Y) : Prop :=
  0 ≤ K ∧ ∀ x y : X, TCMetricSpace.dist (f x) (f y) ≤ K * TCMetricSpace.dist x y

theorem isLipschitz_id : IsLipschitz 1 (fun x : X => x) :=
  ⟨R.le_of_lt R.zero_lt_one, fun x y => by rw [R.one_mul]; exact R.le_refl _⟩

theorem isLipschitz_const (c : Y) : IsLipschitz 0 (fun _ : X => c) :=
  ⟨R.le_refl 0, fun x y => by rw [TCMetricSpace.dist_self, R.zero_mul]; exact R.le_refl 0⟩

theorem isLipschitz_comp {Z : Type w} [TCMetricSpace Z]
    {K₁ K₂ : R} {g : Y → Z} {f : X → Y}
    (hg : IsLipschitz K₂ g) (hf : IsLipschitz K₁ f) :
    IsLipschitz (K₂ * K₁) (fun x => g (f x)) := by
  refine ⟨R.mul_nonneg hg.1 hf.1, fun x y => ?_⟩
  have h1 := hg.2 (f x) (f y)
  have h2 := R.mul_le_mul_of_nonneg_left (hf.2 x y) hg.1
  rw [← R.mul_assoc] at h2
  exact R.le_trans h1 h2

theorem metricContinuous_of_isLipschitz {K : R} {f : X → Y} (hf : IsLipschitz K f) :
    MetricContinuous f := by
  intro x ε hε
  have hK1_pos : 0 < K + 1 := by
    have h1 := R.add_le_add_right hf.1 1
    rw [R.zero_add] at h1
    exact R.lt_of_lt_of_le R.zero_lt_one h1
  have hK1_ne : K + 1 ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hK1_pos)
  refine ⟨ε * R.inv (K + 1), R.mul_pos hε (R.inv_pos hK1_pos), fun y hy => ?_⟩
  have h1 : TCMetricSpace.dist (f x) (f y) ≤ K * TCMetricSpace.dist x y := hf.2 x y
  have hK_le : K ≤ K + 1 := by
    have h := R.add_le_add_left (R.le_of_lt R.zero_lt_one) K
    rwa [R.add_zero] at h
  have h2 : K * TCMetricSpace.dist x y ≤ (K + 1) * TCMetricSpace.dist x y :=
    R.mul_le_mul_of_nonneg_right hK_le (TCMetricSpace.dist_nonneg x y)
  have h3 : (K + 1) * TCMetricSpace.dist x y < (K + 1) * (ε * R.inv (K + 1)) :=
    R.mul_lt_mul_of_pos_left hy hK1_pos
  have heq : (K + 1) * (ε * R.inv (K + 1)) = ε := by
    rw [R.mul_comm ε (R.inv (K + 1)), ← R.mul_assoc, R.mul_inv_cancel hK1_ne, R.one_mul]
  rw [heq] at h3
  exact R.lt_of_le_of_lt (R.le_trans h1 h2) h3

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

theorem isCauchy_map_of_isLipschitz {Y : Type v} [TCMetricSpace Y]
    {K : R} {f : X → Y} (hf : IsLipschitz K f) {s : Nat → X} (hs : IsCauchySeq s) :
    IsCauchySeq (fun n => f (s n)) := by
  intro ε hε
  have hK1_pos : 0 < K + 1 := by
    have h1 := R.add_le_add_right hf.1 1
    rw [R.zero_add] at h1
    exact R.lt_of_lt_of_le R.zero_lt_one h1
  have hK1_ne : K + 1 ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hK1_pos)
  obtain ⟨N, hN⟩ := hs (ε * R.inv (K + 1)) (R.mul_pos hε (R.inv_pos hK1_pos))
  refine ⟨N, fun m n hm hn => ?_⟩
  have h1 := hf.2 (s m) (s n)
  have hK_le : K ≤ K + 1 := by
    have h := R.add_le_add_left (R.le_of_lt R.zero_lt_one) K
    rwa [R.add_zero] at h
  have h2 := R.mul_le_mul_of_nonneg_right hK_le (TCMetricSpace.dist_nonneg (s m) (s n))
  have h3 := R.mul_lt_mul_of_pos_left (hN m n hm hn) hK1_pos
  have heq : (K + 1) * (ε * R.inv (K + 1)) = ε := by
    rw [R.mul_comm ε (R.inv (K + 1)), ← R.mul_assoc, R.mul_inv_cancel hK1_ne, R.one_mul]
  rw [heq] at h3
  exact R.lt_of_le_of_lt (R.le_trans h1 h2) h3

theorem tendsto_const (c : X) : Tendsto (fun _ => c) c :=
  fun ε hε => ⟨0, fun _ _ => by rwa [TCMetricSpace.dist_self]⟩

theorem id_le_of_strictMono {φ : Nat → Nat} (hφ : ∀ n : Nat, φ n < φ (n + 1)) :
    ∀ n : Nat, n ≤ φ n
  | 0 => Nat.zero_le _
  | n + 1 => Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (id_le_of_strictMono hφ n) (hφ n))

theorem tendsto_subseq {s : Nat → X} {L : X} {φ : Nat → Nat}
    (hs : Tendsto s L) (hφ : ∀ n : Nat, φ n < φ (n + 1)) :
    Tendsto (fun n => s (φ n)) L := by
  intro ε hε
  obtain ⟨N, hN⟩ := hs ε hε
  exact ⟨N, fun n hn => hN (φ n) (Nat.le_trans hn (id_le_of_strictMono hφ n))⟩

theorem isCauchy_subseq {s : Nat → X} {φ : Nat → Nat}
    (hs : IsCauchySeq s) (hφ : ∀ n : Nat, φ n < φ (n + 1)) :
    IsCauchySeq (fun n => s (φ n)) := by
  intro ε hε
  obtain ⟨N, hN⟩ := hs ε hε
  exact ⟨N, fun m n hm hn =>
    hN (φ m) (φ n)
      (Nat.le_trans hm (id_le_of_strictMono hφ m))
      (Nat.le_trans hn (id_le_of_strictMono hφ n))⟩

/-- A Cauchy sequence with a convergent subsequence converges to the same limit. -/
theorem tendsto_of_cauchy_of_subseq_tendsto {s : Nat → X} {L : X} {φ : Nat → Nat}
    (hcauchy : IsCauchySeq s) (hφ : ∀ n : Nat, φ n < φ (n + 1))
    (hsub : Tendsto (fun n => s (φ n)) L) : Tendsto s L := by
  intro ε hε
  have hhalf : 0 < ε * R.ofQ Q.half := R.mul_pos hε R.ofQ_half_pos
  obtain ⟨N1, hN1⟩ := hcauchy (ε * R.ofQ Q.half) hhalf
  obtain ⟨N2, hN2⟩ := hsub (ε * R.ofQ Q.half) hhalf
  let N := Nat.max N1 N2
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN1 n (φ N)
    (Nat.le_trans (Nat.le_max_left N1 N2) hn)
    (Nat.le_trans (Nat.le_max_left N1 N2) (id_le_of_strictMono hφ N))
  have h2 := hN2 N (Nat.le_max_right N1 N2)
  have htri := TCMetricSpace.dist_triangle (s n) (s (φ N)) L
  have hsum := R.add_lt_add h1 h2
  rw [R.mul_half_add_mul_half] at hsum
  exact R.lt_of_le_of_lt htri hsum

theorem tendsto_comp_of_metricContinuousAt {Y : Type v} [TCMetricSpace Y]
    {f : X → Y} {s : Nat → X} {L : X}
    (hf : MetricContinuousAt f L) (hs : Tendsto s L) :
    Tendsto (fun n => f (s n)) (f L) := by
  intro ε hε
  obtain ⟨δ, hδ, hstep⟩ := hf ε hε
  obtain ⟨N, hN⟩ := hs δ hδ
  refine ⟨N, fun n hn => ?_⟩
  rw [TCMetricSpace.dist_comm (f (s n)) (f L)]
  apply hstep (s n)
  rw [TCMetricSpace.dist_comm L (s n)]
  exact hN n hn

/-- A closed set contains the limit of any convergent sequence lying in it. -/
theorem mem_of_isClosed_of_tendsto {F : X → Prop} {s : Nat → X} {L : X}
    (hF : IsClosed F) (hs : ∀ n : Nat, F (s n)) (hlim : Tendsto s L) : F L := by
  apply Classical.byContradiction
  intro hnot
  obtain ⟨r, hr, hball⟩ := hF L hnot
  obtain ⟨N, hN⟩ := hlim r hr
  have hmem : openBall L r (s N) := by
    change TCMetricSpace.dist L (s N) < r
    rw [TCMetricSpace.dist_comm]
    exact hN N (Nat.le_refl N)
  exact hball (s N) hmem (hs N)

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

section DistanceContinuity

variable {X : Type u} [TCMetricSpace X]

theorem isLipschitz_dist_right (z : X) :
    IsLipschitz 1 (fun x : X => TCMetricSpace.dist x z) := by
  refine ⟨R.le_of_lt R.zero_lt_one, fun x y => ?_⟩
  rw [R.one_mul]
  exact abs_dist_sub_le x y z

theorem isLipschitz_dist_left (z : X) :
    IsLipschitz 1 (fun x : X => TCMetricSpace.dist z x) := by
  refine ⟨R.le_of_lt R.zero_lt_one, fun x y => ?_⟩
  rw [R.one_mul]
  change R.rabs (TCMetricSpace.dist z x - TCMetricSpace.dist z y) ≤ TCMetricSpace.dist x y
  rw [TCMetricSpace.dist_comm z x, TCMetricSpace.dist_comm z y]
  exact abs_dist_sub_le x y z

theorem metricContinuous_dist_right (z : X) :
    MetricContinuous (fun x : X => TCMetricSpace.dist x z) :=
  metricContinuous_of_isLipschitz (isLipschitz_dist_right z)

theorem metricContinuous_dist_left (z : X) :
    MetricContinuous (fun x : X => TCMetricSpace.dist z x) :=
  metricContinuous_of_isLipschitz (isLipschitz_dist_left z)

theorem tendsto_dist {s t : Nat → X} {L₁ L₂ : X}
    (hs : Tendsto s L₁) (ht : Tendsto t L₂) :
    Tendsto (fun n => TCMetricSpace.dist (s n) (t n)) (TCMetricSpace.dist L₁ L₂) := by
  intro ε hε
  have hhalf : 0 < ε * R.ofQ Q.half := R.mul_pos hε R.ofQ_half_pos
  obtain ⟨N1, hN1⟩ := hs (ε * R.ofQ Q.half) hhalf
  obtain ⟨N2, hN2⟩ := ht (ε * R.ofQ Q.half) hhalf
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  change R.rabs (TCMetricSpace.dist (s n) (t n) - TCMetricSpace.dist L₁ L₂) < ε
  have htri := R.rabs_sub_le
    (TCMetricSpace.dist (s n) (t n))
    (TCMetricSpace.dist L₁ (t n))
    (TCMetricSpace.dist L₁ L₂)
  have h1 : R.rabs (TCMetricSpace.dist (s n) (t n) - TCMetricSpace.dist L₁ (t n)) ≤
      TCMetricSpace.dist (s n) L₁ := abs_dist_sub_le (s n) L₁ (t n)
  have h2 : R.rabs (TCMetricSpace.dist L₁ (t n) - TCMetricSpace.dist L₁ L₂) ≤
      TCMetricSpace.dist (t n) L₂ := by
    rw [TCMetricSpace.dist_comm L₁ (t n), TCMetricSpace.dist_comm L₁ L₂]
    exact abs_dist_sub_le (t n) L₂ L₁
  have hsum := R.add_lt_add
    (hN1 n (Nat.le_trans (Nat.le_max_left N1 N2) hn))
    (hN2 n (Nat.le_trans (Nat.le_max_right N1 N2) hn))
  rw [R.mul_half_add_mul_half] at hsum
  exact R.lt_of_le_of_lt (R.le_trans htri (R.add_le_add h1 h2)) hsum

end DistanceContinuity

theorem real_tendsto_iff_seqLim (s : Nat → R) (L : R) :
    Tendsto s L ↔ R.SeqLim s L :=
  Iff.rfl

end Topology
end TechCore
