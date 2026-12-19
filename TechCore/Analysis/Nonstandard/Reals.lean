/-
  TechCore.Analysis.Nonstandard.Reals
  Pure Lean 4.36.0 (Init + Rationals only — zero dependency on Ultrafilter/Hyperreal)
  Cauchy reals ordered field R (`PureNSA.PreR`, `PureNSA.R`), algebraic helpers,
  R/Q manual tactics (`nsa_ring`, `r_order`, `nsa_linarith_step`), and real completeness.
-/
import TechCore.Analysis.Nonstandard.Rationals

set_option autoImplicit false

namespace PureNSA


def IsCauchy (f : Nat → Q) : Prop :=
  ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → Q.qabs (f m - f n) < ε

structure PreR where
  seq : Nat → Q
  cauchy : IsCauchy seq

namespace PreR

def equiv (a b : PreR) : Prop :=
  ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → Q.qabs (a.seq n - b.seq n) < ε

theorem equiv_refl (a : PreR) : equiv a a := by
  intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  rw [Q.sub_self, Q.qabs_zero]
  exact hε

theorem equiv_symm {a b : PreR} (h : equiv a b) : equiv b a := by
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun n hn => ?_⟩
  rw [Q.qabs_sub_comm]
  exact hN n hn

theorem equiv_trans {a b c : PreR} (h1 : equiv a b) (h2 : equiv b c) : equiv a c := by
  intro ε hε
  have hε2 : 0 < ε * Q.half := Q.mul_pos hε Q.half_pos
  obtain ⟨N1, hN1⟩ := h1 (ε * Q.half) hε2
  obtain ⟨N2, hN2⟩ := h2 (ε * Q.half) hε2
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left N1 N2) hn
  have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_max_right N1 N2) hn
  calc
    Q.qabs (a.seq n - c.seq n)
      ≤ Q.qabs (a.seq n - b.seq n) + Q.qabs (b.seq n - c.seq n) := Q.qabs_sub_le _ _ _
    _ < ε * Q.half + ε * Q.half := Q.add_lt_add (hN1 n hn1) (hN2 n hn2)
    _ = ε := Q.mul_half_add_mul_half ε

instance instSetoid : Setoid PreR where
  r := equiv
  iseqv := ⟨equiv_refl, equiv_symm, equiv_trans⟩

private theorem prefix_bound (f : Nat → Q) :
    ∀ N : Nat, ∃ B : Q, 0 < B ∧ ∀ k : Nat, k ≤ N → Q.qabs (f k) ≤ B
  | 0 => ⟨Q.qabs (f 0) + 1,
      Q.lt_of_lt_of_le Q.zero_lt_one (by
        have := Q.add_le_add_right (Q.qabs_nonneg (f 0)) 1
        rwa [Q.zero_add] at this),
      fun k hk => by
        have hk0 : k = 0 := by omega
        rw [hk0]
        have := Q.add_le_add_left (Q.le_of_lt Q.zero_lt_one) (Q.qabs (f 0))
        rwa [Q.add_zero] at this⟩
  | N + 1 => by
    obtain ⟨B, hBpos, hB⟩ := prefix_bound f N
    refine ⟨B + Q.qabs (f (N + 1)), ?_, fun k hk => ?_⟩
    · exact Q.lt_of_lt_of_le hBpos (by
        have := Q.add_le_add_left (Q.qabs_nonneg (f (N + 1))) B
        rwa [Q.add_zero] at this)
    · by_cases hkn : k ≤ N
      · exact Q.le_trans (hB k hkn) (by
          have := Q.add_le_add_left (Q.qabs_nonneg (f (N + 1))) B
          rwa [Q.add_zero] at this)
      · have hkeq : k = N + 1 := by omega
        rw [hkeq]
        have := Q.add_le_add_right (Q.le_of_lt hBpos) (Q.qabs (f (N + 1)))
        rwa [Q.zero_add] at this

theorem bounded (a : PreR) : ∃ B : Q, 0 < B ∧ ∀ n : Nat, Q.qabs (a.seq n) ≤ B := by
  obtain ⟨N, hN⟩ := a.cauchy 1 Q.zero_lt_one
  obtain ⟨B0, hB0pos, hB0⟩ := prefix_bound a.seq N
  refine ⟨B0 + 1, Q.add_lt_add hB0pos Q.zero_lt_one |> fun h => by rwa [Q.zero_add] at h, fun n => ?_⟩
  by_cases hn : n ≤ N
  · exact Q.le_trans (hB0 n hn) (by
      have := Q.add_le_add_left (Q.le_of_lt Q.zero_lt_one) B0
      rwa [Q.add_zero] at this)
  · have hn' : N ≤ n := by omega
    have hdiff : Q.qabs (a.seq n - a.seq N) < 1 := hN n N hn' (Nat.le_refl N)
    have htri : Q.qabs (a.seq n) ≤ Q.qabs (a.seq N) + Q.qabs (a.seq n - a.seq N) := by
      have heq : a.seq n = a.seq N + (a.seq n - a.seq N) := by
        rw [Q.sub_eq_add_neg, Q.add_comm (a.seq n), ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
      have hle := Q.qabs_add_le (a.seq N) (a.seq n - a.seq N)
      rwa [← heq] at hle
    exact Q.le_trans htri (Q.add_le_add (hB0 N (Nat.le_refl N)) (Q.le_of_lt hdiff))

def ofQ (q : Q) : PreR where
  seq := fun _ => q
  cauchy := fun ε hε => ⟨0, fun _ _ _ _ => by rw [Q.sub_self, Q.qabs_zero]; exact hε⟩

def add (a b : PreR) : PreR where
  seq := fun n => a.seq n + b.seq n
  cauchy := fun ε hε => by
    have hε2 : 0 < ε * Q.half := Q.mul_pos hε Q.half_pos
    obtain ⟨N1, hN1⟩ := a.cauchy (ε * Q.half) hε2
    obtain ⟨N2, hN2⟩ := b.cauchy (ε * Q.half) hε2
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have hm1 : N1 ≤ m := Nat.le_trans (Nat.le_max_left _ _) hm
    have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
    have hm2 : N2 ≤ m := Nat.le_trans (Nat.le_max_right _ _) hm
    have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
    have heq : (a.seq m + b.seq m) - (a.seq n + b.seq n) = (a.seq m - a.seq n) + (b.seq m - b.seq n) := by
      rw [Q.sub_eq_add_neg, Q.neg_add, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
          Q.add_assoc, ← Q.add_assoc (b.seq m) (-a.seq n) (-b.seq n),
          Q.add_comm (b.seq m) (-a.seq n), Q.add_assoc (-a.seq n) (b.seq m) (-b.seq n),
          ← Q.add_assoc]
    rw [heq]
    calc
      Q.qabs ((a.seq m - a.seq n) + (b.seq m - b.seq n))
        ≤ Q.qabs (a.seq m - a.seq n) + Q.qabs (b.seq m - b.seq n) := Q.qabs_add_le _ _
      _ < ε * Q.half + ε * Q.half := Q.add_lt_add (hN1 m n hm1 hn1) (hN2 m n hm2 hn2)
      _ = ε := Q.mul_half_add_mul_half ε

def neg (a : PreR) : PreR where
  seq := fun n => -(a.seq n)
  cauchy := fun ε hε => by
    obtain ⟨N, hN⟩ := a.cauchy ε hε
    refine ⟨N, fun m n hm hn => ?_⟩
    have heq : -a.seq m - -a.seq n = -(a.seq m - a.seq n) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add]
    rw [heq, Q.qabs_neg]
    exact hN m n hm hn

def mul (a b : PreR) : PreR where
  seq := fun n => a.seq n * b.seq n
  cauchy := fun ε hε => by
    obtain ⟨Ba, hBa_pos, hBa⟩ := bounded a
    obtain ⟨Bb, hBb_pos, hBb⟩ := bounded b
    have hεa : 0 < ε * Q.half * Q.inv Bb := Q.mul_pos (Q.mul_pos hε Q.half_pos) (Q.inv_pos hBb_pos)
    have hεb : 0 < ε * Q.half * Q.inv Ba := Q.mul_pos (Q.mul_pos hε Q.half_pos) (Q.inv_pos hBa_pos)
    obtain ⟨N1, hN1⟩ := a.cauchy _ hεa
    obtain ⟨N2, hN2⟩ := b.cauchy _ hεb
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have hm1 : N1 ≤ m := Nat.le_trans (Nat.le_max_left _ _) hm
    have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
    have hm2 : N2 ≤ m := Nat.le_trans (Nat.le_max_right _ _) hm
    have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
    have heq : a.seq m * b.seq m - a.seq n * b.seq n =
        (a.seq m - a.seq n) * b.seq m + a.seq n * (b.seq m - b.seq n) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
          Q.right_distrib, Q.left_distrib, Q.neg_mul, Q.mul_neg,
          Q.add_assoc, ← Q.add_assoc (-(a.seq n * b.seq m)) (a.seq n * b.seq m),
          Q.neg_add_cancel, Q.zero_add]
    rw [heq]
    have h1 : Q.qabs ((a.seq m - a.seq n) * b.seq m) < ε * Q.half := by
      rw [Q.qabs_mul]
      have hneBb : Bb ≠ 0 := fun h => Q.lt_irrefl 0 (h ▸ hBb_pos)
      calc
        Q.qabs (a.seq m - a.seq n) * Q.qabs (b.seq m)
          ≤ Q.qabs (a.seq m - a.seq n) * Bb :=
            Q.mul_le_mul_of_nonneg_left (hBb m) (Q.qabs_nonneg _)
        _ < (ε * Q.half * Q.inv Bb) * Bb := Q.mul_lt_mul_of_pos_right (hN1 m n hm1 hn1) hBb_pos
        _ = ε * Q.half * (Q.inv Bb * Bb) := Q.mul_assoc _ _ _
        _ = ε * Q.half * 1 := by rw [Q.inv_mul_cancel hneBb]
        _ = ε * Q.half := Q.mul_one _
    have h2 : Q.qabs (a.seq n * (b.seq m - b.seq n)) < ε * Q.half := by
      rw [Q.qabs_mul]
      have hneBa : Ba ≠ 0 := fun h => Q.lt_irrefl 0 (h ▸ hBa_pos)
      calc
        Q.qabs (a.seq n) * Q.qabs (b.seq m - b.seq n)
          ≤ Ba * Q.qabs (b.seq m - b.seq n) :=
            Q.mul_le_mul_of_nonneg_right (hBa n) (Q.qabs_nonneg _)
        _ < Ba * (ε * Q.half * Q.inv Ba) := Q.mul_lt_mul_of_pos_left (hN2 m n hm2 hn2) hBa_pos
        _ = ε * Q.half * (Ba * Q.inv Ba) := by
          rw [Q.mul_comm Ba, Q.mul_assoc, Q.mul_comm (Q.inv Ba) Ba]
        _ = ε * Q.half * 1 := by rw [Q.mul_inv_cancel hneBa]
        _ = ε * Q.half := Q.mul_one _
    calc
      Q.qabs ((a.seq m - a.seq n) * b.seq m + a.seq n * (b.seq m - b.seq n))
        ≤ Q.qabs ((a.seq m - a.seq n) * b.seq m) + Q.qabs (a.seq n * (b.seq m - b.seq n)) :=
          Q.qabs_add_le _ _
      _ < ε * Q.half + ε * Q.half := Q.add_lt_add h1 h2
      _ = ε := Q.mul_half_add_mul_half ε

theorem add_resp {a₁ a₂ b₁ b₂ : PreR} (ha : equiv a₁ a₂) (hb : equiv b₁ b₂) :
    equiv (add a₁ b₁) (add a₂ b₂) := by
  intro ε hε
  have hε2 : 0 < ε * Q.half := Q.mul_pos hε Q.half_pos
  obtain ⟨N1, hN1⟩ := ha (ε * Q.half) hε2
  obtain ⟨N2, hN2⟩ := hb (ε * Q.half) hε2
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  change Q.qabs ((a₁.seq n + b₁.seq n) - (a₂.seq n + b₂.seq n)) < ε
  have heq : (a₁.seq n + b₁.seq n) - (a₂.seq n + b₂.seq n) =
      (a₁.seq n - a₂.seq n) + (b₁.seq n - b₂.seq n) := by
    rw [Q.sub_eq_add_neg, Q.neg_add, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
        Q.add_assoc, ← Q.add_assoc (b₁.seq n) (-a₂.seq n) (-b₂.seq n),
        Q.add_comm (b₁.seq n) (-a₂.seq n), Q.add_assoc (-a₂.seq n) (b₁.seq n) (-b₂.seq n),
        ← Q.add_assoc]
  rw [heq]
  calc
    Q.qabs ((a₁.seq n - a₂.seq n) + (b₁.seq n - b₂.seq n))
      ≤ Q.qabs (a₁.seq n - a₂.seq n) + Q.qabs (b₁.seq n - b₂.seq n) := Q.qabs_add_le _ _
    _ < ε * Q.half + ε * Q.half := Q.add_lt_add (hN1 n hn1) (hN2 n hn2)
    _ = ε := Q.mul_half_add_mul_half ε

theorem neg_resp {a₁ a₂ : PreR} (ha : equiv a₁ a₂) : equiv (neg a₁) (neg a₂) := by
  intro ε hε
  obtain ⟨N, hN⟩ := ha ε hε
  refine ⟨N, fun n hn => ?_⟩
  change Q.qabs (-a₁.seq n - -a₂.seq n) < ε
  have heq : -a₁.seq n - -a₂.seq n = -(a₁.seq n - a₂.seq n) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add]
  rw [heq, Q.qabs_neg]
  exact hN n hn

theorem mul_resp {a₁ a₂ b₁ b₂ : PreR} (ha : equiv a₁ a₂) (hb : equiv b₁ b₂) :
    equiv (mul a₁ b₁) (mul a₂ b₂) := by
  intro ε hε
  obtain ⟨Ba2, hBa2_pos, hBa2⟩ := bounded a₂
  obtain ⟨Bb1, hBb1_pos, hBb1⟩ := bounded b₁
  have hεa : 0 < ε * Q.half * Q.inv Bb1 := Q.mul_pos (Q.mul_pos hε Q.half_pos) (Q.inv_pos hBb1_pos)
  have hεb : 0 < ε * Q.half * Q.inv Ba2 := Q.mul_pos (Q.mul_pos hε Q.half_pos) (Q.inv_pos hBa2_pos)
  obtain ⟨N1, hN1⟩ := ha _ hεa
  obtain ⟨N2, hN2⟩ := hb _ hεb
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  change Q.qabs (a₁.seq n * b₁.seq n - a₂.seq n * b₂.seq n) < ε
  have heq : a₁.seq n * b₁.seq n - a₂.seq n * b₂.seq n =
      (a₁.seq n - a₂.seq n) * b₁.seq n + a₂.seq n * (b₁.seq n - b₂.seq n) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
        Q.right_distrib, Q.left_distrib, Q.neg_mul, Q.mul_neg,
        Q.add_assoc, ← Q.add_assoc (-(a₂.seq n * b₁.seq n)) (a₂.seq n * b₁.seq n),
        Q.neg_add_cancel, Q.zero_add]
  rw [heq]
  have h1 : Q.qabs ((a₁.seq n - a₂.seq n) * b₁.seq n) < ε * Q.half := by
    rw [Q.qabs_mul]
    have hne : Bb1 ≠ 0 := fun h => Q.lt_irrefl 0 (h ▸ hBb1_pos)
    calc
      Q.qabs (a₁.seq n - a₂.seq n) * Q.qabs (b₁.seq n)
        ≤ Q.qabs (a₁.seq n - a₂.seq n) * Bb1 := Q.mul_le_mul_of_nonneg_left (hBb1 n) (Q.qabs_nonneg _)
      _ < (ε * Q.half * Q.inv Bb1) * Bb1 := Q.mul_lt_mul_of_pos_right (hN1 n hn1) hBb1_pos
      _ = ε * Q.half * (Q.inv Bb1 * Bb1) := Q.mul_assoc _ _ _
      _ = ε * Q.half * 1 := by rw [Q.inv_mul_cancel hne]
      _ = ε * Q.half := Q.mul_one _
  have h2 : Q.qabs (a₂.seq n * (b₁.seq n - b₂.seq n)) < ε * Q.half := by
    rw [Q.qabs_mul]
    have hne : Ba2 ≠ 0 := fun h => Q.lt_irrefl 0 (h ▸ hBa2_pos)
    calc
      Q.qabs (a₂.seq n) * Q.qabs (b₁.seq n - b₂.seq n)
        ≤ Ba2 * Q.qabs (b₁.seq n - b₂.seq n) := Q.mul_le_mul_of_nonneg_right (hBa2 n) (Q.qabs_nonneg _)
      _ < Ba2 * (ε * Q.half * Q.inv Ba2) := Q.mul_lt_mul_of_pos_left (hN2 n hn2) hBa2_pos
      _ = ε * Q.half * (Ba2 * Q.inv Ba2) := by
        rw [Q.mul_comm Ba2, Q.mul_assoc, Q.mul_comm (Q.inv Ba2) Ba2]
      _ = ε * Q.half * 1 := by rw [Q.mul_inv_cancel hne]
      _ = ε * Q.half := Q.mul_one _
  calc
    Q.qabs ((a₁.seq n - a₂.seq n) * b₁.seq n + a₂.seq n * (b₁.seq n - b₂.seq n))
      ≤ Q.qabs ((a₁.seq n - a₂.seq n) * b₁.seq n) + Q.qabs (a₂.seq n * (b₁.seq n - b₂.seq n)) :=
        Q.qabs_add_le _ _
    _ < ε * Q.half + ε * Q.half := Q.add_lt_add h1 h2
    _ = ε := Q.mul_half_add_mul_half ε

def Pos (a : PreR) : Prop :=
  ∃ δ : Q, 0 < δ ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n → δ ≤ a.seq n

private theorem sub_half_eq_half (δ : Q) : δ - δ * Q.half = δ * Q.half := by
  have h3 : δ - δ * Q.half = (δ * Q.half + δ * Q.half) - δ * Q.half := by
    rw [Q.mul_half_add_mul_half]
  rw [h3, Q.sub_eq_add_neg, Q.add_assoc, Q.add_neg_cancel, Q.add_zero]

theorem pos_resp_aux {a b : PreR} (hab : equiv a b) (ha : Pos a) : Pos b := by
  obtain ⟨δ, hδ, N1, hN1⟩ := ha
  have hδ2 : 0 < δ * Q.half := Q.mul_pos hδ Q.half_pos
  obtain ⟨N2, hN2⟩ := hab (δ * Q.half) hδ2
  refine ⟨δ * Q.half, hδ2, max N1 N2, fun n hn => ?_⟩
  have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  have hdiff : a.seq n - b.seq n < δ * Q.half := (Q.qabs_lt.mp (hN2 n hn2)).2
  have h1 : δ ≤ a.seq n := hN1 n hn1
  have h4 : a.seq n - δ * Q.half < b.seq n := by
    have := Q.add_lt_add_right hdiff (b.seq n)
    rw [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero] at this
    have := Q.add_lt_add_right this (-(δ * Q.half))
    rwa [Q.add_comm (δ * Q.half) (b.seq n), Q.add_assoc, Q.add_neg_cancel, Q.add_zero,
         ← Q.sub_eq_add_neg] at this
  have h5 : δ * Q.half ≤ a.seq n - δ * Q.half := by
    calc
      δ * Q.half = δ - δ * Q.half := (sub_half_eq_half δ).symm
      _ ≤ a.seq n - δ * Q.half := Q.add_le_add_right h1 (-(δ * Q.half))
  exact Q.le_of_lt (Q.lt_of_le_of_lt h5 h4)

theorem pos_resp {a b : PreR} (hab : equiv a b) : Pos a = Pos b :=
  propext ⟨pos_resp_aux hab, pos_resp_aux (equiv_symm hab)⟩

theorem trichotomy (a : PreR) : equiv a (ofQ 0) ∨ Pos a ∨ Pos (neg a) := by
  by_cases hz : equiv a (ofQ 0)
  · exact Or.inl hz
  · right
    have hnot : ∃ ε : Q, 0 < ε ∧ ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ ε ≤ Q.qabs (a.seq n) := by
      apply Classical.byContradiction
      intro h
      apply hz
      intro ε hε
      apply Classical.byContradiction
      intro hno
      apply h
      refine ⟨ε, hε, fun N => ?_⟩
      apply Classical.byContradiction
      intro hno2
      apply hno
      refine ⟨N, fun n hn => ?_⟩
      change Q.qabs (a.seq n - 0) < ε
      rw [Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero]
      apply Classical.byContradiction
      intro hge
      exact hno2 ⟨n, hn, Q.not_lt.mp hge⟩
    obtain ⟨ε, hε, hbig⟩ := hnot
    have hε2 : 0 < ε * Q.half := Q.mul_pos hε Q.half_pos
    obtain ⟨N0, hN0⟩ := a.cauchy (ε * Q.half) hε2
    obtain ⟨n0, hn0, hbig0⟩ := hbig N0
    by_cases hsgn : 0 ≤ a.seq n0
    · left
      rw [Q.qabs_of_nonneg hsgn] at hbig0
      refine ⟨ε * Q.half, hε2, N0, fun n hn => ?_⟩
      have hdiff : a.seq n0 - a.seq n < ε * Q.half := (Q.qabs_lt.mp (hN0 n0 n hn0 hn)).2
      have h1 : a.seq n0 - ε * Q.half < a.seq n := by
        have := Q.add_lt_add_right hdiff (a.seq n)
        rw [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero] at this
        have := Q.add_lt_add_right this (-(ε * Q.half))
        rwa [Q.add_comm (ε * Q.half) (a.seq n), Q.add_assoc, Q.add_neg_cancel, Q.add_zero,
             ← Q.sub_eq_add_neg] at this
      have h2 : ε * Q.half ≤ a.seq n0 - ε * Q.half := by
        calc
          ε * Q.half = ε - ε * Q.half := (sub_half_eq_half ε).symm
          _ ≤ a.seq n0 - ε * Q.half := Q.add_le_add_right hbig0 (-(ε * Q.half))
      exact Q.le_of_lt (Q.lt_of_le_of_lt h2 h1)
    · right
      rw [Q.qabs_of_neg (Q.not_le.mp hsgn)] at hbig0
      refine ⟨ε * Q.half, hε2, N0, fun n hn => ?_⟩
      change ε * Q.half ≤ -a.seq n
      have hdiff : a.seq n - a.seq n0 < ε * Q.half := (Q.qabs_lt.mp (hN0 n n0 hn hn0)).2
      have h1 : (-a.seq n0) - ε * Q.half < -a.seq n := by
        have hdiff' : (-a.seq n0) - (-a.seq n) < ε * Q.half := by
          have heq : (-a.seq n0) - (-a.seq n) = a.seq n - a.seq n0 := by
            rw [Q.sub_eq_add_neg, Q.neg_neg, Q.add_comm, ← Q.sub_eq_add_neg]
          rwa [heq]
        have := Q.add_lt_add_right hdiff' (-a.seq n)
        rw [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero] at this
        have := Q.add_lt_add_right this (-(ε * Q.half))
        rwa [Q.add_comm (ε * Q.half) (-a.seq n), Q.add_assoc, Q.add_neg_cancel, Q.add_zero,
             ← Q.sub_eq_add_neg] at this
      have h2 : ε * Q.half ≤ (-a.seq n0) - ε * Q.half := by
        calc
          ε * Q.half = ε - ε * Q.half := (sub_half_eq_half ε).symm
          _ ≤ (-a.seq n0) - ε * Q.half := Q.add_le_add_right hbig0 (-(ε * Q.half))
      exact Q.le_of_lt (Q.lt_of_le_of_lt h2 h1)

theorem bounded_away_of_not_zero {a : PreR} (h : ¬ equiv a (ofQ 0)) :
    ∃ δ : Q, 0 < δ ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n → δ ≤ Q.qabs (a.seq n) := by
  rcases trichotomy a with hz | hpos | hneg
  · exact absurd hz h
  · obtain ⟨δ, hδ, N, hN⟩ := hpos
    exact ⟨δ, hδ, N, fun n hn => Q.le_trans (hN n hn) (Q.le_qabs_self _)⟩
  · obtain ⟨δ, hδ, N, hN⟩ := hneg
    exact ⟨δ, hδ, N, fun n hn => Q.le_trans (hN n hn) (Q.neg_le_qabs_self _)⟩

noncomputable def mkInv (a : PreR) (h : ¬ equiv a (ofQ 0)) : PreR :=
  let hba := bounded_away_of_not_zero h
  let δ := Classical.choose hba
  let hδ_spec := Classical.choose_spec hba
  let N0 := Classical.choose hδ_spec.2
  { seq := fun n => if n < N0 then 0 else Q.inv (a.seq n)
    cauchy := fun ε hε => by
      have hδ : 0 < δ := hδ_spec.1
      have hN0 : ∀ n : Nat, N0 ≤ n → δ ≤ Q.qabs (a.seq n) := Classical.choose_spec hδ_spec.2
      have hε' : 0 < ε * (δ * δ) := Q.mul_pos hε (Q.mul_pos hδ hδ)
      obtain ⟨N1, hN1⟩ := a.cauchy (ε * (δ * δ)) hε'
      refine ⟨max N0 N1, fun m n hm hn => ?_⟩
      have hm0 : N0 ≤ m := Nat.le_trans (Nat.le_max_left _ _) hm
      have hn0 : N0 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
      have hm1 : N1 ≤ m := Nat.le_trans (Nat.le_max_right _ _) hm
      have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
      have hnm : ¬ m < N0 := by omega
      have hnn : ¬ n < N0 := by omega
      simp only [hnm, hnn, ↓reduceIte]
      have ham_pos : 0 < Q.qabs (a.seq m) := Q.lt_of_lt_of_le hδ (hN0 m hm0)
      have han_pos : 0 < Q.qabs (a.seq n) := Q.lt_of_lt_of_le hδ (hN0 n hn0)
      have ham_ne : a.seq m ≠ 0 := fun hz => Q.lt_irrefl 0 (by rwa [hz, Q.qabs_zero] at ham_pos)
      have han_ne : a.seq n ≠ 0 := fun hz => Q.lt_irrefl 0 (by rwa [hz, Q.qabs_zero] at han_pos)
      have hdiff_eq : Q.inv (a.seq m) - Q.inv (a.seq n) =
          (a.seq n - a.seq m) * Q.inv (a.seq m * a.seq n) := by
        rw [Q.inv_mul_eq_mul_inv ham_ne han_ne, Q.sub_eq_add_neg, Q.sub_eq_add_neg,
            Q.right_distrib, Q.neg_mul]
        have h1 : a.seq n * (Q.inv (a.seq m) * Q.inv (a.seq n)) = Q.inv (a.seq m) := by
          rw [Q.mul_comm (Q.inv (a.seq m)) (Q.inv (a.seq n)), ← Q.mul_assoc,
              Q.mul_inv_cancel han_ne, Q.one_mul]
        have h2 : a.seq m * (Q.inv (a.seq m) * Q.inv (a.seq n)) = Q.inv (a.seq n) := by
          rw [← Q.mul_assoc, Q.mul_inv_cancel ham_ne, Q.one_mul]
        rw [h1, h2]
      rw [hdiff_eq, Q.qabs_mul]
      have hinv_abs : Q.qabs (Q.inv (a.seq m * a.seq n)) ≤ Q.inv (δ * δ) := by
        have hprod_ne : a.seq m * a.seq n ≠ 0 := by
          intro hz
          have := Q.qabs_mul (a.seq m) (a.seq n)
          rw [hz, Q.qabs_zero] at this
          have hp := Q.mul_pos ham_pos han_pos
          rw [← this] at hp
          exact Q.lt_irrefl 0 hp
        have hqinv : Q.qabs (Q.inv (a.seq m * a.seq n)) = Q.inv (Q.qabs (a.seq m * a.seq n)) := by
          have h1 : Q.qabs (a.seq m * a.seq n) * Q.qabs (Q.inv (a.seq m * a.seq n)) = 1 := by
            rw [← Q.qabs_mul, Q.mul_inv_cancel hprod_ne, Q.qabs_of_nonneg (Q.le_of_lt Q.zero_lt_one)]
          have hqa_ne : Q.qabs (a.seq m * a.seq n) ≠ 0 := by
            rw [Q.qabs_mul]
            exact fun hz => Q.lt_irrefl 0 (hz ▸ Q.mul_pos ham_pos han_pos)
          calc
            Q.qabs (Q.inv (a.seq m * a.seq n))
              = 1 * Q.qabs (Q.inv (a.seq m * a.seq n)) := (Q.one_mul _).symm
            _ = (Q.inv (Q.qabs (a.seq m * a.seq n)) * Q.qabs (a.seq m * a.seq n)) *
                Q.qabs (Q.inv (a.seq m * a.seq n)) := by rw [Q.inv_mul_cancel hqa_ne]
            _ = Q.inv (Q.qabs (a.seq m * a.seq n)) * 1 := by rw [Q.mul_assoc, h1]
            _ = Q.inv (Q.qabs (a.seq m * a.seq n)) := Q.mul_one _
        rw [hqinv, Q.qabs_mul]
        apply Q.inv_le_inv_of_le (Q.mul_pos hδ hδ)
        exact Q.le_trans (Q.mul_le_mul_of_nonneg_right (hN0 m hm0) (Q.le_of_lt hδ))
          (Q.mul_le_mul_of_nonneg_left (hN0 n hn0) (Q.qabs_nonneg _))
      have hdd_pos : 0 < δ * δ := Q.mul_pos hδ hδ
      have hdd_ne : δ * δ ≠ 0 := fun hz => Q.lt_irrefl 0 (hz ▸ hdd_pos)
      calc
        Q.qabs (a.seq n - a.seq m) * Q.qabs (Q.inv (a.seq m * a.seq n))
          ≤ Q.qabs (a.seq n - a.seq m) * Q.inv (δ * δ) :=
            Q.mul_le_mul_of_nonneg_left hinv_abs (Q.qabs_nonneg _)
        _ < (ε * (δ * δ)) * Q.inv (δ * δ) :=
            Q.mul_lt_mul_of_pos_right (hN1 n m hn1 hm1) (Q.inv_pos hdd_pos)
        _ = ε * ((δ * δ) * Q.inv (δ * δ)) := Q.mul_assoc _ _ _
        _ = ε * 1 := by rw [Q.mul_inv_cancel hdd_ne]
        _ = ε := Q.mul_one _ }

theorem mul_mkInv (a : PreR) (h : ¬ equiv a (ofQ 0)) : equiv (mul a (mkInv a h)) (ofQ 1) := by
  intro ε hε
  let hba := bounded_away_of_not_zero h
  let δ := Classical.choose hba
  let hδ_spec := Classical.choose_spec hba
  let N0 := Classical.choose hδ_spec.2
  have hδ : 0 < δ := hδ_spec.1
  have hN0 : ∀ n : Nat, N0 ≤ n → δ ≤ Q.qabs (a.seq n) := Classical.choose_spec hδ_spec.2
  refine ⟨N0, fun n hn => ?_⟩
  change Q.qabs (a.seq n * (if n < N0 then 0 else Q.inv (a.seq n)) - 1) < ε
  have hnn : ¬ n < N0 := by omega
  simp only [hnn, ↓reduceIte]
  have han_pos : 0 < Q.qabs (a.seq n) := Q.lt_of_lt_of_le hδ (hN0 n hn)
  have han_ne : a.seq n ≠ 0 := fun hz => Q.lt_irrefl 0 (by rwa [hz, Q.qabs_zero] at han_pos)
  rw [Q.mul_inv_cancel han_ne, Q.sub_self, Q.qabs_zero]
  exact hε

end PreR

def R : Type := Quotient PreR.instSetoid

namespace R

private theorem sound {a b : PreR} (h : PreR.equiv a b) :
    (Quotient.mk' a : R) = Quotient.mk' b :=
  Quotient.sound h

private theorem exact {a b : PreR} (h : (Quotient.mk' a : R) = Quotient.mk' b) :
    PreR.equiv a b :=
  Quotient.exact h

private noncomputable def out (a : R) : PreR :=
  Classical.choose (Quotient.exists_rep a)

private theorem out_eq (a : R) : (Quotient.mk' (out a) : R) = a :=
  Classical.choose_spec (Quotient.exists_rep a)

def ofQ (q : Q) : R := Quotient.mk' (PreR.ofQ q)
def ofInt (z : Int) : R := ofQ (Q.ofInt z)
def ofNat (n : Nat) : R := ofQ (Q.ofNat n)

instance (n : Nat) : OfNat R n := ⟨ofNat n⟩

def add : R → R → R :=
  Quotient.lift₂ (fun a b => Quotient.mk' (PreR.add a b))
    (fun _ _ _ _ ha hb => sound (PreR.add_resp ha hb))

def neg : R → R :=
  Quotient.lift (fun a => Quotient.mk' (PreR.neg a))
    (fun _ _ ha => sound (PreR.neg_resp ha))

def sub (a b : R) : R := add a (neg b)

def mul : R → R → R :=
  Quotient.lift₂ (fun a b => Quotient.mk' (PreR.mul a b))
    (fun _ _ _ _ ha hb => sound (PreR.mul_resp ha hb))

noncomputable def inv (a : R) : R :=
  @dite R (a = 0) (Classical.propDecidable _)
    (fun _ => 0)
    (fun h => Quotient.mk' (PreR.mkInv (out a) (fun hz => h (by
      have h1 : (Quotient.mk' (out a) : R) = (0 : R) := sound hz
      rwa [out_eq] at h1))))

noncomputable def div (a b : R) : R := mul a (inv b)

instance : Add R := ⟨add⟩
instance : Neg R := ⟨neg⟩
instance : Sub R := ⟨sub⟩
instance : Mul R := ⟨mul⟩
noncomputable instance : Div R := ⟨div⟩

def Pos : R → Prop :=
  Quotient.lift PreR.Pos (fun _ _ hab => PreR.pos_resp hab)

def lt (a b : R) : Prop := Pos (b - a)
def le (a b : R) : Prop := lt a b ∨ a = b

instance : LT R := ⟨lt⟩
instance : LE R := ⟨le⟩

-- Ring axioms for R
private theorem equiv_of_pointwise {a b : PreR} (h : ∀ n, a.seq n = b.seq n) : PreR.equiv a b := by
  intro ε hε; exact ⟨0, fun n _ => by rw [h n, Q.sub_self, Q.qabs_zero]; exact hε⟩

theorem add_assoc (a b c : R) : a + b + c = a + (b + c) := by
  induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
  exact sound (equiv_of_pointwise fun n => Q.add_assoc _ _ _)

theorem add_comm (a b : R) : a + b = b + a := by
  induction a using Quotient.ind; induction b using Quotient.ind
  exact sound (equiv_of_pointwise fun n => Q.add_comm _ _)

theorem zero_add (a : R) : 0 + a = a := by
  induction a using Quotient.ind
  exact sound (equiv_of_pointwise fun n => Q.zero_add _)

theorem add_zero (a : R) : a + 0 = a := by
  rw [add_comm, zero_add]

theorem add_neg_cancel (a : R) : a + -a = 0 := by
  induction a using Quotient.ind
  exact sound (equiv_of_pointwise fun n => Q.add_neg_cancel _)

theorem neg_add_cancel (a : R) : -a + a = 0 := by
  rw [add_comm, add_neg_cancel]

theorem sub_eq_add_neg (a b : R) : a - b = a + -b := rfl
theorem sub_self (a : R) : a - a = 0 := add_neg_cancel a

theorem mul_assoc (a b c : R) : a * b * c = a * (b * c) := by
  induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
  exact sound (equiv_of_pointwise fun n => Q.mul_assoc _ _ _)

theorem mul_comm (a b : R) : a * b = b * a := by
  induction a using Quotient.ind; induction b using Quotient.ind
  exact sound (equiv_of_pointwise fun n => Q.mul_comm _ _)

theorem one_mul (a : R) : 1 * a = a := by
  induction a using Quotient.ind
  exact sound (equiv_of_pointwise fun n => Q.one_mul _)

theorem mul_one (a : R) : a * 1 = a := by
  rw [mul_comm, one_mul]

theorem left_distrib (a b c : R) : a * (b + c) = a * b + a * c := by
  induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
  exact sound (equiv_of_pointwise fun n => Q.left_distrib _ _ _)

theorem right_distrib (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem zero_mul (a : R) : 0 * a = 0 := by
  induction a using Quotient.ind
  exact sound (equiv_of_pointwise fun n => Q.zero_mul _)

theorem mul_zero (a : R) : a * 0 = 0 := by
  rw [mul_comm, zero_mul]

theorem neg_neg (a : R) : -(-a) = a := by
  induction a using Quotient.ind
  exact sound (equiv_of_pointwise fun n => Q.neg_neg _)

theorem neg_add (a b : R) : -(a + b) = -a + -b := by
  induction a using Quotient.ind; induction b using Quotient.ind
  exact sound (equiv_of_pointwise fun n => Q.neg_add _ _)

theorem neg_sub (a b : R) : -(a - b) = b - a := by
  rw [sub_eq_add_neg, neg_add, neg_neg, add_comm, ← sub_eq_add_neg]

theorem neg_mul (a b : R) : -a * b = -(a * b) := by
  induction a using Quotient.ind; induction b using Quotient.ind
  exact sound (equiv_of_pointwise fun n => Q.neg_mul _ _)

theorem mul_neg (a b : R) : a * -b = -(a * b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem neg_zero : -(0 : R) = 0 := by
  exact sound (equiv_of_pointwise fun _ => Q.neg_zero)

theorem zero_ne_one : (0 : R) ≠ 1 := by
  intro h
  have heq := exact h
  obtain ⟨N, hN⟩ := heq 1 Q.zero_lt_one
  have h1 := hN N (Nat.le_refl N)
  change Q.qabs (0 - 1) < 1 at h1
  rw [Q.sub_eq_add_neg, Q.zero_add, Q.qabs_neg, Q.qabs_of_nonneg (Q.le_of_lt Q.zero_lt_one)] at h1
  exact Q.lt_irrefl 1 h1

theorem mul_inv_cancel {a : R} (ha : a ≠ 0) : a * inv a = 1 := by
  unfold inv
  simp only [ha, ↓reduceDIte]
  have hout : (Quotient.mk' (out a) : R) = a := out_eq a
  have hneq : ¬ PreR.equiv (out a) (PreR.ofQ 0) := fun hz => ha (by
    have h1 : (Quotient.mk' (out a) : R) = (0 : R) := sound hz
    rwa [out_eq] at h1)
  have h1 : R.mul (Quotient.mk' (out a)) (Quotient.mk' (PreR.mkInv (out a) hneq)) = (1 : R) :=
    sound (PreR.mul_mkInv (out a) hneq)
  change R.mul a (Quotient.mk' (PreR.mkInv (out a) hneq)) = 1
  rwa [hout] at h1

theorem inv_mul_cancel {a : R} (ha : a ≠ 0) : inv a * a = 1 := by
  rw [mul_comm, mul_inv_cancel ha]

-- Positive cone axioms for R
theorem pos_irrefl : ¬ Pos 0 := by
  rintro ⟨δ, hδ, N, hN⟩
  exact Q.lt_irrefl 0 (Q.lt_of_lt_of_le hδ (hN N (Nat.le_refl N)))

theorem pos_add {a b : R} (ha : Pos a) (hb : Pos b) : Pos (a + b) := by
  induction a using Quotient.ind with | _ pa =>
  induction b using Quotient.ind with | _ pb =>
  obtain ⟨δ1, hδ1, N1, hN1⟩ := ha
  obtain ⟨δ2, hδ2, N2, hN2⟩ := hb
  refine ⟨δ1 + δ2, ?_, max N1 N2, fun n hn => ?_⟩
  · have := Q.add_lt_add hδ1 hδ2; rwa [Q.zero_add] at this
  · exact Q.add_le_add (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn))
      (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn))

theorem pos_mul {a b : R} (ha : Pos a) (hb : Pos b) : Pos (a * b) := by
  induction a using Quotient.ind with | _ pa =>
  induction b using Quotient.ind with | _ pb =>
  obtain ⟨δ1, hδ1, N1, hN1⟩ := ha
  obtain ⟨δ2, hδ2, N2, hN2⟩ := hb
  refine ⟨δ1 * δ2, Q.mul_pos hδ1 hδ2, max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  exact Q.le_trans (Q.mul_le_mul_of_nonneg_right h1 (Q.le_of_lt hδ2))
    (Q.mul_le_mul_of_nonneg_left h2 (Q.le_of_lt (Q.lt_of_lt_of_le hδ1 h1)))

theorem pos_trichotomy (a : R) : a = 0 ∨ Pos a ∨ Pos (-a) := by
  induction a using Quotient.ind with | _ pa =>
  rcases PreR.trichotomy pa with hz | hp | hn
  · exact Or.inl (sound hz)
  · exact Or.inr (Or.inl hp)
  · exact Or.inr (Or.inr hn)

-- Ordered field theorems derived cleanly from the positive cone
theorem lt_irrefl (a : R) : ¬ a < a := by
  change ¬ Pos (a - a)
  rw [sub_self]; exact pos_irrefl

theorem lt_trans {a b c : R} (h1 : a < b) (h2 : b < c) : a < c := by
  change Pos (b - a) at h1
  change Pos (c - b) at h2
  change Pos (c - a)
  have heq : c - a = (c - b) + (b - a) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
        add_assoc, ← add_assoc (-b) b (-a), neg_add_cancel, zero_add]
  rw [heq]; exact pos_add h2 h1

theorem lt_asymm {a b : R} (h : a < b) : ¬ b < a :=
  fun h2 => lt_irrefl a (lt_trans h h2)

theorem le_refl (a : R) : a ≤ a := Or.inr rfl

theorem le_of_lt {a b : R} (h : a < b) : a ≤ b := Or.inl h

theorem lt_of_lt_of_le {a b c : R} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rcases h2 with h2 | rfl
  · exact lt_trans h1 h2
  · exact h1

theorem lt_of_le_of_lt {a b c : R} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rcases h1 with h1 | rfl
  · exact lt_trans h1 h2
  · exact h2

theorem le_trans {a b c : R} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  rcases h1 with h1 | rfl
  · exact Or.inl (lt_of_lt_of_le h1 h2)
  · exact h2

instance : Trans (· ≤ · : R → R → Prop) (· ≤ ·) (· ≤ ·) := ⟨le_trans⟩
instance : Trans (· ≤ · : R → R → Prop) (· < ·) (· < ·) := ⟨lt_of_le_of_lt⟩
instance : Trans (· < · : R → R → Prop) (· ≤ ·) (· < ·) := ⟨lt_of_lt_of_le⟩
instance : Trans (· < · : R → R → Prop) (· < ·) (· < ·) := ⟨lt_trans⟩

theorem le_antisymm {a b : R} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  rcases h1 with h1 | h1
  · rcases h2 with h2 | h2
    · exact absurd (lt_trans h1 h2) (lt_irrefl a)
    · exact h2.symm
  · exact h1

theorem lt_trichotomy (a b : R) : a < b ∨ a = b ∨ b < a := by
  rcases pos_trichotomy (b - a) with hz | hp | hn
  · right; left
    have h1 : b - a + a = 0 + a := congrArg (· + a) hz
    rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, zero_add] at h1
    exact h1.symm
  · exact Or.inl hp
  · right; right
    change Pos (a - b)
    rwa [← neg_sub b a]

theorem le_total (a b : R) : a ≤ b ∨ b ≤ a := by
  rcases lt_trichotomy a b with h | rfl | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr rfl)
  · exact Or.inr (Or.inl h)

theorem not_le {a b : R} : ¬ a ≤ b ↔ b < a := by
  constructor
  · intro h
    rcases lt_trichotomy a b with hlt | heq | hgt
    · exact absurd (Or.inl hlt) h
    · exact absurd (Or.inr heq) h
    · exact hgt
  · intro h hle
    exact lt_irrefl b (lt_of_lt_of_le h hle)

theorem not_lt {a b : R} : ¬ a < b ↔ b ≤ a := by
  constructor
  · intro h
    rcases lt_trichotomy a b with hlt | heq | hgt
    · exact absurd hlt h
    · exact Or.inr heq.symm
    · exact Or.inl hgt
  · intro h hlt
    exact lt_irrefl a (lt_of_lt_of_le hlt h)

theorem zero_lt_iff_pos {a : R} : 0 < a ↔ Pos a := by
  change Pos (a - 0) ↔ Pos a
  rw [sub_eq_add_neg, neg_zero, add_zero]

theorem add_lt_add_right {a b : R} (h : a < b) (c : R) : a + c < b + c := by
  change Pos (b - a) at h
  change Pos ((b + c) - (a + c))
  have heq : (b + c) - (a + c) = b - a := by
    rw [sub_eq_add_neg, neg_add, add_assoc, ← add_assoc c (-a) (-c), add_comm c (-a),
        add_assoc (-a) c (-c), add_neg_cancel, add_zero, ← sub_eq_add_neg]
  rwa [heq]

theorem add_lt_add_left {a b : R} (h : a < b) (c : R) : c + a < c + b := by
  rw [add_comm c a, add_comm c b]; exact add_lt_add_right h c

theorem add_le_add_right {a b : R} (h : a ≤ b) (c : R) : a + c ≤ b + c := by
  rcases h with h | rfl
  · exact Or.inl (add_lt_add_right h c)
  · exact Or.inr rfl

theorem add_le_add_left {a b : R} (h : a ≤ b) (c : R) : c + a ≤ c + b := by
  rw [add_comm c a, add_comm c b]; exact add_le_add_right h c

theorem add_le_add {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem add_lt_add {a b c d : R} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  lt_trans (add_lt_add_right h1 c) (add_lt_add_left h2 b)

theorem neg_lt_neg {a b : R} (h : a < b) : -b < -a := by
  change Pos (b - a) at h
  change Pos (-a - -b)
  have heq : -a - -b = b - a := by
    rw [sub_eq_add_neg, neg_neg, add_comm, ← sub_eq_add_neg]
  rwa [heq]

theorem neg_le_neg {a b : R} (h : a ≤ b) : -b ≤ -a := by
  rcases h with h | rfl
  · exact Or.inl (neg_lt_neg h)
  · exact Or.inr rfl

theorem mul_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  zero_lt_iff_pos.mpr (pos_mul (zero_lt_iff_pos.mp ha) (zero_lt_iff_pos.mp hb))

theorem mul_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  rcases ha with ha | rfl
  · rcases hb with hb | rfl
    · exact Or.inl (mul_pos ha hb)
    · rw [mul_zero]; exact Or.inr rfl
  · rw [zero_mul]; exact Or.inr rfl

theorem mul_lt_mul_of_pos_left {a b c : R} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  change Pos (b - a) at h
  change Pos (c * b - c * a)
  have heq : c * b - c * a = c * (b - a) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, left_distrib, mul_neg]
  rw [heq]
  exact pos_mul (zero_lt_iff_pos.mp hc) h

theorem mul_lt_mul_of_pos_right {a b c : R} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_lt_mul_of_pos_left h hc

theorem mul_le_mul_of_nonneg_left {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  rcases h with h | rfl
  · rcases hc with hc | rfl
    · exact Or.inl (mul_lt_mul_of_pos_left h hc)
    · rw [zero_mul, zero_mul]; exact Or.inr rfl
  · exact Or.inr rfl

theorem mul_le_mul_of_nonneg_right {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_le_mul_of_nonneg_left h hc

theorem zero_lt_one : (0 : R) < 1 := by
  apply zero_lt_iff_pos.mpr
  exact ⟨1, Q.zero_lt_one, 0, fun _ _ => Q.le_refl 1⟩

theorem inv_pos {a : R} (ha : 0 < a) : 0 < inv a := by
  by_cases hpos : 0 < inv a
  · exact hpos
  · have hle : inv a ≤ 0 := not_lt.mp hpos
    have hne : a ≠ 0 := fun h => lt_irrefl 0 (h ▸ ha)
    have h1 : a * inv a ≤ a * 0 := mul_le_mul_of_nonneg_left hle (le_of_lt ha)
    rw [mul_inv_cancel hne, mul_zero] at h1
    exact absurd (lt_of_lt_of_le zero_lt_one h1) (lt_irrefl 0)

theorem inv_le_inv_of_le {a b : R} (ha : 0 < a) (hab : a ≤ b) : inv b ≤ inv a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hna : a ≠ 0 := fun h => lt_irrefl 0 (h ▸ ha)
  have hnb : b ≠ 0 := fun h => lt_irrefl 0 (h ▸ hb)
  have h1 : inv a * a ≤ inv a * b := mul_le_mul_of_nonneg_left hab (le_of_lt (inv_pos ha))
  rw [inv_mul_cancel hna] at h1
  have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (inv_pos hb))
  rw [one_mul, mul_assoc, mul_inv_cancel hnb, mul_one] at h2
  exact h2

-- Rational embedding properties
theorem ofQ_add (p q : Q) : ofQ (p + q) = ofQ p + ofQ q :=
  sound (equiv_of_pointwise fun _ => rfl)

theorem ofQ_neg (p : Q) : ofQ (-p) = -ofQ p :=
  sound (equiv_of_pointwise fun _ => rfl)

theorem ofQ_sub (p q : Q) : ofQ (p - q) = ofQ p - ofQ q := by
  rw [Q.sub_eq_add_neg, ofQ_add, ofQ_neg, sub_eq_add_neg]

theorem ofQ_mul (p q : Q) : ofQ (p * q) = ofQ p * ofQ q :=
  sound (equiv_of_pointwise fun _ => rfl)

theorem ofQ_lt_ofQ {p q : Q} (h : p < q) : ofQ p < ofQ q := by
  change Pos (ofQ q - ofQ p)
  rw [← ofQ_sub]
  exact ⟨q - p, Q.sub_pos.mpr h, 0, fun _ _ => Q.le_refl _⟩

theorem ofQ_le_ofQ {p q : Q} (h : p ≤ q) : ofQ p ≤ ofQ q := by
  by_cases heq : p = q
  · rw [heq]; exact le_refl _
  · exact Or.inl (ofQ_lt_ofQ (Q.lt_iff_le_not_le.mpr ⟨h, fun h2 => heq (Q.le_antisymm h h2)⟩))

theorem ofNat_lt_ofNat {m n : Nat} (h : m < n) : ofNat m < ofNat n :=
  ofQ_lt_ofQ (Q.ofNat_lt_ofNat h)

theorem ofNat_le_ofNat {m n : Nat} (h : m ≤ n) : ofNat m ≤ ofNat n :=
  ofQ_le_ofQ (Q.ofNat_le_ofNat h)

theorem half_add_half : ofQ Q.half + ofQ Q.half = 1 := by
  rw [← ofQ_add, Q.half_add_half]; rfl

theorem mul_half_add_mul_half (a : R) : a * ofQ Q.half + a * ofQ Q.half = a := by
  rw [← left_distrib, half_add_half, mul_one]

theorem ofQ_half_pos : (0 : R) < ofQ Q.half := ofQ_lt_ofQ Q.half_pos

-- Absolute value on R
noncomputable def rabs (a : R) : R :=
  @ite R (0 ≤ a) (Classical.propDecidable _) a (-a)

theorem rabs_of_nonneg {a : R} (h : 0 ≤ a) : rabs a = a := by unfold rabs; simp [h]
theorem rabs_of_neg {a : R} (h : a < 0) : rabs a = -a := by
  have hnl : ¬ 0 ≤ a := not_le.mpr h
  unfold rabs; simp [hnl]

theorem rabs_pos_of_ne_zero {a : R} (ha : a ≠ 0) : 0 < rabs a := by
  rcases lt_trichotomy 0 a with h | h | h
  · rw [rabs_of_nonneg (le_of_lt h)]; exact h
  · exact absurd h.symm ha
  · rw [rabs_of_neg h]
    have := neg_lt_neg h; rwa [neg_zero] at this

-- Archimedean property of R
theorem archimedean (r : R) : ∃ n : Nat, r < ofNat n := by
  induction r using Quotient.ind with
  | _ pr =>
    obtain ⟨B, _, hB⟩ := PreR.bounded pr
    obtain ⟨n, hn⟩ := Q.archimedean (B + 1)
    refine ⟨n, ?_⟩
    change Pos (R.sub (ofNat n) (Quotient.mk' pr : R))
    refine ⟨1, Q.zero_lt_one, 0, fun k _ => ?_⟩
    change 1 ≤ Q.ofNat n + -(pr.seq k)
    have h1 : pr.seq k ≤ B := Q.le_trans (Q.le_qabs_self _) (hB k)
    have h2 : B + 1 ≤ Q.ofNat n := Q.le_of_lt hn
    have h3 : pr.seq k + 1 ≤ Q.ofNat n := Q.le_trans (Q.add_le_add_right h1 1) h2
    have h4 := Q.add_le_add_right h3 (-(pr.seq k))
    rwa [Q.add_comm (pr.seq k) 1, Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at h4

theorem archimedean_inv {ε : R} (hε : 0 < ε) : ∃ n : Nat, inv (ofNat (n + 1)) < ε := by
  obtain ⟨n, hn⟩ := archimedean (inv ε)
  refine ⟨n, ?_⟩
  have h1 : inv ε < ofNat (n + 1) := lt_trans hn (ofNat_lt_ofNat (by omega))
  have hpos : 0 < ofNat (n + 1) := ofNat_lt_ofNat (Nat.zero_lt_succ n)
  have hinv_pos : 0 < inv (ofNat (n + 1)) := inv_pos hpos
  have h2 := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h1 hinv_pos) hε
  have hne1 : ofNat (n + 1) ≠ 0 := fun h => lt_irrefl 0 (h ▸ hpos)
  have hne2 : ε ≠ 0 := fun h => lt_irrefl 0 (h ▸ hε)
  rw [mul_assoc, inv_mul_cancel hne2, mul_one, inv_mul_cancel hne1, one_mul] at h2
  exact h2

-- Bisection limit construction in R
private theorem monotone_le {f : Nat → Q} (h : ∀ n, f n ≤ f (n + 1)) :
    ∀ {m n : Nat}, m ≤ n → f m ≤ f n := by
  intro m n hmn
  induction n with
  | zero =>
    have hm0 : m = 0 := by omega
    rw [hm0]; exact Q.le_refl _
  | succ k ih =>
    by_cases hmk : m ≤ k
    · exact Q.le_trans (ih hmk) (h k)
    · have hmeq : m = k + 1 := by omega
      rw [hmeq]; exact Q.le_refl _

private theorem antitone_le {f : Nat → Q} (h : ∀ n, f (n + 1) ≤ f n) :
    ∀ {m n : Nat}, m ≤ n → f n ≤ f m := by
  intro m n hmn
  induction n with
  | zero =>
    have hm0 : m = 0 := by omega
    rw [hm0]; exact Q.le_refl _
  | succ k ih =>
    by_cases hmk : m ≤ k
    · exact Q.le_trans (h k) (ih hmk)
    · have hmeq : m = k + 1 := by omega
      rw [hmeq]; exact Q.le_refl _

theorem bisection_width (a b : Nat → Q)
    (hwidth : ∀ n, b (n + 1) - a (n + 1) = (b n - a n) * Q.half) :
    ∀ n, b n - a n = (b 0 - a 0) * Q.halfPow n
  | 0 => by rw [Q.halfPow, Q.mul_one]
  | n + 1 => by
    rw [hwidth n, bisection_width a b hwidth n, Q.halfPow, Q.mul_assoc]

theorem isCauchy_of_bisection (a b : Nat → Q)
    (hmono_a : ∀ n, a n ≤ a (n + 1))
    (hmono_b : ∀ n, b (n + 1) ≤ b n)
    (hle : ∀ n, a n ≤ b n)
    (hwidth : ∀ n, b (n + 1) - a (n + 1) = (b n - a n) * Q.half) :
    IsCauchy a := by
  intro ε hε
  have hw0 : 0 ≤ b 0 - a 0 := Q.sub_nonneg.mpr (hle 0)
  have hMpos : 0 < (b 0 - a 0) + 1 := by
    have h1 : 1 ≤ (b 0 - a 0) + 1 := by
      have := Q.add_le_add_right hw0 1; rwa [Q.zero_add] at this
    exact Q.lt_of_lt_of_le Q.zero_lt_one h1
  have hε' : 0 < ε * Q.inv ((b 0 - a 0) + 1) := Q.mul_pos hε (Q.inv_pos hMpos)
  obtain ⟨N, hN⟩ := Q.archimedean_inv hε'
  refine ⟨N, fun m n hm hn => ?_⟩
  have hbound : ∀ {i j : Nat}, N ≤ i → i ≤ j → Q.qabs (a j - a i) < ε := by
    intro i j hi hij
    have h1 : 0 ≤ a j - a i := Q.sub_nonneg.mpr (monotone_le hmono_a hij)
    rw [Q.qabs_of_nonneg h1]
    have h2 : a j ≤ b N := Q.le_trans (hle j) (antitone_le hmono_b (Nat.le_trans hi hij))
    have h3 : a N ≤ a i := monotone_le hmono_a hi
    have h4 : a j - a i ≤ b N - a N := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg]
      exact Q.add_le_add h2 (Q.neg_le_neg h3)
    rw [bisection_width a b hwidth N] at h4
    have hM_le : b 0 - a 0 ≤ (b 0 - a 0) + 1 := by
      have := Q.add_le_add_left (Q.le_of_lt Q.zero_lt_one) (b 0 - a 0)
      rwa [Q.add_zero] at this
    have hMne : (b 0 - a 0) + 1 ≠ 0 := fun h => Q.lt_irrefl 0 (h ▸ hMpos)
    calc
      a j - a i ≤ (b 0 - a 0) * Q.halfPow N := h4
      _ ≤ ((b 0 - a 0) + 1) * Q.halfPow N :=
        Q.mul_le_mul_of_nonneg_right hM_le (Q.le_of_lt (Q.halfPow_pos N))
      _ ≤ ((b 0 - a 0) + 1) * Q.inv (Q.ofNat (N + 1)) :=
        Q.mul_le_mul_of_nonneg_left (Q.halfPow_le_inv_succ N) (Q.le_of_lt hMpos)
      _ < ((b 0 - a 0) + 1) * (ε * Q.inv ((b 0 - a 0) + 1)) :=
        Q.mul_lt_mul_of_pos_left hN hMpos
      _ = ε * (((b 0 - a 0) + 1) * Q.inv ((b 0 - a 0) + 1)) := by
        rw [Q.mul_comm ((b 0 - a 0) + 1), Q.mul_assoc, Q.mul_comm (Q.inv _) _]
      _ = ε * 1 := by rw [Q.mul_inv_cancel hMne]
      _ = ε := Q.mul_one ε
  by_cases hmn : m ≤ n
  · rw [Q.qabs_sub_comm]; exact hbound hm hmn
  · exact hbound hn (by omega)

def ofBisection (a b : Nat → Q)
    (hmono_a : ∀ n, a n ≤ a (n + 1))
    (hmono_b : ∀ n, b (n + 1) ≤ b n)
    (hle : ∀ n, a n ≤ b n)
    (hwidth : ∀ n, b (n + 1) - a (n + 1) = (b n - a n) * Q.half) : R :=
  Quotient.mk' ⟨a, isCauchy_of_bisection a b hmono_a hmono_b hle hwidth⟩

theorem ofBisection_bounds (a b : Nat → Q)
    (hmono_a : ∀ n, a n ≤ a (n + 1))
    (hmono_b : ∀ n, b (n + 1) ≤ b n)
    (hle : ∀ n, a n ≤ b n)
    (hwidth : ∀ n, b (n + 1) - a (n + 1) = (b n - a n) * Q.half) :
    ∀ n : Nat,
      ofQ (a n) ≤ ofBisection a b hmono_a hmono_b hle hwidth ∧
      ofBisection a b hmono_a hmono_b hle hwidth ≤ ofQ (b n) := by
  intro n
  constructor
  · apply not_lt.mp
    rintro ⟨δ, hδ, N, hN⟩
    have h1 : δ ≤ a n + -(a (max n N)) := hN (max n N) (Nat.le_max_right n N)
    have h2 : a n ≤ a (max n N) := monotone_le hmono_a (Nat.le_max_left n N)
    have h3 : a n + -(a (max n N)) ≤ 0 := by
      have := Q.add_le_add_right h2 (-(a (max n N)))
      rwa [Q.add_neg_cancel] at this
    exact Q.lt_irrefl 0 (Q.lt_of_lt_of_le hδ (Q.le_trans h1 h3))
  · apply not_lt.mp
    rintro ⟨δ, hδ, N, hN⟩
    have h1 : δ ≤ a (max n N) + -(b n) := hN (max n N) (Nat.le_max_right n N)
    have h2 : a (max n N) ≤ b n :=
      Q.le_trans (hle (max n N)) (antitone_le hmono_b (Nat.le_max_left n N))
    have h3 : a (max n N) + -(b n) ≤ 0 := by
      have := Q.add_le_add_right h2 (-(b n))
      rwa [Q.add_neg_cancel] at this
    exact Q.lt_irrefl 0 (Q.lt_of_lt_of_le hδ (Q.le_trans h1 h3))

end R


namespace R

theorem add_left_comm (a b c : R) : a + (b + c) = b + (a + c) := by
  rw [← add_assoc, add_comm a b, add_assoc]

theorem mul_left_comm (a b c : R) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]

theorem add_neg_cancel_left (a b : R) : a + (-a + b) = b := by
  rw [← add_assoc, add_neg_cancel, zero_add]

theorem neg_add_cancel_left (a b : R) : -a + (a + b) = b := by
  rw [← add_assoc, neg_add_cancel, zero_add]

theorem sub_eq_iff_eq_add {a b c : R} : a - b = c ↔ a = c + b := by
  constructor
  · intro h; rw [← h, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
  · intro h; rw [h, sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]

theorem eq_sub_iff_add_eq {a b c : R} : a = b - c ↔ a + c = b := by
  rw [eq_comm, sub_eq_iff_eq_add, eq_comm]

theorem sub_pos {a b : R} : 0 < b - a ↔ a < b := by
  constructor
  · intro h
    have h1 := add_lt_add_right h a
    rwa [zero_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at h1
  · intro h
    have h1 := add_lt_add_right h (-a)
    rwa [add_neg_cancel, ← sub_eq_add_neg] at h1

theorem sub_nonneg {a b : R} : 0 ≤ b - a ↔ a ≤ b := by
  constructor
  · intro h
    have h1 := add_le_add_right h a
    rwa [zero_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at h1
  · intro h
    have h1 := add_le_add_right h (-a)
    rwa [add_neg_cancel, ← sub_eq_add_neg] at h1

theorem div_eq_mul_inv (a b : R) : a / b = a * inv b := rfl

def rpow (a : R) : Nat → R
  | 0 => 1
  | n + 1 => rpow a n * a

instance : HPow R Nat R := ⟨rpow⟩

theorem pow_zero (a : R) : a ^ 0 = 1 := rfl
theorem pow_succ (a : R) (n : Nat) : a ^ (n + 1) = a ^ n * a := rfl

theorem ofQ_pow (q : Q) (n : Nat) : ofQ (q ^ n) = (ofQ q) ^ n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [Q.pow_succ, pow_succ, ofQ_mul, ih]

theorem ofNat_add (m n : Nat) : ofNat (m + n) = ofNat m + ofNat n := by
  simp only [ofNat, Q.ofNat_add, ofQ_add]

theorem ofNat_mul (m n : Nat) : ofNat (m * n) = ofNat m * ofNat n := by
  simp only [ofNat, Q.ofNat_mul, ofQ_mul]

instance : Std.Associative (α := R) (· + ·) := ⟨add_assoc⟩
instance : Std.Commutative (α := R) (· + ·) := ⟨add_comm⟩
instance : Std.Associative (α := R) (· * ·) := ⟨mul_assoc⟩
instance : Std.Commutative (α := R) (· * ·) := ⟨mul_comm⟩

theorem rabs_nonneg (a : R) : 0 ≤ rabs a := by
  rcases le_total 0 a with h | h
  · rw [rabs_of_nonneg h]; exact h
  · rcases h with hlt | heq
    · rw [rabs_of_neg hlt]; exact le_of_lt (by have := neg_lt_neg hlt; rwa [neg_zero] at this)
    · rw [heq, rabs_of_nonneg (le_refl 0)]; exact le_refl 0

theorem rabs_zero : rabs 0 = 0 := rabs_of_nonneg (le_refl 0)

theorem rabs_neg (a : R) : rabs (-a) = rabs a := by
  rcases lt_trichotomy 0 a with h | h | h
  · have h1 : -a < 0 := by have := neg_lt_neg h; rwa [neg_zero] at this
    rw [rabs_of_nonneg (le_of_lt h), rabs_of_neg h1, neg_neg]
  · rw [← h, neg_zero]
  · have h1 : 0 ≤ -a := le_of_lt (by have := neg_lt_neg h; rwa [neg_zero] at this)
    rw [rabs_of_neg h, rabs_of_nonneg h1]

theorem le_rabs_self (a : R) : a ≤ rabs a := by
  rcases le_total 0 a with h | h
  · rw [rabs_of_nonneg h]; exact le_refl a
  · exact le_trans h (rabs_nonneg a)

theorem neg_le_rabs_self (a : R) : -a ≤ rabs a := by
  rw [← rabs_neg]; exact le_rabs_self (-a)

theorem rabs_le {a b : R} : rabs a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  constructor
  · intro h
    constructor
    · have := neg_le_neg (le_trans (neg_le_rabs_self a) h)
      rwa [neg_neg] at this
    · exact le_trans (le_rabs_self a) h
  · rintro ⟨h1, h2⟩
    rcases le_total 0 a with h | h
    · rw [rabs_of_nonneg h]; exact h2
    · rcases h with hlt | heq
      · rw [rabs_of_neg hlt]
        have := neg_le_neg h1; rwa [neg_neg] at this
      · rw [heq, rabs_zero]; rw [heq] at h2; exact h2

theorem rabs_lt {a b : R} : rabs a < b ↔ -b < a ∧ a < b := by
  constructor
  · intro h
    constructor
    · have := neg_lt_neg (lt_of_le_of_lt (neg_le_rabs_self a) h)
      rwa [neg_neg] at this
    · exact lt_of_le_of_lt (le_rabs_self a) h
  · rintro ⟨h1, h2⟩
    rcases le_total 0 a with h | h
    · rw [rabs_of_nonneg h]; exact h2
    · rcases h with hlt | heq
      · rw [rabs_of_neg hlt]
        have := neg_lt_neg h1; rwa [neg_neg] at this
      · rw [heq, rabs_zero]; rw [heq] at h2; exact h2

theorem rabs_add_le (a b : R) : rabs (a + b) ≤ rabs a + rabs b := by
  apply rabs_le.mpr
  constructor
  · rw [neg_add]
    exact add_le_add (by have := neg_le_neg (neg_le_rabs_self a); rwa [neg_neg] at this)
                     (by have := neg_le_neg (neg_le_rabs_self b); rwa [neg_neg] at this)
  · exact add_le_add (le_rabs_self a) (le_rabs_self b)

theorem rabs_sub_comm (a b : R) : rabs (a - b) = rabs (b - a) := by
  rw [← rabs_neg (a - b), neg_sub]

theorem rabs_sub_le (a b c : R) : rabs (a - c) ≤ rabs (a - b) + rabs (b - c) := by
  have h : a - c = (a - b) + (b - c) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
        add_assoc, ← add_assoc (-b) b (-c), neg_add_cancel, zero_add]
  rw [h]
  exact rabs_add_le (a - b) (b - c)

theorem rabs_mul (a b : R) : rabs (a * b) = rabs a * rabs b := by
  rcases lt_trichotomy 0 a with ha | ha | ha <;> rcases lt_trichotomy 0 b with hb | hb | hb
  · rw [rabs_of_nonneg (le_of_lt ha), rabs_of_nonneg (le_of_lt hb),
        rabs_of_nonneg (le_of_lt (mul_pos ha hb))]
  · rw [← hb, mul_zero, rabs_zero, mul_zero]
  · have hbn : 0 < -b := by have := neg_lt_neg hb; rwa [neg_zero] at this
    have hab : a * b < 0 := by
      have := mul_pos ha hbn; rw [mul_neg] at this
      have := neg_lt_neg this; rwa [neg_neg, neg_zero] at this
    rw [rabs_of_nonneg (le_of_lt ha), rabs_of_neg hb, rabs_of_neg hab, mul_neg]
  · rw [← ha, zero_mul, rabs_zero, zero_mul]
  · rw [← ha, zero_mul, rabs_zero, zero_mul]
  · rw [← ha, zero_mul, rabs_zero, zero_mul]
  · have han : 0 < -a := by have := neg_lt_neg ha; rwa [neg_zero] at this
    have hab : a * b < 0 := by
      have := mul_pos han hb; rw [neg_mul] at this
      have := neg_lt_neg this; rwa [neg_neg, neg_zero] at this
    rw [rabs_of_neg ha, rabs_of_nonneg (le_of_lt hb), rabs_of_neg hab, neg_mul]
  · rw [← hb, mul_zero, rabs_zero, mul_zero]
  · have han : 0 < -a := by have := neg_lt_neg ha; rwa [neg_zero] at this
    have hbn : 0 < -b := by have := neg_lt_neg hb; rwa [neg_zero] at this
    have hab : 0 < a * b := by
      have := mul_pos han hbn; rwa [neg_mul, mul_neg, neg_neg] at this
    rw [rabs_of_neg ha, rabs_of_neg hb, rabs_of_nonneg (le_of_lt hab), neg_mul, mul_neg, neg_neg]


end R

/-- `nsa_ring` normalizes polynomial and ring identities on `Q`, `R` (and `*ℝ` when imported). -/
syntax "nsa_ring" : tactic
macro_rules
  | `(tactic| nsa_ring) =>
    `(tactic| (
      try rw [R.sub_eq_iff_eq_add]
      try rw [R.eq_sub_iff_add_eq]
      try rw [Q.sub_eq_iff_eq_add]
      try rw [Q.eq_sub_iff_add_eq]
      try simp only [
        Q.sub_eq_add_neg, Q.neg_add, Q.neg_sub, Q.neg_neg, Q.neg_zero,
        Q.neg_mul, Q.mul_neg, Q.left_distrib, Q.right_distrib,
        Q.zero_add, Q.add_zero, Q.one_mul, Q.mul_one, Q.zero_mul, Q.mul_zero,
        Q.add_neg_cancel, Q.neg_add_cancel, Q.add_neg_cancel_left, Q.neg_add_cancel_left,
        Q.pow_zero, Q.pow_succ, Q.add_assoc, Q.mul_assoc,
        R.sub_eq_add_neg, R.neg_add, R.neg_sub, R.neg_neg, R.neg_zero,
        R.neg_mul, R.mul_neg, R.left_distrib, R.right_distrib,
        R.zero_add, R.add_zero, R.one_mul, R.mul_one, R.zero_mul, R.mul_zero,
        R.add_neg_cancel, R.neg_add_cancel, R.add_neg_cancel_left, R.neg_add_cancel_left,
        R.pow_zero, R.pow_succ, R.ofQ_add, R.ofQ_neg, R.ofQ_sub, R.ofQ_mul, R.ofQ_pow,
        R.ofNat_add, R.ofNat_mul, R.add_assoc, R.mul_assoc
      ]
      try ac_rfl
    ))

/-- `r_order` assists with basic `R` (and `*ℝ` when imported) order & absolute-value monotonicity steps. -/
syntax "r_order" : tactic
macro_rules
  | `(tactic| r_order) =>
    `(tactic| (
      first
      | assumption
      | exact R.le_refl _
      | exact R.zero_lt_one
      | (apply R.add_le_add <;> r_order)
      | (apply R.add_lt_add <;> r_order)
      | (apply R.mul_nonneg <;> r_order)
      | (apply R.mul_pos <;> r_order)
      | exact R.rabs_nonneg _
    ))

/-- `nsa_linarith_step` performs basic linear arithmetic / order monotonicity steps on `R` (and `*ℝ` when imported). -/
syntax "nsa_linarith_step" : tactic
macro_rules
  | `(tactic| nsa_linarith_step) => `(tactic| r_order)

-- ============================================================================
-- Part 8: Real Completeness (Supremum, Monotone Convergence, Nested Intervals)
-- ============================================================================


namespace R

private theorem ofQ_le_iff {p q : Q} : ofQ p ≤ ofQ q ↔ p ≤ q := by
  constructor
  · intro h
    apply Q.not_lt.mp
    intro hlt
    exact lt_irrefl (ofQ p) (lt_of_le_of_lt h (ofQ_lt_ofQ hlt))
  · exact ofQ_le_ofQ

private theorem mid_sub_left_q (l u : Q) : (l + u) * Q.half - l = (u - l) * Q.half := by
  conv => lhs; arg 2; rw [← Q.mul_half_add_mul_half l]
  nsa_ring

private theorem right_sub_mid_q (l u : Q) : u - (l + u) * Q.half = (u - l) * Q.half := by
  conv => lhs; arg 1; rw [← Q.mul_half_add_mul_half u]
  nsa_ring

private theorem mid_ge_left_q {l u : Q} (h : l ≤ u) : l ≤ (l + u) * Q.half := by
  have := Q.sub_nonneg.mp (by rw [mid_sub_left_q]; exact Q.mul_nonneg (Q.sub_nonneg.mpr h) (Q.le_of_lt Q.half_pos))
  exact this

private theorem mid_le_right_q {l u : Q} (h : l ≤ u) : (l + u) * Q.half ≤ u := by
  have := Q.sub_nonneg.mp (by rw [right_sub_mid_q]; exact Q.mul_nonneg (Q.sub_nonneg.mpr h) (Q.le_of_lt Q.half_pos))
  exact this

private noncomputable def lubStep (S : R → Prop) (p : Q × Q) : Q × Q :=
  let m := (p.1 + p.2) * Q.half
  @ite (Q × Q) (∃ x : R, S x ∧ ofQ m ≤ x) (Classical.propDecidable _)
    (m, p.2) (p.1, m)

private noncomputable def lubPair (S : R → Prop) (l₀ u₀ : Q) : Nat → Q × Q
  | 0 => (l₀, u₀)
  | n + 1 => lubStep S (lubPair S l₀ u₀ n)

/-- Least Upper Bound (Supremum) Theorem on Cauchy reals `R`. -/
theorem exists_lub (S : R → Prop) (hne : ∃ x : R, S x) (hbdd : ∃ B : R, ∀ x : R, S x → x ≤ B) :
    ∃ s : R, (∀ x : R, S x → x ≤ s) ∧ (∀ u : R, (∀ x : R, S x → x ≤ u) → s ≤ u) := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨B, hB⟩ := hbdd
  obtain ⟨n₀, hn₀⟩ := archimedean (-x₀)
  obtain ⟨m₀, hm₀⟩ := archimedean B
  let l₀ : Q := -Q.ofNat n₀
  let u₀ : Q := Q.ofNat m₀
  have hl₀ : ofQ l₀ ≤ x₀ := by
    have h1 : -ofNat n₀ < x₀ := by
      have := neg_lt_neg hn₀
      rwa [neg_neg] at this
    exact le_of_lt (by dsimp only [l₀]; rw [ofQ_neg]; exact h1)
  have hu₀ : ∀ x : R, S x → x ≤ ofQ u₀ := fun x hx =>
    le_of_lt (lt_of_le_of_lt (hB x hx) hm₀)
  have hlu₀ : l₀ ≤ u₀ :=
    ofQ_le_iff.mp (le_trans hl₀ (hu₀ x₀ hx₀))
  let a : Nat → Q := fun n => (lubPair S l₀ u₀ n).1
  let b : Nat → Q := fun n => (lubPair S l₀ u₀ n).2
  have hinv : ∀ n : Nat,
      a n ≤ b n ∧ (∃ x : R, S x ∧ ofQ (a n) ≤ x) ∧ (∀ x : R, S x → x ≤ ofQ (b n)) := by
    intro n
    induction n with
    | zero => exact ⟨hlu₀, ⟨x₀, hx₀, hl₀⟩, hu₀⟩
    | succ k ih =>
      rcases ih with ⟨hle, hlower, hupper⟩
      dsimp only [a, b, lubPair, lubStep]
      by_cases hcond : ∃ x : R, S x ∧ ofQ (((lubPair S l₀ u₀ k).1 + (lubPair S l₀ u₀ k).2) * Q.half) ≤ x
      · rw [ite_eq_left hcond]
        exact ⟨mid_le_right_q hle, hcond, hupper⟩
      · rw [ite_eq_right hcond]
        refine ⟨mid_ge_left_q hle, hlower, ?_⟩
        intro x hx
        apply not_lt.mp
        intro hlt
        exact hcond ⟨x, hx, le_of_lt hlt⟩
  have hle : ∀ n, a n ≤ b n := fun n => (hinv n).1
  have hmono_a : ∀ n, a n ≤ a (n + 1) := by
    intro n
    change (lubPair S l₀ u₀ n).1 ≤ (lubStep S (lubPair S l₀ u₀ n)).1
    unfold lubStep; dsimp only
    by_cases hcond : ∃ x : R, S x ∧ ofQ ((a n + b n) * Q.half) ≤ x
    · rw [ite_eq_left hcond]; exact mid_ge_left_q (hle n)
    · rw [ite_eq_right hcond]; exact Q.le_refl _
  have hmono_b : ∀ n, b (n + 1) ≤ b n := by
    intro n
    change (lubStep S (lubPair S l₀ u₀ n)).2 ≤ (lubPair S l₀ u₀ n).2
    unfold lubStep; dsimp only
    by_cases hcond : ∃ x : R, S x ∧ ofQ ((a n + b n) * Q.half) ≤ x
    · rw [ite_eq_left hcond]; exact Q.le_refl _
    · rw [ite_eq_right hcond]; exact mid_le_right_q (hle n)
  have hwidth : ∀ n, b (n + 1) - a (n + 1) = (b n - a n) * Q.half := by
    intro n
    change (lubStep S (lubPair S l₀ u₀ n)).2 - (lubStep S (lubPair S l₀ u₀ n)).1 =
      (b n - a n) * Q.half
    unfold lubStep; dsimp only
    by_cases hcond : ∃ x : R, S x ∧ ofQ ((a n + b n) * Q.half) ≤ x
    · rw [ite_eq_left hcond]; exact right_sub_mid_q (a n) (b n)
    · rw [ite_eq_right hcond]; exact mid_sub_left_q (a n) (b n)
  let s := ofBisection a b hmono_a hmono_b hle hwidth
  have hs_bounds := ofBisection_bounds a b hmono_a hmono_b hle hwidth
  have hwidth_pow : ∀ n, b n - a n = (b 0 - a 0) * Q.halfPow n :=
    bisection_width a b hwidth
  have hsmall : ∀ {ε : R}, 0 < ε → ∃ n : Nat, ofQ (b n - a n) < ε := by
    intro ε hε
    let M : R := ofQ (b 0 - a 0) + 1
    have hba0 : 0 ≤ ofQ (b 0 - a 0) :=
      ofQ_le_ofQ (Q.sub_nonneg.mpr (hle 0))
    have hMpos : 0 < M := lt_of_le_of_lt hba0 (by
      have := add_lt_add_left zero_lt_one (ofQ (b 0 - a 0))
      rwa [add_zero] at this)
    have hMne : M ≠ 0 := fun h => lt_irrefl 0 (h ▸ hMpos)
    have hεM : 0 < ε * inv M := mul_pos hε (inv_pos hMpos)
    obtain ⟨N, hN⟩ := archimedean_inv hεM
    refine ⟨N, ?_⟩
    rw [hwidth_pow N, ofQ_mul]
    have h1 : ofQ (b 0 - a 0) ≤ M := by
      have := add_le_add_left (le_of_lt zero_lt_one) (ofQ (b 0 - a 0))
      rwa [add_zero] at this
    have h2 : ofQ (Q.halfPow N) ≤ inv (ofNat (N + 1)) := by
      have hq := ofQ_le_ofQ (Q.halfPow_le_inv_succ N)
      have hinv_eq : ofQ (Q.inv (Q.ofNat (N + 1))) = inv (ofNat (N + 1)) := by
        have hne_q : Q.ofNat (N + 1) ≠ 0 := fun h => by
          have := Q.ofNat_lt_ofNat (Nat.zero_lt_succ N)
          rw [h] at this; exact Q.lt_irrefl 0 this
        have hne_r : ofNat (N + 1) ≠ 0 := fun h => by
          have := ofNat_lt_ofNat (Nat.zero_lt_succ N)
          rw [h] at this; exact lt_irrefl 0 this
        have hprod : ofNat (N + 1) * ofQ (Q.inv (Q.ofNat (N + 1))) = 1 := by
          change ofQ (Q.ofNat (N + 1)) * ofQ (Q.inv (Q.ofNat (N + 1))) = ofQ 1
          rw [← ofQ_mul, Q.mul_inv_cancel hne_q]
        have := congrArg (fun t => inv (ofNat (N + 1)) * t) hprod
        rwa [← mul_assoc, inv_mul_cancel hne_r, one_mul, mul_one] at this
      rwa [hinv_eq] at hq
    calc ofQ (b 0 - a 0) * ofQ (Q.halfPow N)
        ≤ M * ofQ (Q.halfPow N) := mul_le_mul_of_nonneg_right h1 (le_of_lt (ofQ_lt_ofQ (Q.halfPow_pos N)))
      _ ≤ M * inv (ofNat (N + 1)) := mul_le_mul_of_nonneg_left h2 (le_of_lt hMpos)
      _ < M * (ε * inv M) := mul_lt_mul_of_pos_left hN hMpos
      _ = ε := by
          rw [mul_comm M (ε * inv M), mul_assoc, mul_comm (inv M) M, mul_inv_cancel hMne, mul_one]
  refine ⟨s, ?_, ?_⟩
  · intro x hx
    apply not_lt.mp
    intro hlt
    obtain ⟨n, hn⟩ := hsmall (sub_pos.mpr hlt)
    have hxb : x ≤ ofQ (b n) := (hinv n).2.2 x hx
    have has : ofQ (a n) ≤ s := (hs_bounds n).1
    have hdiff : x - s ≤ ofQ (b n - a n) := by
      rw [ofQ_sub]
      exact add_le_add hxb (neg_le_neg has)
    exact lt_irrefl (x - s) (lt_of_le_of_lt hdiff hn)
  · intro u hu
    apply not_lt.mp
    intro hlt
    obtain ⟨n, hn⟩ := hsmall (sub_pos.mpr hlt)
    obtain ⟨x, hx, hax⟩ := (hinv n).2.1
    have hxu : x ≤ u := hu x hx
    have hsb : s ≤ ofQ (b n) := (hs_bounds n).2
    have hdiff : s - u ≤ ofQ (b n - a n) := by
      rw [ofQ_sub]
      exact add_le_add hsb (neg_le_neg (le_trans hax hxu))
    exact lt_irrefl (s - u) (lt_of_le_of_lt hdiff hn)

/-- Classical epsilon-N sequence limit on `R`. -/
def SeqLim (s : Nat → R) (L : R) : Prop :=
  ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → rabs (s n - L) < ε

/-- Monotone non-decreasing bounded-above sequence in `R` converges to its supremum. -/
theorem monotone_bounded_converges (s : Nat → R)
    (hmono : ∀ n : Nat, s n ≤ s (n + 1))
    (hbdd : ∃ B : R, ∀ n : Nat, s n ≤ B) :
    ∃ L : R, SeqLim s L := by
  have hle_of_le : ∀ {m n : Nat}, m ≤ n → s m ≤ s n := by
    intro m n hmn
    induction n with
    | zero =>
      have : m = 0 := by omega
      rw [this]; exact le_refl _
    | succ k ih =>
      rcases Nat.eq_or_lt_of_le hmn with heq | hlt
      · rw [heq]; exact le_refl _
      · exact le_trans (ih (by omega)) (hmono k)
  let S : R → Prop := fun r => ∃ n : Nat, s n = r
  have hne : ∃ r : R, S r := ⟨s 0, ⟨0, rfl⟩⟩
  have hbdd' : ∃ B : R, ∀ r : R, S r → r ≤ B := by
    obtain ⟨B, hB⟩ := hbdd
    exact ⟨B, fun r ⟨n, hn⟩ => hn ▸ hB n⟩
  obtain ⟨L, hLub1, hLub2⟩ := exists_lub S hne hbdd'
  refine ⟨L, fun ε hε => ?_⟩
  have hlt : L - ε < L := by
    have := add_lt_add_left (neg_lt_neg hε |> fun h => by rwa [neg_zero] at h) L
    rwa [add_zero, ← sub_eq_add_neg] at this
  have hnot : ¬ ∀ r : R, S r → r ≤ L - ε := fun h =>
    lt_irrefl L (lt_of_le_of_lt (hLub2 (L - ε) h) hlt)
  have hex : ∃ N : Nat, L - ε < s N := by
    apply Classical.byContradiction
    intro hno
    apply hnot
    intro r ⟨n, hn⟩
    apply not_lt.mp
    intro hlt'
    exact hno ⟨n, hn ▸ hlt'⟩
  obtain ⟨N, hN⟩ := hex
  refine ⟨N, fun n hn => ?_⟩
  apply rabs_lt.mpr
  have hsn_le : s n ≤ L := hLub1 (s n) ⟨n, rfl⟩
  have hsn_ge : L - ε < s n := lt_of_lt_of_le hN (hle_of_le hn)
  constructor
  · have h1 := add_lt_add_right hsn_ge (-L)
    rwa [sub_eq_add_neg, add_assoc, add_comm (-ε) (-L), ← add_assoc,
         add_neg_cancel, zero_add, ← sub_eq_add_neg] at h1
  · have h1 := add_le_add_right hsn_le (-L)
    rw [add_neg_cancel, ← sub_eq_add_neg] at h1
    exact lt_of_le_of_lt h1 hε

/-- Nested Intervals Theorem on `R`. -/
theorem nested_intervals (a b : Nat → R)
    (hmono_a : ∀ n, a n ≤ a (n + 1))
    (hmono_b : ∀ n, b (n + 1) ≤ b n)
    (hle : ∀ n, a n ≤ b n) :
    ∃ c : R, ∀ n : Nat, a n ≤ c ∧ c ≤ b n := by
  have ha_le : ∀ {m n : Nat}, m ≤ n → a m ≤ a n := by
    intro m n hmn
    induction n with
    | zero => have hm0 : m = 0 := (by omega); rw [hm0]; exact le_refl _
    | succ k ih =>
      rcases Nat.eq_or_lt_of_le hmn with heq | hlt
      · rw [heq]; exact le_refl _
      · exact le_trans (ih (by omega)) (hmono_a k)
  have hb_le : ∀ {m n : Nat}, m ≤ n → b n ≤ b m := by
    intro m n hmn
    induction n with
    | zero => have hm0 : m = 0 := (by omega); rw [hm0]; exact le_refl _
    | succ k ih =>
      rcases Nat.eq_or_lt_of_le hmn with heq | hlt
      · rw [heq]; exact le_refl _
      · exact le_trans (hmono_b k) (ih (by omega))
  have ha_le_b : ∀ m n : Nat, a m ≤ b n := fun m n =>
    le_trans (ha_le (Nat.le_max_left m n)) (le_trans (hle (max m n)) (hb_le (Nat.le_max_right m n)))
  let S : R → Prop := fun r => ∃ n : Nat, a n = r
  obtain ⟨c, hc1, hc2⟩ := exists_lub S ⟨a 0, ⟨0, rfl⟩⟩ ⟨b 0, fun r ⟨m, hm⟩ => hm ▸ ha_le_b m 0⟩
  refine ⟨c, fun n => ⟨hc1 (a n) ⟨n, rfl⟩, hc2 (b n) (fun r ⟨m, hm⟩ => hm ▸ ha_le_b m n)⟩⟩

end R


end PureNSA
