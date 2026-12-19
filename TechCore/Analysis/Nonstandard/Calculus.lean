/-
  TechCore.Analysis.Nonstandard.Calculus
  Non-Standard Analysis Calculus: continuity, derivatives, sequence limits,
  IVT (`nsa_ivt`), EVT (`nsa_evt`), differential calculus (Fermat, Rolle, MVT,
  monotonicity), and hyperfinite Riemann integration / FTC (`nsa_ftc`).
-/
import TechCore.Analysis.Nonstandard.Hypernat

set_option autoImplicit false

namespace PureNSA
namespace Hyperreal

-- ============================================================================
-- Part 6: Non-Standard Analysis Calculus
-- ============================================================================

/-- NSA continuity of `f : *ℝ → *ℝ` at `a`. -/
def NSAContinuousAt (f : *ℝ → *ℝ) (a : *ℝ) : Prop :=
  ∀ x : *ℝ, x ≈ a → f x ≈ f a

/-- NSA derivative of `f : *ℝ → *ℝ` at `a` equals `L : R`. -/
def HasNSADerivAt (f : *ℝ → *ℝ) (a : *ℝ) (L : R) : Prop :=
  ∀ dx : *ℝ, Infinitesimal dx → dx ≠ 0 →
    st ((f (a + dx) - f a) / dx) = L

/-- Theorem 6.1: Composition of NSA-continuous functions is NSA-continuous. -/
theorem nsaContinuousAt_comp {f g : *ℝ → *ℝ} {a : *ℝ}
    (hg : NSAContinuousAt g a) (hf : NSAContinuousAt f (g a)) :
    NSAContinuousAt (fun x => f (g x)) a :=
  fun x hx => hf (g x) (hg x hx)

/-- Theorem 6.2: Product of NSA-continuous functions at a point with finite values is NSA-continuous. -/
theorem nsaContinuousAt_mul {f g : *ℝ → *ℝ} {a : *ℝ}
    (hfa : Finite (f a)) (hga : Finite (g a))
    (hf : NSAContinuousAt f a) (hg : NSAContinuousAt g a) :
    NSAContinuousAt (fun x => f x * g x) a := by
  intro x hx
  have hfx : f x ≈ f a := hf x hx
  have hgx : g x ≈ g a := hg x hx
  have hfx_fin : Finite (f x) := finite_of_infClose hfx hfa
  change Infinitesimal (f x * g x - f a * g a)
  have heq : f x * g x - f a * g a = f x * (g x - g a) + (f x - f a) * g a := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
        left_distrib, right_distrib, mul_neg, neg_mul,
        add_assoc, ← add_assoc (-(f x * g a)) (f x * g a), neg_add_cancel, zero_add]
  rw [heq]
  exact infinitesimal_add
    (finite_mul_infinitesimal hfx_fin hgx)
    (infinitesimal_mul_finite hfx hga)

/-- Theorem 6.3: The NSA derivative of `x ↦ x * x` at `ofReal a` is `2 * a` (`a + a`). -/
theorem hasNSADerivAt_sq (a : R) :
    HasNSADerivAt (fun x => x * x) (ofReal a) (a + a) := by
  intro dx hdx hdx_ne
  have hnum : (ofReal a + dx) * (ofReal a + dx) - ofReal a * ofReal a =
      (ofReal (a + a) + dx) * dx := by
    rw [ofReal_add, left_distrib, right_distrib, right_distrib, right_distrib, right_distrib,
        mul_comm dx (ofReal a), sub_eq_add_neg]
    -- Expand (aa + adx + adx + dxdx) - aa = adx + adx + dxdx
    have h1 : (ofReal a * ofReal a + ofReal a * dx) + (ofReal a * dx + dx * dx) + -(ofReal a * ofReal a) =
        (ofReal a * dx + ofReal a * dx) + dx * dx := by
      rw [add_assoc (ofReal a * ofReal a), add_comm (ofReal a * ofReal a),
          add_assoc, add_neg_cancel, add_zero, add_assoc]
    exact h1
  have hquot : ((ofReal a + dx) * (ofReal a + dx) - ofReal a * ofReal a) / dx =
      ofReal (a + a) + dx := by
    rw [hnum, div_eq_mul_inv, mul_assoc, mul_inv_cancel hdx_ne, mul_one]
  rw [hquot]
  apply st_eq_of_infClose
  change Infinitesimal ((ofReal (a + a) + dx) - ofReal (a + a))
  have heq : (ofReal (a + a) + dx) - ofReal (a + a) = dx := by
    rw [sub_eq_add_neg, add_comm (ofReal (a + a)) dx, add_assoc, add_neg_cancel, add_zero]
  rw [heq]
  exact hdx

/-- Theorem 6.4: Product rule for NSA derivatives (with finite difference quotients). -/
theorem hasNSADerivAt_mul {f g : *ℝ → *ℝ} {a : *ℝ} {L M : R}
    (hfa : Finite (f a)) (hga : Finite (g a))
    (hf_fin : ∀ dx, Infinitesimal dx → dx ≠ 0 → Finite ((f (a + dx) - f a) / dx))
    (hg_fin : ∀ dx, Infinitesimal dx → dx ≠ 0 → Finite ((g (a + dx) - g a) / dx))
    (hf : HasNSADerivAt f a L) (hg : HasNSADerivAt g a M) :
    HasNSADerivAt (fun x => f x * g x) a (L * st (g a) + st (f a) * M) := by
  intro dx hdx hdx_ne
  let qf := (f (a + dx) - f a) / dx
  let qg := (g (a + dx) - g a) / dx
  have hqf_fin : Finite qf := hf_fin dx hdx hdx_ne
  have hqg_fin : Finite qg := hg_fin dx hdx hdx_ne
  have hst_qf : st qf = L := hf dx hdx hdx_ne
  have hst_qg : st qg = M := hg dx hdx hdx_ne
  have hg_diff : g (a + dx) - g a = qg * dx := by
    dsimp only [qg]; rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel hdx_ne, mul_one]
  have hg_close : g (a + dx) ≈ g a := by
    change Infinitesimal (g (a + dx) - g a)
    rw [hg_diff]
    exact finite_mul_infinitesimal hqg_fin hdx
  have hgadx_fin : Finite (g (a + dx)) := finite_of_infClose hg_close hga
  have hst_gadx : st (g (a + dx)) = st (g a) :=
    st_eq_of_infClose (infClose_trans hg_close (st_spec hga))
  have hquot : (f (a + dx) * g (a + dx) - f a * g a) / dx = qf * g (a + dx) + f a * qg := by
    have hnum : f (a + dx) * g (a + dx) - f a * g a =
        (f (a + dx) - f a) * g (a + dx) + f a * (g (a + dx) - g a) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
          right_distrib, left_distrib, neg_mul, mul_neg,
          add_assoc, ← add_assoc (-(f a * g (a + dx))) (f a * g (a + dx)),
          neg_add_cancel, zero_add]
    rw [hnum, div_eq_mul_inv, right_distrib]
    dsimp only [qf, qg]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    have h1 : (f (a + dx) - f a) * g (a + dx) * inv dx = (f (a + dx) - f a) * inv dx * g (a + dx) := by
      rw [mul_assoc, mul_comm (g (a + dx)) (inv dx), ← mul_assoc]
    have h2 : f a * (g (a + dx) - g a) * inv dx = f a * ((g (a + dx) - g a) * inv dx) :=
      mul_assoc _ _ _
    rw [h1, h2]
  rw [hquot, st_add (finite_mul hqf_fin hgadx_fin) (finite_mul hfa hqg_fin),
      st_mul hqf_fin hgadx_fin, st_mul hfa hqg_fin, hst_qf, hst_qg, hst_gadx]


end Hyperreal
end PureNSA


-- ============================================================================
-- Part 9 (cont.): NSA Sequence Limits, IVT & EVT
-- ============================================================================

namespace PureNSA

namespace Hyperreal

private theorem seqExt_resp {s : Nat → R} {f g : Nat → Nat} (h : HypNatEquiv f g) :
    HypEquiv (fun k => s (f k)) (fun k => s (g k)) :=
  Ultrafilter.U_upward h (fun _ hk => congrArg s hk)

/-- Ultrafilter extension of a real sequence `s : Nat → R` evaluated at `N : Hypernat`. -/
def seqExt (s : Nat → R) : Hypernat → *ℝ :=
  Quotient.lift (fun f => mk (fun k => s (f k)))
    (fun _ _ h => Quotient.sound (seqExt_resp h))

/-- NSA definition of sequence limit: `s_N ≈ L` for all infinite hypernaturals `N`. -/
def NSASeqLim (s : Nat → R) (L : R) : Prop :=
  ∀ N : Hypernat, Hypernat.IsInfinite N → seqExt s N ≈ ofReal L

theorem nsaSeqLim_unique {s : Nat → R} {L₁ L₂ : R}
    (h1 : NSASeqLim s L₁) (h2 : NSASeqLim s L₂) : L₁ = L₂ :=
  infClose_ofReal_eq (infClose_trans (infClose_symm (h1 Hypernat.omega Hypernat.omega_isInfinite))
    (h2 Hypernat.omega Hypernat.omega_isInfinite))

theorem nsaSeqLim_const (c : R) : NSASeqLim (fun _ => c) c := by
  intro N _
  induction N using Quotient.ind with
  | _ f =>
    change mk (fun _ => c) ≈ ofReal c
    exact infClose_refl (ofReal c)

theorem nsaSeqLim_add {s t : Nat → R} {L M : R}
    (hs : NSASeqLim s L) (ht : NSASeqLim t M) :
    NSASeqLim (fun n => s n + t n) (L + M) := by
  intro N hN
  have hsN := hs N hN
  have htN := ht N hN
  have hsum : seqExt (fun n => s n + t n) N = seqExt s N + seqExt t N := by
    induction N using Quotient.ind with
    | _ f => rfl
  rw [hsum, ofReal_add]
  exact infClose_add hsN htN

theorem nsaSeqLim_neg {s : Nat → R} {L : R}
    (hs : NSASeqLim s L) : NSASeqLim (fun n => -s n) (-L) := by
  intro N hN
  have hsN := hs N hN
  have hneg : seqExt (fun n => -s n) N = -(seqExt s N) := by
    induction N using Quotient.ind with
    | _ f => rfl
  rw [hneg, ofReal_neg]
  exact infClose_neg hsN

theorem nsaSeqLim_mul {s t : Nat → R} {L M : R}
    (hs : NSASeqLim s L) (ht : NSASeqLim t M) :
    NSASeqLim (fun n => s n * t n) (L * M) := by
  intro N hN
  have hsN := hs N hN
  have htN := ht N hN
  have hmul : seqExt (fun n => s n * t n) N = seqExt s N * seqExt t N := by
    induction N using Quotient.ind with
    | _ f => rfl
  rw [hmul, ofReal_mul]
  have hs_fin : Finite (seqExt s N) := finite_of_infClose hsN (finite_ofReal L)
  exact infClose_mul hs_fin (finite_ofReal M) hsN htN

-- Let's prove habs_mk first!
theorem habs_mk (g : Nat → R) : habs (mk g) = mk (fun k => R.rabs (g k)) := by
  by_cases h0 : 0 ≤ mk g
  · rw [habs_of_nonneg h0]
    apply Quotient.sound
    exact Ultrafilter.U_upward h0 (fun k hk => (R.rabs_of_nonneg hk).symm)
  · have hlt : mk g < 0 := not_le.mp h0
    rw [habs_of_neg hlt]
    apply Quotient.sound
    exact Ultrafilter.U_upward hlt (fun k hk => (R.rabs_of_neg hk).symm)

theorem nsaSeqLim_iff_seqLim (s : Nat → R) (L : R) :
    NSASeqLim s L ↔ R.SeqLim s L := by
  constructor
  · intro hNSA
    apply Classical.byContradiction
    intro hnot
    have hex : ∃ ε : R, 0 < ε ∧ ∀ M : Nat, ∃ n : Nat, M ≤ n ∧ ε ≤ R.rabs (s n - L) := by
      apply Classical.byContradiction
      intro hno
      apply hnot
      intro ε hε
      apply Classical.byContradiction
      intro hnoM
      apply hno
      refine ⟨ε, hε, fun M => ?_⟩
      apply Classical.byContradiction
      intro hnon
      apply hnoM
      refine ⟨M, fun n hn => ?_⟩
      apply R.not_le.mp
      intro hle
      exact hnon ⟨n, hn, hle⟩
    obtain ⟨ε, hε, hstep⟩ := hex
    let f : Nat → Nat := fun M => Classical.choose (hstep M)
    have hf_ge : ∀ M, M ≤ f M := fun M => (Classical.choose_spec (hstep M)).1
    have hf_err : ∀ M, ε ≤ R.rabs (s (f M) - L) := fun M => (Classical.choose_spec (hstep M)).2
    let N : Hypernat := Hypernat.mk f
    have hNinf : Hypernat.IsInfinite N := by
      intro n
      change Ultrafilter.U (fun k => n < f k)
      exact Ultrafilter.U_cofinite ⟨n + 1, fun k hk => Nat.lt_of_lt_of_le hk (hf_ge k)⟩
    have hcl : habs (seqExt s N - ofReal L) < ofReal ε := hNSA N hNinf ε hε
    have hge : ofReal ε ≤ habs (seqExt s N - ofReal L) := by
      change ofReal ε ≤ habs (mk (fun k => s (f k) - L))
      rw [habs_mk]
      exact Ultrafilter.U_upward Ultrafilter.U_univ_mem (fun k _ => hf_err k)
    exact lt_irrefl (ofReal ε) (lt_of_le_of_lt hge hcl)
  · intro hLim N hNinf ε hε
    obtain ⟨M, hM⟩ := hLim ε hε
    induction N using Quotient.ind with
    | _ f =>
      have hU : Ultrafilter.U (fun k => M < f k) := hNinf M
      change habs (mk (fun k => s (f k) - L)) < ofReal ε
      rw [habs_mk]
      exact Ultrafilter.U_upward hU (fun k hk => hM (f k) (Nat.le_of_lt hk))

/-- Star-extension (transfer) of a real function `f : R → R` to `*ℝ → *ℝ`. -/
def starExt (f : R → R) : *ℝ → *ℝ :=
  Quotient.lift (fun g => mk (fun k => f (g k)))
    (fun _ _ h => Quotient.sound (Ultrafilter.U_upward h (fun _ hk => congrArg f hk)))

theorem starExt_ofReal (f : R → R) (r : R) : starExt f (ofReal r) = ofReal (f r) := rfl

private theorem exists_switch (P : Nat → Prop) :
    ∀ n : Nat, P 0 → ¬ P n → ∃ i : Nat, i < n ∧ P i ∧ ¬ P (i + 1)
  | 0, h0, hn => absurd h0 hn
  | m + 1, h0, hm1 => by
    by_cases hm : P m
    · exact ⟨m, Nat.lt_succ_self m, hm, hm1⟩
    · obtain ⟨i, hi_lt, hi1, hi2⟩ := exists_switch P m h0 hm
      exact ⟨i, Nat.lt_trans hi_lt (Nat.lt_succ_self m), hi1, hi2⟩

private noncomputable def gridPt (a b : R) (k i : Nat) : R :=
  a + R.ofNat i * ((b - a) / R.ofNat (k + 1))

private theorem gridPt_zero (a b : R) (k : Nat) : gridPt a b k 0 = a := by
  unfold gridPt
  change a + 0 * _ = a
  nsa_ring

private theorem gridPt_end (a b : R) (k : Nat) : gridPt a b k (k + 1) = b := by
  unfold gridPt
  have hne : R.ofNat (k + 1) ≠ 0 := fun h => by
    have := R.ofNat_lt_ofNat (Nat.zero_lt_succ k)
    rw [h] at this; exact R.lt_irrefl 0 this
  rw [R.div_eq_mul_inv, ← R.mul_assoc, R.mul_comm (R.ofNat (k + 1)) (b - a),
      R.mul_assoc, R.mul_inv_cancel hne, R.mul_one, R.sub_eq_add_neg, R.add_comm b (-a), ← R.add_assoc, R.add_neg_cancel, R.zero_add]

private theorem gridPt_bounds {a b : R} (hab : a ≤ b) (k i : Nat) (hi : i ≤ k + 1) :
    a ≤ gridPt a b k i ∧ gridPt a b k i ≤ b := by
  unfold gridPt
  have hpos_k : 0 < R.ofNat (k + 1) := R.ofNat_lt_ofNat (Nat.zero_lt_succ k)
  have hdx_nn : 0 ≤ (b - a) / R.ofNat (k + 1) :=
    R.mul_nonneg (R.sub_nonneg.mpr hab) (R.le_of_lt (R.inv_pos hpos_k))
  have hi_nn : 0 ≤ R.ofNat i := R.ofNat_le_ofNat (Nat.zero_le i)
  constructor
  · have := R.add_le_add_left (R.mul_nonneg hi_nn hdx_nn) a
    rwa [R.add_zero] at this
  · have hi_le : R.ofNat i ≤ R.ofNat (k + 1) := R.ofNat_le_ofNat hi
    have h1 : R.ofNat i * ((b - a) / R.ofNat (k + 1)) ≤ R.ofNat (k + 1) * ((b - a) / R.ofNat (k + 1)) :=
      R.mul_le_mul_of_nonneg_right hi_le hdx_nn
    have h2 : R.ofNat (k + 1) * ((b - a) / R.ofNat (k + 1)) = b - a := by
      have hne : R.ofNat (k + 1) ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hpos_k)
      rw [R.div_eq_mul_inv, ← R.mul_assoc, R.mul_comm (R.ofNat (k + 1)) (b - a),
          R.mul_assoc, R.mul_inv_cancel hne, R.mul_one]
    rw [h2] at h1
    have h3 := R.add_le_add_left h1 a
    have h4 : a + (b - a) = b := by rw [R.sub_eq_add_neg, R.add_comm b (-a), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
    rwa [h4] at h3

private theorem mk_inv_succ_infinitesimal : Infinitesimal (mk (fun k => (1 : R) / R.ofNat (k + 1))) :=
  eps_infinitesimal

/-- Intermediate Value Theorem (NSA hyperfinite grid proof). -/
theorem nsa_ivt (f : R → R) (a b : R) (hab : a < b)
    (hcont : ∀ r : R, a ≤ r → r ≤ b → NSAContinuousAt (starExt f) (ofReal r))
    (ha : f a ≤ 0) (hb : 0 ≤ f b) :
    ∃ c : R, a ≤ c ∧ c ≤ b ∧ f c = 0 := by
  by_cases hfb0 : f b = 0
  · exact ⟨b, R.le_of_lt hab, R.le_refl b, hfb0⟩
  have hfb_pos : 0 < f b := by
    rcases hb with h | h
    · exact h
    · exact absurd h.symm hfb0
  have hswitch : ∀ k : Nat, ∃ i : Nat, i < k + 1 ∧
      f (gridPt a b k i) ≤ 0 ∧ 0 < f (gridPt a b k (i + 1)) := by
    intro k
    have h0 : f (gridPt a b k 0) ≤ 0 := by rw [gridPt_zero]; exact ha
    have hn : ¬ (f (gridPt a b k (k + 1)) ≤ 0) := by
      rw [gridPt_end]; exact R.not_le.mpr hfb_pos
    obtain ⟨i, hi_lt, hi1, hi2⟩ := exists_switch (fun i => f (gridPt a b k i) ≤ 0) (k + 1) h0 hn
    exact ⟨i, hi_lt, hi1, R.not_le.mp hi2⟩
  let idx : Nat → Nat := fun k => Classical.choose (hswitch k)
  have hidx_lt : ∀ k, idx k < k + 1 := fun k => (Classical.choose_spec (hswitch k)).1
  have hidx_le0 : ∀ k, f (gridPt a b k (idx k)) ≤ 0 := fun k => (Classical.choose_spec (hswitch k)).2.1
  have hidx_pos : ∀ k, 0 < f (gridPt a b k (idx k + 1)) := fun k => (Classical.choose_spec (hswitch k)).2.2
  let p : *ℝ := mk (fun k => gridPt a b k (idx k))
  let q : *ℝ := mk (fun k => gridPt a b k (idx k + 1))
  have hp_ge : ofReal a ≤ p := Ultrafilter.U_upward Ultrafilter.U_univ_mem
    (fun k _ => (gridPt_bounds (R.le_of_lt hab) k (idx k) (Nat.le_of_lt (hidx_lt k))).1)
  have hp_le : p ≤ ofReal b := Ultrafilter.U_upward Ultrafilter.U_univ_mem
    (fun k _ => (gridPt_bounds (R.le_of_lt hab) k (idx k) (Nat.le_of_lt (hidx_lt k))).2)
  have hp_fin : Finite p := by
    obtain ⟨na, hna⟩ := R.archimedean (-a)
    obtain ⟨nb, hnb⟩ := R.archimedean b
    refine ⟨R.ofNat (max na nb), habs_lt.mpr ⟨?_, ?_⟩⟩
    · have h1 : -R.ofNat (max na nb) < a := by
        have hlt : -R.ofNat na < a := by have := R.neg_lt_neg hna; rwa [R.neg_neg] at this
        exact R.lt_of_le_of_lt (R.neg_le_neg (R.ofNat_le_ofNat (Nat.le_max_left na nb))) hlt
      exact lt_of_lt_of_le (ofReal_lt_ofReal h1) hp_ge
    · have h1 : b < R.ofNat (max na nb) :=
        R.lt_of_lt_of_le hnb (R.ofNat_le_ofNat (Nat.le_max_right na nb))
      exact lt_of_le_of_lt hp_le (ofReal_lt_ofReal h1)
  let c : R := st p
  have hc_ge : a ≤ c := by
    have := st_le_of_le (finite_ofReal a) hp_fin hp_ge
    rwa [st_ofReal] at this
  have hc_le : c ≤ b := by
    have := st_le_of_le hp_fin (finite_ofReal b) hp_le
    rwa [st_ofReal] at this
  have hqp_inf : Infinitesimal (q - p) := by
    have hdiff : q - p = ofReal (b - a) * eps := by
      change mk (fun k => gridPt a b k (idx k + 1) - gridPt a b k (idx k)) =
        mk (fun k => (b - a) * ((1 : R) / R.ofNat (k + 1)))
      apply Quotient.sound
      apply Ultrafilter.U_upward Ultrafilter.U_univ_mem
      intro k _
      dsimp only
      unfold gridPt
      rw [R.ofNat_add]
      have heq1 : (R.ofNat (idx k) + R.ofNat 1) * ((b - a) / R.ofNat (k + 1)) =
          R.ofNat (idx k) * ((b - a) / R.ofNat (k + 1)) + (b - a) / R.ofNat (k + 1) := by
        have h1 : R.ofNat 1 = 1 := rfl
        rw [R.right_distrib, h1, R.one_mul]
      rw [heq1]
      have heq2 : (a + (R.ofNat (idx k) * ((b - a) / R.ofNat (k + 1)) + (b - a) / R.ofNat (k + 1))) -
          (a + R.ofNat (idx k) * ((b - a) / R.ofNat (k + 1))) = (b - a) / R.ofNat (k + 1) := by
        rw [← R.add_assoc, R.sub_eq_add_neg, R.add_comm (a + R.ofNat (idx k) * ((b - a) / R.ofNat (k + 1))) ((b - a) / R.ofNat (k + 1)),
            R.add_assoc, R.add_neg_cancel, R.add_zero]
      rw [heq2, R.div_eq_mul_inv, R.div_eq_mul_inv, R.one_mul]
    rw [hdiff]
    inf_zero
  have hp_cl : p ≈ ofReal c := st_spec hp_fin
  have hq_cl : q ≈ ofReal c := by
    have : q ≈ p := infClose_of_sub_infinitesimal hqp_inf
    exact infClose_trans this hp_cl
  have hcont_c := hcont c hc_ge hc_le
  have hfp_cl : starExt f p ≈ ofReal (f c) := hcont_c p hp_cl
  have hfq_cl : starExt f q ≈ ofReal (f c) := hcont_c q hq_cl
  have hfp_le : starExt f p ≤ 0 := Ultrafilter.U_upward Ultrafilter.U_univ_mem (fun k _ => hidx_le0 k)
  have hfq_ge : 0 ≤ starExt f q := Ultrafilter.U_upward Ultrafilter.U_univ_mem (fun k _ => R.le_of_lt (hidx_pos k))
  have hfc_le : f c ≤ 0 := by
    have hfin : Finite (starExt f p) := finite_of_infClose hfp_cl (finite_ofReal (f c))
    have h1 := st_nonpos hfp_le
    rwa [st_eq_of_infClose hfp_cl] at h1
  have hfc_ge : 0 ≤ f c := by
    have h1 := st_nonneg hfq_ge
    rwa [st_eq_of_infClose hfq_cl] at h1
  exact ⟨c, hc_ge, hc_le, R.le_antisymm hfc_le hfc_ge⟩

private theorem exists_grid_max (g : Nat → R) :
    ∀ n : Nat, ∃ i : Nat, i ≤ n ∧ ∀ j : Nat, j ≤ n → g j ≤ g i
  | 0 => ⟨0, Nat.le_refl 0, fun j hj => by have hj0 : j = 0 := (by omega); rw [hj0]; exact R.le_refl _⟩
  | n + 1 => by
    obtain ⟨i, hi_le, hi_max⟩ := exists_grid_max g n
    rcases R.le_total (g i) (g (n + 1)) with h | h
    · refine ⟨n + 1, Nat.le_refl _, fun j hj => ?_⟩
      rcases Nat.eq_or_lt_of_le hj with heq | hlt
      · rw [heq]; exact R.le_refl _
      · exact R.le_trans (hi_max j (by omega)) h
    · refine ⟨i, Nat.le_trans hi_le (Nat.le_succ n), fun j hj => ?_⟩
      rcases Nat.eq_or_lt_of_le hj with heq | hlt
      · rw [heq]; exact h
      · exact hi_max j (by omega)

private theorem exists_grid_near {a b r : R} (hab : a < b) (ha : a ≤ r) (hb : r ≤ b) (k : Nat) :
    ∃ j : Nat, j ≤ k + 1 ∧ R.rabs (r - gridPt a b k j) ≤ (b - a) / R.ofNat (k + 1) := by
  by_cases hrb : r = b
  · refine ⟨k + 1, Nat.le_refl _, ?_⟩
    rw [hrb, gridPt_end, R.sub_self, R.rabs_zero]
    have hpos_k : 0 < R.ofNat (k + 1) := R.ofNat_lt_ofNat (Nat.zero_lt_succ k)
    exact R.mul_nonneg (R.sub_nonneg.mpr (R.le_of_lt hab)) (R.le_of_lt (R.inv_pos hpos_k))
  · have hlt_b : r < b := by
      rcases hb with h | h
      · exact h
      · exact absurd h hrb
    have h0 : gridPt a b k 0 ≤ r := by rw [gridPt_zero]; exact ha
    have hn : ¬ (gridPt a b k (k + 1) ≤ r) := by rw [gridPt_end]; exact R.not_le.mpr hlt_b
    obtain ⟨j, hj_lt, hj1, hj2⟩ := exists_switch (fun i => gridPt a b k i ≤ r) (k + 1) h0 hn
    have hj_gt : r < gridPt a b k (j + 1) := R.not_le.mp hj2
    refine ⟨j, Nat.le_of_lt hj_lt, ?_⟩
    have hdiff_nn : 0 ≤ r - gridPt a b k j := R.sub_nonneg.mpr hj1
    rw [R.rabs_of_nonneg hdiff_nn]
    have hstep : gridPt a b k (j + 1) - gridPt a b k j = (b - a) / R.ofNat (k + 1) := by
      unfold gridPt
      rw [R.ofNat_add]
      have h1 : R.ofNat 1 = 1 := rfl
      rw [R.right_distrib, h1, R.one_mul]
      nsa_ring
    rw [← hstep]
    exact R.add_le_add_right (R.le_of_lt hj_gt) (-gridPt a b k j)

/-- Extreme Value Theorem (Maximum, NSA hyperfinite grid proof). -/
theorem nsa_evt (f : R → R) (a b : R) (hab : a < b)
    (hcont : ∀ r : R, a ≤ r → r ≤ b → NSAContinuousAt (starExt f) (ofReal r)) :
    ∃ c : R, a ≤ c ∧ c ≤ b ∧ ∀ r : R, a ≤ r → r ≤ b → f r ≤ f c := by
  have hmax : ∀ k : Nat, ∃ i : Nat, i ≤ k + 1 ∧
      ∀ j : Nat, j ≤ k + 1 → f (gridPt a b k j) ≤ f (gridPt a b k i) :=
    fun k => exists_grid_max (fun i => f (gridPt a b k i)) (k + 1)
  let idx : Nat → Nat := fun k => Classical.choose (hmax k)
  have hidx_le : ∀ k, idx k ≤ k + 1 := fun k => (Classical.choose_spec (hmax k)).1
  have hidx_max : ∀ k j, j ≤ k + 1 → f (gridPt a b k j) ≤ f (gridPt a b k (idx k)) :=
    fun k => (Classical.choose_spec (hmax k)).2
  let p : *ℝ := mk (fun k => gridPt a b k (idx k))
  have hp_ge : ofReal a ≤ p := Ultrafilter.U_upward Ultrafilter.U_univ_mem
    (fun k _ => (gridPt_bounds (R.le_of_lt hab) k (idx k) (hidx_le k)).1)
  have hp_le : p ≤ ofReal b := Ultrafilter.U_upward Ultrafilter.U_univ_mem
    (fun k _ => (gridPt_bounds (R.le_of_lt hab) k (idx k) (hidx_le k)).2)
  have hp_fin : Finite p := by
    obtain ⟨na, hna⟩ := R.archimedean (-a)
    obtain ⟨nb, hnb⟩ := R.archimedean b
    refine ⟨R.ofNat (max na nb), habs_lt.mpr ⟨?_, ?_⟩⟩
    · have h1 : -R.ofNat (max na nb) < a := by
        have hlt : -R.ofNat na < a := by have := R.neg_lt_neg hna; rwa [R.neg_neg] at this
        exact R.lt_of_le_of_lt (R.neg_le_neg (R.ofNat_le_ofNat (Nat.le_max_left na nb))) hlt
      exact lt_of_lt_of_le (ofReal_lt_ofReal h1) hp_ge
    · have h1 : b < R.ofNat (max na nb) :=
        R.lt_of_lt_of_le hnb (R.ofNat_le_ofNat (Nat.le_max_right na nb))
      exact lt_of_le_of_lt hp_le (ofReal_lt_ofReal h1)
  let c : R := st p
  have hc_ge : a ≤ c := by
    have := st_le_of_le (finite_ofReal a) hp_fin hp_ge
    rwa [st_ofReal] at this
  have hc_le : c ≤ b := by
    have := st_le_of_le hp_fin (finite_ofReal b) hp_le
    rwa [st_ofReal] at this
  refine ⟨c, hc_ge, hc_le, fun r har hrb => ?_⟩
  let jdx : Nat → Nat := fun k => Classical.choose (exists_grid_near hab har hrb k)
  have hjdx_le : ∀ k, jdx k ≤ k + 1 := fun k => (Classical.choose_spec (exists_grid_near hab har hrb k)).1
  have hjdx_near : ∀ k, R.rabs (r - gridPt a b k (jdx k)) ≤ (b - a) / R.ofNat (k + 1) :=
    fun k => (Classical.choose_spec (exists_grid_near hab har hrb k)).2
  let q : *ℝ := mk (fun k => gridPt a b k (jdx k))
  have hq_cl : q ≈ ofReal r := by
    change Infinitesimal (q - ofReal r)
    intro ε hε
    have hle_dist : habs (q - ofReal r) ≤ ofReal (b - a) * eps := by
      have hsym : q - ofReal r = -(ofReal r - q) := (neg_sub (ofReal r) q).symm
      rw [hsym, habs_neg]
      change habs (mk (fun k => r - gridPt a b k (jdx k))) ≤ ofReal (b - a) * eps
      rw [habs_mk]
      exact Ultrafilter.U_upward Ultrafilter.U_univ_mem (fun k _ => by
        dsimp only
        have h1 := hjdx_near k
        rw [R.div_eq_mul_inv] at h1
        rw [R.div_eq_mul_inv, R.one_mul]
        exact h1)
    have hinf : Infinitesimal (ofReal (b - a) * eps) := by inf_zero
    exact lt_of_le_of_lt hle_dist (by
      have := hinf ε hε
      rwa [habs_of_nonneg (mul_nonneg (ofReal_le_ofReal (R.sub_nonneg.mpr (R.le_of_lt hab))) (le_of_lt eps_pos))] at this)
  have hp_cl : p ≈ ofReal c := st_spec hp_fin
  have hfp_cl : starExt f p ≈ ofReal (f c) := hcont c hc_ge hc_le p hp_cl
  have hfq_cl : starExt f q ≈ ofReal (f r) := hcont r har hrb q hq_cl
  have hle_pq : starExt f q ≤ starExt f p :=
    Ultrafilter.U_upward Ultrafilter.U_univ_mem (fun k _ => hidx_max k (jdx k) (hjdx_le k))
  have hfq_fin : Finite (starExt f q) := finite_of_infClose hfq_cl (finite_ofReal (f r))
  have hfp_fin : Finite (starExt f p) := finite_of_infClose hfp_cl (finite_ofReal (f c))
  have hst_le := st_le_of_le hfq_fin hfp_fin hle_pq
  rwa [st_eq_of_infClose hfq_cl, st_eq_of_infClose hfp_cl] at hst_le

/-- Extreme Value Theorem (Minimum, NSA hyperfinite grid proof). -/
theorem nsa_evt_min (f : R → R) (a b : R) (hab : a < b)
    (hcont : ∀ r : R, a ≤ r → r ≤ b → NSAContinuousAt (starExt f) (ofReal r)) :
    ∃ c : R, a ≤ c ∧ c ≤ b ∧ ∀ r : R, a ≤ r → r ≤ b → f c ≤ f r := by
  have hcont_neg : ∀ r : R, a ≤ r → r ≤ b → NSAContinuousAt (starExt (fun x => -f x)) (ofReal r) := by
    intro r har hrb x hx
    have heq : ∀ y : *ℝ, starExt (fun t => -f t) y = -(starExt f y) := by
      intro y
      induction y using Quotient.ind with
      | _ g => rfl
    rw [heq x, heq (ofReal r)]
    exact infClose_neg (hcont r har hrb x hx)
  obtain ⟨c, hac, hcb, hmax⟩ := nsa_evt (fun x => -f x) a b hab hcont_neg
  refine ⟨c, hac, hcb, fun r har hrb => ?_⟩
  have := R.neg_le_neg (hmax r har hrb)
  rwa [R.neg_neg, R.neg_neg] at this

end Hyperreal
end PureNSA


-- ============================================================================
-- Part 10: NSA Differential Calculus (Rules, Fermat, Rolle, MVT, Monotonicity)
-- ============================================================================

namespace PureNSA
namespace Hyperreal

/-- Bundled NSA differentiability (standard part of difference quotient = `L`, and finite). -/

private theorem sub_add_sub_cancel (x y z : *ℝ) : (x - y) + (y - z) = x - z := by
  rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-y) y (-z),
      neg_add_cancel, zero_add, ← sub_eq_add_neg]

private theorem sub_add_comm_hyp (x y z : *ℝ) : (x - y) + z = (x + z) - y := by
  rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc, add_comm (-y) z, ← add_assoc]

private theorem sub_sub_sub_swap (a b c d : *ℝ) :
    (a - b) - (c - d) = (a - c) - (b - d) := by
  rw [sub_eq_iff_eq_add, sub_add_comm_hyp, sub_add_sub_cancel, eq_sub_iff_add_eq, sub_add_sub_cancel]

private theorem sub_sub_sub_cancel_right (x y z : *ℝ) :
    (x - z) - (y - z) = x - y := by
  rw [sub_sub_sub_swap, sub_self, sub_eq_add_neg, neg_zero, add_zero]

def NSADiffAt (f : *ℝ → *ℝ) (a : *ℝ) (L : R) : Prop :=
  HasNSADerivAt f a L ∧ ∀ dx : *ℝ, Infinitesimal dx → dx ≠ 0 → Finite ((f (a + dx) - f a) / dx)

theorem hasNSADerivAt_const (c : *ℝ) (a : *ℝ) :
    HasNSADerivAt (fun _ => c) a 0 := by
  intro dx _ _
  have h0 : (c - c) / dx = 0 := by rw [sub_self, div_eq_mul_inv, zero_mul]
  rw [h0]
  st_calc

theorem nsaDiffAt_const (c : *ℝ) (a : *ℝ) : NSADiffAt (fun _ => c) a 0 :=
  ⟨hasNSADerivAt_const c a, fun dx _ _ => by
    rw [sub_self, div_eq_mul_inv, zero_mul]; finite_tac⟩

theorem hasNSADerivAt_id (a : *ℝ) :
    HasNSADerivAt (fun x => x) a 1 := by
  intro dx _ hdx_ne
  have h1 : ((a + dx) - a) / dx = 1 := by
    have hnum : (a + dx) - a = dx := by nsa_ring
    rw [hnum, div_eq_mul_inv, mul_inv_cancel hdx_ne]
  rw [h1]
  st_calc

theorem nsaDiffAt_id (a : *ℝ) : NSADiffAt (fun x => x) a 1 :=
  ⟨hasNSADerivAt_id a, fun dx _ hdx_ne => by
    have hnum : (a + dx) - a = dx := by nsa_ring
    rw [hnum, div_eq_mul_inv, mul_inv_cancel hdx_ne]; finite_tac⟩

theorem hasNSADerivAt_add {f g : *ℝ → *ℝ} {a : *ℝ} {L M : R}
    (hf_fin : ∀ dx, Infinitesimal dx → dx ≠ 0 → Finite ((f (a + dx) - f a) / dx))
    (hg_fin : ∀ dx, Infinitesimal dx → dx ≠ 0 → Finite ((g (a + dx) - g a) / dx))
    (hf : HasNSADerivAt f a L) (hg : HasNSADerivAt g a M) :
    HasNSADerivAt (fun x => f x + g x) a (L + M) := by
  intro dx hdx hdx_ne
  have h1 : ((f (a + dx) + g (a + dx)) - (f a + g a)) / dx =
      (f (a + dx) - f a) / dx + (g (a + dx) - g a) / dx := by
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    nsa_ring
  rw [h1]
  rw [st_add (hf_fin dx hdx hdx_ne) (hg_fin dx hdx hdx_ne), hf dx hdx hdx_ne, hg dx hdx hdx_ne]

theorem nsaDiffAt_add {f g : *ℝ → *ℝ} {a : *ℝ} {L M : R}
    (hf : NSADiffAt f a L) (hg : NSADiffAt g a M) :
    NSADiffAt (fun x => f x + g x) a (L + M) :=
  ⟨hasNSADerivAt_add hf.2 hg.2 hf.1 hg.1, fun dx hdx hdx_ne => by
    have h1 : ((f (a + dx) + g (a + dx)) - (f a + g a)) / dx =
        (f (a + dx) - f a) / dx + (g (a + dx) - g a) / dx := by
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]; nsa_ring
    rw [h1]
    exact finite_add (hf.2 dx hdx hdx_ne) (hg.2 dx hdx hdx_ne)⟩

theorem hasNSADerivAt_neg {f : *ℝ → *ℝ} {a : *ℝ} {L : R}
    (hf_fin : ∀ dx, Infinitesimal dx → dx ≠ 0 → Finite ((f (a + dx) - f a) / dx))
    (hf : HasNSADerivAt f a L) :
    HasNSADerivAt (fun x => -f x) a (-L) := by
  intro dx hdx hdx_ne
  have h1 : (-f (a + dx) - -f a) / dx = -((f (a + dx) - f a) / dx) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]; nsa_ring
  rw [h1]
  rw [st_neg (hf_fin dx hdx hdx_ne), hf dx hdx hdx_ne]

theorem hasNSADerivAt_sub {f g : *ℝ → *ℝ} {a : *ℝ} {L M : R}
    (hf_fin : ∀ dx, Infinitesimal dx → dx ≠ 0 → Finite ((f (a + dx) - f a) / dx))
    (hg_fin : ∀ dx, Infinitesimal dx → dx ≠ 0 → Finite ((g (a + dx) - g a) / dx))
    (hf : HasNSADerivAt f a L) (hg : HasNSADerivAt g a M) :
    HasNSADerivAt (fun x => f x - g x) a (L - M) := by
  have hg' : HasNSADerivAt (fun x => -g x) a (-M) := hasNSADerivAt_neg hg_fin hg
  have hg'_fin : ∀ dx, Infinitesimal dx → dx ≠ 0 → Finite ((-g (a + dx) - -g a) / dx) := by
    intro dx hdx hdx_ne
    have h1 : (-g (a + dx) - -g a) / dx = -((g (a + dx) - g a) / dx) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]; nsa_ring
    rw [h1]; exact finite_neg (hg_fin dx hdx hdx_ne)
  exact hasNSADerivAt_add hf_fin hg'_fin hf hg'

theorem hasNSADerivAt_smul {f : *ℝ → *ℝ} {a : *ℝ} {c L : R}
    (hf_fin : ∀ dx, Infinitesimal dx → dx ≠ 0 → Finite ((f (a + dx) - f a) / dx))
    (hf : HasNSADerivAt f a L) :
    HasNSADerivAt (fun x => ofReal c * f x) a (c * L) := by
  intro dx hdx hdx_ne
  have h1 : (ofReal c * f (a + dx) - ofReal c * f a) / dx =
      ofReal c * ((f (a + dx) - f a) / dx) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]; nsa_ring
  rw [h1, st_mul (finite_ofReal c) (hf_fin dx hdx hdx_ne), st_ofReal, hf dx hdx hdx_ne]

theorem nsaDiffAt_pow (a : R) : ∀ n : Nat,
    NSADiffAt (fun x => x ^ n) (ofReal a) (R.ofNat n * a ^ (n - 1))
  | 0 => by
    change NSADiffAt (fun _ => 1) (ofReal a) (R.ofNat 0 * a ^ 0)
    have h0 : R.ofNat 0 * a ^ 0 = 0 := by nsa_ring
    rw [h0]
    exact nsaDiffAt_const 1 (ofReal a)
  | n + 1 => by
    have ih := nsaDiffAt_pow a n
    have hmul := hasNSADerivAt_mul (finite_pow (finite_ofReal a) n) (finite_ofReal a)
      ih.2 (nsaDiffAt_id (ofReal a)).2 ih.1 (nsaDiffAt_id (ofReal a)).1
    have hfin : ∀ dx, Infinitesimal dx → dx ≠ 0 →
        Finite (((ofReal a + dx) ^ (n + 1) - (ofReal a) ^ (n + 1)) / dx) := by
      intro dx hdx hdx_ne
      let qf := ((ofReal a + dx) ^ n - (ofReal a) ^ n) / dx
      have hqf_fin : Finite qf := ih.2 dx hdx hdx_ne
      have h1 : ((ofReal a + dx) ^ (n + 1) - (ofReal a) ^ (n + 1)) / dx =
          qf * (ofReal a + dx) + (ofReal a) ^ n := by
        have hnum : (ofReal a + dx) ^ (n + 1) - (ofReal a) ^ (n + 1) =
            ((ofReal a + dx) ^ n - (ofReal a) ^ n) * (ofReal a + dx) + (ofReal a) ^ n * dx := by
          rw [pow_succ, pow_succ, sub_eq_iff_eq_add]
          have h1 : ((ofReal a + dx) ^ n - ofReal a ^ n) * (ofReal a + dx) =
              (ofReal a + dx) ^ n * (ofReal a + dx) - ofReal a ^ n * (ofReal a + dx) := by
            rw [sub_eq_add_neg, right_distrib, neg_mul, ← sub_eq_add_neg]
          have h2 : ofReal a ^ n * dx + ofReal a ^ n * ofReal a = ofReal a ^ n * (ofReal a + dx) := by nsa_ring
          rw [h1, add_assoc, h2, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
        rw [hnum, div_eq_mul_inv, right_distrib]
        dsimp only [qf]
        rw [div_eq_mul_inv, mul_assoc, mul_comm (ofReal a + dx) (inv dx), ← mul_assoc,
            mul_assoc ((ofReal a) ^ n) dx (inv dx), mul_inv_cancel hdx_ne, mul_one]
      rw [h1]
      exact finite_add (finite_mul hqf_fin (finite_add (finite_ofReal a) (finite_of_infinitesimal hdx))) (finite_pow (finite_ofReal a) n)
    have hL : (R.ofNat n * a ^ (n - 1)) * st (ofReal a) + st ((ofReal a) ^ n) * 1 =
        R.ofNat (n + 1) * a ^ n := by
      rw [st_ofReal, st_pow (finite_ofReal a) n, R.mul_one, R.ofNat_add]
      cases n with
      | zero =>
        change (0 * 1) * a + 1 = R.ofNat 1 * 1
        have h1 : R.ofNat 1 = 1 := rfl
        rw [h1]; nsa_ring
      | succ k =>
        have hsub : k + 1 - 1 = k := rfl
        rw [hsub, st_ofReal]
        change (R.ofNat (k + 1) * a ^ k) * a + a ^ (k + 1) =
          (R.ofNat (k + 1) + R.ofNat 1) * a ^ (k + 1)
        have h1 : R.ofNat 1 = 1 := rfl
        rw [h1, R.mul_assoc, ← R.pow_succ a k]; nsa_ring
    rw [hL] at hmul
    exact ⟨hmul, hfin⟩

theorem hasNSADerivAt_pow (a : R) (n : Nat) :
    HasNSADerivAt (fun x => x ^ n) (ofReal a) (R.ofNat n * a ^ (n - 1)) :=
  (nsaDiffAt_pow a n).1

theorem hasNSADerivAt_div {f g : *ℝ → *ℝ} {a : *ℝ} {L M : R}
    (hfa : Finite (f a)) (hga : Finite (g a)) (hga_ne : st (g a) ≠ 0)
    (hf_fin : ∀ dx, Infinitesimal dx → dx ≠ 0 → Finite ((f (a + dx) - f a) / dx))
    (hg_fin : ∀ dx, Infinitesimal dx → dx ≠ 0 → Finite ((g (a + dx) - g a) / dx))
    (hf : HasNSADerivAt f a L) (hg : HasNSADerivAt g a M) :
    HasNSADerivAt (fun x => f x / g x) a ((L * st (g a) - st (f a) * M) / (st (g a) * st (g a))) := by
  intro dx hdx hdx_ne
  let qf := (f (a + dx) - f a) / dx
  let qg := (g (a + dx) - g a) / dx
  have hqf_fin : Finite qf := hf_fin dx hdx hdx_ne
  have hqg_fin : Finite qg := hg_fin dx hdx hdx_ne
  have hst_qf : st qf = L := hf dx hdx hdx_ne
  have hst_qg : st qg = M := hg dx hdx hdx_ne
  have hg_diff : g (a + dx) - g a = qg * dx := by
    dsimp only [qg]; rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel hdx_ne, mul_one]
  have hg_close : g (a + dx) ≈ g a := by
    change Infinitesimal (g (a + dx) - g a)
    rw [hg_diff]; inf_zero
  have hgadx_fin : Finite (g (a + dx)) := finite_of_infClose hg_close hga
  have hst_gadx : st (g (a + dx)) = st (g a) :=
    st_eq_of_infClose (infClose_trans hg_close (st_spec hga))
  have hgadx_st_ne : st (g (a + dx)) ≠ 0 := hst_gadx ▸ hga_ne
  have hga_val_ne : g a ≠ 0 := by
    intro h0; rw [h0, st_zero] at hga_ne; exact hga_ne rfl
  have hgadx_val_ne : g (a + dx) ≠ 0 := by
    intro h0; rw [h0, st_zero] at hgadx_st_ne; exact hgadx_st_ne rfl
  have hquot : (f (a + dx) / g (a + dx) - f a / g a) / dx =
      (qf * g a - f a * qg) / (g (a + dx) * g a) := by
    have hnum : f (a + dx) / g (a + dx) - f a / g a =
        ((f (a + dx) - f a) * g a - f a * (g (a + dx) - g a)) * inv (g (a + dx) * g a) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      have h1 : f (a + dx) * inv (g (a + dx)) =
          (f (a + dx) * g a) * inv (g (a + dx) * g a) := by
        have hinv : inv (g (a + dx) * g a) = inv (g (a + dx)) * inv (g a) := by
          have hne_prod : g (a + dx) * g a ≠ 0 := by
            intro h0
            have := congrArg (fun t => t * inv (g a)) h0
            rw [mul_assoc, mul_inv_cancel hga_val_ne, mul_one, zero_mul] at this
            exact hgadx_val_ne this
          have hpr : (g (a + dx) * g a) * (inv (g (a + dx)) * inv (g a)) = 1 := by
            calc (g (a + dx) * g a) * (inv (g (a + dx)) * inv (g a))
                = (g (a + dx) * inv (g (a + dx))) * (g a * inv (g a)) := by nsa_ring
              _ = 1 * 1 := by rw [mul_inv_cancel hgadx_val_ne, mul_inv_cancel hga_val_ne]
              _ = 1 := mul_one 1
          have := congrArg (fun t => inv (g (a + dx) * g a) * t) hpr
          rw [← mul_assoc, inv_mul_cancel hne_prod, one_mul, mul_one] at this
          exact this.symm
        rw [hinv]
        calc f (a + dx) * inv (g (a + dx))
            = f (a + dx) * (g a * inv (g a)) * inv (g (a + dx)) := by
              rw [mul_inv_cancel hga_val_ne, mul_one]
          _ = (f (a + dx) * g a) * (inv (g (a + dx)) * inv (g a)) := by nsa_ring
      have h2 : f a * inv (g a) = (f a * g (a + dx)) * inv (g (a + dx) * g a) := by
        have hinv : inv (g (a + dx) * g a) = inv (g (a + dx)) * inv (g a) := by
          have hne_prod : g (a + dx) * g a ≠ 0 := by
            intro h0
            have := congrArg (fun t => t * inv (g a)) h0
            rw [mul_assoc, mul_inv_cancel hga_val_ne, mul_one, zero_mul] at this
            exact hgadx_val_ne this
          have hpr : (g (a + dx) * g a) * (inv (g (a + dx)) * inv (g a)) = 1 := by
            calc (g (a + dx) * g a) * (inv (g (a + dx)) * inv (g a))
                = (g (a + dx) * inv (g (a + dx))) * (g a * inv (g a)) := by nsa_ring
              _ = 1 * 1 := by rw [mul_inv_cancel hgadx_val_ne, mul_inv_cancel hga_val_ne]
              _ = 1 := mul_one 1
          have := congrArg (fun t => inv (g (a + dx) * g a) * t) hpr
          rw [← mul_assoc, inv_mul_cancel hne_prod, one_mul, mul_one] at this
          exact this.symm
        rw [hinv]
        calc f a * inv (g a)
            = f a * (g (a + dx) * inv (g (a + dx))) * inv (g a) := by
              rw [mul_inv_cancel hgadx_val_ne, mul_one]
          _ = (f a * g (a + dx)) * (inv (g (a + dx)) * inv (g a)) := by nsa_ring
      rw [h1, h2]
      have hcancel : (f (a + dx) * g a - f a * g (a + dx)) = (f (a + dx) - f a) * g a - f a * (g (a + dx) - g a) := by
        have ha : (f (a + dx) - f a) * g a = f (a + dx) * g a - f a * g a := by nsa_ring
        have hb : f a * (g (a + dx) - g a) = f a * g (a + dx) - f a * g a := by nsa_ring
        rw [ha, hb, sub_sub_sub_cancel_right]
      rw [← hcancel]; nsa_ring
    rw [hnum, div_eq_mul_inv, div_eq_mul_inv]
    dsimp only [qf, qg]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    nsa_ring
  rw [hquot]
  have hden_fin : Finite (g (a + dx) * g a) := finite_mul hgadx_fin hga
  have hden_ne : st (g (a + dx) * g a) ≠ 0 := by
    rw [st_mul hgadx_fin hga, hst_gadx]
    intro h0
    rcases (R.lt_trichotomy 0 (st (g a))) with hpos | heq | hneg
    · exact R.lt_irrefl 0 (h0 ▸ R.mul_pos hpos hpos)
    · exact hga_ne heq.symm
    · have hnp : 0 < (-st (g a)) * (-st (g a)) :=
        R.mul_pos (by have := R.neg_lt_neg hneg; rwa [R.neg_zero] at this)
                  (by have := R.neg_lt_neg hneg; rwa [R.neg_zero] at this)
      rw [R.neg_mul, R.mul_neg, R.neg_neg, h0] at hnp
      exact R.lt_irrefl 0 hnp
  rw [st_div (finite_sub (finite_mul hqf_fin hga) (finite_mul hfa hqg_fin)) hden_fin hden_ne]
  rw [st_sub (finite_mul hqf_fin hga) (finite_mul hfa hqg_fin),
      st_mul hqf_fin hga, st_mul hfa hqg_fin, st_mul hgadx_fin hga,
      hst_qf, hst_qg, hst_gadx]

theorem hasNSADerivAt_comp {f g : *ℝ → *ℝ} {a : *ℝ} {L M : R}
    (hf_fin : ∀ dy, Infinitesimal dy → dy ≠ 0 → Finite ((f (g a + dy) - f (g a)) / dy))
    (hg_fin : ∀ dx, Infinitesimal dx → dx ≠ 0 → Finite ((g (a + dx) - g a) / dx))
    (hf : HasNSADerivAt f (g a) L) (hg : HasNSADerivAt g a M) :
    HasNSADerivAt (fun x => f (g x)) a (L * M) := by
  intro dx hdx hdx_ne
  let dy := g (a + dx) - g a
  let qg := dy / dx
  have hqg_fin : Finite qg := hg_fin dx hdx hdx_ne
  have hst_qg : st qg = M := hg dx hdx hdx_ne
  by_cases hdy0 : dy = 0
  · have hga_eq : g (a + dx) = g a := by
      have : g (a + dx) - g a = 0 := hdy0
      have := congrArg (fun t => t + g a) this
      rwa [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, zero_add] at this
    have hqg0 : qg = 0 := by dsimp only [qg]; rw [hdy0, div_eq_mul_inv, zero_mul]
    have hM0 : M = 0 := by rw [← hst_qg, hqg0, st_zero]
    dsimp only; rw [hga_eq, sub_self, div_eq_mul_inv, zero_mul, st_zero, hM0, R.mul_zero]
  · have hdy_inf : Infinitesimal dy := by
      have heq : dy = qg * dx := by
        dsimp only [qg]; rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel hdx_ne, mul_one]
      rw [heq]; inf_zero
    have hqf_fin : Finite ((f (g a + dy) - f (g a)) / dy) := hf_fin dy hdy_inf hdy0
    have hst_qf : st ((f (g a + dy) - f (g a)) / dy) = L := hf dy hdy_inf hdy0
    have hga_add : g (a + dx) = g a + dy := by
      dsimp only [dy]; rw [sub_eq_add_neg, add_comm (g a) _, add_assoc, neg_add_cancel, add_zero]
    have hquot : (f (g (a + dx)) - f (g a)) / dx =
        ((f (g a + dy) - f (g a)) / dy) * qg := by
      rw [hga_add]
      dsimp only [qg]
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
          ← mul_assoc (inv dy) dy (inv dx), inv_mul_cancel hdy0, one_mul]
    rw [hquot, st_mul hqf_fin hqg_fin, hst_qf, hst_qg]

/-- Fermat's Interior Extremum Lemma (NSA proof: 8 lines via ±eps). -/
theorem fermat_interior_extremum (f : R → R) (a b c L : R)
    (hac : a < c) (hcb : c < b)
    (hmax : ∀ x : R, a ≤ x → x ≤ b → f x ≤ f c)
    (hderiv : HasNSADerivAt (starExt f) (ofReal c) L) : L = 0 := by
  have heps_ne : eps ≠ 0 := fun h => lt_irrefl 0 (h ▸ eps_pos)
  have hneps_ne : -eps ≠ 0 := fun h => lt_irrefl 0 (by
    have := neg_lt_neg eps_pos; rw [neg_zero, h] at this; exact this)
  have hR_le : L ≤ 0 := by
    have h1 : ofReal a ≤ ofReal c + eps :=
      le_of_lt (lt_trans (ofReal_lt_ofReal hac) (by
        have := add_lt_add_left eps_pos (ofReal c); rwa [add_zero] at this))
    have h2 : ofReal c + eps ≤ ofReal b := by
      have hcb_pos : 0 < b - c := R.sub_pos.mpr hcb
      have heps_lt := eps_lt_ofReal (b - c) hcb_pos
      have := add_lt_add_left heps_lt (ofReal c)
      rw [← ofReal_add] at this
      have hcb_eq : c + (b - c) = b := by rw [R.sub_eq_add_neg, R.add_comm b (-c), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
      rw [hcb_eq] at this
      exact le_of_lt this
    -- By transfer on mk: ofReal c + eps = mk (fun k => c + 1/(k+1))
    have hle_f : starExt f (ofReal c + eps) ≤ starExt f (ofReal c) := by
      have hc_lt : ∃ N : Nat, ∀ k : Nat, N ≤ k → c + (1 : R) / R.ofNat (k + 1) ≤ b := by
        obtain ⟨N, hN⟩ := R.archimedean_inv (R.sub_pos.mpr hcb)
        refine ⟨N, fun k hk => ?_⟩
        have hk_le : R.ofNat (N + 1) ≤ R.ofNat (k + 1) := R.ofNat_le_ofNat (by omega)
        have hposN : 0 < R.ofNat (N + 1) := R.ofNat_lt_ofNat (Nat.zero_lt_succ N)
        have hinv_le : (1 : R) / R.ofNat (k + 1) ≤ R.inv (R.ofNat (N + 1)) := by
          rw [R.div_eq_mul_inv, R.one_mul]; exact R.inv_le_inv_of_le hposN hk_le
        have hlt : (1 : R) / R.ofNat (k + 1) < b - c := R.lt_of_le_of_lt hinv_le hN
        have := R.add_le_add_left (R.le_of_lt hlt) c
        have hcb_eq : c + (b - c) = b := by rw [R.sub_eq_add_neg, R.add_comm b (-c), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
        rwa [hcb_eq] at this
      obtain ⟨N, hN⟩ := hc_lt
      change mk (fun k => f (c + (1 : R) / R.ofNat (k + 1))) ≤ ofReal (f c)
      apply Ultrafilter.U_upward (Ultrafilter.U_cofinite ⟨N, hN⟩)
      intro k hk
      apply hmax
      · have hpos : 0 < (1 : R) / R.ofNat (k + 1) := by
          rw [R.div_eq_mul_inv, R.one_mul]
          exact R.inv_pos (R.ofNat_lt_ofNat (Nat.zero_lt_succ k))
        exact R.le_of_lt (R.lt_trans hac (by have := R.add_lt_add_left hpos c; rwa [R.add_zero] at this))
      · exact hk
    have hnum_le : starExt f (ofReal c + eps) - starExt f (ofReal c) ≤ 0 := by
      have := add_le_add_right hle_f (-starExt f (ofReal c))
      rwa [add_neg_cancel, ← sub_eq_add_neg] at this
    have hq_le : (starExt f (ofReal c + eps) - starExt f (ofReal c)) / eps ≤ 0 := by
      rw [div_eq_mul_inv]
      have hinv_pos : 0 < inv eps := by
        apply not_le.mp; intro hle
        have h1 := mul_le_mul_of_nonneg_left hle (le_of_lt eps_pos)
        rw [mul_inv_cancel heps_ne, mul_zero] at h1
        exact lt_irrefl 0 (lt_of_lt_of_le (ofReal_lt_ofReal R.zero_lt_one) h1)
      have h1 : 0 ≤ -(starExt f (ofReal c + eps) - starExt f (ofReal c)) := by
        have h0 := neg_le_neg hnum_le; rw [neg_zero] at h0; exact h0
      have h2 := mul_nonneg h1 (le_of_lt hinv_pos)
      rw [neg_mul] at h2
      have h3 := neg_le_neg h2; rwa [neg_neg, neg_zero] at h3
    rw [← hderiv eps eps_infinitesimal heps_ne]
    exact st_nonpos hq_le
  have hL_ge : 0 ≤ L := by
    have hle_f : starExt f (ofReal c + -eps) ≤ starExt f (ofReal c) := by
      have hc_gt : ∃ N : Nat, ∀ k : Nat, N ≤ k → a ≤ c + -((1 : R) / R.ofNat (k + 1)) := by
        obtain ⟨N, hN⟩ := R.archimedean_inv (R.sub_pos.mpr hac)
        refine ⟨N, fun k hk => ?_⟩
        have hk_le : R.ofNat (N + 1) ≤ R.ofNat (k + 1) := R.ofNat_le_ofNat (by omega)
        have hposN : 0 < R.ofNat (N + 1) := R.ofNat_lt_ofNat (Nat.zero_lt_succ N)
        have hinv_le : (1 : R) / R.ofNat (k + 1) ≤ R.inv (R.ofNat (N + 1)) := by
          rw [R.div_eq_mul_inv, R.one_mul]; exact R.inv_le_inv_of_le hposN hk_le
        have hlt : (1 : R) / R.ofNat (k + 1) < c - a := R.lt_of_le_of_lt hinv_le hN
        have h1 := R.neg_le_neg (R.le_of_lt hlt)
        have h2 := R.add_le_add_left h1 c
        have hca_eq : c + -(c - a) = a := by rw [R.sub_eq_add_neg, R.neg_add, R.neg_neg, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
        rwa [hca_eq] at h2
      obtain ⟨N, hN⟩ := hc_gt
      change mk (fun k => f (c + -((1 : R) / R.ofNat (k + 1)))) ≤ ofReal (f c)
      apply Ultrafilter.U_upward (Ultrafilter.U_cofinite ⟨N, hN⟩)
      intro k hk
      apply hmax _ hk
      have hpos : 0 < (1 : R) / R.ofNat (k + 1) := by
        rw [R.div_eq_mul_inv, R.one_mul]
        exact R.inv_pos (R.ofNat_lt_ofNat (Nat.zero_lt_succ k))
      have hneg : -((1 : R) / R.ofNat (k + 1)) < 0 := by
        have := R.neg_lt_neg hpos; rwa [R.neg_zero] at this
      exact R.le_of_lt (R.lt_trans (by have := R.add_lt_add_left hneg c; rwa [R.add_zero] at this) hcb)
    have hnum_nn : 0 ≤ -(starExt f (ofReal c + -eps) - starExt f (ofReal c)) := by
      have h1 : starExt f (ofReal c + -eps) - starExt f (ofReal c) ≤ 0 := by
        have := add_le_add_right hle_f (-starExt f (ofReal c))
        rwa [add_neg_cancel, ← sub_eq_add_neg] at this
      have h2 := neg_le_neg h1; rw [neg_zero] at h2; exact h2
    have hq_ge : 0 ≤ (starExt f (ofReal c + -eps) - starExt f (ofReal c)) / (-eps) := by
      rw [div_eq_mul_inv]
      have hinv_neg : 0 < inv eps := by
        apply not_le.mp; intro hle
        have h1 := mul_le_mul_of_nonneg_left hle (le_of_lt eps_pos)
        rw [mul_inv_cancel heps_ne, mul_zero] at h1
        exact lt_irrefl 0 (lt_of_lt_of_le (ofReal_lt_ofReal R.zero_lt_one) h1)
      have hinv_eq : inv (-eps) = -inv eps := by
        have hpr : (-eps) * (-inv eps) = 1 := by
          rw [neg_mul, mul_neg, neg_neg, mul_inv_cancel heps_ne]
        have := congrArg (fun t => inv (-eps) * t) hpr
        rw [← mul_assoc, inv_mul_cancel hneps_ne, one_mul, mul_one] at this
        exact this.symm
      rw [hinv_eq, mul_neg, ← neg_mul]
      exact mul_nonneg hnum_nn (le_of_lt hinv_neg)
    rw [← hderiv (-eps) (infinitesimal_neg eps_infinitesimal) hneps_ne]
    exact st_nonneg hq_ge
  exact R.le_antisymm hR_le hL_ge

theorem fermat_interior_min (f : R → R) (a b c L : R)
    (hac : a < c) (hcb : c < b)
    (hmin : ∀ x : R, a ≤ x → x ≤ b → f c ≤ f x)
    (hderiv : HasNSADerivAt (starExt f) (ofReal c) L) : L = 0 := by
  have hmax : ∀ x : R, a ≤ x → x ≤ b → -f x ≤ -f c :=
    fun x h1 h2 => R.neg_le_neg (hmin x h1 h2)
  have hstar_neg : ∀ y : *ℝ, starExt (fun x => -f x) y = -(starExt f y) := by
    intro y; induction y using Quotient.ind with | _ g => rfl
  have hderiv_neg : HasNSADerivAt (starExt (fun x => -f x)) (ofReal c) (-L) := by
    intro dx hdx hdx_ne
    rw [hstar_neg, hstar_neg]
    have h1 : (-starExt f (ofReal c + dx) - -starExt f (ofReal c)) / dx =
        -((starExt f (ofReal c + dx) - starExt f (ofReal c)) / dx) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]; nsa_ring
    rw [h1]
    by_cases hfin : Finite ((starExt f (ofReal c + dx) - starExt f (ofReal c)) / dx)
    · rw [st_neg hfin, hderiv dx hdx hdx_ne]
    · have hnfin : ¬ Finite (-((starExt f (ofReal c + dx) - starExt f (ofReal c)) / dx)) := by
        intro hn; apply hfin
        have := finite_neg hn; rwa [neg_neg] at this
      have hst1 : st ((starExt f (ofReal c + dx) - starExt f (ofReal c)) / dx) = 0 := by
        unfold st; rw [dite_eq_right hfin]
      have hst2 : st (-((starExt f (ofReal c + dx) - starExt f (ofReal c)) / dx)) = 0 := by
        unfold st; rw [dite_eq_right hnfin]
      rw [hst2, ← hderiv dx hdx hdx_ne, hst1, R.neg_zero]
  have hneg0 := fermat_interior_extremum (fun x => -f x) a b c (-L) hac hcb hmax hderiv_neg
  have h1 : -(-L) = -0 := congrArg (fun t : R => -t) hneg0
  rwa [R.neg_neg, R.neg_zero] at h1

/-- Rolle's Theorem (NSA proof via EVT + Fermat's Interior Extremum Lemma). -/
theorem nsa_rolle (f : R → R) (a b : R) (hab : a < b) (heq : f a = f b)
    (hcont : ∀ r : R, a ≤ r → r ≤ b → NSAContinuousAt (starExt f) (ofReal r))
    (hdiff : ∀ c : R, a < c → c < b → ∃ L : R, HasNSADerivAt (starExt f) (ofReal c) L) :
    ∃ c : R, a < c ∧ c < b ∧ HasNSADerivAt (starExt f) (ofReal c) 0 := by
  obtain ⟨cmax, hac_max, hcb_max, hmax⟩ := nsa_evt f a b hab hcont
  obtain ⟨cmin, hac_min, hcb_min, hmin⟩ := nsa_evt_min f a b hab hcont
  by_cases hmax_int : a < cmax ∧ cmax < b
  · obtain ⟨L, hL⟩ := hdiff cmax hmax_int.1 hmax_int.2
    have hL0 := fermat_interior_extremum f a b cmax L hmax_int.1 hmax_int.2 hmax hL
    exact ⟨cmax, hmax_int.1, hmax_int.2, hL0 ▸ hL⟩
  · by_cases hmin_int : a < cmin ∧ cmin < b
    · obtain ⟨L, hL⟩ := hdiff cmin hmin_int.1 hmin_int.2
      have hL0 := fermat_interior_min f a b cmin L hmin_int.1 hmin_int.2 hmin hL
      exact ⟨cmin, hmin_int.1, hmin_int.2, hL0 ▸ hL⟩
    · -- Both cmax and cmin are endpoints, so f is constant on [a, b]
      have hfcmax : f cmax = f a := by
        rcases hac_max with hlt1 | heq1
        · have hcb_eq : cmax = b := by
            rcases hcb_max with hlt2 | heq2
            · exact absurd ⟨hlt1, hlt2⟩ hmax_int
            · exact heq2
          rw [hcb_eq, heq]
        · rw [← heq1]
      have hfcmin : f cmin = f a := by
        rcases hac_min with hlt1 | heq1
        · have hcb_eq : cmin = b := by
            rcases hcb_min with hlt2 | heq2
            · exact absurd ⟨hlt1, hlt2⟩ hmin_int
            · exact heq2
          rw [hcb_eq, heq]
        · rw [← heq1]
      let mid : R := (a + b) * R.ofQ Q.half
      have hmid_gt : a < mid := by
        have h1 := R.sub_pos.mpr hab
        have h2 : 0 < (b - a) * R.ofQ Q.half := R.mul_pos h1 R.ofQ_half_pos
        have heq_m : mid - a = (b - a) * R.ofQ Q.half := by
          dsimp only [mid]
          conv => lhs; arg 2; rw [← R.mul_half_add_mul_half a]
          nsa_ring
        exact R.sub_pos.mp (heq_m ▸ h2)
      have hmid_lt : mid < b := by
        have h1 := R.sub_pos.mpr hab
        have h2 : 0 < (b - a) * R.ofQ Q.half := R.mul_pos h1 R.ofQ_half_pos
        have heq_m : b - mid = (b - a) * R.ofQ Q.half := by
          dsimp only [mid]
          conv => lhs; arg 1; rw [← R.mul_half_add_mul_half b]
          nsa_ring
        exact R.sub_pos.mp (heq_m ▸ h2)
      obtain ⟨L, hL⟩ := hdiff mid hmid_gt hmid_lt
      have hmax_mid : ∀ x : R, a ≤ x → x ≤ b → f x ≤ f mid := fun x hx1 hx2 => by
        have hx_le : f x ≤ f a := hfcmax ▸ hmax x hx1 hx2
        have ha_le : f a ≤ f mid := hfcmin ▸ hmin mid (R.le_of_lt hmid_gt) (R.le_of_lt hmid_lt)
        exact R.le_trans hx_le ha_le
      have hL0 := fermat_interior_extremum f a b mid L hmid_gt hmid_lt hmax_mid hL
      exact ⟨mid, hmid_gt, hmid_lt, hL0 ▸ hL⟩

/-- Lagrange Mean Value Theorem (NSA proof via Rolle's Theorem). -/
theorem nsa_mvt (f : R → R) (a b : R) (hab : a < b)
    (hcont : ∀ r : R, a ≤ r → r ≤ b → NSAContinuousAt (starExt f) (ofReal r))
    (hdiff : ∀ c : R, a < c → c < b → ∃ L : R, NSADiffAt (starExt f) (ofReal c) L) :
    ∃ c : R, a < c ∧ c < b ∧ HasNSADerivAt (starExt f) (ofReal c) ((f b - f a) / (b - a)) := by
  let m : R := (f b - f a) / (b - a)
  let g : R → R := fun x => f x - f a - m * (x - a)
  have hg_star : ∀ y : *ℝ, starExt g y = starExt f y - ofReal (f a) - ofReal m * (y - ofReal a) := by
    intro y; induction y using Quotient.ind with | _ h => rfl
  have hg_cont : ∀ r : R, a ≤ r → r ≤ b → NSAContinuousAt (starExt g) (ofReal r) := by
    intro r har hrb x hx
    rw [hg_star x, hg_star (ofReal r)]
    have hfx := hcont r har hrb x hx
    have hsub1 : starExt f x - ofReal (f a) ≈ starExt f (ofReal r) - ofReal (f a) :=
      infClose_sub hfx (infClose_refl _)
    have hsub2 : x - ofReal a ≈ ofReal r - ofReal a :=
      infClose_sub hx (infClose_refl _)
    have hmul : ofReal m * (x - ofReal a) ≈ ofReal m * (ofReal r - ofReal a) :=
      infClose_mul (finite_ofReal m) (finite_sub (finite_ofReal r) (finite_ofReal a))
        (infClose_refl _) hsub2
    exact infClose_sub hsub1 hmul
  have hg_eq : g a = g b := by
    dsimp only [g, m]
    have hne : b - a ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ R.sub_pos.mpr hab)
    rw [R.sub_self, R.sub_self, R.mul_zero, R.sub_self]
    rw [R.div_eq_mul_inv, R.mul_assoc, R.inv_mul_cancel hne, R.mul_one, R.sub_self]
  have hg_diff : ∀ c : R, a < c → c < b → ∃ L : R, HasNSADerivAt (starExt g) (ofReal c) L := by
    intro c hac hcb
    obtain ⟨L, hL⟩ := hdiff c hac hcb
    refine ⟨L - m, ?_⟩
    intro dx hdx hdx_ne
    rw [hg_star (ofReal c + dx), hg_star (ofReal c)]
    have hnum : (starExt f (ofReal c + dx) - ofReal (f a) - ofReal m * (ofReal c + dx - ofReal a)) -
        (starExt f (ofReal c) - ofReal (f a) - ofReal m * (ofReal c - ofReal a)) =
        (starExt f (ofReal c + dx) - starExt f (ofReal c)) - ofReal m * dx := by
      rw [sub_sub_sub_swap, sub_sub_sub_cancel_right]
      congr 1
      rw [sub_eq_iff_eq_add, ← left_distrib]
      congr 1
      rw [sub_eq_iff_eq_add]
      nsa_ring
    rw [hnum, sub_eq_add_neg, div_eq_mul_inv, right_distrib, neg_mul, ← div_eq_mul_inv,
        mul_assoc (ofReal m) dx (inv dx), mul_inv_cancel hdx_ne, mul_one, ← sub_eq_add_neg]
    rw [st_sub (hL.2 dx hdx hdx_ne) (finite_ofReal m), st_ofReal, hL.1 dx hdx hdx_ne]
  obtain ⟨c, hac, hcb, hc_rolle⟩ := nsa_rolle g a b hab hg_eq hg_cont hg_diff
  refine ⟨c, hac, hcb, ?_⟩
  obtain ⟨L, hL⟩ := hdiff c hac hcb
  have hL_eq : L - m = 0 := by
    have heq_val : ∀ dx, Infinitesimal dx → dx ≠ 0 →
        st ((starExt g (ofReal c + dx) - starExt g (ofReal c)) / dx) = L - m := by
      intro dx hdx hdx_ne
      rw [hg_star (ofReal c + dx), hg_star (ofReal c)]
      have hnum : (starExt f (ofReal c + dx) - ofReal (f a) - ofReal m * (ofReal c + dx - ofReal a)) -
          (starExt f (ofReal c) - ofReal (f a) - ofReal m * (ofReal c - ofReal a)) =
          (starExt f (ofReal c + dx) - starExt f (ofReal c)) - ofReal m * dx := by
        rw [sub_sub_sub_swap, sub_sub_sub_cancel_right]
        congr 1
        rw [sub_eq_iff_eq_add, ← left_distrib]
        congr 1
        rw [sub_eq_iff_eq_add]
        nsa_ring
      rw [hnum, sub_eq_add_neg, div_eq_mul_inv, right_distrib, neg_mul, ← div_eq_mul_inv,
          mul_assoc (ofReal m) dx (inv dx), mul_inv_cancel hdx_ne, mul_one, ← sub_eq_add_neg]
      rw [st_sub (hL.2 dx hdx hdx_ne) (finite_ofReal m), st_ofReal, hL.1 dx hdx hdx_ne]
    have h1 := heq_val eps eps_infinitesimal (fun h => lt_irrefl 0 (h ▸ eps_pos))
    have h2 := hc_rolle eps eps_infinitesimal (fun h => lt_irrefl 0 (h ▸ eps_pos))
    exact h1.symm.trans h2
  have hLm : L = m := by
    have := congrArg (fun t => t + m) hL_eq
    rwa [R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero, R.zero_add] at this
  have hm_eq : (f b - f a) / (b - a) = m := rfl
  rw [hm_eq, ← hLm]; exact hL.1

/-- Positive derivative on `(a, b)` implies strictly increasing on `[a, b]`. -/
theorem deriv_pos_mono (f : R → R) (a b : R)
    (hcont : ∀ r : R, a ≤ r → r ≤ b → NSAContinuousAt (starExt f) (ofReal r))
    (hpos : ∀ c : R, a < c → c < b → ∃ L : R, 0 < L ∧ NSADiffAt (starExt f) (ofReal c) L) :
    ∀ x y : R, a ≤ x → x < y → y ≤ b → f x < f y := by
  intro x y hax hxy hyb
  have hcont_xy : ∀ r : R, x ≤ r → r ≤ y → NSAContinuousAt (starExt f) (ofReal r) :=
    fun r hxr hry => hcont r (R.le_trans hax hxr) (R.le_trans hry hyb)
  have hdiff_xy : ∀ c : R, x < c → c < y → ∃ L : R, NSADiffAt (starExt f) (ofReal c) L :=
    fun c hxc hcy =>
      let ⟨L, _, hL⟩ := hpos c (R.lt_of_le_of_lt hax hxc) (R.lt_of_lt_of_le hcy hyb)
      ⟨L, hL⟩
  obtain ⟨c, hxc, hcy, hc_deriv⟩ := nsa_mvt f x y hxy hcont_xy hdiff_xy
  obtain ⟨L, hL_pos, hL_diff⟩ := hpos c (R.lt_of_le_of_lt hax hxc) (R.lt_of_lt_of_le hcy hyb)
  have hslope_eq : (f y - f x) / (y - x) = L := by
    have h1 := hc_deriv eps eps_infinitesimal (fun h => lt_irrefl 0 (h ▸ eps_pos))
    have h2 := hL_diff.1 eps eps_infinitesimal (fun h => lt_irrefl 0 (h ▸ eps_pos))
    exact h1.symm.trans h2
  have hyx_pos : 0 < y - x := R.sub_pos.mpr hxy
  have hfyx_pos : 0 < f y - f x := by
    have h1 : 0 < ((f y - f x) / (y - x)) * (y - x) := R.mul_pos (hslope_eq ▸ hL_pos) hyx_pos
    have hne : y - x ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hyx_pos)
    rwa [R.div_eq_mul_inv, R.mul_assoc, R.inv_mul_cancel hne, R.mul_one] at h1
  exact R.sub_pos.mp hfyx_pos

end Hyperreal
end PureNSA


-- ============================================================================
-- Part 11: NSA Integration (Hyperfinite Riemann Sums & Fundamental Theorem)
-- ============================================================================

namespace PureNSA
namespace Hyperreal

/-- Finite sum `∑_{i=0}^{n-1} g(i)` on `R`. -/
def rsum (g : Nat → R) : Nat → R
  | 0 => 0
  | n + 1 => rsum g n + g n

theorem rsum_add (g h : Nat → R) : ∀ n : Nat,
    rsum (fun i => g i + h i) n = rsum g n + rsum h n
  | 0 => by unfold rsum; nsa_ring
  | n + 1 => by
    unfold rsum
    rw [rsum_add g h n]
    nsa_ring

theorem rsum_smul (c : R) (g : Nat → R) : ∀ n : Nat,
    rsum (fun i => c * g i) n = c * rsum g n
  | 0 => by unfold rsum; nsa_ring
  | n + 1 => by
    unfold rsum
    rw [rsum_smul c g n]
    nsa_ring

theorem rsum_const (c : R) : ∀ n : Nat, rsum (fun _ => c) n = R.ofNat n * c
  | 0 => by unfold rsum; change 0 = 0 * c; nsa_ring
  | n + 1 => by
    unfold rsum
    rw [rsum_const c n, R.ofNat_add]
    have h1 : R.ofNat 1 = 1 := rfl
    rw [h1]; nsa_ring

theorem rsum_sub (g h : Nat → R) : ∀ n : Nat,
    rsum (fun i => g i - h i) n = rsum g n - rsum h n
  | 0 => by unfold rsum; nsa_ring
  | n + 1 => by
    unfold rsum
    rw [rsum_sub g h n, R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add,
        R.add_assoc (rsum g n), R.add_left_comm (-rsum h n) (g n) (-h n), ← R.add_assoc]

theorem rsum_abs_le (g : Nat → R) : ∀ n : Nat,
    R.rabs (rsum g n) ≤ rsum (fun i => R.rabs (g i)) n
  | 0 => by unfold rsum; rw [R.rabs_zero]; exact R.le_refl 0
  | n + 1 => by
    unfold rsum
    exact R.le_trans (R.rabs_add_le (rsum g n) (g n))
      (R.add_le_add_right (rsum_abs_le g n) (R.rabs (g n)))

theorem rsum_le_rsum {g h : Nat → R} : ∀ n : Nat,
    (∀ i : Nat, i < n → g i ≤ h i) → rsum g n ≤ rsum h n
  | 0, _ => R.le_refl 0
  | n + 1, hle => by
    unfold rsum
    exact R.add_le_add (rsum_le_rsum n (fun i hi => hle i (Nat.lt_trans hi (Nat.lt_succ_self n))))
      (hle n (Nat.lt_succ_self n))

theorem rsum_telescope (g : Nat → R) : ∀ n : Nat,
    rsum (fun i => g (i + 1) - g i) n = g n - g 0
  | 0 => by unfold rsum; rw [R.sub_self]
  | n + 1 => by
    unfold rsum
    rw [rsum_telescope g n, R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg,
        R.add_assoc (g n) (-g 0) (g (n + 1) + -g n),
        R.add_comm (-g 0) (g (n + 1) + -g n),
        R.add_assoc (g (n + 1)) (-g n) (-g 0),
        ← R.add_assoc (g n) (g (n + 1)) (-g n + -g 0),
        R.add_comm (g n) (g (n + 1)),
        R.add_assoc (g (n + 1)) (g n) (-g n + -g 0),
        ← R.add_assoc (g n) (-g n) (-g 0),
        R.add_neg_cancel, R.zero_add]

/-- Finite `(n + 1)`-point left Riemann sum of `f` on `[a, b]`. -/
noncomputable def riemannSum (f : R → R) (a b : R) (n : Nat) : R :=
  rsum (fun i => f (gridPt a b n i)) (n + 1) * ((b - a) / R.ofNat (n + 1))

private theorem hyperRiemannSum_resp (f : R → R) (a b : R) {φ ψ : Nat → Nat} (h : HypNatEquiv φ ψ) :
    HypEquiv (fun k => riemannSum f a b (φ k)) (fun k => riemannSum f a b (ψ k)) :=
  Ultrafilter.U_upward h (fun _ hk => congrArg (riemannSum f a b) hk)

/-- Hyperfinite Riemann sum evaluated at hypernatural `N : Hypernat`. -/
noncomputable def hyperRiemannSum (f : R → R) (a b : R) : Hypernat → *ℝ :=
  Quotient.lift (fun φ => mk (fun k => riemannSum f a b (φ k)))
    (fun _ _ h => Quotient.sound (hyperRiemannSum_resp f a b h))

/-- NSA definite integral of `f` on `[a, b]` as the standard part of the hyperfinite Riemann sum. -/
noncomputable def nsaIntegral (f : R → R) (a b : R) : R :=
  st (hyperRiemannSum f a b Hypernat.omega)

theorem riemannSum_add (f g : R → R) (a b : R) (n : Nat) :
    riemannSum (fun x => f x + g x) a b n = riemannSum f a b n + riemannSum g a b n := by
  unfold riemannSum
  rw [rsum_add (fun i => f (gridPt a b n i)) (fun i => g (gridPt a b n i)) (n + 1)]
  nsa_ring

theorem riemannSum_smul (c : R) (f : R → R) (a b : R) (n : Nat) :
    riemannSum (fun x => c * f x) a b n = c * riemannSum f a b n := by
  unfold riemannSum
  rw [rsum_smul c (fun i => f (gridPt a b n i)) (n + 1)]
  nsa_ring


private theorem r_nat_mul_div_cancel (c d n : R) (hn : n ≠ 0) : (n * c) * (d / n) = c * d := by
  rw [R.div_eq_mul_inv]
  calc (n * c) * (d * R.inv n) = c * d * (n * R.inv n) := by nsa_ring
    _ = c * d * 1 := by rw [R.mul_inv_cancel hn]
    _ = c * d := R.mul_one _

theorem riemannSum_const (c a b : R) (n : Nat) :
    riemannSum (fun _ => c) a b n = c * (b - a) := by
  unfold riemannSum
  rw [rsum_const c (n + 1)]
  have hne : R.ofNat (n + 1) ≠ 0 := fun h => by
    have := R.ofNat_lt_ofNat (Nat.zero_lt_succ n)
    rw [h] at this; exact R.lt_irrefl 0 this
  exact r_nat_mul_div_cancel c (b - a) (R.ofNat (n + 1)) hne

theorem hyperRiemannSum_add (f g : R → R) (a b : R) (N : Hypernat) :
    hyperRiemannSum (fun x => f x + g x) a b N =
      hyperRiemannSum f a b N + hyperRiemannSum g a b N := by
  induction N using Quotient.ind with
  | _ φ =>
    change mk (fun k => riemannSum (fun x => f x + g x) a b (φ k)) =
      mk (fun k => riemannSum f a b (φ k) + riemannSum g a b (φ k))
    apply Quotient.sound
    exact Ultrafilter.U_upward Ultrafilter.U_univ_mem (fun k _ => riemannSum_add f g a b (φ k))

theorem hyperRiemannSum_smul (c : R) (f : R → R) (a b : R) (N : Hypernat) :
    hyperRiemannSum (fun x => c * f x) a b N =
      ofReal c * hyperRiemannSum f a b N := by
  induction N using Quotient.ind with
  | _ φ =>
    change mk (fun k => riemannSum (fun x => c * f x) a b (φ k)) =
      mk (fun k => c * riemannSum f a b (φ k))
    apply Quotient.sound
    exact Ultrafilter.U_upward Ultrafilter.U_univ_mem (fun k _ => riemannSum_smul c f a b (φ k))

theorem hyperRiemannSum_bounded (f : R → R) (a b M : R) (hab : a ≤ b)
    (hM : ∀ x : R, a ≤ x → x ≤ b → R.rabs (f x) ≤ M) (N : Hypernat) :
    habs (hyperRiemannSum f a b N) ≤ ofReal (M * (b - a)) := by
  induction N using Quotient.ind with
  | _ φ =>
    change habs (mk (fun k => riemannSum f a b (φ k))) ≤ ofReal (M * (b - a))
    rw [habs_mk]
    apply Ultrafilter.U_upward Ultrafilter.U_univ_mem
    intro k _
    dsimp only
    unfold riemannSum
    have hpos_k : 0 < R.ofNat (φ k + 1) := R.ofNat_lt_ofNat (Nat.zero_lt_succ (φ k))
    have hdx_nn : 0 ≤ (b - a) / R.ofNat (φ k + 1) :=
      R.mul_nonneg (R.sub_nonneg.mpr hab) (R.le_of_lt (R.inv_pos hpos_k))
    rw [R.rabs_mul, R.rabs_of_nonneg hdx_nn]
    have hsum_le : R.rabs (rsum (fun i => f (gridPt a b (φ k) i)) (φ k + 1)) ≤
        R.ofNat (φ k + 1) * M := by
      have h1 := rsum_abs_le (fun i => f (gridPt a b (φ k) i)) (φ k + 1)
      have h2 : rsum (fun i => R.rabs (f (gridPt a b (φ k) i))) (φ k + 1) ≤
          rsum (fun _ => M) (φ k + 1) := by
        apply rsum_le_rsum
        intro i hi
        have hgb := gridPt_bounds hab (φ k) i (Nat.le_of_lt hi)
        exact hM (gridPt a b (φ k) i) hgb.1 hgb.2
      rw [rsum_const] at h2
      exact R.le_trans h1 h2
    have h3 := R.mul_le_mul_of_nonneg_right hsum_le hdx_nn
    have hne : R.ofNat (φ k + 1) ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hpos_k)
    have hcancel : (R.ofNat (φ k + 1) * M) * ((b - a) / R.ofNat (φ k + 1)) = M * (b - a) :=
      r_nat_mul_div_cancel M (b - a) (R.ofNat (φ k + 1)) hne
    rwa [hcancel] at h3

theorem finite_hyperRiemannSum_of_bounded (f : R → R) (a b M : R) (hab : a ≤ b)
    (hM : ∀ x : R, a ≤ x → x ≤ b → R.rabs (f x) ≤ M) (N : Hypernat) :
    Finite (hyperRiemannSum f a b N) := by
  obtain ⟨m, hm⟩ := R.archimedean (M * (b - a))
  exact ⟨R.ofNat m, lt_of_le_of_lt (hyperRiemannSum_bounded f a b M hab hM N) (ofReal_lt_ofReal hm)⟩

theorem nsaIntegral_add (f g : R → R) (a b Mf Mg : R) (hab : a ≤ b)
    (hf : ∀ x : R, a ≤ x → x ≤ b → R.rabs (f x) ≤ Mf)
    (hg : ∀ x : R, a ≤ x → x ≤ b → R.rabs (g x) ≤ Mg) :
    nsaIntegral (fun x => f x + g x) a b = nsaIntegral f a b + nsaIntegral g a b := by
  unfold nsaIntegral
  rw [hyperRiemannSum_add f g a b Hypernat.omega]
  exact st_add (finite_hyperRiemannSum_of_bounded f a b Mf hab hf Hypernat.omega)
               (finite_hyperRiemannSum_of_bounded g a b Mg hab hg Hypernat.omega)

theorem nsaIntegral_smul (c : R) (f : R → R) (a b M : R) (hab : a ≤ b)
    (hf : ∀ x : R, a ≤ x → x ≤ b → R.rabs (f x) ≤ M) :
    nsaIntegral (fun x => c * f x) a b = c * nsaIntegral f a b := by
  unfold nsaIntegral
  rw [hyperRiemannSum_smul c f a b Hypernat.omega,
      st_mul (finite_ofReal c) (finite_hyperRiemannSum_of_bounded f a b M hab hf Hypernat.omega),
      st_ofReal]

theorem nsaIntegral_const (c a b : R) :
    nsaIntegral (fun _ => c) a b = c * (b - a) := by
  unfold nsaIntegral
  have h1 : hyperRiemannSum (fun _ => c) a b Hypernat.omega = ofReal (c * (b - a)) := by
    change mk (fun k => riemannSum (fun _ => c) a b k) = ofReal (c * (b - a))
    apply Quotient.sound
    exact Ultrafilter.U_upward Ultrafilter.U_univ_mem (fun k _ => riemannSum_const c a b k)
  rw [h1, st_ofReal]

/-- Uniform continuity on a compact interval `[a, b]` from NSA continuity (NSA proof). -/
theorem nsa_uniform_cont_of_cont (f : R → R) (a b : R) (_hab : a ≤ b)
    (hcont : ∀ r : R, a ≤ r → r ≤ b → NSAContinuousAt (starExt f) (ofReal r)) :
    ∀ ε : R, 0 < ε → ∃ δ : R, 0 < δ ∧
      ∀ x y : R, a ≤ x → x ≤ b → a ≤ y → y ≤ b →
        R.rabs (x - y) < δ → R.rabs (f x - f y) < ε := by
  intro ε hε
  apply Classical.byContradiction
  intro hno
  have hstep : ∀ k : Nat, ∃ p : R × R,
      a ≤ p.1 ∧ p.1 ≤ b ∧ a ≤ p.2 ∧ p.2 ≤ b ∧
      R.rabs (p.1 - p.2) < (1 : R) / R.ofNat (k + 1) ∧ ε ≤ R.rabs (f p.1 - f p.2) := by
    intro k
    apply Classical.byContradiction
    intro hnok
    apply hno
    have hpos_k : 0 < (1 : R) / R.ofNat (k + 1) := by
      rw [R.div_eq_mul_inv, R.one_mul]
      exact R.inv_pos (R.ofNat_lt_ofNat (Nat.zero_lt_succ k))
    refine ⟨(1 : R) / R.ofNat (k + 1), hpos_k, fun x y hx1 hx2 hy1 hy2 hxy => ?_⟩
    apply R.not_le.mp
    intro hle
    exact hnok ⟨(x, y), hx1, hx2, hy1, hy2, hxy, hle⟩
  let px : Nat → R := fun k => (Classical.choose (hstep k)).1
  let py : Nat → R := fun k => (Classical.choose (hstep k)).2
  have hpx1 : ∀ k, a ≤ px k := fun k => (Classical.choose_spec (hstep k)).1
  have hpx2 : ∀ k, px k ≤ b := fun k => (Classical.choose_spec (hstep k)).2.1
  have hpy1 : ∀ k, a ≤ py k := fun k => (Classical.choose_spec (hstep k)).2.2.1
  have hpy2 : ∀ k, py k ≤ b := fun k => (Classical.choose_spec (hstep k)).2.2.2.1
  have hdist : ∀ k, R.rabs (px k - py k) < (1 : R) / R.ofNat (k + 1) :=
    fun k => (Classical.choose_spec (hstep k)).2.2.2.2.1
  have herr : ∀ k, ε ≤ R.rabs (f (px k) - f (py k)) :=
    fun k => (Classical.choose_spec (hstep k)).2.2.2.2.2
  let X : *ℝ := mk px
  let Y : *ℝ := mk py
  have hX_ge : ofReal a ≤ X := Ultrafilter.U_upward Ultrafilter.U_univ_mem (fun k _ => hpx1 k)
  have hX_le : X ≤ ofReal b := Ultrafilter.U_upward Ultrafilter.U_univ_mem (fun k _ => hpx2 k)
  have hX_fin : Finite X := by
    obtain ⟨na, hna⟩ := R.archimedean (-a)
    obtain ⟨nb, hnb⟩ := R.archimedean b
    refine ⟨R.ofNat (max na nb), habs_lt.mpr ⟨?_, ?_⟩⟩
    · have h1 : -R.ofNat (max na nb) < a := by
        have hlt : -R.ofNat na < a := by have := R.neg_lt_neg hna; rwa [R.neg_neg] at this
        exact R.lt_of_le_of_lt (R.neg_le_neg (R.ofNat_le_ofNat (Nat.le_max_left na nb))) hlt
      exact lt_of_lt_of_le (ofReal_lt_ofReal h1) hX_ge
    · have h1 : b < R.ofNat (max na nb) :=
        R.lt_of_lt_of_le hnb (R.ofNat_le_ofNat (Nat.le_max_right na nb))
      exact lt_of_le_of_lt hX_le (ofReal_lt_ofReal h1)
  let c : R := st X
  have hc_ge : a ≤ c := by
    have := st_le_of_le (finite_ofReal a) hX_fin hX_ge; rwa [st_ofReal] at this
  have hc_le : c ≤ b := by
    have := st_le_of_le hX_fin (finite_ofReal b) hX_le; rwa [st_ofReal] at this
  have hXY_inf : Infinitesimal (X - Y) := by
    intro η hη
    have hle_eps : habs (X - Y) ≤ eps := by
      change habs (mk (fun k => px k - py k)) ≤ mk (fun k => (1 : R) / R.ofNat (k + 1))
      rw [habs_mk]
      exact Ultrafilter.U_upward Ultrafilter.U_univ_mem (fun k _ => R.le_of_lt (hdist k))
    exact lt_of_le_of_lt hle_eps (eps_lt_ofReal η hη)
  have hX_cl : X ≈ ofReal c := st_spec hX_fin
  have hY_cl : Y ≈ ofReal c := infClose_trans (infClose_symm (infClose_of_sub_infinitesimal hXY_inf)) hX_cl
  have hcont_c := hcont c hc_ge hc_le
  have hfXY : starExt f X ≈ starExt f Y :=
    infClose_trans (hcont_c X hX_cl) (infClose_symm (hcont_c Y hY_cl))
  have hcl_ε := hfXY ε hε
  have hge_ε : ofReal ε ≤ habs (starExt f X - starExt f Y) := by
    change ofReal ε ≤ habs (mk (fun k => f (px k) - f (py k)))
    rw [habs_mk]
    exact Ultrafilter.U_upward Ultrafilter.U_univ_mem (fun k _ => herr k)
  exact lt_irrefl (ofReal ε) (lt_of_le_of_lt hge_ε hcl_ε)

/-- Fundamental Theorem of Calculus (NSA proof via MVT telescoping & uniform continuity). -/
theorem nsa_ftc (F f : R → R) (a b : R) (hab : a < b)
    (hF_cont : ∀ r : R, a ≤ r → r ≤ b → NSAContinuousAt (starExt F) (ofReal r))
    (hF_diff : ∀ c : R, a < c → c < b → NSADiffAt (starExt F) (ofReal c) (f c))
    (hf_cont : ∀ r : R, a ≤ r → r ≤ b → NSAContinuousAt (starExt f) (ofReal r)) :
    nsaIntegral f a b = F b - F a := by
  unfold nsaIntegral
  apply st_eq_of_infClose
  intro ε hε
  have hba_pos : 0 < b - a := R.sub_pos.mpr hab
  have hba_ne : b - a ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hba_pos)
  let ε' : R := (ε * R.ofQ Q.half) / (b - a)
  have hε'_pos : 0 < ε' := R.mul_pos (R.mul_pos hε R.ofQ_half_pos) (R.inv_pos hba_pos)
  obtain ⟨δ, hδ_pos, huc⟩ := nsa_uniform_cont_of_cont f a b (R.le_of_lt hab) hf_cont ε' hε'_pos
  have hδba : 0 < δ / (b - a) := R.mul_pos hδ_pos (R.inv_pos hba_pos)
  obtain ⟨N, hN⟩ := R.archimedean_inv hδba
  have hU_bound : Ultrafilter.U (fun k =>
      R.rabs (riemannSum f a b k - (F b - F a)) ≤ ε * R.ofQ Q.half) := by
    apply Ultrafilter.U_upward (Ultrafilter.U_cofinite ⟨N, fun k hk => hk⟩)
    intro k hk
    have hk_le : R.ofNat (N + 1) ≤ R.ofNat (k + 1) := R.ofNat_le_ofNat (by omega)
    have hposN : 0 < R.ofNat (N + 1) := R.ofNat_lt_ofNat (Nat.zero_lt_succ N)
    have hposk : 0 < R.ofNat (k + 1) := R.ofNat_lt_ofNat (Nat.zero_lt_succ k)
    have hinv_le : R.inv (R.ofNat (k + 1)) ≤ R.inv (R.ofNat (N + 1)) := R.inv_le_inv_of_le hposN hk_le
    have hdx_lt : (b - a) / R.ofNat (k + 1) < δ := by
      have h1 : R.inv (R.ofNat (k + 1)) < δ / (b - a) := R.lt_of_le_of_lt hinv_le hN
      have h2 := R.mul_lt_mul_of_pos_left h1 hba_pos
      rw [R.mul_comm (b - a) (δ / (b - a)), R.div_eq_mul_inv δ (b - a), R.mul_assoc,
          R.inv_mul_cancel hba_ne, R.mul_one] at h2
      exact h2
    have hdx_pos : 0 < (b - a) / R.ofNat (k + 1) := R.mul_pos hba_pos (R.inv_pos hposk)
    have hmvt_step : ∀ i : Nat, i ≤ k →
        ∃ ξ : R, gridPt a b k i < ξ ∧ ξ < gridPt a b k (i + 1) ∧
          F (gridPt a b k (i + 1)) - F (gridPt a b k i) =
            f ξ * ((b - a) / R.ofNat (k + 1)) := by
      intro i hi
      let xi := gridPt a b k i
      let xi1 := gridPt a b k (i + 1)
      have hstep_eq : xi1 - xi = (b - a) / R.ofNat (k + 1) := by
        dsimp only [xi, xi1]; unfold gridPt; rw [R.ofNat_add]
        have h1 : R.ofNat 1 = 1 := rfl
        rw [R.right_distrib, h1, R.one_mul, ← R.add_assoc, R.sub_eq_add_neg,
            R.add_comm (a + R.ofNat i * ((b - a) / R.ofNat (k + 1))) ((b - a) / R.ofNat (k + 1)),
            R.add_assoc, R.add_neg_cancel, R.add_zero]
      have hlt_step : xi < xi1 := R.sub_pos.mp (hstep_eq ▸ hdx_pos)
      have hxi_ge : a ≤ xi := (gridPt_bounds (R.le_of_lt hab) k i (by omega)).1
      have hxi1_le : xi1 ≤ b := (gridPt_bounds (R.le_of_lt hab) k (i + 1) (by omega)).2
      have hF_cont_sub : ∀ r, xi ≤ r → r ≤ xi1 → NSAContinuousAt (starExt F) (ofReal r) :=
        fun r hr1 hr2 => hF_cont r (R.le_trans hxi_ge hr1) (R.le_trans hr2 hxi1_le)
      have hF_diff_sub : ∀ c, xi < c → c < xi1 → ∃ L, NSADiffAt (starExt F) (ofReal c) L :=
        fun c hc1 hc2 =>
          ⟨f c, hF_diff c (R.lt_of_le_of_lt hxi_ge hc1) (R.lt_of_lt_of_le hc2 hxi1_le)⟩
      obtain ⟨ξ, hξ1, hξ2, hξ_deriv⟩ := nsa_mvt F xi xi1 hlt_step hF_cont_sub hF_diff_sub
      have hξ_diff := hF_diff ξ (R.lt_of_le_of_lt hxi_ge hξ1) (R.lt_of_lt_of_le hξ2 hxi1_le)
      have hslope : (F xi1 - F xi) / (xi1 - xi) = f ξ := by
        have h1 := hξ_deriv eps eps_infinitesimal (fun h => lt_irrefl 0 (h ▸ eps_pos))
        have h2 := hξ_diff.1 eps eps_infinitesimal (fun h => lt_irrefl 0 (h ▸ eps_pos))
        exact h1.symm.trans h2
      have hne_step : xi1 - xi ≠ 0 := fun h => R.lt_irrefl 0 (by rw [← hstep_eq, h] at hdx_pos; exact hdx_pos)
      have hF_eq : F xi1 - F xi = f ξ * ((b - a) / R.ofNat (k + 1)) := by
        rw [← hstep_eq, ← hslope, R.div_eq_mul_inv, R.mul_assoc, R.inv_mul_cancel hne_step, R.mul_one]
      exact ⟨ξ, hξ1, hξ2, hF_eq⟩
    let ξs : Nat → R := fun i =>
      @dite R (i ≤ k) (Classical.propDecidable _)
        (fun hi => Classical.choose (hmvt_step i hi)) (fun _ => 0)
    have hξs_spec : ∀ i, i ≤ k →
        gridPt a b k i < ξs i ∧ ξs i < gridPt a b k (i + 1) ∧
          F (gridPt a b k (i + 1)) - F (gridPt a b k i) =
            f (ξs i) * ((b - a) / R.ofNat (k + 1)) := by
      intro i hi
      dsimp only [ξs]
      rw [dite_eq_left hi]
      exact Classical.choose_spec (hmvt_step i hi)
    have hFbFa : F b - F a = rsum (fun i => f (ξs i)) (k + 1) * ((b - a) / R.ofNat (k + 1)) := by
      have htel := rsum_telescope (fun i => F (gridPt a b k i)) (k + 1)
      rw [gridPt_zero, gridPt_end] at htel
      rw [← htel, R.mul_comm (rsum (fun i => f (ξs i)) (k + 1)), ← rsum_smul ((b - a) / R.ofNat (k + 1)) (fun i => f (ξs i)) (k + 1)]
      have hterm : rsum (fun i => F (gridPt a b k (i + 1)) - F (gridPt a b k i)) (k + 1) =
          rsum (fun i => ((b - a) / R.ofNat (k + 1)) * f (ξs i)) (k + 1) := by
        have hdiff_eq : rsum (fun i => F (gridPt a b k (i + 1)) - F (gridPt a b k i)) (k + 1) -
            rsum (fun i => ((b - a) / R.ofNat (k + 1)) * f (ξs i)) (k + 1) = 0 := by
          rw [← rsum_sub]
          have hzero : ∀ n : Nat, n ≤ k + 1 →
              rsum (fun i => (F (gridPt a b k (i + 1)) - F (gridPt a b k i)) -
                ((b - a) / R.ofNat (k + 1)) * f (ξs i)) n = 0 := by
            intro n hn
            induction n with
            | zero => rfl
            | succ m ih =>
              unfold rsum
              rw [ih (by omega)]
              have hm := (hξs_spec m (by omega)).2.2
              rw [hm, R.mul_comm (f (ξs m)), R.sub_self, R.zero_add]
          exact hzero (k + 1) (Nat.le_refl _)
        have := congrArg (fun t => t + rsum (fun i => ((b - a) / R.ofNat (k + 1)) * f (ξs i)) (k + 1)) hdiff_eq
        rwa [R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero, R.zero_add] at this
      rw [hterm]
    rw [hFbFa]
    unfold riemannSum
    have hfactor : rsum (fun i => f (gridPt a b k i)) (k + 1) * ((b - a) / R.ofNat (k + 1)) -
        rsum (fun i => f (ξs i)) (k + 1) * ((b - a) / R.ofNat (k + 1)) =
        rsum (fun i => f (gridPt a b k i) - f (ξs i)) (k + 1) * ((b - a) / R.ofNat (k + 1)) := by
      rw [rsum_sub]; nsa_ring
    rw [hfactor, R.rabs_mul, R.rabs_of_nonneg (R.le_of_lt hdx_pos)]
    have hsum_err : R.rabs (rsum (fun i => f (gridPt a b k i) - f (ξs i)) (k + 1)) ≤
        R.ofNat (k + 1) * ε' := by
      have h1 := rsum_abs_le (fun i => f (gridPt a b k i) - f (ξs i)) (k + 1)
      have h2 : rsum (fun i => R.rabs (f (gridPt a b k i) - f (ξs i))) (k + 1) ≤
          rsum (fun _ => ε') (k + 1) := by
        apply rsum_le_rsum
        intro i hi
        have hsp := hξs_spec i (by omega)
        have hg1 := gridPt_bounds (R.le_of_lt hab) k i (by omega)
        have hg2 := gridPt_bounds (R.le_of_lt hab) k (i + 1) (by omega)
        have hξ_ge : a ≤ ξs i := R.le_trans hg1.1 (R.le_of_lt hsp.1)
        have hξ_le : ξs i ≤ b := R.le_trans (R.le_of_lt hsp.2.1) hg2.2
        have hdist_i : R.rabs (gridPt a b k i - ξs i) < δ := by
          have hneg : gridPt a b k i - ξs i < 0 := by
            have := R.add_lt_add_right hsp.1 (-ξs i)
            rwa [R.add_neg_cancel, ← R.sub_eq_add_neg] at this
          rw [R.rabs_of_neg hneg, R.neg_sub]
          have hstep_eq : gridPt a b k (i + 1) - gridPt a b k i = (b - a) / R.ofNat (k + 1) := by
            unfold gridPt; rw [R.ofNat_add]
            have h1 : R.ofNat 1 = 1 := rfl
            rw [R.right_distrib, h1, R.one_mul, ← R.add_assoc, R.sub_eq_add_neg,
                R.add_comm (a + R.ofNat i * ((b - a) / R.ofNat (k + 1))) ((b - a) / R.ofNat (k + 1)),
                R.add_assoc, R.add_neg_cancel, R.add_zero]
          have hdiff_lt : ξs i - gridPt a b k i < (b - a) / R.ofNat (k + 1) := by
            rw [← hstep_eq]
            exact R.add_lt_add_right hsp.2.1 (-gridPt a b k i)
          exact R.lt_trans hdiff_lt hdx_lt
        exact R.le_of_lt (huc (gridPt a b k i) (ξs i) hg1.1 hg1.2 hξ_ge hξ_le hdist_i)
      rw [rsum_const] at h2
      exact R.le_trans h1 h2
    have h4 := R.mul_le_mul_of_nonneg_right hsum_err (R.le_of_lt hdx_pos)
    have hne_k : R.ofNat (k + 1) ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hposk)
    have hcancel_k : (R.ofNat (k + 1) * ε') * ((b - a) / R.ofNat (k + 1)) = ε * R.ofQ Q.half := by
      rw [r_nat_mul_div_cancel ε' (b - a) (R.ofNat (k + 1)) hne_k]
      dsimp only [ε']
      rw [R.div_eq_mul_inv, R.mul_assoc, R.inv_mul_cancel hba_ne, R.mul_one]
    rwa [hcancel_k] at h4
  have hle_half : habs (hyperRiemannSum f a b Hypernat.omega - ofReal (F b - F a)) ≤
      ofReal (ε * R.ofQ Q.half) := by
    change habs (mk (fun k => riemannSum f a b k - (F b - F a))) ≤ ofReal (ε * R.ofQ Q.half)
    rw [habs_mk]
    exact hU_bound
  have hlt_eps : ofReal (ε * R.ofQ Q.half) < ofReal ε := by
    apply ofReal_lt_ofReal
    have hhalf_lt : R.ofQ Q.half < 1 := by
      have : Q.half < 1 := by
        rw [← Q.half_add_half]
        have := Q.add_lt_add_left Q.half_pos Q.half; rwa [Q.add_zero] at this
      exact R.ofQ_lt_ofQ this
    have := R.mul_lt_mul_of_pos_left hhalf_lt hε
    rwa [R.mul_one] at this
  exact lt_of_le_of_lt hle_half hlt_eps

end Hyperreal
end PureNSA
