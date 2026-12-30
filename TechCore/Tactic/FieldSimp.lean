/-
  TechCore.Tactic.FieldSimp
  Pure Lean 4.36.0 (Init + Rationals + Reals + Hyperreal + Ring + NormNum only —
  zero Mathlib, zero sorry, zero admit, zero native_decide, zero custom axioms,
  zero partial).

  Provides:
  - `TCField`: minimal zero-Mathlib field typeclass with instances for `PureNSA.Q`,
    `PureNSA.R`, and `PureNSA.Hyperreal` (`*ℝ`).
  - `tc_field_simp`: clears denominators in equality goals (`a / b = c`,
    `a / b + c / d = e`, etc.) and automatically discharges `denom ≠ 0` side goals
    via `assumption`, `tc_positivity`, or `tc_norm_num` (including `*ℝ` positivity),
    leaving any unproven `denom ≠ 0` side goal for the user.
  - Designed to compose seamlessly as `tc_field_simp; tc_ring`.
-/
import Lean
import TechCore.Tactic.Ring
import TechCore.Tactic.NormNum

set_option autoImplicit false

namespace TechCore.Tactic

-- ============================================================================
-- Part 1: Minimal Zero-Mathlib Field Typeclass & Derived Fraction Lemmas
-- ============================================================================

/-- Minimal zero-Mathlib field typeclass for `tc_field_simp`. -/
class TCField (α : Type) extends TCCommRing α, Div α where
  inv : α → α
  div_eq_mul_inv : ∀ a b : α, a / b = a * inv b
  mul_inv_cancel : ∀ {a : α}, a ≠ TCCommRing.zero → a * inv a = TCCommRing.one
  zero_ne_one : (TCCommRing.zero : α) ≠ TCCommRing.one

namespace TCField

variable {α : Type} [TCField α]

theorem inv_mul_cancel {a : α} (ha : a ≠ TCCommRing.zero) :
    inv a * a = TCCommRing.one := by
  rw [TCCommRing.mul_comm, mul_inv_cancel ha]

theorem mul_ne_zero {a b : α} (ha : a ≠ TCCommRing.zero) (hb : b ≠ TCCommRing.zero) :
    a * b ≠ TCCommRing.zero := by
  intro h
  have h1 := congrArg (fun x => x * inv b) h
  rw [TCCommRing.mul_assoc, mul_inv_cancel hb, TCCommRing.mul_one, TCCommRing.zero_mul] at h1
  exact ha h1

theorem pow_ne_zero {a : α} (ha : a ≠ TCCommRing.zero) :
    ∀ n : Nat, a ^ n ≠ TCCommRing.zero
  | 0 => by
    rw [TCCommRing.pow_zero]
    exact fun h => zero_ne_one h.symm
  | n + 1 => by
    rw [TCCommRing.pow_succ]
    exact mul_ne_zero (pow_ne_zero ha n) ha

theorem inv_one : inv (TCCommRing.one : α) = TCCommRing.one := by
  have h1 : TCCommRing.one ≠ (TCCommRing.zero : α) := fun h => zero_ne_one h.symm
  have := mul_inv_cancel h1
  rwa [TCCommRing.one_mul] at this

theorem div_one (a : α) : a / TCCommRing.one = a := by
  rw [div_eq_mul_inv, inv_one, TCCommRing.mul_one]

theorem inv_mul {a b : α} (ha : a ≠ TCCommRing.zero) (hb : b ≠ TCCommRing.zero) :
    inv (a * b) = inv a * inv b := by
  have hab : a * b ≠ TCCommRing.zero := mul_ne_zero ha hb
  have hprod : (a * b) * (inv a * inv b) = TCCommRing.one := by
    calc (a * b) * (inv a * inv b)
        = (a * inv a) * (b * inv b) := by
          rw [TCCommRing.mul_assoc, TCCommRing.mul_left_comm b (inv a) (inv b),
              ← TCCommRing.mul_assoc]
      _ = TCCommRing.one * TCCommRing.one := by rw [mul_inv_cancel ha, mul_inv_cancel hb]
      _ = TCCommRing.one := TCCommRing.one_mul _
  have h1 := congrArg (fun x => inv (a * b) * x) hprod
  rw [← TCCommRing.mul_assoc, inv_mul_cancel hab, TCCommRing.one_mul,
      TCCommRing.mul_one] at h1
  exact h1.symm

theorem inv_inv {a : α} (ha : a ≠ TCCommRing.zero) : inv (inv a) = a := by
  have hia : inv a ≠ TCCommRing.zero := by
    intro h
    have := mul_inv_cancel ha
    rw [h, TCCommRing.mul_zero] at this
    exact zero_ne_one this
  have hprod : inv a * a = TCCommRing.one := inv_mul_cancel ha
  have h1 := congrArg (fun x => inv (inv a) * x) hprod
  rw [← TCCommRing.mul_assoc, inv_mul_cancel hia, TCCommRing.one_mul,
      TCCommRing.mul_one] at h1
  exact h1.symm

theorem inv_pow {a : α} (ha : a ≠ TCCommRing.zero) :
    ∀ n : Nat, inv (a ^ n) = (inv a) ^ n
  | 0 => by rw [TCCommRing.pow_zero, TCCommRing.pow_zero, inv_one]
  | n + 1 => by
    rw [TCCommRing.pow_succ, TCCommRing.pow_succ,
        inv_mul (pow_ne_zero ha n) ha, inv_pow ha n]

theorem mul_div_cancel {a b : α} (hb : b ≠ TCCommRing.zero) : (a / b) * b = a := by
  rw [div_eq_mul_inv, TCCommRing.mul_assoc, inv_mul_cancel hb, TCCommRing.mul_one]

theorem div_self {a : α} (ha : a ≠ TCCommRing.zero) : a / a = TCCommRing.one := by
  rw [div_eq_mul_inv, mul_inv_cancel ha]

theorem eq_of_mul_eq_mul_right {a b c : α} (hc : c ≠ TCCommRing.zero)
    (h : a * c = b * c) : a = b := by
  have h1 := congrArg (fun x => x * inv c) h
  simpa only [TCCommRing.mul_assoc, mul_inv_cancel hc, TCCommRing.mul_one] using h1

theorem div_eq_iff {a b c : α} (hb : b ≠ TCCommRing.zero) :
    a / b = c ↔ a = c * b := by
  constructor
  · intro h
    have := congrArg (fun x => x * b) h
    rwa [mul_div_cancel hb] at this
  · intro h
    apply eq_of_mul_eq_mul_right hb
    rw [mul_div_cancel hb, h]

theorem eq_div_iff {a b c : α} (hb : b ≠ TCCommRing.zero) :
    a = c / b ↔ a * b = c := by
  constructor
  · intro h; exact ((div_eq_iff hb).mp h.symm).symm
  · intro h; exact ((div_eq_iff hb).mpr h.symm).symm

theorem div_eq_div_iff {a b c d : α} (hb : b ≠ TCCommRing.zero) (hd : d ≠ TCCommRing.zero) :
    a / b = c / d ↔ a * d = c * b := by
  rw [div_eq_iff hb]
  constructor
  · intro h
    have h1 := congrArg (fun x => x * d) h
    calc a * d = ((c / d) * b) * d := h1
      _ = ((c / d) * d) * b := by
          rw [TCCommRing.mul_assoc, TCCommRing.mul_comm b d, ← TCCommRing.mul_assoc]
      _ = c * b := by rw [mul_div_cancel hd]
  · intro h
    apply eq_of_mul_eq_mul_right hd
    calc a * d = c * b := h
      _ = ((c / d) * d) * b := by rw [mul_div_cancel hd]
      _ = ((c / d) * b) * d := by
          rw [TCCommRing.mul_assoc, TCCommRing.mul_comm d b, ← TCCommRing.mul_assoc]

theorem div_eq_div_same_iff {a c b : α} (hb : b ≠ TCCommRing.zero) :
    a / b = c / b ↔ a = c := by
  constructor
  · intro h
    have := congrArg (fun x => x * b) h
    rwa [mul_div_cancel hb, mul_div_cancel hb] at this
  · intro h; rw [h]

theorem div_add_self_denom {a c b : α} : a / b + c / b = (a + c) / b := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← TCCommRing.right_distrib]

theorem div_sub_self_denom {a c b : α} : a / b - c / b = (a - c) / b := by
  rw [TCCommRing.sub_eq_add_neg, TCCommRing.sub_eq_add_neg,
      div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
      ← TCCommRing.neg_mul, ← TCCommRing.right_distrib]

theorem div_add_div {a b c d : α} (hb : b ≠ TCCommRing.zero) (hd : d ≠ TCCommRing.zero) :
    a / b + c / d = (a * d + c * b) / (b * d) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, inv_mul hb hd,
      TCCommRing.right_distrib]
  congr 1
  · calc a * inv b = a * (inv b * (d * inv d)) := by
          rw [mul_inv_cancel hd, TCCommRing.mul_one]
      _ = (a * d) * (inv b * inv d) := by
          rw [← TCCommRing.mul_assoc (inv b) d (inv d),
              TCCommRing.mul_comm (inv b) d,
              TCCommRing.mul_assoc d (inv b) (inv d),
              ← TCCommRing.mul_assoc a d _]
  · calc c * inv d = c * (inv d * (b * inv b)) := by
          rw [mul_inv_cancel hb, TCCommRing.mul_one]
      _ = (c * b) * (inv b * inv d) := by
          rw [← TCCommRing.mul_assoc (inv d) b (inv b),
              TCCommRing.mul_comm (inv d) b,
              TCCommRing.mul_assoc b (inv d) (inv b),
              TCCommRing.mul_comm (inv d) (inv b),
              ← TCCommRing.mul_assoc c b _]

theorem div_sub_div {a b c d : α} (hb : b ≠ TCCommRing.zero) (hd : d ≠ TCCommRing.zero) :
    a / b - c / d = (a * d - c * b) / (b * d) := by
  have hneg : -(c / d) = (-c) / d := by
    rw [div_eq_mul_inv, div_eq_mul_inv, TCCommRing.neg_mul]
  rw [TCCommRing.sub_eq_add_neg, hneg, div_add_div hb hd,
      TCCommRing.sub_eq_add_neg, TCCommRing.neg_mul]

theorem neg_div (a b : α) : -(a / b) = (-a) / b := by
  rw [div_eq_mul_inv, div_eq_mul_inv, TCCommRing.neg_mul]

theorem div_mul_div {a b c d : α} (hb : b ≠ TCCommRing.zero) (hd : d ≠ TCCommRing.zero) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, inv_mul hb hd]
  calc (a * inv b) * (c * inv d)
      = a * (inv b * (c * inv d)) := TCCommRing.mul_assoc _ _ _
    _ = a * (c * (inv b * inv d)) := by rw [TCCommRing.mul_left_comm (inv b) c (inv d)]
    _ = (a * c) * (inv b * inv d) := (TCCommRing.mul_assoc _ _ _).symm

theorem div_div {a b c d : α} (hb : b ≠ TCCommRing.zero) (hc : c ≠ TCCommRing.zero)
    (hd : d ≠ TCCommRing.zero) :
    (a / b) / (c / d) = (a * d) / (b * c) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
      inv_mul hc (by
        intro h
        have := mul_inv_cancel hd
        rw [h, TCCommRing.mul_zero] at this
        exact zero_ne_one this),
      inv_inv hd, inv_mul hb hc]
  calc (a * inv b) * (inv c * d)
      = a * (inv b * (inv c * d)) := TCCommRing.mul_assoc _ _ _
    _ = a * (d * (inv b * inv c)) := by
        rw [TCCommRing.mul_comm (inv c) d, TCCommRing.mul_left_comm (inv b) d (inv c)]
    _ = (a * d) * (inv b * inv c) := (TCCommRing.mul_assoc _ _ _).symm

theorem div_pow {a b : α} (hb : b ≠ TCCommRing.zero) (n : Nat) :
    (a / b) ^ n = a ^ n / b ^ n := by
  induction n with
  | zero =>
    rw [TCCommRing.pow_zero, TCCommRing.pow_zero, TCCommRing.pow_zero, div_one]
  | succ k ih =>
    rw [TCCommRing.pow_succ, ih, div_mul_div (pow_ne_zero hb k) hb,
        TCCommRing.pow_succ, TCCommRing.pow_succ]

theorem mul_eq_div_one (a : α) : a = a / TCCommRing.one := (div_one a).symm

end TCField

-- ============================================================================
-- Part 2: TCField Instances for PureNSA.Q, PureNSA.R, PureNSA.Hyperreal (*ℝ)
-- ============================================================================

instance instTCFieldQ : TCField PureNSA.Q where
  inv := PureNSA.Q.inv
  div_eq_mul_inv := fun _ _ => rfl
  mul_inv_cancel := PureNSA.Q.mul_inv_cancel
  zero_ne_one := by
    intro h
    have hex : PureNSA.PreQ.equiv (PureNSA.PreQ.ofInt 0) (PureNSA.PreQ.ofInt 1) :=
      Quotient.exact h
    change (0 : Int) * 1 = 1 * 1 at hex
    omega

noncomputable instance instTCFieldR : TCField PureNSA.R where
  inv := PureNSA.R.inv
  div_eq_mul_inv := PureNSA.R.div_eq_mul_inv
  mul_inv_cancel := PureNSA.R.mul_inv_cancel
  zero_ne_one := fun h => by
    change (0 : PureNSA.R) = 1 at h
    exact PureNSA.R.lt_irrefl 0 (h ▸ PureNSA.R.zero_lt_one)

noncomputable instance instTCFieldHyperreal : TCField PureNSA.Hyperreal where
  inv := PureNSA.Hyperreal.inv
  div_eq_mul_inv := PureNSA.Hyperreal.div_eq_mul_inv
  mul_inv_cancel := PureNSA.Hyperreal.mul_inv_cancel
  zero_ne_one := PureNSA.Hyperreal.zero_ne_one

-- ============================================================================
-- Part 3: Hyperreal (*ℝ) Positivity Helpers for Auto-Discharging `d ≠ 0`
-- ============================================================================

namespace FieldSimpLemmas

open PureNSA

theorem hyp_zero_lt_one : (0 : *ℝ) < 1 :=
  Hyperreal.ofReal_lt_ofReal R.zero_lt_one

theorem hyp_mul_self_nonneg (a : *ℝ) : 0 ≤ a * a := by
  rcases Hyperreal.le_total 0 a with h | h
  · exact Hyperreal.mul_nonneg h h
  · have h' : 0 ≤ -a := by
      have := Hyperreal.neg_le_neg h
      rwa [Hyperreal.neg_zero] at this
    have := Hyperreal.mul_nonneg h' h'
    rwa [Hyperreal.neg_mul, Hyperreal.mul_neg, Hyperreal.neg_neg] at this

theorem hyp_add_nonneg {a b : *ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have := Hyperreal.add_le_add ha hb
  rwa [Hyperreal.add_zero] at this

theorem hyp_add_pos_of_pos_of_nonneg {a b : *ℝ} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  have h := Hyperreal.add_le_add_left hb a
  rw [Hyperreal.add_zero] at h
  exact Hyperreal.lt_of_lt_of_le ha h

theorem hyp_add_pos_of_nonneg_of_pos {a b : *ℝ} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  rw [Hyperreal.add_comm]
  exact hyp_add_pos_of_pos_of_nonneg hb ha

theorem hyp_add_pos {a b : *ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have := Hyperreal.add_lt_add ha hb
  rwa [Hyperreal.add_zero] at this

theorem hyp_ne_zero_of_pos {a : *ℝ} (ha : 0 < a) : a ≠ 0 :=
  fun h => Hyperreal.lt_irrefl 0 (h ▸ ha)

theorem hyp_pow_nonneg {a : *ℝ} (ha : 0 ≤ a) : ∀ n : Nat, 0 ≤ a ^ n
  | 0 => Hyperreal.le_of_lt hyp_zero_lt_one
  | n + 1 => Hyperreal.mul_nonneg (hyp_pow_nonneg ha n) ha

theorem hyp_pow_pos {a : *ℝ} (ha : 0 < a) : ∀ n : Nat, 0 < a ^ n
  | 0 => hyp_zero_lt_one
  | n + 1 => Hyperreal.mul_pos (hyp_pow_pos ha n) ha

theorem hyp_inv_pos {a : *ℝ} (ha : 0 < a) : 0 < Hyperreal.inv a := by
  have hne : a ≠ 0 := hyp_ne_zero_of_pos ha
  rcases Hyperreal.le_total (Hyperreal.inv a) 0 with hle | hge
  · exfalso
    have hmul : a * Hyperreal.inv a ≤ a * 0 :=
      Hyperreal.mul_le_mul_of_nonneg_left hle (Hyperreal.le_of_lt ha)
    rw [Hyperreal.mul_inv_cancel hne, Hyperreal.mul_zero] at hmul
    exact Hyperreal.lt_irrefl 0 (Hyperreal.lt_of_lt_of_le hyp_zero_lt_one hmul)
  · rcases Hyperreal.le_total (Hyperreal.inv a) 0 with hle' | _
    · exfalso
      have hz : Hyperreal.inv a = 0 := Hyperreal.le_antisymm hle' hge
      have := Hyperreal.mul_inv_cancel hne
      rw [hz, Hyperreal.mul_zero] at this
      exact Hyperreal.zero_ne_one this
    · apply Hyperreal.not_le.mp
      intro hle'
      have hz : Hyperreal.inv a = 0 := Hyperreal.le_antisymm hle' hge
      have := Hyperreal.mul_inv_cancel hne
      rw [hz, Hyperreal.mul_zero] at this
      exact Hyperreal.zero_ne_one this

theorem hyp_div_pos {a b : *ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < a / b :=
  Hyperreal.mul_pos ha (hyp_inv_pos hb)

end FieldSimpLemmas

-- ============================================================================
-- Part 4: Helper Tactic to Auto-Discharge `denom ≠ 0` Side Goals
-- ============================================================================

/-- Internal helper tactic to close `d ≠ 0` side goals for `Q`, `R`, and `Hyperreal`. -/
syntax "tc_field_positivity" : tactic
macro_rules
  | `(tactic| tc_field_positivity) =>
  `(tactic| (
    first
    | assumption
    | tc_positivity
    | (exact FieldSimpLemmas.hyp_zero_lt_one)
    | (exact FieldSimpLemmas.hyp_mul_self_nonneg _)
    | (apply PureNSA.Hyperreal.le_of_lt; tc_field_positivity)
    | (apply FieldSimpLemmas.hyp_ne_zero_of_pos; tc_field_positivity)
    | (apply PureNSA.Hyperreal.mul_pos <;> tc_field_positivity)
    | (apply PureNSA.Hyperreal.mul_nonneg <;> tc_field_positivity)
    | (apply FieldSimpLemmas.hyp_add_pos <;> tc_field_positivity)
    | (apply FieldSimpLemmas.hyp_add_pos_of_pos_of_nonneg <;> tc_field_positivity)
    | (apply FieldSimpLemmas.hyp_add_pos_of_nonneg_of_pos <;> tc_field_positivity)
    | (apply FieldSimpLemmas.hyp_add_nonneg <;> tc_field_positivity)
    | (apply FieldSimpLemmas.hyp_pow_pos; tc_field_positivity)
    | (apply FieldSimpLemmas.hyp_pow_nonneg; tc_field_positivity)
    | (apply FieldSimpLemmas.hyp_inv_pos; tc_field_positivity)
    | (apply FieldSimpLemmas.hyp_div_pos <;> tc_field_positivity)
    | (apply TCField.mul_ne_zero <;> tc_field_positivity)
    | (apply TCField.pow_ne_zero; tc_field_positivity)
    | tc_norm_num
  ))

-- ============================================================================
-- Part 5: Fuel-Bounded MetaM Fraction Normalizer & `tc_field_simp` Tactic
-- ============================================================================

open Lean Meta Elab Tactic

/-- Try to discharge `d ≠ zero` automatically; otherwise create an unproven side goal
    mvar and return it alongside the term so the user can close it. -/
def tryDischargeNeZero (α ringInst d : Expr) (zeroExpr : Expr) :
    TacticM (Expr × Array MVarId) := do
  let neType ← mkAppM ``Ne #[d, zeroExpr]
  -- 1. Check concrete nonzero integer literal directly
  if let some z ← getIntLit? d then
    if z != 0 then
      if ← isDefEq α (mkConst ``PureNSA.Q) then
        let hz ← mkDecideProof (← mkAppM ``Ne #[toExpr z, toExpr (0 : Int)])
        let pf := mkApp2 (mkConst ``q_ofInt_ne_zero) (toExpr z) hz
        let pf' ← mkExpectedTypeHint pf neType
        return (pf', #[])
      if ← isDefEq α (mkConst ``PureNSA.R) then
        let hz ← mkDecideProof (← mkAppM ``Ne #[toExpr z, toExpr (0 : Int)])
        let pf := mkApp2 (mkConst ``r_ofInt_ne_zero) (toExpr z) hz
        let pf' ← mkExpectedTypeHint pf neType
        return (pf', #[])
      if ← isDefEq α (mkConst ``PureNSA.Hyperreal) then
        let hz ← mkDecideProof (← mkAppM ``Ne #[toExpr z, toExpr (0 : Int)])
        let pf := mkApp2 (mkConst ``hyp_ofInt_ne_zero) (toExpr z) hz
        let pf' ← mkExpectedTypeHint pf neType
        return (pf', #[])
  -- 2. Try `assumption` / `tc_field_positivity` / `tc_norm_num` in a fresh mvar
  let savedGoals ← getGoals
  let mvar ← mkFreshExprMVar neType
  setGoals [mvar.mvarId!]
  let _ := ringInst
  let solved ← try
    evalTactic (← `(tactic| first | assumption | tc_field_positivity | tc_norm_num))
    pure (← getGoals).isEmpty
  catch _ =>
    pure false
  setGoals savedGoals
  if solved then
    return (← instantiateMVars mvar, #[])
  else
    return (mvar, #[mvar.mvarId!])

/-- Result of rewriting a field expression `e : α` into `num / den`. -/
structure FracResult where
  num : Expr
  den : Expr
  pf : Expr          -- proof of `e = num / den`
  sideGoals : Array MVarId

/-- Recursively combine fractions in `e : α` into a single `num / den` (fuel-bounded). -/
def toFracAux (α ringInst fieldInst zeroExpr oneExpr : Expr) :
    Nat → Expr → TacticM FracResult
  | 0, e => do
    let pf ← mkAppOptM ``TCField.mul_eq_div_one #[α, fieldInst, e]
    return { num := e, den := oneExpr, pf, sideGoals := #[] }
  | fuel + 1, e => do
    let e ← instantiateMVars e
    -- `a / b`
    if e.isAppOfArity ``HDiv.hDiv 6 then
      let a := e.getArg! 4
      let b := e.getArg! 5
      let fa ← toFracAux α ringInst fieldInst zeroExpr oneExpr fuel a
      let fb ← toFracAux α ringInst fieldInst zeroExpr oneExpr fuel b
      let isAOne ← isDefEq fa.den oneExpr
      let isBOne ← isDefEq fb.den oneExpr
      if isAOne && isBOne then
        return { num := fa.num, den := fb.num, pf := ← mkEqRefl e, sideGoals := fa.sideGoals ++ fb.sideGoals }
      else
        let (hfa, sg1) ← tryDischargeNeZero α ringInst fa.den zeroExpr
        let (hfb_n, sg2) ← tryDischargeNeZero α ringInst fb.num zeroExpr
        let (hfb_d, sg3) ← tryDischargeNeZero α ringInst fb.den zeroExpr
        let divFn := mkApp4 e.getAppFn (e.getArg! 0) (e.getArg! 1) (e.getArg! 2) (e.getArg! 3)
        let pfCongr ← mkCongr (← mkCongrArg divFn fa.pf) fb.pf
        let pfDiv ← mkAppOptM ``TCField.div_div
          #[α, fieldInst, fa.num, fa.den, fb.num, fb.den, hfa, hfb_n, hfb_d]
        let num ← mkAppM ``HMul.hMul #[fa.num, fb.den]
        let den ← mkAppM ``HMul.hMul #[fa.den, fb.num]
        return { num, den, pf := ← mkEqTrans pfCongr pfDiv,
                 sideGoals := fa.sideGoals ++ fb.sideGoals ++ sg1 ++ sg2 ++ sg3 }
    -- `a + b`
    if e.isAppOfArity ``HAdd.hAdd 6 then
      let a := e.getArg! 4
      let b := e.getArg! 5
      let fa ← toFracAux α ringInst fieldInst zeroExpr oneExpr fuel a
      let fb ← toFracAux α ringInst fieldInst zeroExpr oneExpr fuel b
      let isAOne ← isDefEq fa.den oneExpr
      let isBOne ← isDefEq fb.den oneExpr
      if isAOne && isBOne then
        let pf ← mkAppOptM ``TCField.mul_eq_div_one #[α, fieldInst, e]
        return { num := e, den := oneExpr, pf, sideGoals := #[] }
      let addFn := mkApp4 e.getAppFn (e.getArg! 0) (e.getArg! 1) (e.getArg! 2) (e.getArg! 3)
      let pfCongr ← mkCongr (← mkCongrArg addFn fa.pf) fb.pf
      if ← isDefEq fa.den fb.den then
        let pfAdd ← mkAppOptM ``TCField.div_add_self_denom
          #[α, fieldInst, fa.num, fb.num, fa.den]
        let num ← mkAppM ``HAdd.hAdd #[fa.num, fb.num]
        return { num, den := fa.den, pf := ← mkEqTrans pfCongr pfAdd,
                 sideGoals := fa.sideGoals ++ fb.sideGoals }
      else
        let (ha, sg1) ← tryDischargeNeZero α ringInst fa.den zeroExpr
        let (hb, sg2) ← tryDischargeNeZero α ringInst fb.den zeroExpr
        let pfAdd ← mkAppOptM ``TCField.div_add_div
          #[α, fieldInst, fa.num, fa.den, fb.num, fb.den, ha, hb]
        let ad ← mkAppM ``HMul.hMul #[fa.num, fb.den]
        let cb ← mkAppM ``HMul.hMul #[fb.num, fa.den]
        let num ← mkAppM ``HAdd.hAdd #[ad, cb]
        let den ← mkAppM ``HMul.hMul #[fa.den, fb.den]
        return { num, den, pf := ← mkEqTrans pfCongr pfAdd,
                 sideGoals := fa.sideGoals ++ fb.sideGoals ++ sg1 ++ sg2 }
    -- `a - b`
    if e.isAppOfArity ``HSub.hSub 6 then
      let a := e.getArg! 4
      let b := e.getArg! 5
      let fa ← toFracAux α ringInst fieldInst zeroExpr oneExpr fuel a
      let fb ← toFracAux α ringInst fieldInst zeroExpr oneExpr fuel b
      let isAOne ← isDefEq fa.den oneExpr
      let isBOne ← isDefEq fb.den oneExpr
      if isAOne && isBOne then
        let pf ← mkAppOptM ``TCField.mul_eq_div_one #[α, fieldInst, e]
        return { num := e, den := oneExpr, pf, sideGoals := #[] }
      let subFn := mkApp4 e.getAppFn (e.getArg! 0) (e.getArg! 1) (e.getArg! 2) (e.getArg! 3)
      let pfCongr ← mkCongr (← mkCongrArg subFn fa.pf) fb.pf
      if ← isDefEq fa.den fb.den then
        let pfSub ← mkAppOptM ``TCField.div_sub_self_denom
          #[α, fieldInst, fa.num, fb.num, fa.den]
        let num ← mkAppM ``HSub.hSub #[fa.num, fb.num]
        return { num, den := fa.den, pf := ← mkEqTrans pfCongr pfSub,
                 sideGoals := fa.sideGoals ++ fb.sideGoals }
      else
        let (ha, sg1) ← tryDischargeNeZero α ringInst fa.den zeroExpr
        let (hb, sg2) ← tryDischargeNeZero α ringInst fb.den zeroExpr
        let pfSub ← mkAppOptM ``TCField.div_sub_div
          #[α, fieldInst, fa.num, fa.den, fb.num, fb.den, ha, hb]
        let ad ← mkAppM ``HMul.hMul #[fa.num, fb.den]
        let cb ← mkAppM ``HMul.hMul #[fb.num, fa.den]
        let num ← mkAppM ``HSub.hSub #[ad, cb]
        let den ← mkAppM ``HMul.hMul #[fa.den, fb.den]
        return { num, den, pf := ← mkEqTrans pfCongr pfSub,
                 sideGoals := fa.sideGoals ++ fb.sideGoals ++ sg1 ++ sg2 }
    -- `-a`
    if e.isAppOfArity ``Neg.neg 3 then
      let a := e.getArg! 2
      let fa ← toFracAux α ringInst fieldInst zeroExpr oneExpr fuel a
      if ← isDefEq fa.den oneExpr then
        let pf ← mkAppOptM ``TCField.mul_eq_div_one #[α, fieldInst, e]
        return { num := e, den := oneExpr, pf, sideGoals := #[] }
      let negFn := mkApp2 (mkConst ``Neg.neg [Level.zero]) α (e.getArg! 1)
      let pfCongr ← mkCongrArg negFn fa.pf
      let pfNeg ← mkAppOptM ``TCField.neg_div #[α, fieldInst, fa.num, fa.den]
      let num ← mkAppM ``Neg.neg #[fa.num]
      return { num, den := fa.den, pf := ← mkEqTrans pfCongr pfNeg,
               sideGoals := fa.sideGoals }
    -- `a * b`
    if e.isAppOfArity ``HMul.hMul 6 then
      let a := e.getArg! 4
      let b := e.getArg! 5
      let fa ← toFracAux α ringInst fieldInst zeroExpr oneExpr fuel a
      let fb ← toFracAux α ringInst fieldInst zeroExpr oneExpr fuel b
      let isAOne ← isDefEq fa.den oneExpr
      let isBOne ← isDefEq fb.den oneExpr
      if isAOne && isBOne then
        let pf ← mkAppOptM ``TCField.mul_eq_div_one #[α, fieldInst, e]
        return { num := e, den := oneExpr, pf, sideGoals := #[] }
      let mulFn := mkApp4 e.getAppFn (e.getArg! 0) (e.getArg! 1) (e.getArg! 2) (e.getArg! 3)
      let pfCongr ← mkCongr (← mkCongrArg mulFn fa.pf) fb.pf
      let (ha, sg1) ← tryDischargeNeZero α ringInst fa.den zeroExpr
      let (hb, sg2) ← tryDischargeNeZero α ringInst fb.den zeroExpr
      let pfMul ← mkAppOptM ``TCField.div_mul_div
        #[α, fieldInst, fa.num, fa.den, fb.num, fb.den, ha, hb]
      let num ← mkAppM ``HMul.hMul #[fa.num, fb.num]
      let den ← mkAppM ``HMul.hMul #[fa.den, fb.den]
      return { num, den, pf := ← mkEqTrans pfCongr pfMul,
               sideGoals := fa.sideGoals ++ fb.sideGoals ++ sg1 ++ sg2 }
    -- `a ^ n` (for concrete `n : Nat`)
    if e.isAppOfArity ``HPow.hPow 6 then
      let a := e.getArg! 4
      let nExpr := e.getArg! 5
      let fa ← toFracAux α ringInst fieldInst zeroExpr oneExpr fuel a
      if ← isDefEq fa.den oneExpr then
        let pf ← mkAppOptM ``TCField.mul_eq_div_one #[α, fieldInst, e]
        return { num := e, den := oneExpr, pf, sideGoals := #[] }
      let powFn := mkApp4 e.getAppFn (e.getArg! 0) (e.getArg! 1) (e.getArg! 2) (e.getArg! 3)
      let pfCongr ← mkCongrFun (← mkCongrArg powFn fa.pf) nExpr
      let (ha, sg1) ← tryDischargeNeZero α ringInst fa.den zeroExpr
      let pfPow ← mkAppOptM ``TCField.div_pow #[α, fieldInst, fa.num, fa.den, ha, nExpr]
      let num ← mkAppM ``HPow.hPow #[fa.num, nExpr]
      let den ← mkAppM ``HPow.hPow #[fa.den, nExpr]
      return { num, den, pf := ← mkEqTrans pfCongr pfPow,
               sideGoals := fa.sideGoals ++ sg1 }
    -- Leaf expression: `e = e / 1`
    let pf ← mkAppOptM ``TCField.mul_eq_div_one #[α, fieldInst, e]
    return { num := e, den := oneExpr, pf, sideGoals := #[] }

/-- `tc_field_simp`: clears denominators in equality goals over `PureNSA.Q`,
    `PureNSA.R`, `PureNSA.Hyperreal` (`*ℝ`), and any `TCField` instance.
    Automatically discharges `denom ≠ 0` side goals using `assumption`,
    `tc_positivity`, and `tc_norm_num` (including `*ℝ` positivity), leaving any
    unproven `denom ≠ 0` side goals for the user.
    Designed to compose seamlessly as `tc_field_simp; tc_ring`. -/
elab "tc_field_simp" : tactic => do
  withMainContext do
    let goal ← getMainGoal
    let target ← instantiateMVars (← goal.getType)
    let some (α, lhs, rhs) := target.eq?
      | throwError "tc_field_simp: expected an equality goal, got {target}"
    let fieldInst ← synthInstance (mkApp (mkConst ``TCField) α)
    let ringInst ← synthInstance (mkApp (mkConst ``TCCommRing) α)
    let zeroExpr ← mkAppOptM ``TCCommRing.zero #[α, ringInst]
    let oneExpr ← mkAppOptM ``TCCommRing.one #[α, ringInst]
    let fl ← toFracAux α ringInst fieldInst zeroExpr oneExpr 128 lhs
    let fr ← toFracAux α ringInst fieldInst zeroExpr oneExpr 128 rhs
    let sideGoals := fl.sideGoals ++ fr.sideGoals
    -- Replace `lhs = rhs` with `fl.num / fl.den = fr.num / fr.den`
    let eqCongr ← mkCongr (← mkCongrArg ((mkConst ``Eq [Level.succ Level.zero]).app α) fl.pf) fr.pf
    let fracGoal ← goal.replaceTargetEq
      (← mkEq (← mkAppM ``HDiv.hDiv #[fl.num, fl.den]) (← mkAppM ``HDiv.hDiv #[fr.num, fr.den]))
      eqCongr
    -- Cross-multiply based on whether denominators are `1` or identical
    let lIsOne ← isDefEq fl.den oneExpr
    let rIsOne ← isDefEq fr.den oneExpr
    let sameDen ← isDefEq fl.den fr.den
    if lIsOne && rIsOne then
      let m1 ← mkEq (fl.num) (fr.num)
      let g ← mkFreshExprMVar m1
      let pfL ← mkAppOptM ``TCField.div_one #[α, fieldInst, fl.num]
      let pfR ← mkAppOptM ``TCField.div_one #[α, fieldInst, fr.num]
      let pf ← mkEqTrans pfL (← mkEqTrans g (← mkEqSymm pfR))
      fracGoal.assign pf
      setGoals (g.mvarId! :: sideGoals.toList)
    else if sameDen then
      let (hd, sg) ← tryDischargeNeZero α ringInst fl.den zeroExpr
      let newType ← mkEq fl.num fr.num
      let g ← mkFreshExprMVar newType
      let iffPf ← mkAppOptM ``TCField.div_eq_div_same_iff #[α, fieldInst, fl.num, fr.num, fl.den, hd]
      fracGoal.assign (← mkAppM ``Iff.mpr #[iffPf, g])
      setGoals (g.mvarId! :: (sideGoals ++ sg).toList)
    else if lIsOne then
      let (hd, sg) ← tryDischargeNeZero α ringInst fr.den zeroExpr
      let newType ← mkEq (← mkAppM ``HMul.hMul #[fl.num, fr.den]) fr.num
      let g ← mkFreshExprMVar newType
      let pfL ← mkAppOptM ``TCField.div_one #[α, fieldInst, fl.num]
      let iffPf ← mkAppOptM ``TCField.eq_div_iff #[α, fieldInst, fl.num, fr.den, fr.num, hd]
      let pf ← mkEqTrans pfL (← mkAppM ``Iff.mpr #[iffPf, g])
      fracGoal.assign pf
      setGoals (g.mvarId! :: (sideGoals ++ sg).toList)
    else if rIsOne then
      let (hd, sg) ← tryDischargeNeZero α ringInst fl.den zeroExpr
      let newType ← mkEq fl.num (← mkAppM ``HMul.hMul #[fr.num, fl.den])
      let g ← mkFreshExprMVar newType
      let pfR ← mkAppOptM ``TCField.div_one #[α, fieldInst, fr.num]
      let iffPf ← mkAppOptM ``TCField.div_eq_iff #[α, fieldInst, fl.num, fl.den, fr.num, hd]
      let pf ← mkEqTrans (← mkAppM ``Iff.mpr #[iffPf, g]) (← mkEqSymm pfR)
      fracGoal.assign pf
      setGoals (g.mvarId! :: (sideGoals ++ sg).toList)
    else
      let (hl, sgl) ← tryDischargeNeZero α ringInst fl.den zeroExpr
      let (hr, sgr) ← tryDischargeNeZero α ringInst fr.den zeroExpr
      let newType ← mkEq (← mkAppM ``HMul.hMul #[fl.num, fr.den])
                         (← mkAppM ``HMul.hMul #[fr.num, fl.den])
      let g ← mkFreshExprMVar newType
      let iffPf ← mkAppOptM ``TCField.div_eq_div_iff
        #[α, fieldInst, fl.num, fl.den, fr.num, fr.den, hl, hr]
      fracGoal.assign (← mkAppM ``Iff.mpr #[iffPf, g])
      setGoals (g.mvarId! :: (sideGoals ++ sgl ++ sgr).toList)

end TechCore.Tactic
