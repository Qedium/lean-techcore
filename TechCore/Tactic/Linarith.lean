/-
  TechCore.Tactic.Linarith
  Pure Lean 4.36.0 (Init + Rationals + Reals + Ring only — zero Mathlib,
  zero sorry, zero native_decide, zero custom axioms).

  Fourier-Motzkin linear inequality solver tactic `tc_linarith` over `Int`,
  `PureNSA.Q`, `PureNSA.R`, and any `TCLinearOrderedRing`.
  Witness search runs in `MetaM` with exact rational arithmetic and produces
  a fully kernel-checked proof term using nonnegative integer multipliers.
-/
import Lean
import TechCore.Tactic.Ring

set_option autoImplicit false

namespace TechCore.Tactic

-- ============================================================================
-- Part 1: Linearly Ordered Commutative Ring Typeclass
-- ============================================================================

/-- Minimal zero-Mathlib linearly ordered commutative ring typeclass for `tc_linarith`. -/
class TCLinearOrderedRing (α : Type) extends TCCommRing α, LE α, LT α where
  le_refl : ∀ a : α, a ≤ a
  le_trans : ∀ {a b c : α}, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ {a b : α}, a ≤ b → b ≤ a → a = b
  lt_irrefl : ∀ a : α, ¬ a < a
  le_of_lt : ∀ {a b : α}, a < b → a ≤ b
  lt_of_lt_of_le : ∀ {a b c : α}, a < b → b ≤ c → a < c
  lt_of_le_of_lt : ∀ {a b c : α}, a ≤ b → b < c → a < c
  lt_trans : ∀ {a b c : α}, a < b → b < c → a < c
  not_le : ∀ {a b : α}, ¬ a ≤ b ↔ b < a
  not_lt : ∀ {a b : α}, ¬ a < b ↔ b ≤ a
  add_le_add_right : ∀ {a b : α}, a ≤ b → ∀ c : α, a + c ≤ b + c
  add_lt_add_right : ∀ {a b : α}, a < b → ∀ c : α, a + c < b + c
  add_le_add : ∀ {a b c d : α}, a ≤ b → c ≤ d → a + c ≤ b + d
  add_lt_add : ∀ {a b c d : α}, a < b → c < d → a + c < b + d
  mul_le_mul_of_nonneg_left : ∀ {a b c : α}, a ≤ b → TCCommRing.zero ≤ c → c * a ≤ c * b
  mul_lt_mul_of_pos_left : ∀ {a b c : α}, a < b → TCCommRing.zero < c → c * a < c * b
  zero_lt_one : (TCCommRing.zero : α) < TCCommRing.one

namespace TCLinearOrderedRing

variable {α : Type} [TCLinearOrderedRing α]

theorem add_lt_add_of_le_of_lt {a b c d : α} (h1 : a ≤ b) (h2 : c < d) :
    a + c < b + d := by
  have h_ac_bc : a + c ≤ b + c := add_le_add_right h1 c
  have h_bc_bd : b + c < b + d := by
    rw [TCCommRing.add_comm b c, TCCommRing.add_comm b d]
    exact add_lt_add_right h2 b
  exact lt_of_le_of_lt h_ac_bc h_bc_bd

theorem add_lt_add_of_lt_of_le {a b c d : α} (h1 : a < b) (h2 : c ≤ d) :
    a + c < b + d := by
  have h_ac_bc : a + c < b + c := add_lt_add_right h1 c
  have h_bc_bd : b + c ≤ b + d := by
    rw [TCCommRing.add_comm b c, TCCommRing.add_comm b d]
    exact add_le_add_right h2 b
  exact lt_of_lt_of_le h_ac_bc h_bc_bd

theorem sub_nonpos_of_le {a b : α} (h : a ≤ b) : a - b ≤ TCCommRing.zero := by
  have h1 := add_le_add_right h (-b)
  rwa [TCCommRing.add_neg_cancel, ← TCCommRing.sub_eq_add_neg] at h1

theorem sub_neg_of_lt {a b : α} (h : a < b) : a - b < TCCommRing.zero := by
  have h1 := add_lt_add_right h (-b)
  rwa [TCCommRing.add_neg_cancel, ← TCCommRing.sub_eq_add_neg] at h1

theorem le_of_not_lt {a b : α} (h : ¬ a < b) : b ≤ a :=
  not_lt.mp h

theorem lt_of_not_le {a b : α} (h : ¬ a ≤ b) : b < a :=
  not_le.mp h

theorem ofInt_pos_nat : ∀ (n : Nat),
    (TCCommRing.zero : α) < TCCommRing.ofInt (Int.ofNat (n + 1))
  | 0 => by
    change TCCommRing.zero < TCCommRing.ofInt 1
    rw [TCCommRing.ofInt_one]
    exact zero_lt_one
  | n + 1 => by
    have ih := ofInt_pos_nat n
    have hsplit : Int.ofNat (n + 2) = Int.ofNat (n + 1) + 1 := rfl
    rw [hsplit, TCCommRing.ofInt_add, TCCommRing.ofInt_one]
    have h := add_lt_add ih zero_lt_one
    rwa [TCCommRing.add_zero] at h

theorem ofInt_pos_of_pos {z : Int} (hz : 0 < z) :
    (TCCommRing.zero : α) < TCCommRing.ofInt z := by
  match z with
  | Int.ofNat (n + 1) => exact ofInt_pos_nat n
  | Int.ofNat 0 => exact absurd hz (by decide)
  | Int.negSucc _ => omega

theorem ofInt_nonneg_of_nonneg {z : Int} (hz : 0 ≤ z) :
    (TCCommRing.zero : α) ≤ TCCommRing.ofInt z := by
  by_cases h0 : z = 0
  · rw [h0, TCCommRing.ofInt_zero]; exact le_refl _
  · exact le_of_lt (ofInt_pos_of_pos (by omega))

theorem scale_nonpos {c e : α} (hc : TCCommRing.zero < c) (he : e ≤ TCCommRing.zero) :
    c * e ≤ TCCommRing.zero := by
  have h := mul_le_mul_of_nonneg_left he (le_of_lt hc)
  rwa [TCCommRing.mul_zero] at h

theorem scale_neg {c e : α} (hc : TCCommRing.zero < c) (he : e < TCCommRing.zero) :
    c * e < TCCommRing.zero := by
  have h := mul_lt_mul_of_pos_left he hc
  rwa [TCCommRing.mul_zero] at h

theorem add_nonpos {a b : α} (ha : a ≤ TCCommRing.zero) (hb : b ≤ TCCommRing.zero) :
    a + b ≤ TCCommRing.zero := by
  have h := add_le_add ha hb
  rwa [TCCommRing.add_zero] at h

theorem add_neg_of_nonpos_neg {a b : α} (ha : a ≤ TCCommRing.zero) (hb : b < TCCommRing.zero) :
    a + b < TCCommRing.zero := by
  have h := add_lt_add_of_le_of_lt ha hb
  rwa [TCCommRing.add_zero] at h

theorem add_neg_of_neg_nonpos {a b : α} (ha : a < TCCommRing.zero) (hb : b ≤ TCCommRing.zero) :
    a + b < TCCommRing.zero := by
  have h := add_lt_add_of_lt_of_le ha hb
  rwa [TCCommRing.add_zero] at h

theorem add_neg_of_neg_neg {a b : α} (ha : a < TCCommRing.zero) (hb : b < TCCommRing.zero) :
    a + b < TCCommRing.zero := by
  have h := add_lt_add ha hb
  rwa [TCCommRing.add_zero] at h

theorem contra_of_nonpos_of_pos {x : α} (hle : x ≤ TCCommRing.zero) (hpos : TCCommRing.zero < x) :
    False :=
  lt_irrefl TCCommRing.zero (lt_of_lt_of_le hpos hle)

theorem contra_of_neg_of_nonneg {x : α} (hlt : x < TCCommRing.zero) (hnn : TCCommRing.zero ≤ x) :
    False :=
  lt_irrefl TCCommRing.zero (lt_of_le_of_lt hnn hlt)

theorem le_of_eq {a b : α} (h : a = b) : a ≤ b := h ▸ le_refl a

theorem eq_of_le_and_le {a b : α} (h1 : a ≤ b) (h2 : b ≤ a) : a = b :=
  le_antisymm h1 h2

end TCLinearOrderedRing

-- Instances for Int, PureNSA.Q, PureNSA.R

instance instTCLinearOrderedRingInt : TCLinearOrderedRing Int where
  le_refl := Int.le_refl
  le_trans := fun h1 h2 => Int.le_trans h1 h2
  le_antisymm := fun h1 h2 => Int.le_antisymm h1 h2
  lt_irrefl := Int.lt_irrefl
  le_of_lt := Int.le_of_lt
  lt_of_lt_of_le := fun h1 h2 => Int.lt_of_lt_of_le h1 h2
  lt_of_le_of_lt := fun h1 h2 => Int.lt_of_le_of_lt h1 h2
  lt_trans := fun h1 h2 => Int.lt_trans h1 h2
  not_le := ⟨Int.lt_of_not_ge, fun h hle => by omega⟩
  not_lt := ⟨Int.le_of_not_gt, fun h hlt => by omega⟩
  add_le_add_right := fun h c => Int.add_le_add_right h c
  add_lt_add_right := fun h c => Int.add_lt_add_right h c
  add_le_add := fun h1 h2 => Int.add_le_add h1 h2
  add_lt_add := fun h1 h2 => Int.add_lt_add h1 h2
  mul_le_mul_of_nonneg_left := fun h hc => Int.mul_le_mul_of_nonneg_left h hc
  mul_lt_mul_of_pos_left := fun h hc => Int.mul_lt_mul_of_pos_left h hc
  zero_lt_one := by decide

instance instTCLinearOrderedRingQ : TCLinearOrderedRing PureNSA.Q where
  le_refl := PureNSA.Q.le_refl
  le_trans := fun h1 h2 => PureNSA.Q.le_trans h1 h2
  le_antisymm := fun h1 h2 => PureNSA.Q.le_antisymm h1 h2
  lt_irrefl := PureNSA.Q.lt_irrefl
  le_of_lt := fun h => PureNSA.Q.le_of_lt h
  lt_of_lt_of_le := fun h1 h2 => PureNSA.Q.lt_of_lt_of_le h1 h2
  lt_of_le_of_lt := fun h1 h2 => PureNSA.Q.lt_of_le_of_lt h1 h2
  lt_trans := fun h1 h2 => PureNSA.Q.lt_trans h1 h2
  not_le := PureNSA.Q.not_le
  not_lt := PureNSA.Q.not_lt
  add_le_add_right := fun h c => PureNSA.Q.add_le_add_right h c
  add_lt_add_right := fun h c => PureNSA.Q.add_lt_add_right h c
  add_le_add := fun h1 h2 => PureNSA.Q.add_le_add h1 h2
  add_lt_add := fun h1 h2 => PureNSA.Q.add_lt_add h1 h2
  mul_le_mul_of_nonneg_left := fun h hc => PureNSA.Q.mul_le_mul_of_nonneg_left h hc
  mul_lt_mul_of_pos_left := fun h hc => PureNSA.Q.mul_lt_mul_of_pos_left h hc
  zero_lt_one := PureNSA.Q.zero_lt_one

instance instTCLinearOrderedRingR : TCLinearOrderedRing PureNSA.R where
  le_refl := PureNSA.R.le_refl
  le_trans := fun h1 h2 => PureNSA.R.le_trans h1 h2
  le_antisymm := fun h1 h2 => PureNSA.R.le_antisymm h1 h2
  lt_irrefl := PureNSA.R.lt_irrefl
  le_of_lt := fun h => PureNSA.R.le_of_lt h
  lt_of_lt_of_le := fun h1 h2 => PureNSA.R.lt_of_lt_of_le h1 h2
  lt_of_le_of_lt := fun h1 h2 => PureNSA.R.lt_of_le_of_lt h1 h2
  lt_trans := fun h1 h2 => PureNSA.R.lt_trans h1 h2
  not_le := PureNSA.R.not_le
  not_lt := PureNSA.R.not_lt
  add_le_add_right := fun h c => PureNSA.R.add_le_add_right h c
  add_lt_add_right := fun h c => PureNSA.R.add_lt_add_right h c
  add_le_add := fun h1 h2 => PureNSA.R.add_le_add h1 h2
  add_lt_add := fun h1 h2 => PureNSA.R.add_lt_add h1 h2
  mul_le_mul_of_nonneg_left := fun h hc => PureNSA.R.mul_le_mul_of_nonneg_left h hc
  mul_lt_mul_of_pos_left := fun h hc => PureNSA.R.mul_lt_mul_of_pos_left h hc
  zero_lt_one := PureNSA.R.zero_lt_one

-- ============================================================================
-- Part 2: Exact Rational Arithmetic for MetaM Fourier-Motzkin Oracle
-- ============================================================================

namespace FM

/-- Exact reduced rational number (den > 0, gcd(|num|, den) = 1). -/
structure Q where
  num : Int
  den : Nat
  deriving Repr, BEq, Inhabited

def Q.mkNorm (n : Int) (d : Nat) : Q :=
  if d == 0 then ⟨0, 1⟩
  else if n == 0 then ⟨0, 1⟩
  else
    let g := Nat.gcd n.natAbs d
    ⟨n / Int.ofNat g, d / g⟩

def Q.zero : Q := ⟨0, 1⟩
def Q.one : Q := ⟨1, 1⟩
def Q.ofInt (z : Int) : Q := ⟨z, 1⟩

def Q.isZero (a : Q) : Bool := a.num == 0
def Q.isPos (a : Q) : Bool := a.num > 0
def Q.isNeg (a : Q) : Bool := a.num < 0
def Q.isNonneg (a : Q) : Bool := a.num ≥ 0

def Q.add (a b : Q) : Q :=
  Q.mkNorm (a.num * Int.ofNat b.den + b.num * Int.ofNat a.den) (a.den * b.den)

def Q.neg (a : Q) : Q := ⟨-a.num, a.den⟩

def Q.mul (a b : Q) : Q :=
  Q.mkNorm (a.num * b.num) (a.den * b.den)

/-- A linear constraint: `const + Σ (coeffs[i] * x_i) ≤ 0` (or `< 0` if `strict = true`),
    with nonnegative certificate weights `cert[k]` over the input constraints. -/
structure Constraint where
  coeffs : Array Q
  const  : Q
  strict : Bool
  cert   : Array Q
  deriving Inhabited

def ensureSize (arr : Array Q) (n : Nat) : Array Q :=
  if arr.size ≥ n then arr
  else arr ++ Array.replicate (n - arr.size) Q.zero

def getCoeff (c : Constraint) (i : Nat) : Q :=
  c.coeffs.getD i Q.zero

def allCoeffsZero (c : Constraint) : Bool :=
  c.coeffs.all Q.isZero

def isContra (c : Constraint) : Bool :=
  allCoeffsZero c && (if c.strict then c.const.isNonneg else c.const.isPos)

def combine (c1 c2 : Constraint) (m1 m2 : Q) : Constraint :=
  let nVars := max c1.coeffs.size c2.coeffs.size
  let nCert := max c1.cert.size c2.cert.size
  let coeffs := (List.range nVars).toArray.map fun i =>
    Q.add (Q.mul m1 (getCoeff c1 i)) (Q.mul m2 (getCoeff c2 i))
  let cert := (List.range nCert).toArray.map fun i =>
    Q.add (Q.mul m1 (c1.cert.getD i Q.zero)) (Q.mul m2 (c2.cert.getD i Q.zero))
  { coeffs
    const := Q.add (Q.mul m1 c1.const) (Q.mul m2 c2.const)
    strict := c1.strict || c2.strict
    cert }

/-- Fourier-Motzkin elimination returning a nonnegative integer weight certificate
    if the constraint system is infeasible. -/
def solveFM (constraints : Array Constraint) (numVars : Nat) : Option (Array Int) :=
  Id.run do
    let mut cs := constraints
    for c in cs do
      if isContra c then
        return some (scaleCertToInt c.cert)
    for v in [:numVars] do
      let mut pos : Array Constraint := #[]
      let mut neg : Array Constraint := #[]
      let mut zero : Array Constraint := #[]
      for c in cs do
        let a := getCoeff c v
        if a.isPos then pos := pos.push c
        else if a.isNeg then neg := neg.push c
        else zero := zero.push c
      let mut next := zero
      let maxNew := 256
      for p in pos do
        for n in neg do
          if next.size < maxNew then
            let mp := Q.neg (getCoeff n v) -- > 0
            let mn := getCoeff p v         -- > 0
            let comb := combine p n mp mn
            if isContra comb then
              return some (scaleCertToInt comb.cert)
            if !(allCoeffsZero comb) then
              next := next.push comb
      cs := next
    for c in cs do
      if isContra c then
        return some (scaleCertToInt c.cert)
    return none
where
  scaleCertToInt (cert : Array Q) : Array Int :=
    let lcmDen := cert.foldl (fun acc q => Nat.lcm acc q.den) 1
    cert.map (fun q => q.num * Int.ofNat (lcmDen / q.den))

end FM

-- ============================================================================
-- Part 3: MetaM Linear Extraction & Kernel-Checked Proof Reconstruction
-- ============================================================================

open Lean Meta Elab Tactic

/-- A parsed linear inequality `expr ≤ 0` (or `< 0`) over `α`. -/
structure RawIneq where
  lhsExpr : Expr  -- `e` such that `proof : e ≤ 0` or `e < 0`
  strict  : Bool
  proof   : Expr
  coeffs  : Array FM.Q
  const   : FM.Q
  deriving Inhabited

/-- Extract linear form `const + Σ coeffs[i] * x_i` from an expression over `α` (fuel-bounded). -/
def extractLinearAux (α : Expr) (vars : IO.Ref (Array Expr)) :
    Nat → Expr → FM.Q → MetaM (Array FM.Q × FM.Q)
  | 0, e, scale => do
    let arr ← vars.get
    let mut found : Option Nat := none
    for i in [:arr.size] do
      if ← isDefEq arr[i]! e then
        found := some i
        break
    let idx ← match found with
      | some i => pure i
      | none =>
        let i := arr.size
        vars.set (arr.push e)
        pure i
    let cs := Array.replicate (idx + 1) FM.Q.zero
    return (cs.set! idx scale, FM.Q.zero)
  | fuel + 1, e, scale => do
    let e ← instantiateMVars e
    if e.isAppOfArity ``HAdd.hAdd 6 then
      let (c1, k1) ← extractLinearAux α vars fuel (e.getArg! 4) scale
      let (c2, k2) ← extractLinearAux α vars fuel (e.getArg! 5) scale
      let n := max c1.size c2.size
      let cs := (List.range n).toArray.map fun i => FM.Q.add (c1.getD i FM.Q.zero) (c2.getD i FM.Q.zero)
      return (cs, FM.Q.add k1 k2)
    if e.isAppOfArity ``HSub.hSub 6 then
      let (c1, k1) ← extractLinearAux α vars fuel (e.getArg! 4) scale
      let (c2, k2) ← extractLinearAux α vars fuel (e.getArg! 5) (FM.Q.neg scale)
      let n := max c1.size c2.size
      let cs := (List.range n).toArray.map fun i => FM.Q.add (c1.getD i FM.Q.zero) (c2.getD i FM.Q.zero)
      return (cs, FM.Q.add k1 k2)
    if e.isAppOfArity ``Neg.neg 3 then
      if let some z ← getIntLit? e then
        return (#[], FM.Q.mul scale (FM.Q.ofInt z))
      return ← extractLinearAux α vars fuel (e.getArg! 2) (FM.Q.neg scale)
    if e.isAppOfArity ``HMul.hMul 6 then
      if let some z ← getIntLit? (e.getArg! 4) then
        return ← extractLinearAux α vars fuel (e.getArg! 5) (FM.Q.mul scale (FM.Q.ofInt z))
      if let some z ← getIntLit? (e.getArg! 5) then
        return ← extractLinearAux α vars fuel (e.getArg! 4) (FM.Q.mul scale (FM.Q.ofInt z))
    if let some z ← getIntLit? e then
      return (#[], FM.Q.mul scale (FM.Q.ofInt z))
    -- Atom variable
    let arr ← vars.get
    let mut found : Option Nat := none
    for i in [:arr.size] do
      if ← isDefEq arr[i]! e then
        found := some i
        break
    let idx ← match found with
      | some i => pure i
      | none =>
        let i := arr.size
        vars.set (arr.push e)
        pure i
    let cs := Array.replicate (idx + 1) FM.Q.zero
    return (cs.set! idx scale, FM.Q.zero)

def extractLinear (α : Expr) (e : Expr) (vars : IO.Ref (Array Expr))
    (scale : FM.Q := FM.Q.one) : MetaM (Array FM.Q × FM.Q) :=
  extractLinearAux α vars 512 e scale

/-- Parse a proposition `ty` with proof `pf` into one or two `RawIneq`s over `α`. -/
def parseHyp (α inst : Expr) (ty pf : Expr) (vars : IO.Ref (Array Expr)) :
    MetaM (Array RawIneq) := do
  let ty ← instantiateMVars ty
  let mkSubPf (a b : Expr) (strict : Bool) (rawPf : Expr) : MetaM RawIneq := do
    let subExpr ← mkAppOptM ``HSub.hSub #[α, α, α, none, a, b]
    let (cs, k) ← extractLinear α subExpr vars
    let subPf ← if strict then
      mkAppOptM ``TCLinearOrderedRing.sub_neg_of_lt #[α, inst, a, b, rawPf]
    else
      mkAppOptM ``TCLinearOrderedRing.sub_nonpos_of_le #[α, inst, a, b, rawPf]
    return { lhsExpr := subExpr, strict, proof := subPf, coeffs := cs, const := k }
  -- a ≤ b
  if ty.isAppOfArity ``LE.le 4 then
    let tyA := ty.getArg! 0
    if ← isDefEq tyA α then
      return #[← mkSubPf (ty.getArg! 2) (ty.getArg! 3) false pf]
  -- a < b
  if ty.isAppOfArity ``LT.lt 4 then
    let tyA := ty.getArg! 0
    if ← isDefEq tyA α then
      return #[← mkSubPf (ty.getArg! 2) (ty.getArg! 3) true pf]
  -- a ≥ b  (i.e. b ≤ a)
  if ty.isAppOfArity ``GE.ge 4 then
    let tyA := ty.getArg! 0
    if ← isDefEq tyA α then
      return #[← mkSubPf (ty.getArg! 3) (ty.getArg! 2) false pf]
  -- a > b  (i.e. b < a)
  if ty.isAppOfArity ``GT.gt 4 then
    let tyA := ty.getArg! 0
    if ← isDefEq tyA α then
      return #[← mkSubPf (ty.getArg! 3) (ty.getArg! 2) true pf]
  -- a = b  (both a ≤ b and b ≤ a)
  if let some (tyA, a, b) := ty.eq? then
    if ← isDefEq tyA α then
      let h1 ← mkAppOptM ``TCLinearOrderedRing.le_of_eq #[α, inst, a, b, pf]
      let h2 ← mkAppOptM ``TCLinearOrderedRing.le_of_eq #[α, inst, b, a, ← mkEqSymm pf]
      return #[← mkSubPf a b false h1, ← mkSubPf b a false h2]
  -- ¬ (a ≤ b)  =>  b < a
  if ty.isAppOfArity ``Not 1 then
    let inner ← instantiateMVars (ty.getArg! 0)
    if inner.isAppOfArity ``LE.le 4 then
      let tyA := inner.getArg! 0
      if ← isDefEq tyA α then
        let a := inner.getArg! 2
        let b := inner.getArg! 3
        let hlt ← mkAppOptM ``TCLinearOrderedRing.lt_of_not_le #[α, inst, a, b, pf]
        return #[← mkSubPf b a true hlt]
    if inner.isAppOfArity ``LT.lt 4 then
      let tyA := inner.getArg! 0
      if ← isDefEq tyA α then
        let a := inner.getArg! 2
        let b := inner.getArg! 3
        let hle ← mkAppOptM ``TCLinearOrderedRing.le_of_not_lt #[α, inst, a, b, pf]
        return #[← mkSubPf b a false hle]
    if inner.isAppOfArity ``GE.ge 4 then
      let tyA := inner.getArg! 0
      if ← isDefEq tyA α then
        let a := inner.getArg! 2
        let b := inner.getArg! 3
        let hlt ← mkAppOptM ``TCLinearOrderedRing.lt_of_not_le #[α, inst, b, a, pf]
        return #[← mkSubPf a b true hlt]
    if inner.isAppOfArity ``GT.gt 4 then
      let tyA := inner.getArg! 0
      if ← isDefEq tyA α then
        let a := inner.getArg! 2
        let b := inner.getArg! 3
        let hle ← mkAppOptM ``TCLinearOrderedRing.le_of_not_lt #[α, inst, b, a, pf]
        return #[← mkSubPf a b false hle]
  return #[]

/-- Prove `0 < ofInt z` for a concrete positive `z : Int`. -/
def proveOfIntPos (α inst : Expr) (z : Int) : MetaM Expr := do
  let zExpr := toExpr z
  let hzType ← mkAppM ``LT.lt #[toExpr (0 : Int), zExpr]
  let hzPf ← mkDecideProof hzType
  mkAppOptM ``TCLinearOrderedRing.ofInt_pos_of_pos #[α, inst, zExpr, hzPf]

/-- Prove `0 ≤ ofInt z` for a concrete nonnegative `z : Int`. -/
def proveOfIntNonneg (α inst : Expr) (z : Int) : MetaM Expr := do
  let zExpr := toExpr z
  let hzType ← mkAppM ``LE.le #[toExpr (0 : Int), zExpr]
  let hzPf ← mkDecideProof hzType
  mkAppOptM ``TCLinearOrderedRing.ofInt_nonneg_of_nonneg #[α, inst, zExpr, hzPf]

/-- Core solver: given a contradiction goal `False` and target ring type `α`,
    collect linear hypotheses, run Fourier-Motzkin, and build a kernel-checked proof. -/
def solveFalseWithFM (α : Expr) : MetaM Expr := do
  let inst ← synthInstance (mkApp (mkConst ``TCLinearOrderedRing) α)
  let vars ← IO.mkRef (#[] : Array Expr)
  let lctx ← getLCtx
  let mut ineqs : Array RawIneq := #[]
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let parsed ← parseHyp α inst decl.type decl.toExpr vars
    ineqs := ineqs ++ parsed
  if ineqs.isEmpty then
    throwError "tc_linarith: no linear hypotheses found over {α}"
  let nVars := (← vars.get).size
  let nIneqs := ineqs.size
  let constraints := (List.range nIneqs).toArray.map fun k =>
    let r := ineqs[k]!
    let cert := (Array.replicate nIneqs FM.Q.zero).set! k FM.Q.one
    { coeffs := r.coeffs, const := r.const, strict := r.strict, cert : FM.Constraint }
  let some weights := FM.solveFM constraints nVars
    | throwError "tc_linarith: could not find a linear contradiction over {α}"
  -- Build weighted sum: ∑_{w_k > 0} ofInt w_k * lhs_k ≤ 0 (or < 0)
  let tcInst ← synthInstance (mkApp (mkConst ``TCCommRing) α)
  let mut accExpr? : Option Expr := none
  let mut accPf? : Option Expr := none
  let mut accStrict : Bool := false
  let mut accConst : Int := 0
  for k in [:nIneqs] do
    let w := weights[k]!
    if w > 0 then
      let r := ineqs[k]!
      let wVal ← mkAppOptM ``TCCommRing.ofInt #[α, tcInst, toExpr w]
      let wPos ← proveOfIntPos α inst w
      let termExpr ← mkAppOptM ``HMul.hMul #[α, α, α, none, wVal, r.lhsExpr]
      let termPf ← if r.strict then
        mkAppOptM ``TCLinearOrderedRing.scale_neg #[α, inst, wVal, r.lhsExpr, wPos, r.proof]
      else
        mkAppOptM ``TCLinearOrderedRing.scale_nonpos #[α, inst, wVal, r.lhsExpr, wPos, r.proof]
      accConst := accConst + w * r.const.num -- valid when input consts are integers
      match accExpr?, accPf? with
      | none, none =>
        accExpr? := some termExpr
        accPf? := some termPf
        accStrict := r.strict
      | some ae, some ap =>
        let newExpr ← mkAppOptM ``HAdd.hAdd #[α, α, α, none, ae, termExpr]
        let newPf ← match accStrict, r.strict with
          | false, false =>
            mkAppOptM ``TCLinearOrderedRing.add_nonpos #[α, inst, ae, termExpr, ap, termPf]
          | false, true =>
            mkAppOptM ``TCLinearOrderedRing.add_neg_of_nonpos_neg #[α, inst, ae, termExpr, ap, termPf]
          | true, false =>
            mkAppOptM ``TCLinearOrderedRing.add_neg_of_neg_nonpos #[α, inst, ae, termExpr, ap, termPf]
          | true, true =>
            mkAppOptM ``TCLinearOrderedRing.add_neg_of_neg_neg #[α, inst, ae, termExpr, ap, termPf]
        accExpr? := some newExpr
        accPf? := some newPf
        accStrict := accStrict || r.strict
      | _, _ => unreachable!
  let some sumExpr := accExpr?
    | throwError "tc_linarith: empty contradiction witness"
  let some sumPf := accPf?
    | throwError "tc_linarith: empty contradiction witness"
  -- Recompute exact constant sum as Int (since weights already cleared denominators)
  let mut exactNum : FM.Q := FM.Q.zero
  for k in [:nIneqs] do
    let w := weights[k]!
    if w > 0 then
      exactNum := FM.Q.add exactNum (FM.Q.mul (FM.Q.ofInt w) ineqs[k]!.const)
  let cInt := exactNum.num
  let cExpr ← mkAppOptM ``TCCommRing.ofInt #[α, tcInst, toExpr cInt]
  -- Prove `sumExpr = ofInt cInt` with `tc_ring`
  let eqPf ← proveRingEq α sumExpr cExpr
  let zeroExpr ← mkAppOptM ``TCCommRing.zero #[α, tcInst]
  if accStrict then
    let pred ← withLocalDeclD `x α fun x => do
      mkLambdaFVars #[x] (← mkAppOptM ``LT.lt #[α, none, x, zeroExpr])
    let cLtZero ← mkEqMP (← mkAppM ``congrArg #[pred, eqPf]) sumPf
    let cNonneg ← proveOfIntNonneg α inst cInt
    mkAppOptM ``TCLinearOrderedRing.contra_of_neg_of_nonneg #[α, inst, cExpr, cLtZero, cNonneg]
  else
    let pred ← withLocalDeclD `x α fun x => do
      mkLambdaFVars #[x] (← mkAppOptM ``LE.le #[α, none, x, zeroExpr])
    let cLeZero ← mkEqMP (← mkAppM ``congrArg #[pred, eqPf]) sumPf
    let cPos ← proveOfIntPos α inst cInt
    mkAppOptM ``TCLinearOrderedRing.contra_of_nonpos_of_pos #[α, inst, cExpr, cLeZero, cPos]

/-- Extract a `TCLinearOrderedRing` carrier type from a comparison, equality, or negated comparison. -/
def orderTypeOfProp? (ty : Expr) : MetaM (Option Expr) := do
  let ty ← instantiateMVars ty
  let ty ← if ty.isAppOfArity ``Not 1 then instantiateMVars (ty.getArg! 0) else pure ty
  if ty.isAppOfArity ``LE.le 4 || ty.isAppOfArity ``LT.lt 4 ||
     ty.isAppOfArity ``GE.ge 4 || ty.isAppOfArity ``GT.gt 4 then
    let α := ty.getArg! 0
    if (← synthInstance? (mkApp (mkConst ``TCLinearOrderedRing) α)).isSome then
      return some α
  if let some (α, _, _) := ty.eq? then
    if (← synthInstance? (mkApp (mkConst ``TCLinearOrderedRing) α)).isSome then
      return some α
  return none

/-- Determine the ordered ring type `α` from a goal or local context. -/
def inferOrderType (target : Expr) : MetaM (Option Expr) := do
  let target ← instantiateMVars target
  if target.isAppOfArity ``LE.le 4 || target.isAppOfArity ``LT.lt 4 ||
     target.isAppOfArity ``GE.ge 4 || target.isAppOfArity ``GT.gt 4 then
    return some (target.getArg! 0)
  if let some (α, _, _) := target.eq? then
    return some α
  -- Fall back to checking local hypotheses (including equalities and negated inequalities)
  let lctx ← getLCtx
  for decl in lctx do
    if decl.isImplementationDetail then continue
    if let some α ← orderTypeOfProp? decl.type then
      return some α
  return none

/-- Zero-Mathlib Fourier-Motzkin linear inequality solver tactic for `Int`,
    `PureNSA.Q`, `PureNSA.R`, and any `TCLinearOrderedRing`. -/
elab "tc_linarith" : tactic => do
  withMainContext do
    let goal ← getMainGoal
    let target ← instantiateMVars (← goal.getType)
    -- If goal is `a = b`, split into `a ≤ b` and `b ≤ a`
    if let some (α, a, b) := target.eq? then
      if let some inst ← synthInstance? (mkApp (mkConst ``TCLinearOrderedRing) α) then
        let gs ← goal.apply (← mkAppOptM ``TCLinearOrderedRing.eq_of_le_and_le #[α, inst, a, b])
        for g in gs do
          let gs' ← g.apply (mkConst ``Classical.byContradiction)
          match gs' with
          | [gContra] =>
            let (_, gFalse) ← gContra.intro `h_neg
            gFalse.withContext do
              let pf ← solveFalseWithFM α
              gFalse.assign pf
          | _ => throwError "tc_linarith: failed to apply byContradiction"
        setGoals []
        return
    let some α ← inferOrderType target
      | throwError "tc_linarith: could not infer ordered ring type from goal {target}"
    -- If goal is already `False`, solve directly
    if target.isConstOf ``False then
      let pf ← solveFalseWithFM α
      goal.assign pf
      setGoals []
      return
    -- Otherwise negate the goal and refute via Fourier-Motzkin
    let gs ← goal.apply (mkConst ``Classical.byContradiction)
    match gs with
    | [gContra] =>
      let (_, gFalse) ← gContra.intro `h_neg
      setGoals [gFalse]
      withMainContext do
        let pf ← solveFalseWithFM α
        gFalse.assign pf
      setGoals []
    | _ => throwError "tc_linarith: failed to apply byContradiction"

-- ============================================================================
-- Part 4: Regression Test Suite
-- ============================================================================

namespace LinarithRegressions

-- Multi-variable, multi-constraint systems over Int

theorem int_three_var_trans (x y z : Int) (h1 : x ≤ y) (h2 : y ≤ z) (h3 : z < x) : False := by
  tc_linarith

theorem int_weighted_combination (x y z : Int)
    (h1 : 2 * x + y - z ≤ 3) (h2 : -x + 2 * y + z ≤ 4) (h3 : -x - 3 * y ≤ -8) : False := by
  tc_linarith

theorem int_four_var_chain (w x y z : Int)
    (h1 : x - w ≤ 1) (h2 : y - x ≤ 2) (h3 : z - y ≤ 3) (h4 : w - z ≤ -7) : False := by
  tc_linarith

theorem int_neg_coeffs_sub (x y z : Int)
    (h1 : 3 - 2 * x ≤ 1) (h2 : 2 * x - 3 * y ≤ 0) (h3 : 3 * y - 2 * z ≤ 0) :
    1 ≤ z := by
  tc_linarith

theorem int_mul_right_const (x y : Int)
    (h1 : x * 2 + y * 3 ≤ 12) (h2 : x * (-2) + y * 1 ≤ 0) :
    y ≤ 3 := by
  tc_linarith

theorem int_fractional_fm_weights (x y : Int)
    (h1 : 3 * x + 2 * y ≤ 6) (h2 : 2 * x + 5 * y ≤ 10) (h3 : -x - y ≤ -3) : False := by
  tc_linarith

-- Strict vs non-strict inequalities and mixed bounds

theorem int_strict_plus_nonstrict (x y z w : Int)
    (h1 : x ≤ y) (h2 : y < z) (h3 : z ≤ w) : x < w := by
  tc_linarith

theorem int_strict_contradiction_eq (x y : Int) (h1 : x < y) (h2 : x = y) : False := by
  tc_linarith

theorem int_strict_goal_from_bounds (x y : Int) (h1 : 2 * x < 6) (h2 : y ≤ x) : y < 3 := by
  tc_linarith

theorem int_ge_gt_hyps (x y z : Int) (h1 : x ≥ 2) (h2 : y > x) (h3 : z ≥ y + 1) : z > 3 := by
  tc_linarith

theorem int_ge_goal (x y : Int) (h1 : x ≥ 5) (h2 : y ≤ 2) : x - y ≥ 3 := by
  tc_linarith

theorem int_gt_goal (x y : Int) (h1 : x ≥ 5) (h2 : y ≤ 2) : x - y > 2 := by
  tc_linarith

-- Equality constraints and equality goals

theorem int_eq_goal_x (x y : Int) (h1 : x + y = 5) (h2 : x - y = 1) : x = 3 := by
  tc_linarith

theorem int_eq_goal_y (x y : Int) (h1 : x + y = 5) (h2 : x - y = 1) : y = 2 := by
  tc_linarith

theorem int_eq_goal_three_vars (x y z : Int)
    (h1 : x + y + z = 6) (h2 : x - y = 0) (h3 : y - z = 0) : x = 2 := by
  tc_linarith

theorem int_eq_zero_const_contra (x : Int) (h : x + 1 = x) : False := by
  tc_linarith

-- Negated hypotheses

theorem int_not_le_hyp (x : Int) (h1 : ¬ (x ≤ 5)) (h2 : x ≤ 3) : False := by
  tc_linarith

theorem int_not_lt_hyp (x : Int) (h1 : ¬ (x < 5)) (h2 : x < 5) : False := by
  tc_linarith

theorem int_not_ge_hyp (x : Int) (h1 : ¬ (x ≥ 3)) (h2 : 5 ≤ x) : False := by
  tc_linarith

theorem int_not_gt_hyp (x : Int) (h1 : ¬ (x > 5)) (h2 : 6 ≤ x) : False := by
  tc_linarith

theorem int_not_le_goal_chain (x y z : Int) (h1 : ¬ (x ≤ y)) (h2 : ¬ (y ≤ z)) : z < x := by
  tc_linarith

-- Constant and negation edge cases

theorem int_neg_mul_var (x y : Int) (h1 : (-2) * x + y ≤ 1) (h2 : 2 * x - y ≤ -2) : False := by
  tc_linarith

theorem int_double_neg_var (x : Int) (h1 : -(-x) ≤ 3) (h2 : 4 ≤ x) : False := by
  tc_linarith

theorem int_const_contra_strict (h : (5 : Int) < 3) : False := by
  tc_linarith

theorem int_const_contra_non_strict (h : (5 : Int) ≤ 3) : False := by
  tc_linarith

theorem int_trivial_le_const : (3 : Int) ≤ 5 := by
  tc_linarith

-- PureNSA.Q (rationals)

theorem q_multi_constraint (x y : PureNSA.Q)
    (h1 : 2 * x + 3 * y ≤ 7) (h2 : -x + y ≤ 1) (h3 : -x - 4 * y ≤ -9) : False := by
  tc_linarith

theorem q_strict_non_strict (x y z : PureNSA.Q)
    (h1 : x < y) (h2 : 2 * y ≤ 3 * z) (h3 : 3 * z ≤ 2 * x) : False := by
  tc_linarith

theorem q_eq_from_squeeze (x y : PureNSA.Q)
    (h1 : x + y = 4) (h2 : 2 * x - y = 2) : x = 2 := by
  tc_linarith

theorem q_fractional_fm (x y : PureNSA.Q)
    (h1 : 3 * x + 2 * y ≤ 6) (h2 : 2 * x + 5 * y ≤ 10) (h3 : -x - y ≤ -3) : False := by
  tc_linarith

theorem q_not_le_not_lt (x y : PureNSA.Q)
    (h1 : ¬ (x ≤ y)) : y < x := by
  tc_linarith

-- PureNSA.R (reals)

theorem r_three_var_weighted (x y z : PureNSA.R)
    (h1 : 2 * x - y + z ≤ 5) (h2 : x + 2 * y - z ≤ 4) (h3 : -3 * x - y ≤ -10) : False := by
  tc_linarith

theorem r_strict_goal (x y z : PureNSA.R)
    (h1 : x < y + 1) (h2 : y ≤ z - 2) (h3 : z < 10) : x < 9 := by
  tc_linarith

theorem r_eq_goal (x y : PureNSA.R)
    (h1 : x + 2 * y = 5) (h2 : x - y = 2) : x = 3 := by
  tc_linarith

theorem r_not_le_contra (a b : PureNSA.R) (h1 : ¬ (a ≤ b)) (h2 : a - b ≤ 0) : False := by
  tc_linarith

theorem r_sub_neg_coeffs (x y : PureNSA.R)
    (h1 : -(x - y) < 0) (h2 : x - 2 * y ≤ 0) : 0 < y := by
  tc_linarith

-- Generic TCLinearOrderedRing

theorem generic_trans {α : Type} [TCLinearOrderedRing α] (x y z : α)
    (h1 : x ≤ y) (h2 : y < z) : x < z := by
  tc_linarith

theorem generic_weighted {α : Type} [TCLinearOrderedRing α] (x y : α)
    (h1 : TCCommRing.ofInt 2 * x + y ≤ TCCommRing.ofInt 5)
    (h2 : x - y ≤ TCCommRing.ofInt 1) :
    TCCommRing.ofInt 3 * x ≤ TCCommRing.ofInt 6 := by
  tc_linarith

theorem generic_eq_goal {α : Type} [TCLinearOrderedRing α] (x y : α)
    (h1 : x ≤ y) (h2 : y ≤ x) : x = y := by
  tc_linarith

theorem generic_zero_one_contra {α : Type} [TCLinearOrderedRing α]
    (h : (TCCommRing.one : α) ≤ TCCommRing.zero) : False := by
  tc_linarith

end LinarithRegressions

end TechCore.Tactic
