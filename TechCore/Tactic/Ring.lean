/-
  TechCore.Tactic.Ring
  Pure Lean 4.36.0 (Init + Rationals + Reals only — zero Mathlib, zero sorry,
  zero native_decide, zero custom axioms).

  Proof-producing reflective commutative ring / polynomial normalizer tactics
  `tc_ring` and `tc_ring_nf`, working over `Nat` (commutative semiring via `Int`
  cast), `Int`, `PureNSA.Q`, `PureNSA.R`, `PureNSA.Hyperreal` (`*ℝ`), and any
  type with a `TCCommRing` instance.
-/
import Lean
import TechCore.Analysis.Nonstandard.Rationals
import TechCore.Analysis.Nonstandard.Reals
import TechCore.Analysis.Nonstandard.Hyperreal

set_option autoImplicit false

namespace TechCore.Tactic

-- ============================================================================
-- Part 1: Commutative Ring Typeclass
-- ============================================================================

/-- Minimal zero-Mathlib commutative ring typeclass for `tc_ring`. -/
class TCCommRing (α : Type) extends Add α, Sub α, Neg α, Mul α, HPow α Nat α where
  zero : α
  one : α
  ofInt : Int → α
  add_assoc : ∀ a b c : α, a + b + c = a + (b + c)
  add_comm : ∀ a b : α, a + b = b + a
  zero_add : ∀ a : α, zero + a = a
  add_neg_cancel : ∀ a : α, a + -a = zero
  sub_eq_add_neg : ∀ a b : α, a - b = a + -b
  mul_assoc : ∀ a b c : α, a * b * c = a * (b * c)
  mul_comm : ∀ a b : α, a * b = b * a
  one_mul : ∀ a : α, one * a = a
  left_distrib : ∀ a b c : α, a * (b + c) = a * b + a * c
  pow_zero : ∀ a : α, a ^ 0 = one
  pow_succ : ∀ (a : α) (n : Nat), a ^ (n + 1) = a ^ n * a
  ofInt_zero : ofInt 0 = zero
  ofInt_one : ofInt 1 = one
  ofInt_add : ∀ m n : Int, ofInt (m + n) = ofInt m + ofInt n
  ofInt_neg : ∀ m : Int, ofInt (-m) = -ofInt m
  ofInt_mul : ∀ m n : Int, ofInt (m * n) = ofInt m * ofInt n

namespace TCCommRing

variable {α : Type} [TCCommRing α]

theorem add_zero (a : α) : a + zero = a := by
  rw [add_comm, zero_add]

theorem neg_add_cancel (a : α) : -a + a = zero := by
  rw [add_comm, add_neg_cancel]

theorem mul_one (a : α) : a * one = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : α) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem zero_mul (a : α) : zero * a = zero := by
  have h1 : zero * a + zero * a = zero * a + zero := by
    rw [← right_distrib, zero_add, add_zero]
  have h2 := congrArg (fun x => x + -(zero * a)) h1
  simpa only [add_assoc, add_neg_cancel, add_zero] using h2

theorem mul_zero (a : α) : a * zero = zero := by
  rw [mul_comm, zero_mul]

theorem neg_zero : -(zero : α) = zero := by
  have := add_neg_cancel (zero : α)
  rwa [zero_add] at this

theorem neg_neg (a : α) : -(-a) = a := by
  have h1 : -(-a) = -(-a) + (-a + a) := by rw [neg_add_cancel, add_zero]
  rw [← add_assoc, neg_add_cancel, zero_add] at h1
  exact h1

theorem neg_add (a b : α) : -(a + b) = -a + -b := by
  have h1 : (a + b) + (-a + -b) = zero := by
    calc (a + b) + (-a + -b)
        = ((a + b) + -a) + -b := (add_assoc _ _ _).symm
      _ = (a + (b + -a)) + -b := by rw [add_assoc a b (-a)]
      _ = (a + (-a + b)) + -b := by rw [add_comm b (-a)]
      _ = ((a + -a) + b) + -b := by rw [← add_assoc a (-a) b]
      _ = b + -b := by rw [add_neg_cancel, zero_add]
      _ = zero := add_neg_cancel b
  have h2 := congrArg (fun x => -(a + b) + x) h1
  rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h2
  exact h2.symm

theorem neg_mul (a b : α) : -a * b = -(a * b) := by
  have h1 : a * b + -a * b = zero := by
    rw [← right_distrib, add_neg_cancel, zero_mul]
  have h2 := congrArg (fun x => -(a * b) + x) h1
  rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h2
  exact h2

theorem mul_neg (a b : α) : a * -b = -(a * b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem add_left_comm (a b c : α) : a + (b + c) = b + (a + c) := by
  rw [← add_assoc, add_comm a b, add_assoc]

theorem mul_left_comm (a b c : α) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]

theorem pow_add (a : α) (m : Nat) : ∀ n : Nat, a ^ (m + n) = a ^ m * a ^ n
  | 0 => by rw [Nat.add_zero, pow_zero, mul_one]
  | n + 1 => by
    rw [← Nat.add_assoc, pow_succ, pow_add a m n, pow_succ, mul_assoc]

theorem pow_one (a : α) : a ^ 1 = a := by
  change a ^ (0 + 1) = a
  rw [pow_succ, pow_zero, one_mul]

theorem ofInt_sub (m n : Int) : ofInt (α := α) (m - n) = ofInt m - ofInt n := by
  rw [Int.sub_eq_add_neg, ofInt_add, ofInt_neg, sub_eq_add_neg]

end TCCommRing

-- Instances for Int, PureNSA.Q, PureNSA.R

instance instTCCommRingInt : TCCommRing Int where
  zero := 0
  one := 1
  ofInt := id
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_neg_cancel := Int.add_right_neg
  sub_eq_add_neg := fun _ _ => Int.sub_eq_add_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add
  pow_zero := fun a => Int.pow_zero a
  pow_succ := fun a n => Int.pow_succ a n
  ofInt_zero := rfl
  ofInt_one := rfl
  ofInt_add := fun _ _ => rfl
  ofInt_neg := fun _ => rfl
  ofInt_mul := fun _ _ => rfl

instance instTCCommRingQ : TCCommRing PureNSA.Q where
  zero := 0
  one := 1
  ofInt := PureNSA.Q.ofInt
  add_assoc := PureNSA.Q.add_assoc
  add_comm := PureNSA.Q.add_comm
  zero_add := PureNSA.Q.zero_add
  add_neg_cancel := PureNSA.Q.add_neg_cancel
  sub_eq_add_neg := PureNSA.Q.sub_eq_add_neg
  mul_assoc := PureNSA.Q.mul_assoc
  mul_comm := PureNSA.Q.mul_comm
  one_mul := PureNSA.Q.one_mul
  left_distrib := PureNSA.Q.left_distrib
  pow_zero := PureNSA.Q.pow_zero
  pow_succ := PureNSA.Q.pow_succ
  ofInt_zero := rfl
  ofInt_one := rfl
  ofInt_add := fun m n => by
    apply Quotient.sound
    change (m + n) * (1 * 1) = (m * 1 + n * 1) * 1
    omega
  ofInt_neg := fun m => by
    apply Quotient.sound
    change (-m) * 1 = (-m) * 1
    rfl
  ofInt_mul := fun m n => by
    apply Quotient.sound
    change (m * n) * (1 * 1) = (m * n) * 1
    grind

instance instTCCommRingR : TCCommRing PureNSA.R where
  zero := 0
  one := 1
  ofInt := PureNSA.R.ofInt
  add_assoc := PureNSA.R.add_assoc
  add_comm := PureNSA.R.add_comm
  zero_add := PureNSA.R.zero_add
  add_neg_cancel := PureNSA.R.add_neg_cancel
  sub_eq_add_neg := PureNSA.R.sub_eq_add_neg
  mul_assoc := PureNSA.R.mul_assoc
  mul_comm := PureNSA.R.mul_comm
  one_mul := PureNSA.R.one_mul
  left_distrib := PureNSA.R.left_distrib
  pow_zero := PureNSA.R.pow_zero
  pow_succ := PureNSA.R.pow_succ
  ofInt_zero := rfl
  ofInt_one := rfl
  ofInt_add := fun m n => by
    change PureNSA.R.ofQ (PureNSA.Q.ofInt (m + n)) =
      PureNSA.R.ofQ (PureNSA.Q.ofInt m) + PureNSA.R.ofQ (PureNSA.Q.ofInt n)
    rw [← PureNSA.R.ofQ_add]
    exact congrArg PureNSA.R.ofQ (instTCCommRingQ.ofInt_add m n)
  ofInt_neg := fun m => by
    change PureNSA.R.ofQ (PureNSA.Q.ofInt (-m)) = -PureNSA.R.ofQ (PureNSA.Q.ofInt m)
    rw [← PureNSA.R.ofQ_neg]
    exact congrArg PureNSA.R.ofQ (instTCCommRingQ.ofInt_neg m)
  ofInt_mul := fun m n => by
    change PureNSA.R.ofQ (PureNSA.Q.ofInt (m * n)) =
      PureNSA.R.ofQ (PureNSA.Q.ofInt m) * PureNSA.R.ofQ (PureNSA.Q.ofInt n)
    rw [← PureNSA.R.ofQ_mul]
    exact congrArg PureNSA.R.ofQ (instTCCommRingQ.ofInt_mul m n)

/-- Embedding of `Int` into `PureNSA.Hyperreal` (`*ℝ`). -/
def hyperrealOfInt (z : Int) : PureNSA.Hyperreal :=
  PureNSA.Hyperreal.ofReal (PureNSA.R.ofInt z)

instance instTCCommRingHyperreal : TCCommRing PureNSA.Hyperreal where
  zero := 0
  one := 1
  ofInt := hyperrealOfInt
  add_assoc := PureNSA.Hyperreal.add_assoc
  add_comm := PureNSA.Hyperreal.add_comm
  zero_add := PureNSA.Hyperreal.zero_add
  add_neg_cancel := PureNSA.Hyperreal.add_neg_cancel
  sub_eq_add_neg := PureNSA.Hyperreal.sub_eq_add_neg
  mul_assoc := PureNSA.Hyperreal.mul_assoc
  mul_comm := PureNSA.Hyperreal.mul_comm
  one_mul := PureNSA.Hyperreal.one_mul
  left_distrib := PureNSA.Hyperreal.left_distrib
  pow_zero := PureNSA.Hyperreal.pow_zero
  pow_succ := PureNSA.Hyperreal.pow_succ
  ofInt_zero := rfl
  ofInt_one := rfl
  ofInt_add := fun m n => by
    change PureNSA.Hyperreal.ofReal (PureNSA.R.ofInt (m + n)) =
      PureNSA.Hyperreal.ofReal (PureNSA.R.ofInt m) +
        PureNSA.Hyperreal.ofReal (PureNSA.R.ofInt n)
    rw [← PureNSA.Hyperreal.ofReal_add]
    exact congrArg PureNSA.Hyperreal.ofReal (instTCCommRingR.ofInt_add m n)
  ofInt_neg := fun m => by
    change PureNSA.Hyperreal.ofReal (PureNSA.R.ofInt (-m)) =
      -PureNSA.Hyperreal.ofReal (PureNSA.R.ofInt m)
    rw [← PureNSA.Hyperreal.ofReal_neg]
    exact congrArg PureNSA.Hyperreal.ofReal (instTCCommRingR.ofInt_neg m)
  ofInt_mul := fun m n => by
    change PureNSA.Hyperreal.ofReal (PureNSA.R.ofInt (m * n)) =
      PureNSA.Hyperreal.ofReal (PureNSA.R.ofInt m) *
        PureNSA.Hyperreal.ofReal (PureNSA.R.ofInt n)
    rw [← PureNSA.Hyperreal.ofReal_mul]
    exact congrArg PureNSA.Hyperreal.ofReal (instTCCommRingR.ofInt_mul m n)

-- Type-specific symbolic exponent lemmas for reliable `simp only` preprocessing
theorem int_pow_add (a : Int) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n :=
  TCCommRing.pow_add (α := Int) a m n
theorem int_pow_one (a : Int) : a ^ 1 = a := TCCommRing.pow_one (α := Int) a

theorem q_pow_add (a : PureNSA.Q) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n :=
  TCCommRing.pow_add (α := PureNSA.Q) a m n
theorem q_pow_one (a : PureNSA.Q) : a ^ 1 = a := TCCommRing.pow_one (α := PureNSA.Q) a

theorem r_pow_add (a : PureNSA.R) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n :=
  TCCommRing.pow_add (α := PureNSA.R) a m n
theorem r_pow_one (a : PureNSA.R) : a ^ 1 = a := TCCommRing.pow_one (α := PureNSA.R) a

theorem hyp_pow_add (a : PureNSA.Hyperreal) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n :=
  TCCommRing.pow_add (α := PureNSA.Hyperreal) a m n
theorem hyp_pow_one (a : PureNSA.Hyperreal) : a ^ 1 = a :=
  TCCommRing.pow_one (α := PureNSA.Hyperreal) a

-- ============================================================================
-- Part 2: Reflected Polynomial Normal Form (Sorted Distributed Representation)
-- ============================================================================

/-- A monomial is a sorted list of variable indices (with multiplicity). -/
abbrev Mono := List Nat

/-- A term is an integer coefficient paired with a monomial. -/
abbrev Term := Int × Mono

/-- A polynomial is a list of terms sorted by `monoCmp`, with no zero coefficients
    and no duplicate monomials. -/
abbrev Poly := List Term

/-- Total order on monomials (lexicographic). -/
def monoCmp : Mono → Mono → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
    if x < y then .lt
    else if x > y then .gt
    else monoCmp xs ys

/-- Insert a variable index into a sorted monomial. -/
def monoInsert (x : Nat) : Mono → Mono
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: monoInsert x ys

/-- Multiply two sorted monomials (structurally recursive, avoids `Acc.rec`). -/
def monoMul : Mono → Mono → Mono
  | [], ys => ys
  | x :: xs, ys => monoInsert x (monoMul xs ys)

/-- Insert a term into a sorted polynomial, combining like monomials and dropping zeros. -/
def polyInsert (t : Term) : Poly → Poly
  | [] => if t.1 == 0 then [] else [t]
  | u :: us =>
    if t.1 == 0 then u :: us
    else
      match monoCmp t.2 u.2 with
      | .lt => t :: u :: us
      | .gt => u :: polyInsert t us
      | .eq =>
        let c := t.1 + u.1
        if c == 0 then us else (c, u.2) :: us

/-- Add two polynomials. -/
def polyAdd : Poly → Poly → Poly
  | [], q => q
  | t :: ts, q => polyInsert t (polyAdd ts q)

/-- Negate a polynomial. -/
def polyNeg (p : Poly) : Poly :=
  p.map (fun t => (-t.1, t.2))

/-- Subtract two polynomials. -/
def polySub (p q : Poly) : Poly :=
  polyAdd p (polyNeg q)

/-- Multiply a polynomial by a single term. -/
def polyMulTerm (t : Term) (p : Poly) : Poly :=
  if t.1 == 0 then []
  else p.foldr (fun u acc => polyInsert (t.1 * u.1, monoMul t.2 u.2) acc) []

/-- Multiply two polynomials. -/
def polyMul : Poly → Poly → Poly
  | [], _ => []
  | t :: ts, q => polyAdd (polyMulTerm t q) (polyMul ts q)

/-- Raise a polynomial to a natural-number power. -/
def polyPow (p : Poly) : Nat → Poly
  | 0 => [(1, [])]
  | n + 1 => polyMul (polyPow p n) p

/-- Reflected ring expression syntax. -/
inductive RExpr where
  | const : Int → RExpr
  | var : Nat → RExpr
  | add : RExpr → RExpr → RExpr
  | sub : RExpr → RExpr → RExpr
  | neg : RExpr → RExpr
  | mul : RExpr → RExpr → RExpr
  | pow : RExpr → Nat → RExpr
  deriving Repr, DecidableEq

/-- Normalize an `RExpr` into a canonical `Poly`. -/
def RExpr.normalize : RExpr → Poly
  | .const c => if c == 0 then [] else [(c, [])]
  | .var i => [(1, [i])]
  | .add a b => polyAdd a.normalize b.normalize
  | .sub a b => polySub a.normalize b.normalize
  | .neg a => polyNeg a.normalize
  | .mul a b => polyMul a.normalize b.normalize
  | .pow a n => polyPow a.normalize n

-- ============================================================================
-- Part 3: Semantics and Soundness Proofs
-- ============================================================================

section Soundness

variable {α : Type} [TCCommRing α]

def evalMono (env : Nat → α) : Mono → α
  | [] => TCCommRing.one
  | x :: xs => env x * evalMono env xs

def evalTerm (env : Nat → α) (t : Term) : α :=
  TCCommRing.ofInt t.1 * evalMono env t.2

def evalPoly (env : Nat → α) : Poly → α
  | [] => TCCommRing.zero
  | t :: ts => evalTerm env t + evalPoly env ts

def RExpr.eval (env : Nat → α) : RExpr → α
  | .const c => TCCommRing.ofInt c
  | .var i => env i
  | .add a b => a.eval env + b.eval env
  | .sub a b => a.eval env - b.eval env
  | .neg a => -(a.eval env)
  | .mul a b => a.eval env * b.eval env
  | .pow a n => (a.eval env) ^ n

private theorem monoCmp_eq_iff : ∀ {m₁ m₂ : Mono}, monoCmp m₁ m₂ = .eq → m₁ = m₂
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [monoCmp] at h
  | _ :: _, [], h => by simp [monoCmp] at h
  | x :: xs, y :: ys, h => by
    unfold monoCmp at h
    by_cases hlt : x < y
    · simp [hlt] at h
    · by_cases hgt : x > y
      · simp [hlt, hgt] at h
      · simp [hlt, hgt] at h
        have hxy : x = y := by omega
        rw [hxy, monoCmp_eq_iff h]

theorem evalMono_insert (env : Nat → α) (x : Nat) : ∀ (ys : Mono),
    evalMono env (monoInsert x ys) = env x * evalMono env ys
  | [] => by simp [monoInsert, evalMono]
  | y :: ys => by
    unfold monoInsert
    by_cases h : x ≤ y
    · simp [h, evalMono]
    · simp only [h, ↓reduceIte, evalMono]
      rw [evalMono_insert env x ys, TCCommRing.mul_left_comm]

theorem evalMono_mul (env : Nat → α) : ∀ (m₁ m₂ : Mono),
    evalMono env (monoMul m₁ m₂) = evalMono env m₁ * evalMono env m₂
  | [], m₂ => by simp [monoMul, evalMono, TCCommRing.one_mul]
  | x :: xs, m₂ => by
    simp only [monoMul, evalMono]
    rw [evalMono_insert, evalMono_mul env xs m₂, TCCommRing.mul_assoc]

theorem evalTerm_zero (env : Nat → α) (m : Mono) :
    evalTerm env (0, m) = TCCommRing.zero := by
  simp [evalTerm, TCCommRing.ofInt_zero, TCCommRing.zero_mul]

theorem evalTerm_mul (env : Nat → α) (t u : Term) :
    evalTerm env (t.1 * u.1, monoMul t.2 u.2) = evalTerm env t * evalTerm env u := by
  simp only [evalTerm, TCCommRing.ofInt_mul, evalMono_mul]
  calc (TCCommRing.ofInt t.1 * TCCommRing.ofInt u.1) * (evalMono env t.2 * evalMono env u.2)
      = TCCommRing.ofInt t.1 * (TCCommRing.ofInt u.1 * (evalMono env t.2 * evalMono env u.2)) :=
          TCCommRing.mul_assoc _ _ _
    _ = TCCommRing.ofInt t.1 * (evalMono env t.2 * (TCCommRing.ofInt u.1 * evalMono env u.2)) := by
          rw [TCCommRing.mul_left_comm (TCCommRing.ofInt u.1) (evalMono env t.2)]
    _ = (TCCommRing.ofInt t.1 * evalMono env t.2) * (TCCommRing.ofInt u.1 * evalMono env u.2) :=
          (TCCommRing.mul_assoc _ _ _).symm

theorem evalPoly_insert (env : Nat → α) (t : Term) : ∀ (p : Poly),
    evalPoly env (polyInsert t p) = evalTerm env t + evalPoly env p
  | [] => by
    unfold polyInsert
    by_cases h0 : (t.1 == 0) = true
    · have ht0 : t.1 = 0 := by simpa using h0
      rw [ite_eq_left h0]
      simp only [evalPoly, TCCommRing.add_zero]
      rw [show t = (0, t.2) from Prod.ext ht0 rfl, evalTerm_zero]
    · simp [h0, evalPoly, TCCommRing.add_zero]
  | u :: us => by
    unfold polyInsert
    by_cases h0 : (t.1 == 0) = true
    · have ht0 : t.1 = 0 := by simpa using h0
      rw [ite_eq_left h0, show t = (0, t.2) from Prod.ext ht0 rfl, evalTerm_zero, TCCommRing.zero_add]
    · rw [ite_eq_right h0]
      cases hcmp : monoCmp t.2 u.2
      · -- lt
        simp only [evalPoly]
      · -- eq
        have hm : t.2 = u.2 := monoCmp_eq_iff hcmp
        dsimp only
        by_cases hc : ((t.1 + u.1) == 0) = true
        · have hc0 : t.1 + u.1 = 0 := by simpa using hc
          rw [ite_eq_left hc]
          simp only [evalPoly]
          rw [← TCCommRing.add_assoc, show evalTerm env t + evalTerm env u = TCCommRing.zero from by
            simp only [evalTerm, ← hm, ← TCCommRing.right_distrib, ← TCCommRing.ofInt_add,
              hc0, TCCommRing.ofInt_zero, TCCommRing.zero_mul]]
          rw [TCCommRing.zero_add]
        · rw [ite_eq_right hc]
          simp only [evalPoly]
          rw [← TCCommRing.add_assoc]
          congr 1
          simp only [evalTerm, ← hm, ← TCCommRing.right_distrib, ← TCCommRing.ofInt_add]
      · -- gt
        simp only [evalPoly]
        rw [evalPoly_insert env t us, TCCommRing.add_left_comm]

theorem evalPoly_add (env : Nat → α) : ∀ (p q : Poly),
    evalPoly env (polyAdd p q) = evalPoly env p + evalPoly env q
  | [], q => by simp [polyAdd, evalPoly, TCCommRing.zero_add]
  | t :: ts, q => by
    simp only [polyAdd, evalPoly]
    rw [evalPoly_insert, evalPoly_add env ts q, TCCommRing.add_assoc]

theorem evalPoly_neg (env : Nat → α) : ∀ (p : Poly),
    evalPoly env (polyNeg p) = -evalPoly env p
  | [] => by simp [polyNeg, evalPoly, TCCommRing.neg_zero]
  | t :: ts => by
    have ih := evalPoly_neg env ts
    simp only [polyNeg, List.map_cons, evalPoly]
    rw [show evalTerm env (-t.1, t.2) = -evalTerm env t from by
      simp [evalTerm, TCCommRing.ofInt_neg, TCCommRing.neg_mul]]
    change -evalTerm env t + evalPoly env (polyNeg ts) = -(evalTerm env t + evalPoly env ts)
    rw [ih, TCCommRing.neg_add]

theorem evalPoly_sub (env : Nat → α) (p q : Poly) :
    evalPoly env (polySub p q) = evalPoly env p - evalPoly env q := by
  rw [polySub, evalPoly_add, evalPoly_neg, TCCommRing.sub_eq_add_neg]

private theorem evalPoly_mulTerm_aux (env : Nat → α) (t : Term) : ∀ (p : Poly),
    evalPoly env (p.foldr (fun u acc => polyInsert (t.1 * u.1, monoMul t.2 u.2) acc) []) =
      evalTerm env t * evalPoly env p
  | [] => by simp [evalPoly, TCCommRing.mul_zero]
  | u :: us => by
    simp only [List.foldr_cons, evalPoly]
    rw [evalPoly_insert, evalTerm_mul, evalPoly_mulTerm_aux env t us, TCCommRing.left_distrib]

theorem evalPoly_mulTerm (env : Nat → α) (t : Term) (p : Poly) :
    evalPoly env (polyMulTerm t p) = evalTerm env t * evalPoly env p := by
  unfold polyMulTerm
  by_cases h0 : (t.1 == 0) = true
  · have ht0 : t.1 = 0 := by simpa using h0
    rw [ite_eq_left h0, evalPoly, show t = (0, t.2) from Prod.ext ht0 rfl,
      evalTerm_zero, TCCommRing.zero_mul]
  · rw [ite_eq_right h0]
    exact evalPoly_mulTerm_aux env t p

theorem evalPoly_mul (env : Nat → α) : ∀ (p q : Poly),
    evalPoly env (polyMul p q) = evalPoly env p * evalPoly env q
  | [], q => by simp [polyMul, evalPoly, TCCommRing.zero_mul]
  | t :: ts, q => by
    simp only [polyMul, evalPoly]
    rw [evalPoly_add, evalPoly_mulTerm, evalPoly_mul env ts q, TCCommRing.right_distrib]

theorem evalPoly_pow (env : Nat → α) (p : Poly) : ∀ (n : Nat),
    evalPoly env (polyPow p n) = (evalPoly env p) ^ n
  | 0 => by
    simp [polyPow, evalPoly, evalTerm, evalMono, TCCommRing.ofInt_one,
      TCCommRing.one_mul, TCCommRing.add_zero, TCCommRing.pow_zero]
  | n + 1 => by
    simp only [polyPow, evalPoly_mul, evalPoly_pow env p n, TCCommRing.pow_succ]

theorem RExpr.eval_eq_evalPoly (env : Nat → α) : ∀ (e : RExpr),
    e.eval env = evalPoly env e.normalize
  | .const c => by
    simp only [RExpr.eval, RExpr.normalize]
    by_cases h0 : (c == 0) = true
    · have hc0 : c = 0 := by simpa using h0
      rw [ite_eq_left h0, evalPoly, hc0, TCCommRing.ofInt_zero]
    · rw [ite_eq_right h0]
      simp only [evalPoly, evalTerm, evalMono, TCCommRing.mul_one, TCCommRing.add_zero]
  | .var i => by
    simp [RExpr.eval, RExpr.normalize, evalPoly, evalTerm, evalMono,
      TCCommRing.ofInt_one, TCCommRing.one_mul, TCCommRing.mul_one, TCCommRing.add_zero]
  | .add a b => by
    simp only [RExpr.eval, RExpr.normalize, evalPoly_add, RExpr.eval_eq_evalPoly env a,
      RExpr.eval_eq_evalPoly env b]
  | .sub a b => by
    simp only [RExpr.eval, RExpr.normalize, evalPoly_sub, RExpr.eval_eq_evalPoly env a,
      RExpr.eval_eq_evalPoly env b]
  | .neg a => by
    simp only [RExpr.eval, RExpr.normalize, evalPoly_neg, RExpr.eval_eq_evalPoly env a]
  | .mul a b => by
    simp only [RExpr.eval, RExpr.normalize, evalPoly_mul, RExpr.eval_eq_evalPoly env a,
      RExpr.eval_eq_evalPoly env b]
  | .pow a n => by
    simp only [RExpr.eval, RExpr.normalize, evalPoly_pow, RExpr.eval_eq_evalPoly env a]

/-- Master soundness theorem for `tc_ring`: equal normalized polynomials imply equal evaluations. -/
theorem RExpr.eq_of_normalize_eq (env : Nat → α) (e₁ e₂ : RExpr)
    (h : e₁.normalize = e₂.normalize) : e₁.eval env = e₂.eval env := by
  rw [RExpr.eval_eq_evalPoly env e₁, RExpr.eval_eq_evalPoly env e₂, h]

/-- Helper to bridge `Nat` equalities to `Int` equalities for `tc_ring`. -/
theorem nat_eq_of_intCast_eq {a b : Nat} (h : (a : Int) = (b : Int)) : a = b :=
  Int.ofNat.inj h

end Soundness

-- ============================================================================
-- Part 4: MetaM Reifier and `tc_ring` Tactic
-- ============================================================================

open Lean Meta Elab Tactic

/-- Extract a natural-number literal if `e` is a concrete `Nat` (fuel-bounded). -/
def getNatLitAux : Nat → Expr → MetaM (Option Nat)
  | 0, _ => return none
  | fuel + 1, e => do
    let e ← instantiateMVars e
    match e with
    | .lit (.natVal n) => return some n
    | .app (.const ``Nat.succ _) a =>
      return (← getNatLitAux fuel a).map (· + 1)
    | .const ``Nat.zero _ => return some 0
    | _ =>
      if e.isAppOfArity ``OfNat.ofNat 3 then
        getNatLitAux fuel (e.getArg! 1)
      else
        return none

def getNatLit? (e : Expr) : MetaM (Option Nat) := getNatLitAux 512 e

/-- Extract an integer literal if `e` is a concrete `Int`, `Nat`, `Q`, or `R` integer constant. -/
def getIntLitAux : Nat → Expr → MetaM (Option Int)
  | 0, _ => return none
  | fuel + 1, e => do
    let e ← instantiateMVars e
    if e.isAppOfArity ``OfNat.ofNat 3 then
      return (← getNatLit? (e.getArg! 1)).map Int.ofNat
    if e.isAppOfArity ``Int.ofNat 1 then
      return (← getNatLit? (e.getArg! 0)).map Int.ofNat
    if e.isAppOfArity ``Int.negSucc 1 then
      return (← getNatLit? (e.getArg! 0)).map Int.negSucc
    if e.isAppOfArity ``Neg.neg 3 then
      return (← getIntLitAux fuel (e.getArg! 2)).map (-·)
    if e.isAppOfArity ``PureNSA.Q.ofInt 1 then
      return ← getIntLitAux fuel (e.getArg! 0)
    if e.isAppOfArity ``PureNSA.Q.ofNat 1 then
      return (← getNatLit? (e.getArg! 0)).map Int.ofNat
    if e.isAppOfArity ``PureNSA.R.ofInt 1 then
      return ← getIntLitAux fuel (e.getArg! 0)
    if e.isAppOfArity ``PureNSA.R.ofNat 1 then
      return (← getNatLit? (e.getArg! 0)).map Int.ofNat
    if e.isAppOfArity ``PureNSA.R.ofQ 1 then
      return ← getIntLitAux fuel (e.getArg! 0)
    if e.isAppOfArity ``PureNSA.Hyperreal.ofReal 1 then
      return ← getIntLitAux fuel (e.getArg! 0)
    if e.isAppOfArity ``PureNSA.Hyperreal.ofQ 1 then
      return ← getIntLitAux fuel (e.getArg! 0)
    if e.isAppOfArity ``PureNSA.Hyperreal.ofNat 1 then
      return (← getNatLit? (e.getArg! 0)).map Int.ofNat
    if e.isAppOfArity ``hyperrealOfInt 1 then
      return ← getIntLitAux fuel (e.getArg! 0)
    if e.isAppOfArity ``TCCommRing.ofInt 3 then
      return ← getIntLitAux fuel (e.getArg! 2)
    if e.isAppOfArity ``TCCommRing.zero 2 then
      return some 0
    if e.isAppOfArity ``TCCommRing.one 2 then
      return some 1
    if e.isAppOfArity ``Nat.cast 3 || e.isAppOfArity ``NatCast.natCast 3 then
      return (← getNatLit? (e.getArg! 2)).map Int.ofNat
    if e.isAppOfArity ``Int.cast 3 || e.isAppOfArity ``IntCast.intCast 3 then
      return ← getIntLitAux fuel (e.getArg! 2)
    return (← getNatLit? e).map Int.ofNat

def getIntLit? (e : Expr) : MetaM (Option Int) := getIntLitAux 256 e

/-- Reification state mapping variable atoms to indices. -/
structure ReifyState where
  vars : Array Expr := #[]

/-- Get or insert an atom expression in `ReifyState`. -/
def internAtom (e : Expr) (st : IO.Ref ReifyState) : MetaM Nat := do
  let s ← st.get
  for i in [:s.vars.size] do
    if ← isDefEq s.vars[i]! e then
      return i
  let idx := s.vars.size
  st.set { vars := s.vars.push e }
  return idx

/-- Reify an expression of ring type `α` into an `RExpr` (fuel-bounded). -/
def reifyExprAux (α : Expr) (st : IO.Ref ReifyState) : Nat → Expr → MetaM Expr
  | 0, e => do
    let idx ← internAtom e st
    return mkApp (mkConst ``RExpr.var) (toExpr idx)
  | fuel + 1, e => do
    let e ← instantiateMVars e
    -- Binary add
    if e.isAppOfArity ``HAdd.hAdd 6 then
      let a ← reifyExprAux α st fuel (e.getArg! 4)
      let b ← reifyExprAux α st fuel (e.getArg! 5)
      return mkApp2 (mkConst ``RExpr.add) a b
    -- Binary sub
    if e.isAppOfArity ``HSub.hSub 6 then
      let a ← reifyExprAux α st fuel (e.getArg! 4)
      let b ← reifyExprAux α st fuel (e.getArg! 5)
      return mkApp2 (mkConst ``RExpr.sub) a b
    -- Binary mul
    if e.isAppOfArity ``HMul.hMul 6 then
      let a ← reifyExprAux α st fuel (e.getArg! 4)
      let b ← reifyExprAux α st fuel (e.getArg! 5)
      return mkApp2 (mkConst ``RExpr.mul) a b
    -- Unary neg (check integer literal first so `-3` becomes `const (-3)`)
    if e.isAppOfArity ``Neg.neg 3 then
      if let some z ← getIntLit? e then
        return mkApp (mkConst ``RExpr.const) (toExpr z)
      let a ← reifyExprAux α st fuel (e.getArg! 2)
      return mkApp (mkConst ``RExpr.neg) a
    -- Power with concrete Nat exponent
    if e.isAppOfArity ``HPow.hPow 6 then
      if let some n ← getNatLit? (e.getArg! 5) then
        let a ← reifyExprAux α st fuel (e.getArg! 4)
        return mkApp2 (mkConst ``RExpr.pow) a (toExpr n)
    -- Constant integer literal
    if let some z ← getIntLit? e then
      return mkApp (mkConst ``RExpr.const) (toExpr z)
    -- Also recognize `PureNSA.Q/R/Hyperreal` add/sub/neg/mul
    if e.isAppOfArity ``PureNSA.Q.add 2 || e.isAppOfArity ``PureNSA.R.add 2 ||
       e.isAppOfArity ``PureNSA.Hyperreal.add 2 then
      let a ← reifyExprAux α st fuel (e.getArg! 0)
      let b ← reifyExprAux α st fuel (e.getArg! 1)
      return mkApp2 (mkConst ``RExpr.add) a b
    if e.isAppOfArity ``PureNSA.Q.sub 2 || e.isAppOfArity ``PureNSA.R.sub 2 ||
       e.isAppOfArity ``PureNSA.Hyperreal.sub 2 then
      let a ← reifyExprAux α st fuel (e.getArg! 0)
      let b ← reifyExprAux α st fuel (e.getArg! 1)
      return mkApp2 (mkConst ``RExpr.sub) a b
    if e.isAppOfArity ``PureNSA.Q.neg 1 || e.isAppOfArity ``PureNSA.R.neg 1 ||
       e.isAppOfArity ``PureNSA.Hyperreal.neg 1 then
      let a ← reifyExprAux α st fuel (e.getArg! 0)
      return mkApp (mkConst ``RExpr.neg) a
    if e.isAppOfArity ``PureNSA.Q.mul 2 || e.isAppOfArity ``PureNSA.R.mul 2 ||
       e.isAppOfArity ``PureNSA.Hyperreal.mul 2 then
      let a ← reifyExprAux α st fuel (e.getArg! 0)
      let b ← reifyExprAux α st fuel (e.getArg! 1)
      return mkApp2 (mkConst ``RExpr.mul) a b
    -- Fall back to atom variable
    let idx ← internAtom e st
    return mkApp (mkConst ``RExpr.var) (toExpr idx)

def reifyExpr (α : Expr) (e : Expr) (st : IO.Ref ReifyState) : MetaM Expr :=
  reifyExprAux α st 512 e

/-- Build `env : Nat → α` from an array of variable expressions. -/
def buildEnvExpr (α : Expr) (zeroExpr : Expr) (vars : Array Expr) : MetaM Expr := do
  let natExpr := mkConst ``Nat
  let eqConst := mkConst ``Eq [Level.succ Level.zero]
  let decEqConst := mkConst ``Nat.decEq
  let iteConst := mkConst ``ite [Level.succ Level.zero]
  let mut body := zeroExpr
  for i in [:vars.size] do
    let idx := vars.size - 1 - i
    let v := vars[idx]!
    let idxExpr := toExpr idx
    let cond := mkApp3 eqConst natExpr (mkBVar 0) idxExpr
    let dec := mkApp2 decEqConst (mkBVar 0) idxExpr
    body := mkApp5 iteConst α cond dec v body
  return mkLambda `i .default natExpr body

-- ============================================================================
-- Part 5: Constant-Denominator Helpers for PureNSA.Q, PureNSA.R, Hyperreal
-- ============================================================================

section ConstDenomHelpers

theorem q_ofInt_ne_zero {z : Int} (hz : z ≠ 0) : PureNSA.Q.ofInt z ≠ 0 := by
  intro h
  have hex : PureNSA.PreQ.equiv (PureNSA.PreQ.ofInt z) (PureNSA.PreQ.ofInt 0) :=
    Quotient.exact h
  change z * 1 = 0 * 1 at hex
  omega

theorem r_ofInt_ne_zero {z : Int} (hz : z ≠ 0) : PureNSA.R.ofInt z ≠ 0 := by
  intro h
  have hlt_or_gt : z < 0 ∨ 0 < z := by omega
  rcases hlt_or_gt with hlt | hgt
  · have hq : PureNSA.Q.ofInt z < PureNSA.Q.ofInt 0 := by
      change z * 1 < 0 * 1; omega
    have hr : PureNSA.R.ofQ (PureNSA.Q.ofInt z) < PureNSA.R.ofQ (PureNSA.Q.ofInt 0) :=
      PureNSA.R.ofQ_lt_ofQ hq
    change PureNSA.R.ofInt z < 0 at hr
    rw [h] at hr
    exact PureNSA.R.lt_irrefl 0 hr
  · have hq : PureNSA.Q.ofInt 0 < PureNSA.Q.ofInt z := by
      change 0 * 1 < z * 1; omega
    have hr : PureNSA.R.ofQ (PureNSA.Q.ofInt 0) < PureNSA.R.ofQ (PureNSA.Q.ofInt z) :=
      PureNSA.R.ofQ_lt_ofQ hq
    change 0 < PureNSA.R.ofInt z at hr
    rw [h] at hr
    exact PureNSA.R.lt_irrefl 0 hr

theorem hyp_ofInt_ne_zero {z : Int} (hz : z ≠ 0) : hyperrealOfInt z ≠ 0 := by
  intro h
  have hlt_or_gt : z < 0 ∨ 0 < z := by omega
  rcases hlt_or_gt with hlt | hgt
  · have hq : PureNSA.Q.ofInt z < PureNSA.Q.ofInt 0 := by
      change z * 1 < 0 * 1; omega
    have hr : PureNSA.R.ofInt z < 0 := PureNSA.R.ofQ_lt_ofQ hq
    have hh : hyperrealOfInt z < 0 := PureNSA.Hyperreal.ofReal_lt_ofReal hr
    rw [h] at hh
    exact PureNSA.Hyperreal.lt_irrefl 0 hh
  · have hq : PureNSA.Q.ofInt 0 < PureNSA.Q.ofInt z := by
      change 0 * 1 < z * 1; omega
    have hr : 0 < PureNSA.R.ofInt z := PureNSA.R.ofQ_lt_ofQ hq
    have hh : 0 < hyperrealOfInt z := PureNSA.Hyperreal.ofReal_lt_ofReal hr
    rw [h] at hh
    exact PureNSA.Hyperreal.lt_irrefl 0 hh

theorem q_mul_div_cancel {a b : PureNSA.Q} (hb : b ≠ 0) : (a / b) * b = a := by
  change (a * PureNSA.Q.inv b) * b = a
  rw [PureNSA.Q.mul_assoc, PureNSA.Q.inv_mul_cancel hb, PureNSA.Q.mul_one]

theorem r_mul_div_cancel {a b : PureNSA.R} (hb : b ≠ 0) : (a / b) * b = a := by
  rw [PureNSA.R.div_eq_mul_inv, PureNSA.R.mul_assoc, PureNSA.R.inv_mul_cancel hb, PureNSA.R.mul_one]

theorem hyp_mul_div_cancel {a b : PureNSA.Hyperreal} (hb : b ≠ 0) : (a / b) * b = a := by
  rw [PureNSA.Hyperreal.div_eq_mul_inv, PureNSA.Hyperreal.mul_assoc,
      PureNSA.Hyperreal.inv_mul_cancel hb, PureNSA.Hyperreal.mul_one]

theorem q_eq_of_mul_eq_mul_right {a b c : PureNSA.Q} (hc : c ≠ 0)
    (h : a * c = b * c) : a = b := by
  have h1 := congrArg (fun x => x * PureNSA.Q.inv c) h
  simpa only [PureNSA.Q.mul_assoc, PureNSA.Q.mul_inv_cancel hc, PureNSA.Q.mul_one] using h1

theorem r_eq_of_mul_eq_mul_right {a b c : PureNSA.R} (hc : c ≠ 0)
    (h : a * c = b * c) : a = b := by
  have h1 := congrArg (fun x => x * PureNSA.R.inv c) h
  simpa only [PureNSA.R.mul_assoc, PureNSA.R.mul_inv_cancel hc, PureNSA.R.mul_one] using h1

theorem hyp_eq_of_mul_eq_mul_right {a b c : PureNSA.Hyperreal} (hc : c ≠ 0)
    (h : a * c = b * c) : a = b := by
  have h1 := congrArg (fun x => x * PureNSA.Hyperreal.inv c) h
  simpa only [PureNSA.Hyperreal.mul_assoc, PureNSA.Hyperreal.mul_inv_cancel hc,
    PureNSA.Hyperreal.mul_one] using h1

theorem q_div_eq_mul_inv (a b : PureNSA.Q) : a / b = a * PureNSA.Q.inv b := rfl
theorem q_div_mul_cancel_const (a : PureNSA.Q) (d q : Int) (hd : d ≠ 0) :
    (a / PureNSA.Q.ofInt d) * PureNSA.Q.ofInt (d * q) = a * PureNSA.Q.ofInt q := by
  have hm : PureNSA.Q.ofInt (d * q) = PureNSA.Q.ofInt d * PureNSA.Q.ofInt q :=
    instTCCommRingQ.ofInt_mul d q
  rw [hm, ← PureNSA.Q.mul_assoc, q_mul_div_cancel (q_ofInt_ne_zero hd)]

theorem r_div_mul_cancel_const (a : PureNSA.R) (d q : Int) (hd : d ≠ 0) :
    (a / PureNSA.R.ofInt d) * PureNSA.R.ofInt (d * q) = a * PureNSA.R.ofInt q := by
  have hm : PureNSA.R.ofInt (d * q) = PureNSA.R.ofInt d * PureNSA.R.ofInt q :=
    instTCCommRingR.ofInt_mul d q
  rw [hm, ← PureNSA.R.mul_assoc, r_mul_div_cancel (r_ofInt_ne_zero hd)]

theorem hyp_div_mul_cancel_const (a : PureNSA.Hyperreal) (d q : Int) (hd : d ≠ 0) :
    (a / hyperrealOfInt d) * hyperrealOfInt (d * q) = a * hyperrealOfInt q := by
  have hm : hyperrealOfInt (d * q) = hyperrealOfInt d * hyperrealOfInt q :=
    instTCCommRingHyperreal.ofInt_mul d q
  rw [hm, ← PureNSA.Hyperreal.mul_assoc, hyp_mul_div_cancel (hyp_ofInt_ne_zero hd)]

end ConstDenomHelpers

/-- Fuel-bounded collector for nonzero concrete integer denominators in `a / d`. -/
def collectConstDenomsAux : Nat → Expr → MetaM (List Int)
  | 0, _ => return []
  | fuel + 1, e => do
    let e ← instantiateMVars e
    if e.isAppOfArity ``HDiv.hDiv 6 then
      let numDs ← collectConstDenomsAux fuel (e.getArg! 4)
      let denExpr := e.getArg! 5
      match ← getIntLit? denExpr with
      | some z =>
        if z != 0 then
          return z :: numDs
        else
          return numDs
      | none =>
        let denDs ← collectConstDenomsAux fuel denExpr
        return numDs ++ denDs
    else
      match e with
      | .app f a =>
        let df ← collectConstDenomsAux fuel f
        let da ← collectConstDenomsAux fuel a
        return df ++ da
      | _ => return []

/-- Deduplicate a list of integers while preserving order. -/
def dedupInts : List Int → List Int
  | [] => []
  | x :: xs =>
    let rest := dedupInts xs
    if rest.contains x then rest else x :: rest

/-- Check if an expression contains `HDiv.hDiv`. -/
def hasDivAux : Nat → Expr → Bool
  | 0, _ => false
  | fuel + 1, e =>
    if e.isAppOfArity ``HDiv.hDiv 6 then true
    else
      match e with
      | .app f a => hasDivAux fuel f || hasDivAux fuel a
      | _ => false

/-- Check if `α` is one of `PureNSA.Q`, `PureNSA.R`, or `PureNSA.Hyperreal` and
    return the corresponding `cancelLemma`, `eqMulLemma`, `neZeroLemma`, `ofIntFn`. -/
def constDenomSpec? (α : Expr) : MetaM (Option (Name × Name × Name × Name)) := do
  if ← isDefEq α (mkConst ``PureNSA.Q) then
    return some (``q_div_mul_cancel_const, ``q_eq_of_mul_eq_mul_right, ``q_ofInt_ne_zero, ``PureNSA.Q.ofInt)
  if ← isDefEq α (mkConst ``PureNSA.R) then
    return some (``r_div_mul_cancel_const, ``r_eq_of_mul_eq_mul_right, ``r_ofInt_ne_zero, ``PureNSA.R.ofInt)
  if ← isDefEq α (mkConst ``PureNSA.Hyperreal) then
    return some (``hyp_div_mul_cancel_const, ``hyp_eq_of_mul_eq_mul_right, ``hyp_ofInt_ne_zero, ``hyperrealOfInt)
  return none

/-- Prove `e * ofInt P = e'` where all concrete integer divisions dividing `P` are cleared. -/
def clearDivMulAux (α inst : Expr) (ofIntFn cancelName : Name) (pVal : Int) :
    Nat → Expr → MetaM (Expr × Expr)
  | 0, e => do
    let pExpr := mkApp (mkConst ofIntFn) (toExpr pVal)
    let rhs ← mkAppM ``HMul.hMul #[e, pExpr]
    return (rhs, ← mkEqRefl rhs)
  | fuel + 1, e => do
    let e ← instantiateMVars e
    let pExpr := mkApp (mkConst ofIntFn) (toExpr pVal)
    -- Division by concrete integer divisor of pVal
    if e.isAppOfArity ``HDiv.hDiv 6 then
      let num := e.getArg! 4
      let den := e.getArg! 5
      if let some d ← getIntLit? den then
        if d != 0 && pVal % d == 0 then
          let q := pVal / d
          let dExpr := toExpr d
          let qExpr := toExpr q
          let qOfInt := mkApp (mkConst ofIntFn) qExpr
          let numQ ← mkAppM ``HMul.hMul #[num, qOfInt]
          let hdPf ← mkDecideProof (← mkAppM ``Ne #[dExpr, toExpr (0 : Int)])
          let cancelPf := mkApp4 (mkConst cancelName) num dExpr qExpr hdPf
          let lhs0 ← mkAppM ``HMul.hMul #[e, pExpr]
          let pf ← mkExpectedTypeHint cancelPf (← mkEq lhs0 numQ)
          return (numQ, pf)
      let rhs ← mkAppM ``HMul.hMul #[e, pExpr]
      return (rhs, ← mkEqRefl rhs)
    -- Binary add: `(a + b) * P = a' + b'`
    if e.isAppOfArity ``HAdd.hAdd 6 then
      let a := e.getArg! 4
      let b := e.getArg! 5
      let (a', pa) ← clearDivMulAux α inst ofIntFn cancelName pVal fuel a
      let (b', pb) ← clearDivMulAux α inst ofIntFn cancelName pVal fuel b
      let addFn := mkApp4 e.getAppFn (e.getArg! 0) (e.getArg! 1) (e.getArg! 2) (e.getArg! 3)
      let pf0 ← mkAppOptM ``TCCommRing.right_distrib #[α, inst, a, b, pExpr]
      let pfAdd ← mkCongr (← mkCongrArg addFn pa) pb
      let pf ← mkEqTrans pf0 pfAdd
      return (mkApp2 addFn a' b', pf)
    -- Binary sub: `(a - b) * P = a' - b'`
    if e.isAppOfArity ``HSub.hSub 6 then
      let a := e.getArg! 4
      let b := e.getArg! 5
      let (a', pa) ← clearDivMulAux α inst ofIntFn cancelName pVal fuel a
      let (b', pb) ← clearDivMulAux α inst ofIntFn cancelName pVal fuel b
      let subFn := mkApp4 e.getAppFn (e.getArg! 0) (e.getArg! 1) (e.getArg! 2) (e.getArg! 3)
      let mulInst ← synthInstance (mkApp3 (mkConst ``HMul [Level.zero, Level.zero, Level.zero]) α α α)
      let mulFn := mkApp4 (mkConst ``HMul.hMul [Level.zero, Level.zero, Level.zero]) α α α mulInst
      let addInst ← synthInstance (mkApp3 (mkConst ``HAdd [Level.zero, Level.zero, Level.zero]) α α α)
      let addFn := mkApp4 (mkConst ``HAdd.hAdd [Level.zero, Level.zero, Level.zero]) α α α addInst
      let negB ← mkAppM ``Neg.neg #[b]
      let aP ← mkAppM ``HMul.hMul #[a, pExpr]
      let bP ← mkAppM ``HMul.hMul #[b, pExpr]
      let subStep ← mkAppOptM ``TCCommRing.sub_eq_add_neg #[α, inst, a, b]
      let step1 ← mkCongrFun (← mkCongrArg mulFn subStep) pExpr
      let step2 ← mkAppOptM ``TCCommRing.right_distrib #[α, inst, a, negB, pExpr]
      let negMulStep ← mkAppOptM ``TCCommRing.neg_mul #[α, inst, b, pExpr]
      let step3 ← mkCongrArg (mkApp addFn aP) negMulStep
      let step4 ← mkEqSymm (← mkAppOptM ``TCCommRing.sub_eq_add_neg #[α, inst, aP, bP])
      let step5 ← mkCongr (← mkCongrArg subFn pa) pb
      let pf ← mkEqTrans step1 (← mkEqTrans step2 (← mkEqTrans step3 (← mkEqTrans step4 step5)))
      return (mkApp2 subFn a' b', pf)
    -- Unary neg: `(-a) * P = -a'`
    if e.isAppOfArity ``Neg.neg 3 then
      let a := e.getArg! 2
      let (a', pa) ← clearDivMulAux α inst ofIntFn cancelName pVal fuel a
      let negFn := mkApp2 (mkConst ``Neg.neg [Level.zero]) α (e.getArg! 1)
      let negMul ← mkAppOptM ``TCCommRing.neg_mul #[α, inst, a, pExpr]
      let negCongr ← mkCongrArg negFn pa
      return (mkApp negFn a', ← mkEqTrans negMul negCongr)
    -- Binary mul: push `* P` into a factor containing a division
    if e.isAppOfArity ``HMul.hMul 6 then
      let a := e.getArg! 4
      let b := e.getArg! 5
      let mulFn := mkApp4 e.getAppFn (e.getArg! 0) (e.getArg! 1) (e.getArg! 2) (e.getArg! 3)
      if hasDivAux 32 b then
        let (b', pb) ← clearDivMulAux α inst ofIntFn cancelName pVal fuel b
        let assocPf ← mkAppOptM ``TCCommRing.mul_assoc #[α, inst, a, b, pExpr]
        let step2 ← mkCongrArg (mkApp mulFn a) pb
        return (mkApp2 mulFn a b', ← mkEqTrans assocPf step2)
      else if hasDivAux 32 a then
        let (a', pa) ← clearDivMulAux α inst ofIntFn cancelName pVal fuel a
        let assoc1 ← mkAppOptM ``TCCommRing.mul_assoc #[α, inst, a, b, pExpr]
        let comm ← mkAppOptM ``TCCommRing.mul_comm #[α, inst, b, pExpr]
        let assoc2 ← mkEqSymm (← mkAppOptM ``TCCommRing.mul_assoc #[α, inst, a, pExpr, b])
        let stepComm ← mkCongrArg (mkApp mulFn a) comm
        let stepCongr ← mkCongrFun (← mkCongrArg mulFn pa) b
        return (mkApp2 mulFn a' b, ← mkEqTrans assoc1 (← mkEqTrans stepComm (← mkEqTrans assoc2 stepCongr)))
    let rhs ← mkAppM ``HMul.hMul #[e, pExpr]
    return (rhs, ← mkEqRefl rhs)

-- ============================================================================
-- Part 6: `tc_ring_nf` Expression Renderer and Tactics
-- ============================================================================

/-- Convert a sorted list of variable indices into `(varIdx, exponent)` runs. -/
def groupMono : Mono → List (Nat × Nat)
  | [] => []
  | x :: xs =>
    match groupMono xs with
    | (y, k) :: rest =>
      if x == y then (y, k + 1) :: rest
      else (x, 1) :: (y, k) :: rest
    | [] => [(x, 1)]

/-- Build an `Expr` for a monomial using `vars` (e.g. `a ^ 2 * b`). -/
def monoToExpr (_α : Expr) (oneExpr : Expr) (vars : Array Expr) (m : Mono) : MetaM Expr := do
  let groups := groupMono m
  match groups with
  | [] => return oneExpr
  | g :: gs =>
    let mkFactor := fun (idx, exp) => do
      let v := vars[idx]!
      if exp == 1 then return v
      else mkAppM ``HPow.hPow #[v, toExpr exp]
    let mut acc ← mkFactor g
    for f in gs do
      let fe ← mkFactor f
      acc ← mkAppM ``HMul.hMul #[acc, fe]
    return acc

/-- Build an `Expr` for an integer constant in ring `α`. -/
def intToRingExpr (α inst : Expr) (z : Int) : MetaM Expr := do
  if ← isDefEq α (mkConst ``Int) then
    return toExpr z
  if ← isDefEq α (mkConst ``PureNSA.Q) then
    if z ≥ 0 then
      return mkApp (mkConst ``PureNSA.Q.ofInt) (toExpr z)
    else
      return ← mkAppM ``Neg.neg #[mkApp (mkConst ``PureNSA.Q.ofInt) (toExpr (-z))]
  if ← isDefEq α (mkConst ``PureNSA.R) then
    if z ≥ 0 then
      return mkApp (mkConst ``PureNSA.R.ofInt) (toExpr z)
    else
      return ← mkAppM ``Neg.neg #[mkApp (mkConst ``PureNSA.R.ofInt) (toExpr (-z))]
  if ← isDefEq α (mkConst ``PureNSA.Hyperreal) then
    if z ≥ 0 then
      return mkApp (mkConst ``hyperrealOfInt) (toExpr z)
    else
      return ← mkAppM ``Neg.neg #[mkApp (mkConst ``hyperrealOfInt) (toExpr (-z))]
  mkAppOptM ``TCCommRing.ofInt #[α, inst, toExpr z]

/-- Build an `Expr` for a single term `(c, m)`. -/
def termToExpr (α inst oneExpr : Expr) (vars : Array Expr) (t : Term) : MetaM Expr := do
  let (c, m) := t
  if m.isEmpty then
    intToRingExpr α inst c
  else
    let mExpr ← monoToExpr α oneExpr vars m
    if c == 1 then
      return mExpr
    else if c == -1 then
      mkAppM ``Neg.neg #[mExpr]
    else if c > 0 then
      let cExpr ← intToRingExpr α inst c
      mkAppM ``HMul.hMul #[cExpr, mExpr]
    else
      let cExpr ← intToRingExpr α inst (-c)
      mkAppM ``Neg.neg #[← mkAppM ``HMul.hMul #[cExpr, mExpr]]

/-- Build a clean canonical `Expr` from a normalized `Poly` (as a `List (Int × List Nat)`). -/
def polyToExpr (α inst zeroExpr oneExpr : Expr) (vars : Array Expr) (p : Poly) : MetaM Expr := do
  match p with
  | [] => return zeroExpr
  | t :: ts =>
    let mut acc ← termToExpr α inst oneExpr vars t
    for u in ts do
      if u.1 < 0 then
        let posU ← termToExpr α inst oneExpr vars (-u.1, u.2)
        acc ← mkAppM ``HSub.hSub #[acc, posU]
      else
        let ue ← termToExpr α inst oneExpr vars u
        acc ← mkAppM ``HAdd.hAdd #[acc, ue]
    return acc

/-- Decode a reduced `Poly` kernel `Expr` into a Meta-level `Poly`. -/
def decodePolyAux : Nat → Expr → MetaM Poly
  | 0, _ => return []
  | fuel + 1, e => do
    let e ← instantiateMVars e
    if e.isAppOfArity ``List.nil 1 then return []
    if e.isAppOfArity ``List.cons 3 then
      let hd := e.getArg! 1
      let tl := e.getArg! 2
      let rest ← decodePolyAux fuel tl
      if hd.isAppOfArity ``Prod.mk 4 then
        let cExpr := hd.getArg! 2
        let mExpr := hd.getArg! 3
        let c ← match ← getIntLit? cExpr with
          | some z => pure z
          | none => throwError "tc_ring_nf: failed to decode coefficient {cExpr}"
        let m ← decodeMonoAux fuel mExpr
        return (c, m) :: rest
      else
        throwError "tc_ring_nf: unexpected term {hd}"
    throwError "tc_ring_nf: unexpected polynomial {e}"
where
  decodeMonoAux : Nat → Expr → MetaM Mono
    | 0, _ => return []
    | fuel + 1, e => do
      let e ← instantiateMVars e
      if e.isAppOfArity ``List.nil 1 then return []
      if e.isAppOfArity ``List.cons 3 then
        let idx ← match ← getNatLit? (e.getArg! 1) with
          | some n => pure n
          | none => throwError "tc_ring_nf: failed to decode var index {e.getArg! 1}"
        let rest ← decodeMonoAux fuel (e.getArg! 2)
        return idx :: rest
      throwError "tc_ring_nf: unexpected monomial {e}"

/-- Check whether an expression contains `TCCommRing.zero` or `TCCommRing.one`. -/
def hasTCZeroOne (e : Expr) : Bool :=
  (e.find? fun s => s.isConstOf ``TCCommRing.zero || s.isConstOf ``TCCommRing.one).isSome

/-- Rewrite `TCCommRing.zero`/`TCCommRing.one` at ring positions to `TCCommRing.ofInt 0`/`1`
    so abstract `[TCCommRing α]` goals match `RExpr.eval` definitionally. -/
def canonTCZeroOneAux (α inst : Expr) : Nat → Expr → MetaM (Expr × Expr)
  | 0, e => return (e, ← mkEqRefl e)
  | fuel + 1, e => do
    let e ← instantiateMVars e
    if e.isAppOfArity ``TCCommRing.zero 2 then
      let rhs ← mkAppOptM ``TCCommRing.ofInt #[α, inst, toExpr (0 : Int)]
      let pf ← mkEqSymm (← mkAppOptM ``TCCommRing.ofInt_zero #[α, inst])
      return (rhs, pf)
    if e.isAppOfArity ``TCCommRing.one 2 then
      let rhs ← mkAppOptM ``TCCommRing.ofInt #[α, inst, toExpr (1 : Int)]
      let pf ← mkEqSymm (← mkAppOptM ``TCCommRing.ofInt_one #[α, inst])
      return (rhs, pf)
    if e.isAppOfArity ``HAdd.hAdd 6 || e.isAppOfArity ``HSub.hSub 6 || e.isAppOfArity ``HMul.hMul 6 then
      let a := e.getArg! 4
      let b := e.getArg! 5
      let (a', pa) ← canonTCZeroOneAux α inst fuel a
      let (b', pb) ← canonTCZeroOneAux α inst fuel b
      let fn := mkApp4 e.getAppFn (e.getArg! 0) (e.getArg! 1) (e.getArg! 2) (e.getArg! 3)
      let pf ← mkCongr (← mkCongrArg fn pa) pb
      return (mkApp2 fn a' b', pf)
    if e.isAppOfArity ``Neg.neg 3 then
      let a := e.getArg! 2
      let (a', pa) ← canonTCZeroOneAux α inst fuel a
      let fn := mkApp2 e.getAppFn (e.getArg! 0) (e.getArg! 1)
      let pf ← mkCongrArg fn pa
      return (mkApp fn a', pf)
    if e.isAppOfArity ``HPow.hPow 6 then
      let a := e.getArg! 4
      let b := e.getArg! 5
      let (a', pa) ← canonTCZeroOneAux α inst fuel a
      let fn := mkApp4 e.getAppFn (e.getArg! 0) (e.getArg! 1) (e.getArg! 2) (e.getArg! 3)
      let pf ← mkCongrFun (← mkCongrArg fn pa) b
      return (mkApp2 fn a' b, pf)
    return (e, ← mkEqRefl e)

/-- Build a proof of `lhs = rhs` over a `TCCommRing` type `α` using reflective normalization. -/
def proveRingEq (α : Expr) (lhs rhs : Expr) : MetaM Expr := do
  let instType := mkApp (mkConst ``TCCommRing) α
  let inst ← synthInstance instType
  let zeroExpr ← mkAppOptM ``TCCommRing.zero #[α, inst]
  let needCanon := hasTCZeroOne lhs || hasTCZeroOne rhs
  let (lhsC, pl) ← if needCanon then canonTCZeroOneAux α inst 512 lhs else pure (lhs, ← mkEqRefl lhs)
  let (rhsC, pr) ← if needCanon then canonTCZeroOneAux α inst 512 rhs else pure (rhs, ← mkEqRefl rhs)
  let st ← IO.mkRef ({} : ReifyState)
  let re1 ← reifyExpr α lhsC st
  let re2 ← reifyExpr α rhsC st
  let s ← st.get
  let env ← buildEnvExpr α zeroExpr s.vars
  let norm1 := mkApp (mkConst ``RExpr.normalize) re1
  let norm2 := mkApp (mkConst ``RExpr.normalize) re2
  let normEq ← withTransparency .all do
    let n1 ← reduce norm1
    let n2 ← reduce norm2
    unless n1 == n2 do
      throwError "tc_ring: expressions are not equal after normalization\n  lhs: {n1}\n  rhs: {n2}"
    mkEqRefl n1
  let pfCore ← mkAppOptM ``RExpr.eq_of_normalize_eq #[α, inst, env, re1, re2, normEq]
  if needCanon then
    mkEqTrans pl (← mkEqTrans pfCore (← mkEqSymm pr))
  else
    return pfCore

/-- Normalize a single ring expression `e : α`, returning `(e_nf, pf : e = e_nf)`. -/
def proveRingNormalize (α : Expr) (e : Expr) : MetaM (Expr × Expr) := do
  let instType := mkApp (mkConst ``TCCommRing) α
  let inst ← synthInstance instType
  let zeroExpr ← mkAppOptM ``TCCommRing.zero #[α, inst]
  let oneExpr ← mkAppOptM ``TCCommRing.one #[α, inst]
  let st ← IO.mkRef ({} : ReifyState)
  let re ← reifyExpr α e st
  let s ← st.get
  let normExpr := mkApp (mkConst ``RExpr.normalize) re
  let n ← withTransparency .all do reduce normExpr
  let poly ← decodePolyAux 1024 n
  let eNf ← polyToExpr α inst zeroExpr oneExpr s.vars poly
  let pf ← proveRingEq α e eNf
  return (eNf, pf)

/-- Normalize a pair of ring expressions `lhs`, `rhs : α` under a shared variable table so
    both sides receive the same canonical monomial order. -/
def proveRingNormalizePair (α : Expr) (lhs rhs : Expr) : MetaM (Expr × Expr × Expr × Expr) := do
  let instType := mkApp (mkConst ``TCCommRing) α
  let inst ← synthInstance instType
  let zeroExpr ← mkAppOptM ``TCCommRing.zero #[α, inst]
  let oneExpr ← mkAppOptM ``TCCommRing.one #[α, inst]
  let st ← IO.mkRef ({} : ReifyState)
  let re1 ← reifyExpr α lhs st
  let re2 ← reifyExpr α rhs st
  let s ← st.get
  let n1 ← withTransparency .all do reduce (mkApp (mkConst ``RExpr.normalize) re1)
  let n2 ← withTransparency .all do reduce (mkApp (mkConst ``RExpr.normalize) re2)
  let poly1 ← decodePolyAux 1024 n1
  let poly2 ← decodePolyAux 1024 n2
  let lhs' ← polyToExpr α inst zeroExpr oneExpr s.vars poly1
  let rhs' ← polyToExpr α inst zeroExpr oneExpr s.vars poly2
  let pl ← proveRingEq α lhs lhs'
  let pr ← proveRingEq α rhs rhs'
  return (lhs', pl, rhs', pr)

/-- Preprocess symbolic powers like `x ^ (n + 1)` → `x ^ n * x` and `x ^ (n + k)` → `x ^ n * x ^ k`. -/
def preprocessPowAtGoal : TacticM Unit := do
  evalTactic (← `(tactic|
    try simp only [int_pow_add, int_pow_one, q_pow_add, q_pow_one,
      r_pow_add, r_pow_one, hyp_pow_add, hyp_pow_one,
      Nat.pow_add, Nat.pow_one]))

/-- Preprocess symbolic powers in a local hypothesis. -/
def preprocessPowAtHyp (h : TSyntax `ident) : TacticM Unit := do
  evalTactic (← `(tactic|
    try simp only [int_pow_add, int_pow_one, q_pow_add, q_pow_one,
      r_pow_add, r_pow_one, hyp_pow_add, hyp_pow_one,
      Nat.pow_add, Nat.pow_one] at $h:ident))

/-- Core `tc_ring` tactic: proves polynomial/ring equalities on `Nat`, `Int`, `PureNSA.Q`,
    `PureNSA.R`, `PureNSA.Hyperreal` (`*ℝ`), and any `TCCommRing` instance without Mathlib
    or `native_decide`. Handles simple symbolic powers (`x ^ (n + 1)`) and constant-denominator
    rational scaling (`(x + y) / 2 = x / 2 + y / 2`, `x / 2 + x / 3 = 5 * x / 6`). -/
elab "tc_ring" : tactic => do
  withMainContext do
    preprocessPowAtGoal
    if (← getGoals).isEmpty then return
    let goal ← getMainGoal
    let target ← instantiateMVars (← goal.getType)
    let some (α, lhs, rhs) := target.eq?
      | throwError "tc_ring: expected an equality goal, got {target}"
    -- Handle Nat semiring equalities by casting to Int
    if ← isDefEq α (mkConst ``Nat) then
      let goals ← goal.apply (mkConst ``nat_eq_of_intCast_eq)
      match goals with
      | [g] =>
        setGoals [g]
        evalTactic (← `(tactic|
          simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow,
            Int.natCast_zero, Int.natCast_one, Int.ofNat_eq_natCast]))
        let g' ← getMainGoal
        let t' ← instantiateMVars (← g'.getType)
        let some (α', lhs', rhs') := t'.eq?
          | throwError "tc_ring: unexpected goal after Nat→Int cast: {t'}"
        let pf ← proveRingEq α' lhs' rhs'
        g'.assign pf
        setGoals []
      | _ => throwError "tc_ring: failed to cast Nat equality to Int"
    else
      -- Check for constant integer denominators on Q, R, Hyperreal
      if hasDivAux 64 lhs || hasDivAux 64 rhs then
        if let some (cancelName, eqMulName, neZeroName, ofIntFn) ← constDenomSpec? α then
          let ds := dedupInts ((← collectConstDenomsAux 64 lhs) ++ (← collectConstDenomsAux 64 rhs))
          if !ds.isEmpty then
            let pVal := ds.foldl (fun acc d => acc * d) 1
            if pVal != 0 then
              let inst ← synthInstance (mkApp (mkConst ``TCCommRing) α)
              let pExpr := toExpr pVal
              let hpIntNe ← mkDecideProof (← mkAppM ``Ne #[pExpr, toExpr (0 : Int)])
              let hpNe := mkApp2 (mkConst neZeroName) pExpr hpIntNe
              let (lhs', pl) ← clearDivMulAux α inst ofIntFn cancelName pVal 128 lhs
              let (rhs', pr) ← clearDivMulAux α inst ofIntFn cancelName pVal 128 rhs
              let eqCleared ← proveRingEq α lhs' rhs'
              -- lhs * P = lhs' = rhs' = rhs * P
              let mulEq ← mkEqTrans pl (← mkEqTrans eqCleared (← mkEqSymm pr))
              let pf := mkApp5 (mkConst eqMulName) lhs rhs (mkApp (mkConst ofIntFn) pExpr) hpNe mulEq
              goal.assign pf
              setGoals []
              return
      let pf ← proveRingEq α lhs rhs
      goal.assign pf
      setGoals []

/-- Normalize an equality or binary relation target in place via `tc_ring_nf`. -/
def normalizePropExpr (prop : Expr) : MetaM (Expr × Expr) := do
  let prop ← instantiateMVars prop
  -- Equality: `lhs = rhs`
  if let some (α, lhs, rhs) := prop.eq? then
    let (lhs', pl, rhs', pr) ← proveRingNormalizePair α lhs rhs
    let prop' ← mkEq lhs' rhs'
    let eqPf ← mkCongr (← mkCongrArg (mkConst ``Eq [Level.succ Level.zero] |>.app α) pl) pr
    return (prop', eqPf)
  -- Binary relations: `≤`, `<`
  if prop.isAppOfArity ``LE.le 4 || prop.isAppOfArity ``LT.lt 4 then
    let α := prop.getArg! 0
    let lhs := prop.getArg! 2
    let rhs := prop.getArg! 3
    let (lhs', pl, rhs', pr) ← proveRingNormalizePair α lhs rhs
    let fn := mkApp2 prop.getAppFn (prop.getArg! 0) (prop.getArg! 1)
    let prop' := mkApp2 fn lhs' rhs'
    let eqPf ← mkCongr (← mkCongrArg fn pl) pr
    return (prop', eqPf)
  throwError "tc_ring_nf: expected an equality or inequality (≤, <), got {prop}"

/-- `tc_ring_nf`: normalizes ring expressions in the goal into canonical expanded form.
    Closes equality goals automatically if both sides normalize to the same expression. -/
elab "tc_ring_nf" : tactic => do
  withMainContext do
    preprocessPowAtGoal
    if (← getGoals).isEmpty then return
    let goal ← getMainGoal
    let target ← instantiateMVars (← goal.getType)
    let (target', eqPf) ← normalizePropExpr target
    let newGoal ← goal.replaceTargetEq target' eqPf
    setGoals [newGoal]
    if let some (_, lhs', rhs') := target'.eq? then
      if lhs' == rhs' then
        newGoal.assign (← mkEqRefl lhs')
        setGoals []

/-- `tc_ring_nf at h`: normalizes ring expressions in a local hypothesis `h` into
    canonical expanded form. -/
elab "tc_ring_nf" "at" h:ident : tactic => do
  withMainContext do
    preprocessPowAtHyp h
    let goal ← getMainGoal
    let fvarId ← getFVarId h
    let ldecl ← fvarId.getDecl
    let (type', eqPf) ← normalizePropExpr ldecl.type
    let res ← goal.replaceLocalDecl fvarId type' eqPf
    setGoals [res.mvarId]

-- ============================================================================
-- Part 7: Regression Test Suite
-- ============================================================================

namespace RingRegressions

-- Multivariate higher-degree polynomial identities

theorem cube_of_trinomial (a b c : Int) :
    (a + b + c) ^ 3 =
      a ^ 3 + b ^ 3 + c ^ 3 +
      3 * a ^ 2 * b + 3 * a * b ^ 2 +
      3 * b ^ 2 * c + 3 * b * c ^ 2 +
      3 * c ^ 2 * a + 3 * c * a ^ 2 +
      6 * a * b * c := by
  tc_ring

theorem brahmagupta_fibonacci_int (a b c d : Int) :
    (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) =
      (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2 := by
  tc_ring

theorem brahmagupta_fibonacci_generic {α : Type} [TCCommRing α] (a b c d : α) :
    (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) =
      (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2 := by
  tc_ring

theorem sophie_germain (a b : Int) :
    a ^ 4 + 4 * b ^ 4 =
      (a ^ 2 + 2 * b ^ 2 + 2 * a * b) * (a ^ 2 + 2 * b ^ 2 - 2 * a * b) := by
  tc_ring

theorem sum_of_cubes_q (a b : PureNSA.Q) :
    a ^ 3 + b ^ 3 = (a + b) * (a ^ 2 - a * b + b ^ 2) := by
  tc_ring

theorem diff_of_cubes_r (a b : PureNSA.R) :
    a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by
  tc_ring

theorem gauss_three_cubes (a b c : Int) :
    a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c =
      (a + b + c) * (a ^ 2 + b ^ 2 + c ^ 2 - a * b - b * c - c * a) := by
  tc_ring

theorem vandermonde_3x3 (a b c : Int) :
    (b - a) * (c - a) * (c - b) =
      (b * c ^ 2 - c * b ^ 2) - (a * c ^ 2 - c * a ^ 2) + (a * b ^ 2 - b * a ^ 2) := by
  tc_ring

theorem lagrange_identity_3d_r (a₁ a₂ a₃ b₁ b₂ b₃ : PureNSA.R) :
    (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) * (b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2) -
      (a₁ * b₁ + a₂ * b₂ + a₃ * b₃) ^ 2 =
      (a₁ * b₂ - a₂ * b₁) ^ 2 + (a₂ * b₃ - a₃ * b₂) ^ 2 + (a₃ * b₁ - a₁ * b₃) ^ 2 := by
  tc_ring

theorem binomial_degree_four_hyp (x y : PureNSA.Hyperreal) :
    (x - y) ^ 4 =
      x ^ 4 - 4 * x ^ 3 * y + 6 * x ^ 2 * y ^ 2 - 4 * x * y ^ 3 + y ^ 4 := by
  tc_ring

-- Negative coefficients, double negation, and cancellation to zero

theorem double_neg_sub (a b c : Int) :
    -(-a) - (b - c) = a - b + c := by
  tc_ring

theorem neg_pow_odd_even (a : Int) :
    (-a) ^ 3 + (-a) ^ 2 + (-a) ^ 1 + (-a) ^ 0 = -(a ^ 3) + a ^ 2 - a + 1 := by
  tc_ring

theorem full_cancel_zero_q (a b : PureNSA.Q) :
    (a + b) * (a - b) - a ^ 2 + b ^ 2 = 0 := by
  tc_ring

theorem neg_coeff_cancel_r (a b : PureNSA.R) :
    (-3 * a + 5 * b) + (3 * a - 5 * b) = 0 := by
  tc_ring

theorem neg_distrib (a b c : Int) :
    -(2 * a - 3 * b + 4 * c) = -2 * a + 3 * b - 4 * c := by
  tc_ring

-- Zero and identity elements

theorem zero_one_identities_int (a : Int) :
    (a * 1 + 0) * (1 - 0) + a * 0 - a ^ 0 + 1 = a := by
  tc_ring

theorem pow_zero_one_generic {α : Type} [TCCommRing α] (a : α) :
    a ^ 0 * a ^ 1 + TCCommRing.zero = a * TCCommRing.one := by
  tc_ring

theorem zero_mul_poly (a b c : Int) :
    ((a + b) ^ 3 - (a ^ 3 + 3 * a ^ 2 * b + 3 * a * b ^ 2 + b ^ 3)) * (c ^ 2 + 1) = 0 := by
  tc_ring

-- Symbolic exponents

theorem sym_pow_succ_distrib (a b : Int) (n : Nat) :
    (a ^ (n + 1) + b) * (a ^ (n + 1) - b) = a ^ n * a ^ n * a ^ 2 - b ^ 2 := by
  tc_ring

theorem sym_pow_add_comm_r (a b : PureNSA.R) (m n : Nat) :
    a ^ (m + n) * b = b * a ^ m * a ^ n := by
  tc_ring

theorem sym_pow_hyperreal (a b : PureNSA.Hyperreal) (n : Nat) :
    a ^ (n + 1) * b + b * a ^ n * a = 2 * a ^ n * a * b := by
  tc_ring

-- Nat semiring equalities

theorem nat_square_sum (a b : Nat) :
    (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
  tc_ring

theorem nat_cube_sum (a b : Nat) :
    (a + b) ^ 3 = a ^ 3 + 3 * a ^ 2 * b + 3 * a * b ^ 2 + b ^ 3 := by
  tc_ring

theorem nat_prod_distrib (a b c d : Nat) :
    (a + b) * (c + d) = a * c + a * d + b * c + b * d := by
  tc_ring

theorem nat_zero_one (a : Nat) :
    a * 1 + 0 + a ^ 0 = a + 1 := by
  tc_ring

-- Constant-denominator rational scaling over Q, R, Hyperreal

theorem q_div_add (x y : PureNSA.Q) :
    (x + y) / 2 = x / 2 + y / 2 := by
  tc_ring

theorem q_div_common_denom (x : PureNSA.Q) :
    x / 2 + x / 3 - x / 6 = 2 * x / 3 := by
  tc_ring

theorem r_div_diff (x y : PureNSA.R) :
    (x + y) / 2 - (x - y) / 2 = y := by
  tc_ring

theorem r_div_weighted (x : PureNSA.R) :
    x / 2 + x / 3 + x / 6 = x := by
  tc_ring

theorem hyp_div_neg_coeff (x y : PureNSA.Hyperreal) :
    (x - 2 * y) / 4 + (3 * x + 2 * y) / 4 = x := by
  tc_ring

-- tc_ring_nf and tc_ring_nf at h

theorem ring_nf_closes_eq (a b : Int) :
    (a + b) * (a - b) + b ^ 2 = a ^ 2 := by
  tc_ring_nf

theorem ring_nf_at_hyp_eq (a b : Int) (h : (a + b) ^ 2 - (a - b) ^ 2 = 4) :
    4 * (a * b) = 4 := by
  tc_ring_nf at h
  tc_ring_nf
  exact h

theorem ring_nf_goal_le (a b : Int) (h : a ^ 2 + 2 * a * b + b ^ 2 ≤ 10) :
    (a + b) ^ 2 ≤ 10 := by
  tc_ring_nf at h
  tc_ring_nf
  exact h

theorem ring_nf_neg_cancel_lt (a b : Int) (h : (a - b) ^ 2 - (a ^ 2 + b ^ 2) < 0) :
    -(2 * a * b) < 0 := by
  tc_ring_nf at h
  tc_ring_nf
  exact h

theorem ring_nf_sym_pow (x y : Int) (n : Nat) :
    x ^ (n + 1) * y + y * x ^ n * x = 2 * x * x ^ n * y := by
  tc_ring_nf

end RingRegressions

end TechCore.Tactic
