/-
  TechCore.Algebra.Basic
  Pure-Init core algebraic hierarchy (monoids, groups, abelian groups, rings,
  commutative rings, fields), group & ring homomorphisms, subgroups, kernels,
  cancellation laws, uniqueness of identity/inverses, and concrete instances
  for `Int`, `PureNSA.Q`, and `PureNSA.R`.
-/
import TechCore.Analysis.Nonstandard.Reals

set_option autoImplicit false

namespace TechCore
namespace Algebra

universe u

-- ============================================================================
-- Monoids, Groups, Abelian Groups
-- ============================================================================

class TCMonoid (α : Type u) extends Mul α, One α where
  mul_assoc : ∀ a b c : α, (a * b) * c = a * (b * c)
  one_mul : ∀ a : α, 1 * a = a
  mul_one : ∀ a : α, a * 1 = a

class TCGroup (α : Type u) extends TCMonoid α, Inv α where
  mul_left_inv : ∀ a : α, a⁻¹ * a = 1
  mul_right_inv : ∀ a : α, a * a⁻¹ = 1

class TCAbelianGroup (α : Type u) extends TCGroup α where
  mul_comm : ∀ a b : α, a * b = b * a

section GroupTheorems

variable {G : Type u} [TCGroup G]

theorem one_unique {e : G} (he : ∀ a : G, e * a = a) : e = 1 := by
  have := he 1
  rwa [TCMonoid.mul_one] at this

theorem mul_left_cancel {a b c : G} (h : a * b = a * c) : b = c := by
  have h1 : a⁻¹ * (a * b) = a⁻¹ * (a * c) := congrArg (fun x => a⁻¹ * x) h
  rw [← TCMonoid.mul_assoc, ← TCMonoid.mul_assoc,
      TCGroup.mul_left_inv, TCMonoid.one_mul, TCMonoid.one_mul] at h1
  exact h1

theorem mul_right_cancel {a b c : G} (h : a * c = b * c) : a = b := by
  have h1 : (a * c) * c⁻¹ = (b * c) * c⁻¹ := congrArg (fun x => x * c⁻¹) h
  rw [TCMonoid.mul_assoc, TCMonoid.mul_assoc,
      TCGroup.mul_right_inv, TCMonoid.mul_one, TCMonoid.mul_one] at h1
  exact h1

theorem inv_unique {a b : G} (h : a * b = 1) : b = a⁻¹ := by
  apply mul_left_cancel (a := a)
  rw [h, TCGroup.mul_right_inv]

theorem one_inv : (1 : G)⁻¹ = 1 :=
  (inv_unique (TCMonoid.one_mul (1 : G))).symm

theorem inv_inv (a : G) : a⁻¹⁻¹ = a := by
  apply (inv_unique (a := a⁻¹) (b := a) (TCGroup.mul_left_inv a)).symm

theorem mul_inv_rev (a b : G) : (a * b)⁻¹ = b⁻¹ * a⁻¹ := by
  symm
  apply inv_unique
  calc
    (a * b) * (b⁻¹ * a⁻¹) = a * (b * (b⁻¹ * a⁻¹)) := TCMonoid.mul_assoc a b (b⁻¹ * a⁻¹)
    _ = a * ((b * b⁻¹) * a⁻¹) := by rw [← TCMonoid.mul_assoc b b⁻¹ a⁻¹]
    _ = a * (1 * a⁻¹) := by rw [TCGroup.mul_right_inv]
    _ = a * a⁻¹ := by rw [TCMonoid.one_mul]
    _ = 1 := TCGroup.mul_right_inv a

end GroupTheorems

-- ============================================================================
-- Subgroups & Group Homomorphisms
-- ============================================================================

structure Subgroup (G : Type u) [TCGroup G] where
  carrier : G → Prop
  one_mem : carrier 1
  mul_mem : ∀ {a b : G}, carrier a → carrier b → carrier (a * b)
  inv_mem : ∀ {a : G}, carrier a → carrier a⁻¹

structure GroupHom (G H : Type u) [TCGroup G] [TCGroup H] where
  toFun : G → H
  map_mul : ∀ a b : G, toFun (a * b) = toFun a * toFun b

namespace GroupHom

variable {G H K : Type u} [TCGroup G] [TCGroup H] [TCGroup K]

theorem map_one (f : GroupHom G H) : f.toFun 1 = 1 := by
  apply mul_left_cancel (a := f.toFun 1)
  rw [← f.map_mul, TCMonoid.one_mul, TCMonoid.mul_one]

theorem map_inv (f : GroupHom G H) (a : G) : f.toFun a⁻¹ = (f.toFun a)⁻¹ := by
  apply inv_unique
  rw [← f.map_mul, TCGroup.mul_right_inv, f.map_one]

def id (G : Type u) [TCGroup G] : GroupHom G G where
  toFun := fun a => a
  map_mul := fun _ _ => rfl

def comp (g : GroupHom H K) (f : GroupHom G H) : GroupHom G K where
  toFun := fun a => g.toFun (f.toFun a)
  map_mul := fun a b => by rw [f.map_mul, g.map_mul]

def ker (f : GroupHom G H) : G → Prop := fun a => f.toFun a = 1

def kerSubgroup (f : GroupHom G H) : Subgroup G where
  carrier := f.ker
  one_mem := f.map_one
  mul_mem := fun {a b} ha hb => by
    change f.toFun (a * b) = 1
    rw [f.map_mul, ha, hb, TCMonoid.one_mul]
  inv_mem := fun {a} ha => by
    change f.toFun a⁻¹ = 1
    rw [f.map_inv, ha, one_inv]

theorem injective_iff_ker_trivial (f : GroupHom G H) :
    (∀ a b : G, f.toFun a = f.toFun b → a = b) ↔ (∀ a : G, f.ker a → a = 1) := by
  constructor
  · intro hinj a ha
    apply hinj a 1
    rw [ha, f.map_one]
  · intro hker a b hab
    have h1 : f.ker (a * b⁻¹) := by
      change f.toFun (a * b⁻¹) = 1
      rw [f.map_mul, f.map_inv, hab, TCGroup.mul_right_inv]
    have h2 : a * b⁻¹ = 1 := hker (a * b⁻¹) h1
    have h3 : (a * b⁻¹) * b = 1 * b := congrArg (fun x => x * b) h2
    rw [TCMonoid.mul_assoc, TCGroup.mul_left_inv, TCMonoid.mul_one, TCMonoid.one_mul] at h3
    exact h3

end GroupHom

-- ============================================================================
-- Rings, Commutative Rings, Fields
-- ============================================================================

class TCRing (α : Type u) extends Add α, Zero α, Neg α, Mul α, One α where
  add_assoc : ∀ a b c : α, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : α, a + b = b + a
  zero_add : ∀ a : α, 0 + a = a
  add_zero : ∀ a : α, a + 0 = a
  add_left_neg : ∀ a : α, -a + a = 0
  mul_assoc : ∀ a b c : α, (a * b) * c = a * (b * c)
  one_mul : ∀ a : α, 1 * a = a
  mul_one : ∀ a : α, a * 1 = a
  left_distrib : ∀ a b c : α, a * (b + c) = a * b + a * c
  right_distrib : ∀ a b c : α, (a + b) * c = a * c + b * c

class TCCommRing (α : Type u) extends TCRing α where
  mul_comm : ∀ a b : α, a * b = b * a

class TCField (α : Type u) extends TCCommRing α, Inv α where
  zero_ne_one : (0 : α) ≠ 1
  mul_inv_cancel : ∀ {a : α}, a ≠ 0 → a * a⁻¹ = 1

section RingTheorems

variable {R : Type u} [TCRing R]

theorem add_right_neg (a : R) : a + -a = 0 := by
  rw [TCRing.add_comm, TCRing.add_left_neg]

theorem add_left_cancel {a b c : R} (h : a + b = a + c) : b = c := by
  have h1 : -a + (a + b) = -a + (a + c) := congrArg (fun x => -a + x) h
  rw [← TCRing.add_assoc, ← TCRing.add_assoc,
      TCRing.add_left_neg, TCRing.zero_add, TCRing.zero_add] at h1
  exact h1

theorem zero_mul (a : R) : 0 * a = 0 := by
  apply add_left_cancel (a := 0 * a)
  rw [← TCRing.right_distrib, TCRing.zero_add, TCRing.add_zero]

theorem mul_zero (a : R) : a * 0 = 0 := by
  apply add_left_cancel (a := a * 0)
  rw [← TCRing.left_distrib, TCRing.zero_add, TCRing.add_zero]

theorem neg_zero_eq : -(0 : R) = 0 := by
  have h := add_right_neg (0 : R)
  rwa [TCRing.zero_add] at h

theorem neg_eq_of_add_eq_zero {a b : R} (h : a + b = 0) : b = -a := by
  apply add_left_cancel (a := a)
  rw [h, add_right_neg]

theorem neg_mul (a b : R) : (-a) * b = -(a * b) :=
  neg_eq_of_add_eq_zero (by rw [← TCRing.right_distrib, add_right_neg, zero_mul])

theorem mul_neg (a b : R) : a * (-b) = -(a * b) :=
  neg_eq_of_add_eq_zero (by rw [← TCRing.left_distrib, add_right_neg, mul_zero])

theorem neg_add_rev (a b : R) : -(a + b) = -a + -b := by
  symm
  apply neg_eq_of_add_eq_zero
  calc
    (a + b) + (-a + -b) = a + (b + (-a + -b)) := TCRing.add_assoc a b (-a + -b)
    _ = a + ((b + -a) + -b) := by rw [← TCRing.add_assoc b (-a) (-b)]
    _ = a + ((-a + b) + -b) := by rw [TCRing.add_comm b (-a)]
    _ = a + (-a + (b + -b)) := by rw [TCRing.add_assoc (-a) b (-b)]
    _ = a + (-a + 0) := by rw [add_right_neg]
    _ = a + -a := by rw [TCRing.add_zero]
    _ = 0 := add_right_neg a

theorem inv_mul_cancel {F : Type u} [TCField F] {a : F} (ha : a ≠ 0) : a⁻¹ * a = 1 := by
  rw [TCCommRing.mul_comm, TCField.mul_inv_cancel ha]

end RingTheorems

-- ============================================================================
-- Ring Homomorphisms
-- ============================================================================

structure RingHom (R S : Type u) [TCRing R] [TCRing S] where
  toFun : R → S
  map_one : toFun 1 = 1
  map_add : ∀ a b : R, toFun (a + b) = toFun a + toFun b
  map_mul : ∀ a b : R, toFun (a * b) = toFun a * toFun b

namespace RingHom

variable {R S T : Type u} [TCRing R] [TCRing S] [TCRing T]

theorem map_zero (f : RingHom R S) : f.toFun 0 = 0 := by
  apply add_left_cancel (a := f.toFun 0)
  rw [← f.map_add, TCRing.zero_add, TCRing.add_zero]

theorem map_neg (f : RingHom R S) (a : R) : f.toFun (-a) = -(f.toFun a) := by
  apply neg_eq_of_add_eq_zero
  rw [← f.map_add, add_right_neg, f.map_zero]

def id (R : Type u) [TCRing R] : RingHom R R where
  toFun := fun a => a
  map_one := rfl
  map_add := fun _ _ => rfl
  map_mul := fun _ _ => rfl

def comp (g : RingHom S T) (f : RingHom R S) : RingHom R T where
  toFun := fun a => g.toFun (f.toFun a)
  map_one := by rw [f.map_one, g.map_one]
  map_add := fun a b => by rw [f.map_add, g.map_add]
  map_mul := fun a b => by rw [f.map_mul, g.map_mul]

def ker (f : RingHom R S) : R → Prop := fun a => f.toFun a = 0

theorem ker_zero (f : RingHom R S) : f.ker 0 := f.map_zero

theorem ker_add (f : RingHom R S) {a b : R} (ha : f.ker a) (hb : f.ker b) : f.ker (a + b) := by
  change f.toFun (a + b) = 0
  rw [f.map_add, ha, hb, TCRing.zero_add]

theorem ker_neg (f : RingHom R S) {a : R} (ha : f.ker a) : f.ker (-a) := by
  change f.toFun (-a) = 0
  rw [f.map_neg, ha, neg_zero_eq]

theorem ker_mul_left (f : RingHom R S) (r : R) {a : R} (ha : f.ker a) : f.ker (r * a) := by
  change f.toFun (r * a) = 0
  rw [f.map_mul, ha, mul_zero]

theorem ker_mul_right (f : RingHom R S) {a : R} (r : R) (ha : f.ker a) : f.ker (a * r) := by
  change f.toFun (a * r) = 0
  rw [f.map_mul, ha, zero_mul]

end RingHom

-- ============================================================================
-- Concrete Instances: Int, PureNSA.Q, PureNSA.R
-- ============================================================================

instance instTCCommRingInt : TCCommRing Int where
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul
  mul_comm := Int.mul_comm

instance instInvPureNSAQ : Inv PureNSA.Q := ⟨PureNSA.Q.inv⟩

instance instTCFieldPureNSAQ : TCField PureNSA.Q where
  add_assoc := PureNSA.Q.add_assoc
  add_comm := PureNSA.Q.add_comm
  zero_add := PureNSA.Q.zero_add
  add_zero := PureNSA.Q.add_zero
  add_left_neg := PureNSA.Q.neg_add_cancel
  mul_assoc := PureNSA.Q.mul_assoc
  one_mul := PureNSA.Q.one_mul
  mul_one := PureNSA.Q.mul_one
  left_distrib := PureNSA.Q.left_distrib
  right_distrib := PureNSA.Q.right_distrib
  mul_comm := PureNSA.Q.mul_comm
  zero_ne_one := PureNSA.Q.zero_ne_one
  mul_inv_cancel := PureNSA.Q.mul_inv_cancel

noncomputable instance instInvPureNSAR : Inv PureNSA.R := ⟨PureNSA.R.inv⟩

noncomputable instance instTCFieldPureNSAR : TCField PureNSA.R where
  add_assoc := PureNSA.R.add_assoc
  add_comm := PureNSA.R.add_comm
  zero_add := PureNSA.R.zero_add
  add_zero := PureNSA.R.add_zero
  add_left_neg := PureNSA.R.neg_add_cancel
  mul_assoc := PureNSA.R.mul_assoc
  one_mul := PureNSA.R.one_mul
  mul_one := PureNSA.R.mul_one
  left_distrib := PureNSA.R.left_distrib
  right_distrib := PureNSA.R.right_distrib
  mul_comm := PureNSA.R.mul_comm
  zero_ne_one := PureNSA.R.zero_ne_one
  mul_inv_cancel := PureNSA.R.mul_inv_cancel

/-- Additive abelian group wrapper for any `TCRing`. -/
def AddOf (R : Type u) : Type u := R

instance instTCAbelianGroupAddOf (R : Type u) [TCRing R] : TCAbelianGroup (AddOf R) where
  mul := fun (a b : R) => a + b
  one := (0 : R)
  inv := fun (a : R) => -a
  mul_assoc := TCRing.add_assoc (α := R)
  one_mul := TCRing.zero_add (α := R)
  mul_one := TCRing.add_zero (α := R)
  mul_left_inv := TCRing.add_left_neg (α := R)
  mul_right_inv := add_right_neg (R := R)
  mul_comm := TCRing.add_comm (α := R)

end Algebra
end TechCore
