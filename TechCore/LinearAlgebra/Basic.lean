/-
  TechCore.LinearAlgebra.Basic
  Pure-Init linear algebra: vector spaces over `TCField`, linear maps,
  composition, kernel subspace closure, `Mat2` (2×2 matrices with `mul`, `id`,
  `det`, `trace`, `det_mul`, `mul_adjugate`, invertibility from `det ≠ 0`),
  and `Mat3` (3×3 matrices with `det`, `transpose`, `det_id`, `det_transpose`).
-/
import TechCore.Algebra.Basic

set_option autoImplicit false

namespace TechCore
namespace LinearAlgebra

open TechCore.Algebra

universe u v w

-- ============================================================================
-- Vector Spaces, Subspaces, Linear Maps
-- ============================================================================

class TCVectorSpace (K : Type u) (V : Type v) [TCField K] where
  add : V → V → V
  zero : V
  neg : V → V
  smul : K → V → V
  add_assoc : ∀ x y z : V, add (add x y) z = add x (add y z)
  add_comm : ∀ x y : V, add x y = add y x
  zero_add : ∀ x : V, add zero x = x
  add_left_neg : ∀ x : V, add (neg x) x = zero
  smul_add : ∀ (a : K) (x y : V), smul a (add x y) = add (smul a x) (smul a y)
  add_smul : ∀ (a b : K) (x : V), smul (a + b) x = add (smul a x) (smul b x)
  mul_smul : ∀ (a b : K) (x : V), smul (a * b) x = smul a (smul b x)
  one_smul : ∀ x : V, smul 1 x = x

section VectorSpaceTheorems

variable {K : Type u} {V : Type v} [TCField K] [TCVectorSpace K V]

theorem add_zero (x : V) :
    TCVectorSpace.add K x (TCVectorSpace.zero K (V := V)) = x := by
  rw [TCVectorSpace.add_comm, TCVectorSpace.zero_add]

theorem add_right_neg (x : V) :
    TCVectorSpace.add K x (TCVectorSpace.neg K x) = TCVectorSpace.zero K (V := V) := by
  rw [TCVectorSpace.add_comm, TCVectorSpace.add_left_neg]

theorem add_left_cancel {x y z : V}
    (h : TCVectorSpace.add K x y = TCVectorSpace.add K x z) : y = z := by
  have h1 := congrArg (fun t => TCVectorSpace.add K (TCVectorSpace.neg K x) t) h
  rw [← TCVectorSpace.add_assoc, ← TCVectorSpace.add_assoc,
      TCVectorSpace.add_left_neg, TCVectorSpace.zero_add, TCVectorSpace.zero_add] at h1
  exact h1

theorem zero_smul (x : V) :
    TCVectorSpace.smul (0 : K) x = TCVectorSpace.zero K (V := V) := by
  apply add_left_cancel (K := K) (x := TCVectorSpace.smul (0 : K) x)
  rw [← TCVectorSpace.add_smul, TCRing.zero_add, add_zero (K := K)]

theorem smul_zero (a : K) :
    TCVectorSpace.smul a (TCVectorSpace.zero K (V := V)) = TCVectorSpace.zero K (V := V) := by
  apply add_left_cancel (K := K) (x := TCVectorSpace.smul a (TCVectorSpace.zero K (V := V)))
  rw [← TCVectorSpace.smul_add, TCVectorSpace.zero_add, add_zero (K := K)]

theorem add_right_cancel {x y z : V}
    (h : TCVectorSpace.add K x z = TCVectorSpace.add K y z) : x = y := by
  apply add_left_cancel (K := K) (x := z)
  rwa [TCVectorSpace.add_comm z x, TCVectorSpace.add_comm z y]

theorem vs_neg_eq_of_add_eq_zero {x y : V}
    (h : TCVectorSpace.add K x y = TCVectorSpace.zero K (V := V)) :
    y = TCVectorSpace.neg K x := by
  apply add_left_cancel (K := K) (x := x)
  rw [h, add_right_neg (K := K)]

theorem neg_zero :
    TCVectorSpace.neg K (TCVectorSpace.zero K (V := V)) = TCVectorSpace.zero K (V := V) := by
  symm
  exact vs_neg_eq_of_add_eq_zero (K := K) (TCVectorSpace.zero_add (K := K) _)

theorem neg_neg (x : V) :
    TCVectorSpace.neg K (TCVectorSpace.neg K x) = x :=
  (vs_neg_eq_of_add_eq_zero (K := K) (TCVectorSpace.add_left_neg (K := K) x)).symm

theorem neg_add (x y : V) :
    TCVectorSpace.neg K (TCVectorSpace.add K x y) =
    TCVectorSpace.add K (TCVectorSpace.neg K x) (TCVectorSpace.neg K y) := by
  symm
  apply vs_neg_eq_of_add_eq_zero (K := K)
  calc
    TCVectorSpace.add K (TCVectorSpace.add K x y)
        (TCVectorSpace.add K (TCVectorSpace.neg K x) (TCVectorSpace.neg K y))
      = TCVectorSpace.add K x
          (TCVectorSpace.add K y
            (TCVectorSpace.add K (TCVectorSpace.neg K x) (TCVectorSpace.neg K y))) :=
        TCVectorSpace.add_assoc _ _ _
    _ = TCVectorSpace.add K x
          (TCVectorSpace.add K (TCVectorSpace.add K y (TCVectorSpace.neg K x))
            (TCVectorSpace.neg K y)) := by rw [← TCVectorSpace.add_assoc y]
    _ = TCVectorSpace.add K x
          (TCVectorSpace.add K (TCVectorSpace.add K (TCVectorSpace.neg K x) y)
            (TCVectorSpace.neg K y)) := by rw [TCVectorSpace.add_comm y (TCVectorSpace.neg K x)]
    _ = TCVectorSpace.add K x
          (TCVectorSpace.add K (TCVectorSpace.neg K x)
            (TCVectorSpace.add K y (TCVectorSpace.neg K y))) := by
        rw [TCVectorSpace.add_assoc (TCVectorSpace.neg K x)]
    _ = TCVectorSpace.add K x
          (TCVectorSpace.add K (TCVectorSpace.neg K x) (TCVectorSpace.zero K (V := V))) := by
        rw [add_right_neg (K := K)]
    _ = TCVectorSpace.add K x (TCVectorSpace.neg K x) := by rw [add_zero (K := K)]
    _ = TCVectorSpace.zero K (V := V) := add_right_neg (K := K) x

theorem smul_neg (a : K) (x : V) :
    TCVectorSpace.smul a (TCVectorSpace.neg K x) =
    TCVectorSpace.neg K (TCVectorSpace.smul a x) := by
  apply vs_neg_eq_of_add_eq_zero (K := K)
  rw [← TCVectorSpace.smul_add, add_right_neg (K := K), smul_zero (K := K)]

theorem neg_smul (a : K) (x : V) :
    TCVectorSpace.smul (-a) x = TCVectorSpace.neg K (TCVectorSpace.smul a x) := by
  apply vs_neg_eq_of_add_eq_zero (K := K)
  rw [← TCVectorSpace.add_smul, Algebra.add_right_neg, zero_smul (K := K)]

theorem add_neg_cancel_right (x y : V) :
    TCVectorSpace.add K (TCVectorSpace.add K x y) (TCVectorSpace.neg K y) = x := by
  rw [TCVectorSpace.add_assoc, add_right_neg (K := K), add_zero (K := K)]

theorem neg_add_cancel_left (x y : V) :
    TCVectorSpace.add K (TCVectorSpace.neg K x) (TCVectorSpace.add K x y) = y := by
  rw [← TCVectorSpace.add_assoc, TCVectorSpace.add_left_neg, TCVectorSpace.zero_add]

end VectorSpaceTheorems

structure Subspace (K : Type u) (V : Type v) [TCField K] [TCVectorSpace K V] where
  carrier : V → Prop
  zero_mem : carrier (TCVectorSpace.zero K (V := V))
  add_mem : ∀ {x y : V}, carrier x → carrier y → carrier (TCVectorSpace.add K x y)
  smul_mem : ∀ (a : K) {x : V}, carrier x → carrier (TCVectorSpace.smul a x)

structure LinearMap (K : Type u) (V : Type v) (W : Type w)
    [TCField K] [TCVectorSpace K V] [TCVectorSpace K W] where
  toFun : V → W
  map_add : ∀ x y : V,
    toFun (TCVectorSpace.add K x y) = TCVectorSpace.add K (toFun x) (toFun y)
  map_smul : ∀ (a : K) (x : V),
    toFun (TCVectorSpace.smul a x) = TCVectorSpace.smul a (toFun x)

namespace LinearMap

variable {K : Type u} {V : Type v} {W : Type w} {U : Type w}
  [TCField K] [TCVectorSpace K V] [TCVectorSpace K W] [TCVectorSpace K U]

theorem map_zero (f : LinearMap K V W) :
    f.toFun (TCVectorSpace.zero K (V := V)) = TCVectorSpace.zero K (V := W) := by
  have h := f.map_smul (0 : K) (TCVectorSpace.zero K (V := V))
  rw [zero_smul (K := K), zero_smul (K := K)] at h
  exact h

def id (K : Type u) (V : Type v) [TCField K] [TCVectorSpace K V] : LinearMap K V V where
  toFun := fun x => x
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

def comp (g : LinearMap K W U) (f : LinearMap K V W) : LinearMap K V U where
  toFun := fun x => g.toFun (f.toFun x)
  map_add := fun x y => by rw [f.map_add, g.map_add]
  map_smul := fun a x => by rw [f.map_smul, g.map_smul]

def ker (f : LinearMap K V W) : V → Prop := fun x => f.toFun x = TCVectorSpace.zero K (V := W)

def kerSubspace (f : LinearMap K V W) : Subspace K V where
  carrier := f.ker
  zero_mem := f.map_zero
  add_mem := fun {x y} hx hy => by
    change f.toFun (TCVectorSpace.add K x y) = TCVectorSpace.zero K (V := W)
    rw [f.map_add, hx, hy, TCVectorSpace.zero_add]
  smul_mem := fun a {x} hx => by
    change f.toFun (TCVectorSpace.smul a x) = TCVectorSpace.zero K (V := W)
    rw [f.map_smul, hx, smul_zero (K := K)]

@[ext]
theorem ext {f g : LinearMap K V W} (h : ∀ x : V, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g
  simp only [LinearMap.mk.injEq]
  funext x
  exact h x

theorem map_neg (f : LinearMap K V W) (x : V) :
    f.toFun (TCVectorSpace.neg K x) = TCVectorSpace.neg K (f.toFun x) := by
  apply vs_neg_eq_of_add_eq_zero (K := K)
  rw [← f.map_add, add_right_neg (K := K), f.map_zero]

theorem id_comp (f : LinearMap K V W) : comp (id K W) f = f := rfl

theorem comp_id (f : LinearMap K W U) : comp f (id K W) = f := rfl

theorem comp_assoc {Z : Type w} [TCVectorSpace K Z]
    (h : LinearMap K U Z) (g : LinearMap K W U) (f : LinearMap K V W) :
    comp (comp h g) f = comp h (comp g f) := rfl

theorem injective_iff_ker_trivial (f : LinearMap K V W) :
    (∀ x y : V, f.toFun x = f.toFun y → x = y) ↔
      (∀ x : V, f.ker x → x = TCVectorSpace.zero K (V := V)) := by
  constructor
  · intro hinj x hx
    exact hinj x (TCVectorSpace.zero K (V := V)) (by rw [hx, f.map_zero])
  · intro hker x y hxy
    have hdiff : f.ker (TCVectorSpace.add K x (TCVectorSpace.neg K y)) := by
      change f.toFun (TCVectorSpace.add K x (TCVectorSpace.neg K y)) =
        TCVectorSpace.zero K (V := W)
      rw [f.map_add, f.map_neg, hxy, add_right_neg (K := K)]
    have hzero := hker _ hdiff
    have hadd := congrArg (fun t => TCVectorSpace.add K t y) hzero
    simp only [TCVectorSpace.add_assoc, TCVectorSpace.add_left_neg,
      add_zero (K := K), TCVectorSpace.zero_add] at hadd
    exact hadd

end LinearMap

-- ============================================================================
-- 2×2 Matrices (`Mat2`) over TCCommRing / TCField
-- ============================================================================

structure Mat2 (R : Type u) where
  a11 : R
  a12 : R
  a21 : R
  a22 : R

namespace Mat2

@[ext]
theorem ext {R : Type u} {A B : Mat2 R}
    (h11 : A.a11 = B.a11) (h12 : A.a12 = B.a12)
    (h21 : A.a21 = B.a21) (h22 : A.a22 = B.a22) : A = B := by
  cases A; cases B; simp_all

section RingOps

variable {R : Type u} [TCCommRing R]

def zero : Mat2 R := ⟨0, 0, 0, 0⟩
def id : Mat2 R := ⟨1, 0, 0, 1⟩

def add (A B : Mat2 R) : Mat2 R :=
  ⟨A.a11 + B.a11, A.a12 + B.a12, A.a21 + B.a21, A.a22 + B.a22⟩

def mul (A B : Mat2 R) : Mat2 R :=
  ⟨A.a11 * B.a11 + A.a12 * B.a21, A.a11 * B.a12 + A.a12 * B.a22,
   A.a21 * B.a11 + A.a22 * B.a21, A.a21 * B.a12 + A.a22 * B.a22⟩

def transpose (A : Mat2 R) : Mat2 R :=
  ⟨A.a11, A.a21, A.a12, A.a22⟩

def det (A : Mat2 R) : R :=
  A.a11 * A.a22 + -(A.a12 * A.a21)

def trace (A : Mat2 R) : R :=
  A.a11 + A.a22

def adjugate (A : Mat2 R) : Mat2 R :=
  ⟨A.a22, -A.a12, -A.a21, A.a11⟩

def smul (c : R) (A : Mat2 R) : Mat2 R :=
  ⟨c * A.a11, c * A.a12, c * A.a21, c * A.a22⟩

private theorem add_left_comm' (a b c : R) : a + (b + c) = b + (a + c) := by
  rw [← TCRing.add_assoc, TCRing.add_comm a b, TCRing.add_assoc]

private theorem add4_swap (a b c d : R) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [TCRing.add_assoc, ← TCRing.add_assoc b c d, TCRing.add_comm b c,
      TCRing.add_assoc c b d, ← TCRing.add_assoc]

private theorem mul_left_comm' (a b c : R) : a * (b * c) = b * (a * c) := by
  rw [← TCRing.mul_assoc, TCCommRing.mul_comm a b, TCRing.mul_assoc]

private theorem neg_neg' (a : R) : -(-a) = a :=
  (neg_eq_of_add_eq_zero (TCRing.add_left_neg a)).symm

private theorem mul4_swap (a b c d : R) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [TCRing.mul_assoc, ← TCRing.mul_assoc b c d, TCCommRing.mul_comm b c,
      TCRing.mul_assoc c b d, ← TCRing.mul_assoc]

theorem det_id : det (id (R := R)) = 1 := by
  simp [det, id, zero_mul, neg_zero_eq, TCRing.one_mul, TCRing.add_zero]

theorem det_transpose (A : Mat2 R) : det (transpose A) = det A := by
  simp [det, transpose, TCCommRing.mul_comm A.a21 A.a12]

theorem trace_add (A B : Mat2 R) : trace (add A B) = trace A + trace B := by
  simp [trace, add, add4_swap]

theorem trace_transpose (A : Mat2 R) : trace (transpose A) = trace A := rfl

theorem mul_id (A : Mat2 R) : mul A id = A := by
  ext <;> simp [mul, id, mul_zero, TCRing.mul_one, TCRing.add_zero, TCRing.zero_add]

theorem id_mul (A : Mat2 R) : mul id A = A := by
  ext <;> simp [mul, id, zero_mul, TCRing.one_mul, TCRing.add_zero, TCRing.zero_add]

theorem mul_adjugate (A : Mat2 R) : mul A (adjugate A) = smul (det A) id := by
  ext
  · simp [mul, adjugate, smul, id, det, mul_neg, TCRing.mul_one,
          TCCommRing.mul_comm A.a12 A.a21]
  · simp only [mul, adjugate, smul, id, mul_neg, mul_zero,
               TCCommRing.mul_comm A.a11 A.a12]
    exact TCRing.add_left_neg _
  · simp only [mul, adjugate, smul, id, mul_neg, mul_zero,
               TCCommRing.mul_comm A.a22 A.a21]
    exact Algebra.add_right_neg _
  · simp only [mul, adjugate, smul, id, det, mul_neg, TCRing.mul_one,
               TCCommRing.mul_comm A.a22 A.a11, TCCommRing.mul_comm A.a21 A.a12]
    exact TCRing.add_comm _ _

theorem adjugate_mul (A : Mat2 R) : mul (adjugate A) A = smul (det A) id := by
  ext
  · simp [mul, adjugate, smul, id, det, neg_mul, TCRing.mul_one,
          TCCommRing.mul_comm A.a22 A.a11]
  · simp only [mul, adjugate, smul, id, neg_mul, mul_zero,
               TCCommRing.mul_comm A.a22 A.a12]
    exact Algebra.add_right_neg _
  · simp only [mul, adjugate, smul, id, neg_mul, mul_zero,
               TCCommRing.mul_comm A.a21 A.a11]
    exact TCRing.add_left_neg _
  · simp only [mul, adjugate, smul, id, det, neg_mul, TCRing.mul_one,
               TCCommRing.mul_comm A.a21 A.a12]
    exact TCRing.add_comm _ _

private theorem det_mul_aux (a b c d e f g h : R) :
    (a * e + b * g) * (c * f + d * h) + -((a * f + b * h) * (c * e + d * g)) =
    (a * d + -(b * c)) * (e * h + -(f * g)) := by
  have expand_lhs :
      (a * e + b * g) * (c * f + d * h) + -((a * f + b * h) * (c * e + d * g)) =
      (((a * e) * (c * f) + (a * e) * (d * h)) + ((b * g) * (c * f) + (b * g) * (d * h))) +
      ((-((a * f) * (c * e)) + -((a * f) * (d * g))) + (-((b * h) * (c * e)) + -((b * h) * (d * g)))) := by
    simp only [TCRing.left_distrib, TCRing.right_distrib, neg_add_rev]
    congr 1 <;> exact add4_swap _ _ _ _
  have expand_rhs :
      (a * d + -(b * c)) * (e * h + -(f * g)) =
      ((a * d) * (e * h) + -((a * d) * (f * g))) + (-((b * c) * (e * h)) + (b * c) * (f * g)) := by
    simp only [TCRing.left_distrib, TCRing.right_distrib, neg_mul, mul_neg, neg_add_rev, neg_neg']
    exact add4_swap _ _ _ _
  have t1 : (a * e) * (c * f) = (a * f) * (c * e) := by
    rw [mul4_swap a e c f, mul4_swap a f c e, TCCommRing.mul_comm e f]
  have t4 : (b * g) * (d * h) = (b * h) * (d * g) := by
    rw [mul4_swap b g d h, mul4_swap b h d g, TCCommRing.mul_comm g h]
  have r1 : (a * e) * (d * h) = (a * d) * (e * h) := mul4_swap a e d h
  have r2 : (a * f) * (d * g) = (a * d) * (f * g) := mul4_swap a f d g
  have r3 : (b * h) * (c * e) = (b * c) * (e * h) := by
    rw [mul4_swap b h c e, TCCommRing.mul_comm h e]
  have r4 : (b * g) * (c * f) = (b * c) * (f * g) := by
    rw [mul4_swap b g c f, TCCommRing.mul_comm g f]
  rw [expand_lhs, expand_rhs, t1, t4, r1, r2, r3, r4]
  let A := (a * f) * (c * e)
  let B := (a * d) * (e * h)
  let C := (b * c) * (f * g)
  let D := (b * h) * (d * g)
  let E := (a * d) * (f * g)
  let F := (b * c) * (e * h)
  change ((A + B) + (C + D)) + ((-A + -E) + (-F + -D)) = (B + -E) + (-F + C)
  rw [add4_swap (A + B) (C + D) (-A + -E) (-F + -D),
      add4_swap A B (-A) (-E), add4_swap C D (-F) (-D),
      Algebra.add_right_neg A, Algebra.add_right_neg D,
      TCRing.zero_add, TCRing.add_zero, TCRing.add_comm C (-F)]

theorem det_mul (A B : Mat2 R) : det (mul A B) = det A * det B :=
  det_mul_aux A.a11 A.a12 A.a21 A.a22 B.a11 B.a12 B.a21 B.a22

theorem add_comm (A B : Mat2 R) : add A B = add B A := by
  ext <;> simp [add, TCRing.add_comm]

theorem add_assoc (A B C : Mat2 R) : add (add A B) C = add A (add B C) := by
  ext <;> simp [add, TCRing.add_assoc]

theorem zero_add (A : Mat2 R) : add zero A = A := by
  ext <;> simp [add, zero, TCRing.zero_add]

theorem add_zero (A : Mat2 R) : add A zero = A := by
  ext <;> simp [add, zero, TCRing.add_zero]

omit [TCCommRing R] in
theorem transpose_transpose (A : Mat2 R) : transpose (transpose A) = A := rfl

theorem transpose_id : transpose (id (R := R)) = id := rfl

theorem transpose_zero : transpose (zero (R := R)) = zero := rfl

theorem transpose_add (A B : Mat2 R) : transpose (add A B) = add (transpose A) (transpose B) :=
  rfl

theorem transpose_smul (c : R) (A : Mat2 R) : transpose (smul c A) = smul c (transpose A) := rfl

theorem transpose_mul (A B : Mat2 R) : transpose (mul A B) = mul (transpose B) (transpose A) := by
  ext <;> simp [transpose, mul, TCCommRing.mul_comm]

theorem mul_zero (A : Mat2 R) : mul A zero = zero := by
  ext <;> simp [mul, zero, Algebra.mul_zero, TCRing.add_zero]

theorem zero_mul (A : Mat2 R) : mul zero A = zero := by
  ext <;> simp [mul, zero, Algebra.zero_mul, TCRing.add_zero]

theorem left_distrib (A B C : Mat2 R) : mul A (add B C) = add (mul A B) (mul A C) := by
  ext <;> simp [mul, add, TCRing.left_distrib, add4_swap]

theorem right_distrib (A B C : Mat2 R) : mul (add A B) C = add (mul A C) (mul B C) := by
  ext <;> simp [mul, add, TCRing.right_distrib, add4_swap]

theorem mul_assoc (A B C : Mat2 R) : mul (mul A B) C = mul A (mul B C) := by
  ext <;> simp [mul, TCRing.left_distrib, TCRing.right_distrib, TCRing.mul_assoc, add4_swap]

theorem smul_zero (c : R) : smul c (zero (R := R)) = zero := by
  ext <;> simp [smul, zero, Algebra.mul_zero]

theorem zero_smul (A : Mat2 R) : smul 0 A = zero := by
  ext <;> simp [smul, zero, Algebra.zero_mul]

theorem one_smul (A : Mat2 R) : smul 1 A = A := by
  ext <;> simp [smul, TCRing.one_mul]

theorem mul_smul (a b : R) (A : Mat2 R) : smul (a * b) A = smul a (smul b A) := by
  ext <;> simp [smul, TCRing.mul_assoc]

theorem smul_add (c : R) (A B : Mat2 R) : smul c (add A B) = add (smul c A) (smul c B) := by
  ext <;> simp [smul, add, TCRing.left_distrib]

theorem add_smul (a b : R) (A : Mat2 R) : smul (a + b) A = add (smul a A) (smul b A) := by
  ext <;> simp [smul, add, TCRing.right_distrib]

theorem smul_mul_left (c : R) (A B : Mat2 R) : mul (smul c A) B = smul c (mul A B) := by
  ext <;> simp [mul, smul, TCRing.left_distrib, TCRing.mul_assoc]

theorem smul_mul_right (c : R) (A B : Mat2 R) : mul A (smul c B) = smul c (mul A B) := by
  ext <;> simp [mul, smul, TCRing.left_distrib, mul_left_comm']

theorem trace_zero : trace (zero (R := R)) = 0 := by
  simp [trace, zero, TCRing.add_zero]

theorem trace_id : trace (id (R := R)) = 1 + 1 := rfl

theorem trace_smul (c : R) (A : Mat2 R) : trace (smul c A) = c * trace A := by
  simp [trace, smul, TCRing.left_distrib]

theorem trace_mul_comm (A B : Mat2 R) : trace (mul A B) = trace (mul B A) := by
  simp only [trace, mul]
  rw [TCCommRing.mul_comm A.a11 B.a11, TCCommRing.mul_comm A.a12 B.a21,
      TCCommRing.mul_comm A.a21 B.a12, TCCommRing.mul_comm A.a22 B.a22]
  exact add4_swap _ _ _ _

theorem det_zero : det (zero (R := R)) = 0 := by
  simp [det, zero, Algebra.zero_mul, neg_zero_eq, TCRing.add_zero]

theorem det_smul (c : R) (A : Mat2 R) : det (smul c A) = (c * c) * det A := by
  simp only [det, smul]
  rw [mul4_swap c A.a11 c A.a22, mul4_swap c A.a12 c A.a21,
      TCRing.left_distrib, mul_neg]

theorem adjugate_id : adjugate (id (R := R)) = id := by
  ext <;> simp [adjugate, id, neg_zero_eq]

theorem adjugate_zero : adjugate (zero (R := R)) = zero := by
  ext <;> simp [adjugate, zero, neg_zero_eq]

theorem adjugate_transpose (A : Mat2 R) : adjugate (transpose A) = transpose (adjugate A) := rfl

theorem det_adjugate (A : Mat2 R) : det (adjugate A) = det A := by
  simp only [det, adjugate, neg_mul, mul_neg, neg_neg',
             TCCommRing.mul_comm A.a22 A.a11]

end RingOps

section FieldOps

variable {K : Type u} [TCField K]

def inv (A : Mat2 K) : Mat2 K := smul (det A)⁻¹ (adjugate A)

theorem mul_inv_of_det_ne_zero {A : Mat2 K} (hdet : det A ≠ 0) :
    mul A (inv A) = id := by
  have hsmul : mul A (smul (det A)⁻¹ (adjugate A)) = smul (det A)⁻¹ (mul A (adjugate A)) := by
    ext <;> simp only [mul, smul, TCRing.left_distrib, mul_left_comm']
  rw [inv, hsmul, mul_adjugate]
  ext <;> simp [smul, id, ← TCRing.mul_assoc, inv_mul_cancel hdet, TCRing.one_mul]

theorem inv_mul_of_det_ne_zero {A : Mat2 K} (hdet : det A ≠ 0) :
    mul (inv A) A = id := by
  have hsmul : mul (smul (det A)⁻¹ (adjugate A)) A = smul (det A)⁻¹ (mul (adjugate A) A) := by
    ext <;> simp only [mul, smul, TCRing.left_distrib, TCRing.mul_assoc]
  rw [inv, hsmul, adjugate_mul]
  ext <;> simp [smul, id, ← TCRing.mul_assoc, inv_mul_cancel hdet, TCRing.one_mul]

end FieldOps

end Mat2

-- ============================================================================
-- 2D Vectors (`Vec2`), Dot Product, and Matrix-Vector Action over TCCommRing
-- ============================================================================

structure Vec2 (R : Type u) where
  x : R
  y : R

namespace Vec2

@[ext]
theorem ext {R : Type u} {u v : Vec2 R} (hx : u.x = v.x) (hy : u.y = v.y) : u = v := by
  cases u; cases v; simp_all

section RingOps

variable {R : Type u} [TCCommRing R]

def zero : Vec2 R := ⟨0, 0⟩
def add (u v : Vec2 R) : Vec2 R := ⟨u.x + v.x, u.y + v.y⟩
def neg (u : Vec2 R) : Vec2 R := ⟨-u.x, -u.y⟩
def smul (c : R) (u : Vec2 R) : Vec2 R := ⟨c * u.x, c * u.y⟩
def dot (u v : Vec2 R) : R := u.x * v.x + u.y * v.y
def mulVec (A : Mat2 R) (v : Vec2 R) : Vec2 R :=
  ⟨A.a11 * v.x + A.a12 * v.y, A.a21 * v.x + A.a22 * v.y⟩

private theorem add4_swap2 (a b c d : R) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [TCRing.add_assoc, ← TCRing.add_assoc b c d, TCRing.add_comm b c,
      TCRing.add_assoc c b d, ← TCRing.add_assoc]

private theorem mul_left_comm2 (a b c : R) : a * (b * c) = b * (a * c) := by
  rw [← TCRing.mul_assoc, TCCommRing.mul_comm a b, TCRing.mul_assoc]

theorem add_comm (u v : Vec2 R) : add u v = add v u := by
  ext <;> simp [add, TCRing.add_comm]

theorem add_assoc (u v w : Vec2 R) : add (add u v) w = add u (add v w) := by
  ext <;> simp [add, TCRing.add_assoc]

theorem zero_add (u : Vec2 R) : add zero u = u := by
  ext <;> simp [add, zero, TCRing.zero_add]

theorem add_zero (u : Vec2 R) : add u zero = u := by
  ext <;> simp [add, zero, TCRing.add_zero]

theorem add_left_neg (u : Vec2 R) : add (neg u) u = zero := by
  ext <;> simp [add, neg, zero, TCRing.add_left_neg]

theorem add_right_neg (u : Vec2 R) : add u (neg u) = zero := by
  ext <;> simp [add, neg, zero, Algebra.add_right_neg]

theorem dot_comm (u v : Vec2 R) : dot u v = dot v u := by
  simp [dot, TCCommRing.mul_comm]

theorem dot_zero_left (v : Vec2 R) : dot zero v = 0 := by
  simp [dot, zero, Algebra.zero_mul, TCRing.add_zero]

theorem dot_zero_right (u : Vec2 R) : dot u zero = 0 := by
  simp [dot, zero, Algebra.mul_zero, TCRing.add_zero]

theorem dot_add_left (u v w : Vec2 R) : dot (add u v) w = dot u w + dot v w := by
  simp [dot, add, TCRing.right_distrib, add4_swap2]

theorem dot_add_right (u v w : Vec2 R) : dot u (add v w) = dot u v + dot u w := by
  simp [dot, add, TCRing.left_distrib, add4_swap2]

theorem dot_smul_left (c : R) (u v : Vec2 R) : dot (smul c u) v = c * dot u v := by
  simp [dot, smul, TCRing.left_distrib, TCRing.mul_assoc]

theorem dot_smul_right (c : R) (u v : Vec2 R) : dot u (smul c v) = c * dot u v := by
  simp [dot, smul, TCRing.left_distrib, mul_left_comm2]

theorem mulVec_id (v : Vec2 R) : mulVec Mat2.id v = v := by
  ext <;> simp [mulVec, Mat2.id, TCRing.one_mul, Algebra.zero_mul,
                TCRing.add_zero, TCRing.zero_add]

theorem mulVec_zero (A : Mat2 R) : mulVec A zero = zero := by
  ext <;> simp [mulVec, zero, Algebra.mul_zero, TCRing.add_zero]

theorem mulVec_add (A : Mat2 R) (u v : Vec2 R) :
    mulVec A (add u v) = add (mulVec A u) (mulVec A v) := by
  ext <;> simp [mulVec, add, TCRing.left_distrib, add4_swap2]

theorem mulVec_smul (A : Mat2 R) (c : R) (v : Vec2 R) :
    mulVec A (smul c v) = smul c (mulVec A v) := by
  ext <;> simp [mulVec, smul, TCRing.left_distrib, mul_left_comm2]

theorem mulVec_mul (A B : Mat2 R) (v : Vec2 R) :
    mulVec (Mat2.mul A B) v = mulVec A (mulVec B v) := by
  ext <;> simp [mulVec, Mat2.mul, TCRing.left_distrib, TCRing.right_distrib,
                TCRing.mul_assoc, add4_swap2]

theorem dot_mulVec_transpose (A : Mat2 R) (u v : Vec2 R) :
    dot (mulVec A u) v = dot u (mulVec (Mat2.transpose A) v) := by
  simp only [dot, mulVec, Mat2.transpose, TCRing.left_distrib, TCRing.right_distrib,
             TCRing.mul_assoc]
  rw [mul_left_comm2 A.a11 u.x v.x, mul_left_comm2 A.a12 u.y v.x,
      mul_left_comm2 A.a21 u.x v.y, mul_left_comm2 A.a22 u.y v.y]
  exact add4_swap2 _ _ _ _

end RingOps

end Vec2

-- ============================================================================
-- 3×3 Matrices (`Mat3`) over TCCommRing
-- ============================================================================

structure Mat3 (R : Type u) where
  a11 : R
  a12 : R
  a13 : R
  a21 : R
  a22 : R
  a23 : R
  a31 : R
  a32 : R
  a33 : R

namespace Mat3

@[ext]
theorem ext {R : Type u} {A B : Mat3 R}
    (h11 : A.a11 = B.a11) (h12 : A.a12 = B.a12) (h13 : A.a13 = B.a13)
    (h21 : A.a21 = B.a21) (h22 : A.a22 = B.a22) (h23 : A.a23 = B.a23)
    (h31 : A.a31 = B.a31) (h32 : A.a32 = B.a32) (h33 : A.a33 = B.a33) : A = B := by
  cases A; cases B; simp_all

section RingOps

variable {R : Type u} [TCCommRing R]

def id : Mat3 R :=
  ⟨1, 0, 0,
   0, 1, 0,
   0, 0, 1⟩

def transpose (A : Mat3 R) : Mat3 R :=
  ⟨A.a11, A.a21, A.a31,
   A.a12, A.a22, A.a32,
   A.a13, A.a23, A.a33⟩

def trace (A : Mat3 R) : R := A.a11 + A.a22 + A.a33

/-- Cofactor expansion along the first row. -/
def det (A : Mat3 R) : R :=
  A.a11 * (A.a22 * A.a33 + -(A.a23 * A.a32)) +
  -(A.a12 * (A.a21 * A.a33 + -(A.a23 * A.a31))) +
  A.a13 * (A.a21 * A.a32 + -(A.a22 * A.a31))

omit [TCCommRing R] in
theorem transpose_transpose (A : Mat3 R) : transpose (transpose A) = A := rfl

theorem trace_transpose (A : Mat3 R) : trace (transpose A) = trace A := rfl

theorem det_id : det (id (R := R)) = 1 := by
  simp [det, id, zero_mul, mul_zero, TCRing.one_mul, neg_zero_eq, TCRing.add_zero]

private theorem add4_swap3 (a b c d : R) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [TCRing.add_assoc, ← TCRing.add_assoc b c d, TCRing.add_comm b c,
      TCRing.add_assoc c b d, ← TCRing.add_assoc]

private theorem mul_left_comm3 (a b c : R) : a * (b * c) = b * (a * c) := by
  rw [← TCRing.mul_assoc, TCCommRing.mul_comm a b, TCRing.mul_assoc]

private theorem neg_neg3 (a : R) : -(-a) = a :=
  (neg_eq_of_add_eq_zero (TCRing.add_left_neg a)).symm

private theorem det_expand (A : Mat3 R) :
    det A =
      (A.a11 * (A.a22 * A.a33) + -(A.a11 * (A.a23 * A.a32))) +
      (-(A.a12 * (A.a21 * A.a33)) + A.a12 * (A.a23 * A.a31)) +
      (A.a13 * (A.a21 * A.a32) + -(A.a13 * (A.a22 * A.a31))) := by
  simp only [det, TCRing.left_distrib, mul_neg, neg_add_rev, neg_neg3]

theorem det_transpose (A : Mat3 R) : det (transpose A) = det A := by
  rw [det_expand (transpose A), det_expand A]
  simp only [transpose]
  have h1 : A.a11 * (A.a32 * A.a23) = A.a11 * (A.a23 * A.a32) := by
    rw [TCCommRing.mul_comm A.a32 A.a23]
  have h2 : A.a21 * (A.a12 * A.a33) = A.a12 * (A.a21 * A.a33) := mul_left_comm3 _ _ _
  have h3 : A.a21 * (A.a32 * A.a13) = A.a13 * (A.a21 * A.a32) := by
    rw [TCCommRing.mul_comm A.a32 A.a13, mul_left_comm3]
  have h4 : A.a31 * (A.a12 * A.a23) = A.a12 * (A.a23 * A.a31) := by
    rw [mul_left_comm3, TCCommRing.mul_comm A.a31 A.a23]
  have h5 : A.a31 * (A.a22 * A.a13) = A.a13 * (A.a22 * A.a31) := by
    rw [TCCommRing.mul_comm A.a22 A.a13, mul_left_comm3, TCCommRing.mul_comm A.a31 A.a22]
  rw [h1, h2, h3, h4, h5]
  let p1 := A.a11 * (A.a22 * A.a33)
  let n1 := A.a11 * (A.a23 * A.a32)
  let n2 := A.a12 * (A.a21 * A.a33)
  let p2 := A.a12 * (A.a23 * A.a31)
  let p3 := A.a13 * (A.a21 * A.a32)
  let n3 := A.a13 * (A.a22 * A.a31)
  change ((p1 + -n1) + (-n2 + p3)) + (p2 + -n3) = ((p1 + -n1) + (-n2 + p2)) + (p3 + -n3)
  rw [TCRing.add_assoc (p1 + -n1) (-n2 + p3) (p2 + -n3),
      TCRing.add_assoc (p1 + -n1) (-n2 + p2) (p3 + -n3)]
  congr 1
  rw [add4_swap3 (-n2) p3 p2 (-n3), add4_swap3 (-n2) p2 p3 (-n3)]

def zero : Mat3 R :=
  ⟨0, 0, 0,
   0, 0, 0,
   0, 0, 0⟩

def add (A B : Mat3 R) : Mat3 R :=
  ⟨A.a11 + B.a11, A.a12 + B.a12, A.a13 + B.a13,
   A.a21 + B.a21, A.a22 + B.a22, A.a23 + B.a23,
   A.a31 + B.a31, A.a32 + B.a32, A.a33 + B.a33⟩

def smul (c : R) (A : Mat3 R) : Mat3 R :=
  ⟨c * A.a11, c * A.a12, c * A.a13,
   c * A.a21, c * A.a22, c * A.a23,
   c * A.a31, c * A.a32, c * A.a33⟩

def mul (A B : Mat3 R) : Mat3 R :=
  ⟨A.a11 * B.a11 + A.a12 * B.a21 + A.a13 * B.a31,
   A.a11 * B.a12 + A.a12 * B.a22 + A.a13 * B.a32,
   A.a11 * B.a13 + A.a12 * B.a23 + A.a13 * B.a33,
   A.a21 * B.a11 + A.a22 * B.a21 + A.a23 * B.a31,
   A.a21 * B.a12 + A.a22 * B.a22 + A.a23 * B.a32,
   A.a21 * B.a13 + A.a22 * B.a23 + A.a23 * B.a33,
   A.a31 * B.a11 + A.a32 * B.a21 + A.a33 * B.a31,
   A.a31 * B.a12 + A.a32 * B.a22 + A.a33 * B.a32,
   A.a31 * B.a13 + A.a32 * B.a23 + A.a33 * B.a33⟩

private theorem add3_swap3 (a1 a2 a3 b1 b2 b3 : R) :
    ((a1 + a2) + a3) + ((b1 + b2) + b3) = ((a1 + b1) + (a2 + b2)) + (a3 + b3) := by
  rw [add4_swap3 (a1 + a2) a3 (b1 + b2) b3, add4_swap3 a1 a2 b1 b2]

private theorem sum9_swap (a11 a12 a13 a21 a22 a23 a31 a32 a33 : R) :
    (((a11 + a12) + a13) + ((a21 + a22) + a23)) + ((a31 + a32) + a33) =
    (((a11 + a21) + a31) + ((a12 + a22) + a32)) + ((a13 + a23) + a33) := by
  rw [add3_swap3 a11 a12 a13 a21 a22 a23]
  exact add3_swap3 (a11 + a21) (a12 + a22) (a13 + a23) a31 a32 a33

theorem add_comm (A B : Mat3 R) : add A B = add B A := by
  ext <;> simp [add, TCRing.add_comm]

theorem add_assoc (A B C : Mat3 R) : add (add A B) C = add A (add B C) := by
  ext <;> simp [add, TCRing.add_assoc]

theorem zero_add (A : Mat3 R) : add zero A = A := by
  ext <;> simp [add, zero, TCRing.zero_add]

theorem add_zero (A : Mat3 R) : add A zero = A := by
  ext <;> simp [add, zero, TCRing.add_zero]

theorem transpose_id : transpose (id (R := R)) = id := rfl

theorem transpose_zero : transpose (zero (R := R)) = zero := rfl

theorem transpose_add (A B : Mat3 R) : transpose (add A B) = add (transpose A) (transpose B) :=
  rfl

theorem transpose_smul (c : R) (A : Mat3 R) : transpose (smul c A) = smul c (transpose A) := rfl

theorem transpose_mul (A B : Mat3 R) : transpose (mul A B) = mul (transpose B) (transpose A) := by
  ext <;> simp [transpose, mul, TCCommRing.mul_comm]

theorem mul_id (A : Mat3 R) : mul A id = A := by
  ext <;> simp [mul, id, Algebra.mul_zero, TCRing.mul_one, TCRing.add_zero, TCRing.zero_add]

theorem id_mul (A : Mat3 R) : mul id A = A := by
  ext <;> simp [mul, id, Algebra.zero_mul, TCRing.one_mul, TCRing.add_zero, TCRing.zero_add]

theorem mul_zero (A : Mat3 R) : mul A zero = zero := by
  ext <;> simp [mul, zero, Algebra.mul_zero, TCRing.add_zero]

theorem zero_mul (A : Mat3 R) : mul zero A = zero := by
  ext <;> simp [mul, zero, Algebra.zero_mul, TCRing.add_zero]

theorem left_distrib (A B C : Mat3 R) : mul A (add B C) = add (mul A B) (mul A C) := by
  ext <;> simp [mul, add, TCRing.left_distrib, add3_swap3]

theorem right_distrib (A B C : Mat3 R) : mul (add A B) C = add (mul A C) (mul B C) := by
  ext <;> simp [mul, add, TCRing.right_distrib, add3_swap3]

theorem mul_assoc (A B C : Mat3 R) : mul (mul A B) C = mul A (mul B C) := by
  ext <;> (
    simp only [mul, TCRing.left_distrib, TCRing.right_distrib, TCRing.mul_assoc]
    exact sum9_swap _ _ _ _ _ _ _ _ _
  )

theorem smul_zero (c : R) : smul c (zero (R := R)) = zero := by
  ext <;> simp [smul, zero, Algebra.mul_zero]

theorem zero_smul (A : Mat3 R) : smul 0 A = zero := by
  ext <;> simp [smul, zero, Algebra.zero_mul]

theorem one_smul (A : Mat3 R) : smul 1 A = A := by
  ext <;> simp [smul, TCRing.one_mul]

theorem mul_smul (a b : R) (A : Mat3 R) : smul (a * b) A = smul a (smul b A) := by
  ext <;> simp [smul, TCRing.mul_assoc]

theorem smul_add (c : R) (A B : Mat3 R) : smul c (add A B) = add (smul c A) (smul c B) := by
  ext <;> simp [smul, add, TCRing.left_distrib]

theorem add_smul (a b : R) (A : Mat3 R) : smul (a + b) A = add (smul a A) (smul b A) := by
  ext <;> simp [smul, add, TCRing.right_distrib]

theorem smul_mul_left (c : R) (A B : Mat3 R) : mul (smul c A) B = smul c (mul A B) := by
  ext <;> simp [mul, smul, TCRing.left_distrib, TCRing.mul_assoc]

theorem smul_mul_right (c : R) (A B : Mat3 R) : mul A (smul c B) = smul c (mul A B) := by
  ext <;> simp [mul, smul, TCRing.left_distrib, mul_left_comm3]

theorem trace_zero : trace (zero (R := R)) = 0 := by
  simp [trace, zero, TCRing.add_zero]

theorem trace_id : trace (id (R := R)) = 1 + 1 + 1 := rfl

theorem trace_add (A B : Mat3 R) : trace (add A B) = trace A + trace B := by
  simp [trace, add, add3_swap3]

theorem trace_smul (c : R) (A : Mat3 R) : trace (smul c A) = c * trace A := by
  simp [trace, smul, TCRing.left_distrib]

theorem trace_mul_comm (A B : Mat3 R) : trace (mul A B) = trace (mul B A) := by
  simp only [trace, mul]
  rw [TCCommRing.mul_comm A.a11 B.a11, TCCommRing.mul_comm A.a12 B.a21,
      TCCommRing.mul_comm A.a13 B.a31, TCCommRing.mul_comm A.a21 B.a12,
      TCCommRing.mul_comm A.a22 B.a22, TCCommRing.mul_comm A.a23 B.a32,
      TCCommRing.mul_comm A.a31 B.a13, TCCommRing.mul_comm A.a32 B.a23,
      TCCommRing.mul_comm A.a33 B.a33]
  exact sum9_swap _ _ _ _ _ _ _ _ _

theorem det_zero : det (zero (R := R)) = 0 := by
  simp [det, zero, Algebra.zero_mul, neg_zero_eq, TCRing.add_zero]

end RingOps

end Mat3

end LinearAlgebra
end TechCore
