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

end RingOps

section FieldOps

variable {K : Type u} [TCField K]

def inv (A : Mat2 K) : Mat2 K := smul (det A)⁻¹ (adjugate A)

theorem mul_inv_of_det_ne_zero {A : Mat2 K} (hdet : det A ≠ 0) :
    mul A (inv A) = id := by
  have hsmul : mul A (smul (det A)⁻¹ (adjugate A)) = smul (det A)⁻¹ (mul A (adjugate A)) := by
    ext <;> simp only [mul, smul, TCRing.left_distrib, mul_left_comm']
  rw [inv, hsmul, mul_adjugate]
  ext <;> simp [smul, id, ← TCRing.mul_assoc, inv_mul_cancel hdet, TCRing.one_mul, mul_zero]

theorem inv_mul_of_det_ne_zero {A : Mat2 K} (hdet : det A ≠ 0) :
    mul (inv A) A = id := by
  have hsmul : mul (smul (det A)⁻¹ (adjugate A)) A = smul (det A)⁻¹ (mul (adjugate A) A) := by
    ext <;> simp only [mul, smul, TCRing.left_distrib, TCRing.mul_assoc]
  rw [inv, hsmul, adjugate_mul]
  ext <;> simp [smul, id, ← TCRing.mul_assoc, inv_mul_cancel hdet, TCRing.one_mul, mul_zero]

end FieldOps

end Mat2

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

end RingOps

end Mat3

end LinearAlgebra
end TechCore
