/-
  TechCore.Analysis.Nonstandard.Rationals
  Pure Lean 4.36.0 (Init-only, zero imports, zero sorry, zero custom axioms)
  Ordered field of rationals Q (`PureNSA.PreQ`, `PureNSA.Q`) and algebraic helpers.
-/

set_option autoImplicit false

namespace PureNSA

-- ============================================================================
-- Part 1: Ordered Field of Rationals Q
-- ============================================================================

structure PreQ where
  num : Int
  den : Int
  den_pos : 0 < den

namespace PreQ

def equiv (p q : PreQ) : Prop :=
  p.num * q.den = q.num * p.den

private theorem int_mul_right_cancel {a b c : Int} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  have h1 : (a - b) * c = 0 := by
    rw [Int.sub_mul, h, Int.sub_self]
  rcases Int.mul_eq_zero.mp h1 with h2 | h2
  · omega
  · exact absurd h2 hc

private theorem int_le_of_mul_le_mul_right {a b c : Int} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hlt : b < a := by omega
    have := Int.mul_lt_mul_of_pos_right hlt hc
    omega

private theorem int_lt_of_mul_lt_mul_right {a b c : Int} (hc : 0 < c) (h : a * c < b * c) : a < b := by
  by_cases hab : a < b
  · exact hab
  · have hle : b ≤ a := by omega
    have := Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt hc)
    omega

theorem equiv_refl (p : PreQ) : equiv p p := rfl

theorem equiv_symm {p q : PreQ} (h : equiv p q) : equiv q p := h.symm

theorem equiv_trans {p q r : PreQ} (h1 : equiv p q) (h2 : equiv q r) : equiv p r := by
  have hq : q.den ≠ 0 := by have := q.den_pos; omega
  apply int_mul_right_cancel hq
  calc
    p.num * r.den * q.den = (p.num * q.den) * r.den := by grind
    _ = (q.num * p.den) * r.den := by rw [h1]
    _ = (q.num * r.den) * p.den := by grind
    _ = (r.num * q.den) * p.den := by rw [h2]
    _ = r.num * p.den * q.den := by grind

instance instSetoid : Setoid PreQ where
  r := equiv
  iseqv := ⟨equiv_refl, equiv_symm, equiv_trans⟩

def ofInt (z : Int) : PreQ := ⟨z, 1, by omega⟩

def add (p q : PreQ) : PreQ :=
  ⟨p.num * q.den + q.num * p.den, p.den * q.den, Int.mul_pos p.den_pos q.den_pos⟩

def neg (p : PreQ) : PreQ :=
  ⟨-p.num, p.den, p.den_pos⟩

def mul (p q : PreQ) : PreQ :=
  ⟨p.num * q.num, p.den * q.den, Int.mul_pos p.den_pos q.den_pos⟩

def inv (p : PreQ) : PreQ :=
  if h1 : 0 < p.num then
    ⟨p.den, p.num, h1⟩
  else if h2 : p.num < 0 then
    ⟨-p.den, -p.num, by omega⟩
  else
    ⟨0, 1, by omega⟩

def le (p q : PreQ) : Prop :=
  p.num * q.den ≤ q.num * p.den

def lt (p q : PreQ) : Prop :=
  p.num * q.den < q.num * p.den

theorem add_resp {p₁ p₂ q₁ q₂ : PreQ} (hp : equiv p₁ p₂) (hq : equiv q₁ q₂) :
    equiv (add p₁ q₁) (add p₂ q₂) := by
  simp only [equiv, add] at *
  calc
    (p₁.num * q₁.den + q₁.num * p₁.den) * (p₂.den * q₂.den)
      = (p₁.num * p₂.den) * (q₁.den * q₂.den) + (q₁.num * q₂.den) * (p₁.den * p₂.den) := by grind
    _ = (p₂.num * p₁.den) * (q₁.den * q₂.den) + (q₂.num * q₁.den) * (p₁.den * p₂.den) := by rw [hp, hq]
    _ = (p₂.num * q₂.den + q₂.num * p₂.den) * (p₁.den * q₁.den) := by grind

theorem neg_resp {p₁ p₂ : PreQ} (hp : equiv p₁ p₂) : equiv (neg p₁) (neg p₂) := by
  simp only [equiv, neg] at *
  grind

theorem mul_resp {p₁ p₂ q₁ q₂ : PreQ} (hp : equiv p₁ p₂) (hq : equiv q₁ q₂) :
    equiv (mul p₁ q₁) (mul p₂ q₂) := by
  simp only [equiv, mul] at *
  calc
    p₁.num * q₁.num * (p₂.den * q₂.den)
      = (p₁.num * p₂.den) * (q₁.num * q₂.den) := by grind
    _ = (p₂.num * p₁.den) * (q₂.num * q₁.den) := by rw [hp, hq]
    _ = p₂.num * q₂.num * (p₁.den * q₁.den) := by grind

theorem inv_resp {p₁ p₂ : PreQ} (hp : equiv p₁ p₂) : equiv (inv p₁) (inv p₂) := by
  have hd1 := p₁.den_pos
  have hd2 := p₂.den_pos
  simp only [equiv] at hp
  unfold inv
  split
  · next h1 =>
    have h2 : 0 < p₂.num := by
      have hpos : 0 * p₁.den < p₂.num * p₁.den := by
        rw [Int.zero_mul, ← hp]; exact Int.mul_pos h1 hd2
      exact int_lt_of_mul_lt_mul_right hd1 hpos
    simp only [h2, ↓reduceDIte, equiv]
    grind
  · next h1 =>
    split
    · next h2 =>
      have h3 : ¬ (0 < p₂.num) := by
        intro hpos
        have : 0 < p₂.num * p₁.den := Int.mul_pos hpos hd1
        have : p₁.num * p₂.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
        omega
      have h4 : p₂.num < 0 := by
        have hneg : p₂.num * p₁.den < 0 * p₁.den := by
          rw [Int.zero_mul, ← hp]; exact Int.mul_neg_of_neg_of_pos h2 hd2
        exact int_lt_of_mul_lt_mul_right hd1 hneg
      simp only [h3, ↓reduceDIte, h4, equiv]
      grind
    · next h2 =>
      have hz1 : p₁.num = 0 := by omega
      have hz2 : p₂.num = 0 := by
        rw [hz1, Int.zero_mul] at hp
        rcases Int.mul_eq_zero.mp hp.symm with h | h
        · exact h
        · omega
      have h3 : ¬ (0 < p₂.num) := by omega
      have h4 : ¬ (p₂.num < 0) := by omega
      simp only [h3, ↓reduceDIte, h4, equiv]

private theorem le_resp_aux {p₁ p₂ q₁ q₂ : PreQ} (hp : equiv p₁ p₂) (hq : equiv q₁ q₂)
    (hle : le p₁ q₁) : le p₂ q₂ := by
  simp only [equiv, le] at *
  have hmul : 0 < p₁.den * q₁.den := Int.mul_pos p₁.den_pos q₁.den_pos
  have h1 : (p₁.num * q₁.den) * (p₂.den * q₂.den) ≤ (q₁.num * p₁.den) * (p₂.den * q₂.den) :=
    Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt (Int.mul_pos p₂.den_pos q₂.den_pos))
  have h2 : (p₂.num * q₂.den) * (p₁.den * q₁.den) ≤ (q₂.num * p₂.den) * (p₁.den * q₁.den) := by
    calc
      (p₂.num * q₂.den) * (p₁.den * q₁.den)
        = (p₂.num * p₁.den) * (q₁.den * q₂.den) := by grind
      _ = (p₁.num * p₂.den) * (q₁.den * q₂.den) := by rw [← hp]
      _ = (p₁.num * q₁.den) * (p₂.den * q₂.den) := by grind
      _ ≤ (q₁.num * p₁.den) * (p₂.den * q₂.den) := h1
      _ = (q₁.num * q₂.den) * (p₁.den * p₂.den) := by grind
      _ = (q₂.num * q₁.den) * (p₁.den * p₂.den) := by rw [hq]
      _ = (q₂.num * p₂.den) * (p₁.den * q₁.den) := by grind
  exact int_le_of_mul_le_mul_right hmul h2

theorem le_resp {p₁ p₂ q₁ q₂ : PreQ} (hp : equiv p₁ p₂) (hq : equiv q₁ q₂) :
    le p₁ q₁ = le p₂ q₂ :=
  propext ⟨le_resp_aux hp hq, le_resp_aux (equiv_symm hp) (equiv_symm hq)⟩

private theorem lt_resp_aux {p₁ p₂ q₁ q₂ : PreQ} (hp : equiv p₁ p₂) (hq : equiv q₁ q₂)
    (hlt : lt p₁ q₁) : lt p₂ q₂ := by
  simp only [equiv, lt] at *
  have hmul : 0 < p₁.den * q₁.den := Int.mul_pos p₁.den_pos q₁.den_pos
  have h1 : (p₁.num * q₁.den) * (p₂.den * q₂.den) < (q₁.num * p₁.den) * (p₂.den * q₂.den) :=
    Int.mul_lt_mul_of_pos_right hlt (Int.mul_pos p₂.den_pos q₂.den_pos)
  have h2 : (p₂.num * q₂.den) * (p₁.den * q₁.den) < (q₂.num * p₂.den) * (p₁.den * q₁.den) := by
    calc
      (p₂.num * q₂.den) * (p₁.den * q₁.den)
        = (p₂.num * p₁.den) * (q₁.den * q₂.den) := by grind
      _ = (p₁.num * p₂.den) * (q₁.den * q₂.den) := by rw [← hp]
      _ = (p₁.num * q₁.den) * (p₂.den * q₂.den) := by grind
      _ < (q₁.num * p₁.den) * (p₂.den * q₂.den) := h1
      _ = (q₁.num * q₂.den) * (p₁.den * p₂.den) := by grind
      _ = (q₂.num * q₁.den) * (p₁.den * p₂.den) := by rw [hq]
      _ = (q₂.num * p₂.den) * (p₁.den * q₁.den) := by grind
  exact int_lt_of_mul_lt_mul_right hmul h2

theorem lt_resp {p₁ p₂ q₁ q₂ : PreQ} (hp : equiv p₁ p₂) (hq : equiv q₁ q₂) :
    lt p₁ q₁ = lt p₂ q₂ :=
  propext ⟨lt_resp_aux hp hq, lt_resp_aux (equiv_symm hp) (equiv_symm hq)⟩

end PreQ

def Q : Type := Quotient PreQ.instSetoid

namespace Q

private theorem sound {p q : PreQ} (h : PreQ.equiv p q) :
    (Quotient.mk' p : Q) = Quotient.mk' q :=
  Quotient.sound h

private theorem exact {p q : PreQ} (h : (Quotient.mk' p : Q) = Quotient.mk' q) :
    PreQ.equiv p q :=
  Quotient.exact h

def ofInt (z : Int) : Q := Quotient.mk' (PreQ.ofInt z)
def ofNat (n : Nat) : Q := ofInt n

instance (n : Nat) : OfNat Q n := ⟨ofNat n⟩

def add : Q → Q → Q :=
  Quotient.lift₂ (fun p q => Quotient.mk' (PreQ.add p q)) (fun _ _ _ _ hp hq => sound (PreQ.add_resp hp hq))

def neg : Q → Q :=
  Quotient.lift (fun p => Quotient.mk' (PreQ.neg p)) (fun _ _ hp => sound (PreQ.neg_resp hp))

def sub (a b : Q) : Q := add a (neg b)

def mul : Q → Q → Q :=
  Quotient.lift₂ (fun p q => Quotient.mk' (PreQ.mul p q)) (fun _ _ _ _ hp hq => sound (PreQ.mul_resp hp hq))

def inv : Q → Q :=
  Quotient.lift (fun p => Quotient.mk' (PreQ.inv p)) (fun _ _ hp => sound (PreQ.inv_resp hp))

def div (a b : Q) : Q := mul a (inv b)

instance : Add Q := ⟨add⟩
instance : Neg Q := ⟨neg⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩
instance : Div Q := ⟨div⟩

def le : Q → Q → Prop :=
  Quotient.lift₂ PreQ.le (fun _ _ _ _ hp hq => PreQ.le_resp hp hq)

def lt : Q → Q → Prop :=
  Quotient.lift₂ PreQ.lt (fun _ _ _ _ hp hq => PreQ.lt_resp hp hq)

instance : LE Q := ⟨le⟩
instance : LT Q := ⟨lt⟩

-- Ring axioms
theorem add_assoc (a b c : Q) : a + b + c = a + (b + c) := by
  induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
  apply sound; simp only [PreQ.equiv, PreQ.add]; grind

theorem add_comm (a b : Q) : a + b = b + a := by
  induction a using Quotient.ind; induction b using Quotient.ind
  apply sound; simp only [PreQ.equiv, PreQ.add]; grind

theorem zero_add (a : Q) : 0 + a = a := by
  induction a using Quotient.ind
  apply sound; simp only [PreQ.equiv, PreQ.add, PreQ.ofInt]; grind

theorem add_zero (a : Q) : a + 0 = a := by
  rw [add_comm, zero_add]

theorem add_neg_cancel (a : Q) : a + -a = 0 := by
  induction a using Quotient.ind
  apply sound; simp only [PreQ.equiv, PreQ.add, PreQ.neg, PreQ.ofInt]; grind

theorem neg_add_cancel (a : Q) : -a + a = 0 := by
  rw [add_comm, add_neg_cancel]

theorem sub_eq_add_neg (a b : Q) : a - b = a + -b := rfl

theorem sub_self (a : Q) : a - a = 0 := add_neg_cancel a

theorem mul_assoc (a b c : Q) : a * b * c = a * (b * c) := by
  induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
  apply sound; simp only [PreQ.equiv, PreQ.mul]; grind

theorem mul_comm (a b : Q) : a * b = b * a := by
  induction a using Quotient.ind; induction b using Quotient.ind
  apply sound; simp only [PreQ.equiv, PreQ.mul]; grind

theorem one_mul (a : Q) : 1 * a = a := by
  induction a using Quotient.ind
  apply sound; simp only [PreQ.equiv, PreQ.mul, PreQ.ofInt]; grind

theorem mul_one (a : Q) : a * 1 = a := by
  rw [mul_comm, one_mul]

theorem left_distrib (a b c : Q) : a * (b + c) = a * b + a * c := by
  induction a using Quotient.ind; induction b using Quotient.ind; induction c using Quotient.ind
  apply sound; simp only [PreQ.equiv, PreQ.add, PreQ.mul]; grind

theorem right_distrib (a b c : Q) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem zero_mul (a : Q) : 0 * a = 0 := by
  induction a using Quotient.ind
  apply sound; simp only [PreQ.equiv, PreQ.mul, PreQ.ofInt]; grind

theorem mul_zero (a : Q) : a * 0 = 0 := by
  rw [mul_comm, zero_mul]

theorem neg_neg (a : Q) : -(-a) = a := by
  induction a using Quotient.ind
  apply sound; simp only [PreQ.equiv, PreQ.neg]; grind

theorem neg_add (a b : Q) : -(a + b) = -a + -b := by
  induction a using Quotient.ind; induction b using Quotient.ind
  apply sound; simp only [PreQ.equiv, PreQ.add, PreQ.neg]; grind

theorem neg_sub (a b : Q) : -(a - b) = b - a := by
  rw [sub_eq_add_neg, neg_add, neg_neg, add_comm, ← sub_eq_add_neg]

theorem neg_mul (a b : Q) : -a * b = -(a * b) := by
  induction a using Quotient.ind; induction b using Quotient.ind
  apply sound; simp only [PreQ.equiv, PreQ.mul, PreQ.neg]; grind

theorem mul_neg (a b : Q) : a * -b = -(a * b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem neg_zero : -(0 : Q) = 0 := by
  apply sound; simp only [PreQ.equiv, PreQ.neg, PreQ.ofInt]; omega

theorem zero_ne_one : (0 : Q) ≠ 1 := by
  intro h
  have := exact h
  simp only [PreQ.equiv, PreQ.ofInt] at this
  omega

theorem mul_inv_cancel {a : Q} (ha : a ≠ 0) : a * inv a = 1 := by
  induction a using Quotient.ind with
  | _ p =>
    have hnz : p.num ≠ 0 := by
      intro hz
      apply ha
      apply sound
      simp only [PreQ.equiv, PreQ.ofInt, hz]
      omega
    apply sound
    simp only [PreQ.equiv, PreQ.mul, PreQ.inv, PreQ.ofInt]
    split
    · grind
    · next h1 =>
      split
      · grind
      · next h2 => omega

theorem inv_mul_cancel {a : Q} (ha : a ≠ 0) : inv a * a = 1 := by
  rw [mul_comm, mul_inv_cancel ha]

-- Order axioms
theorem le_refl (a : Q) : a ≤ a := by
  induction a using Quotient.ind
  exact Int.le_refl _

theorem le_trans {a b c : Q} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  induction a using Quotient.ind with | _ p =>
  induction b using Quotient.ind with | _ q =>
  induction c using Quotient.ind with | _ r =>
  change p.num * q.den ≤ q.num * p.den at h1
  change q.num * r.den ≤ r.num * q.den at h2
  change p.num * r.den ≤ r.num * p.den
  have h3 : p.num * q.den * r.den ≤ q.num * p.den * r.den :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt r.den_pos)
  have h4 : q.num * r.den * p.den ≤ r.num * q.den * p.den :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt p.den_pos)
  have h5 : (p.num * r.den) * q.den ≤ (r.num * p.den) * q.den := by
    calc
      (p.num * r.den) * q.den = p.num * q.den * r.den := by grind
      _ ≤ q.num * p.den * r.den := h3
      _ = q.num * r.den * p.den := by grind
      _ ≤ r.num * q.den * p.den := h4
      _ = (r.num * p.den) * q.den := by grind
  exact PreQ.int_le_of_mul_le_mul_right q.den_pos h5

theorem le_antisymm {a b : Q} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  induction a using Quotient.ind with | _ p =>
  induction b using Quotient.ind with | _ q =>
  apply sound
  change p.num * q.den ≤ q.num * p.den at h1
  change q.num * p.den ≤ p.num * q.den at h2
  change p.num * q.den = q.num * p.den
  omega

theorem le_total (a b : Q) : a ≤ b ∨ b ≤ a := by
  induction a using Quotient.ind with | _ p =>
  induction b using Quotient.ind with | _ q =>
  change p.num * q.den ≤ q.num * p.den ∨ q.num * p.den ≤ p.num * q.den
  omega

theorem lt_iff_le_not_le {a b : Q} : a < b ↔ a ≤ b ∧ ¬ b ≤ a := by
  induction a using Quotient.ind with | _ p =>
  induction b using Quotient.ind with | _ q =>
  change p.num * q.den < q.num * p.den ↔ p.num * q.den ≤ q.num * p.den ∧ ¬ q.num * p.den ≤ p.num * q.den
  omega

theorem not_le {a b : Q} : ¬ a ≤ b ↔ b < a := by
  induction a using Quotient.ind with | _ p =>
  induction b using Quotient.ind with | _ q =>
  change ¬ (p.num * q.den ≤ q.num * p.den) ↔ q.num * p.den < p.num * q.den
  omega

theorem not_lt {a b : Q} : ¬ a < b ↔ b ≤ a := by
  induction a using Quotient.ind with | _ p =>
  induction b using Quotient.ind with | _ q =>
  change ¬ (p.num * q.den < q.num * p.den) ↔ q.num * p.den ≤ p.num * q.den
  omega

theorem le_of_lt {a b : Q} (h : a < b) : a ≤ b := (lt_iff_le_not_le.mp h).1

theorem lt_irrefl (a : Q) : ¬ a < a := fun h => (lt_iff_le_not_le.mp h).2 (le_refl a)

theorem lt_of_lt_of_le {a b c : Q} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [lt_iff_le_not_le] at h1 ⊢
  exact ⟨le_trans h1.1 h2, fun hca => h1.2 (le_trans h2 hca)⟩

theorem lt_of_le_of_lt {a b c : Q} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [lt_iff_le_not_le] at h2 ⊢
  exact ⟨le_trans h1 h2.1, fun hca => h2.2 (le_trans hca h1)⟩

theorem lt_trans {a b c : Q} (h1 : a < b) (h2 : b < c) : a < c :=
  lt_of_lt_of_le h1 (le_of_lt h2)

theorem add_le_add_right {a b : Q} (h : a ≤ b) (c : Q) : a + c ≤ b + c := by
  induction a using Quotient.ind with | _ p =>
  induction b using Quotient.ind with | _ q =>
  induction c using Quotient.ind with | _ r =>
  change p.num * q.den ≤ q.num * p.den at h
  change (p.num * r.den + r.num * p.den) * (q.den * r.den) ≤
         (q.num * r.den + r.num * q.den) * (p.den * r.den)
  have h1 : (p.num * q.den) * (r.den * r.den) ≤ (q.num * p.den) * (r.den * r.den) :=
    Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (Int.mul_pos r.den_pos r.den_pos))
  grind

theorem add_le_add_left {a b : Q} (h : a ≤ b) (c : Q) : c + a ≤ c + b := by
  rw [add_comm c a, add_comm c b]; exact add_le_add_right h c

theorem add_lt_add_right {a b : Q} (h : a < b) (c : Q) : a + c < b + c := by
  rw [lt_iff_le_not_le] at h ⊢
  refine ⟨add_le_add_right h.1 c, fun hba => h.2 ?_⟩
  have := add_le_add_right hba (-c)
  rwa [add_assoc, add_neg_cancel, add_zero, add_assoc, add_neg_cancel, add_zero] at this

theorem add_lt_add_left {a b : Q} (h : a < b) (c : Q) : c + a < c + b := by
  rw [add_comm c a, add_comm c b]; exact add_lt_add_right h c

theorem add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem add_lt_add {a b c d : Q} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  lt_trans (add_lt_add_right h1 c) (add_lt_add_left h2 b)

theorem sub_pos {a b : Q} : 0 < b - a ↔ a < b := by
  constructor
  · intro h
    have := add_lt_add_right h a
    rwa [zero_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at this
  · intro h
    have := add_lt_add_right h (-a)
    rwa [add_neg_cancel, ← sub_eq_add_neg] at this

theorem sub_nonneg {a b : Q} : 0 ≤ b - a ↔ a ≤ b := by
  constructor
  · intro h
    have := add_le_add_right h a
    rwa [zero_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at this
  · intro h
    have := add_le_add_right h (-a)
    rwa [add_neg_cancel, ← sub_eq_add_neg] at this

theorem neg_le_neg {a b : Q} (h : a ≤ b) : -b ≤ -a := by
  have := add_le_add_left (add_le_add_right h (-b)) (-a)
  rwa [add_neg_cancel, add_zero, ← add_assoc, neg_add_cancel, zero_add] at this

theorem neg_lt_neg {a b : Q} (h : a < b) : -b < -a := by
  have := add_lt_add_left (add_lt_add_right h (-b)) (-a)
  rwa [add_neg_cancel, add_zero, ← add_assoc, neg_add_cancel, zero_add] at this

theorem mul_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  induction a using Quotient.ind with | _ p =>
  induction b using Quotient.ind with | _ q =>
  change 0 * p.den < p.num * 1 at ha
  change 0 * q.den < q.num * 1 at hb
  change 0 * (p.den * q.den) < (p.num * q.num) * 1
  have hp : 0 < p.num := by omega
  have hq : 0 < q.num := by omega
  have := Int.mul_pos hp hq
  omega

theorem mul_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  induction a using Quotient.ind with | _ p =>
  induction b using Quotient.ind with | _ q =>
  change 0 * p.den ≤ p.num * 1 at ha
  change 0 * q.den ≤ q.num * 1 at hb
  change 0 * (p.den * q.den) ≤ (p.num * q.num) * 1
  have hp : 0 ≤ p.num := by omega
  have hq : 0 ≤ q.num := by omega
  have := Int.mul_nonneg hp hq
  omega

theorem mul_lt_mul_of_pos_left {a b c : Q} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  rw [← sub_pos] at h ⊢
  have heq : c * b - c * a = c * (b - a) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, left_distrib, mul_neg]
  rw [heq]
  exact mul_pos hc h

theorem mul_lt_mul_of_pos_right {a b c : Q} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_lt_mul_of_pos_left h hc

theorem mul_le_mul_of_nonneg_left {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  rw [← sub_nonneg] at h ⊢
  have heq : c * b - c * a = c * (b - a) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, left_distrib, mul_neg]
  rw [heq]
  exact mul_nonneg hc h

theorem mul_le_mul_of_nonneg_right {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_le_mul_of_nonneg_left h hc

theorem zero_lt_one : (0 : Q) < 1 := by
  change (0 : Int) * 1 < 1 * 1; omega

theorem inv_pos {a : Q} (ha : 0 < a) : 0 < inv a := by
  by_cases hpos : 0 < inv a
  · exact hpos
  · have hle : inv a ≤ 0 := not_lt.mp hpos
    have hne : a ≠ 0 := fun h => lt_irrefl 0 (h ▸ ha)
    have h1 : a * inv a ≤ a * 0 := mul_le_mul_of_nonneg_left hle (le_of_lt ha)
    rw [mul_inv_cancel hne, mul_zero] at h1
    exact absurd (lt_of_lt_of_le zero_lt_one h1) (lt_irrefl 0)

-- Absolute value
noncomputable def qabs (a : Q) : Q :=
  @ite Q (0 ≤ a) (Classical.propDecidable _) a (-a)

theorem qabs_of_nonneg {a : Q} (h : 0 ≤ a) : qabs a = a := by
  unfold qabs; simp [h]

theorem qabs_of_neg {a : Q} (h : a < 0) : qabs a = -a := by
  have hnl : ¬ 0 ≤ a := not_le.mpr h
  unfold qabs; simp [hnl]

theorem qabs_nonneg (a : Q) : 0 ≤ qabs a := by
  by_cases h : 0 ≤ a
  · rw [qabs_of_nonneg h]; exact h
  · rw [qabs_of_neg (not_le.mp h)]
    have := neg_le_neg (le_of_lt (not_le.mp h))
    rwa [neg_zero] at this

theorem qabs_neg (a : Q) : qabs (-a) = qabs a := by
  by_cases h : 0 ≤ a
  · by_cases hz : a = 0
    · rw [hz, neg_zero]
    · have hpos : 0 < a := lt_iff_le_not_le.mpr ⟨h, fun h2 => hz (le_antisymm h2 h)⟩
      have hneg : -a < 0 := by have := neg_lt_neg hpos; rwa [neg_zero] at this
      rw [qabs_of_nonneg h, qabs_of_neg hneg, neg_neg]
  · have hneg : a < 0 := not_le.mp h
    have hpos : 0 ≤ -a := by have := neg_le_neg (le_of_lt hneg); rwa [neg_zero] at this
    rw [qabs_of_neg hneg, qabs_of_nonneg hpos]

theorem le_qabs_self (a : Q) : a ≤ qabs a := by
  by_cases h : 0 ≤ a
  · rw [qabs_of_nonneg h]; exact le_refl a
  · have hneg : a < 0 := not_le.mp h
    rw [qabs_of_neg hneg]
    exact le_trans (le_of_lt hneg) (by have := neg_le_neg (le_of_lt hneg); rwa [neg_zero] at this)

theorem neg_le_qabs_self (a : Q) : -a ≤ qabs a := by
  rw [← qabs_neg]; exact le_qabs_self (-a)

theorem qabs_le {a b : Q} : qabs a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  constructor
  · intro h
    refine ⟨?_, le_trans (le_qabs_self a) h⟩
    have := neg_le_neg (le_trans (neg_le_qabs_self a) h)
    rwa [neg_neg] at this
  · rintro ⟨h1, h2⟩
    by_cases h : 0 ≤ a
    · rw [qabs_of_nonneg h]; exact h2
    · rw [qabs_of_neg (not_le.mp h)]
      have := neg_le_neg h1; rwa [neg_neg] at this

theorem qabs_lt {a b : Q} : qabs a < b ↔ -b < a ∧ a < b := by
  constructor
  · intro h
    refine ⟨?_, lt_of_le_of_lt (le_qabs_self a) h⟩
    have := neg_lt_neg (lt_of_le_of_lt (neg_le_qabs_self a) h)
    rwa [neg_neg] at this
  · rintro ⟨h1, h2⟩
    by_cases h : 0 ≤ a
    · rw [qabs_of_nonneg h]; exact h2
    · rw [qabs_of_neg (not_le.mp h)]
      have := neg_lt_neg h1; rwa [neg_neg] at this

theorem qabs_add_le (a b : Q) : qabs (a + b) ≤ qabs a + qabs b := by
  rw [qabs_le]
  constructor
  · rw [neg_add]
    have h1 : -qabs a ≤ a := by have := neg_le_neg (neg_le_qabs_self a); rwa [neg_neg] at this
    have h2 : -qabs b ≤ b := by have := neg_le_neg (neg_le_qabs_self b); rwa [neg_neg] at this
    exact add_le_add h1 h2
  · exact add_le_add (le_qabs_self a) (le_qabs_self b)

theorem qabs_mul (a b : Q) : qabs (a * b) = qabs a * qabs b := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · rw [qabs_of_nonneg ha, qabs_of_nonneg hb, qabs_of_nonneg (mul_nonneg ha hb)]
  · have hb' : b < 0 := not_le.mp hb
    have hnb : 0 ≤ -b := by have := neg_le_neg (le_of_lt hb'); rwa [neg_zero] at this
    have hmul : 0 ≤ -(a * b) := by rw [← mul_neg]; exact mul_nonneg ha hnb
    rw [qabs_of_nonneg ha, qabs_of_neg hb', ← qabs_neg (a * b), qabs_of_nonneg hmul, mul_neg]
  · have ha' : a < 0 := not_le.mp ha
    have hna : 0 ≤ -a := by have := neg_le_neg (le_of_lt ha'); rwa [neg_zero] at this
    have hmul : 0 ≤ -(a * b) := by rw [← neg_mul]; exact mul_nonneg hna hb
    rw [qabs_of_neg ha', qabs_of_nonneg hb, ← qabs_neg (a * b), qabs_of_nonneg hmul, neg_mul]
  · have ha' : a < 0 := not_le.mp ha
    have hb' : b < 0 := not_le.mp hb
    have hna : 0 ≤ -a := by have := neg_le_neg (le_of_lt ha'); rwa [neg_zero] at this
    have hnb : 0 ≤ -b := by have := neg_le_neg (le_of_lt hb'); rwa [neg_zero] at this
    have heq : a * b = (-a) * (-b) := by rw [neg_mul, mul_neg, neg_neg]
    rw [qabs_of_neg ha', qabs_of_neg hb', heq, qabs_of_nonneg (mul_nonneg hna hnb)]

theorem qabs_sub_comm (a b : Q) : qabs (a - b) = qabs (b - a) := by
  rw [← neg_sub, qabs_neg]

-- Half & Archimedean property on Q
def half : Q := inv (ofNat 2)

theorem half_pos : 0 < half := by
  apply inv_pos
  change (0 : Int) * 1 < 2 * 1; omega

theorem half_add_half : half + half = 1 := by
  have h2ne : (ofNat 2 : Q) ≠ 0 := by
    intro h; have := exact h; simp only [PreQ.equiv, PreQ.ofInt] at this; omega
  have h11 : (1 : Q) + 1 = ofNat 2 := by
    apply sound; simp only [PreQ.equiv, PreQ.add, PreQ.ofInt]; omega
  calc
    half + half = 1 * half + 1 * half := by rw [one_mul]
    _ = (1 + 1) * half := by rw [right_distrib]
    _ = ofNat 2 * inv (ofNat 2) := by rw [h11]; rfl
    _ = 1 := mul_inv_cancel h2ne

theorem ofNat_lt_ofNat {m n : Nat} (h : m < n) : ofNat m < ofNat n := by
  change (m : Int) * 1 < (n : Int) * 1; omega

theorem ofNat_le_ofNat {m n : Nat} (h : m ≤ n) : ofNat m ≤ ofNat n := by
  change (m : Int) * 1 ≤ (n : Int) * 1; omega

theorem ofNat_add (m n : Nat) : ofNat (m + n) = ofNat m + ofNat n := by
  apply sound; simp only [PreQ.equiv, PreQ.add, PreQ.ofInt]; omega

theorem ofNat_mul (m n : Nat) : ofNat (m * n) = ofNat m * ofNat n := by
  apply sound; simp only [PreQ.equiv, PreQ.mul, PreQ.ofInt]; grind

theorem archimedean (q : Q) : ∃ n : Nat, q < ofNat n := by
  induction q using Quotient.ind with
  | _ p =>
    refine ⟨p.num.natAbs + 1, ?_⟩
    change p.num * 1 < ((p.num.natAbs + 1 : Nat) : Int) * p.den
    have hd := p.den_pos
    have h1 : p.num < ((p.num.natAbs + 1 : Nat) : Int) := by omega
    have h2 : ((p.num.natAbs + 1 : Nat) : Int) * 1 ≤ ((p.num.natAbs + 1 : Nat) : Int) * p.den :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega

theorem archimedean_inv {ε : Q} (hε : 0 < ε) : ∃ n : Nat, inv (ofNat (n + 1)) < ε := by
  obtain ⟨n, hn⟩ := archimedean (inv ε)
  refine ⟨n, ?_⟩
  have h1 : inv ε < ofNat (n + 1) := lt_trans hn (ofNat_lt_ofNat (by omega))
  have hpos : 0 < ofNat (n + 1) := by change (0 : Int) * 1 < ((n + 1 : Nat) : Int) * 1; omega
  have hinv_pos : 0 < inv (ofNat (n + 1)) := inv_pos hpos
  have h2 := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h1 hinv_pos) hε
  have hne1 : ofNat (n + 1) ≠ 0 := fun h => lt_irrefl 0 (h ▸ hpos)
  have hne2 : ε ≠ 0 := fun h => lt_irrefl 0 (h ▸ hε)
  rw [mul_assoc, inv_mul_cancel hne2, mul_one, inv_mul_cancel hne1, one_mul] at h2
  exact h2


instance : Trans (· ≤ · : Q → Q → Prop) (· ≤ ·) (· ≤ ·) := ⟨le_trans⟩
instance : Trans (· ≤ · : Q → Q → Prop) (· < ·) (· < ·) := ⟨lt_of_le_of_lt⟩
instance : Trans (· < · : Q → Q → Prop) (· ≤ ·) (· < ·) := ⟨lt_of_lt_of_le⟩
instance : Trans (· < · : Q → Q → Prop) (· < ·) (· < ·) := ⟨lt_trans⟩

theorem qabs_zero : qabs 0 = 0 := qabs_of_nonneg (le_refl 0)

theorem qabs_sub_le (a b c : Q) : qabs (a - c) ≤ qabs (a - b) + qabs (b - c) := by
  have h : a - c = (a - b) + (b - c) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-b) b (-c),
        neg_add_cancel, zero_add]
  rw [h]; exact qabs_add_le (a - b) (b - c)

theorem mul_half_add_mul_half (a : Q) : a * half + a * half = a := by
  rw [← left_distrib, half_add_half, mul_one]

theorem inv_le_inv_of_le {a b : Q} (ha : 0 < a) (hab : a ≤ b) : inv b ≤ inv a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hna : a ≠ 0 := fun h => lt_irrefl 0 (h ▸ ha)
  have hnb : b ≠ 0 := fun h => lt_irrefl 0 (h ▸ hb)
  have h1 : inv a * a ≤ inv a * b := mul_le_mul_of_nonneg_left hab (le_of_lt (inv_pos ha))
  rw [inv_mul_cancel hna] at h1
  have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (inv_pos hb))
  rw [one_mul, mul_assoc, mul_inv_cancel hnb, mul_one] at h2
  exact h2

theorem inv_mul_eq_mul_inv {a b : Q} (ha : a ≠ 0) (hb : b ≠ 0) :
    inv (a * b) = inv a * inv b := by
  have hab : a * b ≠ 0 := by
    intro h
    have h1 : inv a * (a * b) = inv a * 0 := congrArg (mul (inv a)) h
    rw [← mul_assoc, inv_mul_cancel ha, one_mul, mul_zero] at h1
    exact hb h1
  calc
    inv (a * b) = inv (a * b) * 1 := (mul_one _).symm
    _ = inv (a * b) * ((a * b) * (inv a * inv b)) := by
      have : (a * b) * (inv a * inv b) = 1 := by
        calc
          (a * b) * (inv a * inv b) = (a * inv a) * (b * inv b) := by
            rw [mul_assoc, ← mul_assoc b (inv a) (inv b), mul_comm b (inv a),
                mul_assoc (inv a) b (inv b), ← mul_assoc]
          _ = 1 * 1 := by rw [mul_inv_cancel ha, mul_inv_cancel hb]
          _ = 1 := one_mul 1
      rw [this]
    _ = (inv (a * b) * (a * b)) * (inv a * inv b) := (mul_assoc _ _ _).symm
    _ = 1 * (inv a * inv b) := by rw [inv_mul_cancel hab]
    _ = inv a * inv b := one_mul _

def halfPow : Nat → Q
  | 0 => 1
  | n + 1 => halfPow n * half

theorem halfPow_pos (n : Nat) : 0 < halfPow n := by
  induction n with
  | zero => exact zero_lt_one
  | succ k ih => exact mul_pos ih half_pos

theorem halfPow_mul_two_pow (n : Nat) : halfPow n * ofNat (2 ^ n) = 1 := by
  induction n with
  | zero => exact one_mul 1
  | succ k ih =>
    have h2ne : (ofNat 2 : Q) ≠ 0 := by
      intro h; have := exact h; simp only [PreQ.equiv, PreQ.ofInt] at this; omega
    have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    rw [hpow, ofNat_mul, halfPow]
    calc
      halfPow k * half * (ofNat (2 ^ k) * ofNat 2)
        = (halfPow k * ofNat (2 ^ k)) * (half * ofNat 2) := by
          rw [mul_assoc, ← mul_assoc half (ofNat (2 ^ k)) (ofNat 2),
              mul_comm half (ofNat (2 ^ k)), mul_assoc (ofNat (2 ^ k)) half (ofNat 2), ← mul_assoc]
      _ = 1 * (inv (ofNat 2) * ofNat 2) := by rw [ih]; rfl
      _ = 1 * 1 := by rw [inv_mul_cancel h2ne]
      _ = 1 := one_mul 1

private theorem nat_lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    have : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    omega

theorem halfPow_le_inv_succ (n : Nat) : halfPow n ≤ inv (ofNat (n + 1)) := by
  have hlt : n + 1 ≤ 2 ^ n := nat_lt_two_pow n
  have hpos : 0 < ofNat (n + 1) := by change (0 : Int) * 1 < ((n + 1 : Nat) : Int) * 1; omega
  have hle : ofNat (n + 1) ≤ ofNat (2 ^ n) := ofNat_le_ofNat hlt
  have h1 : inv (ofNat (2 ^ n)) ≤ inv (ofNat (n + 1)) := inv_le_inv_of_le hpos hle
  have h2pos : 0 < ofNat (2 ^ n) := lt_of_lt_of_le hpos hle
  have h2ne : ofNat (2 ^ n) ≠ 0 := fun h => lt_irrefl 0 (h ▸ h2pos)
  have heq : halfPow n = inv (ofNat (2 ^ n)) := by
    calc
      halfPow n = halfPow n * 1 := (mul_one _).symm
      _ = halfPow n * (ofNat (2 ^ n) * inv (ofNat (2 ^ n))) := by rw [mul_inv_cancel h2ne]
      _ = (halfPow n * ofNat (2 ^ n)) * inv (ofNat (2 ^ n)) := (mul_assoc _ _ _).symm
      _ = 1 * inv (ofNat (2 ^ n)) := by rw [halfPow_mul_two_pow]
      _ = inv (ofNat (2 ^ n)) := one_mul _
  rw [heq]; exact h1


theorem add_left_comm (a b c : Q) : a + (b + c) = b + (a + c) := by
  rw [← add_assoc, add_comm a b, add_assoc]

theorem mul_left_comm (a b c : Q) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]

theorem add_neg_cancel_left (a b : Q) : a + (-a + b) = b := by
  rw [← add_assoc, add_neg_cancel, zero_add]

theorem neg_add_cancel_left (a b : Q) : -a + (a + b) = b := by
  rw [← add_assoc, neg_add_cancel, zero_add]

theorem sub_eq_iff_eq_add {a b c : Q} : a - b = c ↔ a = c + b := by
  constructor
  · intro h; rw [← h, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
  · intro h; rw [h, sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]

theorem eq_sub_iff_add_eq {a b c : Q} : a = b - c ↔ a + c = b := by
  rw [eq_comm, sub_eq_iff_eq_add, eq_comm]

def qpow (a : Q) : Nat → Q
  | 0 => 1
  | n + 1 => qpow a n * a

instance : HPow Q Nat Q := ⟨qpow⟩

theorem pow_zero (a : Q) : a ^ 0 = 1 := rfl
theorem pow_succ (a : Q) (n : Nat) : a ^ (n + 1) = a ^ n * a := rfl

instance : Std.Associative (α := Q) (· + ·) := ⟨add_assoc⟩
instance : Std.Commutative (α := Q) (· + ·) := ⟨add_comm⟩
instance : Std.Associative (α := Q) (· * ·) := ⟨mul_assoc⟩
instance : Std.Commutative (α := Q) (· * ·) := ⟨mul_comm⟩


end Q

end PureNSA
