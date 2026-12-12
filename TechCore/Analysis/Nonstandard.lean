/-
  PureNSA_Undergrad.lean — Pure Lean 4.36.0 (Init-only, zero imports, zero sorry, zero custom axioms)
  End-to-end Undergraduate Non-Standard Analysis Library & Manual Tactics:
    Part 1: Ordered field of rationals Q
    Part 2: Cauchy reals R (ordered field, Archimedean property, bisection limits)
    Part 3: Zorn's Lemma & non-principal ultrafilter 𝒰 on Nat (from Classical.choice)
    Part 4: Hyperreal ordered field *ℝ = (Nat → R) / ~_𝒰 & positive infinitesimal ε
    Part 5: Infinitesimal, Finite, x ≈ y, Standard Part Theorem st via rational bisection
    Part 6: Non-standard Analysis Calculus (continuity, derivatives)
    Part 7: Algebraic infrastructure, helpers & manual NSA tactics (nsa_ring, inf_zero, inf_close, st_calc, r_order, nsa_linarith_step)
    Part 8: Real completeness (Supremum R.exists_lub, Monotone Convergence, Nested Intervals)
    Part 9: Hypernaturals *ℕ, NSA sequence limits (NSASeqLim), IVT (nsa_ivt), EVT (nsa_evt)
    Part 10: NSA Differential Calculus (const, id, add, smul, pow, div, comp, Fermat, Rolle, MVT, monotonicity)
    Part 11: NSA Integration (hyperfinite Riemann sums, linearity, uniform continuity, FTC nsa_ftc)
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

end Q
end PureNSA



-- ============================================================================
-- Part 2: Cauchy Reals Ordered Field R
-- ============================================================================

namespace PureNSA

namespace Q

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

end Q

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
end PureNSA

-- ============================================================================
-- Part 3: Zorn's Lemma & Non-Principal Ultrafilter 𝒰 on Nat (Pure Init)
-- ============================================================================

namespace PureNSA

namespace Ultrafilter

def Subset {α : Type} (A B : α → Prop) : Prop := ∀ a, A a → B a
def SSubset {α : Type} (A B : α → Prop) : Prop := Subset A B ∧ A ≠ B

theorem subset_refl {α : Type} (A : α → Prop) : Subset A A := fun _ h => h
theorem subset_trans {α : Type} {A B C : α → Prop} (h1 : Subset A B) (h2 : Subset B C) :
    Subset A C := fun a ha => h2 a (h1 a ha)
theorem subset_antisymm {α : Type} {A B : α → Prop} (h1 : Subset A B) (h2 : Subset B A) :
    A = B := funext fun a => propext ⟨h1 a, h2 a⟩

def IsChain {α : Type} (C : (α → Prop) → Prop) : Prop :=
  ∀ A B, C A → C B → Subset A B ∨ Subset B A

def chainSup {α : Type} (bot : α → Prop) (C : (α → Prop) → Prop) : α → Prop :=
  fun a => bot a ∨ ∃ X, C X ∧ X a

theorem subset_chainSup {α : Type} {bot : α → Prop} {C : (α → Prop) → Prop} {X : α → Prop}
    (hX : C X) : Subset X (chainSup bot C) :=
  fun _ ha => Or.inr ⟨X, hX, ha⟩

theorem bot_subset_chainSup {α : Type} (bot : α → Prop) (C : (α → Prop) → Prop) :
    Subset bot (chainSup bot C) :=
  fun _ ha => Or.inl ha

theorem chainSup_subset {α : Type} {bot : α → Prop} {C : (α → Prop) → Prop} {U : α → Prop}
    (hbot : Subset bot U) (hC : ∀ X, C X → Subset X U) :
    Subset (chainSup bot C) U := by
  rintro a (ha | ⟨X, hX, hXa⟩)
  · exact hbot a ha
  · exact hC X hX a hXa

/-- Zorn's Lemma for a family of predicates with a bottom element and chain suprema (Bourbaki-Witt). -/
theorem zorn_subset {α : Type} (S : (α → Prop) → Prop) (bot : α → Prop)
    (hbot_mem : S bot)
    (hbot_le : ∀ X, S X → Subset bot X)
    (hchain : ∀ C, (∀ X, C X → S X) → IsChain C → S (chainSup bot C)) :
    ∃ M, S M ∧ ∀ X, S X → Subset M X → X = M := by
  apply Classical.byContradiction
  intro hnoMax
  have hstep : ∀ X, S X → ∃ Y, S Y ∧ SSubset X Y := by
    intro X hX
    apply Classical.byContradiction
    intro hno
    apply hnoMax
    refine ⟨X, hX, fun Y hY hXY => ?_⟩
    apply Classical.byContradiction
    intro hne
    exact hno ⟨Y, hY, hXY, fun heq => hne heq.symm⟩
  let f : (α → Prop) → (α → Prop) := fun X =>
    @dite (α → Prop) (S X) (Classical.propDecidable _)
      (fun h => Classical.choose (hstep X h))
      (fun _ => X)
  have hf_mem : ∀ X, S X → S (f X) := fun X hX => by
    dsimp only [f]
    rw [dite_eq_left hX]
    exact (Classical.choose_spec (hstep X hX)).1
  have hf_gt : ∀ X, S X → SSubset X (f X) := fun X hX => by
    dsimp only [f]
    rw [dite_eq_left hX]
    exact (Classical.choose_spec (hstep X hX)).2
  let IsTower (T : (α → Prop) → Prop) : Prop :=
    (∀ X, T X → S X) ∧
    T bot ∧
    (∀ X, T X → T (f X)) ∧
    (∀ C, (∀ X, C X → T X) → IsChain C → T (chainSup bot C))
  -- Smallest tower M
  let M : (α → Prop) → Prop := fun X => ∀ T, IsTower T → T X
  have hM_sub_S : ∀ X, M X → S X := fun X hX =>
    hX S ⟨fun _ h => h, hbot_mem, hf_mem, hchain⟩
  have hM_tower : IsTower M := by
    refine ⟨hM_sub_S, fun T hT => hT.2.1, fun X hX T hT => hT.2.2.1 X (hX T hT), ?_⟩
    intro C hC hch T hT
    exact hT.2.2.2 C (fun X hXC => hC X hXC T hT) hch
  -- Normal elements of M: ∀ Y ∈ M, Y ⊂ X → f Y ⊆ X
  let Normal (X : α → Prop) : Prop :=
    M X ∧ ∀ Y, M Y → SSubset Y X → Subset (f Y) X
  -- Key lemma: if X is Normal, then ∀ Y ∈ M, Y ⊆ X ∨ f X ⊆ Y
  have hnormal_split : ∀ X, Normal X → ∀ Y, M Y → Subset Y X ∨ Subset (f X) Y := by
    intro X hNX Y hMY
    let Cx : (α → Prop) → Prop := fun Z => M Z ∧ (Subset Z X ∨ Subset (f X) Z)
    have hCx_tower : IsTower Cx := by
      refine ⟨fun Z hZ => hM_sub_S Z hZ.1, ⟨hM_tower.2.1, Or.inl (hbot_le X (hM_sub_S X hNX.1))⟩, ?_, ?_⟩
      · intro Z hZ
        refine ⟨hM_tower.2.2.1 Z hZ.1, ?_⟩
        rcases hZ.2 with hZX | hfXZ
        · by_cases heq : Z = X
          · rw [heq]; exact Or.inr (subset_refl (f X))
          · exact Or.inl (hNX.2 Z hZ.1 ⟨hZX, heq⟩)
        · exact Or.inr (subset_trans hfXZ (hf_gt Z (hM_sub_S Z hZ.1)).1)
      · intro D hD hch
        refine ⟨hM_tower.2.2.2 D (fun Z hZD => (hD Z hZD).1) hch, ?_⟩
        by_cases hex : ∃ Z, D Z ∧ Subset (f X) Z
        · obtain ⟨Z, hZD, hfXZ⟩ := hex
          exact Or.inr (subset_trans hfXZ (subset_chainSup hZD))
        · left
          apply chainSup_subset (hbot_le X (hM_sub_S X hNX.1))
          intro Z hZD
          rcases (hD Z hZD).2 with hZX | hfXZ
          · exact hZX
          · exact absurd ⟨Z, hZD, hfXZ⟩ hex
    exact (hMY Cx hCx_tower).2
  -- Show N = {X ∈ M | Normal X} is a tower
  have hN_tower : IsTower Normal := by
    refine ⟨fun X hX => hM_sub_S X hX.1, ?_, ?_, ?_⟩
    · refine ⟨hM_tower.2.1, fun Y hMY hYbot => ?_⟩
      have h1 := hbot_le Y (hM_sub_S Y hMY)
      exact absurd (subset_antisymm hYbot.1 h1) hYbot.2
    · intro X hNX
      refine ⟨hM_tower.2.2.1 X hNX.1, fun Y hMY hYfx => ?_⟩
      rcases hnormal_split X hNX Y hMY with hYX | hfxY
      · by_cases heq : Y = X
        · rw [heq]; exact subset_refl (f X)
        · exact subset_trans (hNX.2 Y hMY ⟨hYX, heq⟩) (hf_gt X (hM_sub_S X hNX.1)).1
      · exact absurd (subset_antisymm hYfx.1 hfxY) hYfx.2
    · intro D hD hch
      let U := chainSup bot D
      have hMU : M U := hM_tower.2.2.2 D (fun X hXD => (hD X hXD).1) hch
      refine ⟨hMU, fun Y hMY hYU => ?_⟩
      have hex : ∃ X, D X ∧ ¬ Subset X Y := by
        apply Classical.byContradiction
        intro hno
        have hUY : Subset U Y :=
          chainSup_subset (hbot_le Y (hM_sub_S Y hMY)) fun X hXD =>
            Classical.byContradiction fun hns => hno ⟨X, hXD, hns⟩
        exact hYU.2 (subset_antisymm hYU.1 hUY)
      obtain ⟨X, hXD, hXY⟩ := hex
      have hNX : Normal X := hD X hXD
      rcases hnormal_split X hNX Y hMY with hYX | hfxY
      · have hne : Y ≠ X := fun heq => hXY (heq ▸ subset_refl Y)
        exact subset_trans (hNX.2 Y hMY ⟨hYX, hne⟩) (subset_chainSup hXD)
      · exact absurd (subset_trans (hf_gt X (hM_sub_S X hNX.1)).1 hfxY) hXY
  -- Therefore every X ∈ M is Normal, so M is a chain!
  have hM_normal : ∀ X, M X → Normal X := fun X hX => hX Normal hN_tower
  have hM_chain : IsChain M := by
    intro X Y hMX hMY
    rcases hnormal_split X (hM_normal X hMX) Y hMY with hYX | hfxY
    · exact Or.inr hYX
    · exact Or.inl (subset_trans (hf_gt X (hM_sub_S X hMX)).1 hfxY)
  -- Take U = chainSup bot M ∈ M; then f U ∈ M, so f U ⊆ U, contradicting U ⊂ f U!
  let U := chainSup bot M
  have hMU : M U := hM_tower.2.2.2 M (fun _ h => h) hM_chain
  have hMfU : M (f U) := hM_tower.2.2.1 U hMU
  have hfU_le_U : Subset (f U) U := subset_chainSup hMfU
  have hU_lt_fU : SSubset U (f U) := hf_gt U (hM_sub_S U hMU)
  exact hU_lt_fU.2 (subset_antisymm hU_lt_fU.1 hfU_le_U)

/-- Proper filter on Nat. -/
def IsFilter (F : (Nat → Prop) → Prop) : Prop :=
  ¬ F (fun _ => False) ∧
  F (fun _ => True) ∧
  (∀ A B, F A → F B → F (fun n => A n ∧ B n)) ∧
  (∀ A B, F A → (∀ n, A n → B n) → F B)

/-- Fréchet (cofinite) filter on Nat. -/
def Frechet (A : Nat → Prop) : Prop :=
  ∃ N : Nat, ∀ n : Nat, N ≤ n → A n

theorem frechet_isFilter : IsFilter Frechet := by
  refine ⟨?_, ⟨0, fun _ _ => trivial⟩, ?_, ?_⟩
  · rintro ⟨N, hN⟩; exact hN N (Nat.le_refl N)
  · rintro A B ⟨N1, h1⟩ ⟨N2, h2⟩
    exact ⟨max N1 N2, fun n hn =>
      ⟨h1 n (Nat.le_trans (Nat.le_max_left _ _) hn),
       h2 n (Nat.le_trans (Nat.le_max_right _ _) hn)⟩⟩
  · rintro A B ⟨N, hN⟩ hAB
    exact ⟨N, fun n hn => hAB n (hN n hn)⟩

theorem exists_nonprincipal_ultrafilter :
    ∃ U : (Nat → Prop) → Prop,
      IsFilter U ∧
      Subset Frechet U ∧
      ∀ A : Nat → Prop, U A ∨ U (fun n => ¬ A n) := by
  let S : ((Nat → Prop) → Prop) → Prop := fun F => IsFilter F ∧ Subset Frechet F
  have hS_bot : S Frechet := ⟨frechet_isFilter, subset_refl Frechet⟩
  have hS_bot_le : ∀ F, S F → Subset Frechet F := fun _ hF => hF.2
  have hS_chain : ∀ C, (∀ F, C F → S F) → IsChain C → S (chainSup Frechet C) := by
    intro C hC hch
    refine ⟨⟨?_, ?_, ?_, ?_⟩, bot_subset_chainSup Frechet C⟩
    · rintro (h | ⟨F, hFC, hF⟩)
      · exact frechet_isFilter.1 h
      · exact (hC F hFC).1.1 hF
    · exact Or.inl frechet_isFilter.2.1
    · rintro A B hA hB
      rcases hA with hAf | ⟨F1, hF1C, hF1A⟩
      · rcases hB with hBf | ⟨F2, hF2C, hF2B⟩
        · exact Or.inl (frechet_isFilter.2.2.1 A B hAf hBf)
        · exact Or.inr ⟨F2, hF2C, (hC F2 hF2C).1.2.2.1 A B ((hC F2 hF2C).2 A hAf) hF2B⟩
      · rcases hB with hBf | ⟨F2, hF2C, hF2B⟩
        · exact Or.inr ⟨F1, hF1C, (hC F1 hF1C).1.2.2.1 A B hF1A ((hC F1 hF1C).2 B hBf)⟩
        · rcases hch F1 F2 hF1C hF2C with h12 | h21
          · exact Or.inr ⟨F2, hF2C, (hC F2 hF2C).1.2.2.1 A B (h12 A hF1A) hF2B⟩
          · exact Or.inr ⟨F1, hF1C, (hC F1 hF1C).1.2.2.1 A B hF1A (h21 B hF2B)⟩
    · rintro A B hA hAB
      rcases hA with hAf | ⟨F, hFC, hFA⟩
      · exact Or.inl (frechet_isFilter.2.2.2 A B hAf hAB)
      · exact Or.inr ⟨F, hFC, (hC F hFC).1.2.2.2 A B hFA hAB⟩
  obtain ⟨U, hSU, hUmax⟩ := zorn_subset S Frechet hS_bot hS_bot_le hS_chain
  refine ⟨U, hSU.1, hSU.2, fun A => ?_⟩
  by_cases hAc : U (fun n => ¬ A n)
  · exact Or.inr hAc
  · left
    let G : (Nat → Prop) → Prop := fun B => ∃ X, U X ∧ ∀ n, X n ∧ A n → B n
    have hSG : S G := by
      refine ⟨⟨?_, ?_, ?_, ?_⟩, fun B hB => ⟨B, hSU.2 B hB, fun _ h => h.1⟩⟩
      · rintro ⟨X, hUX, hX⟩
        apply hAc
        exact hSU.1.2.2.2 X (fun n => ¬ A n) hUX (fun n hXn hAn => hX n ⟨hXn, hAn⟩)
      · exact ⟨fun _ => True, hSU.1.2.1, fun _ _ => trivial⟩
      · rintro B1 B2 ⟨X1, hX1, h1⟩ ⟨X2, hX2, h2⟩
        exact ⟨fun n => X1 n ∧ X2 n, hSU.1.2.2.1 X1 X2 hX1 hX2,
          fun n ⟨⟨hx1, hx2⟩, ha⟩ => ⟨h1 n ⟨hx1, ha⟩, h2 n ⟨hx2, ha⟩⟩⟩
      · rintro B1 B2 ⟨X, hX, h1⟩ h12
        exact ⟨X, hX, fun n h => h12 n (h1 n h)⟩
    have hUG : Subset U G := fun B hB => ⟨B, hB, fun _ h => h.1⟩
    have hGeq : G = U := hUmax G hSG hUG
    rw [← hGeq]
    exact ⟨fun _ => True, hSU.1.2.1, fun _ h => h.2⟩

/-- The fixed non-principal ultrafilter 𝒰 on Nat. -/
noncomputable def U : (Nat → Prop) → Prop :=
  Classical.choose exists_nonprincipal_ultrafilter

theorem U_isFilter : IsFilter U :=
  (Classical.choose_spec exists_nonprincipal_ultrafilter).1

theorem U_empty_not_mem : ¬ U (fun _ => False) := U_isFilter.1
theorem U_univ_mem : U (fun _ => True) := U_isFilter.2.1
theorem U_inter {A B : Nat → Prop} (hA : U A) (hB : U B) : U (fun n => A n ∧ B n) :=
  U_isFilter.2.2.1 A B hA hB
theorem U_upward {A B : Nat → Prop} (hA : U A) (hAB : ∀ n, A n → B n) : U B :=
  U_isFilter.2.2.2 A B hA hAB

theorem U_cofinite {A : Nat → Prop} (h : ∃ N : Nat, ∀ n : Nat, N ≤ n → A n) : U A :=
  (Classical.choose_spec exists_nonprincipal_ultrafilter).2.1 A h

theorem U_ultra (A : Nat → Prop) : U A ∨ U (fun n => ¬ A n) :=
  (Classical.choose_spec exists_nonprincipal_ultrafilter).2.2 A

theorem U_not_mem_iff {A : Nat → Prop} : ¬ U A ↔ U (fun n => ¬ A n) := by
  constructor
  · intro h
    rcases U_ultra A with hA | hAc
    · exact absurd hA h
    · exact hAc
  · intro hAc hA
    exact U_empty_not_mem (U_upward (U_inter hA hAc) (fun _ ⟨ha, hna⟩ => hna ha))

theorem U_not_singleton (k : Nat) : ¬ U (fun n => n = k) := by
  rw [U_not_mem_iff]
  exact U_cofinite ⟨k + 1, fun n hn heq => by omega⟩

end Ultrafilter
end PureNSA

-- ============================================================================
-- Part 4: Hyperreals *ℝ = (Nat → R) / ~_𝒰 & Positive Infinitesimal ε
-- ============================================================================

namespace PureNSA

open Ultrafilter

/-- Ultrafilter equivalence on sequences `Nat → R`. -/
def HypEquiv (f g : Nat → R) : Prop :=
  U (fun n => f n = g n)

theorem hypEquiv_refl (f : Nat → R) : HypEquiv f f :=
  U_upward U_univ_mem (fun _ _ => rfl)

theorem hypEquiv_symm {f g : Nat → R} (h : HypEquiv f g) : HypEquiv g f :=
  U_upward h (fun _ heq => heq.symm)

theorem hypEquiv_trans {f g h : Nat → R} (h1 : HypEquiv f g) (h2 : HypEquiv g h) :
    HypEquiv f h :=
  U_upward (U_inter h1 h2) (fun _ ⟨heq1, heq2⟩ => heq1.trans heq2)

instance instHypSetoid : Setoid (Nat → R) where
  r := HypEquiv
  iseqv := ⟨hypEquiv_refl, hypEquiv_symm, hypEquiv_trans⟩

def Hyperreal : Type := Quotient instHypSetoid

notation "*ℝ" => Hyperreal

namespace Hyperreal

private theorem sound {f g : Nat → R} (h : HypEquiv f g) :
    (Quotient.mk' f : Hyperreal) = Quotient.mk' g :=
  Quotient.sound h

private theorem exact {f g : Nat → R} (h : (Quotient.mk' f : Hyperreal) = Quotient.mk' g) :
    HypEquiv f g :=
  Quotient.exact h

def mk (f : Nat → R) : Hyperreal := Quotient.mk' f

def ofReal (r : R) : Hyperreal := mk (fun _ => r)
def ofQ (q : Q) : Hyperreal := ofReal (R.ofQ q)
def ofNat (n : Nat) : Hyperreal := ofReal (R.ofNat n)

instance (n : Nat) : OfNat Hyperreal n := ⟨ofNat n⟩

def add : Hyperreal → Hyperreal → Hyperreal :=
  Quotient.lift₂ (fun f g => mk (fun n => f n + g n))
    (fun _ _ _ _ hf hg => sound (U_upward (U_inter hf hg) (fun _ ⟨h1, h2⟩ => by dsimp only; rw [h1, h2])))

def neg : Hyperreal → Hyperreal :=
  Quotient.lift (fun f => mk (fun n => -(f n)))
    (fun _ _ hf => sound (U_upward hf (fun _ h => by dsimp only; rw [h])))

def sub (x y : Hyperreal) : Hyperreal := add x (neg y)

def mul : Hyperreal → Hyperreal → Hyperreal :=
  Quotient.lift₂ (fun f g => mk (fun n => f n * g n))
    (fun _ _ _ _ hf hg => sound (U_upward (U_inter hf hg) (fun _ ⟨h1, h2⟩ => by dsimp only; rw [h1, h2])))

noncomputable def inv : Hyperreal → Hyperreal :=
  Quotient.lift (fun f => mk (fun n => R.inv (f n)))
    (fun _ _ hf => sound (U_upward hf (fun _ h => by dsimp only; rw [h])))

noncomputable def div (x y : Hyperreal) : Hyperreal := mul x (inv y)

instance : Add Hyperreal := ⟨add⟩
instance : Neg Hyperreal := ⟨neg⟩
instance : Sub Hyperreal := ⟨sub⟩
instance : Mul Hyperreal := ⟨mul⟩
noncomputable instance : Div Hyperreal := ⟨div⟩

private theorem le_resp_aux {f₁ f₂ g₁ g₂ : Nat → R}
    (hf : HypEquiv f₁ f₂) (hg : HypEquiv g₁ g₂) (hle : U (fun n => f₁ n ≤ g₁ n)) :
    U (fun n => f₂ n ≤ g₂ n) :=
  U_upward (U_inter (U_inter hf hg) hle) (fun _ ⟨⟨h1, h2⟩, h3⟩ => by rwa [← h1, ← h2])

private theorem lt_resp_aux {f₁ f₂ g₁ g₂ : Nat → R}
    (hf : HypEquiv f₁ f₂) (hg : HypEquiv g₁ g₂) (hlt : U (fun n => f₁ n < g₁ n)) :
    U (fun n => f₂ n < g₂ n) :=
  U_upward (U_inter (U_inter hf hg) hlt) (fun _ ⟨⟨h1, h2⟩, h3⟩ => by rwa [← h1, ← h2])

def le : Hyperreal → Hyperreal → Prop :=
  Quotient.lift₂ (fun f g => U (fun n => f n ≤ g n))
    (fun _ _ _ _ hf hg => propext ⟨le_resp_aux hf hg, le_resp_aux (hypEquiv_symm hf) (hypEquiv_symm hg)⟩)

def lt : Hyperreal → Hyperreal → Prop :=
  Quotient.lift₂ (fun f g => U (fun n => f n < g n))
    (fun _ _ _ _ hf hg => propext ⟨lt_resp_aux hf hg, lt_resp_aux (hypEquiv_symm hf) (hypEquiv_symm hg)⟩)

instance : LE Hyperreal := ⟨le⟩
instance : LT Hyperreal := ⟨lt⟩

-- Ring & field axioms for *ℝ
theorem add_assoc (x y z : *ℝ) : x + y + z = x + (y + z) := by
  induction x using Quotient.ind; induction y using Quotient.ind; induction z using Quotient.ind
  exact sound (U_upward U_univ_mem fun _ _ => R.add_assoc _ _ _)

theorem add_comm (x y : *ℝ) : x + y = y + x := by
  induction x using Quotient.ind; induction y using Quotient.ind
  exact sound (U_upward U_univ_mem fun _ _ => R.add_comm _ _)

theorem zero_add (x : *ℝ) : 0 + x = x := by
  induction x using Quotient.ind
  exact sound (U_upward U_univ_mem fun _ _ => R.zero_add _)

theorem add_zero (x : *ℝ) : x + 0 = x := by rw [add_comm, zero_add]

theorem add_neg_cancel (x : *ℝ) : x + -x = 0 := by
  induction x using Quotient.ind
  exact sound (U_upward U_univ_mem fun _ _ => R.add_neg_cancel _)

theorem neg_add_cancel (x : *ℝ) : -x + x = 0 := by rw [add_comm, add_neg_cancel]
theorem sub_eq_add_neg (x y : *ℝ) : x - y = x + -y := rfl
theorem sub_self (x : *ℝ) : x - x = 0 := add_neg_cancel x

theorem mul_assoc (x y z : *ℝ) : x * y * z = x * (y * z) := by
  induction x using Quotient.ind; induction y using Quotient.ind; induction z using Quotient.ind
  exact sound (U_upward U_univ_mem fun _ _ => R.mul_assoc _ _ _)

theorem mul_comm (x y : *ℝ) : x * y = y * x := by
  induction x using Quotient.ind; induction y using Quotient.ind
  exact sound (U_upward U_univ_mem fun _ _ => R.mul_comm _ _)

theorem one_mul (x : *ℝ) : 1 * x = x := by
  induction x using Quotient.ind
  exact sound (U_upward U_univ_mem fun _ _ => R.one_mul _)

theorem mul_one (x : *ℝ) : x * 1 = x := by rw [mul_comm, one_mul]

theorem left_distrib (x y z : *ℝ) : x * (y + z) = x * y + x * z := by
  induction x using Quotient.ind; induction y using Quotient.ind; induction z using Quotient.ind
  exact sound (U_upward U_univ_mem fun _ _ => R.left_distrib _ _ _)

theorem right_distrib (x y z : *ℝ) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, left_distrib, mul_comm z x, mul_comm z y]

theorem zero_mul (x : *ℝ) : 0 * x = 0 := by
  induction x using Quotient.ind
  exact sound (U_upward U_univ_mem fun _ _ => R.zero_mul _)

theorem mul_zero (x : *ℝ) : x * 0 = 0 := by rw [mul_comm, zero_mul]

theorem neg_neg (x : *ℝ) : -(-x) = x := by
  induction x using Quotient.ind
  exact sound (U_upward U_univ_mem fun _ _ => R.neg_neg _)

theorem neg_add (x y : *ℝ) : -(x + y) = -x + -y := by
  induction x using Quotient.ind; induction y using Quotient.ind
  exact sound (U_upward U_univ_mem fun _ _ => R.neg_add _ _)

theorem neg_sub (x y : *ℝ) : -(x - y) = y - x := by
  rw [sub_eq_add_neg, neg_add, neg_neg, add_comm, ← sub_eq_add_neg]

theorem neg_mul (x y : *ℝ) : -x * y = -(x * y) := by
  induction x using Quotient.ind; induction y using Quotient.ind
  exact sound (U_upward U_univ_mem fun _ _ => R.neg_mul _ _)

theorem mul_neg (x y : *ℝ) : x * -y = -(x * y) := by rw [mul_comm, neg_mul, mul_comm]

theorem neg_zero : -(0 : *ℝ) = 0 :=
  sound (U_upward U_univ_mem fun _ _ => R.neg_zero)

theorem zero_ne_one : (0 : *ℝ) ≠ 1 := by
  intro h
  have heq := exact h
  exact U_empty_not_mem (U_upward heq fun _ h01 => R.zero_ne_one h01)

theorem mul_inv_cancel {x : *ℝ} (hx : x ≠ 0) : x * inv x = 1 := by
  induction x using Quotient.ind with
  | _ f =>
    have hnz : U (fun n => f n ≠ 0) := by
      rw [← U_not_mem_iff]
      intro hz
      exact hx (sound hz)
    exact sound (U_upward hnz fun n hn => R.mul_inv_cancel hn)

theorem inv_mul_cancel {x : *ℝ} (hx : x ≠ 0) : inv x * x = 1 := by
  rw [mul_comm, mul_inv_cancel hx]

theorem div_eq_mul_inv (x y : *ℝ) : x / y = x * inv y := rfl

-- Order axioms for *ℝ
theorem le_refl (x : *ℝ) : x ≤ x := by
  induction x using Quotient.ind
  exact U_upward U_univ_mem fun _ _ => R.le_refl _

theorem le_trans {x y z : *ℝ} (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by
  induction x using Quotient.ind; induction y using Quotient.ind; induction z using Quotient.ind
  exact U_upward (U_inter h1 h2) fun _ ⟨a, b⟩ => R.le_trans a b

theorem le_antisymm {x y : *ℝ} (h1 : x ≤ y) (h2 : y ≤ x) : x = y := by
  induction x using Quotient.ind; induction y using Quotient.ind
  exact sound (U_upward (U_inter h1 h2) fun _ ⟨a, b⟩ => R.le_antisymm a b)

theorem le_total (x y : *ℝ) : x ≤ y ∨ y ≤ x := by
  induction x using Quotient.ind with | _ f =>
  induction y using Quotient.ind with | _ g =>
  rcases U_ultra (fun n => f n ≤ g n) with h | h
  · exact Or.inl h
  · exact Or.inr (U_upward h fun n hnl => R.le_of_lt (R.not_le.mp hnl))

theorem not_le {x y : *ℝ} : ¬ x ≤ y ↔ y < x := by
  induction x using Quotient.ind with | _ f =>
  induction y using Quotient.ind with | _ g =>
  change ¬ U (fun n => f n ≤ g n) ↔ U (fun n => g n < f n)
  rw [U_not_mem_iff]
  constructor
  · intro h; exact U_upward h fun _ h1 => R.not_le.mp h1
  · intro h; exact U_upward h fun _ h1 => R.not_le.mpr h1

theorem not_lt {x y : *ℝ} : ¬ x < y ↔ y ≤ x := by
  induction x using Quotient.ind with | _ f =>
  induction y using Quotient.ind with | _ g =>
  change ¬ U (fun n => f n < g n) ↔ U (fun n => g n ≤ f n)
  rw [U_not_mem_iff]
  constructor
  · intro h; exact U_upward h fun _ h1 => R.not_lt.mp h1
  · intro h; exact U_upward h fun _ h1 => R.not_lt.mpr h1

theorem le_of_lt {x y : *ℝ} (h : x < y) : x ≤ y := by
  induction x using Quotient.ind; induction y using Quotient.ind
  exact U_upward h fun _ h1 => R.le_of_lt h1

theorem lt_irrefl (x : *ℝ) : ¬ x < x := by
  rw [not_lt]; exact le_refl x

theorem lt_of_lt_of_le {x y z : *ℝ} (h1 : x < y) (h2 : y ≤ z) : x < z := by
  induction x using Quotient.ind; induction y using Quotient.ind; induction z using Quotient.ind
  exact U_upward (U_inter h1 h2) fun _ ⟨a, b⟩ => R.lt_of_lt_of_le a b

theorem lt_of_le_of_lt {x y z : *ℝ} (h1 : x ≤ y) (h2 : y < z) : x < z := by
  induction x using Quotient.ind; induction y using Quotient.ind; induction z using Quotient.ind
  exact U_upward (U_inter h1 h2) fun _ ⟨a, b⟩ => R.lt_of_le_of_lt a b

theorem lt_trans {x y z : *ℝ} (h1 : x < y) (h2 : y < z) : x < z :=
  lt_of_lt_of_le h1 (le_of_lt h2)

instance : Trans (· ≤ · : *ℝ → *ℝ → Prop) (· ≤ ·) (· ≤ ·) := ⟨le_trans⟩
instance : Trans (· ≤ · : *ℝ → *ℝ → Prop) (· < ·) (· < ·) := ⟨lt_of_le_of_lt⟩
instance : Trans (· < · : *ℝ → *ℝ → Prop) (· ≤ ·) (· < ·) := ⟨lt_of_lt_of_le⟩
instance : Trans (· < · : *ℝ → *ℝ → Prop) (· < ·) (· < ·) := ⟨lt_trans⟩

theorem add_le_add_right {x y : *ℝ} (h : x ≤ y) (z : *ℝ) : x + z ≤ y + z := by
  induction x using Quotient.ind; induction y using Quotient.ind; induction z using Quotient.ind
  exact U_upward h fun _ h1 => R.add_le_add_right h1 _

theorem add_le_add_left {x y : *ℝ} (h : x ≤ y) (z : *ℝ) : z + x ≤ z + y := by
  rw [add_comm z x, add_comm z y]; exact add_le_add_right h z

theorem add_lt_add_right {x y : *ℝ} (h : x < y) (z : *ℝ) : x + z < y + z := by
  induction x using Quotient.ind; induction y using Quotient.ind; induction z using Quotient.ind
  exact U_upward h fun _ h1 => R.add_lt_add_right h1 _

theorem add_lt_add_left {x y : *ℝ} (h : x < y) (z : *ℝ) : z + x < z + y := by
  rw [add_comm z x, add_comm z y]; exact add_lt_add_right h z

theorem add_le_add {a b c d : *ℝ} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem add_lt_add {a b c d : *ℝ} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  lt_trans (add_lt_add_right h1 c) (add_lt_add_left h2 b)

theorem neg_le_neg {x y : *ℝ} (h : x ≤ y) : -y ≤ -x := by
  induction x using Quotient.ind; induction y using Quotient.ind
  exact U_upward h fun _ h1 => R.neg_le_neg h1

theorem neg_lt_neg {x y : *ℝ} (h : x < y) : -y < -x := by
  induction x using Quotient.ind; induction y using Quotient.ind
  exact U_upward h fun _ h1 => R.neg_lt_neg h1

theorem mul_nonneg {x y : *ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := by
  induction x using Quotient.ind; induction y using Quotient.ind
  exact U_upward (U_inter hx hy) fun _ ⟨a, b⟩ => R.mul_nonneg a b

theorem mul_pos {x y : *ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < x * y := by
  induction x using Quotient.ind; induction y using Quotient.ind
  exact U_upward (U_inter hx hy) fun _ ⟨a, b⟩ => R.mul_pos a b

theorem mul_le_mul_of_nonneg_left {x y z : *ℝ} (h : x ≤ y) (hz : 0 ≤ z) : z * x ≤ z * y := by
  induction x using Quotient.ind; induction y using Quotient.ind; induction z using Quotient.ind
  exact U_upward (U_inter h hz) fun _ ⟨a, b⟩ => R.mul_le_mul_of_nonneg_left a b

theorem mul_le_mul_of_nonneg_right {x y z : *ℝ} (h : x ≤ y) (hz : 0 ≤ z) : x * z ≤ y * z := by
  rw [mul_comm x z, mul_comm y z]; exact mul_le_mul_of_nonneg_left h hz

theorem mul_lt_mul_of_pos_left {x y z : *ℝ} (h : x < y) (hz : 0 < z) : z * x < z * y := by
  induction x using Quotient.ind; induction y using Quotient.ind; induction z using Quotient.ind
  exact U_upward (U_inter h hz) fun _ ⟨a, b⟩ => R.mul_lt_mul_of_pos_left a b

theorem mul_lt_mul_of_pos_right {x y z : *ℝ} (h : x < y) (hz : 0 < z) : x * z < y * z := by
  rw [mul_comm x z, mul_comm y z]; exact mul_lt_mul_of_pos_left h hz

-- Homomorphism properties of ofReal
theorem ofReal_add (r s : R) : ofReal (r + s) = ofReal r + ofReal s :=
  sound (U_upward U_univ_mem fun _ _ => rfl)

theorem ofReal_neg (r : R) : ofReal (-r) = -ofReal r :=
  sound (U_upward U_univ_mem fun _ _ => rfl)

theorem ofReal_sub (r s : R) : ofReal (r - s) = ofReal r - ofReal s :=
  sound (U_upward U_univ_mem fun _ _ => rfl)

theorem ofReal_mul (r s : R) : ofReal (r * s) = ofReal r * ofReal s :=
  sound (U_upward U_univ_mem fun _ _ => rfl)

theorem ofReal_lt_ofReal {r s : R} (h : r < s) : ofReal r < ofReal s :=
  U_upward U_univ_mem fun _ _ => h

theorem ofReal_le_ofReal {r s : R} (h : r ≤ s) : ofReal r ≤ ofReal s :=
  U_upward U_univ_mem fun _ _ => h

theorem ofReal_lt_iff {r s : R} : ofReal r < ofReal s ↔ r < s := by
  constructor
  · intro h
    by_cases hrs : r < s
    · exact hrs
    · exfalso
      exact U_empty_not_mem (U_upward h fun _ hlt => hrs hlt)
  · exact ofReal_lt_ofReal

-- Absolute value on *ℝ
noncomputable def habs (x : *ℝ) : *ℝ :=
  @ite (*ℝ) (0 ≤ x) (Classical.propDecidable _) x (-x)

theorem habs_of_nonneg {x : *ℝ} (h : 0 ≤ x) : habs x = x := by unfold habs; simp [h]
theorem habs_of_neg {x : *ℝ} (h : x < 0) : habs x = -x := by
  have hnl : ¬ 0 ≤ x := not_le.mpr h
  unfold habs; simp [hnl]

theorem habs_zero : habs 0 = 0 := habs_of_nonneg (le_refl 0)

theorem habs_nonneg (x : *ℝ) : 0 ≤ habs x := by
  by_cases h : 0 ≤ x
  · rw [habs_of_nonneg h]; exact h
  · rw [habs_of_neg (not_le.mp h)]
    have := neg_le_neg (le_of_lt (not_le.mp h))
    rwa [neg_zero] at this

theorem habs_neg (x : *ℝ) : habs (-x) = habs x := by
  by_cases h : 0 ≤ x
  · by_cases hz : x = 0
    · rw [hz, neg_zero]
    · have hpos : 0 < x := by
        apply not_le.mp; intro hle; exact hz (le_antisymm hle h)
      have hneg : -x < 0 := by have := neg_lt_neg hpos; rwa [neg_zero] at this
      rw [habs_of_nonneg h, habs_of_neg hneg, neg_neg]
  · have hneg : x < 0 := not_le.mp h
    have hpos : 0 ≤ -x := by have := neg_le_neg (le_of_lt hneg); rwa [neg_zero] at this
    rw [habs_of_neg hneg, habs_of_nonneg hpos]

theorem le_habs_self (x : *ℝ) : x ≤ habs x := by
  by_cases h : 0 ≤ x
  · rw [habs_of_nonneg h]; exact le_refl x
  · have hneg : x < 0 := not_le.mp h
    rw [habs_of_neg hneg]
    exact le_trans (le_of_lt hneg) (by have := neg_le_neg (le_of_lt hneg); rwa [neg_zero] at this)

theorem neg_le_habs_self (x : *ℝ) : -x ≤ habs x := by
  rw [← habs_neg]; exact le_habs_self (-x)

theorem habs_le {x y : *ℝ} : habs x ≤ y ↔ -y ≤ x ∧ x ≤ y := by
  constructor
  · intro h
    refine ⟨?_, le_trans (le_habs_self x) h⟩
    have := neg_le_neg (le_trans (neg_le_habs_self x) h)
    rwa [neg_neg] at this
  · rintro ⟨h1, h2⟩
    by_cases h : 0 ≤ x
    · rw [habs_of_nonneg h]; exact h2
    · rw [habs_of_neg (not_le.mp h)]
      have := neg_le_neg h1; rwa [neg_neg] at this

theorem habs_lt {x y : *ℝ} : habs x < y ↔ -y < x ∧ x < y := by
  constructor
  · intro h
    refine ⟨?_, lt_of_le_of_lt (le_habs_self x) h⟩
    have := neg_lt_neg (lt_of_le_of_lt (neg_le_habs_self x) h)
    rwa [neg_neg] at this
  · rintro ⟨h1, h2⟩
    by_cases h : 0 ≤ x
    · rw [habs_of_nonneg h]; exact h2
    · rw [habs_of_neg (not_le.mp h)]
      have := neg_lt_neg h1; rwa [neg_neg] at this

theorem habs_add_le (x y : *ℝ) : habs (x + y) ≤ habs x + habs y := by
  rw [habs_le]
  constructor
  · rw [neg_add]
    have h1 : -habs x ≤ x := by have := neg_le_neg (neg_le_habs_self x); rwa [neg_neg] at this
    have h2 : -habs y ≤ y := by have := neg_le_neg (neg_le_habs_self y); rwa [neg_neg] at this
    exact add_le_add h1 h2
  · exact add_le_add (le_habs_self x) (le_habs_self y)

theorem habs_mul (x y : *ℝ) : habs (x * y) = habs x * habs y := by
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · rw [habs_of_nonneg hx, habs_of_nonneg hy, habs_of_nonneg (mul_nonneg hx hy)]
  · have hy' : y < 0 := not_le.mp hy
    have hny : 0 ≤ -y := by have := neg_le_neg (le_of_lt hy'); rwa [neg_zero] at this
    have hmul : 0 ≤ -(x * y) := by rw [← mul_neg]; exact mul_nonneg hx hny
    rw [habs_of_nonneg hx, habs_of_neg hy', ← habs_neg (x * y), habs_of_nonneg hmul, mul_neg]
  · have hx' : x < 0 := not_le.mp hx
    have hnx : 0 ≤ -x := by have := neg_le_neg (le_of_lt hx'); rwa [neg_zero] at this
    have hmul : 0 ≤ -(x * y) := by rw [← neg_mul]; exact mul_nonneg hnx hy
    rw [habs_of_neg hx', habs_of_nonneg hy, ← habs_neg (x * y), habs_of_nonneg hmul, neg_mul]
  · have hx' : x < 0 := not_le.mp hx
    have hy' : y < 0 := not_le.mp hy
    have hnx : 0 ≤ -x := by have := neg_le_neg (le_of_lt hx'); rwa [neg_zero] at this
    have hny : 0 ≤ -y := by have := neg_le_neg (le_of_lt hy'); rwa [neg_zero] at this
    have heq : x * y = (-x) * (-y) := by rw [neg_mul, mul_neg, neg_neg]
    rw [habs_of_neg hx', habs_of_neg hy', heq, habs_of_nonneg (mul_nonneg hnx hny)]

theorem habs_ofReal (r : R) : habs (ofReal r) = ofReal (R.rabs r) := by
  by_cases h : 0 ≤ r
  · rw [R.rabs_of_nonneg h, habs_of_nonneg (ofReal_le_ofReal h)]
  · have hlt : r < 0 := R.not_le.mp h
    rw [R.rabs_of_neg hlt, habs_of_neg (ofReal_lt_ofReal hlt), ofReal_neg]

/-- Classic positive infinitesimal ε := ⟦fun n => 1 / (n + 1)⟧. -/
noncomputable def eps : *ℝ := mk (fun n => (1 : R) / R.ofNat (n + 1))

theorem eps_pos : (0 : *ℝ) < eps := by
  apply U_upward U_univ_mem
  intro n _
  change (0 : R) < (1 : R) * R.inv (R.ofNat (n + 1))
  rw [R.one_mul]
  exact R.inv_pos (R.ofNat_lt_ofNat (Nat.zero_lt_succ n))

theorem eps_lt_ofReal (r : R) (hr : 0 < r) : eps < ofReal r := by
  obtain ⟨N, hN⟩ := R.archimedean_inv hr
  apply U_cofinite
  refine ⟨N, fun n hn => ?_⟩
  change (1 : R) * R.inv (R.ofNat (n + 1)) < r
  rw [R.one_mul]
  have hle : R.ofNat (N + 1) ≤ R.ofNat (n + 1) := R.ofNat_le_ofNat (by omega)
  have hpos : (0 : R) < R.ofNat (N + 1) := R.ofNat_lt_ofNat (Nat.zero_lt_succ N)
  exact R.lt_of_le_of_lt (R.inv_le_inv_of_le hpos hle) hN

-- ============================================================================
-- Part 5: Infinitesimal, Finite, x ≈ y, Standard Part Theorem st
-- ============================================================================

def Infinitesimal (x : *ℝ) : Prop :=
  ∀ r : R, 0 < r → habs x < ofReal r

def Finite (x : *ℝ) : Prop :=
  ∃ r : R, habs x < ofReal r

def InfClose (x y : *ℝ) : Prop :=
  Infinitesimal (x - y)

instance : HasEquiv (*ℝ) := ⟨InfClose⟩

theorem eps_infinitesimal : Infinitesimal eps := by
  intro r hr
  rw [habs_of_nonneg (le_of_lt eps_pos)]
  exact eps_lt_ofReal r hr

theorem infinitesimal_zero : Infinitesimal 0 := by
  intro r hr; rw [habs_zero]; exact ofReal_lt_ofReal hr

theorem infinitesimal_neg {x : *ℝ} (hx : Infinitesimal x) : Infinitesimal (-x) := by
  intro r hr; rw [habs_neg]; exact hx r hr

theorem infinitesimal_add {x y : *ℝ} (hx : Infinitesimal x) (hy : Infinitesimal y) :
    Infinitesimal (x + y) := by
  intro r hr
  have hr2 : 0 < r * R.ofQ Q.half := R.mul_pos hr R.ofQ_half_pos
  calc
    habs (x + y) ≤ habs x + habs y := habs_add_le x y
    _ < ofReal (r * R.ofQ Q.half) + ofReal (r * R.ofQ Q.half) := add_lt_add (hx _ hr2) (hy _ hr2)
    _ = ofReal (r * R.ofQ Q.half + r * R.ofQ Q.half) := (ofReal_add _ _).symm
    _ = ofReal r := by rw [R.mul_half_add_mul_half]

theorem infinitesimal_sub {x y : *ℝ} (hx : Infinitesimal x) (hy : Infinitesimal y) :
    Infinitesimal (x - y) :=
  infinitesimal_add hx (infinitesimal_neg hy)

theorem finite_of_infinitesimal {x : *ℝ} (hx : Infinitesimal x) : Finite x :=
  ⟨1, hx 1 R.zero_lt_one⟩

theorem finite_ofReal (r : R) : Finite (ofReal r) := by
  refine ⟨R.rabs r + 1, ?_⟩
  rw [habs_ofReal]
  apply ofReal_lt_ofReal
  have := R.add_lt_add_left R.zero_lt_one (R.rabs r)
  rwa [R.add_zero] at this

theorem finite_neg {x : *ℝ} (hx : Finite x) : Finite (-x) := by
  obtain ⟨M, hM⟩ := hx
  exact ⟨M, by rw [habs_neg]; exact hM⟩

theorem finite_add {x y : *ℝ} (hx : Finite x) (hy : Finite y) : Finite (x + y) := by
  obtain ⟨Mx, hMx⟩ := hx
  obtain ⟨My, hMy⟩ := hy
  refine ⟨Mx + My, ?_⟩
  calc
    habs (x + y) ≤ habs x + habs y := habs_add_le x y
    _ < ofReal Mx + ofReal My := add_lt_add hMx hMy
    _ = ofReal (Mx + My) := (ofReal_add Mx My).symm

theorem finite_sub {x y : *ℝ} (hx : Finite x) (hy : Finite y) : Finite (x - y) :=
  finite_add hx (finite_neg hy)

theorem finite_mul {x y : *ℝ} (hx : Finite x) (hy : Finite y) : Finite (x * y) := by
  obtain ⟨Mx, hMx⟩ := hx
  obtain ⟨My, hMy⟩ := hy
  have hMx_pos : (0 : R) < Mx := ofReal_lt_iff.mp (lt_of_le_of_lt (habs_nonneg x) hMx)
  have hMy_pos : (0 : R) < My := ofReal_lt_iff.mp (lt_of_le_of_lt (habs_nonneg y) hMy)
  refine ⟨Mx * My, ?_⟩
  rw [habs_mul, ofReal_mul]
  calc
    habs x * habs y ≤ habs x * ofReal My :=
      mul_le_mul_of_nonneg_left (le_of_lt hMy) (habs_nonneg x)
    _ < ofReal Mx * ofReal My := mul_lt_mul_of_pos_right hMx (ofReal_lt_ofReal hMy_pos)

theorem infinitesimal_mul_finite {x y : *ℝ} (hx : Infinitesimal x) (hy : Finite y) :
    Infinitesimal (x * y) := by
  intro r hr
  obtain ⟨M, hM⟩ := hy
  have hM_pos : (0 : R) < M := ofReal_lt_iff.mp (lt_of_le_of_lt (habs_nonneg y) hM)
  have hM_ne : M ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hM_pos)
  have hrM : (0 : R) < r * R.inv M := R.mul_pos hr (R.inv_pos hM_pos)
  rw [habs_mul]
  calc
    habs x * habs y ≤ habs x * ofReal M :=
      mul_le_mul_of_nonneg_left (le_of_lt hM) (habs_nonneg x)
    _ < ofReal (r * R.inv M) * ofReal M := mul_lt_mul_of_pos_right (hx _ hrM) (ofReal_lt_ofReal hM_pos)
    _ = ofReal ((r * R.inv M) * M) := (ofReal_mul _ _).symm
    _ = ofReal (r * (R.inv M * M)) := by rw [R.mul_assoc]
    _ = ofReal r := by rw [R.inv_mul_cancel hM_ne, R.mul_one]

theorem finite_mul_infinitesimal {x y : *ℝ} (hx : Finite x) (hy : Infinitesimal y) :
    Infinitesimal (x * y) := by
  rw [mul_comm]; exact infinitesimal_mul_finite hy hx

theorem infClose_refl (x : *ℝ) : x ≈ x := by
  change Infinitesimal (x - x)
  rw [sub_self]; exact infinitesimal_zero

theorem infClose_symm {x y : *ℝ} (h : x ≈ y) : y ≈ x := by
  change Infinitesimal (y - x)
  rw [← neg_sub x y]; exact infinitesimal_neg h

theorem infClose_trans {x y z : *ℝ} (h1 : x ≈ y) (h2 : y ≈ z) : x ≈ z := by
  change Infinitesimal (x - z)
  have heq : x - z = (x - y) + (y - z) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
        add_assoc, ← add_assoc (-y) y (-z), neg_add_cancel, zero_add]
  rw [heq]; exact infinitesimal_add h1 h2

theorem finite_of_infClose {x y : *ℝ} (h : x ≈ y) (hy : Finite y) : Finite x := by
  have heq : x = (x - y) + y := by
    rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
  rw [heq]; exact finite_add (finite_of_infinitesimal h) hy

theorem infClose_ofReal_eq {r s : R} (h : ofReal r ≈ ofReal s) : r = s := by
  by_cases hrs : r = s
  · exact hrs
  · exfalso
    have hne : r - s ≠ 0 := by
      intro hz
      have h1 : (r - s) + s = 0 + s := congrArg (· + s) hz
      rw [R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero, R.zero_add] at h1
      exact hrs h1
    have hpos : 0 < R.rabs (r - s) := R.rabs_pos_of_ne_zero hne
    have hlt := h (R.rabs (r - s)) hpos
    rw [← ofReal_sub, habs_ofReal] at hlt
    exact lt_irrefl _ hlt

-- Rational bisection for Standard Part Existence
private noncomputable def bisectPair (x : *ℝ) (K : Nat) : Nat → Q × Q
  | 0 => (-Q.ofNat K, Q.ofNat K)
  | n + 1 =>
    let p := bisectPair x K n
    let m := (p.1 + p.2) * Q.half
    @ite (Q × Q) (x < ofQ m) (Classical.propDecidable _) (p.1, m) (m, p.2)

private theorem mid_sub_left (l u : Q) : (l + u) * Q.half - l = (u - l) * Q.half := by
  have hl : l = l * Q.half + l * Q.half := (Q.mul_half_add_mul_half l).symm
  calc
    (l + u) * Q.half - l
      = (l * Q.half + u * Q.half) + -(l * Q.half + l * Q.half) := by
        rw [Q.right_distrib, Q.sub_eq_add_neg]; exact congrArg (fun t => l * Q.half + u * Q.half + -t) hl
    _ = (l * Q.half + u * Q.half) + (-(l * Q.half) + -(l * Q.half)) := by rw [Q.neg_add]
    _ = (l * Q.half + -(l * Q.half)) + (u * Q.half + -(l * Q.half)) := by
        rw [Q.add_assoc, ← Q.add_assoc (u * Q.half) (-(l * Q.half)) (-(l * Q.half)),
            Q.add_comm (u * Q.half) (-(l * Q.half)), Q.add_assoc (-(l * Q.half)), ← Q.add_assoc,
            Q.add_comm (-(l * Q.half)) (u * Q.half)]
    _ = 0 + (u * Q.half + (-l) * Q.half) := by rw [Q.add_neg_cancel, Q.neg_mul]
    _ = (u - l) * Q.half := by rw [Q.zero_add, ← Q.right_distrib, Q.sub_eq_add_neg]

private theorem right_sub_mid (l u : Q) : u - (l + u) * Q.half = (u - l) * Q.half := by
  have hu : u = u * Q.half + u * Q.half := (Q.mul_half_add_mul_half u).symm
  calc
    u - (l + u) * Q.half
      = (u * Q.half + u * Q.half) + -(l * Q.half + u * Q.half) := by
        rw [Q.right_distrib, Q.sub_eq_add_neg]; exact congrArg (fun t => t + -(l * Q.half + u * Q.half)) hu
    _ = (u * Q.half + u * Q.half) + (-(l * Q.half) + -(u * Q.half)) := by rw [Q.neg_add]
    _ = (u * Q.half + -(u * Q.half)) + (u * Q.half + -(l * Q.half)) := by
        rw [Q.add_comm (-(l * Q.half)) (-(u * Q.half)), Q.add_assoc,
            ← Q.add_assoc (u * Q.half) (-(u * Q.half)) (-(l * Q.half)),
            Q.add_neg_cancel, Q.zero_add, Q.zero_add]
    _ = 0 + (u * Q.half + (-l) * Q.half) := by rw [Q.add_neg_cancel, Q.neg_mul]
    _ = (u - l) * Q.half := by rw [Q.zero_add, ← Q.right_distrib, Q.sub_eq_add_neg]

/-- Standard Part Existence Theorem via rational bisection. -/
theorem standardPart_exists (x : *ℝ) (hx : Finite x) : ∃ r : R, x ≈ ofReal r := by
  obtain ⟨M, hM⟩ := hx
  obtain ⟨K, hK⟩ := R.archimedean M
  have hKbound : habs x < ofNat K := lt_trans hM (ofReal_lt_ofReal hK)
  have hbounds0 : ofQ (-Q.ofNat K) ≤ x ∧ x ≤ ofQ (Q.ofNat K) := by
    have ⟨h1, h2⟩ := habs_lt.mp hKbound
    refine ⟨le_of_lt ?_, le_of_lt h2⟩
    unfold ofQ; rw [R.ofQ_neg, ofReal_neg]; exact h1
  let a : Nat → Q := fun n => (bisectPair x K n).1
  let b : Nat → Q := fun n => (bisectPair x K n).2
  have hinv : ∀ n, a n ≤ b n ∧ ofQ (a n) ≤ x ∧ x ≤ ofQ (b n) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, hbounds0.1, hbounds0.2⟩
      have h0K : (0 : Q) ≤ Q.ofNat K := Q.ofNat_le_ofNat (Nat.zero_le K)
      have hnK : -Q.ofNat K ≤ 0 := by have := Q.neg_le_neg h0K; rwa [Q.neg_zero] at this
      exact Q.le_trans hnK h0K
    | succ k ih =>
      obtain ⟨hle, hl, hu⟩ := ih
      let m := (a k + b k) * Q.half
      have hlm : a k ≤ m := by
        rw [← Q.sub_nonneg, mid_sub_left]
        exact Q.mul_nonneg (Q.sub_nonneg.mpr hle) (Q.le_of_lt Q.half_pos)
      have hmu : m ≤ b k := by
        rw [← Q.sub_nonneg, right_sub_mid]
        exact Q.mul_nonneg (Q.sub_nonneg.mpr hle) (Q.le_of_lt Q.half_pos)
      dsimp only [a, b, bisectPair]
      split
      · next hxm => exact ⟨hlm, hl, le_of_lt hxm⟩
      · next hxm => exact ⟨hmu, not_lt.mp hxm, hu⟩
  have hmono_a : ∀ n, a n ≤ a (n + 1) := by
    intro n
    have hle := (hinv n).1
    dsimp only [a, bisectPair]
    split
    · exact Q.le_refl _
    · rw [← Q.sub_nonneg, mid_sub_left]
      exact Q.mul_nonneg (Q.sub_nonneg.mpr hle) (Q.le_of_lt Q.half_pos)
  have hmono_b : ∀ n, b (n + 1) ≤ b n := by
    intro n
    have hle := (hinv n).1
    dsimp only [b, bisectPair]
    split
    · rw [← Q.sub_nonneg, right_sub_mid]
      exact Q.mul_nonneg (Q.sub_nonneg.mpr hle) (Q.le_of_lt Q.half_pos)
    · exact Q.le_refl _
  have hle : ∀ n, a n ≤ b n := fun n => (hinv n).1
  have hwidth : ∀ n, b (n + 1) - a (n + 1) = (b n - a n) * Q.half := by
    intro n
    dsimp only [a, b, bisectPair]
    split
    · exact mid_sub_left (a n) (b n)
    · exact right_sub_mid (a n) (b n)
  let r : R := R.ofBisection a b hmono_a hmono_b hle hwidth
  refine ⟨r, fun ε hε => ?_⟩
  have hr_bounds := R.ofBisection_bounds a b hmono_a hmono_b hle hwidth
  -- Choose N such that (b 0 - a 0) * halfPow N < ε
  have hw0 : (0 : R) ≤ R.ofQ (b 0 - a 0) := R.ofQ_le_ofQ (Q.sub_nonneg.mpr (hle 0))
  have hMpos : (0 : R) < R.ofQ (b 0 - a 0) + 1 := by
    have h1 : (1 : R) ≤ R.ofQ (b 0 - a 0) + 1 := by
      have := R.add_le_add_right hw0 1; rwa [R.zero_add] at this
    exact R.lt_of_lt_of_le R.zero_lt_one h1
  have hMne : R.ofQ (b 0 - a 0) + 1 ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hMpos)
  obtain ⟨N, hN⟩ := R.archimedean_inv (R.mul_pos hε (R.inv_pos hMpos))
  have hxr_le : habs (x - ofReal r) ≤ ofQ (b N - a N) := by
    have ⟨hxl, hxu⟩ := (hinv N).2
    have ⟨hrl, hru⟩ := hr_bounds N
    have hrl' : ofQ (a N) ≤ ofReal r := ofReal_le_ofReal hrl
    have hru' : ofReal r ≤ ofQ (b N) := ofReal_le_ofReal hru
    rw [habs_le]
    constructor
    · have h1 : ofQ (a N) - ofQ (b N) ≤ x - ofReal r := by
        rw [sub_eq_add_neg, sub_eq_add_neg]
        exact add_le_add hxl (neg_le_neg hru')
      have h2 : -ofQ (b N - a N) = ofQ (a N) - ofQ (b N) := by
        unfold ofQ
        rw [← ofReal_neg, ← R.ofQ_neg, Q.neg_sub, R.ofQ_sub, ofReal_sub]
      rwa [h2]
    · have h1 : x - ofReal r ≤ ofQ (b N) - ofQ (a N) := by
        rw [sub_eq_add_neg, sub_eq_add_neg]
        exact add_le_add hxu (neg_le_neg hrl')
      have h2 : ofQ (b N - a N) = ofQ (b N) - ofQ (a N) := by
        unfold ofQ; rw [R.ofQ_sub, ofReal_sub]
      rwa [h2]
  have hw_lt : R.ofQ (b N - a N) < ε := by
    rw [R.bisection_width a b hwidth N, R.ofQ_mul]
    have hM_le : R.ofQ (b 0 - a 0) ≤ R.ofQ (b 0 - a 0) + 1 := by
      have := R.add_le_add_left (R.le_of_lt R.zero_lt_one) (R.ofQ (b 0 - a 0))
      rwa [R.add_zero] at this
    have hhp_le : R.ofQ (Q.halfPow N) ≤ R.inv (R.ofNat (N + 1)) := by
      have h1 : R.ofQ (Q.halfPow N) ≤ R.ofQ (Q.inv (Q.ofNat (N + 1))) :=
        R.ofQ_le_ofQ (Q.halfPow_le_inv_succ N)
      have hpos : (0 : R) < R.ofNat (N + 1) := R.ofNat_lt_ofNat (Nat.zero_lt_succ N)
      have hne : R.ofNat (N + 1) ≠ 0 := fun h => R.lt_irrefl 0 (h ▸ hpos)
      have hqne : Q.ofNat (N + 1) ≠ 0 := by
        intro h; exact hne (by unfold R.ofNat; rw [h]; rfl)
      have heq : R.ofQ (Q.inv (Q.ofNat (N + 1))) = R.inv (R.ofNat (N + 1)) := by
        calc
          R.ofQ (Q.inv (Q.ofNat (N + 1)))
            = R.ofQ (Q.inv (Q.ofNat (N + 1))) * 1 := (R.mul_one _).symm
          _ = R.ofQ (Q.inv (Q.ofNat (N + 1))) * (R.ofNat (N + 1) * R.inv (R.ofNat (N + 1))) := by
            rw [R.mul_inv_cancel hne]
          _ = (R.ofQ (Q.inv (Q.ofNat (N + 1))) * R.ofQ (Q.ofNat (N + 1))) * R.inv (R.ofNat (N + 1)) :=
            (R.mul_assoc _ _ _).symm
          _ = R.ofQ (Q.inv (Q.ofNat (N + 1)) * Q.ofNat (N + 1)) * R.inv (R.ofNat (N + 1)) := by
            rw [← R.ofQ_mul]
          _ = 1 * R.inv (R.ofNat (N + 1)) := by rw [Q.inv_mul_cancel hqne]; rfl
          _ = R.inv (R.ofNat (N + 1)) := R.one_mul _
      rwa [heq] at h1
    calc
      R.ofQ (b 0 - a 0) * R.ofQ (Q.halfPow N)
        ≤ (R.ofQ (b 0 - a 0) + 1) * R.ofQ (Q.halfPow N) :=
          R.mul_le_mul_of_nonneg_right hM_le (R.le_of_lt (R.ofQ_lt_ofQ (Q.halfPow_pos N)))
      _ ≤ (R.ofQ (b 0 - a 0) + 1) * R.inv (R.ofNat (N + 1)) :=
          R.mul_le_mul_of_nonneg_left hhp_le (R.le_of_lt hMpos)
      _ < (R.ofQ (b 0 - a 0) + 1) * (ε * R.inv (R.ofQ (b 0 - a 0) + 1)) :=
          R.mul_lt_mul_of_pos_left hN hMpos
      _ = ε * ((R.ofQ (b 0 - a 0) + 1) * R.inv (R.ofQ (b 0 - a 0) + 1)) := by
          rw [R.mul_comm (R.ofQ (b 0 - a 0) + 1), R.mul_assoc, R.mul_comm (R.inv _) _]
      _ = ε * 1 := by rw [R.mul_inv_cancel hMne]
      _ = ε := R.mul_one ε
  exact lt_of_le_of_lt hxr_le (ofReal_lt_ofReal hw_lt)

/-- Standard part uniqueness. -/
theorem standardPart_unique {x : *ℝ} {r s : R} (hr : x ≈ ofReal r) (hs : x ≈ ofReal s) :
    r = s :=
  infClose_ofReal_eq (infClose_trans (infClose_symm hr) hs)

/-- Standard part function `st : *ℝ → R`. -/
noncomputable def st (x : *ℝ) : R :=
  @dite R (Finite x) (Classical.propDecidable _)
    (fun h => Classical.choose (standardPart_exists x h))
    (fun _ => 0)

theorem st_spec {x : *ℝ} (hx : Finite x) : x ≈ ofReal (st x) := by
  unfold st
  rw [dite_eq_left hx]
  exact Classical.choose_spec (standardPart_exists x hx)

theorem st_eq_of_infClose {x : *ℝ} {r : R} (h : x ≈ ofReal r) : st x = r := by
  have hx : Finite x := finite_of_infClose h (finite_ofReal r)
  exact standardPart_unique (st_spec hx) h

theorem st_ofReal (r : R) : st (ofReal r) = r :=
  st_eq_of_infClose (infClose_refl (ofReal r))

theorem st_add {x y : *ℝ} (hx : Finite x) (hy : Finite y) : st (x + y) = st x + st y := by
  apply st_eq_of_infClose
  change Infinitesimal ((x + y) - ofReal (st x + st y))
  have heq : (x + y) - ofReal (st x + st y) = (x - ofReal (st x)) + (y - ofReal (st y)) := by
    rw [ofReal_add, sub_eq_add_neg, neg_add, sub_eq_add_neg, sub_eq_add_neg,
        add_assoc, ← add_assoc y (-ofReal (st x)) (-ofReal (st y)),
        add_comm y (-ofReal (st x)), add_assoc (-ofReal (st x)) y (-ofReal (st y)),
        ← add_assoc]
  rw [heq]
  exact infinitesimal_add (st_spec hx) (st_spec hy)

theorem st_mul {x y : *ℝ} (hx : Finite x) (hy : Finite y) : st (x * y) = st x * st y := by
  apply st_eq_of_infClose
  change Infinitesimal (x * y - ofReal (st x * st y))
  have heq : x * y - ofReal (st x * st y) =
      (x - ofReal (st x)) * y + ofReal (st x) * (y - ofReal (st y)) := by
    rw [ofReal_mul, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
        right_distrib, left_distrib, neg_mul, mul_neg,
        add_assoc, ← add_assoc (-(ofReal (st x) * y)) (ofReal (st x) * y),
        neg_add_cancel, zero_add]
  rw [heq]
  exact infinitesimal_add
    (infinitesimal_mul_finite (st_spec hx) hy)
    (finite_mul_infinitesimal (finite_ofReal (st x)) (st_spec hy))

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
-- Part 7: Algebraic Infrastructure, Helpers & Manual NSA Tactics (Pure Init)
-- ============================================================================

namespace PureNSA

namespace Q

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

namespace Hyperreal

theorem add_left_comm (x y z : *ℝ) : x + (y + z) = y + (x + z) := by
  rw [← add_assoc, add_comm x y, add_assoc]

theorem mul_left_comm (x y z : *ℝ) : x * (y * z) = y * (x * z) := by
  rw [← mul_assoc, mul_comm x y, mul_assoc]

theorem add_neg_cancel_left (x y : *ℝ) : x + (-x + y) = y := by
  rw [← add_assoc, add_neg_cancel, zero_add]

theorem neg_add_cancel_left (x y : *ℝ) : -x + (x + y) = y := by
  rw [← add_assoc, neg_add_cancel, zero_add]

theorem sub_eq_iff_eq_add {x y z : *ℝ} : x - y = z ↔ x = z + y := by
  constructor
  · intro h; rw [← h, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
  · intro h; rw [h, sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]

theorem eq_sub_iff_add_eq {x y z : *ℝ} : x = y - z ↔ x + z = y := by
  rw [eq_comm, sub_eq_iff_eq_add, eq_comm]

theorem sub_pos {x y : *ℝ} : 0 < y - x ↔ x < y := by
  constructor
  · intro h
    have h1 := add_lt_add_right h x
    rwa [zero_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at h1
  · intro h
    have h1 := add_lt_add_right h (-x)
    rwa [add_neg_cancel, ← sub_eq_add_neg] at h1

theorem sub_nonneg {x y : *ℝ} : 0 ≤ y - x ↔ x ≤ y := by
  constructor
  · intro h
    have h1 := add_le_add_right h x
    rwa [zero_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at h1
  · intro h
    have h1 := add_le_add_right h (-x)
    rwa [add_neg_cancel, ← sub_eq_add_neg] at h1

def hpow (x : *ℝ) : Nat → *ℝ
  | 0 => 1
  | n + 1 => hpow x n * x

instance : HPow *ℝ Nat *ℝ := ⟨hpow⟩

theorem pow_zero (x : *ℝ) : x ^ 0 = 1 := rfl
theorem pow_succ (x : *ℝ) (n : Nat) : x ^ (n + 1) = x ^ n * x := rfl

theorem ofReal_pow (r : R) (n : Nat) : ofReal (r ^ n) = (ofReal r) ^ n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [R.pow_succ, pow_succ, ofReal_mul, ih]

theorem ofNat_add (m n : Nat) : ofNat (m + n) = ofNat m + ofNat n := by
  simp only [ofNat, R.ofNat_add, ofReal_add]

theorem ofNat_mul (m n : Nat) : ofNat (m * n) = ofNat m * ofNat n := by
  simp only [ofNat, R.ofNat_mul, ofReal_mul]

instance : Std.Associative (α := *ℝ) (· + ·) := ⟨add_assoc⟩
instance : Std.Commutative (α := *ℝ) (· + ·) := ⟨add_comm⟩
instance : Std.Associative (α := *ℝ) (· * ·) := ⟨mul_assoc⟩
instance : Std.Commutative (α := *ℝ) (· * ·) := ⟨mul_comm⟩

theorem finite_zero : Finite 0 := finite_ofReal 0
theorem finite_one : Finite 1 := finite_ofReal 1
theorem finite_ofNat (n : Nat) : Finite (ofNat n) := finite_ofReal (R.ofNat n)

theorem finite_pow {x : *ℝ} (hx : Finite x) (n : Nat) : Finite (x ^ n) := by
  induction n with
  | zero => exact finite_one
  | succ k ih => exact finite_mul ih hx

theorem infinitesimal_mul {x y : *ℝ} (hx : Infinitesimal x) (hy : Infinitesimal y) :
    Infinitesimal (x * y) :=
  infinitesimal_mul_finite hx (finite_of_infinitesimal hy)

theorem infinitesimal_of_infClose {x y : *ℝ} (h : x ≈ y) : Infinitesimal (x - y) := h
theorem infClose_of_sub_infinitesimal {x y : *ℝ} (h : Infinitesimal (x - y)) : x ≈ y := h

theorem infClose_neg {x y : *ℝ} (h : x ≈ y) : -x ≈ -y := by
  change Infinitesimal (-x - -y)
  have heq : -x - -y = -(x - y) := by rw [sub_eq_add_neg, neg_neg, add_comm, ← sub_eq_add_neg, neg_sub]
  rw [heq]
  exact infinitesimal_neg h

theorem infClose_add {x₁ x₂ y₁ y₂ : *ℝ} (h1 : x₁ ≈ x₂) (h2 : y₁ ≈ y₂) :
    x₁ + y₁ ≈ x₂ + y₂ := by
  change Infinitesimal ((x₁ + y₁) - (x₂ + y₂))
  have heq : (x₁ + y₁) - (x₂ + y₂) = (x₁ - x₂) + (y₁ - y₂) := by
    rw [sub_eq_add_neg, neg_add, sub_eq_add_neg, sub_eq_add_neg,
        add_assoc, add_left_comm y₁ (-x₂) (-y₂), ← add_assoc]
  rw [heq]
  exact infinitesimal_add h1 h2

theorem infClose_sub {x₁ x₂ y₁ y₂ : *ℝ} (h1 : x₁ ≈ x₂) (h2 : y₁ ≈ y₂) :
    x₁ - y₁ ≈ x₂ - y₂ := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact infClose_add h1 (infClose_neg h2)

theorem infClose_mul {x₁ x₂ y₁ y₂ : *ℝ} (hx : Finite x₁) (hy : Finite y₂)
    (h1 : x₁ ≈ x₂) (h2 : y₁ ≈ y₂) : x₁ * y₁ ≈ x₂ * y₂ := by
  change Infinitesimal (x₁ * y₁ - x₂ * y₂)
  have heq : x₁ * y₁ - x₂ * y₂ = x₁ * (y₁ - y₂) + (x₁ - x₂) * y₂ := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
        left_distrib, right_distrib, mul_neg, neg_mul,
        add_assoc, ← add_assoc (-(x₁ * y₂)) (x₁ * y₂), neg_add_cancel, zero_add]
  rw [heq]
  exact infinitesimal_add (finite_mul_infinitesimal hx h2) (infinitesimal_mul_finite h1 hy)

theorem st_zero : st 0 = 0 := st_ofReal 0
theorem st_one : st 1 = 1 := st_ofReal 1

theorem st_eq_zero_of_infinitesimal {x : *ℝ} (hx : Infinitesimal x) : st x = 0 := by
  apply st_eq_of_infClose
  change Infinitesimal (x - 0)
  rw [sub_eq_add_neg, neg_zero, add_zero]
  exact hx

theorem st_neg {x : *ℝ} (hx : Finite x) : st (-x) = -st x := by
  apply st_eq_of_infClose
  change Infinitesimal (-x - ofReal (-st x))
  rw [ofReal_neg]
  exact infClose_neg (st_spec hx)

theorem st_sub {x y : *ℝ} (hx : Finite x) (hy : Finite y) : st (x - y) = st x - st y := by
  rw [sub_eq_add_neg, st_add hx (finite_neg hy), st_neg hy, R.sub_eq_add_neg]

theorem st_pow {x : *ℝ} (hx : Finite x) (n : Nat) : st (x ^ n) = (st x) ^ n := by
  induction n with
  | zero => exact st_one
  | succ k ih => rw [pow_succ, R.pow_succ, st_mul (finite_pow hx k) hx, ih]

theorem st_nonneg {x : *ℝ} (hx : 0 ≤ x) : 0 ≤ st x := by
  by_cases hfin : Finite x
  · apply R.not_lt.mp
    intro hlt
    have hε : 0 < -(st x) := by have := R.neg_lt_neg hlt; rwa [R.neg_zero] at this
    have hcl := st_spec hfin (-(st x)) hε
    have h1 : x - ofReal (st x) < ofReal (-(st x)) := lt_of_le_of_lt (le_habs_self _) hcl
    have h2 := add_lt_add_right h1 (ofReal (st x))
    rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, ← ofReal_add, R.neg_add_cancel] at h2
    exact lt_irrefl 0 (lt_of_le_of_lt hx h2)
  · unfold st
    rw [dite_eq_right hfin]
    exact R.le_refl 0

theorem st_nonpos {x : *ℝ} (hx : x ≤ 0) : st x ≤ 0 := by
  by_cases hfin : Finite x
  · have h1 : 0 ≤ -x := by have := neg_le_neg hx; rwa [neg_zero] at this
    have h2 := st_nonneg h1
    rw [st_neg hfin] at h2
    have h3 := R.neg_le_neg h2
    rwa [R.neg_neg, R.neg_zero] at h3
  · unfold st
    rw [dite_eq_right hfin]
    exact R.le_refl 0

theorem st_le_of_le {x y : *ℝ} (hx : Finite x) (hy : Finite y) (h : x ≤ y) : st x ≤ st y := by
  have h1 : 0 ≤ y - x := sub_nonneg.mpr h
  have h2 := st_nonneg h1
  rw [st_sub hy hx] at h2
  exact R.sub_nonneg.mp h2

theorem finite_inv_of_st_ne_zero {y : *ℝ} (hy : Finite y) (hsy : st y ≠ 0) :
    Finite (inv y) := by
  have hpos : 0 < R.rabs (st y) := R.rabs_pos_of_ne_zero hsy
  let δ := R.rabs (st y) * R.ofQ Q.half
  have hδ : 0 < δ := R.mul_pos hpos R.ofQ_half_pos
  have hcl : habs (y - ofReal (st y)) < ofReal δ := st_spec hy δ hδ
  have hge : ofReal δ ≤ habs y := by
    have htri : habs (ofReal (st y)) ≤ habs y + habs (ofReal (st y) - y) := by
      have heq : ofReal (st y) = y + (ofReal (st y) - y) := by
        rw [sub_eq_add_neg, add_left_comm, add_neg_cancel, add_zero]
      conv => lhs; rw [heq]
      exact habs_add_le _ _
    have hsym : habs (ofReal (st y) - y) = habs (y - ofReal (st y)) := by
      rw [← habs_neg (ofReal (st y) - y), neg_sub]
    rw [hsym, habs_ofReal] at htri
    have hsum : ofReal δ + ofReal δ = ofReal (R.rabs (st y)) := by
      rw [← ofReal_add]
      have : δ + δ = R.rabs (st y) := R.mul_half_add_mul_half _
      rw [this]
    have h4 : ofReal δ + ofReal δ < habs y + ofReal δ :=
      lt_of_le_of_lt (hsum ▸ htri) (add_lt_add_left hcl (habs y))
    have h5 := add_lt_add_right h4 (-ofReal δ)
    rw [add_assoc, add_neg_cancel, add_zero, add_assoc, add_neg_cancel, add_zero] at h5
    exact le_of_lt h5
  have hy_ne : y ≠ 0 := by
    intro h0; rw [h0, habs_zero] at hge
    exact lt_irrefl 0 (lt_of_lt_of_le (ofReal_lt_ofReal hδ) hge)
  have hmul : habs y * habs (inv y) = 1 := by
    have h1pos : (0 : *ℝ) ≤ 1 := le_of_lt (ofReal_lt_ofReal R.zero_lt_one)
    rw [← habs_mul, mul_inv_cancel hy_ne, habs_of_nonneg h1pos]
  have hinv_le : habs (inv y) ≤ ofReal (R.inv δ) := by
    have h1 : ofReal δ * habs (inv y) ≤ habs y * habs (inv y) :=
      mul_le_mul_of_nonneg_right hge (habs_nonneg _)
    rw [hmul] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (ofReal_lt_ofReal (R.inv_pos hδ)))
    have h1eq : ofReal 1 = (1 : *ℝ) := rfl
    rw [← mul_assoc, ← ofReal_mul, R.inv_mul_cancel (fun h => R.lt_irrefl 0 (by rw [h] at hδ; exact hδ)),
        h1eq, one_mul, mul_one] at h2
    exact h2
  obtain ⟨m, hm⟩ := R.archimedean (R.inv δ)
  exact ⟨R.ofNat m, lt_of_le_of_lt hinv_le (ofReal_lt_ofReal hm)⟩

theorem finite_div_of_st_ne_zero {x y : *ℝ} (hx : Finite x) (hy : Finite y) (hsy : st y ≠ 0) :
    Finite (x / y) :=
  finite_mul hx (finite_inv_of_st_ne_zero hy hsy)

theorem st_inv {y : *ℝ} (hy : Finite y) (hsy : st y ≠ 0) : st (inv y) = R.inv (st y) := by
  have hy_inv_fin : Finite (inv y) := finite_inv_of_st_ne_zero hy hsy
  have h1 : st (y * inv y) = st y * st (inv y) := st_mul hy hy_inv_fin
  have hy_ne : y ≠ 0 := by
    intro h0; rw [h0, st_zero] at hsy; exact hsy rfl
  rw [mul_inv_cancel hy_ne, st_one] at h1
  have h2 := congrArg (fun t => R.inv (st y) * t) h1
  rw [R.mul_one, ← R.mul_assoc, R.inv_mul_cancel hsy, R.one_mul] at h2
  exact h2.symm

theorem st_div {x y : *ℝ} (hx : Finite x) (hy : Finite y) (hsy : st y ≠ 0) :
    st (x / y) = st x / st y := by
  rw [div_eq_mul_inv, st_mul hx (finite_inv_of_st_ne_zero hy hsy), st_inv hy hsy, R.div_eq_mul_inv]


theorem infClose_add_infinitesimal_right {x y dx : *ℝ} (h : x ≈ y) (hdx : Infinitesimal dx) :
    x + dx ≈ y := by
  have hdx' : dx ≈ 0 := by change Infinitesimal (dx - 0); rwa [sub_eq_add_neg, neg_zero, add_zero]
  have h1 := infClose_add h hdx'
  change Infinitesimal ((x + dx) - (y + 0)) at h1
  rwa [add_zero] at h1

theorem infClose_add_infinitesimal_left {x y dx : *ℝ} (hdx : Infinitesimal dx) (h : x ≈ y) :
    dx + x ≈ y := by
  rw [add_comm]
  exact infClose_add_infinitesimal_right h hdx

end Hyperreal

-- ============================================================================
-- Manual NSA Tactics (Pure Init macro / syntax)
-- ============================================================================

/-- `nsa_ring` normalizes polynomial and ring identities on `Q`, `R`, and `*ℝ`. -/
syntax "nsa_ring" : tactic
macro_rules
  | `(tactic| nsa_ring) =>
    `(tactic| (
      try rw [Hyperreal.sub_eq_iff_eq_add]
      try rw [Hyperreal.eq_sub_iff_add_eq]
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
        R.ofNat_add, R.ofNat_mul, R.add_assoc, R.mul_assoc,
        Hyperreal.sub_eq_add_neg, Hyperreal.neg_add, Hyperreal.neg_sub, Hyperreal.neg_neg, Hyperreal.neg_zero,
        Hyperreal.neg_mul, Hyperreal.mul_neg, Hyperreal.left_distrib, Hyperreal.right_distrib,
        Hyperreal.zero_add, Hyperreal.add_zero, Hyperreal.one_mul, Hyperreal.mul_one,
        Hyperreal.zero_mul, Hyperreal.mul_zero,
        Hyperreal.add_neg_cancel, Hyperreal.neg_add_cancel, Hyperreal.add_neg_cancel_left, Hyperreal.neg_add_cancel_left,
        Hyperreal.pow_zero, Hyperreal.pow_succ, Hyperreal.ofReal_add, Hyperreal.ofReal_neg,
        Hyperreal.ofReal_sub, Hyperreal.ofReal_mul, Hyperreal.ofReal_pow,
        Hyperreal.ofNat_add, Hyperreal.ofNat_mul, Hyperreal.add_assoc, Hyperreal.mul_assoc
      ]
      try ac_rfl
    ))

/-- `finite_tac` discharges `Finite x` goals by structural decomposition (acyclic). -/
syntax "finite_tac" : tactic
/-- `inf_zero` proves `Infinitesimal e` goals by recursive closure (acyclic). -/
syntax "inf_zero" : tactic
/-- `inf_close` proves `x ≈ y` goals by recursive equivalence & infinitesimal rules. -/
syntax "inf_close" : tactic

macro_rules
  | `(tactic| finite_tac) =>
    `(tactic| (
      first
      | assumption
      | exact Hyperreal.finite_zero
      | exact Hyperreal.finite_one
      | exact Hyperreal.finite_ofNat _
      | exact Hyperreal.finite_ofReal _
      | (apply Hyperreal.finite_of_infinitesimal; assumption)
      | exact Hyperreal.finite_of_infinitesimal Hyperreal.eps_infinitesimal
      | (apply Hyperreal.finite_neg; finite_tac)
      | (apply Hyperreal.finite_add <;> finite_tac)
      | (apply Hyperreal.finite_sub <;> finite_tac)
      | (apply Hyperreal.finite_mul <;> finite_tac)
      | (apply Hyperreal.finite_pow; finite_tac)
      | (apply Hyperreal.finite_inv_of_st_ne_zero
         · finite_tac
         · assumption)
      | (apply Hyperreal.finite_div_of_st_ne_zero
         · finite_tac
         · finite_tac
         · assumption)
    ))

macro_rules
  | `(tactic| inf_zero) =>
    `(tactic| (
      first
      | assumption
      | exact Hyperreal.infinitesimal_zero
      | exact Hyperreal.eps_infinitesimal
      | (apply Hyperreal.infinitesimal_neg; inf_zero)
      | (apply Hyperreal.infinitesimal_add <;> inf_zero)
      | (apply Hyperreal.infinitesimal_sub <;> inf_zero)
      | (apply Hyperreal.infinitesimal_mul_finite
         · inf_zero
         · finite_tac)
      | (apply Hyperreal.finite_mul_infinitesimal
         · finite_tac
         · inf_zero)
    ))

macro_rules
  | `(tactic| inf_close) =>
    `(tactic| (
      first
      | assumption
      | exact Hyperreal.infClose_refl _
      | (apply Hyperreal.infClose_add_infinitesimal_right
         · inf_close
         · inf_zero)
      | (apply Hyperreal.infClose_add_infinitesimal_left
         · inf_zero
         · inf_close)
      | (apply Hyperreal.infClose_neg; inf_close)
      | (apply Hyperreal.infClose_add <;> inf_close)
      | (apply Hyperreal.infClose_sub <;> inf_close)
      | (apply Hyperreal.infClose_mul
         · finite_tac
         · finite_tac
         · inf_close
         · inf_close)
      | (apply Hyperreal.infClose_of_sub_infinitesimal; inf_zero)
    ))

/-- `st_calc` simplifies standard part `st (...)` expressions and closes ring equalities. -/
syntax "st_calc" : tactic
macro_rules
  | `(tactic| st_calc) =>
    `(tactic| (
      try simp (discharger := finite_tac) only [
        Hyperreal.st_zero, Hyperreal.st_one, Hyperreal.st_ofReal,
        Hyperreal.st_neg, Hyperreal.st_add, Hyperreal.st_sub,
        Hyperreal.st_mul, Hyperreal.st_pow
      ]
      try simp (discharger := inf_zero) only [
        Hyperreal.st_eq_zero_of_infinitesimal
      ]
      try nsa_ring
    ))

/-- `r_order` assists with basic `R` and `*ℝ` order & absolute-value monotonicity steps. -/
syntax "r_order" : tactic
macro_rules
  | `(tactic| r_order) =>
    `(tactic| (
      first
      | assumption
      | exact R.le_refl _
      | exact Hyperreal.le_refl _
      | exact R.zero_lt_one
      | exact Hyperreal.eps_pos
      | (apply R.add_le_add <;> r_order)
      | (apply R.add_lt_add <;> r_order)
      | (apply R.mul_nonneg <;> r_order)
      | (apply R.mul_pos <;> r_order)
      | (apply Hyperreal.add_le_add <;> r_order)
      | (apply Hyperreal.add_lt_add <;> r_order)
      | (apply Hyperreal.mul_nonneg <;> r_order)
      | (apply Hyperreal.mul_pos <;> r_order)
      | exact R.rabs_nonneg _
      | exact Hyperreal.habs_nonneg _
    ))


/-- `nsa_linarith_step` performs basic linear arithmetic / order monotonicity steps on `R` and `*ℝ`. -/
syntax "nsa_linarith_step" : tactic
macro_rules
  | `(tactic| nsa_linarith_step) => `(tactic| r_order)

-- Quick tactic sanity tests
example (a b c d : *ℝ) : (a + b) * (c + d) = a * c + a * d + b * c + b * d := by nsa_ring
example (x dx : *ℝ) : (x + dx) ^ 2 - x ^ 2 = (x + x) * dx + dx ^ 2 := by nsa_ring
example (a b : R) (dx : *ℝ) (hdx : Hyperreal.Infinitesimal dx) :
    Hyperreal.Infinitesimal (Hyperreal.ofReal a * dx + Hyperreal.ofReal b * (dx * dx)) := by inf_zero
example (a : R) (dx : *ℝ) (hdx : Hyperreal.Infinitesimal dx) :
    Hyperreal.ofReal a + dx ≈ Hyperreal.ofReal a := by inf_close
example (a : R) (dx : *ℝ) (hdx : Hyperreal.Infinitesimal dx) :
    Hyperreal.st (Hyperreal.ofReal a + dx) = a := by st_calc
example (x y : *ℝ) (hx : Hyperreal.Finite x) (hy : Hyperreal.Finite y)
    (dx : *ℝ) (hdx : Hyperreal.Infinitesimal dx) :
    Hyperreal.st (x * y + dx) = Hyperreal.st x * Hyperreal.st y := by st_calc

end PureNSA

-- ============================================================================
-- Part 8: Real Completeness (Supremum, Monotone Convergence, Nested Intervals)
-- ============================================================================

namespace PureNSA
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

-- ============================================================================
-- Part 9: Hypernaturals *ℕ, NSA Sequence Limits, IVT & EVT
-- ============================================================================

namespace PureNSA

def HypNatEquiv (f g : Nat → Nat) : Prop :=
  Ultrafilter.U (fun k => f k = g k)

theorem hypNatEquiv_refl (f : Nat → Nat) : HypNatEquiv f f :=
  Ultrafilter.U_upward Ultrafilter.U_univ_mem (fun _ _ => rfl)

theorem hypNatEquiv_symm {f g : Nat → Nat} (h : HypNatEquiv f g) : HypNatEquiv g f :=
  Ultrafilter.U_upward h (fun _ hk => hk.symm)

theorem hypNatEquiv_trans {f g h : Nat → Nat} (h1 : HypNatEquiv f g) (h2 : HypNatEquiv g h) :
    HypNatEquiv f h :=
  Ultrafilter.U_upward (Ultrafilter.U_inter h1 h2) (fun _ ⟨hfg, hgh⟩ => hfg.trans hgh)

instance instHypNatSetoid : Setoid (Nat → Nat) where
  r := HypNatEquiv
  iseqv := ⟨hypNatEquiv_refl, hypNatEquiv_symm, hypNatEquiv_trans⟩

def Hypernat : Type := Quotient instHypNatSetoid

namespace Hypernat

private theorem sound {f g : Nat → Nat} (h : HypNatEquiv f g) :
    (Quotient.mk' f : Hypernat) = Quotient.mk' g :=
  Quotient.sound h

def mk (f : Nat → Nat) : Hypernat := Quotient.mk' f
def ofNat (n : Nat) : Hypernat := mk (fun _ => n)
def omega : Hypernat := mk (fun k => k)

private theorem lt_resp_aux {f₁ f₂ g₁ g₂ : Nat → Nat}
    (hf : HypNatEquiv f₁ f₂) (hg : HypNatEquiv g₁ g₂)
    (h : Ultrafilter.U (fun k => f₁ k < g₁ k)) :
    Ultrafilter.U (fun k => f₂ k < g₂ k) :=
  Ultrafilter.U_upward (Ultrafilter.U_inter (Ultrafilter.U_inter hf hg) h)
    (fun _ ⟨⟨hfe, hge⟩, hlt⟩ => hfe ▸ hge ▸ hlt)

def lt : Hypernat → Hypernat → Prop :=
  Quotient.lift₂ (fun f g => Ultrafilter.U (fun k => f k < g k))
    (fun _ _ _ _ hf hg => propext ⟨lt_resp_aux hf hg, lt_resp_aux (hypNatEquiv_symm hf) (hypNatEquiv_symm hg)⟩)

def IsInfinite (N : Hypernat) : Prop :=
  ∀ n : Nat, lt (ofNat n) N

theorem omega_isInfinite : IsInfinite omega := by
  intro n
  change Ultrafilter.U (fun k => n < k)
  exact Ultrafilter.U_cofinite ⟨n + 1, fun k hk => by omega⟩

end Hypernat

namespace Hyperreal

private theorem seqExt_resp {s : Nat → R} {f g : Nat → Nat} (h : HypNatEquiv f g) :
    HypEquiv (fun k => s (f k)) (fun k => s (g k)) :=
  Ultrafilter.U_upward h (fun _ hk => congrArg s hk)

/-- Ultrafilter extension of a real sequence `s : Nat → R` evaluated at `N : Hypernat`. -/
def seqExt (s : Nat → R) : Hypernat → *ℝ :=
  Quotient.lift (fun f => mk (fun k => s (f k)))
    (fun _ _ h => sound (seqExt_resp h))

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
    apply sound
    exact Ultrafilter.U_upward h0 (fun k hk => (R.rabs_of_nonneg hk).symm)
  · have hlt : mk g < 0 := not_le.mp h0
    rw [habs_of_neg hlt]
    apply sound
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
    (fun _ _ h => sound (Ultrafilter.U_upward h (fun _ hk => congrArg f hk)))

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
      apply sound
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
    (fun _ _ h => sound (hyperRiemannSum_resp f a b h))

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
    apply sound
    exact Ultrafilter.U_upward Ultrafilter.U_univ_mem (fun k _ => riemannSum_add f g a b (φ k))

theorem hyperRiemannSum_smul (c : R) (f : R → R) (a b : R) (N : Hypernat) :
    hyperRiemannSum (fun x => c * f x) a b N =
      ofReal c * hyperRiemannSum f a b N := by
  induction N using Quotient.ind with
  | _ φ =>
    change mk (fun k => riemannSum (fun x => c * f x) a b (φ k)) =
      mk (fun k => c * riemannSum f a b (φ k))
    apply sound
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
    apply sound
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
