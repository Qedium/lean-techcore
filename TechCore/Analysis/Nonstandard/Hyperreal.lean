/-
  TechCore.Analysis.Nonstandard.Hyperreal
  Hyperreal ordered field *ℝ = (Nat → R) / ~_𝒰, positive infinitesimal ε,
  Infinitesimal, Finite, x ≈ y, Standard Part Theorem st, algebraic helpers,
  and manual NSA tactics (`finite_tac`, `inf_zero`, `inf_close`, `st_calc`, and
  `*ℝ` extensions of `nsa_ring` and `r_order`).
-/
import TechCore.Analysis.Nonstandard.Reals
import TechCore.Analysis.Nonstandard.Ultrafilter

set_option autoImplicit false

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


end Hyperreal
end PureNSA

namespace PureNSA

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


-- Extend `nsa_ring` and `r_order` with `*ℝ` support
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
