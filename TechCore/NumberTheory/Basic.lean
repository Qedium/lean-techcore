/-
  TechCore.NumberTheory.Basic
  Pure-Init elementary number theory over `Nat` and `Int`:
  divisibility, GCD & Bézout's identity, primality, Euclid's lemma,
  Euclid's theorem (infinitely many primes), and modular congruence.
-/

set_option autoImplicit false

namespace TechCore
namespace NumberTheory

-- ============================================================================
-- Divisibility over Nat
-- ============================================================================

theorem dvd_refl (a : Nat) : a ∣ a := ⟨1, (Nat.mul_one a).symm⟩

theorem dvd_trans {a b c : Nat} (h1 : a ∣ b) (h2 : b ∣ c) : a ∣ c := by
  obtain ⟨k1, hk1⟩ := h1
  obtain ⟨k2, hk2⟩ := h2
  exact ⟨k1 * k2, by rw [hk2, hk1, Nat.mul_assoc]⟩

theorem dvd_add {a b c : Nat} (h1 : a ∣ b) (h2 : a ∣ c) : a ∣ b + c := by
  obtain ⟨k1, hk1⟩ := h1
  obtain ⟨k2, hk2⟩ := h2
  exact ⟨k1 + k2, by rw [hk1, hk2, Nat.mul_add]⟩

theorem dvd_sub {a b c : Nat} (h1 : a ∣ b) (h2 : a ∣ c) : a ∣ b - c := by
  obtain ⟨k1, hk1⟩ := h1
  obtain ⟨k2, hk2⟩ := h2
  exact ⟨k1 - k2, by rw [hk1, hk2, Nat.mul_sub]⟩

theorem dvd_mul_right (a b : Nat) : a ∣ a * b := ⟨b, rfl⟩

theorem dvd_mul_left (a b : Nat) : b ∣ a * b := ⟨a, Nat.mul_comm a b⟩

theorem dvd_antisymm {a b : Nat} (h1 : a ∣ b) (h2 : b ∣ a) : a = b := by
  obtain ⟨k1, hk1⟩ := h1
  obtain ⟨k2, hk2⟩ := h2
  by_cases ha : a = 0
  · subst ha; simpa using hk1.symm
  · have hmul : a * (k1 * k2) = a * 1 := by
      rw [Nat.mul_one, ← Nat.mul_assoc, ← hk1, ← hk2]
    have h12 : k1 * k2 = 1 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ha) hmul
    have hk1_eq : k1 = 1 := Nat.eq_one_of_mul_eq_one_right h12
    rw [hk1, hk1_eq, Nat.mul_one]

-- ============================================================================
-- GCD & Bézout's Identity (pure-Init extended Euclidean algorithm)
-- ============================================================================

theorem gcd_dvd_left (a b : Nat) : Nat.gcd a b ∣ a := Nat.gcd_dvd_left a b

theorem gcd_dvd_right (a b : Nat) : Nat.gcd a b ∣ b := Nat.gcd_dvd_right a b

theorem dvd_gcd {d a b : Nat} (ha : d ∣ a) (hb : d ∣ b) : d ∣ Nat.gcd a b :=
  Nat.dvd_gcd ha hb

/-- Extended Euclidean algorithm returning `(x, y)` such that `gcd a b = x * a + y * b`. -/
def bezoutPair : Nat → Nat → Int × Int
  | 0, _ => (0, 1)
  | a + 1, b =>
    let p := bezoutPair (b % (a + 1)) (a + 1)
    (p.2 - (b / (a + 1) : Int) * p.1, p.1)
termination_by a _ => a
decreasing_by
  exact Nat.mod_lt b (Nat.succ_pos a)

theorem bezoutPair_spec (a b : Nat) :
    (Nat.gcd a b : Int) = (bezoutPair a b).1 * a + (bezoutPair a b).2 * b := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    cases a with
    | zero =>
      simp [bezoutPair]
    | succ a' =>
      have hmod_lt : b % (a' + 1) < a' + 1 := Nat.mod_lt b (Nat.succ_pos a')
      have hrec := ih (b % (a' + 1)) hmod_lt (a' + 1)
      have hgcd : Nat.gcd (a' + 1) b = Nat.gcd (b % (a' + 1)) (a' + 1) :=
        Nat.gcd_rec (a' + 1) b
      rw [hgcd, hrec]
      have hbp : bezoutPair (a' + 1) b =
          let p := bezoutPair (b % (a' + 1)) (a' + 1)
          (p.2 - (b / (a' + 1) : Int) * p.1, p.1) := by
        rw [bezoutPair]
      rw [hbp]
      let p := bezoutPair (b % (a' + 1)) (a' + 1)
      change p.1 * ↑(b % (a' + 1)) + p.2 * ↑(a' + 1) =
        (p.2 - (b / (a' + 1) : Int) * p.1) * ↑(a' + 1) + p.1 * ↑b
      have hr : ((b % (a' + 1) : Nat) : Int) =
          (b : Int) - (b / (a' + 1) : Int) * ((a' + 1 : Nat) : Int) := by
        have h := Nat.div_add_mod b (a' + 1)
        have h' : ((a' + 1 : Nat) : Int) * ((b / (a' + 1) : Nat) : Int) +
            ((b % (a' + 1) : Nat) : Int) = (b : Int) := by exact_mod_cast h
        rw [Int.natCast_ediv, Int.mul_comm, Int.natCast_add, Int.natCast_one] at h'
        rw [Int.natCast_add, Int.natCast_one]
        omega
      rw [hr]
      have h1 : (p.2 - (b / (a' + 1) : Int) * p.1) * ((a' + 1 : Nat) : Int) =
          p.2 * ((a' + 1 : Nat) : Int) - ((b / (a' + 1) : Int) * p.1) * ((a' + 1 : Nat) : Int) :=
        Int.sub_mul _ _ _
      have h2 : p.1 * ((b : Int) - (b / (a' + 1) : Int) * ((a' + 1 : Nat) : Int)) =
          p.1 * (b : Int) - p.1 * ((b / (a' + 1) : Int) * ((a' + 1 : Nat) : Int)) :=
        Int.mul_sub _ _ _
      have h3 : ((b / (a' + 1) : Int) * p.1) * ((a' + 1 : Nat) : Int) =
          p.1 * ((b / (a' + 1) : Int) * ((a' + 1 : Nat) : Int)) := by
        rw [Int.mul_assoc, Int.mul_left_comm (b / (a' + 1) : Int) p.1 ((a' + 1 : Nat) : Int)]
      rw [h1, h2, h3]
      omega

/-- Bézout's identity over `Int`: `gcd a b = x * a + y * b` for some integers `x, y`. -/
theorem bezout (a b : Nat) : ∃ x y : Int, (Nat.gcd a b : Int) = x * a + y * b :=
  ⟨(bezoutPair a b).1, (bezoutPair a b).2, bezoutPair_spec a b⟩

-- ============================================================================
-- Primality, Euclid's Lemma, Infinitely Many Primes
-- ============================================================================

/-- Elementary primality predicate over `Nat`. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem isPrime_two : IsPrime 2 := by
  refine ⟨Nat.le_refl 2, fun d hd => ?_⟩
  have hle : d ≤ 2 := Nat.le_of_dvd (by decide) hd
  have hpos : 0 < d := by
    apply Classical.byContradiction
    intro hz
    have hd0 : d = 0 := by omega
    subst hd0
    obtain ⟨k, hk⟩ := hd
    omega
  omega

/-- Every `n ≥ 2` has a prime divisor. -/
theorem exists_prime_dvd (n : Nat) : 2 ≤ n → ∃ p : Nat, IsPrime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hp : IsPrime n
    · exact ⟨n, hp, dvd_refl n⟩
    · have hex : ∃ d : Nat, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
        apply Classical.byContradiction
        intro hno
        apply hp
        refine ⟨hn, fun d hd => ?_⟩
        by_cases h1 : d = 1
        · exact Or.inl h1
        · by_cases hn' : d = n
          · exact Or.inr hn'
          · exact False.elim (hno ⟨d, hd, h1, hn'⟩)
      obtain ⟨d, hd, hd1, hdn⟩ := hex
      have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hd
      have hd_pos : 0 < d := by
        apply Classical.byContradiction
        intro hz
        have hd0 : d = 0 := by omega
        subst hd0
        obtain ⟨k, hk⟩ := hd
        omega
      have hd_lt : d < n := Nat.lt_of_le_of_ne hd_le hdn
      have hd_ge : 2 ≤ d := by omega
      obtain ⟨p, hp_prime, hp_dvd⟩ := ih d hd_lt hd_ge
      exact ⟨p, hp_prime, dvd_trans hp_dvd hd⟩

/-- Euclid's Lemma: if a prime divides a product `a * b`, it divides `a` or `b`. -/
theorem euclid_lemma {p a b : Nat} (hp : IsPrime p) (hdvd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases hpa : p ∣ a
  · exact Or.inl hpa
  · right
    have hgcd_dvd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
    have hgcd_eq : Nat.gcd p a = 1 := by
      rcases hp.2 (Nat.gcd p a) hgcd_dvd with h1 | hpeq
      · exact h1
      · exfalso
        apply hpa
        rw [← hpeq]
        exact Nat.gcd_dvd_right p a
    obtain ⟨x, y, hxy⟩ := bezout p a
    rw [hgcd_eq] at hxy
    obtain ⟨k0, hk0⟩ := hdvd
    have h1 : (p : Int) ∣ (a * b : Int) := ⟨(k0 : Int), by exact_mod_cast hk0⟩
    have h2 : (p : Int) ∣ (p : Int) * (x * b) := ⟨x * b, rfl⟩
    have h3 : (p : Int) ∣ (a * b : Int) * y := by
      obtain ⟨k, hk⟩ := h1
      exact ⟨k * y, by rw [hk, Int.mul_assoc]⟩
    have hb_int : (p : Int) ∣ (b : Int) := by
      have heq : (b : Int) = (p : Int) * (x * b) + (a * b : Int) * y := by
        have hmul := congrArg (fun t : Int => t * (b : Int)) hxy
        change (1 : Int) * (b : Int) = (x * (p : Int) + y * (a : Int)) * (b : Int) at hmul
        rw [Int.one_mul, Int.add_mul,
            Int.mul_assoc x (p : Int) (b : Int),
            Int.mul_left_comm x (p : Int) (b : Int),
            Int.mul_assoc y (a : Int) (b : Int),
            Int.mul_comm y ((a : Int) * (b : Int))] at hmul
        exact hmul
      rw [heq]
      exact Int.dvd_add h2 h3
    obtain ⟨k, hk⟩ := hb_int
    refine ⟨k.toNat, ?_⟩
    have hk_nonneg : 0 ≤ k := by
      apply Classical.byContradiction
      intro hneg
      have hp_pos : (0 : Int) < p := by
        have := hp.1
        omega
      have hneg' : k < 0 := Int.lt_of_not_ge hneg
      have hprod : (p : Int) * k < 0 := Int.mul_neg_of_pos_of_neg hp_pos hneg'
      have hb_nn : (0 : Int) ≤ (b : Int) := Int.natCast_nonneg b
      rw [hk] at hb_nn
      exact Int.not_lt_of_ge hb_nn hprod
    have hcast : (b : Int) = ((p * k.toNat : Nat) : Int) := by
      rw [Int.natCast_mul, Int.toNat_of_nonneg hk_nonneg, hk]
    exact Int.ofNat.inj hcast

private def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

private theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ k ih => exact Nat.mul_pos (Nat.succ_pos k) ih

private theorem dvd_fact {k n : Nat} (hk1 : 1 ≤ k) (hkn : k ≤ n) : k ∣ fact n := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases heq : k = m + 1
    · subst heq
      exact dvd_mul_right (m + 1) (fact m)
    · exact dvd_trans (ih (by omega)) (dvd_mul_left (m + 1) (fact m))

/-- Euclid's Theorem: there are infinitely many prime numbers. -/
theorem infinitely_many_primes (n : Nat) : ∃ p : Nat, n < p ∧ IsPrime p := by
  have hge : 2 ≤ fact n + 1 := by
    have := fact_pos n
    omega
  obtain ⟨p, hp, hpdvd⟩ := exists_prime_dvd (fact n + 1) hge
  refine ⟨p, ?_, hp⟩
  apply Classical.byContradiction
  intro hle
  have hpn : p ≤ n := Nat.le_of_not_lt hle
  have hpf : p ∣ fact n := dvd_fact (by have := hp.1; omega) hpn
  have hp1 : p ∣ 1 := by
    have := dvd_sub hpdvd hpf
    simpa using this
  have : p ≤ 1 := Nat.le_of_dvd (by decide) hp1
  have := hp.1
  omega

-- ============================================================================
-- Modular Congruence
-- ============================================================================

/-- Modular congruence: `a ≡ b (mod m)` iff `m ∣ (a - b)`. -/
def CongrMod (m : Nat) (a b : Int) : Prop :=
  (m : Int) ∣ (a - b)

theorem congrMod_refl (m : Nat) (a : Int) : CongrMod m a a := by
  refine ⟨0, ?_⟩
  omega

theorem congrMod_symm {m : Nat} {a b : Int} (h : CongrMod m a b) : CongrMod m b a := by
  obtain ⟨k, hk⟩ := h
  refine ⟨-k, ?_⟩
  rw [Int.mul_neg, ← hk]
  omega

theorem congrMod_trans {m : Nat} {a b c : Int} (h1 : CongrMod m a b) (h2 : CongrMod m b c) :
    CongrMod m a c := by
  obtain ⟨k1, hk1⟩ := h1
  obtain ⟨k2, hk2⟩ := h2
  refine ⟨k1 + k2, ?_⟩
  rw [Int.mul_add]
  omega

def congrModSetoid (m : Nat) : Setoid Int where
  r := CongrMod m
  iseqv := ⟨congrMod_refl m, congrMod_symm, congrMod_trans⟩

theorem congrMod_add {m : Nat} {a₁ b₁ a₂ b₂ : Int}
    (h1 : CongrMod m a₁ b₁) (h2 : CongrMod m a₂ b₂) :
    CongrMod m (a₁ + a₂) (b₁ + b₂) := by
  obtain ⟨k1, hk1⟩ := h1
  obtain ⟨k2, hk2⟩ := h2
  refine ⟨k1 + k2, ?_⟩
  rw [Int.mul_add]
  omega

theorem congrMod_neg {m : Nat} {a b : Int} (h : CongrMod m a b) :
    CongrMod m (-a) (-b) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨-k, ?_⟩
  rw [Int.mul_neg, ← hk]
  omega

theorem congrMod_sub {m : Nat} {a₁ b₁ a₂ b₂ : Int}
    (h1 : CongrMod m a₁ b₁) (h2 : CongrMod m a₂ b₂) :
    CongrMod m (a₁ - a₂) (b₁ - b₂) :=
  congrMod_add h1 (congrMod_neg h2)

theorem congrMod_mul {m : Nat} {a₁ b₁ a₂ b₂ : Int}
    (h1 : CongrMod m a₁ b₁) (h2 : CongrMod m a₂ b₂) :
    CongrMod m (a₁ * a₂) (b₁ * b₂) := by
  obtain ⟨k1, hk1⟩ := h1
  obtain ⟨k2, hk2⟩ := h2
  refine ⟨k1 * a₂ + b₁ * k2, ?_⟩
  have heq : a₁ * a₂ - b₁ * b₂ = (a₁ - b₁) * a₂ + b₁ * (a₂ - b₂) := by
    rw [Int.sub_mul, Int.mul_sub]
    omega
  rw [heq, hk1, hk2, Int.mul_add, Int.mul_assoc, Int.mul_left_comm (m : Int) k1 a₂,
      Int.mul_left_comm (m : Int) b₁ k2]

end NumberTheory
end TechCore
