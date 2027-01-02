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

theorem one_dvd (a : Nat) : 1 ∣ a := ⟨a, (Nat.one_mul a).symm⟩

theorem dvd_zero (a : Nat) : a ∣ 0 := ⟨0, (Nat.mul_zero a).symm⟩

theorem zero_dvd {a : Nat} : 0 ∣ a ↔ a = 0 := by
  constructor
  · rintro ⟨k, hk⟩
    simpa using hk
  · rintro rfl
    exact dvd_zero 0

theorem dvd_one {a : Nat} : a ∣ 1 ↔ a = 1 := by
  constructor
  · rintro ⟨k, hk⟩
    exact Nat.eq_one_of_mul_eq_one_right hk.symm
  · rintro rfl
    exact dvd_refl 1

theorem dvd_mul_of_dvd_left {a b c : Nat} (h : a ∣ b) : a ∣ b * c :=
  dvd_trans h (dvd_mul_right b c)

theorem dvd_mul_of_dvd_right {a b c : Nat} (h : a ∣ c) : a ∣ b * c :=
  dvd_trans h (dvd_mul_left b c)

theorem mul_dvd_mul {a b c d : Nat} (h1 : a ∣ b) (h2 : c ∣ d) : a * c ∣ b * d := by
  obtain ⟨k1, hk1⟩ := h1
  obtain ⟨k2, hk2⟩ := h2
  refine ⟨k1 * k2, ?_⟩
  rw [hk1, hk2]
  simp only [Nat.mul_assoc]
  rw [Nat.mul_left_comm k1 c k2]

theorem dvd_add_mul_left {a b c : Nat} (h1 : a ∣ b) (h2 : a ∣ c) (x y : Nat) :
    a ∣ x * b + y * c :=
  dvd_add (dvd_mul_of_dvd_right h1) (dvd_mul_of_dvd_right h2)

theorem dvd_add_iff_right {a b c : Nat} (h : a ∣ b) : a ∣ b + c ↔ a ∣ c := by
  constructor
  · intro hbc
    have := dvd_sub hbc h
    simpa [Nat.add_sub_cancel_left] using this
  · exact dvd_add h

theorem dvd_add_iff_left {a b c : Nat} (h : a ∣ c) : a ∣ b + c ↔ a ∣ b := by
  rw [Nat.add_comm]
  exact dvd_add_iff_right h

theorem dvd_pow {a b : Nat} (h : a ∣ b) {n : Nat} (hn : n ≠ 0) : a ∣ b ^ n := by
  cases n with
  | zero => exact absurd rfl hn
  | succ k =>
    rw [Nat.pow_succ]
    exact dvd_mul_of_dvd_right h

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

theorem gcd_comm (a b : Nat) : Nat.gcd a b = Nat.gcd b a :=
  Nat.gcd_comm a b

theorem gcd_assoc (a b c : Nat) :
    Nat.gcd (Nat.gcd a b) c = Nat.gcd a (Nat.gcd b c) :=
  Nat.gcd_assoc a b c

theorem gcd_self (a : Nat) : Nat.gcd a a = a :=
  Nat.gcd_self a

theorem gcd_zero_left (a : Nat) : Nat.gcd 0 a = a :=
  Nat.gcd_zero_left a

theorem gcd_zero_right (a : Nat) : Nat.gcd a 0 = a :=
  Nat.gcd_zero_right a

theorem gcd_one_left (a : Nat) : Nat.gcd 1 a = 1 :=
  Nat.gcd_one_left a

theorem gcd_one_right (a : Nat) : Nat.gcd a 1 = 1 :=
  Nat.gcd_one_right a

theorem dvd_gcd_iff {d a b : Nat} : d ∣ Nat.gcd a b ↔ d ∣ a ∧ d ∣ b :=
  ⟨fun h => ⟨dvd_trans h (gcd_dvd_left a b), dvd_trans h (gcd_dvd_right a b)⟩,
   fun ⟨ha, hb⟩ => dvd_gcd ha hb⟩

theorem gcd_eq_left_iff_dvd {a b : Nat} : Nat.gcd a b = a ↔ a ∣ b := by
  constructor
  · intro h
    rw [← h]
    exact gcd_dvd_right a b
  · intro h
    exact dvd_antisymm (gcd_dvd_left a b) (dvd_gcd (dvd_refl a) h)

theorem gcd_eq_right_iff_dvd {a b : Nat} : Nat.gcd a b = b ↔ b ∣ a := by
  rw [gcd_comm]
  exact gcd_eq_left_iff_dvd

theorem gcd_pos_of_pos_left {a b : Nat} (ha : 0 < a) : 0 < Nat.gcd a b :=
  Nat.gcd_pos_of_pos_left b ha

theorem gcd_pos_of_pos_right {a b : Nat} (hb : 0 < b) : 0 < Nat.gcd a b :=
  Nat.gcd_pos_of_pos_right a hb

theorem gcd_mul_left (c a b : Nat) :
    Nat.gcd (c * a) (c * b) = c * Nat.gcd a b :=
  Nat.gcd_mul_left c a b

theorem gcd_mul_right (a b c : Nat) :
    Nat.gcd (a * c) (b * c) = Nat.gcd a b * c :=
  Nat.gcd_mul_right a c b

theorem gcd_dvd_int_linear_comb (a b : Nat) (x y : Int) :
    (Nat.gcd a b : Int) ∣ x * (a : Int) + y * (b : Int) := by
  obtain ⟨ka, hka⟩ := gcd_dvd_left a b
  obtain ⟨kb, hkb⟩ := gcd_dvd_right a b
  refine ⟨x * (ka : Int) + y * (kb : Int), ?_⟩
  have hka' : (a : Int) = (Nat.gcd a b : Int) * (ka : Int) := by exact_mod_cast hka
  have hkb' : (b : Int) = (Nat.gcd a b : Int) * (kb : Int) := by exact_mod_cast hkb
  rw [hka', hkb', Int.mul_add, Int.mul_left_comm x, Int.mul_left_comm y]

-- ============================================================================
-- Coprimality over Nat
-- ============================================================================

theorem coprime_iff_gcd_eq_one {a b : Nat} : Nat.Coprime a b ↔ Nat.gcd a b = 1 :=
  Iff.rfl

theorem coprime_symm {a b : Nat} (h : Nat.Coprime a b) : Nat.Coprime b a :=
  h.symm

theorem coprime_one_left (a : Nat) : Nat.Coprime 1 a :=
  Nat.coprime_one_left a

theorem coprime_one_right (a : Nat) : Nat.Coprime a 1 :=
  Nat.coprime_one_right a

theorem coprime_self_iff {a : Nat} : Nat.Coprime a a ↔ a = 1 := by
  rw [coprime_iff_gcd_eq_one, gcd_self]

/-- A pair of naturals is coprime iff `1` is an integer linear combination of them. -/
theorem coprime_iff_bezout {a b : Nat} :
    Nat.Coprime a b ↔ ∃ x y : Int, x * (a : Int) + y * (b : Int) = 1 := by
  constructor
  · intro h
    obtain ⟨x, y, hxy⟩ := bezout a b
    rw [coprime_iff_gcd_eq_one.mp h] at hxy
    exact ⟨x, y, hxy.symm⟩
  · rintro ⟨x, y, hxy⟩
    have hdvd : (Nat.gcd a b : Int) ∣ (1 : Int) := by
      rw [← hxy]
      exact gcd_dvd_int_linear_comb a b x y
    obtain ⟨k, hk⟩ := hdvd
    have hg : Nat.gcd a b ∣ 1 := by
      refine ⟨k.toNat, ?_⟩
      have hk_nn : 0 ≤ k := by
        apply Classical.byContradiction
        intro hneg
        have hneg' : k < 0 := Int.lt_of_not_ge hneg
        have hpos : (0 : Int) < (Nat.gcd a b : Int) := by
          apply Classical.byContradiction
          intro hle
          have h0 : (Nat.gcd a b : Int) = 0 := by omega
          rw [h0, Int.zero_mul] at hk
          omega
        have hprod : (Nat.gcd a b : Int) * k < 0 := Int.mul_neg_of_pos_of_neg hpos hneg'
        omega
      have hcast : (1 : Int) = ((Nat.gcd a b * k.toNat : Nat) : Int) := by
        rw [Int.natCast_mul, Int.toNat_of_nonneg hk_nn, ← hk]
      exact Int.ofNat.inj hcast
    exact coprime_iff_gcd_eq_one.mpr (dvd_one.mp hg)

/-- Generalized Euclid's lemma: if `gcd a b = 1` and `a ∣ b * c`, then `a ∣ c`. -/
theorem coprime_dvd_of_dvd_mul_left {a b c : Nat}
    (h : Nat.Coprime a b) (hdvd : a ∣ b * c) : a ∣ c := by
  obtain ⟨x, y, hxy⟩ := coprime_iff_bezout.mp h
  obtain ⟨k0, hk0⟩ := hdvd
  have hc_int : (a : Int) ∣ (c : Int) := by
    have heq : (c : Int) = (a : Int) * (x * (c : Int)) + ((b * c : Nat) : Int) * y := by
      have hmul := congrArg (fun t : Int => t * (c : Int)) hxy
      rw [Int.one_mul, Int.add_mul,
          Int.mul_assoc x (a : Int) (c : Int),
          Int.mul_left_comm x (a : Int) (c : Int),
          Int.mul_assoc y (b : Int) (c : Int),
          Int.mul_comm y ((b : Int) * (c : Int)),
          ← Int.natCast_mul] at hmul
      exact hmul.symm
    rw [heq]
    have h1 : (a : Int) ∣ (a : Int) * (x * (c : Int)) := ⟨x * (c : Int), rfl⟩
    have h2 : (a : Int) ∣ ((b * c : Nat) : Int) * y := by
      refine ⟨(k0 : Int) * y, ?_⟩
      have hk0' : ((b * c : Nat) : Int) = (a : Int) * (k0 : Int) := by exact_mod_cast hk0
      rw [hk0', Int.mul_assoc]
    exact Int.dvd_add h1 h2
  obtain ⟨k, hk⟩ := hc_int
  by_cases ha : a = 0
  · subst ha
    have hc0 : c = 0 := by simpa using hk
    subst hc0
    exact dvd_zero 0
  · have ha_pos : (0 : Int) < (a : Int) := by
      have := Nat.pos_of_ne_zero ha
      omega
    have hk_nn : 0 ≤ k := by
      apply Classical.byContradiction
      intro hneg
      have hprod : (a : Int) * k < 0 := Int.mul_neg_of_pos_of_neg ha_pos (Int.lt_of_not_ge hneg)
      have hc_nn : (0 : Int) ≤ (c : Int) := Int.natCast_nonneg c
      rw [hk] at hc_nn
      exact Int.not_lt_of_ge hc_nn hprod
    refine ⟨k.toNat, ?_⟩
    have hcast : (c : Int) = ((a * k.toNat : Nat) : Int) := by
      rw [Int.natCast_mul, Int.toNat_of_nonneg hk_nn, hk]
    exact Int.ofNat.inj hcast

theorem coprime_dvd_of_dvd_mul_right {a b c : Nat}
    (h : Nat.Coprime a c) (hdvd : a ∣ b * c) : a ∣ b := by
  rw [Nat.mul_comm] at hdvd
  exact coprime_dvd_of_dvd_mul_left h hdvd

theorem coprime_mul_of_coprime {a b c : Nat}
    (hab : Nat.Coprime a b) (hac : Nat.Coprime a c) : Nat.Coprime a (b * c) :=
  Nat.Coprime.mul_right hab hac

theorem mul_dvd_of_coprime_dvd {a b c : Nat}
    (hab : Nat.Coprime a b) (ha : a ∣ c) (hb : b ∣ c) : a * b ∣ c := by
  obtain ⟨k, hk⟩ := ha
  rw [hk] at hb
  have hbk : b ∣ k := coprime_dvd_of_dvd_mul_left hab.symm hb
  obtain ⟨m, hm⟩ := hbk
  refine ⟨m, ?_⟩
  rw [hk, hm, Nat.mul_assoc]

theorem gcd_div_coprime {a b : Nat} (h : 0 < Nat.gcd a b) :
    Nat.Coprime (a / Nat.gcd a b) (b / Nat.gcd a b) := by
  rw [coprime_iff_gcd_eq_one]
  let g := Nat.gcd a b
  have ha : g * (a / g) = a := Nat.mul_div_cancel' (gcd_dvd_left a b)
  have hb : g * (b / g) = b := Nat.mul_div_cancel' (gcd_dvd_right a b)
  have hmul : g * Nat.gcd (a / g) (b / g) = g * 1 := by
    rw [← gcd_mul_left, ha, hb, Nat.mul_one]
  exact Nat.eq_of_mul_eq_mul_left h hmul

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

theorem coprime_of_prime_not_dvd {p a : Nat} (hp : IsPrime p) (hndvd : ¬ p ∣ a) :
    Nat.Coprime p a := by
  rw [coprime_iff_gcd_eq_one]
  rcases hp.2 (Nat.gcd p a) (gcd_dvd_left p a) with h1 | hpeq
  · exact h1
  · exfalso
    apply hndvd
    rw [← hpeq]
    exact gcd_dvd_right p a

/-- Euclid's Lemma: if a prime divides a product `a * b`, it divides `a` or `b`. -/
theorem euclid_lemma {p a b : Nat} (hp : IsPrime p) (hdvd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases hpa : p ∣ a
  · exact Or.inl hpa
  · right
    exact coprime_dvd_of_dvd_mul_left (coprime_of_prime_not_dvd hp hpa) hdvd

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

theorem congrMod_zero_iff (a b : Int) : CongrMod 0 a b ↔ a = b := by
  constructor
  · rintro ⟨k, hk⟩
    omega
  · rintro rfl
    exact congrMod_refl 0 a

theorem congrMod_one (a b : Int) : CongrMod 1 a b :=
  ⟨a - b, by omega⟩

theorem congrMod_self_zero (m : Nat) : CongrMod m (m : Int) 0 :=
  ⟨1, by omega⟩

theorem congrMod_add_left (c : Int) {m : Nat} {a b : Int} (h : CongrMod m a b) :
    CongrMod m (c + a) (c + b) :=
  congrMod_add (congrMod_refl m c) h

theorem congrMod_add_right (c : Int) {m : Nat} {a b : Int} (h : CongrMod m a b) :
    CongrMod m (a + c) (b + c) :=
  congrMod_add h (congrMod_refl m c)

theorem congrMod_mul_left (c : Int) {m : Nat} {a b : Int} (h : CongrMod m a b) :
    CongrMod m (c * a) (c * b) :=
  congrMod_mul (congrMod_refl m c) h

theorem congrMod_mul_right (c : Int) {m : Nat} {a b : Int} (h : CongrMod m a b) :
    CongrMod m (a * c) (b * c) :=
  congrMod_mul h (congrMod_refl m c)

theorem congrMod_pow {m : Nat} {a b : Int} (h : CongrMod m a b) (n : Nat) :
    CongrMod m (a ^ n) (b ^ n) := by
  induction n with
  | zero =>
    rw [Int.pow_zero, Int.pow_zero]
    exact congrMod_refl m 1
  | succ k ih =>
    rw [Int.pow_succ, Int.pow_succ]
    exact congrMod_mul ih h

theorem congrMod_of_dvd {m d : Nat} {a b : Int} (hd : d ∣ m) (h : CongrMod m a b) :
    CongrMod d a b := by
  obtain ⟨k, hk⟩ := hd
  obtain ⟨q, hq⟩ := h
  refine ⟨(k : Int) * q, ?_⟩
  have hk' : (m : Int) = (d : Int) * (k : Int) := by exact_mod_cast hk
  rw [hq, hk', Int.mul_assoc]

theorem congrMod_emod (m : Nat) (a : Int) : CongrMod m (a % (m : Int)) a := by
  refine ⟨-(a / (m : Int)), ?_⟩
  have hdiv := Int.mul_ediv_add_emod a (m : Int)
  rw [Int.mul_neg]
  omega

theorem congrMod_iff_emod_eq (m : Nat) (a b : Int) :
    CongrMod m a b ↔ a % (m : Int) = b % (m : Int) := by
  constructor
  · rintro ⟨k, hk⟩
    have ha : a = b + (m : Int) * k := by omega
    rw [ha, Int.add_mul_emod_self_left]
  · intro h
    exact congrMod_trans (congrMod_symm (congrMod_emod m a))
      (h ▸ congrMod_emod m b)

/-- Cancellation modulo `m` when the factor `c` is coprime to `m`. -/
theorem congrMod_cancel_mul_left_of_coprime {m c : Nat} {a b : Int}
    (hcop : Nat.Coprime c m)
    (h : CongrMod m ((c : Int) * a) ((c : Int) * b)) :
    CongrMod m a b := by
  obtain ⟨x, y, hxy⟩ := coprime_iff_bezout.mp hcop
  obtain ⟨k, hk⟩ := h
  refine ⟨x * k + y * (a - b), ?_⟩
  have hsub : (c : Int) * (a - b) = (m : Int) * k := by
    rw [Int.mul_sub]
    exact hk
  calc
    a - b = 1 * (a - b) := (Int.one_mul _).symm
    _ = (x * (c : Int) + y * (m : Int)) * (a - b) := by rw [hxy]
    _ = x * ((c : Int) * (a - b)) + y * ((m : Int) * (a - b)) := by
      rw [Int.add_mul, Int.mul_assoc, Int.mul_assoc]
    _ = x * ((m : Int) * k) + y * ((m : Int) * (a - b)) := by rw [hsub]
    _ = (m : Int) * (x * k) + (m : Int) * (y * (a - b)) := by
      rw [Int.mul_left_comm x (m : Int) k, Int.mul_left_comm y (m : Int) (a - b)]
    _ = (m : Int) * (x * k + y * (a - b)) := (Int.mul_add _ _ _).symm

theorem congrMod_cancel_mul_right_of_coprime {m c : Nat} {a b : Int}
    (hcop : Nat.Coprime c m)
    (h : CongrMod m (a * (c : Int)) (b * (c : Int))) :
    CongrMod m a b := by
  rw [Int.mul_comm a (c : Int), Int.mul_comm b (c : Int)] at h
  exact congrMod_cancel_mul_left_of_coprime hcop h

/-- Every integer coprime to `m` has a multiplicative inverse modulo `m`. -/
theorem congrMod_exists_mul_inv_of_coprime {m c : Nat} (hcop : Nat.Coprime c m) :
    ∃ x : Int, CongrMod m ((c : Int) * x) 1 := by
  obtain ⟨x, y, hxy⟩ := coprime_iff_bezout.mp hcop
  refine ⟨x, -y, ?_⟩
  rw [Int.mul_neg]
  rw [Int.mul_comm x (c : Int), Int.mul_comm y (m : Int)] at hxy
  omega

end NumberTheory
end TechCore
