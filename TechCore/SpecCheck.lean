import TechCore

/-!
# `TechCore.SpecCheck` — Read-only definition lock and theorem signature lock

Compiled in CI with zero warnings.  Every `example` below fails to typecheck if any
core definition is weakened, abstracted, or altered, or if any proved theorem drifts
from its advertised statement.  Must contain zero `sorry`, `admit`, `native_decide`,
or custom `axiom`.
-/

namespace TechCore.SpecCheck

open PureNSA

/-! ## `PureNSA.Q` (Ordered Field of Rationals) -/

namespace QCheck

open PureNSA.Q

example : Q.half + Q.half = 1 := Q.half_add_half
example (q : Q) : ∃ n : Nat, q < Q.ofNat n := Q.archimedean q

end QCheck

/-! ## `PureNSA.R` (Cauchy-Complete Reals) -/

namespace RCheck

open PureNSA.R

example (r : R) : ∃ n : Nat, r < R.ofNat n := R.archimedean r

example (a b : Nat → Q)
    (hmono_a : ∀ n : Nat, a n ≤ a (n + 1))
    (hmono_b : ∀ n : Nat, b (n + 1) ≤ b n)
    (hle : ∀ n : Nat, a n ≤ b n)
    (hwidth : ∀ n : Nat, b (n + 1) - a (n + 1) = (b n - a n) * Q.half)
    (n : Nat) :
    R.ofQ (a n) ≤ R.ofBisection a b hmono_a hmono_b hle hwidth ∧
      R.ofBisection a b hmono_a hmono_b hle hwidth ≤ R.ofQ (b n) :=
  R.ofBisection_bounds a b hmono_a hmono_b hle hwidth n

example (S : R → Prop) (hne : ∃ x, S x) (hbdd : ∃ B, ∀ x : R, S x → x ≤ B) :
    ∃ s, (∀ x : R, S x → x ≤ s) ∧ ∀ u : R, (∀ x : R, S x → x ≤ u) → s ≤ u :=
  R.exists_lub S hne hbdd

example (s : Nat → R) (hmono : ∀ n : Nat, s n ≤ s (n + 1)) (hbdd : ∃ B, ∀ n : Nat, s n ≤ B) :
    ∃ L, R.SeqLim s L :=
  R.monotone_bounded_converges s hmono hbdd

example (a b : Nat → R)
    (ha : ∀ n : Nat, a n ≤ a (n + 1))
    (hb : ∀ n : Nat, b (n + 1) ≤ b n)
    (hab : ∀ n : Nat, a n ≤ b n) :
    ∃ c, ∀ n : Nat, a n ≤ c ∧ c ≤ b n :=
  R.nested_intervals a b ha hb hab

end RCheck

/-! ## `PureNSA.Hypernat` (Hypernatural Equivalence & Infinite Hypernaturals) -/

namespace HypNatCheck

open PureNSA

example (f : Nat → Nat) : HypNatEquiv f f := hypNatEquiv_refl f

example {f g : Nat → Nat} (h : HypNatEquiv f g) : HypNatEquiv g f :=
  hypNatEquiv_symm h

example {f g h : Nat → Nat} (h1 : HypNatEquiv f g) (h2 : HypNatEquiv g h) :
    HypNatEquiv f h :=
  hypNatEquiv_trans h1 h2

example : Hypernat.IsInfinite Hypernat.omega := Hypernat.omega_isInfinite

end HypNatCheck

/-! ## `PureNSA.Ultrafilter` (Zorn's Lemma & Non-Principal Ultrafilter) -/

namespace UltrafilterCheck

open PureNSA.Ultrafilter

example {α : Type} (S : (α → Prop) → Prop) (bot : α → Prop)
    (hbot : S bot)
    (hsub : ∀ X : α → Prop, S X → Subset bot X)
    (hchain : ∀ C : (α → Prop) → Prop,
      (∀ X : α → Prop, C X → S X) → IsChain C → S (chainSup bot C)) :
    ∃ M, S M ∧ ∀ X : α → Prop, S X → Subset M X → X = M :=
  zorn_subset S bot hbot hsub hchain

example (A : Nat → Prop) : U A ∨ U (fun n => ¬A n) :=
  U_ultra A

example :
    ∃ U : (Nat → Prop) → Prop,
      IsFilter U ∧ Subset Frechet U ∧ ∀ A : Nat → Prop, U A ∨ U (fun n => ¬ A n) :=
  exists_nonprincipal_ultrafilter

example : IsFilter U := U_isFilter

example {A : Nat → Prop} (h : ∃ N : Nat, ∀ n : Nat, N ≤ n → A n) : U A :=
  U_cofinite h

example (k : Nat) : ¬ U (fun n => n = k) := U_not_singleton k

end UltrafilterCheck

/-! ## `PureNSA.Hyperreal` (Infinitesimals, Standard Part, Calculus, Integration) -/

namespace HyperrealCheck

open PureNSA.Hyperreal

example : (0 : *ℝ) < eps := eps_pos
example (r : R) (hr : 0 < r) : eps < ofReal r := eps_lt_ofReal r hr
example (x : *ℝ) (hx : x.Finite) : ∃ r, x ≈ ofReal r := standardPart_exists x hx
example {x y : *ℝ} (hx : x.Finite) (hy : y.Finite) : (x + y).st = x.st + y.st := st_add hx hy
example {x y : *ℝ} (hx : x.Finite) (hy : y.Finite) : (x * y).st = x.st * y.st := st_mul hx hy
example {y : *ℝ} (hy : y.Finite) (hne : y.st ≠ 0) : y.inv.st = y.st.inv := st_inv hy hne
example {x y : *ℝ} (hx : x.Finite) (hy : y.Finite) (hne : y.st ≠ 0) :
    (x / y).st = x.st / y.st := st_div hx hy hne
example (r : R) : (ofReal r).st = r := st_ofReal r

example {f g : *ℝ → *ℝ} {a : *ℝ}
    (hf : NSAContinuousAt f (g a)) (hg : NSAContinuousAt g a) :
    NSAContinuousAt (fun x => f (g x)) a :=
  nsaContinuousAt_comp hg hf

example {f g : *ℝ → *ℝ} {a : *ℝ}
    (hf : NSAContinuousAt f a) (hg : NSAContinuousAt g a)
    (hfa : (f a).Finite) (hga : (g a).Finite) :
    NSAContinuousAt (fun x => f x * g x) a :=
  nsaContinuousAt_mul hfa hga hf hg

example (a : R) : HasNSADerivAt (fun x => x * x) (ofReal a) (a + a) :=
  hasNSADerivAt_sq a

example {s : Nat → R} {L₁ L₂ : R} (h1 : NSASeqLim s L₁) (h2 : NSASeqLim s L₂) : L₁ = L₂ :=
  nsaSeqLim_unique h1 h2

example {s t : Nat → R} {L M : R} (hs : NSASeqLim s L) (ht : NSASeqLim t M) :
    NSASeqLim (fun n => s n + t n) (L + M) :=
  nsaSeqLim_add hs ht

example {s t : Nat → R} {L M : R} (hs : NSASeqLim s L) (ht : NSASeqLim t M) :
    NSASeqLim (fun n => s n * t n) (L * M) :=
  nsaSeqLim_mul hs ht

example (s : Nat → R) (L : R) : NSASeqLim s L ↔ R.SeqLim s L :=
  nsaSeqLim_iff_seqLim s L

example (f : R → R) (a b : R) (hab : a < b)
    (hcont : ∀ r : R, a ≤ r → r ≤ b → NSAContinuousAt (starExt f) (ofReal r))
    (ha : f a ≤ 0) (hb : 0 ≤ f b) :
    ∃ c, a ≤ c ∧ c ≤ b ∧ f c = 0 :=
  nsa_ivt f a b hab hcont ha hb

example (f : R → R) (a b : R) (hab : a < b)
    (hcont : ∀ r : R, a ≤ r → r ≤ b → NSAContinuousAt (starExt f) (ofReal r)) :
    ∃ c, a ≤ c ∧ c ≤ b ∧ ∀ r : R, a ≤ r → r ≤ b → f r ≤ f c :=
  nsa_evt f a b hab hcont

example (f : R → R) (a b : R) (hab : a < b)
    (hcont : ∀ r : R, a ≤ r → r ≤ b → NSAContinuousAt (starExt f) (ofReal r)) :
    ∃ c, a ≤ c ∧ c ≤ b ∧ ∀ r : R, a ≤ r → r ≤ b → f c ≤ f r :=
  nsa_evt_min f a b hab hcont

example (c a : *ℝ) : HasNSADerivAt (fun _ => c) a 0 := hasNSADerivAt_const c a
example (a : *ℝ) : HasNSADerivAt (fun x => x) a 1 := hasNSADerivAt_id a

example {f g : *ℝ → *ℝ} {a : *ℝ} {L M : R}
    (hf_fin : ∀ dx : *ℝ, dx.Infinitesimal → dx ≠ 0 → ((f (a + dx) - f a) / dx).Finite)
    (hg_fin : ∀ dx : *ℝ, dx.Infinitesimal → dx ≠ 0 → ((g (a + dx) - g a) / dx).Finite)
    (hf : HasNSADerivAt f a L) (hg : HasNSADerivAt g a M) :
    HasNSADerivAt (fun x => f x + g x) a (L + M) :=
  hasNSADerivAt_add hf_fin hg_fin hf hg

example {f : *ℝ → *ℝ} {a : *ℝ} {c L : R}
    (hf_fin : ∀ dx : *ℝ, dx.Infinitesimal → dx ≠ 0 → ((f (a + dx) - f a) / dx).Finite)
    (hf : HasNSADerivAt f a L) :
    HasNSADerivAt (fun x => ofReal c * f x) a (c * L) :=
  hasNSADerivAt_smul hf_fin hf

example {f g : *ℝ → *ℝ} {a : *ℝ} {L M : R}
    (hfa : (f a).Finite) (hga : (g a).Finite)
    (hf_fin : ∀ dx : *ℝ, dx.Infinitesimal → dx ≠ 0 → ((f (a + dx) - f a) / dx).Finite)
    (hg_fin : ∀ dx : *ℝ, dx.Infinitesimal → dx ≠ 0 → ((g (a + dx) - g a) / dx).Finite)
    (hf : HasNSADerivAt f a L) (hg : HasNSADerivAt g a M) :
    HasNSADerivAt (fun x => f x * g x) a (L * (g a).st + (f a).st * M) :=
  hasNSADerivAt_mul hfa hga hf_fin hg_fin hf hg

example (a : R) (n : Nat) :
    HasNSADerivAt (fun x => x ^ n) (ofReal a) (R.ofNat n * a ^ (n - 1)) :=
  hasNSADerivAt_pow a n

example {f g : *ℝ → *ℝ} {a : *ℝ} {L M : R}
    (hfa : (f a).Finite) (hga : (g a).Finite) (hgst : (g a).st ≠ 0)
    (hf_fin : ∀ dx : *ℝ, dx.Infinitesimal → dx ≠ 0 → ((f (a + dx) - f a) / dx).Finite)
    (hg_fin : ∀ dx : *ℝ, dx.Infinitesimal → dx ≠ 0 → ((g (a + dx) - g a) / dx).Finite)
    (hf : HasNSADerivAt f a L) (hg : HasNSADerivAt g a M) :
    HasNSADerivAt (fun x => f x / g x) a ((L * (g a).st - (f a).st * M) / ((g a).st * (g a).st)) :=
  hasNSADerivAt_div hfa hga hgst hf_fin hg_fin hf hg

example {f g : *ℝ → *ℝ} {a : *ℝ} {L M : R}
    (hf_fin : ∀ dy : *ℝ, dy.Infinitesimal → dy ≠ 0 → ((f (g a + dy) - f (g a)) / dy).Finite)
    (hg_fin : ∀ dx : *ℝ, dx.Infinitesimal → dx ≠ 0 → ((g (a + dx) - g a) / dx).Finite)
    (hf : HasNSADerivAt f (g a) L) (hg : HasNSADerivAt g a M) :
    HasNSADerivAt (fun x => f (g x)) a (L * M) :=
  hasNSADerivAt_comp hf_fin hg_fin hf hg

example (f : R → R) (a b c L : R) (hac : a < c) (hcb : c < b)
    (hmax : ∀ x : R, a ≤ x → x ≤ b → f x ≤ f c)
    (hd : HasNSADerivAt (starExt f) (ofReal c) L) : L = 0 :=
  fermat_interior_extremum f a b c L hac hcb hmax hd

example (f : R → R) (a b : R) (hab : a < b) (heq : f a = f b)
    (hcont : ∀ r : R, a ≤ r → r ≤ b → NSAContinuousAt (starExt f) (ofReal r))
    (hdiff : ∀ c : R, a < c → c < b → ∃ L, HasNSADerivAt (starExt f) (ofReal c) L) :
    ∃ c, a < c ∧ c < b ∧ HasNSADerivAt (starExt f) (ofReal c) 0 :=
  nsa_rolle f a b hab heq hcont hdiff

example (f : R → R) (a b : R) (hab : a < b)
    (hcont : ∀ r : R, a ≤ r → r ≤ b → NSAContinuousAt (starExt f) (ofReal r))
    (hdiff : ∀ c : R, a < c → c < b → ∃ L, NSADiffAt (starExt f) (ofReal c) L) :
    ∃ c, a < c ∧ c < b ∧ HasNSADerivAt (starExt f) (ofReal c) ((f b - f a) / (b - a)) :=
  nsa_mvt f a b hab hcont hdiff

example (f : R → R) (a b : R)
    (hcont : ∀ r : R, a ≤ r → r ≤ b → NSAContinuousAt (starExt f) (ofReal r))
    (hpos : ∀ c : R, a < c → c < b → ∃ L, 0 < L ∧ NSADiffAt (starExt f) (ofReal c) L) :
    ∀ x y : R, a ≤ x → x < y → y ≤ b → f x < f y :=
  deriv_pos_mono f a b hcont hpos

example (f g : R → R) (a b Mf Mg : R) (hab : a ≤ b)
    (hf : ∀ x : R, a ≤ x → x ≤ b → (f x).rabs ≤ Mf)
    (hg : ∀ x : R, a ≤ x → x ≤ b → (g x).rabs ≤ Mg) :
    nsaIntegral (fun x => f x + g x) a b = nsaIntegral f a b + nsaIntegral g a b :=
  nsaIntegral_add f g a b Mf Mg hab hf hg

example (c : R) (f : R → R) (a b M : R) (hab : a ≤ b)
    (hf : ∀ x : R, a ≤ x → x ≤ b → (f x).rabs ≤ M) :
    nsaIntegral (fun x => c * f x) a b = c * nsaIntegral f a b :=
  nsaIntegral_smul c f a b M hab hf

example (c a b : R) : nsaIntegral (fun _ => c) a b = c * (b - a) :=
  nsaIntegral_const c a b

example (f : R → R) (a b : R) (hab : a ≤ b)
    (hcont : ∀ r : R, a ≤ r → r ≤ b → NSAContinuousAt (starExt f) (ofReal r)) :
    ∀ ε : R, 0 < ε →
      ∃ δ, 0 < δ ∧ ∀ x y : R, a ≤ x → x ≤ b → a ≤ y → y ≤ b →
        (x - y).rabs < δ → (f x - f y).rabs < ε :=
  nsa_uniform_cont_of_cont f a b hab hcont

example (F f : R → R) (a b : R) (hab : a < b)
    (hcontF : ∀ r : R, a ≤ r → r ≤ b → NSAContinuousAt (starExt F) (ofReal r))
    (hderiv : ∀ c : R, a < c → c < b → NSADiffAt (starExt F) (ofReal c) (f c))
    (hcontf : ∀ r : R, a ≤ r → r ≤ b → NSAContinuousAt (starExt f) (ofReal r)) :
    nsaIntegral f a b = F b - F a :=
  nsa_ftc F f a b hab hcontF hderiv hcontf

end HyperrealCheck


section V02ExpansionCheck

-- Automation Tactics
example {α : Type} [TechCore.Tactic.TCCommRing α] (env : Nat → α)
    (e₁ e₂ : TechCore.Tactic.RExpr) (h : e₁.normalize = e₂.normalize) :
    TechCore.Tactic.RExpr.eval env e₁ = TechCore.Tactic.RExpr.eval env e₂ :=
  TechCore.Tactic.RExpr.eq_of_normalize_eq env e₁ e₂ h

example (a b : PureNSA.R) :
    (a + b) ^ 3 = a ^ 3 + 3 * a ^ 2 * b + 3 * a * b ^ 2 + b ^ 3 :=
  TechCore.Tactic.Examples.ring_r_cube_expand a b

example {a b c : PureNSA.R} (h1 : a + b ≤ 4) (h2 : b + c ≤ 6) (h3 : a + c ≤ 8) :
    a + b + c ≤ 9 :=
  TechCore.Tactic.Examples.linarith_r_weighted h1 h2 h3

example : PureNSA.R.ofQ PureNSA.Q.half + PureNSA.R.ofQ PureNSA.Q.half = 1 :=
  TechCore.Tactic.Examples.norm_num_r_half

example (a : PureNSA.R) : 0 < a * a + 1 :=
  TechCore.Tactic.Examples.positivity_r_sq_add_one a

-- Classical ε-δ Bridge
example (f : PureNSA.R → PureNSA.R) (a : PureNSA.R) :
    PureNSA.ClassicalBridge.ClassicalContinuousAt f a ↔
      PureNSA.Hyperreal.NSAContinuousAt (PureNSA.Hyperreal.starExt f) (PureNSA.Hyperreal.ofReal a) :=
  PureNSA.ClassicalBridge.classicalContinuousAt_iff_nsaContinuousAt f a

example (f : PureNSA.R → PureNSA.R) (a L : PureNSA.R) :
    PureNSA.ClassicalBridge.HasClassicalDerivAt f a L ↔
      PureNSA.Hyperreal.NSADiffAt (PureNSA.Hyperreal.starExt f) (PureNSA.Hyperreal.ofReal a) L :=
  PureNSA.ClassicalBridge.hasClassicalDerivAt_iff_nsaDiffAt f a L

-- Undergraduate Core: Algebra, Linear Algebra, Number Theory, Topology, Probability
example {G : Type u} [TechCore.Algebra.TCGroup G] (a b : G) : (a * b)⁻¹ = b⁻¹ * a⁻¹ :=
  TechCore.Algebra.mul_inv_rev a b

example {G H : Type u} [TechCore.Algebra.TCGroup G] [TechCore.Algebra.TCGroup H]
    (f : TechCore.Algebra.GroupHom G H) :
    (∀ a b : G, f.toFun a = f.toFun b → a = b) ↔ ∀ a : G, f.ker a → a = 1 :=
  TechCore.Algebra.GroupHom.injective_iff_ker_trivial f

example {R : Type u} [TechCore.Algebra.TCCommRing R]
    (A B : TechCore.LinearAlgebra.Mat2 R) : (A.mul B).det = A.det * B.det :=
  TechCore.LinearAlgebra.Mat2.det_mul A B

example {K : Type u} [TechCore.Algebra.TCField K]
    {A : TechCore.LinearAlgebra.Mat2 K} (h : A.det ≠ 0) :
    A.mul A.inv = TechCore.LinearAlgebra.Mat2.id :=
  TechCore.LinearAlgebra.Mat2.mul_inv_of_det_ne_zero h

example (a b : Nat) : ∃ x y : Int, (a.gcd b : Int) = x * (a : Int) + y * (b : Int) :=
  TechCore.NumberTheory.bezout a b

example (n : Nat) : ∃ p, n < p ∧ TechCore.NumberTheory.IsPrime p :=
  TechCore.NumberTheory.infinitely_many_primes n

example {X : Type u} {Y : Type v}
    [TechCore.Topology.TCMetricSpace X] [TechCore.Topology.TCMetricSpace Y] (f : X → Y) :
    TechCore.Topology.MetricContinuous f ↔ TechCore.Topology.OpenPreimageContinuous f :=
  TechCore.Topology.metricContinuous_iff_openPreimage f

example : TechCore.Topology.IsComplete PureNSA.R :=
  TechCore.Topology.real_isComplete

example {n : Nat} (P : TechCore.Probability.FinProbSpace n)
    {A B : Fin n → Prop} (hA : P.prob A ≠ 0) (hB : P.prob B ≠ 0) :
    P.condProb A B = P.condProb B A * P.prob A / P.prob B :=
  TechCore.Probability.FinProbSpace.bayes_theorem P hA hB

example {n : Nat} (P : TechCore.Probability.FinProbSpace n)
    {X : Fin n → PureNSA.R} {a : PureNSA.R} (hX : ∀ i : Fin n, 0 ≤ X i) :
    (a * P.prob fun i => a ≤ X i) ≤ P.expect X :=
  TechCore.Probability.FinProbSpace.markov_ineq P hX

-- Full Nonstandard Analysis Suite
example (A : PureNSA.InternalTransfer.InternalNatSet)
    (h : ∀ n : Nat, PureNSA.InternalTransfer.memNatSet A (PureNSA.Hypernat.ofNat n)) :
    ∃ ω, ω.IsInfinite ∧ PureNSA.InternalTransfer.memNatSet A ω :=
  PureNSA.InternalTransfer.overspill_nat A h

example (A : PureNSA.InternalTransfer.InternalNatSet)
    (h : ∀ ω : PureNSA.Hypernat, ω.IsInfinite → PureNSA.InternalTransfer.memNatSet A ω) :
    ∃ n, PureNSA.InternalTransfer.memNatSet A (PureNSA.Hypernat.ofNat n) :=
  PureNSA.InternalTransfer.underspill_nat A h

example (a : PureNSA.InternalTransfer.InternalRealSeq)
    (h : ∀ n : Nat, (PureNSA.InternalTransfer.evalSeq a (PureNSA.Hypernat.ofNat n)).Infinitesimal) :
    ∃ ν, ν.IsInfinite ∧ ∀ k : PureNSA.Hypernat, k.hnat_le ν →
      (PureNSA.InternalTransfer.evalSeq a k).Infinitesimal :=
  PureNSA.InternalTransfer.robinson_sequential_lemma a h

example (S : PureNSA.R → Prop) :
    PureNSA.Topology.IsOpen S ↔
      ∀ x : PureNSA.R, S x → ∀ y : *ℝ, y ≈ PureNSA.Hyperreal.ofReal x →
        PureNSA.Topology.starSetExt S y :=
  PureNSA.Topology.isOpen_iff_monad_subset S

example (a b : PureNSA.R) (hab : a ≤ b) (x : *ℝ)
    (ha : PureNSA.Hyperreal.ofReal a ≤ x) (hb : x ≤ PureNSA.Hyperreal.ofReal b) :
    ∃ c, a ≤ c ∧ c ≤ b ∧ x ≈ PureNSA.Hyperreal.ofReal c :=
  PureNSA.Topology.robinson_compact_interval a b hab x ha hb

example (s : Nat → PureNSA.R) (hb : ∃ M, ∀ n : Nat, (s n).rabs ≤ M) :
    ∃ L,
      PureNSA.Hyperreal.seqExt s PureNSA.Hypernat.omega ≈ PureNSA.Hyperreal.ofReal L ∧
        ∀ ε : PureNSA.R, 0 < ε → ∀ N : Nat, ∃ n, N ≤ n ∧ (s n - L).rabs < ε :=
  PureNSA.Topology.nsa_bolzano_weierstrass s hb

example (f : PureNSA.SContinuity.InternalRealFun) (x : PureNSA.R)
    (hfin : (PureNSA.SContinuity.evalFun f (PureNSA.Hyperreal.ofReal x)).Finite)
    (hsc : PureNSA.SContinuity.SContinuousAt (PureNSA.SContinuity.evalFun f) (PureNSA.Hyperreal.ofReal x)) :
    PureNSA.SContinuity.ClassicalContinuousAt
      (fun y => (PureNSA.SContinuity.evalFun f (PureNSA.Hyperreal.ofReal y)).st) x :=
  PureNSA.SContinuity.shadow_continuousAt f x hfin hsc

example (a : Nat → PureNSA.R) :
    (∃ S, PureNSA.SContinuity.nsaSeriesConverges a S) ↔
      ∀ M N : PureNSA.Hypernat, M.IsInfinite → M.hnat_le N →
        (PureNSA.SContinuity.hyperfiniteSumIncl a M N).Infinitesimal :=
  PureNSA.SContinuity.nsaSeriesConverges_cauchy_iff a

example (Ω : PureNSA.Loeb.HyperfiniteSpace) {A B : PureNSA.Loeb.InternalEvent}
    (h : PureNSA.Loeb.eventDisjoint Ω A B) :
    PureNSA.Loeb.loebPreMeasure Ω (PureNSA.Loeb.eventUnion A B) =
      PureNSA.Loeb.loebPreMeasure Ω A + PureNSA.Loeb.loebPreMeasure Ω B :=
  PureNSA.Loeb.loebPreMeasure_add_disjoint Ω h


-- Tactic upgrades: *ℝ, symbolic pow, rational scalars, tc_ring_nf, tc_field_simp
example (a b : *ℝ) :
    (a + b) ^ 3 = a ^ 3 + 3 * a ^ 2 * b + 3 * a * b ^ 2 + b ^ 3 :=
  TechCore.Tactic.Examples.ring_hyp_cube_expand a b

example (x : PureNSA.R) (n : Nat) :
    x ^ (n + 1) + x ^ n * x = 2 * x ^ (n + 1) :=
  TechCore.Tactic.Examples.ring_r_pow_succ x n

example (x : PureNSA.R) : x / 2 + x / 3 = 5 * x / 6 :=
  TechCore.Tactic.Examples.ring_r_div_const_add x

example {a b c : PureNSA.R} (h : (a + b) * (a - b) = c) : a ^ 2 - b ^ 2 = c :=
  TechCore.Tactic.Examples.ring_nf_r_hyp h

example (x y a : PureNSA.R) :
    (x + y) / (a * a + 1) = x / (a * a + 1) + y / (a * a + 1) :=
  TechCore.Tactic.Examples.field_simp_r_sq_add_one x y a

example {a b c d : *ℝ} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b + c / d = (a * d + b * c) / (b * d) :=
  TechCore.Tactic.Examples.field_simp_hyp_add_frac hb hd

end V02ExpansionCheck


end TechCore.SpecCheck
