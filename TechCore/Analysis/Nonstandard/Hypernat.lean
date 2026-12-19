/-
  TechCore.Analysis.Nonstandard.Hypernat
  Hypernaturals *ℕ = (Nat → Nat) / ~_𝒰 and infinite hypernaturals.
-/
import TechCore.Analysis.Nonstandard.Hyperreal

set_option autoImplicit false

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

end PureNSA
