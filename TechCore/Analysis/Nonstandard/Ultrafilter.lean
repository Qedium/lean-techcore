/-
  TechCore.Analysis.Nonstandard.Ultrafilter
  Pure Lean 4.36.0 (Init-only, zero imports, zero sorry, zero custom axioms)
  Zorn's Lemma and non-principal ultrafilter 𝒰 on Nat (from Classical.choice).
-/

set_option autoImplicit false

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
