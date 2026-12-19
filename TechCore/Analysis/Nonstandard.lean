/-
  TechCore.Analysis.Nonstandard — Re-export barrel
  End-to-end Undergraduate Non-Standard Analysis Library & Manual Tactics
  (Pure Lean 4.36.0, Init-only, zero sorry, zero custom axioms).

  Submodules:
    - TechCore.Analysis.Nonstandard.Rationals   : Ordered field Q and algebraic helpers
    - TechCore.Analysis.Nonstandard.Reals       : Cauchy reals R, algebraic helpers, completeness (no Ultrafilter/Hyperreal dep)
    - TechCore.Analysis.Nonstandard.Ultrafilter : Zorn's Lemma & non-principal ultrafilter 𝒰 on Nat
    - TechCore.Analysis.Nonstandard.Hyperreal   : Hyperreals *ℝ, infinitesimal ε, standard part st, NSA tactics
    - TechCore.Analysis.Nonstandard.Hypernat    : Hypernaturals *ℕ and infinite hypernaturals
    - TechCore.Analysis.Nonstandard.Calculus    : NSA continuity, sequence limits, IVT/EVT, diff & int calculus, FTC
-/
import TechCore.Analysis.Nonstandard.Rationals
import TechCore.Analysis.Nonstandard.Reals
import TechCore.Analysis.Nonstandard.Ultrafilter
import TechCore.Analysis.Nonstandard.Hyperreal
import TechCore.Analysis.Nonstandard.Hypernat
import TechCore.Analysis.Nonstandard.Calculus
