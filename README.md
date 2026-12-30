# lean-techcore

[简体中文](README.zh-CN.md) | English

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25445877.svg)](https://doi.org/10.5281/zenodo.25445877)

A **zero-Mathlib, pure-`Init`, zero-custom-axiom** undergraduate mathematics, nonstandard analysis, and lightweight automation tactics foundation library for **Lean 4.36.0**, designed to be compact enough for **browser `wasm32`** runtimes while remaining 100% standard on desktop Lean.

## Highlights & Verified Metrics

| Metric | Value |
| --- | --- |
| Lean Toolchain | `leanprover/lean4:v4.36.0` |
| External Dependencies | None (pure Lean 4 `Init` only, zero Mathlib) |
| Core Modules | `TechCore/Analysis/Nonstandard.lean` (re-export barrel), `TechCore/Analysis/Nonstandard/Rationals.lean`, `TechCore/Analysis/Nonstandard/Reals.lean`, `TechCore/Analysis/Nonstandard/Ultrafilter.lean`, `TechCore/Analysis/Nonstandard/Hyperreal.lean`, `TechCore/Analysis/Nonstandard/Hypernat.lean`, `TechCore/Analysis/Nonstandard/Calculus.lean`, `TechCore/Analysis/Nonstandard/InternalTransfer.lean`, `TechCore/Analysis/Nonstandard/Topology.lean`, `TechCore/Analysis/Nonstandard/SContinuity.lean`, `TechCore/Analysis/Nonstandard/Loeb.lean`, `TechCore/Analysis/Nonstandard/Suite.lean`, `TechCore/Analysis/ClassicalBridge.lean`, `TechCore/Algebra/Basic.lean`, `TechCore/LinearAlgebra/Basic.lean`, `TechCore/NumberTheory/Basic.lean`, `TechCore/Topology/Metric.lean`, `TechCore/Probability/Finite.lean`, `TechCore/Undergrad.lean`, `TechCore/Tactic/Ring.lean`, `TechCore/Tactic/Linarith.lean`, `TechCore/Tactic/NormNum.lean`, `TechCore/Tactic/FieldSimp.lean`, `TechCore/Tactic.lean`, `TechCore/Audit.lean`, `TechCore/SpecCheck.lean` |
| Compiled `.olean` Footprint | ~18.3 MiB (`wasm32`-friendly) |
| Axiom Audit (83 Core Theorems) | Strictly `[propext, Classical.choice, Quot.sound]` — zero `sorry`, zero custom `axiom` |
| Independent Kernel Replay | Verified via `lean4export` + Rust `nanoda` (`.github/workflows/independent-kernel.yml`) |

## Modules Included (v0.2.0)

- **Foundations & Full Nonstandard Analysis Suite (`PureNSA`)**:
  - Constructive rationals `Q`, Cauchy/Dedekind-complete reals `R`, Zorn-constructed non-principal ultrafilter `U`, hyperreal field `*ℝ`, infinitesimal `ε`, standard part map `st`, and nonstandard calculus (sequence limits, IVT, EVT, differentiation, Rolle, MVT, hyperfinite Riemann integration, FTC);
  - **Internal Sets, Overspill & Transfer (`InternalTransfer.lean`)**: Internal subsets of `*ℕ`/`*ℝ`, internal induction, Overspill & Underspill principles, Robinson's Sequential Lemma, and core Transfer Principle lemmas;
  - **Nonstandard Topology (`Topology.lean`)**: Monads, Galaxies, halo arithmetic, nonstandard open/closed characterizations, Robinson's compactness theorem, and single-infinite-index Bolzano-Weierstrass;
  - **S-Continuity, Hyperfinite Series & Loeb Pre-Measure (`SContinuity.lean`, `Loeb.lean`)**: Standard shadow continuity, nonstandard Cauchy tail criterion for series, 1st/2nd-order Taylor expansions, and hyperfinite counting measure / Loeb pre-measure.
- **Zero-Mathlib Lightweight Automation Tactics (`TechCore/Tactic/`)**:
  - Reflective commutative ring normalizer (`tc_ring`, `tc_ring_nf`), denominator-clearing field simplifier (`tc_field_simp`), Fourier-Motzkin linear inequality solver (`tc_linarith`), kernel-checked numeric evaluator (`tc_norm_num`), and positivity prover (`tc_positivity`) over `Nat`, `Int`, `PureNSA.Q`, `PureNSA.R`, and `*ℝ` — strictly zero `native_decide`.
- **Undergraduate Mathematics Core (`TechCore/Undergrad.lean`)**:
  - **Classical `ε-δ` Bridge (`ClassicalBridge.lean`)**: Full bidirectional equivalence between classical Weierstrass continuity/derivatives and nonstandard formulations;
  - **Abstract Algebra (`TechCore/Algebra/Basic.lean`)**: `TCMonoid`, `TCGroup`, `TCAbelianGroup`, `TCRing`, `TCCommRing`, `TCField`, homomorphisms, kernels, and instances for `Int`, `PureNSA.Q`, `PureNSA.R`;
  - **Linear Algebra (`TechCore/LinearAlgebra/Basic.lean`)**: Vector spaces, linear maps, `Mat2` (`det_mul`, adjugate, invertibility) and `Mat3` (`det_id`, `det_transpose`);
  - **Number Theory (`TechCore/NumberTheory/Basic.lean`)**: Divisibility, GCD, Bézout's identity, Euclid's lemma, infinitude of primes, and modular congruence arithmetic;
  - **Metric Topology (`TechCore/Topology/Metric.lean`)**: Metric spaces, open/closed sets, `ε-δ` vs. open-preimage continuity equivalence, Cauchy sequences, and completeness of `PureNSA.R`;
  - **Finite Probability (`TechCore/Probability/Finite.lean`)**: Finite probability spaces, complement/inclusion-exclusion laws, conditional probability, Bayes' theorem, linearity of expectation, and Markov's inequality.

## Local Build, SSOT & Axiom Audit

```bash
python3 scripts/verify_ssot.py
python3 -m unittest discover -s scripts
lake build
lake env lean TechCore/SpecCheck.lean
lake env lean TechCore/Audit.lean
```

Governance metadata is tracked in `formalization.yaml` and enforced in `.github/workflows/ci.yml` alongside `AGENTS.md`. Adversarial doc and governance reviews mount the shared [Qedium Doc Tavern v5.0](https://github.com/Qedium/.github/blob/main/governance/doc-tavern/README.md) pointer and domain expert pack ([Qedium tavern-experts.md](https://github.com/Qedium/.github/blob/main/.github/tavern-experts.md), `D1`–`D6`), with **`D4` Lean 4 Pure-Kernel & Mathematical Statement Fidelity Auditor** covering `lean-techcore`; public review transcripts are archived in [Doc Tavern Local Archive](https://github.com/Qedium/lean-init-ide/blob/main/docs/governance/doc-tavern/INDEX.md).

## Roadmap

- Package `TechCore` as a `wasm32` / `wasm64` on-demand extension bundle via `Qedium/lean4-wasm` for instant browser loading in `Qedium/lean-init-ide`.
- Expand `TechCore` with multivariate calculus, elementary ODEs, and deeper Loeb measure constructions.

## License

Dual-licensed under [Apache-2.0](LICENSE) and [MulanPSL-2.0](LICENSE-MULAN).
