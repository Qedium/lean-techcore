# lean-techcore

[简体中文](README.zh-CN.md) | English

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25445877.svg)](https://doi.org/10.5281/zenodo.25445877)

A **zero-Mathlib, pure-`Init`, zero-custom-axiom** undergraduate mathematics & tactics foundation library for **Lean 4.36.0**, designed to be compact enough for **browser `wasm32`** runtimes while remaining 100% standard on desktop Lean.

## Highlights & Verified Metrics

| Metric | Value |
| --- | --- |
| Lean Toolchain | `leanprover/lean4:v4.36.0` |
| External Dependencies | None (pure Lean 4 `Init` only, zero Mathlib) |
| Core Modules | `TechCore/Analysis/Nonstandard.lean` (re-export barrel), `TechCore/Analysis/Nonstandard/Rationals.lean`, `TechCore/Analysis/Nonstandard/Reals.lean`, `TechCore/Analysis/Nonstandard/Ultrafilter.lean`, `TechCore/Analysis/Nonstandard/Hyperreal.lean`, `TechCore/Analysis/Nonstandard/Hypernat.lean`, `TechCore/Analysis/Nonstandard/Calculus.lean`, `TechCore/Audit.lean`, `TechCore/SpecCheck.lean` |
| Compiled `.olean` Footprint | ~5.64 MiB (`wasm32`-friendly) |
| Axiom Audit (51 Core Theorems) | Strictly `[propext, Classical.choice, Quot.sound]` — zero `sorry`, zero custom `axiom` |
| Independent Kernel Replay | Verified via `lean4export` + Rust `nanoda` (`.github/workflows/independent-kernel.yml`) |

## Modules Included (v0.1.0)

- **Foundations (`Q → R → Ultrafilter → *ℝ → st`)**: Constructive rationals `Q`, Cauchy/Dedekind-complete reals `R` (Archimedean property, LUB, monotone convergence, nested intervals), Zorn-constructed non-principal ultrafilter `U`, hyperreal field `*ℝ`, infinitesimal `ε`, and standard part map `st` (`st_add`, `st_mul`, `st_inv`, `st_div`).
- **7 Zero-Dependency Manual Tactics**: Lightweight custom tactics built directly on `Init` for algebraic & inequality reasoning without Mathlib's `ring`/`linarith` footprint.
- **Undergraduate Real & Nonstandard Calculus**:
  - Sequence limits (`nsaSeqLim_unique`, `nsaSeqLim_add`, `nsaSeqLim_mul`, and equivalence with classical `ε-N` limits `nsaSeqLim_iff_seqLim`);
  - Continuity, Intermediate Value Theorem (`nsa_ivt`), Extreme Value Theorem (`nsa_evt`, `nsa_evt_min`), and uniform continuity on compact intervals (`nsa_uniform_cont_of_cont`);
  - Full differentiation calculus (`const`, `id`, `add`, `smul`, `mul`, `pow`, `div`, chain rule `comp`), Fermat's interior extremum theorem, Rolle's theorem (`nsa_rolle`), Mean Value Theorem (`nsa_mvt`), and monotonicity (`deriv_pos_mono`);
  - Hyperfinite Riemann integration (`nsaIntegral_add`, `nsaIntegral_smul`, `nsaIntegral_const`) and the Fundamental Theorem of Calculus (`nsa_ftc`).

## Local Build, SSOT & Axiom Audit

```bash
python3 scripts/verify_ssot.py
python3 -m unittest discover -s scripts
lake build
lake env lean TechCore/SpecCheck.lean
lake env lean TechCore/Audit.lean
```

Governance metadata is tracked in `formalization.yaml` and enforced in `.github/workflows/ci.yml` alongside `AGENTS.md`. Adversarial doc and governance reviews mount the shared [Qedium Doc Tavern v5.0](https://github.com/Qedium/.github/blob/main/governance/doc-tavern/README.md) pointer and domain expert pack ([Qedium tavern-experts.md](https://github.com/Qedium/.github/blob/main/.github/tavern-experts.md), `D1`–`D6`), with **`D4` Lean 4 Pure-Kernel & Mathematical Statement Fidelity Auditor** covering `lean-techcore`; review records are archived locally in [Doc Tavern Local Archive](https://github.com/Qedium/lean-init-ide/blob/main/docs/governance/doc-tavern/INDEX.md) (never posted to Discussions).

## Roadmap

- Add classical Weierstrass `ε-δ` equivalence bridge theorems alongside the nonstandard formulations.
- Expand undergraduate core modules (linear algebra, elementary probability).
- Package `TechCore` as a `wasm32` extension bundle via `Qedium/lean4-wasm` for instant browser loading in `Qedium/lean-init-ide`.

## License

Dual-licensed under [Apache-2.0](LICENSE) and [MulanPSL-2.0](LICENSE-MULAN).
