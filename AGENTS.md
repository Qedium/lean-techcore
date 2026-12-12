# AGENTS.md — `Qedium/lean-techcore`

## Core Invariants

1. **Toolchain & Zero Dependencies**: Target `leanprover/lean4:v4.36.0` with pure `Init` only (zero Mathlib, zero external Lake dependencies).
2. **Soundness & Zero Warnings**: Every PR must pass `lake build` with zero warnings, static scan (`0 sorry`, `0 admit`, `0` custom `axiom`), and `lake env lean TechCore/Audit.lean` (all audited theorems strictly within `[propext, Classical.choice, Quot.sound]`).
3. **GitHub Actions Node 24 & SHA Pinning**:
   - GitHub Actions runners have deprecated Node.js 20 ([changelog](https://github.blog/changelog/2025-09-19-deprecation-of-node-20-on-github-actions-runners/)).
   - **Never** use Node 20 action versions such as `actions/checkout@v4`. Always use Node 24-native actions pinned to full 40-character commit SHAs (e.g. `actions/checkout@3d3c42e5aac5ba805825da76410c181273ba90b1 # v7`).
4. **Bilingual Docs**: Keep `README.md` and `README.zh-CN.md` 1:1 aligned.
