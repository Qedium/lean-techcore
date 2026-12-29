# AGENTS.md — `Qedium/lean-techcore`

This repository provides a **zero-Mathlib, pure-`Init`, zero-custom-axiom** undergraduate mathematics & tactics foundation library for **Lean 4.36.0**. All governance rules below are enforced mechanically by `scripts/verify_ssot.py`, `.github/workflows/pr-governance.yml`, `scripts/ci_router.py`, `TechCore/SpecCheck.lean`, `TechCore/Audit.lean`, and GitHub Actions CI.

## 1. Core Invariants

1. **Toolchain & Zero External Dependencies**:
   - Target `leanprover/lean4:v4.36.0` (single source of truth in `lean-toolchain`).
   - Pure `Init` only: **zero Mathlib**, **zero external Lake dependencies** (`lake-manifest.json` must remain empty of external packages), keeping `.olean` size compact for browser `wasm32` runtimes and fast independent-kernel replay.
2. **Soundness, Zero `sorry`, & Axiom Whitelist**:
   - **Never** use `sorry`, `admit`, `native_decide` (`Lean.ofReduceBool` / `Lean.trustCompiler`), or custom `axiom` declarations anywhere in `TechCore.lean` or `TechCore/**/*.lean`.
   - Every PR must pass `lake build` with **zero warnings**, static scan (`0 sorry`, `0 admit`, `0 native_decide`, `0` custom `axiom`), and `lake env lean TechCore/Audit.lean` (all audited theorems strictly within `[propext, Classical.choice, Quot.sound]`).
3. **Specification Lock (`TechCore/SpecCheck.lean`)**:
   - `TechCore/SpecCheck.lean` locks the exact type signatures of all core exported theorems and definitions.
   - **Never** weaken a lock in `TechCore/SpecCheck.lean` to make a proof or refactor pass.
4. **Independent Kernel Replay (`nanoda`)**:
   - `.github/workflows/independent-kernel.yml` exports `TechCore` via `lean4export` and replays every proof term through the independent Rust type-checker **`nanoda`**.
5. **Bidirectional SSOT Coupling (`scripts/verify_ssot.py`)**:
   - `lean-toolchain` ⇄ `formalization.yaml` (`toolchain.lean`) ⇄ `README.md` & `README.zh-CN.md`
   - `TechCore.lean` & `TechCore/**/*.lean` modules ⇄ `formalization.yaml` (`modules:`) ⇄ `README.md` & `README.zh-CN.md`
   - `formalization.yaml` (`alignment.statements`) ⇄ `TechCore/Audit.lean` ⇄ `TechCore/SpecCheck.lean`
   - Core CI workflows & scripts ⇄ `formalization.yaml`
6. **GitHub Actions Node 24 & SHA Pinning**:
   - GitHub Actions runners have deprecated Node.js 20.
   - **Never** use Node 20 action versions (such as `actions/checkout@v4`). Always use Node 24-native actions pinned to full 40-char (SHA-1) or 64-char (SHA-256) commit SHAs (e.g. `actions/checkout@3d3c42e5aac5ba805825da76410c181273ba90b1 # v7`), enforced by `scripts/verify_ssot.py` and the org-level [Qedium/.github](https://github.com/Qedium/.github) `pr-governance` action (`.github/workflows/pr-governance.yml`).
7. **Bilingual Documentation**:
   - Keep `README.md` and `README.zh-CN.md` 1:1 aligned.

## 2. Local Verification Gate

Run all gates locally before opening or updating a PR:

```bash
python3 scripts/verify_ssot.py
python3 -m unittest discover -s scripts -v
lake build
lake env lean TechCore/SpecCheck.lean
lake env lean TechCore/Audit.lean
```

## 3. Governance, CI Routing, PR Diff Bot & 4-Lane Agent Workflow

1. **4-Lane Concurrent Agent Workflow (`lane:agent-1..4`)**:
   - Up to four concurrent agent workstreams may run in parallel on isolated branches/worktrees, tagged with `lane:agent-1`, `lane:agent-2`, `lane:agent-3`, or `lane:agent-4`.
   - Keep lane scopes disjoint (avoid concurrent edits to `TechCore/SpecCheck.lean`, `formalization.yaml`, or `.github/ci-routes.json` across active lanes) and rebase/sync cleanly before entering the Merge Queue.
   - **Trae Cloud Continuous Queue**: Before starting a Trae Cloud session, read [.github/TRAE-CLOUD-AGENT.md](.github/TRAE-CLOUD-AGENT.md) (defaults to GOV-01 §7 continuous multi-issue queue until drained, forbids root `TODO.md`, and relies on doc self-discipline + GitHub Actions CI since desktop-only IDE hooks do not execute in Trae Cloud).
2. **PR Governance Gate (`.github/workflows/pr-governance.yml` → `Qedium/.github/.github/actions/pr-governance`)**:
   - Enforces English Conventional Commits PR titles, bilingual PR descriptions (`## 简体中文` or `<details><summary>简体中文</summary>` placed before `## Summary`, non-empty Chinese and English prose), and a `## Verification` checklist with at least one checked `- [x]` item.
   - **Exemptions**: `dependabot[bot]` PRs and maintainer-approved PRs labeled `human:fast-track` bypass the bilingual body & checklist gate (while Actions SHA pinning and CI checks still apply).
3. **Zero-LLM L1/L2/L3 Lean PR Diff Bot (`.github/workflows/pr-diff-summary.yml` + `.github/workflows/pr-diff-comment.yml`)**:
   - Zero-checkout pure-API control-plane architecture ([Qedium/.github](https://github.com/Qedium/.github) reusable workflow `_reusable-pr-comment.yml`): Stage 1 (`PR Diff Summary`, read-only `pull_request`) acts as a zero-checkout no-op trigger; Stage 2 (`PR Diff Commenter`, `workflow_run` with zero PR checkout) resolves the PR from `workflow_run.head_sha` via the GitHub API, validates the `<!-- qedium-pr-summary -->` marker, upserts the sticky PR comment, and syncs allowlisted labels:
     - **Review tier**: `review:fast` (docs/tests only, zero spec/TCB hit, no test drop), `review:standard` (proof-body-only or internal edits), `review:deep` (any `impact:spec`, `impact:tcb`, or Python test count drop).
     - **Impact tags**: `impact:spec` (L1: `TechCore/SpecCheck.lean`, `formalization.yaml`, or `theorem`/`def`/`structure` declarations in `TechCore/**/*.lean`), `impact:tcb` (L2: `sorry`/`admit`/`native_decide`/`axiom` additions, or edits to `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, `.github/workflows/**`, `.github/ci-routes.json`, or non-test `scripts/**`).
4. **Fail-Closed CI Manifest Router (`.github/ci-routes.json`, `scripts/ci_router.py`) & Merge Queue (`merge_group`)**:
   - `.github/ci-routes.json` (schema `qedium-ci-routes-v1`) declares all known top-level paths and CI lanes (`governance` always runs; `lean_kernel` runs on Lean/SSOT/toolchain changes).
   - **Fail-closed guarantee**: any non-`pull_request` event (`push`, `merge_group`, `workflow_dispatch`), missing diff bounds, unknown top-level path, or edit to `.github/ci-routes.json` / `.github/workflows/**` enables **all** lanes.
   - **Merge Queue readiness**: both `.github/workflows/ci.yml` and `.github/workflows/independent-kernel.yml` trigger on `merge_group` and set `cancel-in-progress: ${{ github.event_name == 'pull_request' }}` so Merge Queue runs are never canceled. Step-level routing in `.github/workflows/ci.yml` skips heavy `elan`/`lake build` steps on docs-only PRs while keeping the required `build-and-audit` check green.

## 4. Git & PR Hygiene

- Stage files explicitly by name (`git add <file> ...`); never use `git add -A`, `git add .`, or `git commit -a`.
- Keep scratch files, logs, and temporary outputs in `/tmp`, never inside the repository.

## 5. Doc Tavern v5.0（组织通用内核 + Qedium 领域专家包 `D1`–`D6`）

- **Org Control Plane (SSOT)**: This repository mounts the shared organization-level **Doc Tavern v5.0** pointer at [Qedium/.github/governance/doc-tavern/README.md](https://github.com/Qedium/.github/blob/main/governance/doc-tavern/README.md) (universal core `00`–`12`) and its domain expert pack [Qedium tavern-experts.md](https://github.com/Qedium/.github/blob/main/.github/tavern-experts.md) (`D1`–`D6`). **Do not duplicate persona prompt files into `lean-techcore`.**
- **`lean-techcore` Relevant Domain Expert**: On top of `00` Dispatch Router + `07` Fact-Checker, activate **`D4` Lean 4 Pure-Kernel & Mathematical Statement Fidelity Auditor** (auditing zero `sorry` / `admit` / `native_decide`, zero unapproved custom axioms strictly within `[propext, Classical.choice, Quot.sound]`, `TechCore/Audit.lean`, `TechCore/SpecCheck.lean`, independent `nanoda` replay, `lean-toolchain` / `formalization.yaml` alignment, and zero-Mathlib pure `Init` compactness for `Qedium/lean-init-ide`).
- **Local Archive**: Completed roundtable transcripts and decision records are archived in [Doc Tavern Local Archive](https://github.com/Qedium/lean-init-ide/blob/main/docs/governance/doc-tavern/INDEX.md). **Do not post machine logs or Doc Tavern entries to GitHub Discussions.**
