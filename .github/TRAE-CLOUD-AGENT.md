# Trae Cloud Agent Continuous-Queue Playbook (`Qedium/lean-techcore`)

Trae Cloud automatically loads root [AGENTS.md](../AGENTS.md) at session start, but **does not execute desktop-only IDE hook scripts**. Cloud runs rely on this playbook for self-discipline, backed by `scripts/verify_ssot.py`, GitHub Actions CI, and `pr-governance`.

## 1. Continuous Multi-Issue Queue (GOV-01 §7)

1. **Sync fresh `origin/main` before every issue**: run `git fetch origin main` and branch cleanly from `origin/main` (using an org auto-merge allowlisted prefix such as `fix/<topic>`, `feat/<topic>`, `docs/<topic>`, `chore/<topic>`, `refactor/<topic>`, `perf/<topic>`, or `test/<topic>`; **never use `agent/`**, which `auto-merge` skips). Never stack a second issue onto a previous PR branch.
2. **Inspect and auto-skip ineligible issues**: check targets with `gh issue list` / `gh issue view` and automatically skip any issue that:
   - carries `status:deferred`;
   - already has an open PR;
   - already has an active `status:in-progress` claim on another lane;
   - carries human-gate labels (`review:deep`, `impact:tcb`, `human:architecture`, `needs-human-review`) or requires editing protected paths (`.github/workflows/**`, `scripts/verify_*.py`, `lean-toolchain`, `lakefile.toml`) without explicit maintainer authorization.
3. **Claim and isolate scope**: apply your lane label (`lane:agent-1..4`) and `status:in-progress` before coding. Strictly follow **1 issue = 1 branch = 1 PR**, never push directly to `main`, and never create a root `TODO.md`.

## 2. Kernel Invariants & Local Gates

1. **Pure-kernel invariants**: zero `sorry`, `admit`, `native_decide`, or custom `axiom` (strictly `[propext, Classical.choice, Quot.sound]`, pure `Init` with zero Mathlib); never weaken `TechCore/SpecCheck.lean`.
2. **Run local gates before committing**:
   ```bash
   python3 scripts/verify_ssot.py
   python3 -m unittest discover -s scripts -v
   ```
   When editing Lean files (and `lake` is installed in the container), also run `lake build`, `lake env lean TechCore/SpecCheck.lean`, and `lake env lean TechCore/Audit.lean`.
3. **Bilingual PR format**:
   - Single-scope English Conventional Commits title (no commas or `*`);
   - Place `<details><summary>简体中文</summary>...</details>` before English `## Summary`, include `Closes #<N>`, and check off `- [x]` items in `## Verification`.
4. **Draft-PR-first, green-before-ready**:
   - Open PRs as Draft first via `gh pr create --draft` (**mandatory** whenever `lake` is unavailable locally or changes rely on remote CI such as `lake build`, `nanoda` independent kernel replay, or cross-module refactors);
   - Let GitHub Actions run while in Draft and monitor via `gh pr checks`: if remote CI fails, push fixes in place on the Draft branch instead of exposing noisy red PRs, triggering premature auto-merge, or churning `ci-refresh-open-prs`;
   - Run `gh pr ready` (and `gh pr merge --auto --squash` when supported) only after all required checks are green and no human-gate blockers apply; if blocked on human review or `allow-gate-edit`, keep the PR in Draft and report clearly.

## 3. Queue Continuation & Stop Conditions

- **Do not stop idle after 1 PR**: once the Draft PR is open, local gates are green, and the working tree is clean, do not block the queue waiting on remote CI—immediately return to fresh `origin/main` and claim the next eligible issue (unless the user explicitly asked for single-PR mode). Never promote a Draft PR to Ready before required checks pass.
- **When to stop and summarize**: stop only when the queue is drained or all remaining issues are skipped/blocked. Before reporting, re-check all Draft PRs opened in the run, promote green ones via `gh pr ready` (and `--auto --squash` when eligible), leave still-running or failing ones in Draft, and report each PR URL, status (Ready / Draft), skip reasons, and local gate results.
