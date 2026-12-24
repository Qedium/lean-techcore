#!/usr/bin/env python3
"""Zero-LLM L1/L2/L3 Lean Formalization PR Diff Engine for `Qedium/lean-techcore`.

Zero external dependencies. Analyzes a git diff (`--base-ref` .. `--head-ref`)
and produces:
- L1 (Theorem & Spec Surface): changes to `TechCore/SpecCheck.lean`,
  `TechCore/Audit.lean`, `formalization.yaml`, or net (multiset-canceled)
  `theorem`/`lemma`/`def`/`structure` declarations in `TechCore/**/*.lean` ->
  `impact:spec`.
- L2 (Kernel & TCB Boundary): additions of `sorry`, `admit`, `native_decide`,
  or `axiom` in `.lean` diffs, or edits to `lean-toolchain`, `lakefile.toml`,
  `lake-manifest.json`, `.github/workflows/**`, or non-test `scripts/**` ->
  `impact:tcb`.
- L3 (Proof Entropy & Test Health): net `.lean` line delta, theorem/lemma
  count delta, and Python unit test (`def test_`) count delta.

Assigns:
- `review:fast` (zero L1 spec hit, zero L2 TCB/unsafe hit, zero Python test drop —
  covers docs/tests-only and pure Lean proof-body / module-split refactors verified
  by `nanoda` kernel replay in CI)
- `review:deep` (`impact:tcb` or `impact:spec` or Python test count drop)
plus applicable `impact:spec` / `impact:tcb` labels.
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path
from typing import Any

import lean_lexer

ROOT = Path(__file__).resolve().parent.parent
MARKER = "<!-- qedium-pr-diff-summary -->"
SCHEMA = "qedium-pr-diff-v1"

SPEC_FILES = {"TechCore/SpecCheck.lean", "TechCore/Audit.lean", "formalization.yaml"}
TCB_EXACT_FILES = {"lean-toolchain", "lakefile.toml", "lake-manifest.json"}
DOCS_EXACT_FILES = {"LICENSE", "LICENSE-MULAN", ".gitignore"}

# Lean declaration patterns (leading modifiers allowed).
DECL_RE = re.compile(
    r"^\s*(?:(?:private|protected|noncomputable|partial|unsafe|scoped|local)\s+)*"
    r"(theorem|lemma|def|structure|class|inductive|abbrev)\s+([A-Za-z_][A-Za-z0-9_'.]*)"
)
THEOREM_LEMMA_RE = re.compile(
    r"^\s*(?:(?:private|protected|noncomputable|scoped|local)\s+)*"
    r"(theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_'.]*)"
)
UNSAFE_TERM_RE = re.compile(
    r"\b(sorry|admit|native_decide|unsafe)\b"
    r"|@\[[^\]]*\b(implemented_by|extern)\b"
)
CUSTOM_AXIOM_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|local|scoped|noncomputable|unsafe)\s+)*axiom\b"
)
PY_TEST_DEF_RE = re.compile(r"^\s*(?:async\s+)?def\s+(test_[A-Za-z0-9_]+)\s*\(")


def normalize_path(path: str) -> str:
    cleaned = path.strip().replace("\\", "/")
    while cleaned.startswith("./"):
        cleaned = cleaned[2:]
    return cleaned.lstrip("/")


def is_test_script(path: str) -> bool:
    norm = normalize_path(path)
    p = Path(norm)
    return p.suffix == ".py" and p.name.startswith("test_") and (
        norm.startswith(("scripts/", "tests/"))
    )


def is_tcb_file(path: str) -> bool:
    norm = normalize_path(path)
    if norm in TCB_EXACT_FILES:
        return True
    if norm.startswith(".github/workflows/"):
        return True
    if norm == ".github/ci-routes.json":
        return True
    return norm.startswith("scripts/") and not is_test_script(norm)


def is_docs_or_test_file(path: str) -> bool:
    norm = normalize_path(path)
    if norm in DOCS_EXACT_FILES:
        return True
    if norm.endswith(".md"):
        return True
    return is_test_script(norm)


def strip_lean_line_comment(line: str, *, blank_strings: bool = True) -> str:
    """Strip comments (and optionally blank string interiors) from a Lean line."""
    return lean_lexer.strip_lean_line_comment(line, blank_strings=blank_strings)


def normalize_decl_line(line: str) -> str:
    """Collapse whitespace in a comment-stripped Lean declaration line."""
    return " ".join(line.split())


def _extract_diff_header_path(raw: str, prefix: str) -> str | None:
    """Extract a normalized path from a `--- ` or `+++ ` unified diff header."""
    target = raw.split("\t", 1)[0].strip()
    if target == "/dev/null":
        return None
    if len(target) >= 2 and target[0] == '"' and target[-1] == '"':
        target = target[1:-1]
    target = target.removeprefix(prefix)
    norm = normalize_path(target)
    return norm or None


def parse_unified_diff(diff_text: str) -> dict[str, dict[str, list[str]]]:
    """Parse `git diff -U0` into `{path: {'added': [...], 'removed': [...]}}`."""
    per_file: dict[str, dict[str, list[str]]] = {}
    current_path: str | None = None
    old_path: str | None = None

    for raw_line in diff_text.splitlines():
        if raw_line.startswith("diff --git "):
            current_path = None
            old_path = None
            continue
        if raw_line.startswith("--- "):
            old_path = _extract_diff_header_path(raw_line[4:], "a/")
            continue
        if raw_line.startswith("+++ "):
            new_path = _extract_diff_header_path(raw_line[4:], "b/")
            current_path = old_path if new_path is None else new_path
            if current_path is not None:
                per_file.setdefault(current_path, {"added": [], "removed": []})
            continue
        if raw_line.startswith("@@ "):
            continue
        if current_path is None:
            continue
        if raw_line.startswith("+"):
            per_file[current_path]["added"].append(raw_line[1:])
        elif raw_line.startswith("-"):
            per_file[current_path]["removed"].append(raw_line[1:])

    return per_file


def analyze_diff(
    changed_files: list[str],
    diff_text: str,
    *,
    base_ref: str = "",
    head_ref: str = "",
) -> dict[str, Any]:
    """Analyze changed files and unified diff into an L1/L2/L3 report dict."""
    norm_files = sorted({normalize_path(f) for f in changed_files if normalize_path(f)})
    parsed = parse_unified_diff(diff_text)
    for path in parsed:
        if path not in norm_files:
            norm_files.append(path)
    norm_files = sorted(set(norm_files))

    # L1: Theorem & Spec Surface
    spec_files_touched = [f for f in norm_files if f in SPEC_FILES]
    raw_decl_added: list[tuple[str, str]] = []
    raw_decl_removed: list[tuple[str, str]] = []

    # L2: Kernel & TCB Boundary
    tcb_files_touched = [f for f in norm_files if is_tcb_file(f)]
    unsafe_additions: list[dict[str, str]] = []

    # L3: Proof Entropy & Test Health
    lean_added_lines = 0
    lean_removed_lines = 0
    theorems_added = 0
    theorems_removed = 0
    py_tests_added = 0
    py_tests_removed = 0

    for path in norm_files:
        hunks = parsed.get(path, {"added": [], "removed": []})
        added_lines = hunks["added"]
        removed_lines = hunks["removed"]

        if path.endswith(".lean"):
            lean_added_lines += len(added_lines)
            lean_removed_lines += len(removed_lines)
            in_techcore = path.startswith("TechCore/") or path == "TechCore.lean"

            for line in added_lines:
                clean = strip_lean_line_comment(line)
                if not clean.strip():
                    continue
                if in_techcore:
                    dm = DECL_RE.match(clean)
                    if dm:
                        raw_decl_added.append(
                            (normalize_decl_line(clean), f"{path}: {dm.group(1)} {dm.group(2)}")
                        )
                if THEOREM_LEMMA_RE.match(clean):
                    theorems_added += 1
                um = UNSAFE_TERM_RE.search(clean)
                if um:
                    unsafe_additions.append({"file": path, "token": um.group(1) or um.group(2)})
                if CUSTOM_AXIOM_RE.match(clean):
                    unsafe_additions.append({"file": path, "token": "axiom"})

            for line in removed_lines:
                clean = strip_lean_line_comment(line)
                if not clean.strip():
                    continue
                if in_techcore:
                    dm = DECL_RE.match(clean)
                    if dm:
                        raw_decl_removed.append(
                            (normalize_decl_line(clean), f"{path}: {dm.group(1)} {dm.group(2)}")
                        )
                if THEOREM_LEMMA_RE.match(clean):
                    theorems_removed += 1

        if is_test_script(path):
            for line in added_lines:
                if PY_TEST_DEF_RE.match(line):
                    py_tests_added += 1
            for line in removed_lines:
                if PY_TEST_DEF_RE.match(line):
                    py_tests_removed += 1

    # Multiset-cancel identical normalized declaration lines moved across files.
    added_counts = Counter(sig for sig, _ in raw_decl_added)
    removed_counts = Counter(sig for sig, _ in raw_decl_removed)
    moved_counts = added_counts & removed_counts
    declarations_moved_count = sum(moved_counts.values())

    cancel_add = Counter(moved_counts)
    net_decl_added: list[str] = []
    for sig, label in raw_decl_added:
        if cancel_add[sig] > 0:
            cancel_add[sig] -= 1
        else:
            net_decl_added.append(label)

    cancel_rem = Counter(moved_counts)
    net_decl_removed: list[str] = []
    for sig, label in raw_decl_removed:
        if cancel_rem[sig] > 0:
            cancel_rem[sig] -= 1
        else:
            net_decl_removed.append(label)

    l1_hit = bool(spec_files_touched or net_decl_added or net_decl_removed)
    l2_hit = bool(tcb_files_touched or unsafe_additions)
    lean_lines_net = lean_added_lines - lean_removed_lines
    theorem_delta = theorems_added - theorems_removed
    test_delta = py_tests_added - py_tests_removed
    test_drop = test_delta < 0

    impact_labels: list[str] = []
    if l1_hit:
        impact_labels.append("impact:spec")
    if l2_hit:
        impact_labels.append("impact:tcb")

    if l2_hit or l1_hit or test_drop:
        review_label = "review:deep"
    else:
        review_label = "review:fast"

    all_labels = [review_label, *impact_labels]

    return {
        "schema": SCHEMA,
        "base_ref": base_ref,
        "head_ref": head_ref,
        "changed_files": norm_files,
        "l1_spec": {
            "hit": l1_hit,
            "spec_files": spec_files_touched,
            "declarations_added": net_decl_added,
            "declarations_removed": net_decl_removed,
            "declarations_moved_count": declarations_moved_count,
        },
        "l2_tcb": {
            "hit": l2_hit,
            "tcb_files": tcb_files_touched,
            "unsafe_additions": unsafe_additions,
        },
        "l3_entropy": {
            "lean_lines_added": lean_added_lines,
            "lean_lines_deleted": lean_removed_lines,
            "lean_lines_net": lean_lines_net,
            "theorems_added": theorems_added,
            "theorems_removed": theorems_removed,
            "theorem_delta": theorem_delta,
            "python_tests_added": py_tests_added,
            "python_tests_removed": py_tests_removed,
            "python_test_delta": test_delta,
            "test_drop": test_drop,
        },
        "labels": {
            "review": review_label,
            "impact": impact_labels,
            "all": all_labels,
        },
    }


def format_signed(value: int) -> str:
    return f"+{value}" if value > 0 else str(value)


def render_markdown(report: dict[str, Any]) -> str:
    l1 = report["l1_spec"]
    l2 = report["l2_tcb"]
    l3 = report["l3_entropy"]
    labels = report["labels"]

    l1_status = "HIT (`impact:spec`)" if l1["hit"] else "Clean"
    l2_status = "HIT (`impact:tcb`)" if l2["hit"] else "Clean"
    l1_status_zh = "命中（`impact:spec`）" if l1["hit"] else "无变更"
    l2_status_zh = "命中（`impact:tcb`）" if l2["hit"] else "无变更"
    label_badges = ", ".join(f"`{lbl}`" for lbl in labels["all"])

    moved_count = l1.get("declarations_moved_count", 0)
    moved_zh = f"，迁移对消：{moved_count}" if moved_count else ""
    moved_en = f", moved: {moved_count}" if moved_count else ""

    lines = [
        MARKER,
        "<details>",
        "<summary>简体中文</summary>",
        "",
        "### Lean 形式化 PR 结构化变更雷达（零 LLM · L1 / L2 / L3）",
        "",
        f"**自动标签：** {label_badges}",
        "",
        "| 层级 | 变更面 | 状态 / 指标 |",
        "| --- | --- | --- |",
        (
            f"| **L1** | 定理与规范表面 | {l1_status_zh} — "
            f"规范文件：{len(l1['spec_files'])}，声明 +{len(l1['declarations_added'])} / -{len(l1['declarations_removed'])}{moved_zh} |"
        ),
        (
            f"| **L2** | 内核与 TCB 边界 | {l2_status_zh} — "
            f"TCB 文件：{len(l2['tcb_files'])}，不安全词元：{len(l2['unsafe_additions'])} |"
        ),
        (
            f"| **L3** | 证明熵值与测试 | "
            f"`.lean` 行数：{format_signed(l3['lean_lines_net'])} "
            f"(+{l3['lean_lines_added']}/-{l3['lean_lines_deleted']})，"
            f"定理数：{format_signed(l3['theorem_delta'])}，"
            f"Python 单测：{format_signed(l3['python_test_delta'])} |"
        ),
        "",
        "</details>",
        "",
        "### Lean Formalization PR Diff Summary (Zero-LLM L1/L2/L3)",
        "",
        f"**Assigned Labels:** {label_badges}",
        "",
        "| Layer | Surface | Status / Metrics |",
        "| --- | --- | --- |",
        (
            f"| **L1** | Theorem & Spec Surface | {l1_status} — "
            f"spec files: {len(l1['spec_files'])}, "
            f"decl +{len(l1['declarations_added'])} / -{len(l1['declarations_removed'])}{moved_en} |"
        ),
        (
            f"| **L2** | Kernel & TCB Boundary | {l2_status} — "
            f"TCB files: {len(l2['tcb_files'])}, "
            f"unsafe tokens: {len(l2['unsafe_additions'])} |"
        ),
        (
            f"| **L3** | Proof Entropy & Tests | "
            f"`.lean` lines: {format_signed(l3['lean_lines_net'])} "
            f"(+{l3['lean_lines_added']}/-{l3['lean_lines_deleted']}), "
            f"theorems: {format_signed(l3['theorem_delta'])}, "
            f"Python tests: {format_signed(l3['python_test_delta'])} |"
        ),
    ]

    details: list[str] = []
    if l1["spec_files"]:
        details.append(
            "- **L1 Spec Files:** " + ", ".join(f"`{f}`" for f in l1["spec_files"])
        )
    if l1["declarations_added"]:
        sample = ", ".join(f"`{d}`" for d in l1["declarations_added"][:10])
        more = f" (+{len(l1['declarations_added']) - 10} more)" if len(l1["declarations_added"]) > 10 else ""
        details.append(f"- **L1 Declarations Added:** {sample}{more}")
    if l1["declarations_removed"]:
        sample = ", ".join(f"`{d}`" for d in l1["declarations_removed"][:10])
        more = f" (+{len(l1['declarations_removed']) - 10} more)" if len(l1["declarations_removed"]) > 10 else ""
        details.append(f"- **L1 Declarations Removed:** {sample}{more}")
    if l2["tcb_files"]:
        details.append(
            "- **L2 TCB / Toolchain / CI Files:** " + ", ".join(f"`{f}`" for f in l2["tcb_files"])
        )
    if l2["unsafe_additions"]:
        items = ", ".join(
            f"`{u['token']}` in `{u['file']}`" for u in l2["unsafe_additions"][:10]
        )
        details.append(f"- **L2 Unsafe Lean Additions:** {items}")
    if l3["test_drop"]:
        details.append(
            f"- **L3 Warning:** Python unit test count decreased ({format_signed(l3['python_test_delta'])})."
        )

    if details:
        lines.append("")
        lines.extend(details)

    return "\n".join(lines) + "\n"


def run_git_diff(base_ref: str, head_ref: str, cwd: Path = ROOT) -> tuple[list[str], str]:
    spec = f"{base_ref}...{head_ref}"
    names_proc = subprocess.run(
        ["git", "diff", "--name-only", spec],
        cwd=str(cwd),
        capture_output=True,
        text=True,
        check=False,
    )
    if names_proc.returncode != 0:
        spec = f"{base_ref}..{head_ref}"
        names_proc = subprocess.run(
            ["git", "diff", "--name-only", spec],
            cwd=str(cwd),
            capture_output=True,
            text=True,
            check=True,
        )
    changed = [line.strip() for line in names_proc.stdout.splitlines() if line.strip()]
    diff_proc = subprocess.run(
        ["git", "diff", "--unified=0", spec],
        cwd=str(cwd),
        capture_output=True,
        text=True,
        check=True,
    )
    return changed, diff_proc.stdout


def parse_args(argv: list[str]) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Zero-LLM L1/L2/L3 Lean formalization PR diff summary"
    )
    parser.add_argument("--base-ref", default="origin/main")
    parser.add_argument("--head-ref", default="HEAD")
    parser.add_argument("--json-out", type=Path, default=None)
    parser.add_argument("--markdown-out", type=Path, default=None)
    parser.add_argument("--markdown", action="store_true")
    return parser.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = parse_args(sys.argv[1:] if argv is None else argv)
    changed_files, diff_text = run_git_diff(args.base_ref, args.head_ref, cwd=ROOT)
    report = analyze_diff(
        changed_files,
        diff_text,
        base_ref=args.base_ref,
        head_ref=args.head_ref,
    )
    md = render_markdown(report)

    if args.json_out is not None:
        args.json_out.write_text(
            json.dumps(report, indent=2, sort_keys=True) + "\n",
            encoding="utf-8",
        )
    if args.markdown_out is not None:
        args.markdown_out.write_text(md, encoding="utf-8")
    if args.markdown or (args.json_out is None and args.markdown_out is None):
        sys.stdout.write(md)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
