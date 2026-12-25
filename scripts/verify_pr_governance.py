#!/usr/bin/env python3
"""PR Governance & GitHub Actions Pinning Gate for `Qedium/lean-techcore`.

Zero external dependencies. Enforces:
1. Bilingual PR body (`## 简体中文` or `<details><summary>简体中文</summary>`
   before `## Summary`, non-empty Chinese and English prose, and a
   `## Verification` section with checked `- [x]` checkboxes), with exemptions
   for `dependabot[bot]` and the `human:fast-track` label.
2. Full 40-char (SHA-1) or 64-char (SHA-256) commit SHA pinning and Node 24+
   runtime guard on all GitHub Actions `uses:` references under `.github/`.
"""

from __future__ import annotations

import argparse
import os
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

CONVENTIONAL_TITLE_RE = re.compile(
    r"^(feat|fix|docs|style|refactor|perf|test|build|ci|chore|revert)"
    r"(\([a-zA-Z0-9._/-]+\))?!?: .+"
)

ZH_HEADING_RE = re.compile(r"(?m)^##\s+简体中文\s*$")
ZH_DETAILS_RE = re.compile(
    r"(?m)^\s*<details\b[^>]*>\s*\n?\s*<summary>\s*简体中文\s*</summary>"
)
EN_SUMMARY_RE = re.compile(r"(?m)^##\s+Summary\s*$")
VERIFICATION_RE = re.compile(r"(?m)^##\s+Verification\s*$")
CHECKED_BOX_RE = re.compile(r"(?m)^\s*[-*]\s+\[[xX]\]\s+\S")
CJK_RE = re.compile(r"[\u4e00-\u9fff]")
LATIN_WORD_RE = re.compile(r"[A-Za-z]{2,}")
HTML_COMMENT_RE = re.compile(r"<!--.*?-->", re.DOTALL)
HTML_TAG_RE = re.compile(r"</?(?:details|summary)\b[^>]*>", re.IGNORECASE)

USES_RE = re.compile(
    r"^\s*(?:-\s*)?uses:\s*([^\s#]+)(?:\s*#\s*(.*)|\s*)$"
)
SHA_REF_RE = re.compile(r"^(?:[0-9a-f]{40}|[0-9a-f]{64})$", re.IGNORECASE)
VERSION_COMMENT_RE = re.compile(r"\bv(\d+)(?:\.|\b)", re.IGNORECASE)

NODE24_MIN_MAJOR: dict[str, int] = {
    "actions/checkout": 6,
    "actions/setup-node": 6,
    "actions/cache": 5,
    "actions/upload-artifact": 6,
    "actions/download-artifact": 7,
    "actions/github-script": 8,
    "actions/setup-python": 6,
}

EXEMPT_AUTHORS = {"dependabot[bot]"}
FAST_TRACK_LABEL = "human:fast-track"


def split_env_items(raw: str) -> list[str]:
    return [item.strip() for item in re.split(r"[\n,]+", raw) if item.strip()]


def _strip_markup(text: str) -> str:
    cleaned = HTML_COMMENT_RE.sub("", text)
    cleaned = HTML_TAG_RE.sub("", cleaned)
    return cleaned.strip()


def _extract_section_after(text: str, start_idx: int, end_idx: int | None = None) -> str:
    segment = text[start_idx:end_idx] if end_idx is not None else text[start_idx:]
    next_heading = re.search(r"(?m)^##\s+\S", segment)
    if next_heading:
        segment = segment[: next_heading.start()]
    return _strip_markup(segment)


def check_pr_metadata(
    *,
    pr_title: str = "",
    pr_body: str = "",
    pr_author: str = "",
    pr_labels: list[str] | set[str] | None = None,
) -> tuple[list[str], str | None]:
    """Validate PR title and bilingual body. Returns `(errors, exemption_note)`."""
    labels = set(pr_labels or [])
    if pr_author.strip() in EXEMPT_AUTHORS:
        return [], f"exempt author `{pr_author.strip()}`"
    if FAST_TRACK_LABEL in labels:
        return [], f"exempt via `{FAST_TRACK_LABEL}` label"

    errors: list[str] = []
    title = pr_title.strip()
    if not title:
        errors.append(
            "PR title is empty; English Conventional Commits title is required "
            "(e.g. `feat(ci): ...` or `docs: ...`)."
        )
    elif not CONVENTIONAL_TITLE_RE.match(title):
        errors.append(
            f"PR title `{title}` must follow English Conventional Commits "
            "(e.g. `feat(ci): ...` or `docs: ...`)."
        )

    clean_body = HTML_COMMENT_RE.sub("", pr_body).strip()
    if not clean_body:
        errors.append("PR body is empty; bilingual summary and verification checklist are required.")
        return errors, None

    zh_heading = ZH_HEADING_RE.search(clean_body)
    zh_details = ZH_DETAILS_RE.search(clean_body)
    zh_match = min(
        (m for m in (zh_heading, zh_details) if m is not None),
        key=lambda m: m.start(),
        default=None,
    )
    en_match = EN_SUMMARY_RE.search(clean_body)

    if zh_match is None:
        errors.append(
            "PR body must include a Chinese section (`## 简体中文` or "
            "`<details><summary>简体中文</summary>`)."
        )
    if en_match is None:
        errors.append("PR body must include an English `## Summary` section.")

    if zh_match is not None and en_match is not None:
        if zh_match.start() >= en_match.start():
            errors.append(
                "PR body must place the `简体中文` section before `## Summary`."
            )
        else:
            zh_text = _strip_markup(clean_body[zh_match.end() : en_match.start()])
            if not zh_text or not CJK_RE.search(zh_text):
                errors.append(
                    "PR body `简体中文` section must contain non-empty Chinese prose."
                )

    if en_match is not None:
        en_text = _extract_section_after(clean_body, en_match.end())
        if not en_text or not LATIN_WORD_RE.search(en_text):
            errors.append(
                "PR body `## Summary` section must contain non-empty English prose."
            )

    ver_match = VERIFICATION_RE.search(clean_body)
    if ver_match is None:
        errors.append("PR body must include a `## Verification` section with `- [x]` checkboxes.")
    else:
        ver_text = _extract_section_after(clean_body, ver_match.end())
        if not CHECKED_BOX_RE.search(ver_text):
            errors.append(
                "PR body `## Verification` section must include at least one checked `- [x]` item."
            )

    return errors, None


def check_actions_pinning(root: Path = ROOT) -> list[str]:
    """Enforce 40-char SHA-1 / 64-char SHA-256 pinning and Node 24+ runtime guard."""
    errors: list[str] = []
    gh_dir = root / ".github"
    if not gh_dir.is_dir():
        return errors

    workflow_files = sorted(
        list(gh_dir.rglob("*.yml")) + list(gh_dir.rglob("*.yaml"))
    )
    for wf in workflow_files:
        rel = wf.relative_to(root).as_posix()
        for lineno, raw in enumerate(wf.read_text(encoding="utf-8").splitlines(), start=1):
            if re.match(r"^\s*#", raw):
                continue
            m = USES_RE.match(raw)
            if not m:
                continue
            raw_target = m.group(1)
            target = (
                raw_target[1:-1]
                if len(raw_target) >= 2
                and raw_target[0] == raw_target[-1]
                and raw_target[0] in ("'", '"')
                else raw_target
            )
            comment = (m.group(2) or "").strip()
            if target.startswith(("./", "docker://")):
                continue
            if "@" not in target:
                errors.append(f"{rel}:{lineno}: missing ref on `{target}`")
                continue
            action_path, ref = target.rsplit("@", 1)
            if not SHA_REF_RE.match(ref):
                errors.append(
                    f"{rel}:{lineno}: must pin full 40-char SHA-1 or 64-char SHA-256: `{target}`"
                )
                continue
            repo_key = "/".join(action_path.split("/")[:2]).lower()
            min_major = NODE24_MIN_MAJOR.get(repo_key)
            if min_major is not None:
                cm = VERSION_COMMENT_RE.search(comment)
                if not cm:
                    errors.append(
                        f"{rel}:{lineno}: `{repo_key}` must include a `# vN` version comment "
                        f"(Node 24+ requires >= v{min_major})"
                    )
                elif int(cm.group(1)) < min_major:
                    errors.append(
                        f"{rel}:{lineno}: `{repo_key}` v{cm.group(1)} < v{min_major} "
                        "(Node 24+ runtime required)"
                    )
    return errors


def parse_args(argv: list[str]) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="PR Governance & Actions SHA Pinning Gate for lean-techcore"
    )
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--pr-only",
        action="store_true",
        help="Run only PR metadata (title, bilingual body, verification checklist) checks.",
    )
    mode.add_argument(
        "--actions-only",
        action="store_true",
        help="Run only GitHub Actions SHA pinning and Node 24+ runtime checks.",
    )
    return parser.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = parse_args(sys.argv[1:] if argv is None else argv)
    errors: list[str] = []
    notes: list[str] = []

    if not args.pr_only:
        errors.extend(check_actions_pinning(ROOT))

    if not args.actions_only:
        pr_errors, exemption = check_pr_metadata(
            pr_title=os.environ.get("PR_TITLE", ""),
            pr_body=os.environ.get("PR_BODY", ""),
            pr_author=os.environ.get("PR_AUTHOR", ""),
            pr_labels=split_env_items(os.environ.get("PR_LABELS", "")),
        )
        errors.extend(pr_errors)
        if exemption:
            notes.append(exemption)

    if errors:
        print("verify_pr_governance: FAILED", file=sys.stderr)
        for err in errors:
            print(f"  - {err}", file=sys.stderr)
        return 1

    suffix = f" ({'; '.join(notes)})" if notes else ""
    print(f"verify_pr_governance: OK{suffix}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
