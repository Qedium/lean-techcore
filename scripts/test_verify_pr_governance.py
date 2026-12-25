"""Unit tests for scripts/verify_pr_governance.py."""

from __future__ import annotations

import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import verify_pr_governance as gov

VALID_PR_BODY = """## 简体中文

为 `lean-techcore` 接入治理门禁与 CI 路由。

## Summary

Port governance gate and fail-closed CI manifest router to `lean-techcore`.

## Verification

- [x] `python3 scripts/verify_ssot.py`
- [x] `python3 -m unittest discover -s scripts -v`
"""

VALID_DETAILS_PR_BODY = """<details open>
<summary>简体中文</summary>

为 `lean-techcore` 接入治理门禁与 CI 路由。

</details>

## Summary

Port governance gate and fail-closed CI manifest router to `lean-techcore`.

## Verification

- [x] `python3 -m unittest discover -s scripts -v`
"""


class VerifyPrGovernanceTests(unittest.TestCase):
    def test_valid_bilingual_pr_body_passes(self) -> None:
        errors, note = gov.check_pr_metadata(
            pr_title="ci(governance): port fermix governance architecture",
            pr_body=VALID_PR_BODY,
            pr_author="contributor",
        )
        self.assertEqual(errors, [])
        self.assertIsNone(note)

    def test_valid_details_bilingual_pr_body_passes(self) -> None:
        errors, note = gov.check_pr_metadata(
            pr_title="docs: clarify AGENTS workflow",
            pr_body=VALID_DETAILS_PR_BODY,
            pr_author="contributor",
        )
        self.assertEqual(errors, [])
        self.assertIsNone(note)

    def test_zh_after_summary_fails(self) -> None:
        bad = """## Summary

English first.

## 简体中文

中文在后面。

## Verification

- [x] `python3 scripts/verify_ssot.py`
"""
        errors, _ = gov.check_pr_metadata(
            pr_title="chore(test): validate zh ordering",
            pr_body=bad,
        )
        self.assertTrue(any("before `## Summary`" in e for e in errors), errors)

    def test_empty_zh_or_en_prose_fails(self) -> None:
        no_zh = """## 简体中文

<!-- TODO -->

## Summary

Non-empty English summary.

## Verification

- [x] checked
"""
        errors_zh, _ = gov.check_pr_metadata(
            pr_title="chore(test): validate zh prose",
            pr_body=no_zh,
        )
        self.assertTrue(any("non-empty Chinese prose" in e for e in errors_zh), errors_zh)

        no_en = """## 简体中文

这里有中文说明。

## Summary

<!-- empty -->

## Verification

- [x] checked
"""
        errors_en, _ = gov.check_pr_metadata(
            pr_title="chore(test): validate en prose",
            pr_body=no_en,
        )
        self.assertTrue(any("non-empty English prose" in e for e in errors_en), errors_en)

    def test_unchecked_verification_fails(self) -> None:
        unchecked = """## 简体中文

中文说明。

## Summary

English summary.

## Verification

- [ ] not yet run
"""
        errors, _ = gov.check_pr_metadata(
            pr_title="chore(test): validate checklist",
            pr_body=unchecked,
        )
        self.assertTrue(any("- [x]" in e for e in errors), errors)

    def test_dependabot_and_fast_track_exemptions(self) -> None:
        errors_dep, note_dep = gov.check_pr_metadata(
            pr_title="Bump actions/checkout",
            pr_body="Automated bump without bilingual sections.",
            pr_author="dependabot[bot]",
        )
        self.assertEqual(errors_dep, [])
        self.assertIn("dependabot[bot]", note_dep or "")

        errors_ft, note_ft = gov.check_pr_metadata(
            pr_title="Quick hotfix",
            pr_body="Emergency fix.",
            pr_author="maintainer",
            pr_labels=["human:fast-track"],
        )
        self.assertEqual(errors_ft, [])
        self.assertIn("human:fast-track", note_ft or "")

    def test_empty_or_whitespace_title_fails(self) -> None:
        for bad_title in ("", "   \t\n  "):
            errors, _ = gov.check_pr_metadata(
                pr_title=bad_title,
                pr_body=VALID_PR_BODY,
            )
            self.assertTrue(
                any("PR title is empty" in e for e in errors),
                f"expected empty-title error for {bad_title!r}, got {errors!r}",
            )

    def test_non_conventional_title_fails(self) -> None:
        errors, _ = gov.check_pr_metadata(
            pr_title="Update workflows",
            pr_body=VALID_PR_BODY,
        )
        self.assertTrue(any("Conventional Commits" in e for e in errors), errors)

    def test_actions_pinning_rejects_unpinned_and_node20(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            wf_dir = root / ".github" / "workflows"
            wf_dir.mkdir(parents=True)
            (wf_dir / "bad.yml").write_text(
                "jobs:\n"
                "  j:\n"
                "    steps:\n"
                "      - uses: actions/checkout@v4\n"
                "      - uses: actions/checkout@3d3c42e5aac5ba805825da76410c181273ba90b1 # v4\n"
                "      - uses: actions/upload-artifact@cf430e030ddbb5b0abf93d22962f4752f3646cd9\n",
                encoding="utf-8",
            )
            errors = gov.check_actions_pinning(root)
            self.assertEqual(len(errors), 3, errors)

    def test_actions_pinning_rejects_mixed_case_node20_and_mismatched_quotes(self) -> None:
        sha = "3d3c42e5aac5ba805825da76410c181273ba90b1"
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            wf_dir = root / ".github" / "workflows"
            wf_dir.mkdir(parents=True)
            (wf_dir / "cases.yml").write_text(
                "jobs:\n"
                "  j:\n"
                "    steps:\n"
                f"      - uses: Actions/Checkout@{sha} # v4\n"
                f"      - uses: Actions/Cache/Restore@{sha} # v4\n"
                f"      - uses: 'actions/checkout@{sha}' # v6\n"
                f"      - uses: 'actions/checkout@{sha}\" # v6\n"
                "      - uses: 'actions/checkout@v4\"\n",
                encoding="utf-8",
            )
            errors = gov.check_actions_pinning(root)
            self.assertEqual(len(errors), 4, errors)

    def test_commented_out_sections_do_not_bypass_gate(self) -> None:
        commented_zh = """<!--
## 简体中文
-->

这里有注释外的中文。

## Summary

English summary.

## Verification

- [x] `python3 scripts/verify_ssot.py`
"""
        errors_zh, _ = gov.check_pr_metadata(
            pr_title="fix(scripts): reject commented zh heading",
            pr_body=commented_zh,
        )
        self.assertTrue(any("must include a Chinese section" in e for e in errors_zh), errors_zh)

        commented_details = """<!--
<details>
<summary>简体中文</summary>
中文说明。
</details>
-->

## Summary

English summary.

## Verification

- [x] `python3 scripts/verify_ssot.py`
"""
        errors_details, _ = gov.check_pr_metadata(
            pr_title="fix(scripts): reject commented details block",
            pr_body=commented_details,
        )
        self.assertTrue(
            any("must include a Chinese section" in e for e in errors_details),
            errors_details,
        )

        commented_en = """## 简体中文

中文说明。

<!--
## Summary

English summary.
-->

## Verification

- [x] `python3 scripts/verify_ssot.py`
"""
        errors_en, _ = gov.check_pr_metadata(
            pr_title="fix(scripts): reject commented summary heading",
            pr_body=commented_en,
        )
        self.assertTrue(any("`## Summary` section" in e for e in errors_en), errors_en)

        commented_ver = """## 简体中文

中文说明。

## Summary

English summary.

<!--
## Verification

- [x] fake
-->
"""
        errors_ver, _ = gov.check_pr_metadata(
            pr_title="fix(scripts): reject commented verification heading",
            pr_body=commented_ver,
        )
        self.assertTrue(
            any("must include a `## Verification` section" in e for e in errors_ver),
            errors_ver,
        )

        commented_checkbox = """## 简体中文

中文说明。

## Summary

English summary.

## Verification

<!-- - [x] fake -->
- [ ] still pending
"""
        errors_box, _ = gov.check_pr_metadata(
            pr_title="fix(scripts): reject commented checkbox",
            pr_body=commented_checkbox,
        )
        self.assertTrue(any("- [x]" in e for e in errors_box), errors_box)

        errors_empty, _ = gov.check_pr_metadata(
            pr_title="fix(scripts): reject comment-only body",
            pr_body="<!-- template only -->",
        )
        self.assertTrue(any("PR body is empty" in e for e in errors_empty), errors_empty)

    def test_earliest_zh_section_wins_over_secondary_zh_heading(self) -> None:
        details_first = """<details open>
<summary>简体中文</summary>

顶部的中文摘要。

</details>

## Summary

English summary.

## 简体中文

补充说明。

## Verification

- [x] `python3 scripts/verify_ssot.py`
"""
        errors_details, note_details = gov.check_pr_metadata(
            pr_title="fix(scripts): prefer earliest zh section",
            pr_body=details_first,
        )
        self.assertEqual(errors_details, [])
        self.assertIsNone(note_details)

        heading_first = """## 简体中文

顶部的中文摘要。

## Summary

English summary.

<details>
<summary>简体中文</summary>

补充说明。

</details>

## Verification

- [x] `python3 scripts/verify_ssot.py`
"""
        errors_heading, note_heading = gov.check_pr_metadata(
            pr_title="fix(scripts): prefer earliest zh heading",
            pr_body=heading_first,
        )
        self.assertEqual(errors_heading, [])
        self.assertIsNone(note_heading)

        empty_details_first = """<details>
<summary>简体中文</summary>
<!-- empty -->
</details>

## Summary

English summary.

## 简体中文

后面的中文说明。

## Verification

- [x] `python3 scripts/verify_ssot.py`
"""
        errors_empty, _ = gov.check_pr_metadata(
            pr_title="fix(scripts): check earliest zh section content",
            pr_body=empty_details_first,
        )
        self.assertTrue(
            any("non-empty Chinese prose" in e for e in errors_empty),
            errors_empty,
        )

    def test_actions_pinning_passes_on_workspace(self) -> None:
        self.assertEqual(gov.check_actions_pinning(ROOT), [])


if __name__ == "__main__":
    unittest.main()
