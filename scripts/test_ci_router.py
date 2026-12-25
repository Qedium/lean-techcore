"""Unit tests for scripts/ci_router.py and .github/ci-routes.json."""

from __future__ import annotations

import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import ci_router  # noqa: E402


class CiRouterTests(unittest.TestCase):
    def setUp(self) -> None:
        self.manifest = ci_router.load_manifest()

    def test_manifest_covers_all_repo_top_level_entries(self) -> None:
        known = set(self.manifest["known_top_level_paths"])
        ignored = {".git", ".lake", ".trae", "__pycache__"}
        repo_entries = {p.name for p in ROOT.iterdir() if p.name not in ignored}
        missing = sorted(repo_entries - known)
        self.assertEqual(missing, [], f"Top-level entries missing from ci-routes.json: {missing}")

    def test_docs_only_pr_skips_lean_kernel(self) -> None:
        decision = ci_router.route_changes(
            self.manifest,
            event_name="pull_request",
            changed_files=["README.md", "README.zh-CN.md", "AGENTS.md"],
        )
        self.assertFalse(decision["fail_closed"])
        self.assertTrue(decision["lanes"]["governance"])
        self.assertFalse(decision["lanes"]["lean_kernel"])

    def test_lean_change_enables_lean_kernel(self) -> None:
        for path in (
            "TechCore/Analysis/Nonstandard.lean",
            "TechCore/SpecCheck.lean",
            "TechCore.lean",
            "formalization.yaml",
            "lakefile.toml",
            "lake-manifest.json",
            "lean-toolchain",
            "scripts/verify_ssot.py",
        ):
            decision = ci_router.route_changes(
                self.manifest,
                event_name="pull_request",
                changed_files=[path],
            )
            self.assertFalse(decision["fail_closed"], f"unexpected fail_closed for {path}")
            self.assertTrue(decision["lanes"]["governance"])
            self.assertTrue(decision["lanes"]["lean_kernel"], f"expected lean_kernel for {path}")

    def test_non_lean_script_change_skips_lean_kernel(self) -> None:
        decision = ci_router.route_changes(
            self.manifest,
            event_name="pull_request",
            changed_files=["scripts/ci_router.py", "scripts/test_ci_router.py"],
        )
        self.assertFalse(decision["fail_closed"])
        self.assertTrue(decision["lanes"]["governance"])
        self.assertFalse(decision["lanes"]["lean_kernel"])

    def test_fail_closed_on_unknown_top_level_path(self) -> None:
        decision = ci_router.route_changes(
            self.manifest,
            event_name="pull_request",
            changed_files=["unexpected_dir/foo.txt"],
        )
        self.assertTrue(decision["fail_closed"])
        self.assertTrue(decision["lanes"]["governance"])
        self.assertTrue(decision["lanes"]["lean_kernel"])

    def test_fail_closed_on_workflow_or_manifest_edit(self) -> None:
        for path in (".github/ci-routes.json", ".github/workflows/ci.yml"):
            decision = ci_router.route_changes(
                self.manifest,
                event_name="pull_request",
                changed_files=[path],
            )
            self.assertTrue(decision["fail_closed"], f"expected fail_closed for {path}")
            self.assertTrue(decision["lanes"]["lean_kernel"])

    def test_fail_closed_on_missing_or_empty_diff(self) -> None:
        for files in (None, []):
            decision = ci_router.route_changes(
                self.manifest,
                event_name="pull_request",
                changed_files=files,
            )
            self.assertTrue(decision["fail_closed"])
            self.assertTrue(decision["lanes"]["lean_kernel"])

    def test_fail_closed_on_non_pr_events(self) -> None:
        for event in ("push", "merge_group", "workflow_dispatch", "schedule"):
            decision = ci_router.route_changes(
                self.manifest,
                event_name=event,
                changed_files=["README.md"],
            )
            self.assertTrue(decision["fail_closed"], f"expected fail_closed for {event}")
            self.assertTrue(decision["lanes"]["governance"])
            self.assertTrue(decision["lanes"]["lean_kernel"])

    def test_write_github_outputs(self) -> None:
        decision = ci_router.route_changes(
            self.manifest,
            event_name="pull_request",
            changed_files=["README.md"],
        )
        with tempfile.TemporaryDirectory() as td:
            out = Path(td) / "github_output.txt"
            ci_router.write_github_outputs(out, decision)
            text = out.read_text(encoding="utf-8")
            self.assertIn("run_governance=true", text)
            self.assertIn("run_lean_kernel=false", text)
            self.assertIn("fail_closed=false", text)
            self.assertIn("reason=", text)


    def test_fail_closed_on_unmatched_known_top_level_path(self) -> None:
        for path in (
            ".github/dependabot.yml",
            ".github/CODEOWNERS",
            ".github/non-workflow.txt",
        ):
            decision = ci_router.route_changes(
                self.manifest,
                event_name="pull_request",
                changed_files=[path],
            )
            self.assertTrue(decision["fail_closed"], f"expected fail_closed for {path}")
            self.assertTrue(decision["lanes"]["governance"])
            self.assertTrue(decision["lanes"]["lean_kernel"])
            self.assertIn("unmatched file(s)", decision["reason"])

    def test_fail_closed_on_path_traversal_segments(self) -> None:
        for path in (
            "../.github/workflows/ci.yml",
            "TechCore/../.github/workflows/ci.yml",
            "TechCore/a/../../.github/workflows/ci.yml",
            r"scripts\..\.github\workflows\ci.yml",
            "..",
        ):
            decision = ci_router.route_changes(
                self.manifest,
                event_name="pull_request",
                changed_files=[path],
            )
            self.assertTrue(decision["fail_closed"], f"expected fail_closed for {path}")
            self.assertTrue(decision["lanes"]["governance"])
            self.assertTrue(decision["lanes"]["lean_kernel"])
            self.assertIn("path traversal segment", decision["reason"])

    def test_double_dot_inside_filename_is_not_treated_as_traversal(self) -> None:
        decision = ci_router.route_changes(
            self.manifest,
            event_name="pull_request",
            changed_files=["scripts/foo..bar.py"],
        )
        self.assertFalse(decision["fail_closed"])
        self.assertTrue(decision["lanes"]["governance"])
        self.assertFalse(decision["lanes"]["lean_kernel"])


if __name__ == "__main__":
    unittest.main()
