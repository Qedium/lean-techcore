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
        ignored = {".git", ".lake", ".ruff_cache", ".trae", "__pycache__"}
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

    def test_git_changed_files_rejects_unsafe_refs_and_uses_separator(self) -> None:
        from unittest import mock

        with mock.patch("scripts.ci_router.subprocess.run") as run_mock:
            for bad in ("", "--output=evil", "a..b", "main ref", "bad\x00ref"):
                self.assertIsNone(ci_router.git_changed_files(bad, "HEAD"))
                self.assertIsNone(ci_router.git_changed_files("HEAD", bad))
            run_mock.assert_not_called()

        fake_proc = mock.Mock(returncode=0, stdout="scripts/ci_router.py\n")
        with mock.patch("scripts.ci_router.subprocess.run", return_value=fake_proc) as run_mock:
            files = ci_router.git_changed_files("abc1234", "def5678")
            self.assertEqual(files, ["scripts/ci_router.py"])
            cmd = run_mock.call_args[0][0]
            self.assertEqual(cmd, ["git", "diff", "--name-only", "abc1234...def5678", "--"])

    def test_lean_lexer_triggers_lean_kernel_lane(self) -> None:
        decision = ci_router.route_changes(
            self.manifest,
            event_name="pull_request",
            changed_files=["scripts/lean_lexer.py"],
        )
        self.assertFalse(decision["fail_closed"])
        self.assertTrue(decision["lanes"]["governance"])
        self.assertTrue(decision["lanes"]["lean_kernel"])
        self.assertTrue(decision["lanes"]["scripts"])


    def test_match_glob_single_star_does_not_cross_slash(self) -> None:
        self.assertTrue(ci_router.match_glob("README.md", "*.md"))
        self.assertFalse(ci_router.match_glob("docs/README.md", "*.md"))
        self.assertTrue(ci_router.match_glob("docs/a.md", "docs/*.md"))
        self.assertFalse(ci_router.match_glob("docs/a/b.md", "docs/*.md"))
        self.assertTrue(ci_router.match_glob("docs/a/b.md", "docs/**/*.md"))

    def test_match_glob_prefix_fast_path_requires_literal_prefix(self) -> None:
        # Wildcard prefixes before /** must fall through to segment matching.
        self.assertTrue(ci_router.match_glob("a/x/b/y.py", "a/**/b/**"))
        self.assertTrue(ci_router.match_glob("a/b/y.py", "a/**/b/**"))
        self.assertTrue(ci_router.match_glob("a/x/b", "a/**/b/**"))
        self.assertFalse(ci_router.match_glob("a/x/c/y.py", "a/**/b/**"))

        self.assertTrue(ci_router.match_glob("a/b/x/c/y.py", "a/b/*/c/**"))
        self.assertTrue(ci_router.match_glob("src/pkg/foo/bar.py", "src/*/foo/**"))
        self.assertTrue(ci_router.match_glob("src/pkg/foo", "src/*/foo/**"))
        self.assertFalse(ci_router.match_glob("src/p/q/foo/bar.py", "src/*/foo/**"))

        self.assertTrue(ci_router.match_glob("dir/a/file.py", "dir/[ab]/**"))
        self.assertTrue(ci_router.match_glob("dir/b/sub/file.py", "dir/[ab]/**"))
        self.assertFalse(ci_router.match_glob("dir/c/file.py", "dir/[ab]/**"))
        self.assertFalse(ci_router.match_glob("dir/[ab]/file.py", "dir/[ab]/**"))

        self.assertTrue(ci_router.match_glob("dir/a1/file.py", "dir/a?/**"))
        self.assertFalse(ci_router.match_glob("dir/a12/file.py", "dir/a?/**"))
        self.assertFalse(ci_router.match_glob("dir/a/file.py", "dir/a?/**"))

        # Literal prefixes continue to use exact directory-prefix matching.
        self.assertTrue(ci_router.match_glob("scripts", "scripts/**"))
        self.assertTrue(ci_router.match_glob("scripts/foo.py", "scripts/**"))
        self.assertTrue(ci_router.match_glob("scripts/sub/bar.py", "scripts/**"))
        self.assertFalse(ci_router.match_glob("scripts_extra/foo.py", "scripts/**"))
        self.assertFalse(ci_router.match_glob("other/scripts/foo.py", "scripts/**"))
        self.assertFalse(ci_router.match_glob("", "scripts/**"))

        # Empty, double-slash, and root patterns behave consistently.
        self.assertTrue(ci_router.match_glob("", "**"))
        self.assertTrue(ci_router.match_glob("a/b", "**"))
        self.assertTrue(ci_router.match_glob("", "/**"))
        self.assertTrue(ci_router.match_glob("a/b", "/**"))
        self.assertTrue(ci_router.match_glob("a/b.py", "a//**"))
        self.assertFalse(ci_router.match_glob("a/b.py", ""))
        self.assertTrue(ci_router.match_glob("", ""))


if __name__ == "__main__":
    unittest.main()
