"""Unit tests for scripts/lean_lexer.py CLI and comment-stripping helpers."""

from __future__ import annotations

import contextlib
import io
import pathlib
import sys
import tempfile
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import lean_lexer  # noqa: E402


REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent


class LeanLexerCliTests(unittest.TestCase):
    def test_scan_forbidden_passes_on_workspace(self) -> None:
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = lean_lexer.main(["scan-forbidden", str(REPO_ROOT)])
        self.assertEqual(rc, 0)
        self.assertIn("Static scan passed:", buf.getvalue())

    def test_scan_forbidden_ignores_comments_and_strings(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            p = pathlib.Path(tmp) / "Clean.lean"
            p.write_text(
                "\n".join(
                    [
                        "-- sorry admit native_decide",
                        "/- nested /- axiom bad : Prop -/ sorry -/",
                        'def msg : String := "sorry unsafe axiom foo : Prop"',
                        'def raw : String := r#"opaque partial extern"#',
                    ]
                )
                + "\n",
                encoding="utf-8",
            )
            self.assertEqual(lean_lexer.scan_forbidden_lean_files(tmp), [])

    def test_scan_forbidden_detects_keywords_and_custom_axiom(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            (root / "BadKw.lean").write_text("theorem t : True := by sorry\n", encoding="utf-8")
            (root / "BadAx.lean").write_text(
                "@[inline] private axiom evil : False\n", encoding="utf-8"
            )
            lake_dir = root / ".lake"
            lake_dir.mkdir()
            (lake_dir / "Ignored.lean").write_text("axiom ignored : False\n", encoding="utf-8")

            findings = lean_lexer.scan_forbidden_lean_files(root)
            self.assertEqual(len(findings), 2)
            self.assertTrue(any("BadKw.lean" in f and "sorry" in f for f in findings))
            self.assertTrue(any("BadAx.lean" in f and "custom axiom" in f for f in findings))


if __name__ == "__main__":
    unittest.main()
