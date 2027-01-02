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
                        'def interpLiteral : String := s!"sorry \\{native_decide}"',
                        'def notInterp : String := if x != "sorry" then !"unsafe" else ""',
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

            (root / "InlineOpenAx.lean").write_text(
                "open Nat in axiom evil1 : False\n", encoding="utf-8"
            )
            (root / "InlineOptAx.lean").write_text(
                "set_option linter.unusedVariables false in axiom evil2 : False\n",
                encoding="utf-8",
            )
            (root / "InlineVarAx.lean").write_text(
                "variable (n : Nat) in private axiom evil3 : False\n", encoding="utf-8"
            )
            (root / "LocalAx.lean").write_text("local axiom evil4 : False\n", encoding="utf-8")
            (root / "TightAttrAx.lean").write_text(
                "@[simp]axiom evil5 : False\n", encoding="utf-8"
            )

            findings = lean_lexer.scan_forbidden_lean_files(root)
            self.assertEqual(len(findings), 7)
            self.assertTrue(any("BadKw.lean" in f and "sorry" in f for f in findings))
            for fname in (
                "BadAx.lean",
                "InlineOpenAx.lean",
                "InlineOptAx.lean",
                "InlineVarAx.lean",
                "LocalAx.lean",
                "TightAttrAx.lean",
            ):
                self.assertTrue(
                    any(fname in f and "custom axiom" in f for f in findings),
                    msg=f"expected custom axiom finding for {fname}: {findings}",
                )

    def test_scan_forbidden_detects_interpolated_string_and_comment_glued_keywords(self) -> None:
        cases = {
            "InterpSimple.lean": 'def x : String := s!"{by native_decide}"\n',
            "InterpMessage.lean": 'def x := m!"prefix {by sorry} suffix"\n',
            "InterpEscapedBackslash.lean": 'def x := f!"\\\\{by admit}"\n',
            "InterpNested.lean": 'def x := s!"outer {s!"inner {by sorry}"}"\n',
            "InterpGuillemetPrefix.lean": 'def x := «myInterp»!"{by unsafe}"\n',
            "InterpBracesAndDelims.lean": (
                'def x := s!"{-- }\n'
                "  let _ := '}'\n"
                '  let _ := "}"\n'
                "  let _ := «}»\n"
                '  (fun _ => by { native_decide })}"\n'
            ),
            "BlockCommentGlued.lean": "theorem t : True := by/-!-/native_decide\n",
            "InterpBlockCommentGlued.lean": 'def x := s!"{by/-!-/native_decide}"\n',
        }
        for filename, content in cases.items():
            with self.subTest(case=filename), tempfile.TemporaryDirectory() as tmp:
                (pathlib.Path(tmp) / filename).write_text(content, encoding="utf-8")
                findings = lean_lexer.scan_forbidden_lean_files(tmp)
                self.assertEqual(len(findings), 1, f"expected finding for {filename}")

    def test_strip_lean_comments_preserves_interpolated_expressions_and_newlines(self) -> None:
        src = 'def a := s!"text {-- }\n 1} tail \\{ignored}"\n'
        stripped_code = lean_lexer.strip_lean_comments(src, blank_strings=False)
        self.assertEqual(stripped_code.count("\n"), src.count("\n"))
        self.assertNotIn("-- }", stripped_code)
        self.assertIn(" 1}", stripped_code)
        self.assertIn("text ", stripped_code)

        blanked = lean_lexer.strip_lean_comments(src, blank_strings=True)
        self.assertEqual(blanked.count("\n"), src.count("\n"))
        self.assertNotIn("text", blanked)
        self.assertNotIn("ignored", blanked)
        self.assertIn(" 1}", blanked)

        # Unterminated interpolated string or brace terminates cleanly without error.
        for unterminated in ('def u1 := s!"unclosed', 'def u2 := s!"{by sorry'):
            out = lean_lexer.strip_lean_comments(unterminated, blank_strings=True)
            self.assertIsInstance(out, str)


    def test_scan_forbidden_detects_public_axiom_modifiers(self) -> None:
        cases = {
            "PublicAx.lean": "public axiom evil : False\n",
            "PublicNoncompAx.lean": "public noncomputable axiom evil : False\n",
            "AttrPublicAx.lean": "@[simp] public axiom evil : False\n",
        }
        for filename, content in cases.items():
            with self.subTest(case=filename), tempfile.TemporaryDirectory() as tmp:
                (pathlib.Path(tmp) / filename).write_text(content, encoding="utf-8")
                findings = lean_lexer.scan_forbidden_lean_files(tmp)
                self.assertTrue(
                    any(filename in f and "custom axiom" in f for f in findings),
                    msg=f"expected custom axiom finding for {filename}: {findings}",
                )


    def test_scan_forbidden_catches_same_line_axiom_and_ignores_qualified_or_print(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            bad_cases = {
                "SameLineDoc.lean": "def a := 1 /-- doc -/ axiom evil : False\n",
                "SameLineOpt.lean": "set_option autoImplicit false axiom evil : False\n",
            }
            for filename, content in bad_cases.items():
                (pathlib.Path(tmp) / filename).write_text(content, encoding="utf-8")
            findings = lean_lexer.scan_forbidden_lean_files(tmp)
            for filename in bad_cases:
                self.assertTrue(
                    any(filename in f and "custom axiom" in f for f in findings),
                    msg=f"expected custom axiom finding for {filename}: {findings}",
                )

        with tempfile.TemporaryDirectory() as tmp:
            benign = (
                "#print axioms Nat.add_comm\n"
                "def useQualified := Foo.axiom\n"
                "def axiom' : Nat := 1\n"
            )
            (pathlib.Path(tmp) / "Benign.lean").write_text(benign, encoding="utf-8")
            self.assertEqual(lean_lexer.scan_forbidden_lean_files(tmp), [])

    def test_match_raw_string_open_zero_hash_and_non_matches(self) -> None:
        self.assertEqual(lean_lexer._match_raw_string_open('r""', 0), 0)
        self.assertEqual(lean_lexer._match_raw_string_open('r"foo\\"', 0), 0)
        self.assertEqual(lean_lexer._match_raw_string_open('r#"foo"#', 0), 1)
        self.assertEqual(lean_lexer._match_raw_string_open('r##"foo"##', 0), 2)
        # Identifier suffix must not match as raw string.
        self.assertIsNone(lean_lexer._match_raw_string_open('bar"foo"', 2))
        # Bare `r` and `r#foo` must return None.
        self.assertIsNone(lean_lexer._match_raw_string_open("r", 0))
        self.assertIsNone(lean_lexer._match_raw_string_open("r#foo", 0))

    def test_zero_hash_raw_string_closing_and_forbidden_scan(self) -> None:
        # Empty 0-hash raw string followed by code.
        empty_src = 'def a := r""\naxiom evil : False\n'
        empty_blanked = lean_lexer.strip_lean_comments(empty_src, blank_strings=True)
        self.assertIn("axiom evil : False", empty_blanked)

        # Backslash before closing quote does NOT escape in a 0-hash raw string.
        bs_src = 'def a := r"foo\\"\naxiom evil : False\ntheorem t : True := by sorry\n'
        bs_blanked = lean_lexer.strip_lean_comments(bs_src, blank_strings=True)
        self.assertNotIn("foo", bs_blanked)
        self.assertIn("axiom evil : False", bs_blanked)
        self.assertIn("sorry", bs_blanked)

        with tempfile.TemporaryDirectory() as tmp:
            p = pathlib.Path(tmp) / "ZeroHashEscape.lean"
            p.write_text(bs_src, encoding="utf-8")
            findings = lean_lexer.scan_forbidden_lean_files(tmp)
            self.assertTrue(any("sorry" in f for f in findings), msg=str(findings))
            self.assertTrue(any("custom axiom" in f for f in findings), msg=str(findings))

        # Inside 0-hash raw string is ignored, trailing code is preserved.
        concat_src = 'def s := r"sorry\\" ++ "x"\n'
        concat_blanked = lean_lexer.strip_lean_comments(concat_src, blank_strings=True)
        self.assertNotIn("sorry", concat_blanked)
        self.assertIn(' ++ "', concat_blanked)
        with tempfile.TemporaryDirectory() as tmp:
            p = pathlib.Path(tmp) / "ZeroHashClean.lean"
            p.write_text(concat_src, encoding="utf-8")
            self.assertEqual(lean_lexer.scan_forbidden_lean_files(tmp), [])

        # Identifier suffix `bar"..."` is treated as a normal double-quoted string (with escaping).
        suffix_src = 'def b := bar"foo\\"sorry"\n'
        suffix_blanked = lean_lexer.strip_lean_comments(suffix_src, blank_strings=True)
        self.assertNotIn("sorry", suffix_blanked)


if __name__ == "__main__":
    unittest.main()
