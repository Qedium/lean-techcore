"""Unit tests for scripts/verify_ssot.py."""

from __future__ import annotations

import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import lean_lexer
import verify_ssot as ssot


class VerifySsotTests(unittest.TestCase):
    def test_sha_pin_regex_accepts_sha1_and_sha256_and_rejects_invalid(self) -> None:
        sha1 = "a" * 40
        sha256 = "0123456789abcdef" * 4
        self.assertIsNotNone(ssot.SHA_PIN_RE.match(f"actions/checkout@{sha1}"))
        self.assertIsNotNone(ssot.SHA_PIN_RE.match(f"actions/checkout@{sha256}"))

        for bad in (
            "actions/checkout@v7",
            f"actions/checkout@{'a' * 7}",
            f"actions/checkout@{'a' * 39}",
            f"actions/checkout@{'a' * 41}",
            f"actions/checkout@{'a' * 63}",
            f"actions/checkout@{'a' * 65}",
            f"actions/checkout@{'A' * 40}",
            f"actions/checkout@{'A' * 64}",
            f"actions/checkout@{'g' * 40}",
            f"actions/checkout@{'g' * 64}",
            "actions/checkout",
        ):
            self.assertIsNone(ssot.SHA_PIN_RE.match(bad), f"expected rejection for {bad}")

    def test_workflow_sha_pins_handles_quotes_local_and_docker_and_rejects_mismatched_quotes(
        self,
    ) -> None:
        sha1 = "a" * 40
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            wf_dir = root / ".github" / "workflows"
            wf_dir.mkdir(parents=True)
            (wf_dir / "ok.yml").write_text(
                "jobs:\n"
                "  j:\n"
                "    steps:\n"
                f"      - uses: 'actions/checkout@{sha1}' # v6\n"
                f'      - uses: "actions/setup-python@{sha1}" # v6\n'
                "      - uses: ./local/action\n"
                "      - uses: './local/quoted-action'\n"
                "      - uses: docker://alpine:3.20\n",
                encoding="utf-8",
            )
            self.assertEqual(ssot.check_workflow_sha_pins(root), [])

            (wf_dir / "bad.yml").write_text(
                "jobs:\n"
                "  j:\n"
                "    steps:\n"
                "      - uses: 'actions/checkout@v4\"\n"
                f"      - uses: 'actions/checkout@{sha1}\"\n",
                encoding="utf-8",
            )
            errors = ssot.check_workflow_sha_pins(root)
            self.assertEqual(len(errors), 2, errors)

    def test_doc_governance_invariants_rejects_stale_sha40_only(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            (tmp / "AGENTS.md").write_text("Pin a 40-char commit SHA.\n", encoding="utf-8")
            (tmp / "README.zh-CN.md").write_text("锁定 40 位 SHA。\n", encoding="utf-8")
            errors = ssot.check_doc_governance_invariants(tmp)
            self.assertEqual(len(errors), 2)

            (tmp / "AGENTS.md").write_text(
                "Pin a 40-char (SHA-1) or 64-char (SHA-256) commit SHA.\n",
                encoding="utf-8",
            )
            (tmp / "README.zh-CN.md").write_text(
                "锁定 40 位（SHA-1）/ 64 位（SHA-256）SHA。\n",
                encoding="utf-8",
            )
            self.assertEqual(ssot.check_doc_governance_invariants(tmp), [])

    def test_spec_lock_matching_is_declaration_level_and_ignores_comments(self) -> None:
        spec = """
        open PureNSA
        example (q : Q) : ∃ n : Nat, q < Q.ofNat n := Q.archimedean q
        namespace UltrafilterCheck
        open PureNSA.Ultrafilter
        example (A : Nat → Prop) : U A ∨ U (fun n => ¬ A n) := U_ultra A
        example (k : Nat) : ¬ U (fun n => n = k) := U_not_singleton k
        -- example (k : Nat) : ¬ U (fun n => n = k) := U_cofinite
        /- example : True := U_isFilter -/
        end UltrafilterCheck
        """
        self.assertTrue(ssot.spec_locks_declaration(spec, "PureNSA.Ultrafilter.U_ultra"))
        self.assertTrue(ssot.spec_locks_declaration(spec, "PureNSA.Q.archimedean"))
        self.assertTrue(ssot.spec_locks_declaration(spec, "PureNSA.Ultrafilter.U_not_singleton"))
        # 注释里的定理名、长标识符前缀以及错误命名空间的限定名都不能冒充签名锁。
        self.assertFalse(ssot.spec_locks_declaration(spec, "PureNSA.Ultrafilter.U_cofinite"))
        self.assertFalse(ssot.spec_locks_declaration(spec, "PureNSA.Ultrafilter.U_isFilter"))
        self.assertFalse(ssot.spec_locks_declaration(spec, "PureNSA.Ultrafilter.U_ultra_extra"))
        self.assertFalse(ssot.spec_locks_declaration(spec, "PureNSA.R.archimedean"))
        self.assertFalse(ssot.spec_locks_declaration("example : True := trivial", "PureNSA.Ultrafilter.U_ultra"))

    def test_spec_lock_ignores_string_and_raw_string_literals(self) -> None:
        spec_str = 'def msg : String := ":= U_ultra A"\n'
        spec_raw = 'def msg : String := r#":= PureNSA.Ultrafilter.U_ultra"#\n'
        spec_fake_open = (
            'def msg : String := "open PureNSA.Ultrafilter\\nexample := U_ultra A"\n'
        )
        self.assertFalse(ssot.spec_locks_declaration(spec_str, "PureNSA.Ultrafilter.U_ultra"))
        self.assertFalse(ssot.spec_locks_declaration(spec_raw, "PureNSA.Ultrafilter.U_ultra"))
        self.assertFalse(ssot.spec_locks_declaration(spec_fake_open, "PureNSA.Ultrafilter.U_ultra"))

    def test_spec_lock_enforces_namespace_disambiguation(self) -> None:
        unrelated_ns = """
        namespace Foo
        example (x : Nat) : True := archimedean x
        example (x : Nat) : True := Foo.archimedean x
        end Foo
        """
        self.assertFalse(ssot.spec_locks_declaration(unrelated_ns, "PureNSA.Q.archimedean"))
        self.assertFalse(ssot.spec_locks_declaration(unrelated_ns, "PureNSA.R.archimedean"))

        # Unopened short name at root must not satisfy either namespace.
        bare_root = "example (x : Nat) : True := archimedean x\n"
        self.assertFalse(ssot.spec_locks_declaration(bare_root, "PureNSA.Q.archimedean"))
        self.assertFalse(ssot.spec_locks_declaration(bare_root, "PureNSA.R.archimedean"))

        # Explicit full qualification works even inside an unrelated namespace.
        explicit_fq = """
        namespace Foo
        example (q : Q) : True := PureNSA.Q.archimedean q
        example (r : R) : True := _root_.PureNSA.R.archimedean r
        end Foo
        """
        self.assertTrue(ssot.spec_locks_declaration(explicit_fq, "PureNSA.Q.archimedean"))
        self.assertTrue(ssot.spec_locks_declaration(explicit_fq, "PureNSA.R.archimedean"))
        self.assertFalse(
            ssot.spec_locks_declaration(
                "namespace PureNSA.Q\nexample : True := _root_.archimedean x\nend PureNSA.Q\n",
                "PureNSA.Q.archimedean",
            )
        )
        self.assertFalse(
            ssot.spec_locks_declaration(
                "example : True := PureNSA.Q.archimedean.mp x\n",
                "PureNSA.Q.archimedean",
            )
        )

        # `open ... in` applies only to the immediately following command.
        open_in_spec = """
        open PureNSA.Q in
        example (q : Q) : True := archimedean q
        example (r : R) : True := archimedean r
        """
        self.assertTrue(ssot.spec_locks_declaration(open_in_spec, "PureNSA.Q.archimedean"))
        self.assertFalse(ssot.spec_locks_declaration(open_in_spec, "PureNSA.R.archimedean"))

        # `open` inside a closed section does not leak outside.
        scoped_spec = """
        section
        open PureNSA.Q
        end
        example (q : Q) : True := archimedean q
        """
        self.assertFalse(ssot.spec_locks_declaration(scoped_spec, "PureNSA.Q.archimedean"))

        # Selective, hiding, renaming, and `open scoped` rules.
        self.assertTrue(
            ssot.spec_locks_declaration(
                "open PureNSA.Q (archimedean)\nexample := archimedean q\n",
                "PureNSA.Q.archimedean",
            )
        )
        self.assertFalse(
            ssot.spec_locks_declaration(
                "open PureNSA.Q (half_add_half)\nexample := archimedean q\n",
                "PureNSA.Q.archimedean",
            )
        )
        self.assertFalse(
            ssot.spec_locks_declaration(
                "open PureNSA.Q hiding (archimedean)\nexample := archimedean q\n",
                "PureNSA.Q.archimedean",
            )
        )
        self.assertTrue(
            ssot.spec_locks_declaration(
                "open PureNSA.Q renaming archimedean → q_arch\nexample := q_arch q\n",
                "PureNSA.Q.archimedean",
            )
        )
        self.assertFalse(
            ssot.spec_locks_declaration(
                "open PureNSA.Q renaming archimedean → q_arch\nexample := archimedean q\n",
                "PureNSA.Q.archimedean",
            )
        )
        self.assertFalse(
            ssot.spec_locks_declaration(
                "open scoped PureNSA.Q\nexample := archimedean q\n",
                "PureNSA.Q.archimedean",
            )
        )

        # Direct `namespace PureNSA.Q` satisfies Q only, not R.
        ns_q_spec = "namespace PureNSA.Q\nexample := archimedean q\nend PureNSA.Q\n"
        self.assertTrue(ssot.spec_locks_declaration(ns_q_spec, "PureNSA.Q.archimedean"))
        self.assertFalse(ssot.spec_locks_declaration(ns_q_spec, "PureNSA.R.archimedean"))

        # Inline `open ... in example ...` on one line does not leak to the next line.
        inline_open_in = (
            "open PureNSA.Q in example := archimedean q\n"
            "example := archimedean r\n"
        )
        self.assertTrue(ssot.spec_locks_declaration(inline_open_in, "PureNSA.Q.archimedean"))
        self.assertFalse(ssot.spec_locks_declaration(inline_open_in, "PureNSA.R.archimedean"))
        leaked_open_in = (
            "open PureNSA.Q in example := trivial\n"
            "example := archimedean q\n"
        )
        self.assertFalse(ssot.spec_locks_declaration(leaked_open_in, "PureNSA.Q.archimedean"))
        chained_open_in = (
            "open PureNSA.Q in open PureNSA.R in example := archimedean q\n"
            "example := archimedean r\n"
        )
        self.assertTrue(ssot.spec_locks_declaration(chained_open_in, "PureNSA.Q.archimedean"))
        self.assertTrue(ssot.spec_locks_declaration(chained_open_in, "PureNSA.R.archimedean"))
        chained_open_in_leak = (
            "open PureNSA.Q in open PureNSA.R in example := trivial\n"
            "example := archimedean r\n"
        )
        self.assertFalse(ssot.spec_locks_declaration(chained_open_in_leak, "PureNSA.Q.archimedean"))
        self.assertFalse(ssot.spec_locks_declaration(chained_open_in_leak, "PureNSA.R.archimedean"))

    def test_spec_lock_ignores_local_let_and_have_inside_tactic_body(self) -> None:
        local_let = """
        open PureNSA.Q
        example : True := by
          let x := archimedean
          trivial
        """
        local_have = """
        open PureNSA.Q
        example : True := by
          have h : Nat → Prop := archimedean
          exact trivial
        """
        nested_have_by = """
        open PureNSA.Q
        example : True := by
          have h := by
            exact archimedean
          exact trivial
        """
        local_let_term = """
        open PureNSA.Q
        example : True :=
          let x := archimedean
          trivial
        """
        local_paren_let = """
        open PureNSA.Q
        example : True := by
          (let x := archimedean)
          trivial
        """
        self.assertFalse(ssot.spec_locks_declaration(local_let, "PureNSA.Q.archimedean"))
        self.assertFalse(ssot.spec_locks_declaration(local_have, "PureNSA.Q.archimedean"))
        self.assertFalse(ssot.spec_locks_declaration(nested_have_by, "PureNSA.Q.archimedean"))
        self.assertFalse(ssot.spec_locks_declaration(local_let_term, "PureNSA.Q.archimedean"))
        self.assertFalse(ssot.spec_locks_declaration(local_paren_let, "PureNSA.Q.archimedean"))

        # Top-level `:= by exact` and subsequent commands after a `:= by` block still lock.
        top_by_exact = """
        open PureNSA.Q
        example (q : Q) : True := by exact archimedean q
        """
        next_cmd_after_local = """
        open PureNSA.Q
        example : True := by
          let x := PureNSA.R.archimedean
          trivial
        example (q : Q) : True := archimedean q
        """
        default_param = """
        open PureNSA.Q
        def helper (n : Nat := 0) (q : Q) : True := archimedean q
        """
        self.assertTrue(ssot.spec_locks_declaration(top_by_exact, "PureNSA.Q.archimedean"))
        self.assertFalse(ssot.spec_locks_declaration(next_cmd_after_local, "PureNSA.R.archimedean"))
        self.assertTrue(ssot.spec_locks_declaration(next_cmd_after_local, "PureNSA.Q.archimedean"))
        self.assertTrue(ssot.spec_locks_declaration(default_param, "PureNSA.Q.archimedean"))

    def test_spec_lock_partial_end_truncates_inner_opens(self) -> None:
        # E5: partial `end B` closing part of `namespace A.B` must drop opens from `A.B`
        # without dropping opens from outside `A.B`, and outer `namespace A` stays active.
        repro = """
        namespace A.B
        open TechCore
        end B
        example : True := target
        """
        self.assertFalse(ssot.spec_locks_declaration(repro, "TechCore.target"))
        self.assertTrue(ssot.spec_locks_declaration(repro, "A.target"))

        # Preserves outer opens while dropping inner opens declared inside `namespace A.B`.
        outer_open = """
        open Outer
        namespace A.B
        open Inner
        end B
        example : True := outer_target
        example : True := inner_target
        """
        self.assertTrue(ssot.spec_locks_declaration(outer_open, "Outer.outer_target"))
        self.assertFalse(ssot.spec_locks_declaration(outer_open, "Inner.inner_target"))

        # Full `end A.B` and bare `end` still close both segments and truncate inner opens.
        full_end = """
        namespace A.B
        open TechCore
        end A.B
        example : True := target
        """
        bare_end = """
        namespace A.B
        open TechCore
        end
        example : True := target
        """
        self.assertFalse(ssot.spec_locks_declaration(full_end, "TechCore.target"))
        self.assertFalse(ssot.spec_locks_declaration(full_end, "A.target"))
        self.assertFalse(ssot.spec_locks_declaration(bare_end, "TechCore.target"))
        self.assertFalse(ssot.spec_locks_declaration(bare_end, "A.target"))

        # Multi-segment namespace with chained partial end and inner `open` between closes.
        three_seg = """
        namespace A.B.C
        open InnerC
        end C
        open InnerB
        end B
        example : True := c_target
        example : True := b_target
        example : True := a_target
        """
        self.assertFalse(ssot.spec_locks_declaration(three_seg, "InnerC.c_target"))
        self.assertFalse(ssot.spec_locks_declaration(three_seg, "InnerB.b_target"))
        self.assertTrue(ssot.spec_locks_declaration(three_seg, "A.a_target"))

        # `end A.B` must not cross a `section` boundary.
        section_guard = """
        namespace A
        section B
        open Inner
        end A.B
        example : True := target
        """
        self.assertTrue(ssot.spec_locks_declaration(section_guard, "Inner.target"))

    def test_spec_lock_allows_decl_names_containing_local_bind_keywords(self) -> None:
        # E6: top-level declarations whose names contain `set`, `let`, `have`, `replace`, etc.
        for snippet, fq in (
            ("theorem set.lock : True := TechCore.target\n", "TechCore.target"),
            ("theorem Foo.set : True := TechCore.target\n", "TechCore.target"),
            ("theorem Foo.let.bar : True := TechCore.target\n", "TechCore.target"),
            ("theorem have.lock : True := TechCore.target\n", "TechCore.target"),
            ("theorem replace.lock : True := TechCore.target\n", "TechCore.target"),
            ("theorem set' : True := TechCore.target\n", "TechCore.target"),
            ("theorem set : True := TechCore.target\n", "TechCore.target"),
            ("theorem replace : True := TechCore.target\n", "TechCore.target"),
            ("public theorem set.lock : True := TechCore.target\n", "TechCore.target"),
            ("open TechCore in theorem set.lock : True := target\n", "TechCore.target"),
            ("open TechCore in theorem set : True := target\n", "TechCore.target"),
        ):
            self.assertTrue(ssot.spec_locks_declaration(snippet, fq), f"expected lock for {snippet!r}")

        # Real standalone/inline local bindings must still be rejected.
        for snippet in (
            "open TechCore\n  let x := target\n",
            "open TechCore\n  (let x := target)\n",
            "open TechCore\n  have h : Prop := target\n",
            "open TechCore\n  have := target\n",
            "open TechCore\n  set x := target\n",
            "open TechCore\n  replace h := target\n",
            "open TechCore\n  suffices h : Prop := target\n",
            "open TechCore\n  obtain h := target\n",
            "open TechCore\nexample : True := let x := target\n",
            "open TechCore\nexample : True := (let x := target)\n",
            "open TechCore\ntheorem set.lock : let x := target\n",
            "open TechCore in let x := target\n",
        ):
            self.assertFalse(
                ssot.spec_locks_declaration(snippet, "TechCore.target"),
                f"expected rejection for {snippet!r}",
            )

    def test_lean_lexer_guillemet_identifier_does_not_start_comment_or_string(self) -> None:
        src = (
            "def «a /- b» : Nat := 1\n"
            "theorem t : False := sorry\n"
        )
        cleaned = lean_lexer.strip_lean_comments(src)
        self.assertIn("«a /- b»", cleaned)
        self.assertIn("sorry", cleaned)

        for snippet in (
            'def «x -- y» : Nat := 1\nsorry\n',
            'def «x " y» : Nat := 1\nsorry\n',
            'def «x r#" y» : Nat := 1\nsorry\n',
        ):
            out = lean_lexer.strip_lean_comments(snippet, blank_strings=True)
            self.assertIn("sorry", out, f"expected sorry visible for {snippet!r}, got {out!r}")

        # Inside a block comment, `«` must not suppress closing `-/`.
        self.assertEqual(lean_lexer.strip_lean_comments("/- « -/ sorry").strip(), "sorry")

    def test_lean_lexer_validates_char_literal_hex_and_unicode_escapes(self) -> None:
        valid_literals = (
            r"'\x00'",
            r"'\x41'",
            r"'\xFF'",
            r"'\xff'",
            r"'\u0041'",
            r"'\uD7FF'",
            r"'\uE000'",
            r"'\uffff'",
            r"'\u{0}'",
            r"'\u{41}'",
            r"'\u{0041}'",
            r"'\u{10FFFF}'",
            r"'\u{10ffff}'",
        )
        for lit in valid_literals:
            self.assertEqual(
                lean_lexer._match_char_literal(lit, 0),
                len(lit),
                f"expected valid char literal {lit!r}",
            )

        invalid_literals = (
            r"'\xZZ'",
            r"'\x4G'",
            r"'\x4'",
            r"'\u123G'",
            r"'\u123'",
            r"'\uD800'",
            r"'\uDFFF'",
            r"'\u{}'",
            r"'\u{12G}'",
            r"'\u{ 41}'",
            r"'\u{41 }'",
            r"'\u{110000}'",
            r"'\u{D800}'",
            r"'\u{DFFF}'",
            r"'\u{0000041}'",
            r"'\u{41",
        )
        for lit in invalid_literals:
            self.assertEqual(
                lean_lexer._match_char_literal(lit, 0),
                0,
                f"expected rejection for invalid char literal {lit!r}",
            )

        # Invalid char literal must not swallow a following comment or quote state unexpectedly.
        self.assertIn("sorry", lean_lexer.strip_lean_comments(r"def x := '\xZZ' -- c" + "\nsorry\n"))
        self.assertNotIn("-- c", lean_lexer.strip_lean_comments(r"def x := '\xZZ' -- c" + "\nsorry\n"))

    def test_workflow_sha_pins_scans_yaml_recursively(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            wf_dir = root / ".github" / "workflows"
            wf_dir.mkdir(parents=True)
            (wf_dir / "bad.yaml").write_text(
                "jobs:\n"
                "  j:\n"
                "    steps:\n"
                "      - uses: actions/checkout@v6\n",
                encoding="utf-8",
            )
            action_dir = root / ".github" / "actions" / "helper"
            action_dir.mkdir(parents=True)
            (action_dir / "action.yaml").write_text(
                "runs:\n"
                "  steps:\n"
                "    - uses: actions/setup-python@v6\n",
                encoding="utf-8",
            )
            errors = ssot.check_workflow_sha_pins(root)
            self.assertEqual(len(errors), 2, errors)
            self.assertTrue(any(".github/workflows/bad.yaml:4:" in e for e in errors), errors)
            self.assertTrue(any(".github/actions/helper/action.yaml:3:" in e for e in errors), errors)

    def test_strip_lean_comments_uses_shared_lexer(self) -> None:
        src = (
            'def s1 := "a -- b" /- c -/ sorry\n'
            'def s2 := "foo\\\\" sorry\n'
            "def c1 := '\"' sorry\n"
            'def r1 := r#"--"# sorry\n'
            "/- /- nested -/ still comment -/ sorry\n"
        )
        cleaned = ssot.strip_lean_comments(src)
        self.assertEqual(cleaned.count("sorry"), 5, cleaned)
        self.assertNotIn("nested", cleaned)
        self.assertIn("a -- b", cleaned)

    def test_audit_prints_axioms_rejects_strings_and_subnamespaces(self) -> None:
        self.assertTrue(
            ssot.audit_prints_axioms("#print axioms PureNSA.Foo\n", "PureNSA.Foo")
        )
        self.assertTrue(
            ssot.audit_prints_axioms("#print\n  axioms\tPureNSA.Foo\n", "PureNSA.Foo")
        )
        for spoof in (
            'def _ : String := "#print axioms PureNSA.Foo"\n',
            'def _ : String := r#"#print axioms PureNSA.Foo"#\n',
            "-- #print axioms PureNSA.Foo\n",
            "/- #print axioms PureNSA.Foo -/\n",
            "#print axioms PureNSA.Foo.bar\n",
            "#print axioms PureNSA.Foo_extra\n",
            "#print axioms PureNSA.Foo'\n",
            "foo#print axioms PureNSA.Foo\n",
        ):
            self.assertFalse(
                ssot.audit_prints_axioms(spoof, "PureNSA.Foo"),
                f"expected rejection for {spoof!r}",
            )

    def test_imports_of_strips_comments_and_strings(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            lean_file = Path(td) / "Sample.lean"
            lean_file.write_text(
                "import TechCore.Real -- trailing line comment\n"
                "public import TechCore.PublicReal /- inline block comment -/\n"
                "-- import TechCore.LineDead\n"
                "/- import TechCore.Dead -/\n"
                "/-\n"
                "import TechCore.BlockDead\n"
                "-/\n"
                "/- outer /- inner -/ import TechCore.NestedDead -/\n"
                "import TechCore.AfterNested\n"
                'def msg : String := "\n'
                "import TechCore.StringDead\n"
                '"\n',
                encoding="utf-8",
            )
            self.assertEqual(
                ssot.imports_of(lean_file),
                {"TechCore.Real", "TechCore.PublicReal", "TechCore.AfterNested"},
            )

    def test_extract_alignment_statements_scoped_and_fail_closed(self) -> None:
        sample = (
            "project:\n"
            "  toolchain:\n"
            '    lean: "v4.36.0"\n'
            "other:\n"
            "  statements:\n"
            '    - lean: "Other.Ignored"\n'
            "alignment:\n"
            '  namespace: "PureNSA"\n'
            "  statements:\n"
            '    - source: "A"\n'
            '      lean: "PureNSA.Q.archimedean"\n'
            "    - source: 'B'\n"
            "      lean: 'PureNSA.R.archimedean' # inline comment\n"
            "    - lean: PureNSA.R.exists_lub # unquoted\n"
            "  notes:\n"
            '    lean: "NotInStatements"\n'
        )
        stmts, errors = ssot.extract_alignment_statements(sample)
        self.assertEqual(errors, [])
        self.assertEqual(
            stmts,
            ["PureNSA.Q.archimedean", "PureNSA.R.archimedean", "PureNSA.R.exists_lub"],
        )

        malformed = (
            "alignment:\n"
            "  statements:\n"
            '    - lean: ""\n'
            '    - lean: "PureNSA.Unterminated\n'
            "    - lean: # comment only\n"
        )
        bad_stmts, bad_errors = ssot.extract_alignment_statements(malformed)
        self.assertEqual(bad_stmts, [])
        self.assertEqual(len(bad_errors), 3)

    def test_verify_ssot_passes_on_workspace(self) -> None:
        ssot.failures.clear()
        self.assertEqual(ssot.main(), 0)
        self.assertEqual(ssot.failures, [])


    def test_workflow_sha_pins_checks_flow_mappings_and_quoted_keys(self) -> None:
        sha40 = "a" * 40
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            wf = root / ".github" / "workflows" / "flow.yml"
            wf.parent.mkdir(parents=True)
            wf.write_text(
                "\n".join(
                    [
                        f"- {{ uses: actions/checkout@{sha40}, with: {{ fetch-depth: 0 }} }}",
                        f"- {{ name: step, 'uses': 'actions/setup-node@{sha40}' }}",
                        f'- "uses": actions/cache@{sha40}',
                        "# - { uses: actions/checkout@v4 }",
                        '      run: echo "uses: actions/checkout@v4"',
                        "- { uses: actions/checkout@v4 }",
                        "- { name: second, uses: actions/setup-python@v5 }",
                        '- "uses": actions/upload-artifact@v4',
                        "- 'uses': actions/download-artifact@v4",
                    ]
                )
                + "\n",
                encoding="utf-8",
            )
            errors = ssot.check_workflow_sha_pins(root)
            self.assertEqual(len(errors), 4, f"Unexpected errors: {errors}")
            joined = "\n".join(errors)
            self.assertIn("actions/checkout@v4", joined)
            self.assertIn("actions/setup-python@v5", joined)
            self.assertIn("actions/upload-artifact@v4", joined)
            self.assertIn("actions/download-artifact@v4", joined)


    def test_workflow_sha_pins_checks_flow_sequences_and_quoted_hashes(self) -> None:
        sha40 = "a" * 40
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            wf = root / ".github" / "workflows" / "flow_edge.yml"
            wf.parent.mkdir(parents=True)
            wf.write_text(
                "\n".join(
                    [
                        f"steps: [{{ uses: actions/checkout@{sha40} }}, {{ uses: actions/setup-python@v5 }}]",
                        '      - { name: "build#1", uses: actions/checkout@v4 }',
                        "      - { name: 'build''#1', uses: actions/setup-node@v4 }",
                        '      - { name: "build\\\"#1", uses: actions/cache@v4 }',
                        f'      - {{ name: "build\\\\", uses: actions/checkout@{sha40} }} # uses: actions/ignored@v1',
                        '      - { uses: "actions/upload-artifact@v4#frag" }',
                        '      run: echo "{ uses: actions/should-not-match@v1 }"',
                        '      env: { MSG: "{ uses: actions/quoted-string@v1 }" }',
                    ]
                )
                + "\n",
                encoding="utf-8",
            )
            errors = ssot.check_workflow_sha_pins(root)
            self.assertEqual(len(errors), 5, f"Unexpected errors: {errors}")
            joined = "\n".join(errors)
            self.assertIn("actions/setup-python@v5", joined)
            self.assertIn("actions/checkout@v4", joined)
            self.assertIn("actions/setup-node@v4", joined)
            self.assertIn("actions/cache@v4", joined)
            self.assertIn("actions/upload-artifact@v4#frag", joined)
            self.assertNotIn("actions/ignored@v1", joined)
            self.assertNotIn("actions/should-not-match@v1", joined)
            self.assertNotIn("actions/quoted-string@v1", joined)

    def test_spec_locks_declaration_supports_public_and_lean4_modifiers(self) -> None:
        spec = (
            "open TechCore in\n"
            "public theorem lock_one : True := by\n"
            "  let h := TechCore.LocalOnly\n"
            "  exact h\n"
            "public theorem lock_two : True := TechCore.Target\n"
            "scoped theorem lock_three : True := TechCore.ScopedTarget\n"
        )
        self.assertFalse(ssot.spec_locks_declaration(spec, "TechCore.LocalOnly"))
        self.assertTrue(ssot.spec_locks_declaration(spec, "TechCore.Target"))
        self.assertTrue(ssot.spec_locks_declaration(spec, "TechCore.ScopedTarget"))


    def test_workflow_sha_pins_detects_multiline_flow_mapping_and_skips_block_scalars(self) -> None:
        pinned = "0123456789abcdef0123456789abcdef01234567"
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            wf_dir = root / ".github" / "workflows"
            wf_dir.mkdir(parents=True)
            (wf_dir / "multiline.yml").write_text(
                "jobs:\n"
                "  j:\n"
                "    steps:\n"
                "      - { name: step1,\n"
                "          id: build, uses: actions/checkout@v4 }\n"
                "      - { name: step2,\n"
                f"          id: ok, uses: actions/checkout@{pinned} }}\n"
                "      - name: inline script with braces\n"
                "        run: |\n"
                '          echo "{ not a yaml flow mapping"\n'
                "          echo 'id: x, uses: actions/checkout@v4'\n"
                "      - name: normal after block scalar\n"
                f"        uses: actions/setup-python@{pinned}\n",
                encoding="utf-8",
            )
            errors = ssot.check_workflow_sha_pins(root)
            self.assertEqual(len(errors), 1, errors)
            self.assertIn(".github/workflows/multiline.yml:5:", errors[0])
            self.assertIn("actions/checkout@v4", errors[0])


    def test_library_version_parity_passes_and_catches_drift(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "lakefile.toml").write_text('name = "techcore"\nversion = "0.2.0"\n', encoding="utf-8")
            (root / "formalization.yaml").write_text(
                "status:\n  scope: >-\n    Formalized in v0.2.0: core modules.\n",
                encoding="utf-8",
            )
            self.assertEqual(ssot.check_library_version(root), [])

            (root / "formalization.yaml").write_text(
                "status:\n  scope: >-\n    Formalized in v0.1.0: stale scope.\n",
                encoding="utf-8",
            )
            drift_errors = ssot.check_library_version(root)
            self.assertEqual(len(drift_errors), 1)
            self.assertIn("v0.1.0", drift_errors[0])
            self.assertIn("0.2.0", drift_errors[0])

            (root / "lakefile.toml").write_text('name = "techcore"\n', encoding="utf-8")
            missing_errors = ssot.check_library_version(root)
            self.assertEqual(len(missing_errors), 1)
            self.assertIn("lakefile.toml", missing_errors[0])


if __name__ == "__main__":
    unittest.main()
