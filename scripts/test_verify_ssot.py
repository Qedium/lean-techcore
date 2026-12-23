"""Unit tests for scripts/verify_ssot.py."""

from __future__ import annotations

import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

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
        example (A : Nat → Prop) : U A ∨ U (fun n => ¬ A n) := U_ultra A
        example (q : Q) : ∃ n : Nat, q < Q.ofNat n := Q.archimedean q
        example (k : Nat) : ¬ U (fun n => n = k) := U_not_singleton k
        -- example (k : Nat) : ¬ U (fun n => n = k) := U_cofinite
        /- example : True := U_isFilter -/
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

    def test_verify_ssot_passes_on_workspace(self) -> None:
        ssot.failures.clear()
        self.assertEqual(ssot.main(), 0)
        self.assertEqual(ssot.failures, [])


if __name__ == "__main__":
    unittest.main()
