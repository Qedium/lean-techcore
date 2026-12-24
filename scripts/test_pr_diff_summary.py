"""Unit tests for scripts/pr_diff_summary.py."""

from __future__ import annotations

import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import pr_diff_summary as pds


class PrDiffSummaryTests(unittest.TestCase):
    def test_docs_and_tests_only_gets_review_fast(self) -> None:
        diff = """diff --git a/README.md b/README.md
--- a/README.md
+++ b/README.md
@@ -1,0 +2,1 @@
+Docs update
diff --git a/scripts/test_ci_router.py b/scripts/test_ci_router.py
--- a/scripts/test_ci_router.py
+++ b/scripts/test_ci_router.py
@@ -10,0 +11,2 @@
+    def test_new_case(self) -> None:
+        pass
"""
        report = pds.analyze_diff(["README.md", "scripts/test_ci_router.py"], diff)
        self.assertFalse(report["l1_spec"]["hit"])
        self.assertFalse(report["l2_tcb"]["hit"])
        self.assertEqual(report["l3_entropy"]["python_test_delta"], 1)
        self.assertEqual(report["labels"]["review"], "review:fast")
        self.assertEqual(report["labels"]["impact"], [])

    def test_proof_body_only_lean_edit_gets_review_fast(self) -> None:
        diff = """diff --git a/TechCore/Analysis/Nonstandard.lean b/TechCore/Analysis/Nonstandard.lean
--- a/TechCore/Analysis/Nonstandard.lean
+++ b/TechCore/Analysis/Nonstandard.lean
@@ -100,2 +100,3 @@
-  exact h1
+  -- refactored proof step
+  simpa using h1
"""
        report = pds.analyze_diff(["TechCore/Analysis/Nonstandard.lean"], diff)
        self.assertFalse(report["l1_spec"]["hit"])
        self.assertFalse(report["l2_tcb"]["hit"])
        self.assertEqual(report["l3_entropy"]["lean_lines_net"], 1)
        self.assertEqual(report["labels"]["review"], "review:fast")
        self.assertEqual(report["labels"]["impact"], [])

    def test_pure_module_split_cancels_l1_declarations_and_gets_review_fast(self) -> None:
        diff = """diff --git a/TechCore/Analysis/Old.lean b/TechCore/Analysis/Old.lean
--- a/TechCore/Analysis/Old.lean
+++ b/TechCore/Analysis/Old.lean
@@ -10,4 +10,0 @@
-theorem helper_bound (x : Nat) : x = x := by
-  rfl
-def helper_val (n : Nat) : Nat := n + 1
-  -- moved out
diff --git a/TechCore/Analysis/New.lean b/TechCore/Analysis/New.lean
--- a/TechCore/Analysis/New.lean
+++ b/TechCore/Analysis/New.lean
@@ -1,0 +1,4 @@
+theorem   helper_bound (x : Nat) : x = x := by -- moved comment
+  rfl
+def helper_val (n : Nat) : Nat := n + 1
+  -- moved in
"""
        report = pds.analyze_diff(
            ["TechCore/Analysis/Old.lean", "TechCore/Analysis/New.lean"], diff
        )
        self.assertFalse(report["l1_spec"]["hit"])
        self.assertEqual(report["l1_spec"]["declarations_added"], [])
        self.assertEqual(report["l1_spec"]["declarations_removed"], [])
        self.assertEqual(report["l1_spec"]["declarations_moved_count"], 2)
        self.assertFalse(report["l2_tcb"]["hit"])
        self.assertEqual(report["labels"]["review"], "review:fast")
        self.assertEqual(report["labels"]["impact"], [])
        md = pds.render_markdown(report)
        self.assertIn("moved: 2", md)

    def test_moving_declaration_with_modified_signature_triggers_deep(self) -> None:
        diff = """diff --git a/TechCore/Analysis/Old.lean b/TechCore/Analysis/Old.lean
--- a/TechCore/Analysis/Old.lean
+++ b/TechCore/Analysis/Old.lean
@@ -10,2 +10,0 @@
-theorem helper_bound (x : Nat) : x = x := by
-  rfl
diff --git a/TechCore/Analysis/New.lean b/TechCore/Analysis/New.lean
--- a/TechCore/Analysis/New.lean
+++ b/TechCore/Analysis/New.lean
@@ -1,0 +1,2 @@
+theorem helper_bound (x : Int) : x = x := by
+  rfl
"""
        report = pds.analyze_diff(
            ["TechCore/Analysis/Old.lean", "TechCore/Analysis/New.lean"], diff
        )
        self.assertTrue(report["l1_spec"]["hit"])
        self.assertEqual(report["l1_spec"]["declarations_moved_count"], 0)
        self.assertEqual(len(report["l1_spec"]["declarations_added"]), 1)
        self.assertEqual(len(report["l1_spec"]["declarations_removed"]), 1)
        self.assertIn("impact:spec", report["labels"]["impact"])
        self.assertEqual(report["labels"]["review"], "review:deep")

    def test_l1_theorem_declaration_and_spec_file_trigger_impact_spec_and_deep(self) -> None:
        diff = """diff --git a/TechCore/Analysis/Nonstandard.lean b/TechCore/Analysis/Nonstandard.lean
--- a/TechCore/Analysis/Nonstandard.lean
+++ b/TechCore/Analysis/Nonstandard.lean
@@ -200,0 +201,2 @@
+theorem new_bound (x : Nat) : x = x := by
+  rfl
"""
        report = pds.analyze_diff(["TechCore/Analysis/Nonstandard.lean"], diff)
        self.assertTrue(report["l1_spec"]["hit"])
        self.assertEqual(report["l3_entropy"]["theorem_delta"], 1)
        self.assertIn("impact:spec", report["labels"]["impact"])
        self.assertEqual(report["labels"]["review"], "review:deep")

        for spec_file in ("TechCore/SpecCheck.lean", "TechCore/Audit.lean"):
            spec_report = pds.analyze_diff([spec_file], "")
            self.assertTrue(spec_report["l1_spec"]["hit"], f"expected impact:spec for {spec_file}")
            self.assertIn("impact:spec", spec_report["labels"]["impact"])
            self.assertEqual(spec_report["labels"]["review"], "review:deep")

    def test_l2_sorry_and_tcb_files_trigger_impact_tcb_and_deep(self) -> None:
        diff = """diff --git a/TechCore/Analysis/Nonstandard.lean b/TechCore/Analysis/Nonstandard.lean
--- a/TechCore/Analysis/Nonstandard.lean
+++ b/TechCore/Analysis/Nonstandard.lean
@@ -50,0 +51,2 @@
+  -- sorry in comment should be ignored
+  sorry
"""
        report = pds.analyze_diff(["TechCore/Analysis/Nonstandard.lean"], diff)
        self.assertTrue(report["l2_tcb"]["hit"])
        self.assertEqual(len(report["l2_tcb"]["unsafe_additions"]), 1)
        self.assertEqual(report["l2_tcb"]["unsafe_additions"][0]["token"], "sorry")
        self.assertIn("impact:tcb", report["labels"]["impact"])
        self.assertEqual(report["labels"]["review"], "review:deep")

        for tcb_path in (
            "lean-toolchain",
            "lakefile.toml",
            "lake-manifest.json",
            ".github/workflows/ci.yml",
            "scripts/verify_ssot.py",
        ):
            r = pds.analyze_diff([tcb_path], "")
            self.assertTrue(r["l2_tcb"]["hit"], f"expected impact:tcb for {tcb_path}")
            self.assertIn("impact:tcb", r["labels"]["impact"])
            self.assertEqual(r["labels"]["review"], "review:deep")

    def test_comment_only_sorry_does_not_trigger_tcb(self) -> None:
        diff = """diff --git a/TechCore/Analysis/Nonstandard.lean b/TechCore/Analysis/Nonstandard.lean
--- a/TechCore/Analysis/Nonstandard.lean
+++ b/TechCore/Analysis/Nonstandard.lean
@@ -10,0 +11,1 @@
+-- never use sorry or axiom here
"""
        report = pds.analyze_diff(["TechCore/Analysis/Nonstandard.lean"], diff)
        self.assertFalse(report["l2_tcb"]["hit"])
        self.assertEqual(report["l2_tcb"]["unsafe_additions"], [])

    def test_python_test_drop_triggers_review_deep(self) -> None:
        diff = """diff --git a/scripts/test_verify_ssot.py b/scripts/test_verify_ssot.py
--- a/scripts/test_verify_ssot.py
+++ b/scripts/test_verify_ssot.py
@@ -20,2 +20,0 @@
-    def test_removed_case(self) -> None:
-        pass
"""
        report = pds.analyze_diff(["scripts/test_verify_ssot.py"], diff)
        self.assertTrue(report["l3_entropy"]["test_drop"])
        self.assertEqual(report["l3_entropy"]["python_test_delta"], -1)
        self.assertEqual(report["labels"]["review"], "review:deep")

    def test_render_markdown_contains_sticky_marker(self) -> None:
        report = pds.analyze_diff(["README.md"], "")
        md = pds.render_markdown(report)
        self.assertIn(pds.MARKER, md)
        self.assertIn("`review:fast`", md)

    def test_lexer_aware_comment_and_string_handling(self) -> None:
        cases_triggering_sorry = [
            '  def x := "a -- b" /- c -/ sorry',
            '  def x := "foo\\\\" sorry',
            "  def x := '\"' sorry",
            '  def x := r#"--"# sorry',
            "  /- /- nested -/ still comment -/ sorry",
        ]
        for line in cases_triggering_sorry:
            diff = (
                "diff --git a/TechCore/Analysis/Test.lean b/TechCore/Analysis/Test.lean\n"
                "--- a/TechCore/Analysis/Test.lean\n"
                "+++ b/TechCore/Analysis/Test.lean\n"
                "@@ -1,0 +1,1 @@\n"
                f"+{line}\n"
            )
            report = pds.analyze_diff(["TechCore/Analysis/Test.lean"], diff)
            self.assertTrue(report["l2_tcb"]["hit"], f"expected TCB hit for: {line!r}")
            tokens = [u["token"] for u in report["l2_tcb"]["unsafe_additions"]]
            self.assertIn("sorry", tokens, f"expected 'sorry' for: {line!r}")

        cases_clean = [
            '  def msg := "sorry"',
            '  def msg := r#"sorry"#',
            "  -- sorry",
            '  def s := "escaped \\" sorry"',
        ]
        for line in cases_clean:
            diff = (
                "diff --git a/TechCore/Analysis/Test.lean b/TechCore/Analysis/Test.lean\n"
                "--- a/TechCore/Analysis/Test.lean\n"
                "+++ b/TechCore/Analysis/Test.lean\n"
                "@@ -1,0 +1,1 @@\n"
                f"+{line}\n"
            )
            report = pds.analyze_diff(["TechCore/Analysis/Test.lean"], diff)
            self.assertFalse(report["l2_tcb"]["hit"], f"unexpected TCB hit for: {line!r}")
            self.assertEqual(report["l2_tcb"]["unsafe_additions"], [], f"for: {line!r}")

    def test_hardened_tcb_tokens_and_attributed_axioms(self) -> None:
        cases = [
            ("@[implemented_by foo] def f : Nat := 0", ["implemented_by"]),
            ('@[extern "c_fn"] def f : Nat := 0', ["extern"]),
            ("unsafe def f : Nat := 0", ["unsafe"]),
            ("@[simp] axiom bad : False", ["axiom"]),
            ('@[extern "c_fn"] axiom bad : True', ["extern", "axiom"]),
        ]
        for line, expected_tokens in cases:
            diff = (
                "diff --git a/TechCore/Analysis/Test.lean b/TechCore/Analysis/Test.lean\n"
                "--- a/TechCore/Analysis/Test.lean\n"
                "+++ b/TechCore/Analysis/Test.lean\n"
                "@@ -1,0 +1,1 @@\n"
                f"+{line}\n"
            )
            report = pds.analyze_diff(["TechCore/Analysis/Test.lean"], diff)
            self.assertTrue(report["l2_tcb"]["hit"], f"expected TCB hit for: {line!r}")
            tokens = [u["token"] for u in report["l2_tcb"]["unsafe_additions"]]
            for tok in expected_tokens:
                self.assertIn(tok, tokens, f"expected {tok!r} in {tokens!r} for: {line!r}")
            self.assertIn("impact:tcb", report["labels"]["impact"])
            self.assertEqual(report["labels"]["review"], "review:deep")


    def test_deleted_lean_file_triggers_impact_spec_and_deep(self) -> None:
        diff = """diff --git a/TechCore/Analysis/Obsolete.lean b/TechCore/Analysis/Obsolete.lean
deleted file mode 100644
--- a/TechCore/Analysis/Obsolete.lean
+++ /dev/null
@@ -1,2 +0,0 @@
-theorem obsolete_bound (x : Nat) : x = x := by
-  rfl
"""
        report = pds.analyze_diff(["TechCore/Analysis/Obsolete.lean"], diff)
        self.assertTrue(report["l1_spec"]["hit"])
        self.assertEqual(len(report["l1_spec"]["declarations_removed"]), 1)
        self.assertEqual(report["l3_entropy"]["theorem_delta"], -1)
        self.assertIn("impact:spec", report["labels"]["impact"])
        self.assertEqual(report["labels"]["review"], "review:deep")

    def test_deleted_python_test_file_triggers_test_drop_and_deep(self) -> None:
        diff = """diff --git a/scripts/test_obsolete.py b/scripts/test_obsolete.py
deleted file mode 100644
--- a/scripts/test_obsolete.py
+++ /dev/null
@@ -1,3 +0,0 @@
-class ObsoleteTests:
-    def test_deleted_guard(self) -> None:
-        pass
"""
        report = pds.analyze_diff(["scripts/test_obsolete.py"], diff)
        self.assertTrue(report["l3_entropy"]["test_drop"])
        self.assertEqual(report["l3_entropy"]["python_test_delta"], -1)
        self.assertEqual(report["labels"]["review"], "review:deep")

    def test_diff_header_timestamp_suffix_and_old_path_isolation(self) -> None:
        diff = (
            "diff --git a/TechCore/Analysis/Deleted.lean b/TechCore/Analysis/Deleted.lean\n"
            "--- a/TechCore/Analysis/Deleted.lean\t2026-12-24 00:00:00 +0000\n"
            "+++ /dev/null\t2026-12-24 00:00:00 +0000\n"
            "@@ -1,2 +0,0 @@\n"
            "-theorem ts_deleted (x : Nat) : x = x := by\n"
            "-  rfl\n"
            "--- /dev/null\n"
            "+++ /dev/null\n"
            "@@ -1,1 +0,0 @@\n"
            "-theorem orphan_should_not_leak (x : Nat) : x = x := rfl\n"
        )
        parsed = pds.parse_unified_diff(diff)
        self.assertEqual(list(parsed.keys()), ["TechCore/Analysis/Deleted.lean"])
        self.assertEqual(
            parsed["TechCore/Analysis/Deleted.lean"]["removed"],
            ["theorem ts_deleted (x : Nat) : x = x := by", "  rfl"],
        )

if __name__ == "__main__":
    unittest.main()
