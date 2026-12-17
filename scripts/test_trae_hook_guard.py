import importlib.util
import json
import os
import subprocess
import sys
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parent.parent
SCRIPT_PATH = ROOT / "scripts" / "trae_hook_guard.py"

spec = importlib.util.spec_from_file_location("trae_hook_guard", SCRIPT_PATH)
assert spec is not None and spec.loader is not None
guard = importlib.util.module_from_spec(spec)
spec.loader.exec_module(guard)


class TraeHookGuardTest(unittest.TestCase):
    def test_pre_tool_use_blocks_dangerous_commands_and_protected_paths(self) -> None:
        blocked_commands = [
            "rm -rf /",
            "rm -rf ~",
            "rm -rf $HOME",
            "git push --force origin feat/x",
            "git push -f origin feat/x",
            "git push --force-with-lease origin feat/x",
            "git push origin main",
            "git push origin master",
            "git push origin HEAD:main",
            "git reset --hard HEAD~1",
            "gh pr merge 42 --squash",
        ]
        for cmd in blocked_commands:
            verdict = guard.evaluate_pre_tool_use({"tool_input": {"command": cmd}})
            self.assertEqual(verdict["decision"], "block", f"Expected block for: {cmd}")

        blocked_paths = [
            ".trae/hooks.json",
            "scripts/trae_hook_guard.py",
            ".github/workflows/ci.yml",
            ".github/workflows/independent-kernel.yml",
            "scripts/verify_ssot.py",
            "scripts/verify_pr_governance.py",
            "lean-toolchain",
            "lakefile.toml",
            "TODO.md",
            "./todo.md",
            "/TODO.md",
        ]
        for path in blocked_paths:
            verdict = guard.evaluate_pre_tool_use({"tool_input": {"file_path": path}})
            self.assertEqual(verdict["decision"], "block", f"Expected block for: {path}")

        allowed_inputs = [
            {"command": "python3 scripts/verify_ssot.py", "file_path": "TechCore/Algebra.lean"},
            {"command": "lake build", "file_path": "TechCore.lean"},
            {"command": "gh pr view 42"},
            {"file_path": "scripts/test_trae_hook_guard.py"},
            {"file_path": "README.md"},
            {"file_path": "README.zh-CN.md"},
        ]
        for tool_input in allowed_inputs:
            verdict = guard.evaluate_pre_tool_use({"tool_input": tool_input})
            self.assertEqual(verdict["decision"], "allow", f"Expected allow for: {tool_input}")

    def test_session_start_outputs_official_json_schema_and_concise_rules(self) -> None:
        proc = subprocess.run(
            [sys.executable, str(SCRIPT_PATH), "--event", "SessionStart"],
            input="{}",
            capture_output=True,
            text=True,
            check=True,
        )
        data = json.loads(proc.stdout)
        hook_out = data["hookSpecificOutput"]
        self.assertEqual(hook_out["hookEventName"], "SessionStart")
        ctx = hook_out["additionalContext"]
        self.assertIsInstance(ctx, str)
        lines = [line for line in ctx.splitlines() if line.strip()]
        self.assertLessEqual(len(lines), 12)
        self.assertIn("lane:agent-1..4,status:in-progress", ctx)
        self.assertIn("sorry", ctx)
        self.assertIn("admit", ctx)
        self.assertIn("native_decide", ctx)
        self.assertIn("axiom", ctx)
        self.assertIn("<details><summary>简体中文</summary>", ctx)
        self.assertIn("## Summary", ctx)
        self.assertIn("## Verification", ctx)

    def test_cli_protocol_outputs_official_json_shapes(self) -> None:
        denied = subprocess.run(
            [sys.executable, str(SCRIPT_PATH), "--event", "PreToolUse"],
            input=json.dumps({"tool_input": {"command": "gh pr merge 42 --squash"}}),
            capture_output=True,
            text=True,
            check=True,
        )
        denied_json = json.loads(denied.stdout)
        self.assertEqual(denied_json["hookSpecificOutput"]["hookEventName"], "PreToolUse")
        self.assertEqual(denied_json["hookSpecificOutput"]["permissionDecision"], "deny")
        self.assertIn("gh pr merge", denied_json["hookSpecificOutput"]["permissionDecisionReason"])

        allowed = subprocess.run(
            [sys.executable, str(SCRIPT_PATH), "--event", "PreToolUse"],
            input=json.dumps({"tool_input": {"file_path": "TechCore/Algebra.lean"}}),
            capture_output=True,
            text=True,
            check=True,
        )
        self.assertEqual(json.loads(allowed.stdout), {})

        peak_env = {**os.environ, "TRAE_HOOK_NOW": "2026-12-16T10:30:00+08:00"}
        peak = subprocess.run(
            [sys.executable, str(SCRIPT_PATH), "--event", "Stop"],
            input=json.dumps({"hook_event_name": "Stop"}),
            capture_output=True,
            text=True,
            env=peak_env,
            check=True,
        )
        self.assertEqual(json.loads(peak.stdout), {})

    def test_schedule_windows_follow_utc8_peak_wrap_up_and_off_peak(self) -> None:
        self.assertEqual(
            guard.get_trae_schedule_window(guard.resolve_hook_now("2026-12-16T10:00:00+08:00"))[
                "mode"
            ],
            "peak",
        )
        self.assertEqual(
            guard.get_trae_schedule_window(guard.resolve_hook_now("2026-12-16T15:30:00+08:00"))[
                "mode"
            ],
            "peak",
        )
        self.assertEqual(
            guard.get_trae_schedule_window(guard.resolve_hook_now("2026-12-16T08:45:00+08:00"))[
                "mode"
            ],
            "wrap_up",
        )
        self.assertEqual(
            guard.get_trae_schedule_window(guard.resolve_hook_now("2026-12-16T13:45:00+08:00"))[
                "mode"
            ],
            "wrap_up",
        )
        self.assertEqual(
            guard.get_trae_schedule_window(guard.resolve_hook_now("2026-12-16T18:05:00+08:00"))[
                "mode"
            ],
            "off_peak",
        )
        self.assertEqual(
            guard.get_trae_schedule_window(guard.resolve_hook_now("2026-12-16T12:30:00+08:00"))[
                "mode"
            ],
            "off_peak",
        )
        self.assertEqual(
            guard.get_trae_schedule_window(guard.resolve_hook_now("2026-12-19T10:00:00+08:00"))[
                "mode"
            ],
            "off_peak",
        )

    def test_extract_pending_tasks_distinguishes_pr_progress_and_metadata(self) -> None:
        pr_body = (
            "## Summary\n- [ ] ignored summary box\n"
            "## Progress\n- [x] done item\n- [ ] prove lemma in TechCore\n"
            "## Checklist\n- [ ] ignored metadata box\n"
        )
        self.assertEqual(
            guard.extract_pending_tracker_tasks(pr_body, "pr"),
            ["prove lemma in TechCore"],
        )

        issue_body = (
            "## Tasks\n- [x] finished\n- [ ] add TechCore/SpecCheck lock\n"
            "## Verification\n- [ ] ignored verification box\n"
        )
        self.assertEqual(
            guard.extract_pending_tracker_tasks(issue_body, "issue"),
            ["add TechCore/SpecCheck lock"],
        )

    def test_stop_hook_enforces_tasks_gates_and_wrap_up_sync(self) -> None:
        peak_verdict = guard.evaluate_stop_hook(
            "## Tasks\n- [ ] pending",
            now="2026-12-16T10:30:00+08:00",
            git_state={"dirty": True, "unpushed": True},
        )
        self.assertEqual(peak_verdict["decision"], "allow")

        wrap_dirty = guard.evaluate_stop_hook(
            "## Tasks\n- [ ] pending",
            now="2026-12-16T08:40:00+08:00",
            git_state={"dirty": True, "unpushed": False},
        )
        self.assertEqual(wrap_dirty["decision"], "block")
        self.assertIn("git commit", wrap_dirty["reason"])

        wrap_ci_fail = guard.evaluate_stop_hook(
            "## Tasks\n- [ ] pending",
            now="2026-12-16T08:40:00+08:00",
            git_state={"dirty": False, "unpushed": False},
            ci_state={"ok": False, "summary": "PR #12 有 1 项 CI 检查失败：build-and-audit"},
        )
        self.assertEqual(wrap_ci_fail["decision"], "block")
        self.assertIn("build-and-audit", wrap_ci_fail["reason"])

        wrap_clean = guard.evaluate_stop_hook(
            "## Tasks\n- [ ] pending",
            now="2026-12-16T08:40:00+08:00",
            git_state={"dirty": False, "unpushed": False},
            ci_state={"ok": True},
        )
        self.assertEqual(wrap_clean["decision"], "allow")

        off_pending = guard.evaluate_stop_hook(
            "## Tasks\n- [ ] finish kernel audit",
            now="2026-12-16T20:00:00+08:00",
            source="Issue #19",
        )
        self.assertEqual(off_pending["decision"], "block")
        self.assertIn("finish kernel audit", off_pending["reason"])

        off_gate_fail = guard.evaluate_stop_hook(
            "## Tasks\n- [x] done",
            now="2026-12-16T20:00:00+08:00",
            gate_result={"ok": False, "summary": "verify_ssot 退出码 1"},
        )
        self.assertEqual(off_gate_fail["decision"], "block")
        self.assertIn("verify_ssot", off_gate_fail["reason"])

        off_clean = guard.evaluate_stop_hook(
            "## Tasks\n- [x] done",
            now="2026-12-16T20:00:00+08:00",
            gate_result={"ok": True},
            git_state={"dirty": False, "unpushed": False},
        )
        self.assertEqual(off_clean["decision"], "allow")

    def test_stop_hook_releases_merged_closed_or_open_ci_green_pr(self) -> None:
        pr_body_with_leftover_box = "## Progress\n- [x] implemented\n- [ ] optional follow-up\n"

        for terminal_state in ("MERGED", "CLOSED"):
            verdict = guard.evaluate_stop_hook(
                pr_body_with_leftover_box,
                now="2026-12-16T22:00:00+08:00",
                source="PR #42",
                tracker_kind="pr",
                git_state={"dirty": True, "unpushed": True},
                pr_state=terminal_state,
            )
            self.assertEqual(verdict["decision"], "allow", f"Expected allow for {terminal_state}")

        open_green = guard.evaluate_stop_hook(
            pr_body_with_leftover_box,
            now="2026-12-16T22:00:00+08:00",
            source="PR #42",
            tracker_kind="pr",
            git_state={"dirty": False, "unpushed": False},
            gate_result={"ok": True},
            ci_state={"ok": True},
            pr_state="OPEN",
            is_draft=False,
        )
        self.assertEqual(open_green["decision"], "allow")

        draft_with_pending = guard.evaluate_stop_hook(
            pr_body_with_leftover_box,
            now="2026-12-16T22:00:00+08:00",
            source="PR #42",
            tracker_kind="pr",
            git_state={"dirty": False, "unpushed": False},
            gate_result={"ok": True},
            ci_state={"ok": True},
            pr_state="OPEN",
            is_draft=True,
        )
        self.assertEqual(draft_with_pending["decision"], "block")
        self.assertIn("optional follow-up", draft_with_pending["reason"])

        open_dirty = guard.evaluate_stop_hook(
            pr_body_with_leftover_box,
            now="2026-12-16T22:00:00+08:00",
            source="PR #42",
            tracker_kind="pr",
            git_state={"dirty": True, "unpushed": False},
            gate_result={"ok": True},
            ci_state={"ok": True},
            pr_state="OPEN",
            is_draft=False,
        )
        self.assertEqual(open_dirty["decision"], "block")

        open_ci_red = guard.evaluate_stop_hook(
            pr_body_with_leftover_box,
            now="2026-12-16T22:00:00+08:00",
            source="PR #42",
            tracker_kind="pr",
            git_state={"dirty": False, "unpushed": False},
            gate_result={"ok": True},
            ci_state={"ok": False, "summary": "PR #42 有 1 项 CI 检查失败：build-and-audit"},
            pr_state="OPEN",
            is_draft=False,
        )
        self.assertEqual(open_ci_red["decision"], "block")

    def test_remote_parsing_and_rest_api_fallback(self) -> None:
        self.assertEqual(
            guard.parse_github_repo_from_remote("https://github.com/Qedium/lean-techcore.git"),
            ("Qedium", "lean-techcore"),
        )
        self.assertEqual(
            guard.parse_github_repo_from_remote("git@github.com:Qedium/lean-techcore.git"),
            ("Qedium", "lean-techcore"),
        )

        def fake_fetch(url: str, headers: dict[str, str], timeout: float) -> object:
            if "/pulls?" in url:
                return [
                    {
                        "number": 42,
                        "state": "open",
                        "draft": False,
                        "body": "## Progress\n- [ ] test task",
                    }
                ]
            return None

        tracker = guard.fetch_github_tracker_via_api(
            owner="Qedium",
            repo="lean-techcore",
            branch="feat/trae-hook-guard",
            fetch_json=fake_fetch,
        )
        self.assertEqual(
            tracker,
            {
                "source": "PR #42",
                "tracker_kind": "pr",
                "body": "## Progress\n- [ ] test task",
                "state": "OPEN",
                "is_draft": False,
            },
        )

    def test_ci_watchman_blocks_failing_ci_and_classifies_rollup(self) -> None:
        failed, pending = guard.classify_ci_rollup(
            [
                {"name": "build-and-audit", "status": "COMPLETED", "conclusion": "FAILURE"},
                {"name": "nanoda-replay", "status": "IN_PROGRESS", "conclusion": ""},
                {"name": "pr-governance", "status": "COMPLETED", "conclusion": "SUCCESS"},
            ]
        )
        self.assertEqual(failed, ["build-and-audit"])
        self.assertEqual(pending, ["nanoda-replay"])

        verdict = guard.evaluate_stop_hook(
            "- [x] done",
            now="2026-12-16T22:00:00+08:00",
            git_state={"dirty": False, "unpushed": False},
            gate_result={"ok": True},
            ci_state={"ok": False, "summary": "PR #1 有 1 项 CI 检查失败：build-and-audit"},
        )
        self.assertEqual(verdict["decision"], "block")
        self.assertIn("build-and-audit", verdict["reason"])

    def test_classify_ci_rollup_deduplicates_superseded_cancelled_runs(self) -> None:
        failed, pending = guard.classify_ci_rollup(
            [
                {"name": "build-and-audit", "status": "COMPLETED", "conclusion": "CANCELLED"},
                {"name": "build-and-audit", "status": "COMPLETED", "conclusion": "SUCCESS"},
                {"name": "pr-governance", "status": "COMPLETED", "conclusion": "SKIPPED"},
                {"name": "pr-governance", "status": "COMPLETED", "conclusion": "CANCELLED"},
                {"name": "nanoda-replay", "status": "COMPLETED", "conclusion": "CANCELLED"},
                {"name": "nanoda-replay", "status": "COMPLETED", "conclusion": "NEUTRAL"},
            ]
        )
        self.assertEqual(failed, [])
        self.assertEqual(pending, [])

        # Newer failure still beats older success when timestamps are present.
        failed_ts, pending_ts = guard.classify_ci_rollup(
            [
                {
                    "name": "build-and-audit",
                    "status": "COMPLETED",
                    "conclusion": "SUCCESS",
                    "completedAt": "2026-12-17T01:00:00Z",
                },
                {
                    "name": "build-and-audit",
                    "status": "COMPLETED",
                    "conclusion": "FAILURE",
                    "completedAt": "2026-12-17T01:05:00Z",
                },
                {
                    "name": "nanoda-replay",
                    "status": "COMPLETED",
                    "conclusion": "CANCELLED",
                    "completedAt": "2026-12-17T01:00:00Z",
                },
                {
                    "name": "nanoda-replay",
                    "status": "IN_PROGRESS",
                    "conclusion": "",
                    "startedAt": "2026-12-17T01:06:00Z",
                },
            ]
        )
        self.assertEqual(failed_ts, ["build-and-audit"])
        self.assertEqual(pending_ts, ["nanoda-replay"])

        # Standalone cancelled run with no newer pass still fails.
        failed_only, pending_only = guard.classify_ci_rollup(
            [{"name": "Orphan", "status": "COMPLETED", "conclusion": "CANCELLED"}]
        )
        self.assertEqual(failed_only, ["Orphan"])
        self.assertEqual(pending_only, [])

    def test_check_pr_ci_status_gh_and_rest_fallback(self) -> None:
        head_sha = "a" * 40
        with (
            mock.patch.dict(os.environ, {}, clear=False),
            mock.patch.object(guard, "_run_git", return_value=head_sha),
            mock.patch.object(
                guard,
                "_fetch_pr_ci_via_gh",
                return_value={
                    "number": 42,
                    "state": "OPEN",
                    "isDraft": False,
                    "headRefOid": head_sha,
                    "statusCheckRollup": [
                        {"name": "build-and-audit", "status": "COMPLETED", "conclusion": "SUCCESS"}
                    ],
                },
            ),
        ):
            res = guard.check_pr_ci_status(str(ROOT), poll_budget_seconds=0.0)
            self.assertEqual(res, {"ok": True, "pr_state": "OPEN", "is_draft": False})

        with (
            mock.patch.object(guard, "_run_git", return_value=head_sha),
            mock.patch.object(guard, "_fetch_pr_ci_via_gh", return_value=None),
            mock.patch.object(
                guard,
                "_fetch_commit_ci_via_public_rest",
                return_value=[
                    {"name": "build-and-audit", "status": "COMPLETED", "conclusion": "FAILURE"}
                ],
            ),
        ):
            res = guard.check_pr_ci_status(str(ROOT), poll_budget_seconds=0.0)
            self.assertFalse(res["ok"])
            self.assertIn("build-and-audit", res["summary"])


if __name__ == "__main__":
    unittest.main()
