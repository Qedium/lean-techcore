import importlib.util
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parent.parent
SCRIPT_PATH = ROOT / "scripts" / "trae_hook_guard.py"
CONFIG_PATH = ROOT / ".github" / "trae-hook-guard.json"
CANONICAL_ENGINE_PATH = ROOT / "scripts" / "trae-hook-guard.canonical.mjs"

spec = importlib.util.spec_from_file_location("trae_hook_guard", SCRIPT_PATH)
assert spec is not None and spec.loader is not None
guard = importlib.util.module_from_spec(spec)
spec.loader.exec_module(guard)


def _run_guard_cli(
    event: str,
    payload: dict[str, object] | None = None,
    *,
    env: dict[str, str] | None = None,
    extra_args: list[str] | None = None,
) -> dict[str, object]:
    cmd = [sys.executable, str(SCRIPT_PATH), "--event", event, *(extra_args or [])]
    proc = subprocess.run(
        cmd,
        input=json.dumps(payload or {}),
        capture_output=True,
        text=True,
        env=env,
        check=True,
    )
    return json.loads(proc.stdout)


class TraeHookGuardLauncherTest(unittest.TestCase):
    def test_repo_config_and_canonical_engine_present(self) -> None:
        self.assertTrue(CONFIG_PATH.is_file())
        self.assertTrue(CANONICAL_ENGINE_PATH.is_file())
        lines = CONFIG_PATH.read_text(encoding="utf-8").splitlines()
        self.assertLess(len(lines), 30)
        cfg = json.loads(CONFIG_PATH.read_text(encoding="utf-8"))
        self.assertEqual(cfg["repo"], "lean-techcore")
        self.assertIn("humanGateLabels", cfg)
        self.assertIn("needs-human-review", cfg["humanGateLabels"])
        self.assertIn("review:deep", cfg["humanGateLabels"])
        self.assertIn("impact:tcb", cfg["humanGateLabels"])
        self.assertIn("human:architecture", cfg["humanGateLabels"])

    def test_engine_resolution_priority(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            repo = base / "lean-techcore"
            local_fallback = repo / "scripts" / "trae-hook-guard.canonical.mjs"
            sibling = base / ".github" / "scripts" / "trae-hook-guard.mjs"
            override_dir = base / "custom-cp"
            override = override_dir / "scripts" / "trae-hook-guard.mjs"

            local_fallback.parent.mkdir(parents=True)
            local_fallback.write_text("// local\n", encoding="utf-8")
            self.assertEqual(guard.resolve_engine_path(repo, env={}), local_fallback)

            sibling.parent.mkdir(parents=True)
            sibling.write_text("// sibling\n", encoding="utf-8")
            self.assertEqual(guard.resolve_engine_path(repo, env={}), sibling)

            override.parent.mkdir(parents=True)
            override.write_text("// override\n", encoding="utf-8")
            self.assertEqual(
                guard.resolve_engine_path(repo, env={"QEDIUM_CONTROL_PLANE_DIR": str(override_dir)}),
                override,
            )

    def test_default_config_injection(self) -> None:
        default_cmd = guard.build_node_command(["--event", "SessionStart"], repo_root=ROOT, env={})
        self.assertIn("--config", default_cmd)
        self.assertIn(str(CONFIG_PATH), default_cmd)

        cli_cfg_cmd = guard.build_node_command(
            ["--event", "SessionStart", "--config", "/tmp/custom.json"],
            repo_root=ROOT,
            env={},
        )
        self.assertEqual(cli_cfg_cmd.count("--config"), 1)
        self.assertNotIn(str(CONFIG_PATH), cli_cfg_cmd)

        eq_cfg_cmd = guard.build_node_command(
            ["--event", "SessionStart", "--config=/tmp/custom.json"],
            repo_root=ROOT,
            env={},
        )
        self.assertNotIn("--config", eq_cfg_cmd)

        env_cfg_cmd = guard.build_node_command(
            ["--event", "SessionStart"],
            repo_root=ROOT,
            env={"TRAE_HOOK_GUARD_CONFIG": "/tmp/custom.json"},
        )
        self.assertNotIn("--config", env_cfg_cmd)

    def test_fail_closed_when_node_missing(self) -> None:
        with mock.patch.object(guard.shutil, "which", return_value=None):
            with mock.patch("sys.stdout") as fake_stdout:
                rc = guard.main(["--event", "PreToolUse"])
                self.assertEqual(rc, 0)
                out = json.loads("".join(call.args[0] for call in fake_stdout.write.call_args_list))
                self.assertEqual(out["hookSpecificOutput"]["permissionDecision"], "deny")
                self.assertIn("node", out["hookSpecificOutput"]["permissionDecisionReason"])

            with mock.patch("sys.stdout") as fake_stdout:
                rc = guard.main(["--event", "Stop"])
                self.assertEqual(rc, 0)
                out = json.loads("".join(call.args[0] for call in fake_stdout.write.call_args_list))
                self.assertEqual(out["decision"], "block")
                self.assertIn("node", out["reason"])

            with mock.patch("sys.stdout") as fake_stdout:
                rc = guard.main(["--event", "SessionStart"])
                self.assertEqual(rc, 0)
                out = json.loads("".join(call.args[0] for call in fake_stdout.write.call_args_list))
                self.assertEqual(out["hookSpecificOutput"]["hookEventName"], "SessionStart")

    def test_session_start_outputs_official_schema_and_repo_rules(self) -> None:
        data = _run_guard_cli("SessionStart")
        hook_out = data["hookSpecificOutput"]
        self.assertEqual(hook_out["hookEventName"], "SessionStart")
        ctx = hook_out["additionalContext"]
        self.assertIsInstance(ctx, str)
        self.assertIn("lean-techcore", ctx)
        self.assertIn("lane:agent-1..4,status:in-progress", ctx)
        self.assertIn("sorry", ctx)
        self.assertIn("admit", ctx)
        self.assertIn("native_decide", ctx)
        self.assertIn("axiom", ctx)
        self.assertIn("<details><summary>简体中文</summary>", ctx)
        self.assertIn("## Summary", ctx)
        self.assertIn("## Verification", ctx)

    def test_pre_tool_use_blocks_dangerous_commands_and_protected_paths(self) -> None:
        blocked_commands = [
            "rm -rf /",
            "git push --force origin feat/x",
            "git push origin main",
            "git reset --hard HEAD~1",
            "gh pr merge 42 --squash",
        ]
        for cmd in blocked_commands:
            out = _run_guard_cli("PreToolUse", {"tool_input": {"command": cmd}})
            self.assertEqual(
                out["hookSpecificOutput"]["permissionDecision"],
                "deny",
                f"Expected deny for command: {cmd}",
            )

        blocked_paths = [
            ".trae/hooks.json",
            "scripts/trae_hook_guard.py",
            "scripts/trae-hook-guard.mjs",
            ".github/workflows/ci.yml",
            ".github/workflows/independent-kernel.yml",
            "scripts/verify_ssot.py",
            "scripts/verify_pr_governance.py",
            "lean-toolchain",
            "lakefile.toml",
        ]
        for path in blocked_paths:
            out = _run_guard_cli("PreToolUse", {"tool_input": {"file_path": path}})
            self.assertEqual(
                out["hookSpecificOutput"]["permissionDecision"],
                "deny",
                f"Expected deny for path: {path}",
            )

        allowed_inputs = [
            {"command": "python3 scripts/verify_ssot.py", "file_path": "TechCore/Algebra.lean"},
            {"file_path": "scripts/test_trae_hook_guard.py"},
            {"file_path": "README.md"},
        ]
        for tool_input in allowed_inputs:
            out = _run_guard_cli("PreToolUse", {"tool_input": tool_input})
            self.assertEqual(out, {}, f"Expected allow for: {tool_input}")

    def test_stop_peak_window_allows_and_missing_explicit_config_blocks(self) -> None:
        peak_env = {**os.environ, "TRAE_HOOK_NOW": "2026-12-16T10:30:00+08:00"}
        self.assertEqual(_run_guard_cli("Stop", {"hook_event_name": "Stop"}, env=peak_env), {})

        missing_cfg = _run_guard_cli(
            "PreToolUse",
            {"tool_input": {"file_path": "README.md"}},
            extra_args=["--config", "/nonexistent/trae-hook-guard.json"],
        )
        self.assertEqual(missing_cfg["hookSpecificOutput"]["permissionDecision"], "deny")

    def test_human_gate_labels_trigger_non_blocking_slot_handoff(self) -> None:
        node_script = """
import { loadGuardConfig, evaluateStopHook } from './scripts/trae-hook-guard.canonical.mjs';
const config = loadGuardConfig('./.github/trae-hook-guard.json');
const body = '## Progress\\n- [x] implemented\\n- [ ] waiting on human review\\n';
const handoff = evaluateStopHook(body, {
  now: '2026-12-16T22:00:00+08:00',
  config,
  source: 'PR #42',
  trackerKind: 'pr',
  prState: 'OPEN',
  isDraft: false,
  labels: ['review:deep'],
  gitState: { dirty: false, unpushed: false },
  gateResult: { ok: true },
  ciState: { ok: true },
});
const noLabel = evaluateStopHook(body, {
  now: '2026-12-16T22:00:00+08:00',
  config,
  source: 'PR #42',
  trackerKind: 'pr',
  prState: 'OPEN',
  isDraft: true,
  labels: [],
  gitState: { dirty: false, unpushed: false },
  gateResult: { ok: true },
  ciState: { ok: true },
});
console.log(JSON.stringify({ handoff, noLabel }));
"""
        proc = subprocess.run(
            ["node", "--input-type=module", "-e", node_script],
            cwd=str(ROOT),
            capture_output=True,
            text=True,
            check=True,
        )
        data = json.loads(proc.stdout)
        self.assertEqual(data["handoff"]["decision"], "allow")
        self.assertTrue(data["handoff"]["handoff"])
        self.assertEqual(data["handoff"]["matchedLabels"], ["review:deep"])
        self.assertEqual(data["noLabel"]["decision"], "block")


if __name__ == "__main__":
    unittest.main()
