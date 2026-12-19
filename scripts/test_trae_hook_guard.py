import json
import os
import re
import shutil
import subprocess
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CONFIG_PATH = ROOT / ".github" / "trae-hook-guard.json"
LEGACY_WRAPPER_PATH = ROOT / "scripts" / "trae_hook_guard.py"
LEGACY_FALLBACK_PATH = ROOT / "scripts" / "trae-hook-guard.canonical.mjs"


def _resolve_sibling_engine() -> Path | None:
    candidates: list[Path] = []
    cp_dir = os.environ.get("QEDIUM_CONTROL_PLANE_DIR")
    if cp_dir:
        candidates.append(Path(cp_dir) / "scripts" / "trae-hook-guard.mjs")
    candidates.append(ROOT.parent / ".github" / "scripts" / "trae-hook-guard.mjs")
    for candidate in candidates:
        if candidate.is_file():
            return candidate
    return None


SIBLING_ENGINE_PATH = _resolve_sibling_engine()
HAS_SIBLING_ENGINE = SIBLING_ENGINE_PATH is not None and shutil.which("node") is not None


def _run_sibling_cli(
    event: str,
    payload: dict[str, object] | None = None,
    *,
    env: dict[str, str] | None = None,
    extra_args: list[str] | None = None,
) -> dict[str, object]:
    assert SIBLING_ENGINE_PATH is not None
    cmd = ["node", str(SIBLING_ENGINE_PATH), "--event", event]
    if extra_args is None or not any(
        arg == "--config" or arg.startswith("--config=") for arg in extra_args
    ):
        cmd.extend(["--config", str(CONFIG_PATH)])
    cmd.extend(extra_args or [])
    proc = subprocess.run(
        cmd,
        cwd=str(ROOT),
        input=json.dumps(payload or {}),
        capture_output=True,
        text=True,
        env=env,
        check=True,
    )
    return json.loads(proc.stdout)


class TraeHookGuardConfigTest(unittest.TestCase):
    def test_legacy_wrappers_removed(self) -> None:
        self.assertFalse(
            LEGACY_WRAPPER_PATH.exists(),
            "Transitional scripts/trae_hook_guard.py should be removed",
        )
        self.assertFalse(
            LEGACY_FALLBACK_PATH.exists(),
            "Transitional scripts/trae-hook-guard.canonical.mjs should be removed",
        )

    def test_config_schema_and_contract(self) -> None:
        self.assertTrue(CONFIG_PATH.is_file())
        lines = CONFIG_PATH.read_text(encoding="utf-8").splitlines()
        self.assertLess(len(lines), 30)

        cfg = json.loads(CONFIG_PATH.read_text(encoding="utf-8"))
        self.assertIsInstance(cfg, dict)
        self.assertEqual(cfg["repo"], "lean-techcore")
        self.assertIsInstance(cfg["includeCheckHint"], bool)

        expected_keys = {
            "repo",
            "sessionStartContext",
            "includeCheckHint",
            "humanGateLabels",
            "protectedExact",
            "protectedPrefixes",
            "protectedRegexes",
            "localGates",
        }
        self.assertTrue(expected_keys.issubset(cfg.keys()))

        ctx_lines = cfg["sessionStartContext"]
        self.assertIsInstance(ctx_lines, list)
        self.assertGreater(len(ctx_lines), 0)
        self.assertTrue(all(isinstance(line, str) and line.strip() for line in ctx_lines))
        ctx = "\n".join(ctx_lines)
        self.assertIn("lean-techcore", ctx)
        self.assertIn("lane:agent-1..4,status:in-progress", ctx)
        self.assertIn("sorry", ctx)
        self.assertIn("admit", ctx)
        self.assertIn("native_decide", ctx)
        self.assertIn("axiom", ctx)
        self.assertIn("<details><summary>简体中文</summary>", ctx)
        self.assertIn("## Summary", ctx)
        self.assertIn("## Verification", ctx)
        self.assertNotIn("trae_hook_guard.py", ctx)

        labels = cfg["humanGateLabels"]
        self.assertIsInstance(labels, list)
        for required_label in (
            "review:deep",
            "impact:tcb",
            "human:architecture",
            "needs-human-review",
        ):
            self.assertIn(required_label, labels)

        protected_exact = cfg["protectedExact"]
        self.assertIsInstance(protected_exact, list)
        self.assertTrue(all(isinstance(p, str) and p for p in protected_exact))
        self.assertIn(".trae/hooks.json", protected_exact)
        self.assertIn("lean-toolchain", protected_exact)
        self.assertIn("lakefile.toml", protected_exact)
        self.assertNotIn("scripts/trae_hook_guard.py", protected_exact)

        protected_prefixes = cfg["protectedPrefixes"]
        self.assertIsInstance(protected_prefixes, list)
        self.assertIn(".github/workflows/", protected_prefixes)

        protected_regexes = cfg["protectedRegexes"]
        self.assertIsInstance(protected_regexes, list)
        self.assertGreater(len(protected_regexes), 0)
        compiled = [re.compile(pattern) for pattern in protected_regexes]
        self.assertTrue(any(r.search("scripts/verify_ssot.py") for r in compiled))
        self.assertTrue(any(r.search("scripts/verify_pr_governance.py") for r in compiled))
        self.assertFalse(any(r.search("scripts/test_trae_hook_guard.py") for r in compiled))

        local_gates = cfg["localGates"]
        self.assertIsInstance(local_gates, list)
        self.assertGreater(len(local_gates), 0)
        for gate in local_gates:
            self.assertIsInstance(gate, list)
            self.assertGreater(len(gate), 0)
            self.assertTrue(all(isinstance(arg, str) and arg for arg in gate))


@unittest.skipUnless(
    HAS_SIBLING_ENGINE,
    "sibling ../.github/scripts/trae-hook-guard.mjs (or node) not available",
)
class TraeHookGuardSiblingIntegrationTest(unittest.TestCase):
    def test_session_start_outputs_official_schema_and_repo_rules(self) -> None:
        data = _run_sibling_cli("SessionStart")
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
            out = _run_sibling_cli("PreToolUse", {"tool_input": {"command": cmd}})
            self.assertEqual(
                out["hookSpecificOutput"]["permissionDecision"],
                "deny",
                f"Expected deny for command: {cmd}",
            )

        blocked_paths = [
            ".trae/hooks.json",
            "scripts/trae-hook-guard.mjs",
            ".github/workflows/ci.yml",
            ".github/workflows/independent-kernel.yml",
            "scripts/verify_ssot.py",
            "scripts/verify_pr_governance.py",
            "lean-toolchain",
            "lakefile.toml",
        ]
        for path in blocked_paths:
            out = _run_sibling_cli("PreToolUse", {"tool_input": {"file_path": path}})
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
            out = _run_sibling_cli("PreToolUse", {"tool_input": tool_input})
            self.assertEqual(out, {}, f"Expected allow for: {tool_input}")

    def test_stop_peak_window_allows_and_missing_explicit_config_blocks(self) -> None:
        peak_env = {**os.environ, "TRAE_HOOK_NOW": "2026-12-16T10:30:00+08:00"}
        self.assertEqual(_run_sibling_cli("Stop", {"hook_event_name": "Stop"}, env=peak_env), {})

        missing_cfg = _run_sibling_cli(
            "PreToolUse",
            {"tool_input": {"file_path": "README.md"}},
            extra_args=["--config", "/nonexistent/trae-hook-guard.json"],
        )
        self.assertEqual(missing_cfg["hookSpecificOutput"]["permissionDecision"], "deny")

    def test_human_gate_labels_trigger_non_blocking_slot_handoff(self) -> None:
        assert SIBLING_ENGINE_PATH is not None
        engine_url = SIBLING_ENGINE_PATH.resolve().as_uri()
        config_path_json = json.dumps(str(CONFIG_PATH.resolve()))
        node_script = f"""
import {{ loadGuardConfig, evaluateStopHook }} from {json.dumps(engine_url)};
const config = loadGuardConfig({config_path_json});
const body = '## Progress\\n- [x] implemented\\n- [ ] waiting on human review\\n';
const handoff = evaluateStopHook(body, {{
  now: '2026-12-16T22:00:00+08:00',
  config,
  source: 'PR #42',
  trackerKind: 'pr',
  prState: 'OPEN',
  isDraft: false,
  labels: ['review:deep'],
  gitState: {{ dirty: false, unpushed: false }},
  gateResult: {{ ok: true }},
  ciState: {{ ok: true }},
}});
const noLabel = evaluateStopHook(body, {{
  now: '2026-12-16T22:00:00+08:00',
  config,
  source: 'PR #42',
  trackerKind: 'pr',
  prState: 'OPEN',
  isDraft: true,
  labels: [],
  gitState: {{ dirty: false, unpushed: false }},
  gateResult: {{ ok: true }},
  ciState: {{ ok: true }},
}});
console.log(JSON.stringify({{ handoff, noLabel }}));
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
