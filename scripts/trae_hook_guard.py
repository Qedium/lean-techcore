#!/usr/bin/env python3
"""Thin launcher delegating to the canonical Qedium `trae-hook-guard.mjs` engine."""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def resolve_engine_path(repo_root: Path = ROOT, env: dict[str, str] | None = None) -> Path:
    """Resolve the canonical Node hook engine in priority order."""
    active_env = os.environ if env is None else env
    candidates: list[Path] = []
    if cp_dir := active_env.get("QEDIUM_CONTROL_PLANE_DIR", "").strip():
        candidates.append(Path(cp_dir) / "scripts" / "trae-hook-guard.mjs")
    candidates.extend([
        repo_root.parent / ".github" / "scripts" / "trae-hook-guard.mjs",
        repo_root / "scripts" / "trae-hook-guard.canonical.mjs",
    ])
    return next((p for p in candidates if p.is_file()), candidates[-1])


def _read_flag_value(argv: list[str], flag: str) -> str:
    prefix = f"{flag}="
    for idx, arg in enumerate(argv):
        if arg == flag and idx + 1 < len(argv):
            return argv[idx + 1]
        if arg.startswith(prefix):
            return arg[len(prefix) :]
    return ""


def _fail_closed(event_name: str, message: str) -> int:
    if event_name == "Stop":
        payload = {"decision": "block", "reason": message}
    elif event_name == "SessionStart":
        payload = {"hookSpecificOutput": {"hookEventName": "SessionStart", "additionalContext": message}}
    else:
        payload = {"hookSpecificOutput": {"hookEventName": "PreToolUse", "permissionDecision": "deny", "permissionDecisionReason": message}}
    sys.stdout.write(json.dumps(payload, ensure_ascii=False) + "\n")
    return 0


def build_node_command(argv: list[str], repo_root: Path = ROOT, env: dict[str, str] | None = None) -> list[str]:
    active_env = os.environ if env is None else env
    engine = resolve_engine_path(repo_root, active_env)
    args = list(argv)
    if not (_read_flag_value(args, "--config") or active_env.get("TRAE_HOOK_GUARD_CONFIG", "").strip()):
        args = ["--config", str(repo_root / ".github" / "trae-hook-guard.json"), *args]
    return ["node", str(engine), *args]


def main(argv: list[str] | None = None) -> int:
    raw_argv = list(sys.argv[1:] if argv is None else argv)
    event_name = _read_flag_value(raw_argv, "--event") or os.environ.get("TRAE_HOOK_EVENT", "")
    node_bin = shutil.which("node")
    if not node_bin:
        return _fail_closed(event_name, "[Trae Hook] `node` not found in PATH; failing closed.")
    cmd = build_node_command(raw_argv)
    cmd[0] = node_bin
    if not Path(cmd[1]).is_file():
        return _fail_closed(event_name, f"[Trae Hook] canonical engine missing: {cmd[1]}")
    return subprocess.run(cmd, stdin=sys.stdin, stdout=sys.stdout, stderr=sys.stderr, check=False).returncode


if __name__ == "__main__":
    raise SystemExit(main())
