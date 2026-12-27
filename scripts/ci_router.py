#!/usr/bin/env python3
"""Fail-closed CI Manifest Router for `Qedium/lean-techcore`.

Zero external dependencies. Reads `.github/ci-routes.json` (schema
`qedium-ci-routes-v1`) and determines which CI lanes must run for a given
GitHub Actions event and file diff.

Fail-closed guarantees:
- Any non-`pull_request` event (`push`, `merge_group`, `workflow_dispatch`,
  `schedule`, etc.) enables ALL lanes.
- Missing or invalid diff bounds (`base_sha` / `head_sha`), git diff errors,
  or an empty diff on a `pull_request` event enable ALL lanes.
- Any changed file touching an unknown top-level path or a `fail_closed_paths`
  pattern (such as `.github/ci-routes.json` or `.github/workflows/**`) enables
  ALL lanes.
"""

from __future__ import annotations

import argparse
import fnmatch
import json
import os
import subprocess
import sys
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
DEFAULT_MANIFEST = ROOT / ".github" / "ci-routes.json"
EXPECTED_SCHEMA = "qedium-ci-routes-v1"


def normalize_path(path: str) -> str:
    cleaned = path.strip().replace("\\", "/")
    while cleaned.startswith("./"):
        cleaned = cleaned[2:]
    return cleaned.lstrip("/")


def match_glob(path: str, pattern: str) -> bool:
    """Match a POSIX relative path against a glob supporting `**`."""
    norm_path = normalize_path(path)
    norm_pat = normalize_path(pattern)
    if norm_pat.endswith("/**"):
        prefix = norm_pat[:-3]
        return norm_path == prefix or norm_path.startswith(prefix + "/")
    if "**" in norm_pat:
        # Handle arbitrary `**` segments via recursive segment matching.
        path_parts = [p for p in norm_path.split("/") if p]
        pat_parts = [p for p in norm_pat.split("/") if p]
        return _match_segments(path_parts, pat_parts)
    return fnmatch.fnmatchcase(norm_path, norm_pat)


def _match_segments(path_parts: list[str], pat_parts: list[str]) -> bool:
    if not pat_parts:
        return not path_parts
    head = pat_parts[0]
    if head == "**":
        if _match_segments(path_parts, pat_parts[1:]):
            return True
        if path_parts and _match_segments(path_parts[1:], pat_parts):
            return True
        return False
    if not path_parts:
        return False
    if fnmatch.fnmatchcase(path_parts[0], head):
        return _match_segments(path_parts[1:], pat_parts[1:])
    return False


def load_manifest(manifest_path: Path = DEFAULT_MANIFEST) -> dict[str, Any]:
    raw = json.loads(manifest_path.read_text(encoding="utf-8"))
    if not isinstance(raw, dict):
        raise ValueError("CI route manifest must be a JSON object")
    if raw.get("schema") != EXPECTED_SCHEMA:
        raise ValueError(
            f"Unsupported CI route manifest schema: {raw.get('schema')!r} "
            f"(expected {EXPECTED_SCHEMA!r})"
        )
    known = raw.get("known_top_level_paths")
    lanes = raw.get("lanes")
    if not isinstance(known, list) or not all(isinstance(p, str) and p for p in known):
        raise ValueError("Manifest `known_top_level_paths` must be a non-empty list of strings")
    if not isinstance(lanes, dict) or not lanes:
        raise ValueError("Manifest `lanes` must be a non-empty object")
    for lane_name, lane_cfg in lanes.items():
        if not isinstance(lane_cfg, dict):
            raise ValueError(f"Lane {lane_name!r} must be an object")
        if not isinstance(lane_cfg.get("always", False), bool):
            raise ValueError(f"Lane {lane_name!r} `always` must be a boolean")
        patterns = lane_cfg.get("patterns", [])
        if not isinstance(patterns, list) or not all(isinstance(p, str) for p in patterns):
            raise ValueError(f"Lane {lane_name!r} `patterns` must be a list of strings")
    fail_closed = raw.get("fail_closed_paths", [])
    if not isinstance(fail_closed, list) or not all(isinstance(p, str) for p in fail_closed):
        raise ValueError("Manifest `fail_closed_paths` must be a list of strings")
    return raw


def _is_valid_git_ref(ref: str) -> bool:
    if not ref or ref.startswith("-") or ".." in ref or "\x00" in ref:
        return False
    return not any(ch.isspace() for ch in ref)


def git_changed_files(base_sha: str, head_sha: str, cwd: Path = ROOT) -> list[str] | None:
    """Return changed file paths between base_sha and head_sha, or None on error."""
    if not _is_valid_git_ref(base_sha) or not _is_valid_git_ref(head_sha):
        return None
    for spec in (f"{base_sha}...{head_sha}", f"{base_sha}..{head_sha}"):
        proc = subprocess.run(
            ["git", "diff", "--name-only", spec, "--"],
            cwd=str(cwd),
            capture_output=True,
            text=True,
            check=False,
        )
        if proc.returncode == 0:
            return [normalize_path(line) for line in proc.stdout.splitlines() if line.strip()]
    return None


def route_changes(
    manifest: dict[str, Any],
    *,
    event_name: str,
    changed_files: list[str] | None,
) -> dict[str, Any]:
    """Compute lane execution decisions using fail-closed semantics."""
    lanes_cfg: dict[str, dict[str, Any]] = manifest["lanes"]
    known_top: set[str] = set(manifest["known_top_level_paths"])
    fail_closed_patterns: list[str] = list(manifest.get("fail_closed_paths", []))

    def all_enabled(reason: str) -> dict[str, Any]:
        return {
            "schema": manifest["schema"],
            "event": event_name,
            "fail_closed": True,
            "reason": reason,
            "lanes": {name: True for name in lanes_cfg},
            "changed_files": changed_files or [],
        }

    if event_name != "pull_request":
        return all_enabled(f"non-PR event `{event_name or 'unknown'}` requires full CI")

    if changed_files is None:
        return all_enabled("missing or unreadable git diff bounds")

    norm_files = [normalize_path(f) for f in changed_files if normalize_path(f)]
    if not norm_files:
        return all_enabled("empty changed-file list on pull_request (fail-closed)")

    traversal_hits = [p for p in norm_files if ".." in p.split("/")]
    if traversal_hits:
        return all_enabled(
            f"path traversal segment in changed path(s): {', '.join(sorted(traversal_hits))}"
        )

    unknown_top: list[str] = []
    fail_closed_hits: list[str] = []
    for path in norm_files:
        top = path.split("/", 1)[0]
        if top not in known_top:
            unknown_top.append(path)
        if any(match_glob(path, pat) for pat in fail_closed_patterns):
            fail_closed_hits.append(path)

    if unknown_top:
        return all_enabled(f"unknown top-level path(s): {', '.join(sorted(unknown_top))}")

    if fail_closed_hits:
        return all_enabled(
            f"workflow or CI manifest edited: {', '.join(sorted(fail_closed_hits))}"
        )

    decisions: dict[str, bool] = {}
    matched_by_lane: dict[str, list[str]] = {}
    for lane_name, cfg in lanes_cfg.items():
        if cfg.get("always", False):
            decisions[lane_name] = True
            matched_by_lane[lane_name] = []
            continue
        patterns = cfg.get("patterns", [])
        hits = [p for p in norm_files if any(match_glob(p, pat) for pat in patterns)]
        decisions[lane_name] = bool(hits)
        matched_by_lane[lane_name] = hits

    matched_non_always = {
        path
        for lane_name, hits in matched_by_lane.items()
        if not lanes_cfg[lane_name].get("always", False)
        for path in hits
    }
    unmatched = sorted(path for path in norm_files if path not in matched_non_always)
    if unmatched:
        return all_enabled(
            f"unmatched file(s) under known top-level path(s): {', '.join(unmatched)}"
        )

    active = [name for name, enabled in decisions.items() if enabled]
    reason = f"routed pull_request to lanes: {', '.join(active)}"
    return {
        "schema": manifest["schema"],
        "event": event_name,
        "fail_closed": False,
        "reason": reason,
        "lanes": decisions,
        "matched_by_lane": matched_by_lane,
        "changed_files": norm_files,
    }


def write_github_outputs(output_path: Path, decision: dict[str, Any]) -> None:
    lines: list[str] = []
    for lane_name, enabled in decision["lanes"].items():
        lines.append(f"run_{lane_name}={'true' if enabled else 'false'}")
    lines.append(f"fail_closed={'true' if decision['fail_closed'] else 'false'}")
    safe_reason = str(decision["reason"]).replace("\n", " ").strip()
    lines.append(f"reason={safe_reason}")
    with output_path.open("a", encoding="utf-8") as fh:
        fh.write("\n".join(lines) + "\n")


def parse_args(argv: list[str]) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description="Fail-closed CI Manifest Router for lean-techcore")
    parser.add_argument("--manifest", type=Path, default=DEFAULT_MANIFEST)
    parser.add_argument("--event", default=os.environ.get("GITHUB_EVENT_NAME", "pull_request"))
    parser.add_argument("--base-sha", default=os.environ.get("BASE_SHA", ""))
    parser.add_argument("--head-sha", default=os.environ.get("HEAD_SHA", ""))
    parser.add_argument(
        "--files",
        nargs="*",
        default=None,
        help="Explicit list of changed files (overrides git diff; for local testing).",
    )
    parser.add_argument("--github-output", type=Path, default=None)
    parser.add_argument("--json", action="store_true", dest="as_json")
    return parser.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = parse_args(sys.argv[1:] if argv is None else argv)
    manifest = load_manifest(args.manifest)

    changed: list[str] | None
    if args.files is not None:
        changed = list(args.files)
    elif args.event == "pull_request":
        changed = git_changed_files(args.base_sha, args.head_sha, cwd=ROOT)
    else:
        changed = []

    decision = route_changes(manifest, event_name=args.event, changed_files=changed)

    if args.github_output is not None:
        write_github_outputs(args.github_output, decision)

    if args.as_json:
        print(json.dumps(decision, indent=2, sort_keys=True))
    else:
        lanes_str = ", ".join(f"{k}={v}" for k, v in decision["lanes"].items())
        print(f"ci_router: {decision['reason']} ({lanes_str})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
