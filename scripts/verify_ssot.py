#!/usr/bin/env python3
"""Single-source-of-truth (SSOT) gate for `Qedium/lean-techcore`.

Zero third-party dependencies.  Exit status is strictly binary:
    0  every SSOT invariant holds
    1  at least one invariant is broken

Enforces bidirectional mechanical coupling across:
1. Toolchain: `lean-toolchain` <-> `formalization.yaml` <-> `README.md` & `README.zh-CN.md`.
2. Module inventory: every `TechCore/**/*.lean` library module <-> `TechCore.lean`
   (import-reachable) <-> `formalization.yaml` (`modules:`) <-> `README.md` & `README.zh-CN.md`.
3. Governance & audit modules: `TechCore/Audit.lean` and `TechCore/SpecCheck.lean` exist,
   are registered in `formalization.yaml` and `README*.md`, and every theorem in
   `formalization.yaml` (`alignment.statements`) is audited in `TechCore/Audit.lean`
   and locked in `TechCore/SpecCheck.lean`.
4. CI artifacts: every core workflow and script exists and is named in `formalization.yaml`;
   all GitHub Actions `uses:` pins are 40-char (SHA-1) or 64-char (SHA-256) commit SHAs.
5. License & governance files: dual `LICENSE` + `LICENSE-MULAN`, `AGENTS.md`,
   `formalization.yaml`, `lean-toolchain`, `lakefile.toml`, no root `TODO.md`.
6. Repository-internal markdown links and backtick paths in `README*.md` and `AGENTS.md`.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

import lean_lexer

ROOT = Path(__file__).resolve().parent.parent

IMPORT_RE = re.compile(r"^\s*(?:public\s+)?import\s+([A-Za-z0-9_.]+)\s*$")
VERSION_RE = re.compile(r":v?(\d+\.\d+\.\d+)\s*$")
PATH_TOKEN_RE = re.compile(r"^[A-Za-z0-9_.\-]+(?:/[A-Za-z0-9_.\-]+)*/?$")
FILE_SUFFIXES = (".lean", ".py", ".sh", ".yml", ".yaml", ".md", ".json", ".toml")
REPO_DIRS = ("TechCore/", "scripts/", ".github/")
LINK_RE = re.compile(r"\[[^\]]*\]\(([^)]+)\)")
CODE_RE = re.compile(r"`([^`\n]+)`")
MATH_CHARS = set("^+\\${}=* \t")
USES_RE = re.compile(r"^\s*-?\s*uses:\s*([^\s#]+)")
SHA_PIN_RE = re.compile(r"^[^@]+@(?:[0-9a-f]{40}|[0-9a-f]{64})$")
FORMALIZATION_ARTIFACT_RE = re.compile(
    r"(?:\.github/workflows/[A-Za-z0-9_./-]+\.ya?ml"
    r"|\.github/dependabot\.yml"
    r"|scripts/[A-Za-z0-9_.-]+\.(?:py|sh))"
)
ALIGNMENT_LEAN_RE = re.compile(r'^\s*lean:\s*"(PureNSA\.[^"]+)"\s*$')

REQUIRED_FILES = (
    "LICENSE",
    "LICENSE-MULAN",
    "README.md",
    "README.zh-CN.md",
    "AGENTS.md",
    "formalization.yaml",
    "lean-toolchain",
    "lakefile.toml",
    "TechCore.lean",
    "TechCore/Audit.lean",
    "TechCore/SpecCheck.lean",
)

CORE_CI_ARTIFACTS = (
    ".github/workflows/ci.yml",
    ".github/workflows/independent-kernel.yml",
    ".github/dependabot.yml",
    "scripts/verify_ssot.py",
    "scripts/test_verify_ssot.py",
)

NON_LIBRARY_MODULES = {"TechCore/Audit.lean", "TechCore/SpecCheck.lean"}

failures: list[str] = []


def fail(message: str) -> None:
    failures.append(message)


def read_text(path: Path) -> str:
    try:
        return path.read_text(encoding="utf-8")
    except OSError as exc:
        fail(f"cannot read {path.relative_to(ROOT)}: {exc}")
        return ""


def normalise(text: str) -> str:
    return re.sub(r"\s+", "", text)


def strip_lean_comments(text: str) -> str:
    """Drop `--` line comments and nested `/- ... -/` block comments."""
    return lean_lexer.strip_lean_comments(text)


def spec_locks_declaration(spec_text: str, fq_name: str) -> bool:
    """Return whether `SpecCheck.lean` locks `fq_name` as a proof term declaration.

    Matches declaration-level references such as `:= U_ultra A` (short name),
    `:= Q.archimedean q` (namespace-qualified), or the full `PureNSA.*` name
    immediately after `:=` (optionally through `by exact`), while ignoring
    comments and longer identifier prefixes/suffixes.
    """
    clean = strip_lean_comments(spec_text)
    short = fq_name.rsplit(".", 1)[-1]
    namespace_tail = fq_name.split(".", 1)[1] if "." in fq_name else fq_name
    alternatives = sorted(
        {re.escape(fq_name), re.escape(namespace_tail), re.escape(short)},
        key=len,
        reverse=True,
    )
    pattern = re.compile(
        rf":=\s*(?:by\s+)?(?:exact\s+)?(?:{'|'.join(alternatives)})(?![A-Za-z0-9_'])"
    )
    return bool(pattern.search(clean))


def check_required_files() -> None:
    for rel in REQUIRED_FILES:
        if not (ROOT / rel).is_file():
            fail(f"missing required file: {rel}")
    if (ROOT / "TODO.md").exists():
        fail("root TODO.md is forbidden (track work in GitHub Issues/Discussions)")


def toolchain_version() -> str | None:
    text = read_text(ROOT / "lean-toolchain").strip()
    match = VERSION_RE.search(text)
    if not match:
        fail(f"lean-toolchain is not a recognised pin: {text!r}")
        return None
    return "v" + match.group(1)


def check_versions(version: str) -> None:
    bare = version.lstrip("v")
    for doc_name in ("README.md", "README.zh-CN.md"):
        doc = read_text(ROOT / doc_name)
        if not re.search(rf"Lean[^\n]{{0,40}}{re.escape(bare)}", doc):
            fail(f"{doc_name} does not state `Lean {bare}` (lean-toolchain SSOT)")

    formalization = read_text(ROOT / "formalization.yaml")
    if f'lean: "{version}"' not in formalization:
        fail(f'formalization.yaml must contain `lean: "{version}"`')
    for other in set(re.findall(r'lean:\s*"v(\d+\.\d+\.\d+)"', formalization)):
        if other != bare:
            fail(f"formalization.yaml advertises a second Lean version v{other}")


def module_name_from_path(path: Path) -> str:
    rel = path.relative_to(ROOT).with_suffix("")
    return ".".join(rel.parts)


def imports_of(path: Path) -> set[str]:
    found: set[str] = set()
    for line in read_text(path).splitlines():
        match = IMPORT_RE.match(line)
        if match:
            found.add(match.group(1))
    return found


def reachable_modules() -> set[str]:
    graph: dict[str, set[str]] = {}
    for path in (ROOT / "TechCore").rglob("*.lean"):
        graph[module_name_from_path(path)] = imports_of(path)
    entry = ROOT / "TechCore.lean"
    graph["TechCore"] = imports_of(entry)

    seen: set[str] = set()
    stack = ["TechCore"]
    while stack:
        current = stack.pop()
        if current in seen:
            continue
        seen.add(current)
        stack.extend(graph.get(current, set()))
    return seen


def check_modules() -> None:
    readme = read_text(ROOT / "README.md")
    readme_zh = read_text(ROOT / "README.zh-CN.md")
    formalization = read_text(ROOT / "formalization.yaml")
    reachable = reachable_modules()

    modules = sorted((ROOT / "TechCore").rglob("*.lean"))
    if not modules:
        fail("no TechCore/**/*.lean modules found")
        return

    for path in modules:
        rel = path.relative_to(ROOT).as_posix()
        mod_name = module_name_from_path(path)
        if rel not in NON_LIBRARY_MODULES and mod_name not in reachable:
            fail(f"{rel} is not import-reachable from TechCore.lean")
        if rel not in readme:
            fail(f"{rel} is not registered in README.md")
        if rel not in readme_zh:
            fail(f"{rel} is not registered in README.zh-CN.md")
        if rel not in formalization:
            fail(f"{rel} is not listed in formalization.yaml `modules:`")


def check_alignment_theorems() -> None:
    formalization = read_text(ROOT / "formalization.yaml")
    audit = read_text(ROOT / "TechCore" / "Audit.lean")
    spec = read_text(ROOT / "TechCore" / "SpecCheck.lean")

    statements: list[str] = []
    for line in formalization.splitlines():
        m = ALIGNMENT_LEAN_RE.match(line)
        if m:
            statements.append(m.group(1))

    if not statements:
        fail("formalization.yaml must list alignment statements under `alignment.statements`")
        return

    clean_audit = strip_lean_comments(audit)
    for fq_name in statements:
        audit_pattern = re.compile(rf"#print axioms {re.escape(fq_name)}(?![A-Za-z0-9_'])")
        if not audit_pattern.search(clean_audit):
            fail(f"alignment theorem `{fq_name}` missing `#print axioms` in TechCore/Audit.lean")
        if not spec_locks_declaration(spec, fq_name):
            fail(
                f"alignment theorem `{fq_name}` missing declaration-level signature lock "
                "in TechCore/SpecCheck.lean"
            )


def check_workflow_sha_pins(root: Path = ROOT) -> list[str]:
    """Check all `.github/**/*.{yml,yaml}` files for 40-char SHA-1 or 64-char SHA-256 `uses:` pins."""
    local_errors: list[str] = []
    gh_dir = root / ".github"
    if not gh_dir.is_dir():
        return local_errors

    workflow_files = sorted(
        list(gh_dir.rglob("*.yml")) + list(gh_dir.rglob("*.yaml"))
    )
    for wf in workflow_files:
        for lineno, line in enumerate(wf.read_text(encoding="utf-8").splitlines(), start=1):
            m = USES_RE.match(line)
            if m and not SHA_PIN_RE.match(m.group(1)):
                msg = (
                    f"{wf.relative_to(root).as_posix()}:{lineno}: unpinned GitHub Action `{m.group(1)}` "
                    "(must pin 40-char SHA-1 or 64-char SHA-256 commit SHA)"
                )
                local_errors.append(msg)
                if root == ROOT:
                    fail(msg)
    return local_errors


def check_ci_artifacts() -> None:
    text = normalise(read_text(ROOT / "formalization.yaml"))
    for rel in CORE_CI_ARTIFACTS:
        if not (ROOT / rel).is_file():
            fail(f"missing core CI artifact: {rel}")
        if normalise(rel) not in text:
            fail(f"formalization.yaml does not mention core CI artifact: {rel}")

    raw_form = read_text(ROOT / "formalization.yaml")
    for rel in sorted(set(FORMALIZATION_ARTIFACT_RE.findall(raw_form))):
        if not (ROOT / rel).is_file():
            fail(f"formalization.yaml references missing workflow/script: {rel}")

    check_workflow_sha_pins(ROOT)


STALE_SHA40_EN_RE = re.compile(r"40-char(?![^\n]*64-char)", re.IGNORECASE)
STALE_SHA40_ZH_RE = re.compile(r"40\s*位(?![^\n]*64\s*位)")


def check_doc_governance_invariants(root: Path = ROOT) -> list[str]:
    """Ensure governance docs do not retain stale 40-char-only SHA pinning rules."""
    local_errors: list[str] = []
    for doc_name in ("AGENTS.md", "README.md", "README.zh-CN.md"):
        doc = root / doc_name
        if not doc.is_file():
            continue
        for lineno, line in enumerate(doc.read_text(encoding="utf-8").splitlines(), start=1):
            if STALE_SHA40_EN_RE.search(line) or STALE_SHA40_ZH_RE.search(line):
                msg = (
                    f"{doc_name}:{lineno}: stale 40-char-only SHA wording "
                    "(must document both 40-char SHA-1 and 64-char SHA-256)"
                )
                local_errors.append(msg)
                if root == ROOT:
                    fail(msg)
    return local_errors


def resolves(path: Path, doc_dir: Path) -> bool:
    if (ROOT / path).exists():
        return True
    return (doc_dir / path).exists()


def check_links() -> None:
    documents = [ROOT / "README.md", ROOT / "README.zh-CN.md", ROOT / "AGENTS.md"]
    root_files = {p.name for p in ROOT.iterdir() if p.is_file()}

    for doc in documents:
        if not doc.is_file():
            continue
        doc_dir = doc.parent
        text = read_text(doc)

        for target in LINK_RE.findall(text):
            target = target.strip().strip("<>").split()[0] if target.strip() else ""
            target = target.split("#", 1)[0]
            if not target or re.match(r"^[a-zA-Z][a-zA-Z0-9+.-]*:", target):
                continue
            if any(ch in MATH_CHARS for ch in target):
                continue
            if "/" not in target and "." not in target and target not in root_files:
                continue
            if not resolves(Path(target.lstrip("/")), doc_dir):
                fail(f"broken link in {doc.relative_to(ROOT)}: {target}")

        for token in CODE_RE.findall(text):
            token = token.strip().rstrip("/")
            if not token or not PATH_TOKEN_RE.match(token):
                continue
            if token in FILE_SUFFIXES:
                continue
            if token.startswith(".") and not token.startswith(".github/"):
                continue
            if "/" not in token and token not in root_files:
                continue
            has_suffix = token.endswith(FILE_SUFFIXES)
            is_repo_dir = token.endswith(tuple(d.rstrip("/") for d in REPO_DIRS))
            if not has_suffix and not is_repo_dir:
                continue
            if not resolves(Path(token), doc_dir):
                fail(f"broken path in {doc.relative_to(ROOT)}: `{token}`")


def main() -> int:
    check_required_files()
    version = toolchain_version()
    if version is not None:
        check_versions(version)
    check_modules()
    check_alignment_theorems()
    check_ci_artifacts()
    check_doc_governance_invariants()
    check_links()

    if failures:
        print("verify_ssot: FAILED", file=sys.stderr)
        for message in failures:
            print(f"  - {message}", file=sys.stderr)
        return 1

    print(
        f"verify_ssot: OK (Lean {version}; "
        f"{len(list((ROOT / 'TechCore').rglob('*.lean')))} Lean modules)"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
