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
import tomllib
from dataclasses import dataclass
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
_YAML_SCALAR_VAL = r"""(?:"(?:[^"\\]|\\.)*"|'(?:[^']|'')*'|[^\s#,}\]]+)"""
USES_RE = re.compile(rf"""^\s*(?:-\s*)?(?:"uses"|'uses'|uses)\s*:\s*({_YAML_SCALAR_VAL})""")
FLOW_STEP_RE = re.compile(
    r"""^\s*(?:-\s*)?(?:(?:[A-Za-z0-9_.-]+|"[^"]*"|'[^']*')\s*:\s*)?[\[{,]"""
)
FLOW_USES_RE = re.compile(
    rf"""[\{{,]\s*(?:"uses"|'uses'|uses)\s*:\s*({_YAML_SCALAR_VAL})"""
)
SHA_PIN_RE = re.compile(r"^[^@]+@(?:[0-9a-f]{40}|[0-9a-f]{64})$")
FORMALIZATION_ARTIFACT_RE = re.compile(
    r"(?:\.github/workflows/[A-Za-z0-9_./-]+\.ya?ml"
    r"|\.github/dependabot\.yml"
    r"|scripts/[A-Za-z0-9_.-]+\.(?:py|sh))"
)
ALIGNMENT_LEAN_KEY_RE = re.compile(r"^\s*(?:-\s*)?lean:(.*)$")
LEAN_DECL_NAME_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*$")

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


_IDENT_PART = r"[A-Za-z_][A-Za-z0-9_']*"
_DOTTED_IDENT = rf"{_IDENT_PART}(?:\.{_IDENT_PART})*"
_SPEC_TOKEN_RE = re.compile(
    rf"(?P<directive>^[ \t]*(?:namespace|section|end|open)\b[^\n]*)"
    rf"|(?P<modifier>^[ \t]*(?:(?:public|private|protected|noncomputable|partial|unsafe|local|scoped|meta)\b|@\[))"
    rf"|(?P<cmd>^[ \t]*(?:example|theorem|lemma|def|abbrev|instance|structure|inductive|class|axiom|opaque|variable|universe|set_option|#[A-Za-z_]+)\b)"
    rf"|(?P<assign>:=\s*(?:by\s+)?(?:exact\s+)?(?P<ref>{_DOTTED_IDENT})(?![A-Za-z0-9_'.]))"
    rf"|(?P<assign_other>:=)",
    re.MULTILINE,
)
_LOCAL_BIND_RE = re.compile(
    r"(?<![A-Za-z0-9_'.])(?:let|letI|have|haveI|suffices|obtain|replace|set)(?![A-Za-z0-9_'.])"
)
_DECL_NAME_PREFIX_RE = re.compile(
    rf"^[ \t]*(?:open\b[^\n]*?\bin[ \t]+)*"
    rf"(?:(?:public|private|protected|noncomputable|partial|unsafe|local|scoped|meta)\b[ \t]+|@\[[^\]]*\][ \t]+)*"
    rf"(?:theorem|lemma|def|abbrev|instance|axiom|opaque)[ \t]+{_DOTTED_IDENT}"
)
_OPEN_TOKEN_RE = re.compile(rf"\(|\)|→|->|{_DOTTED_IDENT}")
_CMD_START_RE = re.compile(
    r"^[ \t]*(?:example|theorem|lemma|def|abbrev|instance|structure|inductive|class|axiom|opaque|variable|universe|set_option|#[A-Za-z_]+)\b"
)
_MODIFIER_START_RE = re.compile(
    r"^[ \t]*(?:(?:public|private|protected|noncomputable|partial|unsafe|local|scoped|meta)\b|@\[)"
)
_INLINE_OPEN_RE = re.compile(r"[ \t]*open\b[^\n]*")


@dataclass(frozen=True)
class _OpenRule:
    namespace: str
    included: frozenset[str] | None
    excluded: frozenset[str]
    renames: tuple[tuple[str, str], ...]

    def rename_map(self) -> dict[str, str]:
        return dict(self.renames)


@dataclass(frozen=True)
class _ScopeFrame:
    kind: str  # "namespace" or "section"
    parts: tuple[str, ...]
    saved_open_count: int
    paired_with_prev: bool = False


def _ns_prefixes(frames: list[_ScopeFrame]) -> list[str]:
    segments: list[str] = []
    for frame in frames:
        if frame.kind == "namespace":
            segments.extend(frame.parts)
    return [".".join(segments[:k]) for k in range(len(segments), 0, -1)]


def _expand_open_namespace(ns: str, ns_prefixes: list[str]) -> list[str]:
    if ns.startswith("_root_."):
        return [ns[len("_root_.") :]]
    expanded = [ns]
    for prefix in ns_prefixes:
        qualified = f"{prefix}.{ns}"
        if qualified not in expanded:
            expanded.append(qualified)
    return expanded


def _parse_open_header(header_body: str, ns_prefixes: list[str]) -> tuple[list[_OpenRule], int | None]:
    """Parse the body of an `open` directive (after the `open` keyword).

    Returns `(rules, in_end_offset)` where `in_end_offset` is the offset immediately
    after the `in` keyword inside `header_body`, or `None` if this is a persistent `open`.
    """
    tokens = list(_OPEN_TOKEN_RE.finditer(header_body))
    if not tokens:
        return ([], None)
    idx = 0
    if tokens[idx].group(0) == "scoped":
        # `open scoped` enables notation/instances, not declaration names.
        for tok in tokens[1:]:
            if tok.group(0) == "in":
                return ([], tok.end())
        return ([], None)

    rules: list[_OpenRule] = []
    in_end_offset: int | None = None
    while idx < len(tokens):
        word = tokens[idx].group(0)
        if word == "in":
            in_end_offset = tokens[idx].end()
            break
        if word in ("(", ")", "→", "->"):
            idx += 1
            continue
        ns = word
        idx += 1
        included: frozenset[str] | None = None
        excluded: frozenset[str] = frozenset()
        renames: list[tuple[str, str]] = []

        if idx < len(tokens) and tokens[idx].group(0) == "(":
            idx += 1
            names: set[str] = set()
            while idx < len(tokens) and tokens[idx].group(0) != ")":
                item = tokens[idx].group(0)
                if item not in ("(", "→", "->"):
                    names.add(item)
                idx += 1
            if idx < len(tokens) and tokens[idx].group(0) == ")":
                idx += 1
            included = frozenset(names)
        elif idx < len(tokens) and tokens[idx].group(0) == "hiding":
            idx += 1
            hidden: set[str] = set()
            if idx < len(tokens) and tokens[idx].group(0) == "(":
                idx += 1
                while idx < len(tokens) and tokens[idx].group(0) != ")":
                    item = tokens[idx].group(0)
                    if item not in ("(", "→", "->"):
                        hidden.add(item)
                    idx += 1
                if idx < len(tokens) and tokens[idx].group(0) == ")":
                    idx += 1
            else:
                while idx < len(tokens):
                    item = tokens[idx].group(0)
                    if item in ("in", "hiding", "renaming", "(", ")", "→", "->"):
                        break
                    hidden.add(item)
                    idx += 1
            excluded = frozenset(hidden)
        elif idx < len(tokens) and tokens[idx].group(0) == "renaming":
            idx += 1
            while idx + 2 < len(tokens):
                src = tokens[idx].group(0)
                if src == "in":
                    break
                if src == "(":
                    idx += 1
                    continue
                if src == ")":
                    idx += 1
                    break
                arrow = tokens[idx + 1].group(0)
                dst = tokens[idx + 2].group(0)
                if arrow not in ("→", "->"):
                    break
                renames.append((dst, src))
                idx += 3
            included = frozenset(dst for dst, _ in renames)

        for expanded_ns in _expand_open_namespace(ns, ns_prefixes):
            rules.append(
                _OpenRule(
                    namespace=expanded_ns,
                    included=included,
                    excluded=excluded,
                    renames=tuple(renames),
                )
            )
    return (rules, in_end_offset)


def _reference_resolves_to(
    ref: str,
    fq_name: str,
    ns_prefixes: list[str],
    active_opens: list[_OpenRule],
) -> bool:
    if ref.startswith("_root_."):
        return ref[len("_root_.") :] == fq_name
    if ref == fq_name:
        return True
    for prefix in ns_prefixes:
        if f"{prefix}.{ref}" == fq_name:
            return True
    head, dot, tail = ref.partition(".")
    for rule in active_opens:
        renames = rule.rename_map()
        target_head = renames.get(head, head)
        if rule.included is not None:
            if ref not in rule.included and head not in rule.included and head not in renames:
                continue
        elif ref in rule.excluded or head in rule.excluded:
            continue
        if f"{rule.namespace}.{target_head}{dot}{tail}" == fq_name:
            return True
    return False


def strip_lean_comments(text: str, *, blank_strings: bool = False) -> str:
    """Drop `--` line comments and nested `/- ... -/` block comments.

    When `blank_strings=True`, string and raw-string interiors are replaced with spaces
    while preserving delimiters and newlines.
    """
    return lean_lexer.strip_lean_comments(text, blank_strings=blank_strings)


def spec_locks_declaration(spec_text: str, fq_name: str) -> bool:
    """Return whether `SpecCheck.lean` locks `fq_name` as a proof term declaration.

    Matches declaration-level references immediately after `:=` (optionally through
    `by exact`) that resolve to `fq_name` under Lean's enclosing `namespace` /
    `section` / `end` / `open` (including `open ... in`, selective, `hiding`, and
    `renaming`) scoping rules, while blanking string literals, stripping comments,
    and rejecting longer identifier prefixes/suffixes or unrelated namespaces.
    """
    clean = strip_lean_comments(spec_text, blank_strings=True)
    frames: list[_ScopeFrame] = []
    opens: list[_OpenRule] = []
    in_opens: list[_OpenRule] = []
    in_opens_started_cmd = False
    saw_top_assign = False

    def clear_in_opens_if_finished() -> None:
        nonlocal in_opens_started_cmd
        if in_opens_started_cmd:
            in_opens.clear()
            in_opens_started_cmd = False

    pos = 0
    while (match := _SPEC_TOKEN_RE.search(clean, pos)) is not None:
        directive = match.group("directive")
        if directive is not None:
            saw_top_assign = False
            stripped = directive.strip()
            parts = stripped.split(None, 1)
            kw = parts[0]
            rest = parts[1] if len(parts) > 1 else ""
            if kw == "open":
                clear_in_opens_if_finished()
                rules, in_end = _parse_open_header(rest, _ns_prefixes(frames))
                if in_end is None:
                    next_in = re.match(r"\s+in\b", clean[match.end() :])
                    if next_in is None:
                        opens.extend(rules)
                        pos = match.end()
                        continue
                    in_opens.extend(rules)
                    pos = match.end() + next_in.end()
                else:
                    # `open ... in` on this line: advance to immediately after `in`.
                    in_opens.extend(rules)
                    rest_offset = directive.find("open") + len("open")
                    ws_len = len(directive[rest_offset:]) - len(directive[rest_offset:].lstrip())
                    pos = match.start() + rest_offset + ws_len + in_end

                # Handle chained `open ... in open ... in` on the same line.
                while (chained := _INLINE_OPEN_RE.match(clean, pos)) is not None:
                    chained_text = chained.group(0)
                    c_rest_off = chained_text.find("open") + len("open")
                    c_rest = chained_text[c_rest_off:]
                    c_rules, c_in_end = _parse_open_header(c_rest, _ns_prefixes(frames))
                    if c_in_end is None:
                        opens.extend(c_rules)
                        pos = chained.end()
                        break
                    in_opens.extend(c_rules)
                    pos = chained.start() + c_rest_off + c_in_end
                line_end = clean.find("\n", pos)
                tail_slice = clean[pos : line_end if line_end != -1 else len(clean)]
                if _CMD_START_RE.match(tail_slice):
                    in_opens_started_cmd = True
                elif _MODIFIER_START_RE.match(tail_slice):
                    in_opens_started_cmd = False
                continue

            clear_in_opens_if_finished()
            if kw == "namespace":
                name_match = re.match(rf"({_DOTTED_IDENT})\b", rest)
                if name_match:
                    open_count = len(opens)
                    for i, part in enumerate(name_match.group(1).split(".")):
                        frames.append(
                            _ScopeFrame("namespace", (part,), open_count, paired_with_prev=i > 0)
                        )
            elif kw == "section":
                name_match = re.match(rf"({_IDENT_PART})\b", rest)
                sec_parts = (name_match.group(1),) if name_match else ()
                frames.append(_ScopeFrame("section", sec_parts, len(opens)))
            elif kw == "end":
                name_match = re.match(rf"({_DOTTED_IDENT})\b", rest)
                if not name_match:
                    if frames:
                        while True:
                            frame = frames.pop()
                            del opens[frame.saved_open_count :]
                            if not (frame.paired_with_prev and frames):
                                break
                else:
                    end_parts = tuple(name_match.group(1).split("."))
                    n = len(end_parts)
                    if n == 1 and frames and frames[-1].parts == end_parts:
                        frame = frames.pop()
                        del opens[frame.saved_open_count :]
                    elif (
                        n <= len(frames)
                        and all(f.kind == "namespace" for f in frames[-n:])
                        and tuple(f.parts[0] for f in frames[-n:]) == end_parts
                    ):
                        saved = frames[-n].saved_open_count
                        del frames[-n:]
                        del opens[saved:]
            pos = match.end()
            continue

        if match.group("modifier") is not None:
            clear_in_opens_if_finished()
            saw_top_assign = False
            pos = match.end()
            continue

        if match.group("cmd") is not None:
            saw_top_assign = False
            if in_opens:
                if in_opens_started_cmd:
                    in_opens.clear()
                    in_opens_started_cmd = False
                else:
                    in_opens_started_cmd = True
            pos = match.end()
            continue

        if saw_top_assign:
            pos = match.end()
            continue

        stmt_start = max(clean.rfind("\n", 0, match.start()), clean.rfind(";", 0, match.start())) + 1
        stmt_prefix = clean[stmt_start : match.start()]
        if stmt_prefix.count("(") > stmt_prefix.count(")"):
            pos = match.end()
            continue
        bind_prefix = _DECL_NAME_PREFIX_RE.sub("", stmt_prefix, count=1)
        if _LOCAL_BIND_RE.search(bind_prefix):
            pos = match.end()
            continue

        saw_top_assign = True
        ref = match.group("ref")
        if ref is not None and _reference_resolves_to(
            ref, fq_name, _ns_prefixes(frames), opens + in_opens
        ):
            return True
        pos = match.end()

    return False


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

    for err in check_library_version(ROOT):
        fail(err)


def check_library_version(root: Path = ROOT) -> list[str]:
    """Verify `lakefile.toml` library version matches `formalization.yaml` status.scope."""
    errors: list[str] = []
    lakefile = root / "lakefile.toml"
    formalization_path = root / "formalization.yaml"
    try:
        data = tomllib.loads(lakefile.read_text(encoding="utf-8"))
    except (OSError, tomllib.TOMLDecodeError) as exc:
        return [f"failed to parse lakefile.toml: {exc}"]
    lib_ver = data.get("version")
    if not isinstance(lib_ver, str) or not re.fullmatch(r"\d+\.\d+\.\d+", lib_ver.strip()):
        return [f'lakefile.toml must define a semver `version = "X.Y.Z"` (got {lib_ver!r})']
    lib_ver = lib_ver.strip()
    formalization = formalization_path.read_text(encoding="utf-8")
    scope_versions = set(re.findall(r"Formalized in v(\d+\.\d+\.\d+):", formalization))
    if not scope_versions:
        errors.append(
            f"formalization.yaml status.scope must state `Formalized in v{lib_ver}:` (lakefile.toml SSOT)"
        )
    else:
        for found in sorted(scope_versions):
            if found != lib_ver:
                errors.append(
                    f'formalization.yaml advertises `Formalized in v{found}:` but lakefile.toml is `version = "{lib_ver}"`'
                )
    return errors


def module_name_from_path(path: Path) -> str:
    rel = path.relative_to(ROOT).with_suffix("")
    return ".".join(rel.parts)


def imports_of(path: Path) -> set[str]:
    found: set[str] = set()
    clean = strip_lean_comments(read_text(path), blank_strings=True)
    for line in clean.splitlines():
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


def _audit_pattern(fq_name: str) -> re.Pattern[str]:
    return re.compile(
        rf"(?<![A-Za-z0-9_'.])#print\s+axioms\s+{re.escape(fq_name)}(?![A-Za-z0-9_'.])"
    )


def audit_prints_axioms(audit: str, fq_name: str) -> bool:
    clean_audit = strip_lean_comments(audit, blank_strings=True)
    return _audit_pattern(fq_name).search(clean_audit) is not None


def _parse_alignment_lean_value(raw_value: str) -> str | None:
    value = raw_value.strip()
    if not value or value.startswith("#"):
        return None
    if value[0] in ("'", '"'):
        quote = value[0]
        end = value.find(quote, 1)
        if end == -1:
            return None
        trailing = value[end + 1 :].strip()
        if trailing and not trailing.startswith("#"):
            return None
        candidate = value[1:end].strip()
    else:
        candidate = re.split(r"\s+#", value, maxsplit=1)[0].strip()
    if not candidate or not LEAN_DECL_NAME_RE.match(candidate):
        return None
    return candidate


def extract_alignment_statements(formalization: str) -> tuple[list[str], list[str]]:
    statements: list[str] = []
    errors: list[str] = []
    in_alignment = False
    statements_indent: int | None = None

    for lineno, line in enumerate(formalization.splitlines(), start=1):
        stripped = line.strip()
        if not stripped or stripped.startswith("#"):
            continue
        indent = len(line) - len(line.lstrip(" "))
        if indent == 0:
            in_alignment = bool(re.match(r"^alignment:\s*(?:#.*)?$", line))
            statements_indent = None
            continue
        if not in_alignment:
            continue
        if statements_indent is None:
            if re.match(r"^\s+statements:\s*(?:#.*)?$", line):
                statements_indent = indent
            continue
        if indent <= statements_indent:
            statements_indent = None
            if re.match(r"^\s+statements:\s*(?:#.*)?$", line):
                statements_indent = indent
            continue
        m = ALIGNMENT_LEAN_KEY_RE.match(line)
        if m:
            parsed = _parse_alignment_lean_value(m.group(1))
            if parsed is None:
                errors.append(
                    f"formalization.yaml:{lineno} has empty or malformed `lean:` entry under `alignment.statements`"
                )
            else:
                statements.append(parsed)

    return statements, errors


def check_alignment_theorems() -> None:
    formalization = read_text(ROOT / "formalization.yaml")
    audit = read_text(ROOT / "TechCore" / "Audit.lean")
    spec = read_text(ROOT / "TechCore" / "SpecCheck.lean")

    statements, parse_errors = extract_alignment_statements(formalization)
    for err in parse_errors:
        fail(err)

    if not statements:
        fail("formalization.yaml must list alignment statements under `alignment.statements`")
        return

    clean_audit = strip_lean_comments(audit, blank_strings=True)
    for fq_name in statements:
        if not _audit_pattern(fq_name).search(clean_audit):
            fail(f"alignment theorem `{fq_name}` missing `#print axioms` in TechCore/Audit.lean")
        if not spec_locks_declaration(spec, fq_name):
            fail(
                f"alignment theorem `{fq_name}` missing declaration-level signature lock "
                "in TechCore/SpecCheck.lean"
            )


def _unquote_matching(raw: str) -> str:
    """Strip matching outer single or double quotes; keep mismatched quotes intact so pinning fails."""
    if len(raw) >= 2 and raw[0] == raw[-1] and raw[0] in ("'", '"'):
        return raw[1:-1]
    return raw


def _strip_yaml_comment(line: str) -> str:
    """Strip a YAML `#` comment outside single/double quotes (handling `\\` and `''` escapes)."""
    in_single = False
    in_double = False
    i = 0
    n = len(line)
    while i < n:
        ch = line[i]
        if in_double:
            if ch == "\\":
                i += 2
                continue
            if ch == '"':
                in_double = False
        elif in_single:
            if ch == "'":
                if i + 1 < n and line[i + 1] == "'":
                    i += 2
                    continue
                in_single = False
        else:
            if ch == '"':
                in_double = True
            elif ch == "'":
                in_single = True
            elif ch == "#" and (i == 0 or line[i - 1].isspace()):
                return line[:i]
        i += 1
    return line


def _extract_flow_uses(line: str) -> list[str]:
    """Extract `uses:` values from YAML flow mappings/sequences, ignoring quoted strings."""
    code_part = _strip_yaml_comment(line)
    outside_quote = [True] * len(code_part)
    in_single = False
    in_double = False
    i = 0
    n = len(code_part)
    while i < n:
        ch = code_part[i]
        if in_double:
            outside_quote[i] = False
            if ch == "\\":
                if i + 1 < n:
                    outside_quote[i + 1] = False
                i += 2
                continue
            if ch == '"':
                in_double = False
        elif in_single:
            outside_quote[i] = False
            if ch == "'":
                if i + 1 < n and code_part[i + 1] == "'":
                    outside_quote[i + 1] = False
                    i += 2
                    continue
                in_single = False
        else:
            if ch == '"':
                in_double = True
                outside_quote[i] = False
            elif ch == "'":
                in_single = True
                outside_quote[i] = False
        i += 1
    return [
        fm.group(1)
        for fm in FLOW_USES_RE.finditer(code_part)
        if outside_quote[fm.start()]
    ]


_BLOCK_SCALAR_RE = re.compile(r"(?:^\s*-\s*|:\s+)[|>](?:[+-][1-9]?|[1-9][+-]?)?\s*$")


def _flow_depth_delta(code_part: str) -> int:
    """Return net YAML flow bracket depth delta (`{`/`[` vs `}`/`]`) outside quotes."""
    delta = 0
    in_single = False
    in_double = False
    i = 0
    n = len(code_part)
    while i < n:
        ch = code_part[i]
        if in_double:
            if ch == "\\":
                i += 2
                continue
            if ch == '"':
                in_double = False
        elif in_single:
            if ch == "'":
                if i + 1 < n and code_part[i + 1] == "'":
                    i += 2
                    continue
                in_single = False
        else:
            if ch == '"':
                in_double = True
            elif ch == "'":
                in_single = True
            elif ch in "{[":
                delta += 1
            elif ch in "}]":
                delta -= 1
        i += 1
    return delta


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
        flow_depth = 0
        block_indent: int | None = None
        for lineno, line in enumerate(wf.read_text(encoding="utf-8").splitlines(), start=1):
            if block_indent is not None:
                if not line.strip():
                    continue
                indent = len(line) - len(line.lstrip(" "))
                if indent > block_indent:
                    continue
                block_indent = None
            if line.lstrip().startswith("#"):
                continue
            code_part = _strip_yaml_comment(line)
            if flow_depth == 0 and _BLOCK_SCALAR_RE.search(code_part):
                block_indent = len(line) - len(line.lstrip(" "))
                continue
            raw_targets: list[str] = []
            m = USES_RE.match(line)
            if m:
                raw_targets.append(m.group(1))
            if flow_depth > 0 or FLOW_STEP_RE.match(line):
                raw_targets.extend(_extract_flow_uses(line))
            flow_depth = max(0, flow_depth + _flow_depth_delta(code_part))
            for raw_target in raw_targets:
                target = _unquote_matching(raw_target)
                if target.startswith(("./", "docker://")):
                    continue
                if not SHA_PIN_RE.match(target):
                    msg = (
                        f"{wf.relative_to(root).as_posix()}:{lineno}: unpinned GitHub Action `{target}` "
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
