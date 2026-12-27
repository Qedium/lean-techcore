r"""Shared string-, raw-string-, and char-literal-aware Lean lexer helpers.

Zero third-party dependencies. Tracks:
- Single-line comments (`-- ...` to `\n`), preserving `\n`.
- Nested block comments (`/- ... -/` with nesting depth), preserving `\n` and
  separating adjacent tokens with a space so `by/-!-/native_decide` cannot glue.
- Double-quoted string literals (`"..."`) with backslash escape pairing
  (so `\\"` closes the string while `\"` does not).
- Interpolated string literals (`s!"..."`, `m!"..."`, `f!"..."`, `<ident>!"..."`)
  with nested `{...}` expression mode-stack tracking so code inside `{...}` stays
  visible to static scanners while literal segments are blanked.
- Raw string literals (`r#"..."#`, `r##"..."##`, ...).
- Guillemet-quoted identifiers (`«...»`) so embedded `--`, `/-`, `"`, or `'`
  cannot toggle comment or string state.
- Character literals (`'"'`, `'\\''`, `'\\\\'`, `'a'`, etc.) so `'"'` does
  not toggle string state, with hex and Unicode scalar validation for
  `\xHH`, `\uHHHH`, and `\u{...}` escapes.
"""

from __future__ import annotations

import pathlib


def _is_ident_char(ch: str) -> bool:
    return ch.isalnum() or ch in ("_", "'")


def _is_interpolated_string_open(source: str, quote_idx: int) -> bool:
    """Return True if `source[quote_idx] == '"'` opens a Lean interpolated string (`<ident>!"`)."""
    if quote_idx < 2 or source[quote_idx - 1] != "!":
        return False
    prev = source[quote_idx - 2]
    return _is_ident_char(prev) or prev == "»"


def _is_hex_digit(ch: str) -> bool:
    return ch in "0123456789abcdefABCDEF"


def _is_valid_unicode_scalar(code_point: int) -> bool:
    return code_point <= 0x10FFFF and not (0xD800 <= code_point <= 0xDFFF)


def _match_raw_string_open(source: str, i: int) -> int:
    """Return number of `#` delimiters if a Lean raw string starts at `i`, else 0."""
    n = len(source)
    if source[i] != "r":
        return 0
    if i > 0 and _is_ident_char(source[i - 1]):
        return 0
    j = i + 1
    while j < n and source[j] == "#":
        j += 1
    hash_count = j - (i + 1)
    if hash_count > 0 and j < n and source[j] == '"':
        return hash_count
    return 0


def _match_char_literal(source: str, i: int) -> int:
    """Return end index (exclusive) if a Lean char literal starts at `i`, else 0."""
    n = len(source)
    if source[i] != "'":
        return 0
    if i > 0 and _is_ident_char(source[i - 1]):
        return 0
    if i + 2 >= n:
        return 0
    if source[i + 1] == "\\":
        j = i + 2
        if j >= n:
            return 0
        ch = source[j]
        if ch == "x":
            if (
                j + 3 < n
                and source[j + 3] == "'"
                and all(_is_hex_digit(c) for c in source[j + 1 : j + 3])
            ):
                return j + 4
        elif ch == "u":
            if j + 1 < n and source[j + 1] == "{":
                # Lean-style/braced Unicode escape: 1 to 6 hex digits, valid scalar value.
                close = source.find("}", j + 2, j + 9)
                if close != -1 and close + 1 < n and source[close + 1] == "'":
                    hex_digits = source[j + 2 : close]
                    if (
                        1 <= len(hex_digits) <= 6
                        and all(_is_hex_digit(c) for c in hex_digits)
                        and _is_valid_unicode_scalar(int(hex_digits, 16))
                    ):
                        return close + 2
            elif j + 5 < n and source[j + 5] == "'":
                hex_digits = source[j + 1 : j + 5]
                if (
                    all(_is_hex_digit(c) for c in hex_digits)
                    and _is_valid_unicode_scalar(int(hex_digits, 16))
                ):
                    return j + 6
        elif j + 1 < n and source[j + 1] == "'":
            return j + 2
        return 0
    if source[i + 1] not in ("'", "\n") and source[i + 2] == "'":
        return i + 3
    return 0


def strip_lean_comments(source: str, *, blank_strings: bool = False) -> str:
    """Strip `--` line comments and nested `/- ... -/` block comments from Lean source.

    When `blank_strings=True`, string and raw-string interiors are replaced with spaces
    while preserving delimiters, newlines, and interpolated `{...}` expressions so token
    scanners do not false-positive on string text (e.g. `"sorry"`) yet still inspect code
    inside `s!"{...}"` / `m!"{...}"` / `f!"{...}"`.
    """
    out: list[str] = []
    i = 0
    n = len(source)
    depth = 0
    in_interp_string = False
    interp_brace_stack: list[int] = []

    while i < n:
        if depth > 0:
            if source[i : i + 2] == "/-":
                depth += 1
                i += 2
            elif source[i : i + 2] == "-/":
                depth -= 1
                i += 2
                if depth == 0:
                    out.append(" ")
            elif source[i] == "\n":
                out.append("\n")
                i += 1
            else:
                i += 1
            continue

        if in_interp_string:
            ch = source[i]
            if ch == "\\":
                if i + 1 < n:
                    nxt = source[i + 1]
                    if blank_strings:
                        out.append(" ")
                        out.append("\n" if nxt == "\n" else " ")
                    else:
                        out.append(ch)
                        out.append(nxt)
                    i += 2
                else:
                    out.append(" " if blank_strings else ch)
                    i += 1
                continue
            if ch == '"':
                out.append('"')
                i += 1
                in_interp_string = False
                continue
            if ch == "{":
                out.append("{")
                i += 1
                interp_brace_stack.append(1)
                in_interp_string = False
                continue
            if blank_strings and ch != "\n":
                out.append(" ")
            else:
                out.append(ch)
            i += 1
            continue

        # Not inside a block comment (depth == 0) or interpolated string literal segment.
        if source[i : i + 2] == "--":
            i += 2
            while i < n and source[i] != "\n":
                i += 1
            if i < n and source[i] == "\n":
                out.append("\n")
                i += 1
            continue

        if source[i : i + 2] == "/-":
            depth = 1
            i += 2
            continue

        # Guillemet-quoted identifier: «...» (do not enter comment or string modes)
        if source[i] == "«":
            end = source.find("»", i + 1)
            if end == -1:
                out.append(source[i:])
                break
            out.append(source[i : end + 1])
            i = end + 1
            continue

        # Raw string literal: r#"..."# / r##"..."##
        hash_count = _match_raw_string_open(source, i)
        if hash_count:
            opener_end = i + 1 + hash_count + 1
            out.append(source[i:opener_end])
            i = opener_end
            closer = '"' + ("#" * hash_count)
            closer_len = len(closer)
            while i < n:
                if source[i : i + closer_len] == closer:
                    out.append(closer)
                    i += closer_len
                    break
                ch = source[i]
                if blank_strings and ch != "\n":
                    out.append(" ")
                else:
                    out.append(ch)
                i += 1
            continue

        # Character literal: '"', '\'', '\\', 'a', etc.
        char_end = _match_char_literal(source, i)
        if char_end:
            out.append(source[i:char_end])
            i = char_end
            continue

        # Double-quoted string literal ("...") or interpolated string (<ident>!"...")
        if source[i] == '"':
            if _is_interpolated_string_open(source, i):
                out.append('"')
                i += 1
                in_interp_string = True
                continue
            out.append('"')
            i += 1
            while i < n:
                ch = source[i]
                if ch == "\\":
                    if i + 1 < n:
                        nxt = source[i + 1]
                        if blank_strings:
                            out.append(" ")
                            out.append("\n" if nxt == "\n" else " ")
                        else:
                            out.append(ch)
                            out.append(nxt)
                        i += 2
                    else:
                        out.append(" " if blank_strings else ch)
                        i += 1
                    continue
                if ch == '"':
                    out.append('"')
                    i += 1
                    break
                if blank_strings and ch != "\n":
                    out.append(" ")
                else:
                    out.append(ch)
                i += 1
            continue

        if interp_brace_stack:
            ch = source[i]
            if ch == "{":
                interp_brace_stack[-1] += 1
                out.append("{")
                i += 1
                continue
            if ch == "}":
                interp_brace_stack[-1] -= 1
                out.append("}")
                i += 1
                if interp_brace_stack[-1] == 0:
                    interp_brace_stack.pop()
                    in_interp_string = True
                continue

        out.append(source[i])
        i += 1

    return "".join(out)


def strip_lean_line_comment(line: str, *, blank_strings: bool = False) -> str:
    """Strip comments from a single Lean line using the shared lexer state machine."""
    return strip_lean_comments(line, blank_strings=blank_strings)


FORBIDDEN_KEYWORD_RE = r"\b(sorry|admit|native_decide|unsafe|implemented_by|extern|partial|opaque)\b"
CUSTOM_AXIOM_RE = (
    r"(?m)(?:^\s*|\bin\s+)"
    r"(?:(?:@\[[^\]]*\]\s*|(?:private|protected|public|noncomputable|local|scoped|meta)\s+))*"
    r"axiom\b"
)


def scan_forbidden_lean_files(root: str | pathlib.Path = ".") -> list[str]:
    """Scan all `*.lean` files under `root` (skipping `.lake`) for forbidden constructs.

    Uses `strip_lean_comments(..., blank_strings=True)` so comments, string literals,
    raw strings, char literals, and guillemet identifiers do not trigger false positives.
    """
    import re

    keyword_re = re.compile(FORBIDDEN_KEYWORD_RE)
    axiom_re = re.compile(CUSTOM_AXIOM_RE)
    bad: list[str] = []
    for p in sorted(pathlib.Path(root).rglob("*.lean")):
        if ".lake" in p.parts:
            continue
        clean = strip_lean_comments(p.read_text(encoding="utf-8"), blank_strings=True)
        banned = keyword_re.search(clean)
        if banned:
            bad.append(f"{p}: contains forbidden keyword {banned.group(1)}")
        if axiom_re.search(clean):
            bad.append(f"{p}: contains custom axiom")
    return bad


def main(argv: list[str] | None = None) -> int:
    import argparse

    parser = argparse.ArgumentParser(description="Shared Lean lexer helpers and static scanner.")
    subparsers = parser.add_subparsers(dest="command", required=True)

    scan_parser = subparsers.add_parser(
        "scan-forbidden",
        help="Scan Lean files for forbidden keywords and custom axioms.",
    )
    scan_parser.add_argument(
        "root",
        nargs="?",
        default=".",
        help="Root directory to scan (default: current directory).",
    )

    args = parser.parse_args(argv)
    if args.command == "scan-forbidden":
        bad = scan_forbidden_lean_files(args.root)
        if bad:
            print("\n".join(bad))
            return 1
        print(
            "Static scan passed: 0 sorry/admit/native_decide/unsafe/implemented_by/"
            "extern/partial/opaque, 0 custom axioms."
        )
        return 0
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
