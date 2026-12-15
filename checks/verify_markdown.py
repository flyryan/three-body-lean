"""Check GitHub math delimiters in this repository's Markdown, without a network.

This small style check covers the conventions used in the guides and drafts.
GitHub and MathJax still decide how to typeset each expression.
"""

import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
FENCE = re.compile(r"^ {0,3}(`{3,}|~{3,})(.*)$")
TOKEN = re.compile(
    r"(?P<math>\$`[^`$\n]+`\$)|(?P<ticks>`+)(?!`).*?(?<!`)(?P=ticks)(?!`)"
)
RAW = re.compile(r"(?<!\\)(?:\$|\\[\[\]()])")


def inspect(markdown):
    """Return counts of inline and display equations, plus line-numbered errors."""
    inline = display = 0
    errors = []
    fence = None
    for n, line in enumerate(markdown.splitlines(), 1):
        match = FENCE.match(line)
        if fence:
            chars, is_math, start = fence
            if match and match[1][0] == chars[0] and len(match[1]) >= len(chars) and not match[2].strip():
                if is_math and not content:
                    errors.append((start, "empty math block"))
                fence = None
            elif is_math and line.strip():
                content = True
                if line.strip() in ("$$", r"\[", r"\]"):
                    errors.append((n, "extra delimiter in a math block"))
                if line.rstrip().endswith("\\"):
                    errors.append((n, "GitHub can change a trailing backslash in a math block"))
            continue
        if match:
            is_math = match[2].strip() == "math"
            if is_math:
                display += 1
            fence = (match[1], is_math, n)
            content = False
            continue
        cursor = 0
        for token in TOKEN.finditer(line):
            if RAW.search(line[cursor:token.start()]):
                errors.append((n, "unprotected or incomplete math delimiter"))
            if token["math"]:
                inline += 1
                expr = token["math"][2:-2]
                # GitHub leaves math delimiters visible when the formula is part of a link.
                if re.search(r"\[[^\[\]]*$", line[:token.start()]) and re.match(
                    r"[^\[\]]*\]\s*\(", line[token.end():]
                ):
                    errors.append((n, "move inline math outside the link text"))
                if not expr.strip():
                    errors.append((n, "empty inline math"))
                if line.lstrip().startswith("|") and "|" in expr:
                    errors.append((n, r"use \vert or \Vert inside tables"))
            cursor = token.end()
        if RAW.search(line[cursor:]):
            errors.append((n, "unprotected or incomplete math delimiter"))
    if fence:
        errors.append((fence[2], "unclosed block"))
    return inline, display, errors


def main():
    files = sorted(ROOT.glob("*.md"))
    for folder in ("docs", "checks"):
        files.extend(sorted((ROOT / folder).rglob("*.md")))
    inline = display = errors = 0
    for file in files:
        i, d, problems = inspect(file.read_text(encoding="utf-8"))
        inline += i
        display += d
        errors += len(problems)
        for line, problem in problems:
            print(f"{file.relative_to(ROOT)}:{line}: {problem}")
    print(f"{len(files)} files, {inline} inline expressions, {display} display equations, {errors} problems")
    return int(errors != 0)


if __name__ == "__main__":
    raise SystemExit(main())
