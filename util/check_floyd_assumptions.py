#!/usr/bin/env python3
"""Check the kernel names of the axioms used by the final queries of a Rocq probe."""
from pathlib import Path
import re
import subprocess
import sys
import tempfile


IDENT = r"[A-Za-z_][A-Za-z_0-9']*"
QUALID = rf"{IDENT}(?:\.{IDENT})*"
ALLOWLIST = Path(__file__).with_name("floyd_assumptions.allowlist")
PRINTING = """
Unset Printing All.
Unset Printing Universes.
Unset Printing Implicit.
Unset Printing Coercions.
Set Printing Width 1000000.
Set Printing Depth 1000000.
"""


def split_probe(source):
    """Keep one fixed environment for all queries, ignoring comments and strings."""
    # Only the final sequence of Print Assumptions commands has a special
    # meaning. Leave the imports, definitions and proofs to Rocq verbatim.
    tokens = (r'\(\*|\*\)|"(?:[^"]|"")*"|(?<!\S)Quit\s*\.(?=\s|$)|'
              rf'\bPrint\s+Assumptions\s+({QUALID})\s*\.(?=\s|$)|\S')
    roots = []
    depth = 0
    for token in re.finditer(tokens, source):
        if token[0] == '(*':
            depth += 1
        elif token[0] == '*)':
            depth -= 1
            if depth < 0:
                raise ValueError("Unmatched comment delimiter")
        elif depth:
            continue
        elif token[0].startswith('Quit'):
            raise ValueError("Quit is not allowed in an assumptions probe")
        elif token[1]:
            if not roots:
                setup = source[:token.start()]
            roots.append(token[1])
        elif roots:
            raise ValueError("Only Print Assumptions queries may follow the first query")
    if depth or not roots:
        raise ValueError("Expected a probe ending in Print Assumptions queries")
    return setup, roots


def query(coqtop, setup, command, names):
    # Redirect gives each query a separate result, even if a printed type
    # contains newlines. Both passes replay exactly the same setup and flags.
    with tempfile.TemporaryDirectory() as tmp:
        probe = Path(tmp) / "probe.v"
        queries = []
        for i, name in enumerate(names):
            path = str(Path(tmp) / str(i)).replace('"', '""')
            queries.append(f'Redirect "{path}" {command} {name}.\n')
        probe.write_text(setup + PRINTING + ''.join(queries), encoding="utf-8")
        result = subprocess.run([*coqtop, "-q", "-batch", "-l", probe],
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf-8")
        if result.returncode or result.stdout.strip():
            raise ValueError(result.stdout.strip() or f"coqtop failed ({result.returncode})")
        for i, name in enumerate(names):
            output = Path(tmp) / f"{i}.out"
            if not output.is_file():
                raise ValueError(f"Missing result for {command} {name}")
            yield name, output.read_text(encoding="utf-8").splitlines()


def assumptions(lines):
    if lines == ["Closed under the global context"]:
        return set()
    if not lines or lines[0] != "Axioms:":
        raise ValueError(f"Expected an assumptions block, got {lines[:1]}")
    names = set()
    has_type = False
    for line in lines[1:]:
        if names and line.startswith((' ', '\t')):
            has_type |= bool(line.strip())
            continue
        match = re.fullmatch(rf"({QUALID})[ \t]+:[ \t]*(.*)", line)
        if not match or (names and not has_type):
            raise ValueError(f"Unexpected Floyd assumptions output: {line}")
        names.add(match[1])
        has_type = bool(match[2].strip())
    if not has_type:
        raise ValueError("Empty or incomplete Floyd assumptions block")
    return names


def kernel_name(name, lines):
    # Locate also reports other constants with the same suffix. Only the
    # unannotated entry is denoted by the printed name in this environment.
    matches = []
    for line in lines:
        match = re.fullmatch(rf"Constant ({QUALID})"
                             rf"( \(shorter name to refer to it in current context is {QUALID}\))?", line)
        if not match:
            raise ValueError(f"Unexpected Locate Term {name} output: {line}")
        if not match[2]:
            matches.append(match[1])
    if len(matches) != 1 or not ('.' + matches[0]).endswith('.' + name):
        raise ValueError(f"Cannot uniquely resolve {name}: {lines}")
    return matches[0]


def audit(probe, coqtop):
    allowed = set()
    for line in ALLOWLIST.read_text(encoding="utf-8").splitlines():
        name = line.partition('#')[0].strip()
        if name:
            if '.' not in name or not re.fullmatch(QUALID, name):
                raise ValueError(f"Invalid Floyd allowlist entry: {name}")
            allowed.add(name)

    setup, roots = split_probe(probe.read_text(encoding="utf-8"))
    used = set()
    for root, lines in query(coqtop, setup, "Print Assumptions", roots):
        try:
            used.update(assumptions(lines))
        except ValueError as error:
            raise ValueError(f"{root}: {error}") from error
    resolved = set()
    if used:
        for name, lines in query(coqtop, setup, "Locate Term", sorted(used)):
            full = kernel_name(name, lines)
            if full not in allowed:
                raise ValueError(f"Unexpected Floyd assumption: {full}")
            resolved.add(full)
    print(f"No unexpected assumptions: {probe} (queries: {len(roots)})")
    for name in sorted(resolved):
        print(f"  {name}")


if __name__ == "__main__":
    if len(sys.argv) < 3:
        sys.exit("Usage: check_floyd_assumptions.py probe coqtop [load-path arguments ...]")
    try:
        audit(Path(sys.argv[1]), sys.argv[2:])
    except (OSError, ValueError) as error:
        sys.exit(str(error))
