#!/usr/bin/env python3
"""The header of a Mathri module: `module`, its imports `public`, and every declaration after them
in `@[expose] public section` (definitions keep their bodies visible to importers, for `decide` and
`rfl`; only proofs are private, so editing one rebuilds nothing above it).

`as_module(text)` turns the text of a Lean file with the old header into one with this header, and
leaves any other text (C, a file already converted, a part of a file without imports) as it is,
unless told that it is a whole Lean file.
The generators pass what they write through it. `private`, a regular expression, marks `private` the
top-level theorems and definitions whose names it matches in full: the lemmas and data a generated
module uses only itself, which then stay out of its public `.olean`, so that importers neither load
nor depend on them.
`private_imports`, a regular expression, leaves the imports of the modules whose names it matches in
full private (`import`): those the module's statements do not mention, which its importers then
neither load nor depend on.

Usage: tools/leanmod.py FILE...   converts the files in place.
"""
import re
import sys

_PREFIXES = ('public ', 'meta ', 'private ')


def _is_import(s):
    while s.startswith(_PREFIXES):
        s = s.split(' ', 1)[1].lstrip()
    return s.startswith('import ')


_THEOREM = re.compile(r'(?:theorem|def) (\S+)')


def _privatize(text, private):
    if private is None:
        return text
    rx = re.compile(private)
    lines = text.split('\n')
    for k, line in enumerate(lines):
        m = _THEOREM.match(line)
        if m and rx.fullmatch(m.group(1)):
            lines[k] = 'private ' + line
    return '\n'.join(lines)


def as_module(text, lean=False, private=None, private_imports=None):
    """`lean`: the text is a whole Lean file, so convert it even without imports.
    `private`, `private_imports`: see the module docstring."""
    return _privatize(_as_module(text, lean, private_imports), private)


def _as_module(text, lean, private_imports=None):
    lines = text.split('\n')
    i, in_block, first, last = 0, False, None, None
    while i < len(lines):
        s = lines[i].strip()
        if in_block:
            if '-/' in s:
                in_block = False
        elif s == '' or s.startswith('--'):
            pass
        elif s.startswith('/-'):
            if '-/' not in s[2:]:
                in_block = True
        elif s == 'module' or s.startswith('module '):
            return text  # already converted
        elif s.startswith('import '):
            if first is None:
                first = i
            last = i
        elif _is_import(s):
            return text
        else:
            break
        i += 1
    if first is None:
        if not lean:
            return text
        lines[i:i] = ['module', '', '@[expose] public section', '']
        return '\n'.join(lines)
    for k in range(first, last + 1):
        s = lines[k].lstrip()
        if s.startswith('import '):
            if private_imports is None or not re.fullmatch(private_imports, s.split()[1]):
                lines[k] = 'public ' + s
    lines[last + 1:last + 1] = ['', '@[expose] public section']
    lines[first:first] = ['module', '']
    return '\n'.join(lines)


def main():
    for p in sys.argv[1:]:
        with open(p, encoding='utf-8', newline='') as f:
            text = f.read()
        new = as_module(text, lean=True)
        if new != text:
            with open(p, 'w', encoding='utf-8', newline='') as f:
                f.write(new)


if __name__ == '__main__':
    main()
