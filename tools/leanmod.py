#!/usr/bin/env python3
"""The header of a Mathri module: `module`, its imports `public`, and every declaration after them
in `@[expose] public section` (definitions keep their bodies visible to importers, for `decide` and
`rfl`; only proofs are private, so editing one rebuilds nothing above it).

`as_module(text)` turns the text of a Lean file with the old header into one with this header, and
leaves any other text (C, a file already converted, a part of a file without imports) as it is,
unless told that it is a whole Lean file.
The generators pass what they write through it.

Usage: tools/leanmod.py FILE...   converts the files in place.
"""
import sys

_PREFIXES = ('public ', 'meta ', 'private ')


def _is_import(s):
    while s.startswith(_PREFIXES):
        s = s.split(' ', 1)[1].lstrip()
    return s.startswith('import ')


def as_module(text, lean=False):
    """`lean`: the text is a whole Lean file, so convert it even without imports."""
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
        if lines[k].lstrip().startswith('import '):
            lines[k] = 'public ' + lines[k].lstrip()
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
