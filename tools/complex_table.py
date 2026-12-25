#!/usr/bin/env python3
"""Write the table of the functions in c/mathri_complex.h into docs/complex.md, between its marks."""
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DOC = ROOT / 'docs' / 'complex.md'
BEGIN, END = '<!-- table: tools/complex_table.py -->\n', '<!-- end -->\n'

NAMES = {'clogp1': 'clog1p'}  # second names


def main():
    fs = {}
    for b, p, f in re.findall(r'^MATHRI_CGRID(32|64)_(p[en]\d+k?)\(MATHRI_CDECL\w+, (\w+)\)',
                              (ROOT / 'c' / 'mathri_complex.h').read_text(), re.M):
        base = f[:-1] if b == '32' else f
        fs.setdefault(base, {})[b] = f'`_{p}`'
    rows = ['| Function | binary32 (`f`) | binary64 |', '|---|---|---|']
    for f in sorted(fs):
        note = f' (= `{NAMES[f]}`)' if f in NAMES else ''
        rows.append(f"| `{f}`{note} | {fs[f].get('32', '—')} | {fs[f].get('64', '—')} |")
    s = DOC.read_text()
    i, j = s.index(BEGIN) + len(BEGIN), s.index(END)
    DOC.write_text(s[:i] + '\n'.join(rows) + '\n' + s[j:])


if __name__ == '__main__':
    main()
