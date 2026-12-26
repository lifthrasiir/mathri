#!/usr/bin/env python3
"""The table of the functions of c/mathri_complex.h in docs/complex.md, between its marks, and the page of
their timings, docs/complex-timings.md.

tools/doc_tables.py writes the first with the other tables. Run as a script, this one writes the second
anew, with a table for every function of the header; run tools/doc_tables.py after it for the timings.
"""
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BEGIN, END = '<!-- table: tools/complex_table.py -->', '<!-- end -->'
NAMES = {'clogp1': 'clog1p'}  # second names


def functions():
    """{function without f: {'32' or '64': (name, accuracy)}}"""
    fs = {}
    for b, a, f in re.findall(r'^MATHRI_CGRID(32|64)_(p[en]\d+k?)\(MATHRI_CDECL\w+, (\w+)\)',
                              (ROOT / 'c' / 'mathri_complex.h').read_text(), re.M):
        fs.setdefault(f[:-1] if b == '32' else f, {})[b] = (f, a)
    return dict(sorted(fs.items()))


def rewrite(lines, d):
    """The lines of docs/complex.md with the table written again, d the timings (doc_tables.Data)."""
    rows = ['| Function | Best libm (`f`) | binary32 (`f`) | Best libm | binary64 |', '|---|---|---|---|---|']
    for f, by in functions().items():
        note = f' (= `{NAMES[f]}`)' if f in NAMES else ''
        cells = [f'`{f}`{note}']
        for b in '32', '64':
            name, acc = by[b]
            cells += [d.best(NAMES.get(f, f) + name[len(f):]) or '—', f'`_{acc}`: {d.public(name, acc) or "—"}']
        rows.append('| ' + ' | '.join(cells) + ' |')
    return lines[:lines.index(BEGIN) + 1] + rows + lines[lines.index(END):]


PAGE = '''# Timings of the complex functions

The functions are those of [complex.md](complex.md).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant, each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ). The programs compute in round-to-nearest, and switch to it and back in the other modes. `clogp1` is `clog1p` under another name, with the same timings.
'''


def main():
    page = PAGE
    for f, by in functions().items():
        if f in NAMES:
            continue
        page += f'\n### `{f}`\n\n| Function | Domain | RN | RD | RU | RZ |\n|---|---|---|---|---|---|\n'
        page += ''.join(f'| `mathri_{name}_{acc}` | | | | | |\n' for name, acc in (by['32'], by['64']))
    (ROOT / 'docs' / 'complex-timings.md').write_text(page)


if __name__ == '__main__':
    main()
