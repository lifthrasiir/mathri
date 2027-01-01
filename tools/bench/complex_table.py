#!/usr/bin/env python3
"""The table of the functions of c/mathri_complex.h in docs/complex.md, between its marks, and the page of
their timings, docs/complex-timings.md.

tools/bench/doc_tables.py writes the first. Run as a script, this one writes the second anew, with the graphs of
every function of the header.
"""
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
BEGIN, END = '<!-- table: tools/bench/complex_table.py -->', '<!-- end -->'
NAMES = {'clogp1': 'clog1p'}  # second names


def functions():
    """{function without f: {'32' or '64': (name, accuracy)}}"""
    fs = {}
    for b, a, f in re.findall(r'^MATHRI_CGRID(32|64)_(p[en]\d+k?)\(MATHRI_CDECL\w+, (\w+)\)',
                              (ROOT / 'c' / 'mathri_complex.h').read_text(), re.M):
        fs.setdefault(f[:-1] if b == '32' else f, {})[b] = (f, a)
    return dict(sorted(fs.items()))


def second_names():
    """Those of NAMES, in both formats."""
    return [f + suffix for f in NAMES for suffix in ('', 'f')]


def rewrite(lines):
    """The lines of docs/complex.md with the table written again."""
    rows = ['| Function | binary32 (`f`) | binary64 |', '|---|---|---|']
    for f, by in functions().items():
        note = f' (= `{NAMES[f]}`)' if f in NAMES else ''
        rows.append(f'| `{f}`{note} | `_{by["32"][1]}` | `_{by["64"][1]}` |')
    return lines[:lines.index(BEGIN) + 1] + rows + lines[lines.index(END):]


PAGE = '''# Timings of the complex functions

The functions are those of [complex.md](complex.md).

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracy, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, and on inputs of every magnitude. Some programs compute in round-to-nearest, and switch to it and back in the other modes. `clogp1` is `clog1p` under another name, with the same timings.
'''


def main():
    from site_speed import CPUS
    from speed_svg import html
    page = PAGE
    for f, by in functions().items():
        if f not in NAMES:
            page += f'\n### `{f}`\n\n' + '\n\n'.join(html(by[b][0], CPUS) for b in ('64', '32')) + '\n'
    (ROOT / 'docs' / 'complex-timings.md').write_text(page)


if __name__ == '__main__':
    main()
