#!/usr/bin/env python3
"""Write the Apple M4 timings of README.md and docs/*.md from a bench of tools/bench_table.sh.

    tools/doc_tables.py MERGED.tsv [--check] [--root DIR]

MERGED.tsv is the `merged.tsv` of tools/bench_table.sh (`name config latency throughput`, core
cycles; the system libm's rows have bare names). The script rewrites, in place:

* in README.md, the table of "## Functions": the columns "System libm", `_cr`, `_p0` and `_in`
  (round-to-nearest, with FMA; the libm's `<f>` (or Apple's `__<f>`), `mathri_<f>_cr`, `_p0`, `_in`,
  where `<f>` is the first name of the row);
* in docs/*.md, every table `| Function | RN | RD | RU | RZ |` right after a paragraph on the
  Apple M4 in core cycles: each row `libm `f`` gets the libm's cells (from the FMA build), each row
  `mathri_…` the cells `FMA<br>(FMA-free)`, `—` for a program that a build does not have.

Rows are never added: to add a program, write its row with the first cell only
(`` | `mathri_<f>_in` | | | | | ``) and run the script. A docs row whose program the bench does
not have, in neither build, is removed; a README cell
whose program it does not have is kept as it is ("—" or empty), except the names of ALIASES, which
run another program. Tables elsewhere (the Zen 5 ones in ns, scratch benches with other flags) are
left alone. Values print with three significant digits (one decimal below 100, none from 100 up).
With --check, nothing is written and the exit status is 1 when a file would change.
"""
import argparse
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
MODES = ('RN', 'RD', 'RU', 'RZ')
# README: public names whose programs the bench lists under another name (`Mathri.Registry`):
# `mathri_<f>_p0` runs `cr`. (The docs' rows are programs, not names, and take no alias.)
ALIASES = {
    'mathri_exp10f_p0': 'mathri_exp10f_cr',
    'mathri_exp10m1f_p0': 'mathri_exp10m1f_cr',
    'mathri_exp2m1f_p0': 'mathri_exp2m1f_cr',
    'mathri_hypotf_p0': 'mathri_hypotf_cr',
    'mathri_cbrt_p0': 'mathri_cbrt_cr',
    'mathri_cbrtf_p0': 'mathri_cbrtf_cr',
    'mathri_rsqrt_p0': 'mathri_rsqrt_cr',
    'mathri_rsqrtf_p0': 'mathri_rsqrtf_cr',
    'mathri_erfcf_p0': 'mathri_erfcf_cr',
    'mathri_atanpif_p0': 'mathri_atanpif_cr',
    'mathri_asinpif_p0': 'mathri_asinpif_cr',
    'mathri_acospif_p0': 'mathri_acospif_cr',
}
DOC_HEADER = re.compile(r'^\| *(Function|Program) *\| *RN *\| *RD *\| *RU *\| *RZ *\|\s*$')
M4_PARA = re.compile(r'Apple M4.*core cycles')


def load(path):
    d = {}
    for line in open(path):
        n, c, lat, thr = line.rstrip('\n').split('\t')
        d[(n, c)] = (float(lat), float(thr))
    return d


def num(v):
    s = f'{v:.1f}'
    return f'{v:.0f}' if float(s) >= 100 else s


def pair(d, name, cfg):
    v = d.get((name, cfg))
    if v is None and not name.startswith('mathri_'):
        v = d.get(('__' + name, cfg))  # Apple's libm: __sinpi, __exp10, ...
    return None if v is None else f'{num(v[0])} / {num(v[1])}'


def split_row(line):
    cells = line.strip().split('|')
    return cells[1:-1]


def join_row(cells):
    return '|' + '|'.join(cells) + '|'


class Log:
    def __init__(self):
        self.msgs = []

    def __call__(self, msg):
        self.msgs.append(msg)
        print(msg, file=sys.stderr)


def doc_tables(lines, d, path, log):
    out, i = [], 0
    while i < len(lines):
        line = lines[i]
        out.append(line)
        i += 1
        if not DOC_HEADER.match(line):
            continue
        j = len(out) - 2
        while j >= 0 and not out[j].strip():
            j -= 1
        if j < 0 or not M4_PARA.search(out[j]):
            continue
        # the separator, then the rows
        if i < len(lines) and lines[i].startswith('|-'):
            out.append(lines[i])
            i += 1
        while i < len(lines) and lines[i].startswith('|'):
            row = lines[i]
            i += 1
            cells = split_row(row)
            first = cells[0].strip()
            m = re.fullmatch(r'libm `([a-z0-9_]+)`', first)
            if m:
                new = [pair(d, m.group(1), f'fma-{r}') for r in MODES]
                if None in new:
                    log(f'{path}: no libm `{m.group(1)}` in the bench; row kept')
                    out.append(row)
                    continue
                out.append(join_row([cells[0]] + [f' {c} ' for c in new]))
                continue
            m = re.fullmatch(r'`(mathri_[a-z0-9_]+)`', first)
            if not m:
                log(f'{path}: row {first!r} is not a program; kept')
                out.append(row)
                continue
            name = m.group(1)
            fma = [pair(d, name, f'fma-{r}') for r in MODES]
            nf = [pair(d, name, f'nofma-{r}') for r in MODES]
            if all(c is None for c in fma + nf):
                log(f'{path}: no {name} in the bench; row removed')
                continue
            new = [f' {a or "—"}<br>({b or "—"}) ' for a, b in zip(fma, nf)]
            out.append(join_row([cells[0]] + new))
    return out


def readme_table(lines, d, log):
    out, i = [], 0
    while i < len(lines):
        line = lines[i]
        out.append(line)
        i += 1
        if not line.startswith('| Function | System libm |'):
            continue
        head = [c.strip() for c in split_row(line)]
        cols = {'System libm': None, '`_cr`': '_cr', '`_p0`': '_p0', '`_in`': '_in'}
        idx = {k: head.index(k) for k in cols}
        out.append(lines[i])
        i += 1
        while i < len(lines) and lines[i].startswith('|'):
            row = lines[i]
            i += 1
            cells = split_row(row)
            m = re.search(r'`([a-z0-9_]+)`', cells[0])
            f = m.group(1)
            for k, suf in cols.items():
                name = f if suf is None else f'mathri_{f}{suf}'
                v = pair(d, ALIASES.get(name, name), 'fma-RN')
                if v is not None:
                    cells[idx[k]] = f' {v} '
                elif cells[idx[k]].strip() not in ('', '—'):
                    log(f'README.md: no {name} in the bench; cell {cells[idx[k]].strip()!r} kept')
            out.append(join_row(cells))
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('merged')
    ap.add_argument('--check', action='store_true')
    ap.add_argument('--root', default=ROOT, help='the tree to rewrite (default: this checkout)')
    a = ap.parse_args()
    d = load(a.merged)
    log = Log()
    files = ['README.md'] + sorted('docs/' + f for f in os.listdir(os.path.join(a.root, 'docs'))
                                   if f.endswith('.md'))
    changed = []
    for rel in files:
        path = os.path.join(a.root, rel)
        text = open(path, encoding='utf-8').read()
        lines = text.split('\n')
        new = readme_table(lines, d, log) if rel == 'README.md' else doc_tables(lines, d, rel, log)
        new_text = '\n'.join(new)
        if new_text != text:
            changed.append(rel)
            if not a.check:
                open(path, 'w', encoding='utf-8').write(new_text)
    print(f'{"would change" if a.check else "changed"}: {" ".join(changed) or "nothing"}')
    sys.exit(1 if a.check and changed else 0)


if __name__ == '__main__':
    main()
