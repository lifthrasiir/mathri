#!/usr/bin/env python3
"""Write the Apple M4 timings of README.md and docs/*.md (docs/timings.md tells how they were measured).

    tools/doc_tables.py [MERGED.tsv] [--check] [--root DIR]
    tools/doc_tables.py --import LIBRARY MERGED.tsv     # LIBRARY: apple, glibc or core-math

MERGED.tsv is the `merged.tsv` of tools/bench_table.sh (`name config latency throughput`, core
cycles). The libraries' timings are kept apart, in docs/timings/libm.tsv (`library function mode
latency throughput`), and change only with --import, which replaces one library's rows with those
of a bench (with FMA: the system libm's bare names for apple and glibc, `cr_<f>` for core-math, as
`CORE_MATH=DIR tools/bench_table.sh` writes them), and writes nothing else. Otherwise the script
rewrites, in place, the Mathri cells from MERGED.tsv (when given; else they stay as they are) and
the libraries' cells from libm.tsv:

* in README.md, the table of "## Functions": the column "Best libm", for each of latency and
  throughput the least of the three libraries' in round-to-nearest, marked ᵃ (Apple), ᶜ (CORE-MATH)
  or ᵍ (glibc), several marks when they print the same; the columns `_cr`, `_p0` and `_in`
  (round-to-nearest, with FMA: `mathri_<f>_cr`, `_p0`, `_in`, where `<f>` is the first name of the
  row);
* in docs/*.md, every table `| Function | RN | RD | RU | RZ |` right after a paragraph on the
  Apple M4 in core cycles: before the first row of each function `<f>` (a library's row, or a
  program `mathri_<f>_…`), the rows `Apple `<f>``, `glibc `<f>`` and `CORE-MATH `<f>`` of the
  libraries that have it, in that order (other rows of the libraries are dropped); each row
  `mathri_…` gets the cells `FMA<br>(FMA-free)`, `—` for a program that a build does not have.

Rows of programs are never added: to add a program, write its row with the first cell only
(`` | `mathri_<f>_in` | | | | | ``) and run the script. A docs row whose program the bench does
not have, in neither build, is removed; a README cell
whose program it does not have is kept as it is ("—" or empty). A README cell is of a public name,
and gives the scalar program that the name runs on the M4 with FMA, which may be a stronger one's
(`mathri_atanf_p0` runs `mathri_atanf_cr`): c/impls.c lists them (`programs`). Tables elsewhere (the
Zen 5 ones in ns, scratch benches with other flags) are left alone. Values print with three
significant digits (one decimal below 100, none from 100 up).
With --check, nothing is written and the exit status is 1 when a file would change.
"""
import argparse
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
MODES = ('RN', 'RD', 'RU', 'RZ')
LIBM_TSV = os.path.join('docs', 'timings', 'libm.tsv')
LIBS = ('apple', 'glibc', 'core-math')
LIB_NAMES = {'apple': 'Apple', 'glibc': 'glibc', 'core-math': 'CORE-MATH'}
LIB_MARKS = {'apple': 'ᵃ', 'core-math': 'ᶜ', 'glibc': 'ᵍ'}
# Apple's names of the functions it has only under a reserved name
APPLE_RESERVED = {'sinpi', 'cospi', 'tanpi', 'sinpif', 'cospif', 'tanpif', 'exp10', 'exp10f'}
DOC_HEADER = re.compile(r'^\| *(Function|Program) *\| *RN *\| *RD *\| *RU *\| *RZ *\|\s*$')
M4_PARA = re.compile(r'Apple M4.*core cycles')
LIB_ROW = re.compile(r'(?:(?:libm|Apple|glibc|CORE-MATH) )?`(?!mathri_)(?:__)?([a-z0-9_]+)`')
PROGRAM = re.compile(r'mathri_([a-z0-9]+?)_(?:cr|in|p[0-9]+)(?:_|$)')


def load(path):
    d = {}
    for line in open(path):
        n, c, lat, thr = line.rstrip('\n').split('\t')
        d[(n, c)] = (float(lat), float(thr))
    return d


def load_libs(path):
    d = {}
    for line in open(path):
        if line.startswith('#') or not line.strip():
            continue
        lib, f, m, lat, thr = line.rstrip('\n').split('\t')
        d[(lib, f, m)] = (float(lat), float(thr))
    return d


def import_lib(path, lib, merged):
    keep = [l for l in open(path) if l.startswith('#') or l.split('\t')[0] != lib]
    rows = []
    for (n, c), (lat, thr) in load(merged).items():
        if not c.startswith('fma-') or n.startswith('mathri_'):
            continue
        if lib == 'core-math':
            if not n.startswith('cr_'):
                continue
            f = n[3:]
        elif n.startswith('cr_'):
            continue
        else:
            f = n[2:] if n.startswith('__') else n
        rows.append(f'{lib}\t{f}\t{c[4:]}\t{lat:.2f}\t{thr:.2f}\n')
    head = [l for l in keep if l.startswith('#')]
    body = [l for l in keep if not l.startswith('#')] + rows

    def key(line):
        lb, f, m = line.split('\t')[:3]
        return LIBS.index(lb), f, MODES.index(m)
    with open(path, 'w') as o:
        o.writelines(head + sorted(body, key=key))
    print(f'{path}: {len(rows)} rows of {lib}')


def num(v):
    s = f'{v:.1f}'
    return f'{v:.0f}' if float(s) >= 100 else s


def pair(d, name, cfg):
    v = d.get((name, cfg))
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


def lib_rows(libs, f):
    out = []
    for lib in LIBS:
        vals = [libs.get((lib, f, m)) for m in MODES]
        if all(v is None for v in vals):
            continue
        name = '__' + f if lib == 'apple' and f in APPLE_RESERVED else f
        cells = [f' {num(v[0])} / {num(v[1])} ' if v else ' — ' for v in vals]
        out.append(join_row([f' {LIB_NAMES[lib]} `{name}` '] + cells))
    return out


def doc_tables(lines, d, libs, path, log):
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
        seen = set()
        while i < len(lines) and lines[i].startswith('|'):
            row = lines[i]
            i += 1
            cells = split_row(row)
            first = cells[0].strip()
            m = LIB_ROW.fullmatch(first)
            if m:
                if m.group(1) not in seen:
                    seen.add(m.group(1))
                    out.extend(lib_rows(libs, m.group(1)))
                continue
            m = re.fullmatch(r'`(mathri_[a-z0-9_]+)`', first)
            if not m:
                log(f'{path}: row {first!r} is not a program; kept')
                out.append(row)
                continue
            name = m.group(1)
            fam = PROGRAM.match(name)
            if fam and fam.group(1) not in seen:
                seen.add(fam.group(1))
                out.extend(lib_rows(libs, fam.group(1)))
            if d is None:
                out.append(row)
                continue
            fma = [pair(d, name, f'fma-{r}') for r in MODES]
            nf = [pair(d, name, f'nofma-{r}') for r in MODES]
            if all(c is None for c in fma + nf):
                log(f'{path}: no {name} in the bench; row removed')
                continue
            new = [f' {a or "—"}<br>({b or "—"}) ' for a, b in zip(fma, nf)]
            out.append(join_row([cells[0]] + new))
    return out


def best(libs, f):
    """The README cell of the libraries: the least latency and throughput in round-to-nearest, marked."""
    vals = {lib: libs[(lib, f, 'RN')] for lib in LIBS if (lib, f, 'RN') in libs}
    if not vals:
        return None
    parts = []
    for k in (0, 1):
        low = num(min(v[k] for v in vals.values()))
        marks = ''.join(LIB_MARKS[lib] for lib in sorted(vals, key=lambda l: LIB_MARKS[l]) if num(vals[lib][k]) == low)
        parts.append(low + marks)
    return ' / '.join(parts)


def programs(root):
    """The scalar program that each public name runs with FMA on a target that is not x86, from the
    table of public names in c/impls.c."""
    runs, on, table = {}, [], False
    known = {'#if MATHRI_FMA': True, '#if !MATHRI_FMA': False, '#if MATHRI_X86': False,
             '#if !MATHRI_X86': True, '#ifdef MATHRI_VEC256': True, '#ifdef MATHRI_VEC512': True}
    with open(os.path.join(root, 'c', 'impls.c')) as f:
        for line in f:
            line = line.strip()
            if line.startswith('const mathri_export mathri_exports'):
                table, on = True, []
            elif not table:
                continue
            elif line.startswith('};'):
                break
            elif line in known:
                on.append(known[line])
            elif line == '#else':
                on[-1] = not on[-1]
            elif line == '#endif':
                on.pop()
            elif line.startswith('#'):
                sys.exit(f'c/impls.c: a condition this script does not know: {line}')
            elif all(on) and (m := re.match(r'MATHRI_EXPORTS?(?:32|64)\((\w+), (\w+), (\w+)\)', line)):
                runs[f'mathri_{m[1]}_{m[2]}'] = f'mathri_{m[3]}'
    return runs


def readme_table(lines, d, libs, runs, log):
    out, i = [], 0
    while i < len(lines):
        line = lines[i]
        out.append(line)
        i += 1
        if not line.startswith('| Function | Best libm |'):
            continue
        head = [c.strip() for c in split_row(line)]
        cols = {'`_cr`': '_cr', '`_p0`': '_p0', '`_in`': '_in'}
        idx = {k: head.index(k) for k in cols}
        ilib = head.index('Best libm')
        out.append(lines[i])
        i += 1
        while i < len(lines) and lines[i].startswith('|'):
            row = lines[i]
            i += 1
            cells = split_row(row)
            m = re.search(r'`([a-z0-9_]+)`', cells[0])
            f = m.group(1)
            b = best(libs, f)
            cells[ilib] = f' {b or "—"} '
            for k, suf in cols.items():
                if d is None:
                    continue
                name = f'mathri_{f}{suf}'
                v = pair(d, runs.get(name, name), 'fma-RN')
                if v is not None:
                    cells[idx[k]] = f' {v} '
                elif cells[idx[k]].strip() not in ('', '—'):
                    log(f'README.md: no {name} in the bench; cell {cells[idx[k]].strip()!r} kept')
            out.append(join_row(cells))
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('merged', nargs='?')
    ap.add_argument('--check', action='store_true')
    ap.add_argument('--import', dest='lib', choices=LIBS, help='replace this library\'s rows of libm.tsv')
    ap.add_argument('--root', default=ROOT, help='the tree to rewrite (default: this checkout)')
    a = ap.parse_args()
    libm = os.path.join(a.root, LIBM_TSV)
    if a.lib:
        if not a.merged:
            ap.error('--import needs MERGED.tsv')
        import_lib(libm, a.lib, a.merged)
        return
    d = load(a.merged) if a.merged else None
    libs = load_libs(libm)
    runs = programs(a.root)
    log = Log()
    files = ['README.md'] + sorted('docs/' + f for f in os.listdir(os.path.join(a.root, 'docs'))
                                   if f.endswith('.md'))
    changed = []
    for rel in files:
        path = os.path.join(a.root, rel)
        text = open(path, encoding='utf-8').read()
        lines = text.split('\n')
        if rel == 'README.md':
            new = readme_table(lines, d, libs, runs, log)
        else:
            new = doc_tables(lines, d, libs, rel, log)
        new_text = '\n'.join(new)
        if new_text != text:
            changed.append(rel)
            if not a.check:
                open(path, 'w', encoding='utf-8').write(new_text)
    print(f'{"would change" if a.check else "changed"}: {" ".join(changed) or "nothing"}')
    sys.exit(1 if a.check and changed else 0)


if __name__ == '__main__':
    main()
