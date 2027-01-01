#!/usr/bin/env python3
"""Keep the timings of docs/timings/*.tsv, and the tables of the functions in docs/special.md and docs/complex.md
(docs/timings.md tells how the timings were measured, and the format of the files).

    tools/bench/doc_tables.py --import OUTDIR [--arch ARCH]   # OUTDIR: of tools/bench/bench_table.py
    tools/bench/doc_tables.py [--check] [--root DIR]

The first form puts the timings of a bench into docs/timings/, in core cycles: those of the libraries
into libm.tsv, those of Mathri into mathri.tsv, mathri-special.tsv and mathri-complex.tsv, by the header
that declares the function. A timing replaces the one of the same machine (ARCH, default apple-m4),
function, program, domain and mode; the others stay, but for programs that c/ no longer has. It also
writes domains.tsv, and names.tsv, the program behind each public name, from c/. No page holds a timing:
tools/bench/site_speed.py draws the graphs that the pages show from these files.

The second rewrites, in place and from the public names of c/, which accuracies each function has:

* in docs/special.md, the columns `_cr` and `_in`, and `_pN`, the most accurate one, after which a note in
  parentheses stays;
* in docs/complex.md, the table of tools/bench/complex_table.py.

It also tells which functions with timings have no graph in docs/. Rows of docs/special.md are never added.
With --check, nothing is written and the exit status is 1 when a file would change.
"""
import argparse
import os
import re
import sys

ROOT = os.path.abspath(os.path.join(__file__, '../../..'))
ARCH = 'apple-m4'  # the default machine
MODES = ('RN', 'RD', 'RU', 'RZ')
DOMAINS = ('typical', 'log-uniform')
TIMINGS = os.path.join('docs', 'timings')
# in the order of the files
LIBS = ('apple', 'glibc', 'musl', 'llvm-libc', 'core-math', 'gsl', 'cephes', 'metallic', 'pxfm')
LIB_PREFIX = {'musl': 'musl_', 'llvm-libc': 'llvm_', 'core-math': 'cr_', 'cephes': 'cephes_',
              'metallic': 'metallic_', 'pxfm': 'pxfm_'}  # of the bench, not the library's
HEADERS = {
    'libm': ('arch', 'library', 'function', 'name', 'domain', 'mode', 'latency', 'throughput'),
    'mathri': ('arch', 'function', 'program', 'lanes', 'fma', 'domain', 'mode', 'latency', 'throughput'),
    'names': ('arch', 'fma', 'function', 'accuracies', 'lanes', 'program'),
    'domains': ('function', 'domain', 'set'),
}
HEADERS['mathri-special'] = HEADERS['mathri-complex'] = HEADERS['mathri']


def natural(s):
    """A sort key: numbers by value, `sin` before `sinf` before `sin_…`."""
    return [(1, int(t), '') if t.isdigit() else (0, 0, t) for t in re.split(r'(\d+)', s) if t]


# ---- the files -----------------------------------------------------------------------------------

def path_of(root, table):
    return os.path.join(root, TIMINGS, table + '.tsv')


def read(root, table):
    """The rows of a table, as tuples."""
    path = path_of(root, table)
    if not os.path.exists(path):
        return []
    with open(path, encoding='utf-8') as f:
        rows = [tuple(line.rstrip('\n').split('\t')) for line in f]
    if rows[0] != HEADERS[table]:
        sys.exit(f'{path}: not the columns {" ".join(HEADERS[table])}')
    return rows[1:]


def write(root, table, rows):
    with open(path_of(root, table), 'w', encoding='utf-8') as f:
        f.writelines('\t'.join(r) + '\n' for r in [HEADERS[table], *rows])


# ---- c/ ------------------------------------------------------------------------------------------

class Library:
    """What c/ has: the programs of each header, and the program behind each public name."""

    def __init__(self, root):
        self.table = {}     # program -> 'mathri', 'mathri-special' or 'mathri-complex'
        self.function = {}  # program -> its function
        self.exports = {}   # (fma, m4) -> {(function, accuracy, lanes): program}
        for table, d in ('mathri', 'c'), ('mathri-special', 'c/special'):
            with open(os.path.join(root, d, 'impls.c')) as f:
                lines = f.read().split('\n')
            for line in lines:
                if m := re.match(r'  \{"(mathri_\w+)", "(\w+)", \d', line):
                    self.table[m[1]] = table
                    self.function[m[1]] = m[2]
            for fma in True, False:
                for m4 in True, False:
                    self.exports.setdefault((fma, m4), {}).update(self._exports(d, lines, fma, m4))
        with open(os.path.join(root, 'c', 'mathri_complex.h')) as f:
            for b, a, f_ in re.findall(r'^MATHRI_CGRID(32|64)_(p[en]\d+k?)\(MATHRI_CDECL\w+, (\w+)\)', f.read(), re.M):
                p = f'mathri_{f_}_{a}'
                self.table[p] = 'mathri-complex'
                self.function[p] = f_
                for e in self.exports.values():  # and every larger N
                    for n in range(int(re.search(r'\d+', a)[0]), 23 if b == '32' else 52):
                        e[f_, re.sub(r'\d+', str(n), a), 1] = p

    @staticmethod
    def _exports(d, lines, fma, m4):
        runs, on, table = {}, [], False
        known = {'#if MATHRI_FMA': fma, '#if !MATHRI_FMA': not fma, '#if MATHRI_M4': m4, '#if !MATHRI_M4': not m4,
                 '#ifdef MATHRI_VEC256': True, '#ifdef MATHRI_VEC512': True}
        for line in lines:
            line = line.strip()
            if re.match(r'const mathri_export mathri\w*_exports', line):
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
                sys.exit(f'{d}/impls.c: a condition this script does not know: {line}')
            elif not all(on):
                continue
            elif m := re.match(r'MATHRI_EXPORT([SV]?)(32|64)\((\w+), (\w+), (\w+)\)', line):
                lanes = {'S': (1,), 'V': (4, 8, 16), '': (1, 4, 8, 16)}[m[1]]
                for n in lanes:
                    runs[m[3], m[4], n if m[2] == '32' or n == 1 else n // 2] = f'mathri_{m[5]}'
            elif m := re.match(r'\{"mathri_(\w+)_([a-z0-9]+)", "(\w+)", (\d+),', line):
                runs[m[1], m[2], int(m[4])] = m[3]
            elif line:
                sys.exit(f'{d}/impls.c: an export this script does not know: {line}')
        return runs


def ranges(accs):
    """`cr p0 p1 p2 p5` as `cr,p0-p2,p5`."""
    out = []
    for a in sorted(accs, key=natural):
        m = re.fullmatch(r'(\D+)(\d+)(\D*)', a)
        if m and out and out[-1][0] == (m[1], m[3]) and out[-1][2] == int(m[2]) - 1:
            out[-1][2] += 1
        else:
            out.append([(m[1], m[3]), int(m[2]), int(m[2])] if m else [a, None, None])
    return ','.join(k if i is None else f'{k[0]}{i}{k[1]}' + (f'-{k[0]}{j}{k[1]}' if j > i else '') for k, i, j in out)


def names(c, archs):
    """The rows of names.tsv."""
    out = []
    for arch in sorted(archs):
        for fma in True, False:
            by = {}
            for (f, a, lanes), p in c.exports[fma, arch.endswith('-m4')].items():
                by.setdefault((f, lanes, p), []).append(a)
            rows = [(arch, 'yes' if fma else 'no', f, ranges(a), str(lanes), p) for (f, lanes, p), a in by.items()]
            out += sorted(rows, key=lambda r: (natural(r[2]), int(r[4]), natural(r[3])))
    return out


# ---- import --------------------------------------------------------------------------------------

def import_bench(root, d, arch):
    c = Library(root)
    new = {t: {} for t in ('libm', 'mathri', 'mathri-special', 'mathri-complex')}
    with open(os.path.join(d, 'merged.tsv'), encoding='utf-8') as f:
        for line in f:
            lib, func, name, config, dom, lat, thr = line.rstrip('\n').split('\t')
            build, mode = config.split('-')
            if lib != 'mathri':
                name = name.removeprefix(LIB_PREFIX.get(lib, ''))
                new['libm'][arch, lib, func, name, dom, mode] = (lat, thr)
                continue
            m = re.fullmatch(r'(\w+?)(?:_x(\d+))?', name)
            if m[1] not in c.table:
                sys.exit(f'{name}: not in c/')
            new[c.table[m[1]]][arch, func, m[1], m[2] or '1', 'yes' if build == 'fma' else 'no', dom, mode] = (lat, thr)

    def key(r):
        if r[1] in LIBS:
            return r[0], LIBS.index(r[1]), natural(r[2]), natural(r[3]), DOMAINS.index(r[4]), MODES.index(r[5])
        return r[0], natural(r[1]), natural(r[2]), int(r[3]), r[4] != 'yes', DOMAINS.index(r[5]), MODES.index(r[6])
    archs = set()
    for table, cells in new.items():
        rows = {r[:-2]: r[-2:] for r in read(root, table)}
        gone = [k for k in rows if table != 'libm' and c.table.get(k[2]) != table]
        for k in gone:
            del rows[k]
        rows |= cells
        archs |= {k[0] for k in rows}
        write(root, table, [k + rows[k] for k in sorted(rows, key=key)])
        print(f'{TIMINGS}/{table}.tsv: {len(cells)} timings, {len(gone)} of programs that are gone')
    write(root, 'names', names(c, archs))
    sets = {r[:2]: r for r in read(root, 'domains')}
    with open(os.path.join(d, 'domains.tsv'), encoding='utf-8') as f:
        sets |= {tuple(line.split('\t')[:2]): tuple(line.rstrip('\n').split('\t')) for line in f}
    write(root, 'domains', sorted(sets.values(), key=lambda r: (natural(r[0]), DOMAINS.index(r[1]))))


# ---- the tables ----------------------------------------------------------------------------------

def function_table(lines, runs):
    """docs/special.md with the accuracies of its table of functions, runs being those of Library.exports."""
    out, head = [], None
    for line in lines:
        if not line.startswith('|'):
            head = None
        elif re.match(r'\| Function \|.*\| `_cr` \|', line):
            head = [c.strip() for c in split_row(line)]
        elif head and not line.startswith('|-'):
            cells = split_row(line)
            f = re.search(r'`([a-z0-9_]+)`', cells[0])[1]
            for acc in 'cr', 'in':
                cells[head.index(f'`_{acc}`')] = ' yes ' if (f, acc, 1) in runs else ' — '
            k = head.index('`_pN` from')
            least = min((a for g, a, n in runs if g == f and n == 1 and re.fullmatch(r'p\d+[ka]?', a)), key=natural, default=None)
            note = re.search(r' \(.*\)', cells[k])  # what the promise is where it is not one in ulps
            cells[k] = f' `_{least}`{note[0] if note else ""} ' if least else ' — '
            line = '|' + '|'.join(cells) + '|'
        out.append(line)
    return out


def split_row(line):
    return re.split(r'(?<!\\)\|', line.strip())[1:-1]


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--import', dest='bench', metavar='OUTDIR', help='take the timings of this bench')
    ap.add_argument('--arch', default=ARCH, help=f'the machine of the bench (default: {ARCH})')
    ap.add_argument('--check', action='store_true')
    ap.add_argument('--root', default=ROOT, help='the tree to rewrite (default: this checkout)')
    a = ap.parse_args()
    if a.bench:
        import_bench(a.root, a.bench, a.arch)
        return
    import complex_table
    runs, changed = Library(a.root).exports[True, True], []
    for rel, rewrite in (('docs/special.md', lambda lines: function_table(lines, runs)), ('docs/complex.md', complex_table.rewrite)):
        path = os.path.join(a.root, rel)
        with open(path, encoding='utf-8') as f:
            text = f.read()
        new = '\n'.join(rewrite(text.split('\n')))
        if new != text:
            changed.append(rel)
            if not a.check:
                with open(path, 'w', encoding='utf-8') as f:
                    f.write(new)
    print(f'{"would change" if a.check else "changed"}: {" ".join(changed) or "nothing"}')
    drawn = set()
    for name in os.listdir(os.path.join(a.root, 'docs')):
        if name.endswith('.md'):
            with open(os.path.join(a.root, 'docs', name), encoding='utf-8') as f:
                drawn |= set(re.findall(r'/inserts/(\w+)\.', f.read()))
    timed = {r[1] for table in ('mathri', 'mathri-special', 'mathri-complex') for r in read(a.root, table)}
    if missing := sorted(timed - drawn - set(complex_table.second_names()), key=natural):
        print(f'no graph in docs/: {" ".join(missing)}')
    sys.exit(1 if a.check and changed else 0)


if __name__ == '__main__':
    main()
