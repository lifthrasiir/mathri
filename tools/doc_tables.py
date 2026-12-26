#!/usr/bin/env python3
"""Keep the timings of docs/timings/*.tsv, and write the tables of README.md and docs/*.md from them
(docs/timings.md tells how they were measured, and the format of the files).

    tools/doc_tables.py --import OUTDIR [--arch ARCH]   # OUTDIR: of tools/bench_table.sh
    tools/doc_tables.py [--check] [--root DIR]

The first form puts the timings of a bench into docs/timings/, in core cycles: those of the libraries
into libm.tsv, those of Mathri into mathri.tsv, mathri-special.tsv and mathri-complex.tsv, by the header
that declares the function. A timing replaces the one of the same machine (ARCH, default apple-m4),
function, program, domain and mode; the others stay, but for programs that c/ no longer has. It also
writes domains.tsv, and names.tsv, the program behind each public name, from c/.

The second rewrites, in place and from these files alone, the cells of the Apple M4 tables:

* in README.md, the table of "## Functions", on the typical domain in round-to-nearest: the column "Best
  libm", for each of latency and throughput the least of the libraries', with the library's mark
  (LIB_MARKS), several marks when they print the same; the columns `_cr`, `_p0` and `_in`, the scalar
  program that the name `mathri_<f>_cr`, … runs with FMA, where `<f>` is the first name of the row;
* in docs/special.md, the same, with `_pN` for the most accurate one;
* in docs/complex.md, the table of tools/complex_table.py;
* in docs/*.md, every table `| Function | Domain | RN | RD | RU | RZ |`: each row of a program
  `mathri_…` gets the cells `FMA<br>(FMA-free)`, `—` for a program that a build does not have, on the
  typical domain and, in a second row with no name, on all of the function's domain. Before the first
  program of each function come the rows of the libraries that have it (other rows of libraries are
  dropped).

Rows of programs are never added: to add a program, write its row with the first cell only
(`` | `mathri_<f>_in` | | | | | | ``) and run the script. A docs row whose program has no timing, in
neither build, is removed; a README cell whose program has none is kept as it is ("—" or empty). Tables
with other headers (the Zen 5 ones in ns, scratch benches with other flags) are left alone. Values print
with three significant digits (one decimal below 100, none from 100 up).
With --check, nothing is written and the exit status is 1 when a file would change.
"""
import argparse
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ARCH = 'apple-m4'  # the machine of the tables
MODES = ('RN', 'RD', 'RU', 'RZ')
DOMAINS = ('typical', 'log-uniform')
TIMINGS = os.path.join('docs', 'timings')
# in the order of the rows of docs/
LIBS = ('apple', 'glibc', 'musl', 'llvm-libc', 'core-math', 'gsl')
LIB_NAMES = {'apple': 'Apple', 'glibc': 'glibc', 'musl': 'musl', 'llvm-libc': 'LLVM-libc', 'core-math': 'CORE-MATH',
             'gsl': 'GSL'}
# in the order of the marks of a tie
LIB_MARKS = {'apple': 'ᵃ', 'core-math': 'ᶜ', 'glibc': 'ᵍ', 'llvm-libc': 'ᴸ', 'musl': 'ᵐ', 'gsl': 'ˢ'}
LIB_PREFIX = {'musl': 'musl_', 'llvm-libc': 'llvm_', 'core-math': 'cr_'}  # of the bench, not the library's
HEADERS = {
    'libm': ('arch', 'library', 'function', 'name', 'domain', 'mode', 'latency', 'throughput'),
    'mathri': ('arch', 'function', 'program', 'lanes', 'fma', 'domain', 'mode', 'latency', 'throughput'),
    'names': ('arch', 'fma', 'function', 'accuracies', 'lanes', 'program'),
    'domains': ('function', 'domain', 'set'),
}
HEADERS['mathri-special'] = HEADERS['mathri-complex'] = HEADERS['mathri']
DOC_HEADER = '| Function | Domain | RN | RD | RU | RZ |'
LIB_ROW = re.compile(r'(?:%s) `\w+`' % '|'.join(LIB_NAMES.values()))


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
        self.exports = {}   # (fma, x86) -> {(function, accuracy, lanes): program}
        for table, d in ('mathri', 'c'), ('mathri-special', 'c/special'):
            with open(os.path.join(root, d, 'impls.c')) as f:
                lines = f.read().split('\n')
            for line in lines:
                if m := re.match(r'  \{"(mathri_\w+)", "(\w+)", \d', line):
                    self.table[m[1]] = table
                    self.function[m[1]] = m[2]
            for fma in True, False:
                for x86 in True, False:
                    self.exports.setdefault((fma, x86), {}).update(self._exports(d, lines, fma, x86))
        with open(os.path.join(root, 'c', 'mathri_complex.h')) as f:
            for b, a, f_ in re.findall(r'^MATHRI_CGRID(32|64)_(p[en]\d+k?)\(MATHRI_CDECL\w+, (\w+)\)', f.read(), re.M):
                p = f'mathri_{f_}_{a}'
                self.table[p] = 'mathri-complex'
                self.function[p] = f_
                for e in self.exports.values():  # and every larger N
                    for n in range(int(re.search(r'\d+', a)[0]), 23 if b == '32' else 52):
                        e[f_, re.sub(r'\d+', str(n), a), 1] = p

    @staticmethod
    def _exports(d, lines, fma, x86):
        runs, on, table = {}, [], False
        known = {'#if MATHRI_FMA': fma, '#if !MATHRI_FMA': not fma, '#if MATHRI_X86': x86, '#if !MATHRI_X86': not x86,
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
            for (f, a, lanes), p in c.exports[fma, arch.startswith('x86') or '-x86' in arch].items():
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

def num(v):
    s = f'{v:.1f}'
    return f'{v:.0f}' if float(s) >= 100 else s


def pair(v):
    return None if v is None else f'{num(v[0])} / {num(v[1])}'


def split_row(line):
    return line.strip().split('|')[1:-1]


def join_row(cells):
    return '|' + '|'.join(cells) + '|'


class Data:
    """The timings of one machine."""

    def __init__(self, root, arch=ARCH):
        self.libs = {}      # (library, function, domain, mode) -> (latency, throughput)
        self.lib_name = {}  # (library, function) -> the name the library has it by
        for a, lib, f, name, dom, mode, lat, thr in read(root, 'libm'):
            if a == arch:
                self.libs[lib, f, dom, mode] = (float(lat), float(thr))
                self.lib_name[lib, f] = name
        self.mathri, self.function = {}, {}  # (program with _xL, fma, domain, mode); program with _xL -> function
        for table in 'mathri', 'mathri-special', 'mathri-complex':
            for a, f, p, lanes, fma, dom, mode, lat, thr in read(root, table):
                if a == arch:
                    p += '' if lanes == '1' else f'_x{lanes}'
                    self.mathri[p, fma == 'yes', dom, mode] = (float(lat), float(thr))
                    self.function[p] = f
        self.sets = {(f, dom): s for f, dom, s in read(root, 'domains')}
        self.runs = Library(root).exports[True, False]  # with FMA, not x86

    def domain(self, f, dom):
        return self.sets.get((f, dom), '') if dom == 'typical' else 'All (log-uniform)'

    def rows(self, first, f, cell):
        """The rows of one program, one for each domain it has timings on: cell(domain, mode) or None."""
        out = []
        for dom in DOMAINS:
            cells = [cell(dom, m) for m in MODES]
            if any(cells):
                out.append(join_row([f' {first} ' if not out else ' ', f' {self.domain(f, dom)} '] +
                                    [f' {c or "—"} ' for c in cells]))
        return out

    def lib_rows(self, f):
        return [r for lib in LIBS if (lib, f) in self.lib_name
                for r in self.rows(f'{LIB_NAMES[lib]} `{self.lib_name[lib, f]}`', f,
                                   lambda dom, m: pair(self.libs.get((lib, f, dom, m))))]

    def program_rows(self, p):
        def cell(dom, m):
            fma, nf = (pair(self.mathri.get((p, b, dom, m))) for b in (True, False))
            return f'{fma or "—"}<br>({nf or "—"})' if fma or nf else None
        return self.rows(f'`{p}`', self.function.get(p), cell)

    def best(self, f):
        """The least latency and throughput of the libraries on the typical domain in RN, marked, or None."""
        vals = {lib: self.libs[lib, f, 'typical', 'RN'] for lib in LIB_MARKS if (lib, f, 'typical', 'RN') in self.libs}
        if not vals:
            return None
        parts = []
        for k in (0, 1):
            low = num(min(v[k] for v in vals.values()))
            parts.append(low + ''.join(LIB_MARKS[lib] for lib in vals if num(vals[lib][k]) == low))
        return ' / '.join(parts)

    def public(self, f, acc):
        """The cell of a public name, scalar and with FMA, on the typical domain in RN."""
        return pair(self.mathri.get((self.runs.get((f, acc, 1)), True, 'typical', 'RN')))


class Log:
    def __init__(self):
        self.msgs = []

    def __call__(self, msg):
        self.msgs.append(msg)
        print(msg, file=sys.stderr)


def doc_tables(lines, d, path, log):
    out, i = [], 0
    while i < len(lines):
        out.append(lines[i])
        i += 1
        if out[-1].strip() != DOC_HEADER:
            continue
        # the separator, then the rows
        out.append(lines[i])
        i += 1
        seen = set()
        while i < len(lines) and lines[i].startswith('|'):
            row = lines[i]
            i += 1
            first = split_row(row)[0].strip()
            if not first or LIB_ROW.fullmatch(first):
                continue  # written again with the program's
            m = re.fullmatch(r'`(mathri_[a-z0-9_]+)`', first)
            if not m:
                log(f'{path}: row {first!r} is not a program; kept')
                out.append(row)
                continue
            new = d.program_rows(m[1])
            if not new:
                log(f'{path}: no timing of {m[1]}; row removed')
                continue
            f = d.function[m[1]]
            if f not in seen:
                seen.add(f)
                out.extend(d.lib_rows(f))
            out.extend(new)
    return out


def function_table(lines, d, path, log):
    """The table of functions of README.md or docs/special.md."""
    out, i = [], 0
    while i < len(lines):
        out.append(lines[i])
        i += 1
        if not re.match(r'\| Function (\| )+Best libm \|', out[-1]):
            continue
        head = [c.strip() for c in split_row(out[-1])]
        out.append(lines[i])
        i += 1
        while i < len(lines) and lines[i].startswith('|'):
            cells = split_row(lines[i])
            i += 1
            f = re.search(r'`([a-z0-9_]+)`', cells[0])[1]
            cells[head.index('Best libm')] = f' {d.best(f) or "—"} '
            for h in head:
                m = re.fullmatch(r'`_(cr|in|p0|pN)`(?: from)?', h)
                if not m:
                    continue
                k, acc, tag = head.index(h), m[1], ''
                if acc == 'pN':
                    acc = min((a for g, a, n in d.runs if g == f and n == 1 and re.fullmatch(r'p\d+', a)), key=natural)
                    tag = f'`_{acc}`: '
                v = d.public(f, acc)
                if v is not None:
                    cells[k] = f' {tag}{v} '
                elif cells[k].strip() not in ('', '—'):
                    log(f'{path}: no timing of mathri_{f}_{acc}; cell {cells[k].strip()!r} kept')
            out.append(join_row(cells))
    return out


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
    d, log, changed = Data(a.root), Log(), []
    for rel in ['README.md'] + sorted('docs/' + f for f in os.listdir(os.path.join(a.root, 'docs')) if f.endswith('.md')):
        path = os.path.join(a.root, rel)
        with open(path, encoding='utf-8') as f:
            text = f.read()
        lines = text.split('\n')
        if rel == 'docs/complex.md':
            lines = complex_table.rewrite(lines, d)
        lines = function_table(lines, d, rel, log)
        new = '\n'.join(doc_tables(lines, d, rel, log))
        if new != text:
            changed.append(rel)
            if not a.check:
                with open(path, 'w', encoding='utf-8') as f:
                    f.write(new)
    print(f'{"would change" if a.check else "changed"}: {" ".join(changed) or "nothing"}')
    sys.exit(1 if a.check and changed else 0)


if __name__ == '__main__':
    main()
