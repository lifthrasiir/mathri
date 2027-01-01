#!/usr/bin/env python3
"""Write site/speed/data.js, the data of the speed page, and the graphs beside it from docs/timings/*.tsv.

    tools/bench/site_speed.py [-o FILE]

The graphs, inserts/<function>.<arch>.svg in the directory of FILE, are those of tools/bench/speed_svg.py. Neither they nor
the data are committed: .github/workflows/pages.yml makes them before it publishes site/. The data is a script,
not JSON, so that site/speed/index.html also opens from the disk. It holds

    SPEED = {cpus: [{arch, name, errors, functions: [{name, group, bits, sets, norm, programs, libs}]}]}

a CPU for every machine of the timings, in the order of CPUS, and with every list "by case" in the order of CASES, each domain in the four modes:

* errors: null, or the name of the CPU whose measured errors of the libraries stand in for those of this one, on
  which none were measured (the sources are the same, but for the version of glibc);
* group: `real`, `special` or `complex`; sets: the inputs of the two domains;
* programs: {name, suffix, acc, lanes, fma, names, lat, thr}: those that a public name runs in that build, not the
  work versions; acc is N of _pN, or `cr` or `in`; names, the accuracies of these names; lat and thr by case;
* libs: {lib, name, lat, thr, ulp, wrong, claim}: ulp is the largest error measured (of both parts of a
  complex result), wrong the number of results of the wrong kind, both by case; claim, by mode, is [kind, ulp].
"""
import argparse
import os
import json
import re
import sys

import doc_tables as t
import speed_svg

CASES = [(d, m) for d in t.DOMAINS for m in t.MODES]
CPUS = {'apple-m4': 'Apple M4', 'ryzen-9700x': 'AMD Ryzen 7 9700X'}  # the names of the machines
GROUPS = (('mathri', 'real'), ('mathri-special', 'special'), ('mathri-complex', 'complex'))
COLUMNS = {
    'claims': 'library arch function name mode part ulp kind source'.split(),
    'accuracy': 'arch library function name domain mode part inputs max_ulp misrounded wrong at'.split(),
}
t.HEADERS |= {k: tuple(v) for k, v in COLUMNS.items()}


def number(s):
    return None if s == '-' else float(s)


def build(root, arch):
    """An entry of `cpus`."""
    fs = {}
    sets = {(f, d): s for f, d, s in t.read(root, 'domains')}
    names, top = {}, {}
    for a, fma, f, accs, lanes, p in t.read(root, 'names'):
        if a == arch:
            names[p, fma, lanes] = accs
            top[f] = max([top.get(f, 0), *map(int, re.findall(r'\d+', accs))])
    programs = {}
    for table, group in GROUPS:
        for a, f, p, lanes, fma, d, m, lat, thr in t.read(root, table):
            if a != arch or (p, fma, lanes) not in names:
                continue
            if f not in fs:
                # the ladder of _pN ends at 22 in binary32 and at 51 in binary64
                fs[f] = {'name': f, 'group': group, 'bits': {22: 32, 51: 64}[top[f]],
                         'sets': [sets.get((f, x), '') for x in t.DOMAINS], 'programs': [], 'libs': []}
            r = programs.get((p, lanes, fma))
            if r is None:
                suffix = p.removeprefix(f'mathri_{f}_')
                acc = re.match(r'cr|in|p[en]?(\d+)', suffix)
                r = {'name': p, 'suffix': suffix, 'acc': int(acc[1]) if acc[1] else acc[0], 'lanes': int(lanes),
                     'fma': int(fma == 'yes'), 'names': names[p, fma, lanes], 'lat': [None] * len(CASES), 'thr': [None] * len(CASES)}
                if re.match(r'pn', suffix):
                    fs[f]['norm'] = 1
                programs[p, lanes, fma] = r
                fs[f]['programs'].append(r)
            i = CASES.index((d, m))
            r['lat'][i], r['thr'][i] = float(lat), float(thr)
    libs = {}
    for a, lib, f, name, d, m, lat, thr in t.read(root, 'libm'):
        if a != arch or f not in fs:  # no program of Mathri to compare it with
            continue
        r = libs.get((lib, f))
        if r is None:
            r = libs[lib, f] = {'lib': lib, 'name': name, **{k: [None] * len(CASES) for k in ('lat', 'thr', 'ulp')},
                                'wrong': [0] * len(CASES), 'claim': [None] * len(t.MODES)}
            if lib == 'core-math':  # all of it is correctly rounded: docs/timings.md
                r['claim'] = [['cr', None]] * len(t.MODES)
            fs[f]['libs'].append(r)
        i = CASES.index((d, m))
        r['lat'][i], r['thr'][i] = float(lat), float(thr)
    accuracy = t.read(root, 'accuracy')
    source_arch = arch if any(r[0] == arch for r in accuracy) else t.ARCH
    for a, lib, f, name, d, m, part, inputs, ulp, mis, wrong, at in accuracy:
        if a != source_arch or (lib, f) not in libs:
            continue
        r, i, e = libs[lib, f], CASES.index((d, m)), number(ulp)
        if e is not None:
            r['ulp'][i] = max(e, r['ulp'][i] or 0)
        r['wrong'][i] = max(r['wrong'][i], int(wrong))
    for lib, a, f, name, m, part, ulp, kind, source in t.read(root, 'claims'):
        u = number(ulp)
        if (lib, f) not in libs or kind == 'none' or not u and kind != 'cr':
            continue  # a tested error of 0 is a function without an entry
        c, i = libs[lib, f]['claim'], t.MODES.index(m)
        if c[i] is None or u > (c[i][1] or 0):
            c[i] = [kind, u]
    return {'arch': arch, 'name': CPUS[arch], 'errors': None if source_arch == arch else CPUS[source_arch],
            'functions': [fs[f] for f in sorted(fs, key=t.natural)]}


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('-o', default=os.path.join(t.ROOT, 'site', 'speed', 'data.js'))
    a = ap.parse_args()
    archs = {r[0] for table, _ in GROUPS for r in t.read(t.ROOT, table)}
    if unknown := archs - CPUS.keys():
        sys.exit(f'no name for {", ".join(sorted(unknown))}: add it to CPUS')
    data = {'cpus': [build(t.ROOT, arch) for arch in CPUS if arch in archs]}
    with open(a.o, 'w', encoding='utf-8') as f:
        f.write('// Generated by tools/bench/site_speed.py. Do not edit.\nconst SPEED = ')
        json.dump(data, f, separators=(',', ':'), ensure_ascii=False)
        f.write(';\n')
    counts = ', '.join(f'{len(c["functions"])} functions on the {c["name"]}' for c in data['cpus'])
    print(f'{a.o}: {counts}, {os.path.getsize(a.o) / 1e6:.1f} MB')
    inserts = os.path.join(os.path.dirname(os.path.abspath(a.o)), 'inserts')
    print(f'{inserts}: {speed_svg.write_all(data["cpus"], inserts)} graphs')


if __name__ == '__main__':
    main()
