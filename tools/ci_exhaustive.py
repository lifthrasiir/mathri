#!/usr/bin/env python3
"""The steps of .github/workflows/exhaustive.yml, which runs tools/check_c.py family by family.

Usage: tools/ci_exhaustive.py plan      print `configs=` and `jobs=`, the JSON lists of the
                                        workflow's builds and tests, from ARCH, FMA and ONLY
       tools/ci_exhaustive.py objects   compile c/ as tools/check_c.py does (LEAN=0; NOFMA and CC
                                        as there) and check what does not depend on the function:
                                        the tests of one build share the objects

ARCH is x86-64, arm64 or both; FMA is with, without or both; ONLY is a regular expression that the
names of the functions match from the start (`mathri_sinf_`), empty for all.
"""
import json
import os
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / 'tools'))

# The runner and the compiler. GCC on arm64 calls memcpy for the pairs of vectors of the `_in`
# functions and needs frames past a page, which check_c refuses.
RUNNERS = {'x86-64': ('ubuntu-24.04', 'gcc'), 'arm64': ('ubuntu-24.04-arm', 'clang')}


def rows(name):
    """The rows (function, …, accuracy, FMA) of a manifest of c/."""
    return [line.split() for line in (ROOT / 'c' / name).read_text(encoding='utf-8').splitlines()
            if line.strip()]


def plan():
    arch, fma, only = (os.environ.get(v) or d for v, d in
                       (('ARCH', 'both'), ('FMA', 'both'), ('ONLY', '')))
    archs = [a for a in RUNNERS if arch in (a, 'both')]
    nofmas = [n for n, v in (('0', 'with'), ('1', 'without')) if fma in (v, 'both')]
    if not archs or not nofmas:
        sys.exit(f'ARCH={arch} FMA={fma}: unknown')
    one = rows('manifest.txt')
    two = [r for f in ('manifest2.txt', 'manifestn.txt') for r in rows(f) if r[1] == '32']
    # The FMA build of x86-64 is for a fixed target, not -march=native: the runners' CPUs differ,
    # and the results that passed are remembered by the compiler's flags.
    configs = [{'arch': a, 'runner': RUNNERS[a][0], 'nofma': n,
                'cc': RUNNERS[a][1] + (' -march=x86-64-v3' if a == 'x86-64' and n == '0' else '')}
               for a in archs for n in nofmas]
    jobs = []
    for c in configs:
        other = 'fma' if c['nofma'] == '1' else 'nofma'  # what this build does not have
        for table, rs in ((True, one), (False, two)):
            names = [r[0] for r in rs if r[3] != other and re.match(only, r[0])]
            for f in dict.fromkeys(n.split('_')[1] for n in names):
                jobs.append({**c, 'family': f, 'table': table, 'only': f'(?={only})mathri_{f}_'})
    if not jobs:
        sys.exit(f'ONLY={only}: no binary32 function matches')
    if len(jobs) > 256:  # GitHub's limit on a matrix
        sys.exit(f'{len(jobs)} jobs, more than 256')
    print(f'configs={json.dumps(configs)}')
    print(f'jobs={json.dumps(jobs)}')


def objects():
    from check_c import LAYERS
    from checklib import Check
    sys.argv = sys.argv[:1]  # Check reads the output directory from it
    c = Check('build/c')
    c.objects(*LAYERS, ('mathri_norm', '-DMATHRI_RM_GUARD=0'))
    c.check_object()
    c.check_exports()
    c.check_default_link()


if __name__ == '__main__':
    steps = {'plan': plan, 'objects': objects}
    if len(sys.argv) != 2 or sys.argv[1] not in steps:
        sys.exit(__doc__)
    steps[sys.argv[1]]()
