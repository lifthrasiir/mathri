#!/usr/bin/env python3
"""Print the tables of the C prototypes `log32_log.h`: the kernel `LK` (`tools/log32_lk.py`) and the
cells of `asinhf` and `acoshf` (`tools/log32_cells.py`), in rows of 8 and 4.

    python3 tests/proto/gen_log32.py > build/proto/log32_tab.h
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'tools'))
from log32_cells import acosh_rows, asinh_rows  # noqa: E402
from log32_lk import BASES, kernel, hexf  # noqa: E402

BASES['h'] = BASES['e'] / 2  # atanhf: log(v)/2

for b in ('e', '2', '10', 'h'):
    k = kernel(b)
    print(f'#define LK{b}_LAM {hexf(k["lam"])}\n#define LK{b}_K {hexf(k["K"])}')
    print(f'#define LK{b}_Q0 {hexf(k["q0"])}\n#define LK{b}_Q1 {hexf(k["q1"])}')
    print(f'static const double LK{b}_T[512] = {{')
    for p, l in zip(k['P'], k['L']):
        print(f'  {hexf(p)}, {hexf(l)},')
    print('};')

for name, rows, n, size in (('ASINH', asinh_rows(), 8, 1024), ('ACOSH', acosh_rows(), 4, 1024)):
    print(f'static const double {name}_T[{size}] = {{')
    for r in rows:
        print('  ' + ', '.join(hexf(c) for c in r + [0] * (n - len(r))) + ',')
    print('};')
