#!/usr/bin/env python3
"""Print the tables of the C prototypes `log32_log.h` (the kernel `LK`, `tools/log32_lk.py`).

    python3 tests/proto/gen_log32.py > build/proto/log32_tab.h
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'tools'))
from log32_lk import kernel, hexf  # noqa: E402

for b in ('e', '2', '10'):
    k = kernel(b)
    print(f'#define LK{b}_LAM {hexf(k["lam"])}\n#define LK{b}_K {hexf(k["K"])}')
    print(f'#define LK{b}_Q0 {hexf(k["q0"])}\n#define LK{b}_Q1 {hexf(k["q1"])}')
    print(f'static const double LK{b}_T[512] = {{')
    for p, l in zip(k['P'], k['L']):
        print(f'  {hexf(p)}, {hexf(l)},')
    print('};')
