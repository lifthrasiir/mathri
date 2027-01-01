#!/usr/bin/env python3
"""Compare two benches of tools/bench/bench_table.py.

    tools/bench/bench_compare.py BASE/merged.tsv NEW/merged.tsv [--filter SUBSTR] [--all]

For every cell (program, config and domain) in both, the latency and the throughput in core cycles, and
their ratios new/base. Lists the cells that got faster by more than 10% in either, and those that
got slower by more than 10% in either (with --all, every cell); then counts them.
"""
import argparse


def load(path, filt):
    d = {}
    for line in open(path):
        lib, _, n, c, dom, lat, thr = line.rstrip('\n').split('\t')
        n = n if lib == 'mathri' else f'{lib} {n}'
        if filt and filt not in n:
            continue
        d[(n, c, dom)] = (float(lat), float(thr))
    return d


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('base')
    ap.add_argument('new')
    ap.add_argument('--filter', default='')
    ap.add_argument('--all', action='store_true')
    a = ap.parse_args()
    b, n = load(a.base, a.filter), load(a.new, a.filter)
    keys = [k for k in n if k in b]
    better, worse = [], []
    for k in keys:
        (bl, bt), (nl, nt) = b[k], n[k]
        rl, rt = nl / bl, nt / bt
        row = f"{k[0]:34s} {k[1]:9s} {k[2]:11s} {bl:7.1f}/{bt:6.1f} -> {nl:7.1f}/{nt:6.1f}  ({rl:5.2f} / {rt:5.2f})"
        if rl > 1.1 or rt > 1.1:
            worse.append(row)
        elif rl < 0.9 or rt < 0.9:
            better.append(row)
        elif a.all:
            print(row)
    print('# faster by more than 10% (latency or throughput), no cell slower by more than 10%:')
    print('\n'.join(better))
    print('# slower by more than 10% (latency or throughput):')
    print('\n'.join(worse))
    print(f'# {len(keys)} cells: {len(better)} faster, {len(worse)} slower, '
          f'{len(set(n) - set(b))} new, {len(set(b) - set(n))} gone')


if __name__ == '__main__':
    main()
