#!/usr/bin/env python3
"""Audit CORE-MATH's log of its search for powf's hard cases (src/binary32/pow/powf.wc): the y
ranges its runs cover (the `-ymin`/`-ymax` of each `worst` command line), their union and gaps,
and the deepest case listed (`x,y # k`: k identical bits after the round bit). For each gap between
the ranges it also counts the cases listed in it: a run whose command line is missing still leaves
its cases and statistics.

Usage: tools/tmd/powf_wc.py PATH/TO/powf.wc"""
import re
import sys
from fractions import Fraction


def hexfrac(s):
    """A C hex float, exactly."""
    neg = s.startswith('-')
    m = re.fullmatch(r'-?0x([0-9a-f]+)(?:\.([0-9a-f]*))?p([+-]?\d+)', s)
    whole, frac, e = m.group(1), m.group(2) or '', int(m.group(3))
    v = Fraction(int(whole + frac, 16), 16 ** len(frac)) * Fraction(2) ** e
    return -v if neg else v


def main(path):
    ranges, deepest, n, ys = [], {}, 0, []
    for line in open(path, encoding='utf-8'):
        if line.startswith('#') and '-ymin' in line:
            w = line.split()
            lo, hi = hexfrac(w[w.index('-ymin') + 1]), hexfrac(w[w.index('-ymax') + 1])
            ranges.append((min(lo, hi), max(lo, hi)))
        m = re.match(r'(-?0x[0-9a-f.p+-]+),(-?0x[0-9a-f.p+-]+) # (\d+)$', line.strip())
        if m:
            n += 1
            k = int(m.group(3))
            deepest.setdefault(k, []).append((m.group(1), m.group(2)))
            ys.append(hexfrac(m.group(2)))
    ranges.sort()
    union = []
    for lo, hi in ranges:
        if union and lo <= union[-1][1]:
            union[-1][1] = max(union[-1][1], hi)
        else:
            union.append([lo, hi])
    print(f'{len(ranges)} runs; union of their y ranges ([ymin, ymax) each):')
    for lo, hi in union:
        print(f'  [{float(lo).hex()}, {float(hi).hex()})')
    for (_, a), (b, _) in zip(union, union[1:]):
        inside = sorted(y for y in ys if a <= y < b)
        print(f'gap [{float(a).hex()}, {float(b).hex()}): {len(inside)} cases listed in it' +
              (f', y from {float(inside[0]).hex()} to {float(inside[-1]).hex()}' if inside else ''))
    kmax = max(deepest)
    print(f'{n} cases listed, k from {min(deepest)} to {kmax}; deepest: {deepest[kmax]}')


main(sys.argv[1])
