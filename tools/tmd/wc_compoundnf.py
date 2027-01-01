#!/usr/bin/env python3
"""Audit of the worst-case list behind `Mathri.TMD.compoundnf_tmd`.

Reads `compoundnf.wc` (lines `x n  # m`, from release compoundnf-wc-68 of
lifthrasiir/mathri-tmd) on stdin and prints the number of cases, the family `x = 0x1p+k`,
`n = -1`, and the deepest case outside it, with the relative distance that `m` implies
(`2^-(m+25)` for a result in a normal binade; `2^-k` exactly for the family).

    gh release download compoundnf-wc-68 -R lifthrasiir/mathri-tmd -p compoundnf.wc.xz -O - \
      | xzcat | python3 tools/tmd/wc_compoundnf.py
"""
import re
import sys

fam = re.compile(r'^0x1p\+(\d+)$')
total = fam_n = 0
fam_m = rest_m = 0.0
fam_k = 0
rest = ''
for line in sys.stdin:
    if not line.strip() or line.startswith('#'):
        continue
    body, _, m = line.rpartition('#')
    xs, ns = body.split()
    m = float(m)
    total += 1
    f = fam.match(xs)
    if f and ns == '-1':
        fam_n += 1
        if m > fam_m:
            fam_m, fam_k = m, int(f.group(1))
    elif m > rest_m:
        rest_m, rest = m, line.strip()
print(f'cases {total}')
print(f'family x = 0x1p+k, n = -1: {fam_n} lines, max m = {fam_m} (k = {fam_k}), relative 2^-{fam_k}')
print(f'others: max m = {rest_m} ({rest}), relative distance >= 2^-{rest_m + 25:.1f}')
print('unlisted (m < 68): distance >= 2^-68 ulp >= 2^-93 relative')
