#!/usr/bin/env python3
"""The tables of the binary32 `atan` and `atanpi` by one polynomial for each cell (docs/atanf.md,
"Rows"; `Mathri.Atan.F32.CR.Row`): 112 rows of 8 binary64 coefficients.

    .venv/bin/python tools/gen/atrig/gen_atanf_row.py [--check]     (needs mpmath)

writes `Data.lean` (the rows) and `Rows0.lean` … `Rows3.lean`, `Rows.lean` (their checks) in
`Mathri/Atan/F32/CR/Row/` and `Mathri/Atanpi/F32/CR/Row/`.

Row `i` covers `2^e·(1 + j/16) ≤ a < 2^e·(1 + (j+1)/16)`, `e = -5 + i/16`, `j = i mod 16`; with `c`
its centre, the row holds the interpolant of `κ·arctan(c + r)` at 8 Chebyshev nodes as a polynomial
in `r`, rounded to binary64. Then every input that the axiom lists (`atanfCellNear`,
`atanpifCellNear`) is evaluated with exact arithmetic; where the result leaves its cell, the row's
`t0` moves by the fewest units in its last place that bring every listed input of the row into its
cell. `TUNED` then replaces the rows where a listed input leaves its cell in a directed mode, whose errors
are twice as large: a random search over the coefficients, which keeps the row's error below what its check
allows (the sum of the magnitudes in the Chebyshev basis), for the inputs in their cells in every mode.
`exact_quarter` makes `atanpi(1) = 1/4` exact. Nothing here is trusted: the kernel checks the rows and the
listed inputs, in every rounding mode.
"""
import os
import re
import struct
import sys
from fractions import Fraction as F

import mpmath as mp

import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
from leanmod import as_module  # noqa: E402

ROOT = os.path.abspath(os.path.join(__file__, '../../../..'))
mp.mp.prec = 300

# (family, row): its words
TUNED = {
    ('Atan', 17): [0x3fb1790a88aca932, 0x3fefd9e5951a6250, 0xbfb1566beaf1d93a, 0xbfd4bdfb9868d15e,
        0x3fb118b22f03f9f3, 0x3fcc2186d4cddb68, 0xbfb0bfd99b9ad603, 0xc0b362ba1973af5e],
    ('Atan', 73): [0x3fe587d81f732fba, 0x3fe3925e1cd28cef, 0xbfd313ee1af2c8d5, 0x3fb1ab59c7bca04a,
        0x3fa4d693b8b8d1b6, 0xbfad37d44a9ec04c, 0x3f9e77c1be651190, 0x3f12ad77dfee9140],
    ('Atan', 93): [0x3ff12e65fa32aaed, 0x3fcd1843bc7db174, 0xbfb862fc2461a272, 0x3fa26fa42eb93687,
        0xbf882f870fa41595, 0x3f68a3e9e66f9778, 0xbf34609474fa83e3, 0xbf315c2b9fec2ccd],
    ('Atan', 95): [0x3ff19cf51b0603dd, 0x3fca404b78d8fc09, 0xbfb532d7e3a97144, 0x3f9f4aec123ec6dd,
        0xbf8483b1b5315327, 0x3f6634cb6724881e, 0xbf3dc6ebc3c73e11, 0xbf15a5f096ebabed],
    ('Atan', 102): [0x3ff3aab98641f26a, 0x3fbcbb33bd1c2af9, 0xbfa2235aafba09bd, 0x3f85efa9eaf4767a,
        0xbf69427ef3a93425, 0x3f4b64f50f8a1643, 0xbf2b6a71600b68e6, 0x3f082ff8ac4841ac],
    ('Atanpi', 77): [0x3fce583bf439e86a, 0x3fc6067d22bd71e5, 0xbfb5f3e2857fbcf2, 0x3f9a98b7b9e62de8,
        0x3f6ed2c59068354a, 0xbf8765c3ab3df83d, 0x3f80a7c86e3f08c5, 0xbf64c6005ac0f4e7],
    ('Atanpi', 84): [0x3fd27fbd80a6f9a9, 0x3fbed902d37b8dee, 0xbfadec89e302ba45, 0x3f9722399be37042,
        0xbf7602d23aff8201, 0xbf4f7db56c1a3355, 0x3f617c24af86af7b, 0xbf58ce33c2e588b0],
}


def word(d):
    return struct.unpack('<Q', struct.pack('<d', d))[0]


def flt(w):
    return struct.unpack('<d', struct.pack('<Q', w))[0]


def rn(q):
    """The binary64 nearest to the rational q (Python divides integers correctly rounded)."""
    return F(q.numerator / q.denominator)


def fma(a, b, c):
    return rn(a * b + c)


def interp(f, h, n):
    xs = [h * mp.cos(mp.pi * (2 * k + 1) / (2 * n)) for k in range(n)]
    d = [f(x) for x in xs]
    for j in range(1, n):
        for i in range(n - 1, j - 1, -1):
            d[i] = (d[i] - d[i - 1]) / (xs[i] - xs[i - j])
    p = [d[n - 1]]
    for i in range(n - 2, -1, -1):
        q = [mp.mpf(0)] + p
        for k, c in enumerate(p):
            q[k] -= xs[i] * c
        q[0] += d[i]
        p = q
    return p


def rows(kappa):
    R = []
    for i in range(112):
        e, j = -5 + i // 16, i % 16
        c = mp.ldexp(1 + mp.mpf(2 * j + 1) / 32, e)
        R.append([float(t) for t in interp(lambda r: kappa * mp.atan(c + r), mp.ldexp(1, e - 5), 8)])
    return R


def exact_quarter(t):
    """The row of `atanpi` that begins at `1`, `r = -1/32` there: with `t_k` a multiple of `2^(5k - 54)`, every
    operation of the kernel at `r` is exact, and `t0` makes the sum `1/4`, in every rounding mode."""
    t = [F(x) for x in t]
    for k in range(1, 8):
        u = F(2)**(5 * k - 54)
        t[k] = round(t[k] / u) * u
    t[0] = F(1, 4) - sum(t[k] * F(-1, 32)**k for k in range(1, 8))
    assert all(F(float(x)) == x for x in t)
    return [float(x) for x in t]


def g25(n):
    if n < 2**24:
        return F(n) / 2**150
    s = n // 2**24 - 151
    return (2**24 + n % 2**24) * F(2)**s


def kernel(t, aw):
    """The program's y at the word aw, exactly."""
    t = [F(x) for x in t]
    e = (aw >> 23) - 127
    a = F(2**23 + aw % 2**23) * F(2)**(e - 23)
    c = F(2)**e * (1 + F(2 * ((aw >> 19) % 16) + 1, 32))
    r = a - c
    r2 = rn(r * r)
    r4 = rn(r2 * r2)
    h = fma(r2, fma(r, t[7], t[6]), fma(r, t[5], t[4]))
    l = fma(r2, fma(r, t[3], t[2]), fma(r, t[1], t[0]))
    return fma(r4, h, l)


def near(path, name):
    s = open(os.path.join(ROOT, path)).read()
    m = re.search(rf'^-- BEGIN {name}$(.*?)^-- END {name}$', s, re.S | re.M)
    return [(int(a, 16), int(b)) for a, b in re.findall(r'\((0x[0-9a-f]+), (\d+)\)', m.group(1))]


def adjust(R, near):
    by = {}
    for w, n in near:
        if 0x3d000000 <= w < 0x40800000:
            by.setdefault((w >> 19) - 1952, []).append((w, n))
    moved = []
    for i, l in sorted(by.items()):
        def good(t):
            return all(g25(n) < kernel(t, w) < g25(n + 1) for w, n in l)
        w0 = word(R[i][0])
        for s in sorted(range(-4, 5), key=abs):
            t = [flt(w0 + s)] + R[i][1:]
            if good(t):
                break
        else:
            sys.exit(f'row {i}: no t0 for {[hex(w) for w, _ in l]}')
        if s:
            moved.append((i, s, [hex(w) for w, _ in l]))
            R[i] = t
    return moved


def table(R):
    ws = [word(x) for r in R for x in r]
    ws += [0] * (1024 - len(ws))
    lines = []
    for k in range(0, 1024, 4):
        lines.append('  ' + ', '.join(f'0x{w:016x}#64' if w else '0#64' for w in ws[k:k + 4]))
    return ',\n'.join(lines)


def put(path, text):
    out = os.path.join(ROOT, path)
    if '--check' in sys.argv:
        assert open(out).read() == text, path
    else:
        os.makedirs(os.path.dirname(out), exist_ok=True)
        open(out, 'w').write(text)


def emit(path, ns, doc, R, more):
    text = f'''/-
Generated by `tools/gen/atrig/gen_atanf_row.py`; do not edit.

{doc}
-/
import Mathlib.Data.Int.Notation

namespace {ns}

/-- The rows, 8 words each: `t_0, …, t_7`; those past the 112th are never read. -/
def T : List (BitVec 64) := [
{table(R)}]
{more}
end {ns}
'''
    put(path, as_module(text))


def checks(fam, M, k0, ek, doc, tmd, near):
    """The modules of the kernel's checks: Rows0 … Rows3, 28 rows each, and Rows."""
    d = f'Mathri/{fam}/F32/CR/Row/'
    out = {}
    for p in range(4):
        th = "\n".join(f'''set_option maxRecDepth 100000 in
theorem rows{p}{'ab'[h]} : ∀ i < 14, rowOK {M} {k0} {ek} T ({28*p+14*h} + i) = true := by decide +kernel
''' for h in range(2))
        out[d + f'Rows{p}.lean'] = f'''/-
Generated by `tools/gen/atrig/gen_atanf_row.py`; do not edit.

The rows {28*p} to {28*p+27} of `{doc}` (`Mathri.{fam}.F32.CR.Row.Data`), checked by the kernel: within
`2^-{M}` relatively in every rounding mode.
-/
module

public import Mathri.{fam}.F32.CR.Row.Data
public import Mathri.Atan.F32.CR.Row.Check

@[expose] public section

namespace Mathri.{fam}.F32.CR.Row

open Mathri.Atan.Row Data

{th}
end Mathri.{fam}.F32.CR.Row
'''
    cases = "\n".join(f"  · exact rows{a//2}{'ab'[a%2]} b h'" for a in range(8))
    imps = "\n".join(f'import Mathri.{fam}.F32.CR.Row.Rows{p}' for p in range(4))
    out[d + 'Rows.lean'] = f'''/-
Generated by `tools/gen/atrig/gen_atanf_row.py`; do not edit.

The checks of the rows of `{doc}` (`Mathri.{fam}.F32.CR.Row.Data`) by the kernel, in every rounding
mode: every row is within `2^-{M}` relatively (`rows`), and at the axiom's listed inputs the kernel's
value lies in the listed cell (`near`).
-/
module

public import Mathri.{fam}.F32.CR.Row.Data
public import Mathri.Atan.F32.CR.Row.Spec
public import {tmd}
{imps}
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Mathri.{fam}.F32.CR.Row

open Mathri.Atan.Row Data

/-- Every row passes. -/
theorem rows : ∀ i < 112, rowOK {M} {k0} {ek} T i = true := by
  intro i hi
  have e : i = 14 * (i / 14) + i % 14 := by omega
  have h : i / 14 < 8 := by omega
  have h' : i % 14 < 14 := Nat.mod_lt _ (by norm_num)
  generalize i / 14 = a at e h
  generalize i % 14 = b at e h'
  subst e
  interval_cases a
{cases}

set_option maxRecDepth 100000 in
theorem near : nearOK T Mathri.TMD.{near} = true := by decide +kernel

end Mathri.{fam}.F32.CR.Row
'''
    for path, text in out.items():
        put(path, text)


def main():
    k0 = int(mp.floor(2**256 / mp.pi))
    for fam, kappa, what, tmd, name, M, k, ek in (
            ('Atan', mp.mpf(1), 'arctan', 'Mathri/Atan/F32/CR/CellPoly/TMD.lean', 'atanfCellNear', 50,
             '(2 ^ 256)', '0'),
            ('Atanpi', 1 / mp.pi, 'arctan(·)/π', 'Mathri/Atanpi/F32/CR/TMD.lean', 'atanpifCellNear', 49,
             'k0', '(2 ^ 130)')):
        R = rows(kappa)
        for m in adjust(R, near(tmd, name)):
            print(fam, 'row %d: t0 moved by %d ulp for %s' % m)
        for (g, i), ws in TUNED.items():
            if g == fam:
                R[i] = [flt(w) for w in ws]
        if fam == 'Atanpi':
            R[80] = exact_quarter(R[80])
        emit(f'Mathri/{fam}/F32/CR/Row/Data.lean', f'Mathri.{fam}.F32.CR.Row.Data',
             f'The coefficient rows of `{what}` (`Mathri.Atan.Row.ker`).', R,
             f'\n/-- `2^256/π`, rounded down. -/\ndef k0 : ℤ := {k0}\n' if fam == 'Atanpi' else '')
        checks(fam, M, k, ek, what, tmd[:-5].replace('/', '.'), name)


main()
