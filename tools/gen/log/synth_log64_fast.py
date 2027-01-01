#!/usr/bin/env python3
"""The tables and coefficients of the fast paths of the binary64 `_cr` logarithms (`log`, `log2`,
`log10`) and of the functions on `log`'s kernel (`log1p`, `asinh`, `acosh`, `atanh`).

For each base `b` (`e`, `2`, `10`), on the 128 intervals `[zlo, zhi)` of the binary64 `log2`
(`OFF + j·2^45`):

* `R[j]`, a multiple of `2^-7` for an interval below `1` and of `2^-8` for one above: the multiple
  that minimises `max |z·R - 1|`; `R = 1` for the interval that contains `1` (`j = 76`). `z` is a
  multiple of `2^-53` below `1` and of `2^-52` above, so `z·R - 1` is a multiple of `2^-60`, below
  `2^-7`: a binary64;
* `Lh[j]`, the multiple of `2^-42` nearest to `-log_b R[j]`, less `1024·CH`, and `Ll[j]`, the
  binary64 value nearest to the rest, less `1024·CL`: the biased exponent `kk = k + 1024` then
  multiplies `CH` and `CL` with no subtraction. In the row of `R = 1` they are `-1024·CH` and
  `-1024·CL` exactly, and both sums vanish for `k = 0`;
* `CH + CL` ≈ `log_b 2`, `CH` a multiple of `2^-42`; `1 + 0` in base `2`;
* `C0h + C0l` ≈ `1/log b` (`1 + 0` in base `e`);
* `P0 … P5`: the least-squares fit to `(log(1 + v) - v)/(v²·log b)` at the Chebyshev nodes of the
  range of `v`, rounded one by one with a refit of the rest;
* `cE`, the constant of the rounding test: what the budget of `Mathri.Log.LFPoly` asks for, rounded
  up to a multiple of `1/8` (`κ`: the part of the error in `v²` that a double-double argument adds).

Base `e²` (`ee`) is for `atanh`, `log(X + T)/2`: its coefficients are half those of base `e`, and the
kernel takes them scaled (`Mathri.Asinh.F64.CR.AtanhHalfEnd`).

Without arguments, writes `Mathri/{Log,Log2,Log10}/F64/CR/FastData.lean` and
`Mathri/Log/F64/CR/FastDDData.lean` (`log`'s data with the tests' constants for a double-double
argument: `D1` for `log1p`, `D3` for `asinh`, `acosh` and `atanh`) and
`Mathri/Asinh/F64/CR/AtanhHalfData.lean`, whose checks Lean's kernel
and `interval` do again; with `c OUT.h`, the tables of `tests/proto/log64_fast.c`; with `var OUT.h`, those of
the variants of `tests/proto/log64_var.h`.

    .venv/bin/python tools/gen/log/synth_log64_fast.py [c OUT.h | var OUT.h]
"""
import os
import struct
import sys
from fractions import Fraction as F

import mpmath as mp
import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
from leanmod import as_module

ROOT = os.path.abspath(os.path.join(__file__, '../../../..'))
mp.mp.dps = 80
OFF = 0x3fe66aaaaaaaaaab
STEP = 1 << 45
J1 = 76
DEG = 6
BASES = {'e': lambda: mp.mpf(1), '2': lambda: mp.log(2), '10': lambda: mp.log(10), 'ee': lambda: mp.mpf(2)}


def word(d):
    return struct.unpack('<Q', struct.pack('<d', d))[0]


def dval(w):
    return struct.unpack('<d', struct.pack('<Q', w))[0]


def q2m(q):
    return mp.mpf(q.numerator) / q.denominator


def rnd(x):
    """The binary64 value nearest to `x` (an mpf or a Fraction)."""
    return float(x)


def cell(j):
    return F(dval(OFF + j * STEP)), F(dval(OFF + (j + 1) * STEP))


def r_of(j):
    if j == J1:
        return F(1)
    zlo, zhi = cell(j)
    unit = 128 if zhi <= 1 else 256
    c = round(2 / (zlo + zhi) * unit)
    return min((F(n, unit) for n in range(c - 2, c + 3)),
               key=lambda r: max(abs(zlo * r - 1), abs(zhi * r - 1)))


RS = [r_of(j) for j in range(128)]
WMAX = max(max(abs(cell(j)[0] * RS[j] - 1), abs(cell(j)[1] * RS[j] - 1)) for j in range(128))
VMAX = F(23, 4000)  # the bound of `Mathri.Log.lfEntryOK`
assert WMAX <= VMAX


def grid42(x):
    return F(int(mp.nint(x * mp.mpf(2) ** 42)), 2 ** 42)


def consts(b):
    if b == '2':
        return F(1), F(0)
    c = mp.log(2) / BASES[b]()
    ch = grid42(c)
    return ch, F(rnd(c - q2m(ch)))


def tables(b):
    L = BASES[b]()
    ch, cl = consts(b)
    lh, ll = [], []
    for j in range(128):
        lam = -mp.log(q2m(RS[j])) / L
        h = grid42(lam)
        hb = h - 1024 * ch
        lb = F(rnd(lam - q2m(h) - 1024 * q2m(cl)))
        assert F(float(hb)) == hb
        if j == J1:
            assert h == 0 and lb == -1024 * cl
        lh.append(hb)
        ll.append(lb)
    return lh, ll


def lead(b):
    if b == 'e':
        return F(1), F(0)
    c = 1 / BASES[b]()
    h = F(rnd(c))
    return h, F(rnd(c - q2m(h)))


def series(v, L):
    """`(log(1 + v) - v)/(v²·L)`."""
    return (mp.log1p(v) - v) / (v * v * L) if v else -1 / (2 * L)


def coefficients(b):
    L, m, n = BASES[b](), q2m(VMAX), 200
    xs = [m * mp.cos(mp.pi * (i + mp.mpf(1) / 2) / n) for i in range(n)]
    fs = [series(x, L) for x in xs]
    cs = []
    # least squares at Chebyshev nodes (near-minimax), rounding the lowest coefficient, then a refit
    # of the others against what it leaves
    for k in range(DEG):
        A, y = mp.matrix(n, DEG - k), mp.matrix(n, 1)
        for i, x in enumerate(xs):
            y[i] = fs[i] - sum(q2m(c) * x ** t for t, c in enumerate(cs))
            for t in range(DEG - k):
                A[i, t] = x ** (k + t)
        cs.append(F(rnd(mp.lu_solve(A.T * A, A.T * y)[0])))
    return cs


def poly_err(b, cs):
    L, m = BASES[b](), q2m(VMAX)
    e = mp.mpf(0)
    for i in range(-1000, 1001):
        v = m * i / 1000
        p = mp.mpf(0)
        for c in reversed(cs):
            p = p * v + q2m(c)
        e = max(e, abs(p - series(v, L)))
    return e * mp.mpf(2) ** 53


KAPPA = {'D1': F(101, 100), 'D3': F(13, 4)}


def main_dd():
    cs = coefficients('e')
    ch, cl = consts('e')
    defs = []
    for n, k in KAPPA.items():
        bnd, phi, ce = width('e', cs, k)
        print(f'{n}: cE = {float(ce)}', file=sys.stderr)
        defs.append(f"""/-- `log`'s words, with the test for an error of `{k}·2^-53·v²` more. -/
def {n} : LFWords := {{ FastData.P with cE := 0x{word(float(ce / 2 ** 53)):016x} }}

theorem tab{n[1:]} : LFInst {n} 1 1 1 {rat(ch)} {rat(cl)} (1 : ℚ) (0 : ℚ) :=
  ⟨FastData.tab.hL, FastData.tab.dec, FastData.tab.base, FastData.tab.tab⟩

theorem poly{n[1:]} : LFPoly {n} (lfG 1) {rat(k)} {rat(bnd)} {rat(phi)} {rat(ce)}
    {' '.join(rat(c) for c in cs)} where
  dec := by decide +kernel
  bnd := by decide +kernel
  poly := FastData.poly.poly
""")
    out = """/-
Generated by `tools/gen/log/synth_log64_fast.py`; do not edit.

The data of `log(X + T)` (`Mathri.Log.F64.CR.FastDD`): that of `log` (`Mathri.Log.F64.CR.FastData`), with
the constants of the test for `|T|` up to `1.01` (`D1`) and `3.25` (`D3`) units of `2^-53·X`.
-/
import Mathri.Log.F64.CR.FastData

namespace Mathri.Log.F64.CR.FastDDData

open Mathri.Log Mathri.Log2 Mathri.F64

""" + '\n'.join(defs) + """
end Mathri.Log.F64.CR.FastDDData
"""
    with open(os.path.join(ROOT, 'Mathri', 'Log', 'F64', 'CR', 'FastDDData.lean'), 'w', encoding='utf-8',
              newline='\n') as f:
        f.write(as_module(out))


def main_half():
    ce1, n = coefficients('e'), 'Mathri.Log.F64.CR.FastData'
    cs = [c / 2 for c in ce1]
    ch, cl = consts('ee')
    lh, ll = tables('ee')
    bnd1, phi1, _ = width('e', ce1, 0)
    bnd, phi, kappa = F(mp_ceil(max(abs(c) for c in cs) * 10 ** 6), 10 ** 6), phi1 / 2, KAPPA['D3'] / 2
    ce = F(mp_ceil((F(52, 10) * bnd + phi + kappa + F(1, 100)) / F(99, 100) * 16), 16)
    print(f'atanh, base e^2: cE = {float(ce)}', file=sys.stderr)
    w = {'wCH': ch, 'wCL': cl, 'c0h': F(1, 2), 'c0l': F(0), **{f'p{i}': c for i, c in enumerate(cs)},
         'cE': ce / 2 ** 53}
    words = '\n'.join(f'  {k} := 0x{word(float(v)):016x}' for k, v in w.items())
    ps = ' '.join(rat(c) for c in cs)
    out = f"""/-
Generated by `tools/gen/log/synth_log64_fast.py`; do not edit.

The data of the fast path of the binary64 correctly rounded `atanh` (`Mathri.Asinh.F64.CR.AtanhHalfFn`): the
tables of `log` in base `e²`, with its `R`, and half its coefficients.
-/
import Mathri.Log.F64.CR.FastData
import Mathri.Asinh.F64.CR.AtanhHalfEnd

namespace Mathri.Asinh.F64.CR.AtanhHalfData

open Mathri.Asinh Mathri.Log Mathri.Log2 Mathri.F64

def P : LFWords where
{words}
  R := {n}.P.R
  Lh := [
{lean_list(lh)}]
  Ll := [
{lean_list(ll)}]

set_option maxRecDepth 100000 in
theorem tab : LFInst P 2 2 2 {rat(ch)} {rat(cl)} (1 / 2 : ℚ) (0 : ℚ) where
  hL := by norm_num
  dec := by decide +kernel
  base := by decide +kernel
  tab := by decide +kernel

theorem poly : LFPoly P (lfG 2) (13 / 8) {rat(bnd)} ({rat(phi1)} / 2) {rat(ce)}
    {ps} where
  dec := by decide +kernel
  bnd := by decide +kernel
  poly := ahPoly_half {n}.poly.poly (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem words : AtanhHalfWords P {rat(ce)}
    {ps} := by decide +kernel

end Mathri.Asinh.F64.CR.AtanhHalfData
"""
    path = os.path.join(ROOT, 'Mathri', 'Asinh', 'F64', 'CR', 'AtanhHalfData.lean')
    with open(path, 'w', encoding='utf-8', newline='\n') as f:
        f.write(as_module(out))


def hexd(q):
    return float(q).hex()


def main_c(out):
    o = ['/* Generated by tools/gen/log/synth_log64_fast.py; do not edit. */', '#include <stdint.h>',
         'typedef struct { double r, lh, ll, pad; } lrow;']
    for b in ('e', '2', '10'):
        ch, cl = consts(b)
        c0h, c0l = lead(b)
        cs = coefficients(b)
        lh, ll = tables(b)
        print(f'base {b}: polynomial within {float(poly_err(b, cs)):.3f}·2^-53 on |v| <= {float(VMAX):.6f}',
              file=sys.stderr)
        for n, v in [('CH', ch), ('CL', cl), ('C0H', c0h), ('C0L', c0l)] + [(f'P{i}', c) for i, c in enumerate(cs)]:
            o.append(f'#define L{b}_{n} {hexd(v)}')
        o.append(f'#define L{b}_CE {hexd(width(b, cs, 0)[2])}')
        if b == 'e':
            o += [f'#define L{b}_CE_{n} {hexd(width(b, cs, k)[2])}' for n, k in KAPPA.items()]
        o.append(f'static const lrow L{b}_T[128] __attribute__((aligned(64))) = {{')
        o += [f'  {{{hexd(r)}, {hexd(h)}, {hexd(l)}, 0}},' for r, h, l in zip(RS, lh, ll)]
        o.append('};')
    open(out, 'w', encoding='utf-8', newline='\n').write('\n'.join(o) + '\n')


def main_var(out):
    """LOG64-1b: `log` on 512 intervals with a cubic. LOG64-6b: `atanh` on `log`'s table halved."""
    o = ['/* Generated by tools/gen/log/synth_log64_fast.py; do not edit. */']
    n, step, one = 512, 1 << 43, 306

    def ends(j):
        return F(dval(OFF + j * step)), F(dval(OFF + (j + 1) * step))

    rs = []
    for j in range(n):
        zlo, zhi = ends(j)
        unit = 512 if zhi <= 1 else 1024
        c = round(2 / (zlo + zhi) * unit)
        rs.append(F(1) if j == one else min((F(i, unit) for i in range(c - 2, c + 3)),
                                            key=lambda r: max(abs(zlo * r - 1), abs(zhi * r - 1))))
    assert ends(one)[0] < 1 < ends(one)[1]
    vmax = max(abs(z * r - 1) for j, r in enumerate(rs) for z in ends(j))
    assert vmax < F(1, 512)  # z·R - 1 is a multiple of 2^-62: a binary64
    m, k = q2m(vmax), 4
    xs = [m * mp.cos(mp.pi * (i + mp.mpf(1) / 2) / 200) for i in range(200)]
    cs = []
    for t in range(k):
        a, y = mp.matrix(200, k - t), mp.matrix(200, 1)
        for i, x in enumerate(xs):
            y[i] = series(x, 1) - sum(q2m(c) * x ** s for s, c in enumerate(cs))
            for s in range(k - t):
                a[i, s] = x ** (t + s)
        cs.append(F(rnd(mp.lu_solve(a.T * a, a.T * y)[0])))
    err = max(abs(sum(q2m(c) * v ** s for s, c in enumerate(cs)) - series(v, 1))
              for v in (m * i / 1000 for i in range(-1000, 1001))) * mp.mpf(2) ** 53
    ce = F(mp_ceil((F(52, 10) / 2 + F(float(err)) * F(102, 100) + F(1, 100)) / F(99, 100) * 8), 8)
    print(f'1b: |v| <= {float(vmax):.6f}, cubic within {float(err):.1f}·2^-53, cE = {float(ce)}', file=sys.stderr)
    ch, cl = consts('e')
    o += [f'#define L1B_P{i} {hexd(c)}' for i, c in enumerate(cs)] + [f'#define L1B_CE {hexd(ce)}']
    o.append('static const lrow L1B_T[512] __attribute__((aligned(64))) = {')
    for j, r in enumerate(rs):
        lam = -mp.log(q2m(r))
        h = grid42(lam)
        hb, lb = h - 1024 * ch, F(rnd(lam - q2m(h) - 1024 * q2m(cl)))
        assert F(float(hb)) == hb
        o.append(f'  {{{hexd(r)}, {hexd(hb)}, {hexd(lb)}, 0}},')
    o.append('};')
    lh, ll = tables('e')
    o.append('static const lrow L6B_T[128] __attribute__((aligned(64))) = {')
    o += [f'  {{{hexd(r)}, {hexd(h / 2)}, {hexd(x / 2)}, 0}},' for r, h, x in zip(RS, lh, ll)]
    o.append('};')
    open(out, 'w', encoding='utf-8', newline='\n').write('\n'.join(o) + '\n')


def width(b, cs, kappa):
    """`(B, φ, cE)`: the bounds of the coefficients and of the fit, and the constant of the test."""
    bnd = F(mp_ceil(max(abs(c) for c in cs) * 10 ** 6), 10 ** 6)
    phi = F(mp_ceil(F(float(poly_err(b, cs))) * F(102, 100) * 1000) + 5, 1000)
    need = (F(52, 10) * bnd + phi + kappa + F(1, 100)) / F(99, 100)
    return bnd, phi, F(mp_ceil(need * 8), 8)


def mp_ceil(q):
    return -((-q.numerator) // q.denominator)


def rat(q):
    return f'({q.numerator} / {q.denominator} : ℚ)' if q.denominator != 1 else f'({q.numerator} : ℚ)'


def lean_list(xs):
    ws = [f'0x{word(float(x)):016x}#64' for x in xs]
    return '\n'.join('    ' + ', '.join(ws[i:i + 4]) + (',' if i + 4 < len(ws) else '')
                     for i in range(0, len(ws), 4))


# base: (family, L, the enclosure of L, more imports, the simp set that unfolds it)
LEAN = {
    'e': ('Log', '1', '1', '1', ''),
    '2': ('Log2', '(Real.log 2)', 'Mathri.Real.ln2Lo', 'Mathri.Real.ln2Hi', ''),
    '10': ('Log10', '(Real.log 10)', 'Mathri.Exp10m1.ln10Lo', 'Mathri.Exp10m1.ln10Hi',
           'import Mathri.Exp10m1.Real\n'),
}


def main_lean(b):
    fam, L, llo, lhi, imports = LEAN[b]
    ch, cl = consts(b)
    c0h, c0l = lead(b)
    cs = coefficients(b)
    lh, ll = tables(b)
    bnd, phi, ce = width(b, cs, 0)
    print(f'base {b}: cE = {float(ce)}', file=sys.stderr)
    w = {'wCH': ch, 'wCL': cl, 'c0h': c0h, 'c0l': c0l, **{f'p{i}': c for i, c in enumerate(cs)},
         'cE': ce / 2 ** 53}
    words = '\n'.join(f'  {n} := 0x{word(float(v)):016x}' for n, v in w.items())
    ps = ' '.join(rat(c) for c in cs)
    inL = {'e': '⟨by norm_num, by norm_num⟩', '2': 'Mathri.Real.ln2_mem',
           '10': 'Mathri.Exp10m1.ln10_mem'}[b]
    lb = {'e': 'by norm_num', '2': '(by linarith only [Mathri.Real.log2_gt])',
          '10': '(by linarith only [Mathri.Exp10m1.ln10_gt])'}[b]
    out = f"""/-
Generated by `tools/gen/log/synth_log64_fast.py`; do not edit.

The data of the fast path of the binary64 correctly rounded `{fam.lower()}` (`Mathri.Log.F64.CR.FastFn`), and
the checks of it: the tables and the constants (`tab`), the polynomial (`poly`), and the value at `1`
(`one`).
-/
import Mathri.Log.F64.CR.FastSpec
import Mathri.Real.Log2
{imports}import FloatLib.Tactic.Interval
import FloatLib.Tactic.Interval.Constraints

namespace Mathri.{fam}.F64.CR.FastData

open Mathri.Log Mathri.Log2 Mathri.F64

def P : LFWords where
{words}
  R := [
{lean_list(RS)}]
  Lh := [
{lean_list(lh)}]
  Ll := [
{lean_list(ll)}]

set_option maxRecDepth 100000 in
theorem tab : LFInst P {L} {llo} {lhi}
    {rat(ch)} {rat(cl)}
    {rat(c0h)} {rat(c0l)} where
  hL := {inL if b != 'e' else 'by norm_num'}
  dec := by decide +kernel
  base := by decide +kernel
  tab := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem fit : ∀ v ∈ Set.Icc (-(23 / 4000) : ℝ) (23 / 4000),
    |hornR (subCoefs [{', '.join(f'(({rat(c)} : ℚ) : ℝ)' for c in cs)}]
      (logCoefs {L} 1 9)) v| ≤ {rat(phi - F(1, 1000)).replace('ℚ', 'ℝ')} / 2 ^ 53 := by
  simp only [logCoefs, subCoefs, hornR, List.map_cons, List.map_nil]
  norm_num [-Set.mem_Icc]
  interval (precision := 128) (degree := 40) (depth := 20)

theorem poly : LFPoly P (lfG {L}) 0 {rat(bnd)} {rat(phi)} {rat(ce)}
    {ps} where
  dec := by decide +kernel
  bnd := by decide +kernel
  poly := lfPoly_of {lb if b != 'e' else '(by norm_num)'} fit (by norm_num)

set_option maxRecDepth 100000 in
theorem one : lfOneOK {'true' if b == 'e' else 'false'} P = true := by decide +kernel

/-- **The instance.** -/
theorem all : LFAll P {L} := ⟨⟨_, _, _, _, _, _, tab⟩, ⟨_, _, _, _, _, _, _, _, _, poly⟩⟩

end Mathri.{fam}.F64.CR.FastData
"""
    path = os.path.join(ROOT, 'Mathri', fam, 'F64', 'CR', 'FastData.lean')
    with open(path, 'w', encoding='utf-8', newline='\n') as f:
        f.write(as_module(out, private='fit',
                          private_imports=r'FloatLib\.Tactic\..*|Mathri\.Real\.Log2'))


if __name__ == '__main__':
    if len(sys.argv) == 3 and sys.argv[1] == 'c':
        main_c(sys.argv[2])
    elif len(sys.argv) == 3 and sys.argv[1] == 'var':
        main_var(sys.argv[2])
    elif len(sys.argv) == 1:
        for base in LEAN:
            main_lean(base)
        main_dd()
        main_half()
    else:
        sys.exit(__doc__)
