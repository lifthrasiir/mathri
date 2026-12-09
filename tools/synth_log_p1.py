#!/usr/bin/env python3
"""Write `Mathri/Log2/F64/P1/Data.lean`: the data of the binary64 `log2_p1` and `log_p1`
(`Mathri.Log2.F64.P1.Fn`), and the kernel's checks of it (`LQ64Inst`).

For each base `b` (`2` and `e`, with `L = log b`):

* for `i = 0..127`, on the intervals `[zlo, zhi)` of the binary64 `log2` (`OFF + i·2^45`): on
  `i = 73..78`, around `1`, `R[i] = 1` and `Lh[i] = Ll[i] = 0`; elsewhere `R[i]`, the multiple of
  `2^-28` nearest to `2/(zlo + zhi)`, `Lh[i]`, the multiple of `2^-42` nearest to
  `λ = -log R[i] / L`, and `Ll[i]`, the binary64 value nearest to `λ - Lh[i]`;
* `CH + CL ≈ log_b 2`: `1 + 0` in base `2`; in base `e`, `CH` the multiple of `2^-42` nearest to
  `log 2` and `CL` the binary64 value nearest to `log 2 - CH`;
* `C0 = RN(1/L)`, and `C1 … C7` fit to `log(1 + w)/(L·w)` on the range of `w`, `[-1/69, 1/54]`,
  by least squares on relative error (C0 fixed), rounded one by one with a refit of the rest.

Everything here is checked against the obligations of `LQ64Inst` with `mpmath` (60 digits); Lean
checks them again: the tables and constants by `decide`, the polynomial by `interval`, against the
series of `log(1 + w)/(L·w)` to degree `10` within `2^-55`.

    python tools/synth_log_p1.py
"""
import os
import struct
import sys
from fractions import Fraction as F

import mpmath as mp

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT64 = os.path.join(ROOT, 'Mathri', 'Log2', 'F64', 'P1', 'Data.lean')

mp.mp.dps = 60

OFF64 = 0x3fe66aaaaaaaaaab
STEP64 = 1 << 45
J1 = range(73, 79)
WLO, WHI = F(-1, 69), F(1, 54)
DEG = 8


def word(d: float) -> int:
    return struct.unpack('<Q', struct.pack('<d', d))[0]


def dval(w: int) -> float:
    return struct.unpack('<d', struct.pack('<Q', w))[0]


def rnd(x) -> float:
    """The binary64 value nearest to `x` (an mpf or a Fraction)."""
    return float(F(x)) if isinstance(x, F) else float(x)


def base_L(b2: bool):
    return mp.log(2) if b2 else mp.mpf(1)


def tables64(b2: bool):
    L = base_L(b2)
    R, Lh, Ll = [], [], []
    for i in range(128):
        zlo, zhi = F(dval(OFF64 + i * STEP64)), F(dval(OFF64 + (i + 1) * STEP64))
        if i in J1:
            assert 1 - F(1, 69) <= zlo and zhi <= 1 + F(1, 54), i
            R.append(1.0); Lh.append(0.0); Ll.append(0.0)
            continue
        r = F(round(2 / (zlo + zhi) * 2 ** 28), 2 ** 28)
        assert 0 < r <= F(3, 2)
        assert abs(zlo * r - 1) <= F(1, 256) and abs(zhi * r - 1) <= F(1, 256), i
        assert zhi <= 1 - F(1, 70) or 1 + F(1, 70) <= zlo, i
        lam = -mp.log(mp.mpf(r.numerator) / r.denominator) / L
        lh = F(int(mp.nint(lam * 2 ** 42)), 2 ** 42)
        ll = rnd(mp.mpf(lam) - mp.mpf(lh.numerator) / lh.denominator)
        assert abs(lh) <= F(52, 100) and abs(F(ll)) <= F(1, 2 ** 43)
        assert abs(mp.mpf(lh.numerator) / lh.denominator + ll - lam) <= mp.mpf(2) ** -94
        R.append(float(r)); Lh.append(float(lh)); Ll.append(ll)
    return R, Lh, Ll


def consts64(b2: bool):
    if b2:
        return 1.0, 0.0
    ch = F(int(mp.nint(mp.log(2) * 2 ** 42)), 2 ** 42)
    cl = rnd(mp.log(2) - mp.mpf(ch.numerator) / ch.denominator)
    assert abs(mp.mpf(ch.numerator) / ch.denominator + cl - mp.log(2)) <= mp.mpf(2) ** -95
    return float(ch), cl


def coefficients(b2: bool):
    L = base_L(b2)
    a, b = mp.mpf(WLO.numerator) / WLO.denominator, mp.mpf(WHI.numerator) / WHI.denominator
    n = 600
    xs = [(a + b) / 2 + (b - a) / 2 * mp.cos(mp.pi * (i + 0.5) / n) for i in range(n)]
    fs = [mp.log1p(w) / L for w in xs]
    cs = [rnd(1 / L)]
    # least squares on `w·P(w)/f(w) - 1`, the coefficients so far fixed, then round the next one
    for k in range(1, DEG):
        m = DEG - k
        M = mp.matrix(n, m); v = mp.matrix(n, 1)
        for i, (w, f) in enumerate(zip(xs, fs)):
            for j in range(m):
                M[i, j] = w ** (k + j + 1) / f
            v[i] = 1 - sum(mp.mpf(c) * w ** (j + 1) for j, c in enumerate(cs)) / f
        sol = mp.lu_solve(M.T * M, M.T * v)
        cs.append(rnd(sol[0]))
    return cs


def poly_err(cs, b2: bool):
    """`max |P(w) - log(1 + w)/(L·w)|` on a grid of `[WLO, WHI]`."""
    L = base_L(b2)
    a, b = mp.mpf(WLO.numerator) / WLO.denominator, mp.mpf(WHI.numerator) / WHI.denominator
    e = mp.mpf(0)
    for i in range(4001):
        w = a + (b - a) * i / 4000
        if w == 0:
            continue
        p = mp.mpf(0)
        for c in reversed(cs):
            p = p * w + c
        e = max(e, abs(p - mp.log1p(w) / (L * w)))
    return e


def rat(x: float) -> str:
    q = F(x)
    return f'({q.numerator} / {q.denominator} : ℚ)' if q.denominator != 1 else f'({q.numerator} : ℚ)'


def lean_list(xs):
    ws = [f'0x{word(x):016x}#64' for x in xs]
    return '\n'.join('    ' + ', '.join(ws[i:i + 4]) + (',' if i + 4 < len(ws) else '')
                     for i in range(0, len(ws), 4))


def words64(name, b2):
    R, Lh, Ll = tables64(b2)
    ch, cl = consts64(b2)
    cs = coefficients(b2)
    e = poly_err(cs, b2)
    print(f'{name}: |P - log(1+w)/(L·w)| <= 2^{float(mp.log(e, 2)):.2f}', file=sys.stderr)
    assert e <= mp.mpf(2) ** -55 * mp.mpf(0.95)
    bnd = [F(3, 2), F(3, 4), F(1, 2), F(3, 8), F(3, 10), F(1, 4), F(1, 4), F(1, 4)]
    assert all(abs(F(c)) <= m for c, m in zip(cs, bnd))
    cw = '\n'.join(f'  c{k} := 0x{word(c):016x}' for k, c in enumerate(cs))
    data = f'''def {name} : LQ64Words where
  wCH := 0x{word(ch):016x}
  wCL := 0x{word(cl):016x}
{cw}
  R := [
{lean_list(R)}]
  Lh := [
{lean_list(Lh)}]
  Ll := [
{lean_list(Ll)}]
'''
    args = ' '.join(rat(x) for x in [ch, cl] + cs)
    b = 'true' if b2 else 'false'
    simp = 'baseL, ↓reduceIte' if b2 else 'baseL, Bool.false_eq_true, ↓reduceIte'
    inst = f'''set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem inst{name[1:]} : LQ64Inst {b} {name}
    {args} where
  dec := by decide +kernel
  base := by decide +kernel
  bnd := by norm_num [abs_le]
  tab := by decide +kernel
  poly := by
    simp only [List.map_cons, List.map_nil, logCoefs, subCoefs, hornR, {simp}]
    norm_num
    interval (precision := 128) (degree := 40) (depth := 20)
'''
    return data, inst


def main():
    d2, i2 = words64('P2', True)
    dE, iE = words64('PE', False)
    out = f'''/-
Generated by `tools/synth_log_p1.py`; do not edit.

The data of the binary64 `log2_p1` (`P2`) and `log_p1` (`PE`) (`Mathri.Log2.F64.P1.Fn`), and the
kernel's checks of it against the obligations of `Mathri.Log2.LQ64Inst` (`inst2`, `instE`).
-/
import Mathri.Log2.F64.P1.Kernel
import FloatLib.Tactic.Interval

namespace Mathri.Log2.F64.P1.Data

open Mathri.Log2 Mathri.F64

{d2}
{dE}
{i2}
{iE}
end Mathri.Log2.F64.P1.Data
'''
    with open(OUT64, 'w', encoding='utf-8', newline='\n') as f:
        f.write(out)


if __name__ == '__main__':
    main()
