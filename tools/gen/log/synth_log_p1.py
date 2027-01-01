#!/usr/bin/env python3
"""Write `Mathri/Log2/F64/P1/Data.lean` and `Mathri/Log2/F32/P1/Data.lean`: the data of the
binary64 `log2_p1` and `log_p1` (`Mathri.Log2.F64.P1.Fn`) and of the binary32 `log2f_p1` and
`logf_p1` (`Mathri.Log2.F32.P1.Fn`), and the kernels' checks of it (`LQ64Inst`, `LQ32Inst`).

binary64, for each base `b` (`2` and `e`, with `L = log b`):

* for `i = 0..127`, on the intervals `[zlo, zhi)` of the binary64 `log2` (`OFF + i·2^45`): on
  `i = 73..78`, around `1`, `R[i] = 1` and `Lh[i] = Ll[i] = 0`; elsewhere `R[i]`, the multiple of
  `2^-28` nearest to `2/(zlo + zhi)`, `Lh[i]`, the multiple of `2^-42` nearest to
  `λ = -log R[i] / L`, and `Ll[i]`, the binary64 value nearest to `λ - Lh[i]`;
* `CH + CL ≈ log_b 2`: `1 + 0` in base `2`; in base `e`, `CH` the multiple of `2^-42` nearest to
  `log 2` and `CL` the binary64 value nearest to `log 2 - CH`;
* `C0 = RN(1/L)`, and `C1 … C7` fit to `log(1 + w)/(L·w)` on the range of `w`, `[-1/69, 1/54]`,
  by least squares on relative error (C0 fixed), rounded one by one with a refit of the rest.

binary32, for each base, all in binary32 words:

* for `i = 0..127`, on the intervals `[zlo, zhi)` of `OFF32 + i·2^16` (`Mathri.Log2.lq32_red_word`):
  on `i = 72..78`, around `1`, `R[i] = 1` and `Lh[i] = Ll[i] = 0`; elsewhere `R[i]`, the multiple
  of `2^-20` nearest to `2/(zlo + zhi)`, `Lh[i]`, the multiple of `2^-16` nearest to `λ`, and
  `Ll[i]`, the binary32 value nearest to `λ - Lh[i]`;
* `CH + CL`: `1 + 0` in base `2`; in base `e`, `CH` the multiple of `2^-16` nearest to `log 2` and
  `CL` the binary32 value nearest to `log 2 - CH`;
* `C0 = RN32(1/L)`, and `C1 … C3` fit on `[-9/512, 5/256]` as above, rounded to binary32.

Everything here is checked against the obligations of `LQ64Inst` and `LQ32Inst` with `mpmath` (60
digits); Lean checks them again: the tables and constants by `decide`, the polynomial by
`interval`, against the series of `log(1 + w)/(L·w)` to degree `10` within `2^-55` (binary64), to
degree `7` within `3·2^-27` (binary32).

    python tools/gen/log/synth_log_p1.py
"""
import os
import struct
import sys
from fractions import Fraction as F

import mpmath as mp
import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
from leanmod import as_module

ROOT = os.path.abspath(os.path.join(__file__, '../../../..'))
OUT64 = os.path.join(ROOT, 'Mathri', 'Log2', 'F64', 'P1', 'Data.lean')
OUT32 = os.path.join(ROOT, 'Mathri', 'Log2', 'F32', 'P1', 'Data.lean')
OUT32N = os.path.join(ROOT, 'Mathri', 'Log2', 'F32', 'P1', 'NoFma', 'Data.lean')

mp.mp.dps = 60

OFF64 = 0x3fe66aaaaaaaaaab
STEP64 = 1 << 45
J1 = range(73, 79)
WLO, WHI = F(-1, 69), F(1, 54)
DEG = 8

OFF32 = 0x3f338000
STEP32 = 1 << 16
J1_32 = range(72, 79)
WLO32, WHI32 = F(-9, 512), F(5, 256)
DEG32 = 4


def word(d: float) -> int:
    return struct.unpack('<Q', struct.pack('<d', d))[0]


def dval(w: int) -> float:
    return struct.unpack('<d', struct.pack('<Q', w))[0]


def word32(d: float) -> int:
    return struct.unpack('<I', struct.pack('<f', d))[0]


def fval(w: int) -> float:
    return struct.unpack('<f', struct.pack('<I', w))[0]


def rnd32(x) -> float:
    """The binary32 value nearest to `x` (through the binary64 value: no double rounding matters
    here, every use is checked afterwards)."""
    return fval(word32(rnd(x)))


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


def coefficients(b2: bool, wlo=WLO, whi=WHI, deg=DEG, rd=rnd):
    L = base_L(b2)
    a, b = mp.mpf(wlo.numerator) / wlo.denominator, mp.mpf(whi.numerator) / whi.denominator
    n = 600
    xs = [(a + b) / 2 + (b - a) / 2 * mp.cos(mp.pi * (i + 0.5) / n) for i in range(n)]
    fs = [mp.log1p(w) / L for w in xs]
    cs = [rd(1 / L)]
    # least squares on `w·P(w)/f(w) - 1`, the coefficients so far fixed, then round the next one
    for k in range(1, deg):
        m = deg - k
        M = mp.matrix(n, m); v = mp.matrix(n, 1)
        for i, (w, f) in enumerate(zip(xs, fs)):
            for j in range(m):
                M[i, j] = w ** (k + j + 1) / f
            v[i] = 1 - sum(mp.mpf(c) * w ** (j + 1) for j, c in enumerate(cs)) / f
        sol = mp.lu_solve(M.T * M, M.T * v)
        cs.append(rd(sol[0]))
    return cs


def poly_err(cs, b2: bool, wlo=WLO, whi=WHI):
    """`max |P(w) - log(1 + w)/(L·w)|` on a grid of `[wlo, whi]`."""
    L = base_L(b2)
    a, b = mp.mpf(wlo.numerator) / wlo.denominator, mp.mpf(whi.numerator) / whi.denominator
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


def tables32(b2: bool):
    L = base_L(b2)
    R, Lh, Ll = [], [], []
    for i in range(128):
        zlo, zhi = F(fval(OFF32 + i * STEP32)), F(fval(OFF32 + (i + 1) * STEP32))
        assert F(7, 10) <= zlo and zhi <= F(141, 100), i
        if i in J1_32:
            assert 1 + WLO32 <= zlo and zhi <= 1 + WHI32, i
            R.append(1.0); Lh.append(0.0); Ll.append(0.0)
            continue
        r = F(round(2 / (zlo + zhi) * 2 ** 20), 2 ** 20)
        assert 0 < r <= F(3, 2) and F(rnd32(float(r))) == r
        assert abs(zlo * r - 1) <= F(1, 256) and abs(zhi * r - 1) <= F(1, 256), i
        assert zhi <= 1 - F(1, 57) or 1 + F(1, 57) <= zlo, i
        lam = -mp.log(mp.mpf(r.numerator) / r.denominator) / L
        lh = F(int(mp.nint(lam * 2 ** 16)), 2 ** 16)
        ll = rnd32(mp.mpf(lam) - mp.mpf(lh.numerator) / lh.denominator)
        assert abs(lh) <= F(52, 100) and abs(F(ll)) <= F(1, 2 ** 17)
        assert abs(mp.mpf(lh.numerator) / lh.denominator + ll - lam) <= mp.mpf(2) ** -40 * 0.9
        R.append(float(r)); Lh.append(float(lh)); Ll.append(ll)
    return R, Lh, Ll


def consts32(b2: bool):
    if b2:
        return 1.0, 0.0
    ch = F(int(mp.nint(mp.log(2) * 2 ** 16)), 2 ** 16)
    cl = rnd32(mp.log(2) - mp.mpf(ch.numerator) / ch.denominator)
    assert abs(F(cl)) <= F(1, 2 ** 16)
    assert abs(mp.mpf(ch.numerator) / ch.denominator + cl - mp.log(2)) <= mp.mpf(2) ** -40 * 0.9
    return float(ch), cl


def lean_list32(xs):
    ws = [f'0x{word32(x):08x}#32' for x in xs]
    return '\n'.join('    ' + ', '.join(ws[i:i + 6]) + (',' if i + 6 < len(ws) else '')
                     for i in range(0, len(ws), 6))


def words32(name, b2):
    R, Lh, Ll = tables32(b2)
    ch, cl = consts32(b2)
    cs = coefficients(b2, WLO32, WHI32, DEG32, rnd32)
    e = poly_err(cs, b2, WLO32, WHI32)
    print(f'{name} (binary32): |P - log(1+w)/(L·w)| <= 2^{float(mp.log(e, 2)):.2f}', file=sys.stderr)
    assert e <= mp.mpf(3) * mp.mpf(2) ** -27 * mp.mpf(0.95)
    bnd = [F(3, 2), F(3, 4), F(1, 2), F(3, 8)]
    assert all(abs(F(c)) <= m for c, m in zip(cs, bnd))
    cw = '\n'.join(f'  c{k} := 0x{word32(c):08x}' for k, c in enumerate(cs))
    data = f'''def {name} : LQ32Words where
  wCH := 0x{word32(ch):08x}
  wCL := 0x{word32(cl):08x}
{cw}
  R := [
{lean_list32(R)}]
  Lh := [
{lean_list32(Lh)}]
  Ll := [
{lean_list32(Ll)}]
'''
    args = ' '.join(rat(x) for x in [ch, cl] + cs)
    b = 'true' if b2 else 'false'
    simp = 'baseL, ↓reduceIte' if b2 else 'baseL, Bool.false_eq_true, ↓reduceIte'
    inst = f'''set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem inst{name[1:]} : LQ32Inst {b} {name}
    {args} where
  dec := by decide +kernel
  base := by decide +kernel
  bnd := by norm_num [abs_le]
  tab := by decide +kernel
  poly := by
    simp only [List.map_cons, List.map_nil, logCoefs, subCoefs, hornR, {simp}]
    norm_num
    interval (precision := 96) (degree := 30) (depth := 16)
'''
    return data, inst


def main32():
    d2, i2 = words32('P2', True)
    dE, iE = words32('PE', False)
    out = f'''/-
Generated by `tools/gen/log/synth_log_p1.py`; do not edit.

The data of the binary32 `log2f_p1` (`P2`) and `logf_p1` (`PE`) (`Mathri.Log2.F32.P1.Fn`), and the
kernel's checks of it against the obligations of `Mathri.Log2.LQ32Inst` (`inst2`, `instE`).
-/
import Mathri.Log2.F32.P1.Kernel
import FloatLib.Tactic.Interval
import FloatLib.Tactic.Interval.Constraints

namespace Mathri.Log2.F32.P1.Data

open Mathri.Log2 Mathri.F32

{d2}
{dE}
{i2}
{iE}
end Mathri.Log2.F32.P1.Data
'''
    with open(OUT32, 'w', encoding='utf-8', newline='\n') as f:
        f.write(as_module(out))


def cwords32n():
    """The words of `c` on the intervals of the FMA-free binary32 program: `1` around `1`, else
    the midpoint (`Mathri.Log2.lqnCword`)."""
    return [0x3f800000 if i in J1_32 else OFF32 + i * STEP32 + STEP32 // 2 for i in range(128)]


def c32n(i: int) -> F:
    """`c` on the interval `i` (`Mathri.Log2.lqnC`)."""
    return F(fval(cwords32n()[i]))


def tables32n(b2: bool):
    L = base_L(b2)
    R, Lh, Ll = [], [], []
    emax = F(0)
    for i in range(128):
        zlo, zhi = F(fval(OFF32 + i * STEP32)), F(fval(OFF32 + (i + 1) * STEP32))
        c = c32n(i)
        if i in J1_32:
            assert 1 + WLO32 <= zlo and zhi <= 1 + WHI32, i
            R.append(1.0); Lh.append(0.0); Ll.append(0.0)
            continue
        assert zlo <= c < zhi, i
        r = rnd32(1 / c)
        e = abs(c * F(r) - 1)
        assert e <= F(1, 2 ** 24), i
        emax = max(emax, e)
        assert abs(zlo / c - 1) <= F(1, 256) and abs(zhi / c - 1) <= F(1, 256), i
        assert zhi <= 1 - F(1, 57) or 1 + F(1, 57) <= zlo, i
        lam = mp.log(mp.mpf(c.numerator) / c.denominator) / L
        lh = F(int(mp.nint(lam * 2 ** 16)), 2 ** 16)
        ll = rnd32(mp.mpf(lam) - mp.mpf(lh.numerator) / lh.denominator)
        assert abs(lh) <= F(52, 100) and abs(F(ll)) <= F(1, 2 ** 17)
        assert abs(mp.mpf(lh.numerator) / lh.denominator + ll - lam) <= mp.mpf(2) ** -40 * 0.9
        R.append(r); Lh.append(float(lh)); Ll.append(ll)
    print(f'binary32 FMA-free tables (b2={b2}): max |c·R - 1| = 2^{float(mp.log(emax, 2)):.3f}',
          file=sys.stderr)
    return R, Lh, Ll


def words32n(name, pname, b2):
    R, Lh, Ll = tables32n(b2)
    ch, cl = consts32(b2)
    cs = coefficients(b2, WLO32, WHI32, DEG32, rnd32)
    if b2:
        c0h = 1.4375
        c0l = rnd32(F(cs[0]) - F(c0h))
        assert F(c0h) + F(c0l) == F(cs[0]) and abs(F(c0l)) <= F(1, 2 ** 7)
    else:
        assert cs[0] == 1.0
        c0h, c0l = 1.0, 0.0
    data = f'''def {name} : LQN32Words where
  b2 := {'true' if b2 else 'false'}
  P := Mathri.Log2.F32.P1.Data.{pname}
  c0h := 0x{word32(c0h):08x}
  c0l := 0x{word32(c0l):08x}
  R := [
{lean_list32(R)}]
  Lh := [
{lean_list32(Lh)}]
  Ll := [
{lean_list32(Ll)}]
  C := [
{lean_list32([fval(w) for w in cwords32n()])}]
'''
    args = ' '.join(rat(x) for x in [ch, cl] + cs + [c0h, c0l])
    b = 'true' if b2 else 'false'
    inst = f'''set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem inst{name} : LQN32Inst {b} {name}
    {args} where
  base := Mathri.Log2.F32.P1.Data.inst{pname[1:]}
  hb := rfl
  dec := by decide +kernel
  split := by decide +kernel
  tab := by decide +kernel
  ctab := by decide +kernel
'''
    return data, inst


def main32n():
    d2, i2 = words32n('N2', 'P2', True)
    dE, iE = words32n('NE', 'PE', False)
    out = f'''/-
Generated by `tools/gen/log/synth_log_p1.py`; do not edit.

The data of the FMA-free binary32 `log2f_p1` (`N2`) and `logf_p1` (`NE`)
(`Mathri.Log2.F32.P1.NoFma.Fn`): the constants of `p1` (`Mathri.Log2.F32.P1.Data`), the split of
`C0`, and the new tables, with the kernel's checks of them against the obligations of
`Mathri.Log2.LQN32Inst` (`instN2`, `instNE`).
-/
import Mathri.Log2.F32.P1.NoFma.Table
import Mathri.Log2.F32.P1.Data

namespace Mathri.Log2.F32.P1.NoFma.Data

open Mathri.Log2 Mathri.F32 Mathri.Log2.F32.P1

{d2}
{dE}
{i2}
{iE}
end Mathri.Log2.F32.P1.NoFma.Data
'''
    with open(OUT32N, 'w', encoding='utf-8', newline='\n') as f:
        f.write(as_module(out))


def main():
    if sys.argv[1:] == ['nofma']:
        main32n()
        return
    main32()
    main32n()
    d2, i2 = words64('P2', True)
    dE, iE = words64('PE', False)
    out = f'''/-
Generated by `tools/gen/log/synth_log_p1.py`; do not edit.

The data of the binary64 `log2_p1` (`P2`) and `log_p1` (`PE`) (`Mathri.Log2.F64.P1.Fn`), and the
kernel's checks of it against the obligations of `Mathri.Log2.LQ64Inst` (`inst2`, `instE`).
-/
import Mathri.Log2.F64.P1.Kernel
import FloatLib.Tactic.Interval
import FloatLib.Tactic.Interval.Constraints

namespace Mathri.Log2.F64.P1.Data

open Mathri.Log2 Mathri.F64

{d2}
{dE}
{i2}
{iE}
end Mathri.Log2.F64.P1.Data
'''
    with open(OUT64, 'w', encoding='utf-8', newline='\n') as f:
        f.write(as_module(out))


if __name__ == '__main__':
    main()
