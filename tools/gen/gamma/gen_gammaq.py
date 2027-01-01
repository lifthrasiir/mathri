#!/usr/bin/env python3
"""Generate the tables of the quick kernels of the binary64 `tgamma` and `lgamma`
(`Mathri.Tgamma.F64.Quick`, `Mathri.Lgamma.F64.Quick`; docs/tgamma.md) and their certificates.

The tables have 64 rows of 16 words, row `i` a cell of width 1/32 centred on `c = (13 + i)/32`: the
Chebyshev fit of degree 10 of `Γ(c + z)` or `log Γ(c + z)` on `|z| ≤ 1/64`, as
`[c0h, c0l, c1h, c1l, c2, …, c10]`, then

* `tgT`: `E_i`, above the kernel's relative error and the roundings of the rounding test, `K_i`, the
  word of the neighbour test (`53·2^52 + δ·2^53`, `δ = 2^54·E_i`), and a zero;
* `lgT`: `c0h` on the grid of `2^-42`; `E_i`, above the kernel's absolute error, `t_i`, the least
  `|q|` that suits it (at least `2^56·E_i`), and a zero.

`rows` checks the budgets in rational arithmetic, as `Mathri.Tgamma.tgQRowOK` does.

Usage: python3 tools/gen/gamma/gen_gammaq.py [--header FILE.h]    (about 20 s; `--header`: a C prototype's table)
"""
import math
import os
import struct
import sys
from fractions import Fraction as Q

from mpmath import mp, mpf, gamma, loggamma, cos, pi

ROOT = os.path.abspath(os.path.join(__file__, '../../../..'))
import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
from leanmod import as_module  # noqa: E402

mp.prec = 260
OUT = os.path.join(ROOT, 'Mathri', 'Lgamma', 'F64')
DEG = 10
R = mpf(1) / 64
CELL = (17, 100, 110, 110, 110, 18, 16, 23)  # N, n, K, B, p, D, M, M0 of `Mathri.Lgamma.CellP`


def word(x):
    return struct.unpack('<Q', struct.pack('<d', x))[0]


def dd(v):
    h = float(v)
    return h, float(v - mpf(h))


def cheb(f, d):
    """The interpolant of degree `d` at the Chebyshev nodes of `[-R, R]`, lowest degree first."""
    n = d + 1
    xs = [R * cos((2 * k + 1) * pi / (2 * n)) for k in range(n)]
    c = [f(x) for x in xs]
    for j in range(1, n):
        for i in range(n - 1, j - 1, -1):
            c[i] = (c[i] - c[i - 1]) / (xs[i] - xs[i - j])
    p = [c[-1]]
    for i in range(n - 2, -1, -1):
        q = [mpf(0)] * (len(p) + 1)
        for k, a in enumerate(p):
            q[k + 1] += a
            q[k] -= a * xs[i]
        q[0] += c[i]
        p = q
    return p


def pshift(p, t):
    q = list(p)
    for i in range(len(q) - 1):
        for k in range(len(q) - 2, i - 1, -1):
            q[k] += t * q[k + 1]
    return q


def pabs(p, r):
    s = mpf(0)
    for c in reversed(p):
        s = abs(c) + r * s
    return s


def pbnd(p, m):
    w = 2 * R / m
    return max(pabs(pshift(p, -R + i * w + w / 2), w / 2) for i in range(m))


def taylor_lg(c, n):
    return [loggamma(c)] + [mp.psi(k - 1, c) / mp.factorial(k) for k in range(1, n + 1)]


def pexp(a, n):
    e = [mp.exp(a[0])]
    for i in range(1, n + 1):
        e.append(sum(k * a[k] * e[i - k] for k in range(1, i + 1)) / i)
    return e


def up(x, bits=20):
    """A rational above `x` (an mpf), with `bits` bits."""
    e = math.frexp(float(x))[1] - bits
    return Q(int(mp.ceil(x * (1 + mpf(2) ** -16) * mpf(2) ** -e))) * Q(2) ** e


def fits(kind):
    """The rows (13 floats), the tolerance of each fit and its number of pieces."""
    out = []
    for i in range(64):
        c = mpf(13 + i) / 32
        f = gamma if kind == 'tg' else loggamma
        if kind == 'lg' and i in (19, 51):
            p = [mpf(0)] + cheb(lambda z: f(c + z) / z if z else mp.diff(f, c), DEG - 1)
        else:
            p = cheb(lambda z: f(c + z), DEG)
        if kind == 'lg':
            h = float(mp.nint(p[0] * mpf(2) ** 42) / mpf(2) ** 42)
            r = [h, float(p[0] - mpf(h))]
        else:
            r = list(dd(p[0]))
        r += list(dd(p[1])) + [float(a) for a in p[2:]]
        P = [mpf(r[0]) + mpf(r[1]), mpf(r[2]) + mpf(r[3])] + [mpf(a) for a in r[4:]]
        T = taylor_lg(c, 19)
        if kind == 'tg':
            T = pexp(T, 18)
        D = [(P[k] if k < len(P) else 0) - (T[k] if k < len(T) else 0) for k in range(len(T))]
        best = pbnd(D, 64)
        m = next(m for m in (1, 2, 4, 8, 16, 32, 64) if pbnd(D, m) <= best * mpf(1.1) + mpf(2) ** -72)
        out.append((r, up(pbnd(D, m) + mpf(2) ** -80), m))
    return out


def sizes(r):
    """`qErr`, `qLow`, `qVar` of `Mathri.Lgamma.F64.QuickCheck`."""
    U = [abs(Q(a)) for a in r[4:]]
    z = Q(1, 64)
    S = lambda l: sum(b * z ** k for k, b in enumerate(l))
    W = sum(z ** k * S(U[k:]) for k in range(len(U)))
    A = abs(Q(r[0])) + abs(Q(r[2]))
    err = Q(1, 2 ** 12) * (4 * W + 5 * S(U)) / 2 ** 53 + A / 2 ** 90 + Q(1, 2 ** 280)
    low = (1 + Q(1, 2 ** 20)) / 2 ** 12 * S(U) + A / 2 ** 38 + Q(1, 2 ** 270)
    var = abs(Q(r[2])) / 63 + abs(Q(r[0])) / 2 ** 50 + Q(1, 2 ** 270)
    return err, low, var


def tg_ends(r, tol):
    """`E_i` and `K_i`."""
    err, low, var = sizes(r)
    hlo = abs(Q(r[0])) - var
    lam = low / hlo
    bud = (err + tol) / hlo * (1 + Q(1, 2 ** 40)) + Q(62, 10) * lam / 2 ** 53 + Q(1, 2 ** 95)
    t = (bud + Q(12, 10) * lam / 2 ** 53 + Q(1, 2 ** 90)) * (1 + Q(1, 2 ** 40))
    e = math.frexp(float(t))[1] - 8
    E = float(Q(math.ceil(t / Q(2) ** e)) * Q(2) ** e)
    assert Q(E) >= t and lam <= Q(1, 128) and hlo >= Q(1, 4)
    D = math.ceil(t * 2 ** 107)
    b = max(0, D.bit_length() - 8)
    D = -(-D >> b) << b
    return word(E), 53 * 2 ** 52 + D, float(t)


def lg_ends(r, tol):
    """`E_i`, at least `lgQBud` of `Mathri.Lgamma.F64.Quick`, and the threshold `t_i` of `|q|`."""
    err, low, var = sizes(r)
    t = err + tol + Q(1, 2 ** 66) + Q(4, 2 ** 53) * (low + Q(1, 2 ** 17))
    assert low <= Q(1, 2 ** 9) and abs(Q(r[0])) + var <= 4
    e = math.frexp(float(t))[1] - 8
    E = float(Q(math.ceil(t / Q(2) ** e)) * Q(2) ** e)
    assert Q(E) >= t
    t = max(Q(E) * (1 + Q(1, 2 ** 30)) * 2 ** 56, 4 * (low + Q(1, 2 ** 17)))
    e = math.frexp(float(t))[1] - 8
    th = float(Q(math.ceil(t / Q(2) ** e)) * Q(2) ** e)
    assert Q(th) >= t and th <= 1
    return word(E), word(th)


def fmt(ws):
    out, line = [], '  '
    for i, w in enumerate(ws):
        s = f'0x{w:016x}#64' + (', ' if i < len(ws) - 1 else '')
        if len(line) + len(s) > 99:
            out.append(line.rstrip())
            line = '  '
        line += s
    return '\n'.join(out + [line.rstrip()])


def q(x):
    return f'{x.numerator} / {x.denominator}'


def tables():
    res = {}
    for kind in ('tg', 'lg'):
        rows, cert = [], []
        for r, tol, m in fits(kind):
            if kind == 'tg':
                E, K, t = tg_ends(r, tol)
                tail = [E, K, 0]
            else:
                tail = [*lg_ends(r, tol), 0]
            rows.append([word(a) for a in r] + tail)
            cert.append((tol, m))
        res[kind] = rows, cert
    return res


PER = 8  # cells per certificate module


def main():
    res = tables()
    if '--header' in sys.argv:
        with open(sys.argv[sys.argv.index('--header') + 1], 'w') as f:
            for kind, (rows, _) in res.items():
                f.write(f'static const uint64_t {kind.upper()}T[1024] = {{' +
                        ', '.join(f'0x{w:016x}' for r in rows for w in r) + '};\n')
        return
    names = {'tg': 'the kernel of `tgamma`: cells of `Γ`',
             'lg': 'the kernel of `lgamma`: cells of `log Γ`'}
    body = ''.join(f'/-- The table of {names[k]}, 64 rows of 16 words. -/\ndef {k}T : List (BitVec 64) := [\n'
                   + fmt([w for r in res[k][0] for w in r]) + ']\n\n' for k in res)
    text = f'''/-
Generated by `tools/gen/gamma/gen_gammaq.py`; do not edit.

The tables of the quick kernels of the binary64 `tgamma` and `lgamma`.
-/
module

@[expose] public section

namespace Mathri.Lgamma.F64.QuickData

set_option maxRecDepth 10000

{body}end Mathri.Lgamma.F64.QuickData
'''
    open(f'{OUT}/QuickData.lean', 'w').write(as_module(text, lean=True))
    os.makedirs(f'{OUT}/QuickCert', exist_ok=True)
    for kind, fn, G in (('tg', 'qTgOK', 'Γ'), ('lg', 'qLgOK', 'log Γ')):
        K = kind.capitalize()
        rows, cert = res[kind]
        for p in range(64 // PER):
            thms = ''
            for i in range(PER * p, PER * p + PER):
                tol, m = cert[i]
                thms += f'''set_option maxRecDepth 100000 in
set_option exponentiation.threshold 2000 in
theorem c{i} : {fn} (row16 {kind}T 13 (BitVec.ofNat 32 {i})) (qC {i})
    ({q(tol)}) ⟨{', '.join(map(str, CELL + (m,)))}⟩ = true := by
  decide +kernel

'''
            text = f'''/-
Generated by `tools/gen/gamma/gen_gammaq.py`; do not edit.

The cells {PER * p} to {PER * p + PER - 1} of `{kind}T` are close to `{G}` (`Mathri.Lgamma.{fn}`).
-/
module

public import Mathri.Lgamma.F64.QuickCheck
public import Mathri.Lgamma.F64.QuickData
public import Mathri.Tgamma.F32.CR.Estrin.Fn

@[expose] public section

namespace Mathri.Lgamma.F64.QuickCert.{K}{p}

open Mathri.Lgamma Mathri.Tgamma Mathri.Lgamma.F64.QuickData

{thms}end Mathri.Lgamma.F64.QuickCert.{K}{p}
'''
            open(f'{OUT}/QuickCert/{K}{p}.lean', 'w').write(as_module(text, lean=True))
    for kind, fam, name in (('tg', 'Tgamma', 'tgamma'), ('lg', 'Lgamma', 'lgamma')):
        K = kind.capitalize()
        rows, cert = res[kind]
        imps = ''.join(f'import Mathri.Lgamma.F64.QuickCert.{K}{p}\n' for p in range(64 // PER))
        cases = ''.join(f'  | {i}, _ => ⟨_, _, {K}{i // PER}.c{i}, b{i}⟩\n' for i in range(64))
        buds = ''.join(f'''private theorem b{i} : {kind}QRowOK (row16 {kind}T 13 (BitVec.ofNat 32 {i})) ({q(cert[i][0])})
    ((row16 {kind}T 16 (BitVec.ofNat 32 {i})).getD 13 0)
    ((row16 {kind}T 16 (BitVec.ofNat 32 {i})).getD 14 0) = true := by decide +kernel

''' for i in range(64))
        text = f'''/-
Generated by `tools/gen/gamma/gen_gammaq.py`; do not edit.

The table of the quick kernel of `{name}` passes its checks (`Mathri.{fam}.{K}QuickOK`).
-/
module

public import Mathri.{fam}.F64.Quick
public import Mathri.Lgamma.F64.QuickData
{imps}
@[expose] public section

namespace Mathri.{fam}.F64.QuickOK

open Mathri.Lgamma Mathri.Tgamma Mathri.Lgamma.F64.QuickData Mathri.Lgamma.F64.QuickCert

set_option maxRecDepth 100000
set_option exponentiation.threshold 2000

{buds}/-- **The checks of `{kind}T`.** -/
theorem ok : {K}QuickOK {kind}T where
  len := by decide +kernel
  row := fun i hi => match i, hi with
{cases}  | _ + 64, h => absurd h (by omega)

end Mathri.{fam}.F64.QuickOK
'''
        open(os.path.join(ROOT, f'Mathri/{fam}/F64/QuickOK.lean'), 'w').write(as_module(text, lean=True))
    rows, cert = res['tg']
    imps = ''.join(f'import Mathri.Lgamma.F64.QuickCert.Tg{p}\n' for p in range(64 // PER))
    cases = ''.join(f'  | {i}, _ => ⟨_, _, Tg{i // PER}.c{i}, b{i}⟩\n' for i in range(64))
    buds = ''.join(f'''private theorem b{i} :
    pRowOK (row16 tgT 13 (BitVec.ofNat 32 {i})) ({q(cert[i][0])}) = true := by decide +kernel

''' for i in range(64))
    text = f'''/-
Generated by `tools/gen/gamma/gen_gammaq.py`; do not edit.

The table of the quick kernel of `tgamma` passes the checks of `tgamma_p3` (`Mathri.Tgamma.TgP3OK`).
-/
module

public import Mathri.Tgamma.F64.P3.Fn
public import Mathri.Lgamma.F64.QuickData
{imps}
@[expose] public section

namespace Mathri.Tgamma.F64.P3.OK

open Mathri.Lgamma Mathri.Tgamma Mathri.Lgamma.F64.QuickData Mathri.Lgamma.F64.QuickCert

set_option maxRecDepth 100000
set_option exponentiation.threshold 2000

{buds}/-- **The checks of `tgT` for `tgamma_p3`.** -/
theorem ok : TgP3OK tgT :=
  ⟨by decide +kernel, fun i hi => match i, hi with
{cases}  | _ + 64, h => absurd h (by omega)⟩

end Mathri.Tgamma.F64.P3.OK
'''
    open(os.path.join(ROOT, 'Mathri/Tgamma/F64/P3/OK.lean'), 'w').write(as_module(text, lean=True))


if __name__ == '__main__':
    main()
