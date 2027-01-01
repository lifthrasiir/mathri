#!/usr/bin/env python3
"""Write `Mathri/Atan/F64/P0/SqData.lean`, `SqCertA.lean` and `SqCertB.lean`: the polynomial of the binary64 `asin_p0` and `acos_p0`
on the square-root reduction (`Mathri.Atan.F64.P0.SqFn`), `arcsin z ≈ z + z³·P(z²)` on
`0 ≤ z ≤ 1/2`, and the kernel check of its error.

`P(w) = c₀ + c₁·w + … + c₁₃·w¹³` has binary64 coefficients, `c₀ = RN(1/6)`. They come from a minimax
fit (Remez) of the derivative: with `a₁ = 1/6` exact and `aₖ = cₖ₋₁` above, `T(z) = Σ aₖ·z^(2k+1)`
(`a₀ = 1`) has `T'(z) = R(z²)`, `R(v) = Σ (2k+1)·aₖ·vᵏ`, fitted to `(1 - v)^(-1/2)` on `[0, 1/4]`
with `R(0) = 1`, `R'(0) = 1/2` fixed. The module checks, by `decide` on integers
(`Mathri.Atan.zboxes`), that `(R - ε)²·(1 - v) ≤ 1 ≤ (R + ε)²·(1 - v)` and `R + ε ≥ 0` on
`[0, 1/4]` for `ε = 3·2^-59`, so that `|T'(z) - 1/√(1 - z²)| ≤ ε`; `Mathri.Atan.F64.P0.SqApprox`
integrates it. Nothing here is trusted: the fit only has to pass the check. The two costly checks are
modules of their own (`SqCertA`: the lower bound; `SqCertB`: the upper bound and `R + ε ≥ 0`), which
the kernel checks in parallel.

    tools/gen/atrig/synth_asin64.py            # writes Mathri/Atan/F64/P0/SqData.lean, SqCertA.lean, SqCertB.lean
"""
import os
import struct
from fractions import Fraction as F

import mpmath as mp

import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
from leanmod import as_module

ROOT = os.path.abspath(os.path.join(__file__, '../../../..'))
DIR = os.path.join(ROOT, 'Mathri', 'Atan', 'F64', 'P0')
# the certificate modules and their checks
CERTS = {'SqCertA': ('A',), 'SqCertB': ('B', 'C')}

N = 14          # the degree of R: P has N coefficients
EPS = F(3, 2 ** 59)
RS = 60         # R's coefficients times 2^RS are integers
# The boxes of each check: [2i, 2i + 2]/2^M, i < NB, cover [0, 1/4] (2·NB = 2^(M-2)).
BOXES = {'A': (10, 128), 'B': (10, 128), 'C': (3, 1)}

mp.mp.dps = 50
L = mp.mpf(1) / 4


def g(v):
    """((1 - v)^(-1/2) - 1 - v/2)/v², its series near 0."""
    if v < mp.mpf('1e-12'):
        return sum(mp.binomial(2 * k, k) / mp.mpf(4) ** k * v ** (k - 2) for k in range(2, 12))
    return ((1 - v) ** mp.mpf(-0.5) - 1 - v / 2) / v ** 2


def remez(deg, iters=25, grid=2000):
    """`S` of degree `deg` minimizing `max |v²·(S(v) - g(v))|` on `[0, 1/4]`."""
    n = deg + 2
    xs = [L / 2 * (1 - mp.cos(mp.pi * i / (n - 1))) for i in range(n)]
    pts = [L * i / grid for i in range(grid + 1)]
    gs = [g(x) for x in pts]
    c = None
    for _ in range(iters):
        A = mp.matrix(n, n)
        b = mp.matrix(n, 1)
        for i, x in enumerate(xs):
            w = x ** 2 if x > 0 else mp.mpf('1e-30')
            for j in range(deg + 1):
                A[i, j] = w * x ** j
            A[i, deg + 1] = (-1) ** i
            b[i] = w * g(x)
        sol = mp.lu_solve(A, b)
        c = [sol[j] for j in range(deg + 1)]
        vals = [x ** 2 * (sum(c[j] * x ** j for j in range(deg + 1)) - gx) for x, gx in zip(pts, gs)]
        sel = []
        for i, v in enumerate(vals):
            ext = i in (0, grid) or (vals[i] - vals[i - 1]) * (vals[i + 1] - vals[i]) <= 0
            if not ext:
                continue
            if sel and (sel[-1][1] > 0) == (v > 0):
                if abs(v) > abs(sel[-1][1]):
                    sel[-1] = (pts[i], v)
            else:
                sel.append((pts[i], v))
        while len(sel) > n:
            sel.pop(0 if abs(sel[0][1]) < abs(sel[-1][1]) else -1)
        if len(sel) < n:
            break
        xs = [x for x, _ in sel]
    return c


def word(x):
    return struct.unpack('<Q', struct.pack('<d', x))[0]


def rat(f):
    q = F(f)
    return q


def zadd(p, q):
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)]


def zmul(p, q):
    r = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            r[i + j] += x * y
    return r


def zshift(j, p):
    r = []
    for x in reversed(p):
        r = zadd([x], zmul([j, 1], r)) if r else [x]
    return r


def zboxes(p, M, NB):
    s = [x * 2 ** (M * (len(p) - 1 - k)) for k, x in enumerate(p)]
    for i in range(NB):
        c = zshift(2 * i + 1, s)
        if sum(abs(y) for y in c[1:]) > c[0]:
            return False
    return True


def qlit(q):
    if q.denominator == 1:
        return f'{q.numerator}'
    e = q.denominator.bit_length() - 1
    if q.denominator == 1 << e:
        return f'{q.numerator} / 2 ^ {e}'
    return f'{q.numerator} / {q.denominator}'


def write(mod, out):
    path = os.path.join(DIR, mod + '.lean')
    text = as_module('\n'.join(out) + '\n', lean=True)
    with open(path, 'w', encoding='utf-8', newline='\n') as f:
        f.write(text)
    print('wrote', path)


def main():
    s2 = remez(N - 2)
    r = [mp.mpf(1), mp.mpf(1) / 2] + s2
    a = [r[k] / (2 * k + 1) for k in range(len(r))]
    cs = [float(x) for x in a[1:]]          # c₀ … c₁₃, rounded to nearest
    cq = [rat(x) for x in cs]
    ideal = [F(1), F(1, 6)] + cq[1:]        # a₀ … a₁₄ with a₁ = 1/6
    R = [(2 * k + 1) * ideal[k] for k in range(len(ideal))]
    RL = [int(x * 2 ** RS) for x in R]
    assert all(F(z, 2 ** RS) == x for z, x in zip(RL, R)), 'raise RS'
    e = int(EPS * 2 ** RS)
    assert F(e, 2 ** RS) == EPS
    one = 2 ** (2 * RS)
    rm, rp = zadd(RL, [-e]), zadd(RL, [e])
    pa = zadd([one], zmul(zmul(rm, rm), [-1, 1]))
    pb = zadd(zmul(zmul(rp, rp), [1, -1]), [-one])
    for nm, p in (('A', pa), ('B', pb), ('C', rp)):
        assert zboxes(p, *BOXES[nm]), f'check {nm} fails: refine the boxes or raise EPS'

    out = []
    w = out.append
    w('/-')
    w('Generated by `tools/gen/atrig/synth_asin64.py`.')
    w('Do not edit: rerun the script.')
    w('')
    w('The polynomial `P(w) = c₀ + c₁·w + … + c₁₃·w¹³` of the binary64 `asin_p0` and `acos_p0` on the')
    w('square-root reduction (`arcsin z ≈ z + z³·P(z²)`, `0 ≤ z ≤ 1/2`): the coefficient words with')
    w('their values, the coefficients `sqA` of `T(z) = Σ aₖ·z^(2k+1)` with `a₁ = 1/6` exact, the')
    w('derivative `R(v) = Σ (2k+1)·aₖ·vᵏ` times `2^60` (`sqR`), and the polynomials whose')
    w('nonnegativity on `[0, 1/4]` gives `(R - ε)²·(1 - v) ≤ 1 ≤ (R + ε)²·(1 - v)` and `0 ≤ R + ε`,')
    w('`ε = 3·2^-59` (`Mathri.Atan.zpos`), checked by the kernel in `Mathri.Atan.F64.P0.SqCertA` and')
    w('`Mathri.Atan.F64.P0.SqCertB`.')
    w('-/')
    w('import Mathri.Atan.F64.P0.SqPos')
    w('import Mathri.F64.Ops')
    w('')
    w('namespace Mathri.Atan.F64.P0.SqData')
    w('')
    w('open Mathri.F64 Mathri.Atan')
    w('')
    for i, x in enumerate(cs):
        w(f'/-- `c{i}`. -/')
        w(f'def wC{i} : Nat := 0x{word(x):016x}')
    w('')
    w('set_option maxRecDepth 10000')
    w('')
    for i, q in enumerate(cq):
        w(f'theorem c{i}_spec : Fin64 (d64 wC{i}) ∧ val (d64 wC{i}) = (({qlit(q)} : ℚ) : ℝ) :=')
        w(f'  of_decodes (w := wC{i}) (q := {qlit(q)}) (by decide +kernel)')
    w('')
    w('/-- The coefficients `c₁ … c₁₃` of `P`, shared by `sqP` and `sqA`. -/')
    w('def sqT : List ℚ := [' + ',\n  '.join(qlit(q) for q in cq[1:]) + ']')
    w('')
    w('/-- The coefficients `c₀ … c₁₃` of `P`. -/')
    w(f'def sqP : List ℚ := {qlit(cq[0])} :: sqT')
    w('')
    w('/-- `a₀ … a₁₄`: `1`, `1/6`, `c₁ … c₁₃`. -/')
    w('def sqA : List ℚ := 1 :: 1 / 6 :: sqT')
    w('')
    w('/-- `2^60·(2k+1)·aₖ`. -/')
    w('def sqR : List ℤ := [' + ',\n  '.join(str(z) for z in RL) + ']')
    w('')
    w(f'/-- `ε·2^60`. -/')
    w(f'def sqE : ℤ := {e}')
    w('')
    w('/-- `2^120·(1 - (R - ε)²·(1 - v))`. -/')
    w('def sqPA : List ℤ := zadd [2 ^ 120] (zmul (zmul (zadd sqR [-sqE]) (zadd sqR [-sqE])) [-1, 1])')
    w('')
    w('/-- `2^120·((R + ε)²·(1 - v) - 1)`. -/')
    w('def sqPB : List ℤ := zadd (zmul (zmul (zadd sqR [sqE]) (zadd sqR [sqE])) [1, -1]) [-(2 ^ 120)]')
    w('')
    w('/-- `2^60·(R + ε)`. -/')
    w('def sqPC : List ℤ := zadd sqR [sqE]')
    w('')
    w('end Mathri.Atan.F64.P0.SqData')
    write('SqData', out)
    what = {'A': '`(R - ε)²·(1 - v) ≤ 1`', 'B': '`1 ≤ (R + ε)²·(1 - v)`', 'C': '`0 ≤ R + ε`'}
    for mod, nms in CERTS.items():
        out = []
        w = out.append
        w('/-')
        w('Generated by `tools/gen/atrig/synth_asin64.py`.')
        w('Do not edit: rerun the script.')
        w('')
        w('The kernel check of ' + ' and '.join(what[nm] for nm in nms) +
          ' on `[0, 1/4]` for the polynomial of')
        w('the binary64 `asin_p0` and `acos_p0` (`Mathri.Atan.F64.P0.SqData`), by boxes')
        w('(`Mathri.Atan.zboxes`).')
        w('-/')
        w('import Mathri.Atan.F64.P0.SqData')
        w('')
        w(f'namespace Mathri.Atan.F64.P0.{mod}')
        w('')
        w('open Mathri.Atan Mathri.Atan.F64.P0.SqData')
        w('')
        for nm in nms:
            m, nb = BOXES[nm]
            w(f'theorem sqP{nm}_ok : zboxes (zscale {m} sqP{nm}) {nb} = true := by decide +kernel')
        w('')
        w(f'end Mathri.Atan.F64.P0.{mod}')
        write(mod, out)
    print('coefficients', [x.hex() for x in cs])


if __name__ == '__main__':
    main()
