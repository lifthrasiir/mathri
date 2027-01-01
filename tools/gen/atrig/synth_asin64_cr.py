#!/usr/bin/env python3
"""Write `Mathri/Atan/F64/CR/SqData.lean`, `SqCertA.lean` and `SqCertB.lean`: the degree-17
polynomial of the binary64 `asin_cr`, `acos_cr`, `asin_in`, `acos_in` on the square-root
reduction (`arcsin z ≈ z + z³·P(z²)` on `0 ≤ z ≤ 1/2`), and the kernel check of its error.

`P(w) = (c₀h + c₀l) + (c₁h + c₁l)·w + (c₂h + c₂l)·w² + c₃·w³ + … + c₁₇·w¹⁷` has double-double
leading terms (`c₀h + c₀l ≈ 1/6`, `c₁h + c₁l`, `c₂h + c₂l`) and binary64 tail `c₃ … c₁₇`.
With `a₀ = 1`, `a₁ = 1/6` exact, `a₂ = c₁h + c₁l`, `a₃ = c₂h + c₂l`, and `aₖ = cₖ₋₁` above,
`T(z) = Σ aₖ·z^(2k+1)` has `T'(z) = R(z²)`, `R(v) = Σ (2k+1)·aₖ·vᵏ`. The certificate modules
check by `decide +kernel` on integers (`Mathri.Atan.zboxes`) that
`(R - ε)²·(1 - v) ≤ 1 ≤ (R + ε)²·(1 - v)` and `0 ≤ R + ε` on `[0, 1/4]` for `ε = 2^-70`.

    tools/gen/atrig/synth_asin64_cr.py
"""
import math
import os
import struct
from decimal import Decimal as D, getcontext
from fractions import Fraction as F

import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
from leanmod import as_module

getcontext().prec = 80

ROOT = os.path.abspath(os.path.join(__file__, '../../../..'))
DIR = os.path.join(ROOT, 'Mathri', 'Atan', 'F64', 'CR')
CERTS = {'SqCertA': ('A',), 'SqCertB': ('B', 'C')}

N = 18          # degree of R: P has 18 coefficients c₀ … c₁₇
EPS = F(1, 2 ** 68)
RS = 76         # R's coefficients times 2^RS are integers
BOXES = {'A': (11, 256), 'B': (11, 256), 'C': (3, 1)}

L = D(1) / D(4)


def d_invsqrt1m(v):
    return D(1) / (D(1) - v).sqrt()


def g(v):
    """((1 - v)^(-1/2) - 1 - v/2)/v², using series near 0."""
    if v < D('1e-12'):
        s = D(0)
        for k in range(2, 20):
            p = D(1) if k == 2 else (v ** (k - 2))
            s += D(math.comb(2 * k, k)) / (D(4) ** k) * p
        return s
    return (d_invsqrt1m(v) - D(1) - v / D(2)) / (v * v)


def solve_linear(A, b):
    """Gaussian elimination with partial pivoting on Decimal lists."""
    n = len(b)
    M = [row[:] + [b[i]] for i, row in enumerate(A)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(M[r][col]))
        M[col], M[piv] = M[piv], M[col]
        d = M[col][col]
        for j in range(col, n + 1):
            M[col][j] /= d
        for r in range(n):
            if r == col:
                continue
            f = M[r][col]
            if f != 0:
                for j in range(col, n + 1):
                    M[r][j] -= f * M[col][j]
    return [M[i][n] for i in range(n)]


def remez(deg, iters=25, grid=1500):
    """`S` of degree `deg` minimizing `max |v²·(S(v) - g(v))|` on `[0, 1/4]`."""
    n = deg + 2
    xs = [L / D(2) * (D(1) - D(str(math.cos(math.pi * i / (n - 1))))) for i in range(n)]
    pts = [L * D(i) / D(grid) for i in range(grid + 1)]
    gs = [g(x) for x in pts]
    c = None
    for _ in range(iters):
        A = []
        b = []
        for i, x in enumerate(xs):
            w = x * x if x > 0 else D('1e-40')
            row = [w * (D(1) if j == 0 else x ** j) for j in range(deg + 1)] + [D((-1) ** i)]
            A.append(row)
            b.append(w * g(x))
        sol = solve_linear(A, b)
        c = sol[:deg + 1]
        vals = []
        for x, gx in zip(pts, gs):
            s = D(0)
            for cj in reversed(c):
                s = s * x + cj
            vals.append(x * x * (s - gx))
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
    return F(f)


def dd_quant(x, bits=RS):
    """Split Decimal `x` into `(hi, lo)` binary64 pair with `lo` quantized to `2^-bits`."""
    hi = float(x)
    hi_f = rat(hi)
    rem = x - D(hi_f.numerator) / D(hi_f.denominator)
    q = int((rem * D(1 << bits)).to_integral_value())
    lo = float(F(q, 1 << bits))
    assert rat(lo) == F(q, 1 << bits), 'lo not exact binary64'
    return hi, lo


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
    r = [D(1), D(1) / D(2)] + s2
    a = [r[k] / D(2 * k + 1) for k in range(len(r))]

    # c0 = 1/6 as full double-double (exact 1/6 in ideal)
    c0h = float(D(1) / D(6))
    c0h_f = rat(c0h)
    c0l = float(D(1) / D(6) - D(c0h_f.numerator) / D(c0h_f.denominator))
    # c1, c2 as double-doubles quantized to 2^-RS
    c1h, c1l = dd_quant(a[2], RS)
    c2h, c2l = dd_quant(a[3], RS)
    # c3..c17 as binary64
    ctail = [float(x) for x in a[4:]]

    ideal = [F(1), F(1, 6), rat(c1h) + rat(c1l), rat(c2h) + rat(c2l)] + [rat(x) for x in ctail]
    R = [(2 * k + 1) * ideal[k] for k in range(len(ideal))]
    Rd = [D(x.numerator) / D(x.denominator) for x in R]
    max_err = D(0)
    for i in range(1001):
        v = D(i) / D(4000)
        rv = D(0)
        for ck in reversed(Rd):
            rv = rv * v + ck
        err = abs(rv - d_invsqrt1m(v))
        if err > max_err:
            max_err = err
    print(f'max |R(v) - (1-v)^(-1/2)| = {float(max_err):.3e} (2^{math.log2(float(max_err)):.2f}), EPS = 2^-68 ({float(EPS):.3e})')

    RL = [int(x * 2 ** RS) for x in R]
    assert all(F(z, 2 ** RS) == x for z, x in zip(RL, R)), 'raise RS'
    e = int(EPS * 2 ** RS)
    assert F(e, 2 ** RS) == EPS
    one = 2 ** (2 * RS)
    rm, rp = zadd(RL, [-e]), zadd(RL, [e])
    pa = zadd([one], zmul(zmul(rm, rm), [-1, 1]))
    pb = zadd(zmul(zmul(rp, rp), [1, -1]), [-one])

    for nm, p in (('A', pa), ('B', pb), ('C', rp)):
        if nm == 'C':
            assert zboxes(p, *BOXES[nm]), f'check {nm} fails'
        else:
            for M in range(8, 14):
                NB = 1 << (M - 3)
                if zboxes(p, M, NB):
                    BOXES[nm] = (M, NB)
                    print(f'check {nm} passes at M={M}, NB={NB}')
                    break
            else:
                raise AssertionError(f'check {nm} failed up to M=13')

    qs = [float((k + 1) * float(ideal[k + 1])) for k in range(6)]

    out = []
    w = out.append
    w('/-')
    w('Generated by `tools/gen/atrig/synth_asin64_cr.py`.')
    w('Do not edit: rerun the script.')
    w('')
    w('The degree-17 polynomial `P(w) = (c₀h + c₀l) + (c₁h + c₁l)·w + (c₂h + c₂l)·w² + c₃·w³ + … + c₁₇·w¹⁷`')
    w('of the binary64 `asin_cr`, `acos_cr`, `asin_in`, `acos_in` on the square-root reduction')
    w('(`arcsin z ≈ z + z³·P(z²)`, `0 ≤ z ≤ 1/2`), and the polynomials whose nonnegativity on `[0, 1/4]`')
    w('gives `(R - ε)²·(1 - v) ≤ 1 ≤ (R + ε)²·(1 - v)` and `0 ≤ R + ε`, `ε = 2^-68` (`Mathri.Atan.zpos`),')
    w('checked by the kernel in `Mathri.Atan.F64.CR.SqCertA` and `Mathri.Atan.F64.CR.SqCertB`.')
    w('-/')
    w('import Mathri.Atan.F64.P0.SqPos')
    w('import Mathri.F64.Ops')
    w('')
    w('namespace Mathri.Atan.F64.CR.SqData')
    w('')
    w('open Mathri.F64 Mathri.Atan')
    w('')
    dd_pairs = [('C0h', c0h), ('C0l', c0l), ('C1h', c1h), ('C1l', c1l), ('C2h', c2h), ('C2l', c2l)]
    for nm, x in dd_pairs:
        w(f'/-- `{nm}`. -/')
        w(f'def w{nm} : Nat := 0x{word(x):016x}')
    for i, x in enumerate(ctail, start=3):
        w(f'/-- `c{i}`. -/')
        w(f'def wC{i} : Nat := 0x{word(x):016x}')
    for i, x in enumerate(qs):
        w(f'/-- `q{i} = {i+1}·c{i}` for the `wl` derivative correction. -/')
        w(f'def wQ{i} : Nat := 0x{word(x):016x}')
    w('')
    w('set_option maxRecDepth 10000')
    w('')
    for nm, x in dd_pairs:
        q = rat(x)
        w(f'theorem {nm.lower()}_spec : Fin64 (d64 w{nm}) ∧ val (d64 w{nm}) = (({qlit(q)} : ℚ) : ℝ) :=')
        w(f'  of_decodes (w := w{nm}) (q := {qlit(q)}) (by decide +kernel)')
    for i, x in enumerate(ctail, start=3):
        q = rat(x)
        w(f'theorem c{i}_spec : Fin64 (d64 wC{i}) ∧ val (d64 wC{i}) = (({qlit(q)} : ℚ) : ℝ) :=')
        w(f'  of_decodes (w := wC{i}) (q := {qlit(q)}) (by decide +kernel)')
    for i, x in enumerate(qs):
        q = rat(x)
        w(f'theorem q{i}_spec : Fin64 (d64 wQ{i}) ∧ val (d64 wQ{i}) = (({qlit(q)} : ℚ) : ℝ) :=')
        w(f'  of_decodes (w := wQ{i}) (q := {qlit(q)}) (by decide +kernel)')
    w('')
    w('/-- The tail coefficients `c₃ … c₁₇` of `P`. -/')
    w('def sqCrTail : List ℚ := [' + ',\n  '.join(qlit(rat(x)) for x in ctail) + ']')
    w('')
    w('/-- The coefficients `c₁ … c₁₇` of `P` (with `c₁ = c1h + c1l`, `c₂ = c2h + c2l`). -/')
    w(f'def sqCrT : List ℚ := ({qlit(rat(c1h) + rat(c1l))}) :: ({qlit(rat(c2h) + rat(c2l))}) :: sqCrTail')
    w('')
    w('/-- The coefficients `c₀ … c₁₇` of `P` (`c₀ = c0h + c0l`). -/')
    w(f'def sqCrP : List ℚ := ({qlit(rat(c0h) + rat(c0l))}) :: sqCrT')
    w('')
    w('/-- `a₀ … a₁₈`: `1`, `1/6`, `c₁ … c₁₇`. -/')
    w('def sqCrA : List ℚ := 1 :: 1 / 6 :: sqCrT')
    w('')
    w('/-- `q₀ … q₅` for `wl` derivative correction. -/')
    w('def sqCrQ : List ℚ := [' + ',\n  '.join(qlit(rat(x)) for x in qs) + ']')
    w('')
    w(f'/-- `2^{RS}·(2k+1)·aₖ`. -/')
    w('def sqCrR : List ℤ := [' + ',\n  '.join(str(z) for z in RL) + ']')
    w('')
    w(f'/-- `ε·2^{RS}`. -/')
    w(f'def sqCrE : ℤ := {e}')
    w('')
    w(f'/-- `2^{2*RS}·(1 - (R - ε)²·(1 - v))`. -/')
    w(f'def sqCrPA : List ℤ := zadd [2 ^ {2*RS}] (zmul (zmul (zadd sqCrR [-sqCrE]) (zadd sqCrR [-sqCrE])) [-1, 1])')
    w('')
    w(f'/-- `2^{2*RS}·((R + ε)²·(1 - v) - 1)`. -/')
    w(f'def sqCrPB : List ℤ := zadd (zmul (zmul (zadd sqCrR [sqCrE]) (zadd sqCrR [sqCrE])) [1, -1]) [-(2 ^ {2*RS})]')
    w('')
    w(f'/-- `2^{RS}·(R + ε)`. -/')
    w('def sqCrPC : List ℤ := zadd sqCrR [sqCrE]')
    w('')
    w('end Mathri.Atan.F64.CR.SqData')
    write('SqData', out)

    what = {'A': '`(R - ε)²·(1 - v) ≤ 1`', 'B': '`1 ≤ (R + ε)²·(1 - v)`', 'C': '`0 ≤ R + ε`'}
    for mod, nms in CERTS.items():
        out = []
        w = out.append
        w('/-')
        w('Generated by `tools/gen/atrig/synth_asin64_cr.py`.')
        w('Do not edit: rerun the script.')
        w('')
        w('The kernel check of ' + ' and '.join(what[nm] for nm in nms) +
          ' on `[0, 1/4]` for the polynomial of')
        w('the binary64 `asin_cr`, `acos_cr`, `asin_in`, `acos_in` (`Mathri.Atan.F64.CR.SqData`),')
        w('by boxes (`Mathri.Atan.zboxes`).')
        w('-/')
        w('import Mathri.Atan.F64.CR.SqData')
        w('')
        w(f'namespace Mathri.Atan.F64.CR.{mod}')
        w('')
        w('open Mathri.Atan Mathri.Atan.F64.CR.SqData')
        w('')
        for nm in nms:
            m, nb = BOXES[nm]
            w(f'theorem sqCrP{nm}_ok : zboxes (zscale {m} sqCrP{nm}) {nb} = true := by decide +kernel')
        w('')
        w(f'end Mathri.Atan.F64.CR.{mod}')
        write(mod, out)


if __name__ == '__main__':
    main()
