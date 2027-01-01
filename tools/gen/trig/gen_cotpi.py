#!/usr/bin/env python3
"""Write `Mathri/Special/Cotpi/Data.lean`, the constants of `cotpif` and `cotpi` (docs/cotpi.md):

* `polyQ z`, degree 7, near `t cot(pi t)/(1/4 - z)`, `z = t^2 <= 1/4`, interpolated at the roots of a Chebyshev
  polynomial and rounded, with three checks by `Mathri.Poly.supLe` against the Taylor polynomials
  `sT z ~ sin(p t)/t` and `cT z ~ cos(p t)`, `p` a rational near `pi`: `(1/4 - z) polyQ z sT z ~ cT z` for
  `z <= 1/16`, and, with `a = 1/2 - |t|`, `(1 - a) polyQ((1/2 - a)^2) cT(a^2) ~ (1/2 - a) sT(a^2)` for `a <= 1/8`
  and `1/8 <= a <= 1/4`;
* `1/pi` in double-double and the powers of two of the binary64 path below `2^-60`.

    .venv/bin/python tools/gen/trig/gen_cotpi.py
"""
import os
import sys
from fractions import Fraction as F
from math import comb, factorial, lcm

import mpmath as mp

import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
from gen_sinmx import ROOT, cheb, const, lean_q, mpq, sums  # noqa: E402
from leanmod import as_module  # noqa: E402

P = F(312689, 99532)
ST = [F((-1) ** k, factorial(2 * k + 1)) * P ** (2 * k + 1) for k in range(6)]
CT = [F((-1) ** k, factorial(2 * k)) * P ** (2 * k) for k in range(7)]
UNIT = 2 ** 40


def g(z):
    """`t cot(pi t)/(1/4 - z)`, off its removable points."""
    t = mp.sqrt(z)
    return t * mp.cot(mp.pi * t) / (mp.mpf(1) / 4 - z)


def mul(a, b):
    r = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r


def sub(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else F(0)) - (b[i] if i < len(b) else F(0)) for i in range(n)]


def compose(a, b):
    r = [F(0)]
    for c in reversed(a):
        r = sub(mul(r, b), [-c])
    return r


def cheb_sum(e):
    """The sum of the absolute Chebyshev coefficients of `sum e_j y^j`: what `supLe` finds."""
    n = len(e)
    c = [F(0)] * n
    for j, x in enumerate(e):
        for i in range(j // 2 + 1):
            k = j - 2 * i
            c[k] += x * F(2 * comb(j, i), 2 ** j) / (2 if k == 0 else 1)
    return sum(map(abs, c))


def check(name, v, expr, unf, d, lo, hi, doc):
    """`|expr v| <= n/2^36` on `[lo, hi]`, `expr` the polynomial `d`."""
    mid, rad = (lo + hi) / 2, (hi - lo) / 2
    e = compose(d, [mid, rad])
    s = cheb_sum(e)
    n = -(-s * UNIT * 1001 // 1000)
    print(name, 'at most 2^%s' % mp.nstr(mp.log(mpq(s), 2), 6), 'bound', n, '/ 2^40')
    den = lcm(*(x.denominator for x in e))
    lst = '[' + ', '.join(str(int(x * den)) for x in e) + ']'
    at = f'({lean_q(mid)} + {lean_q(rad)} * y)'
    sup = n * den // UNIT
    return f'''
private def {name}L : List ℤ := {lst}

private theorem {name}_eq (y : ℝ) : ({expr(at)}) * {den} = Poly.ev {name}L y := by
  simp only [{name}L, Poly.ev]
  unfold {unf}; push_cast; ring

private theorem {name}_sup : Poly.supLe {name}L {sup} = true := by decide +kernel

/-- {doc} -/
theorem {name} {{{v} : ℝ}} (h0 : {lo} ≤ {v}) (h1 : {v} ≤ {hi}) : |{expr(v)}| ≤ {n} / 2 ^ 40 := by
  have h := Poly.supLe_spec {name}_sup (x := ({v} - {lean_q(mid)}) / {lean_q(rad)}) (by
    rw [abs_le]; constructor <;> linarith only [h0, h1])
  rw [← {name}_eq, show {lean_q(mid)} + {lean_q(rad)} * (({v} - {lean_q(mid)}) / {lean_q(rad)}) = {v} by ring, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < {den})] at h
  have k : (({sup} : ℕ) : ℝ) ≤ {n} / 2 ^ 40 * {den} := by norm_num
  exact le_of_mul_le_mul_right (h.trans k) (by norm_num : (0 : ℝ) < {den})
'''


def main():
    q = cheb(g, mp.mpf(1) / 4, 8)
    fq = [F(c) for c in q]
    nq = [f'Q{i}' for i in range(8)]
    out = '\n/-! ## binary32 -/\n\n' + ''.join(const(n, c) for n, c in zip(nq, q))
    out += const('Qu', 0.25) + const('Sh', 1.5 * 2.0 ** 52, 'the shift that rounds to an integer')
    out += f'\n/-- Near `t·cot(πt)/(1/4 - z)`, `z = t²`. -/\nnoncomputable def polyQ (z : ℝ) : ℝ := {sums(nq)}\n'
    out += f'\n/-- Near `π`. -/\nnoncomputable def piQ : ℝ := {P.numerator} / {P.denominator}\n'
    out += ('\n/-- The Taylor polynomial of `sin(piQ·t)/t` in `z = t²`. -/\nnoncomputable def sT (z : ℝ) : ℝ := ' +
            ' + '.join(f'{lean_q(c)} * z ^ {i}' for i, c in enumerate(ST)) + '\n')
    out += ('\n/-- The Taylor polynomial of `cos(piQ·t)` in `z = t²`. -/\nnoncomputable def cT (z : ℝ) : ℝ := ' +
            ' + '.join(f'{lean_q(c)} * z ^ {i}' for i, c in enumerate(CT)) + '\n')
    unf = 'polyQ sT cT ' + ' '.join('q' + n for n in nq)
    dz = sub(mul(mul([F(1, 4), F(-1)], fq), ST), CT)
    out += check('polyQ_near', 'z', lambda z: f'(1 / 4 - {z}) * polyQ {z} * sT {z} - cT {z}', unf, dz, F(0), F(1, 16),
                 '**`polyQ`** for `|t| ≤ 1/4`.')
    h = [F(1, 2), F(-1)]
    a2 = [F(0), F(0), F(1)]
    da = sub(mul(mul([F(1), F(-1)], compose(fq, mul(h, h))), compose(CT, a2)), mul(h, compose(ST, a2)))

    def far(a):
        return f'(1 - {a}) * polyQ ((1 / 2 - {a}) ^ 2) * cT ({a} ^ 2) - (1 / 2 - {a}) * sT ({a} ^ 2)'
    out += check('polyQ_mid', 'a', far, unf, da, F(1, 8), F(1, 4), '**`polyQ`** for `1/4 ≤ |t| ≤ 3/8`.')
    out += check('polyQ_far', 'a', far, unf, da, F(0), F(1, 8), '**`polyQ`** for `3/8 ≤ |t| ≤ 1/2`.')
    ih = float(1 / mp.pi)
    il = float(1 / mp.pi - mp.mpf(ih))
    out += '\n/-! ## binary64 -/\n\n' + const('Ih', ih) + const('Il', il, '`Ih + Il` is `1/π` to 107 bits')
    out += const('Up', 2.0 ** 542, '`2^542`')
    text = f'''/-
Generated by `tools/gen/trig/gen_cotpi.py`; do not edit.

The constants of `cotpif` and `cotpi` (docs/cotpi.md), and the distance of `polyQ` to `t·cot(πt)/(1/4 - t²)`,
in terms of the Taylor polynomials `sT` and `cT` of the sine and the cosine, checked by `Mathri.Poly.supLe`.
-/
import Mathri.F64.Ops
import Mathri.Real.PolyBound

namespace Mathri.Special.Cotpi.Data

open Mathri.F64
{out}
end Mathri.Special.Cotpi.Data
'''
    path = os.path.join(ROOT, 'Mathri/Special/Cotpi/Data.lean')
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'w', encoding='utf-8', newline='\n') as f:
        f.write(as_module(text))
    print('wrote', path)


if __name__ == '__main__':
    main()
