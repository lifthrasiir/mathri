#!/usr/bin/env python3
"""Write `Mathri/Special/Sinmx/Data.lean`, the polynomials of `sinmxf` and `sinmx` (docs/sinmx.md),
interpolated at the roots of a Chebyshev polynomial and rounded, all in `z = x^2`:

* `polyU z`, degree 5, near `(sin x - x)/x^3` for `z <= 99/10`, a little past `pi^2` (binary32);
* `polyD z = (c0h + c0l) + c1 z + z^2 polyQ z`, degree 9, near `(sin x - x)/x^3` for `z <= 4`
  (binary64); `c0h + c0l` is `-1/6` in double-double, `c1` is `1/120` rounded, `c1 = c1h + c1l` with 25
  bits in `c1h`, and the shift of the FMA-free program with its constant.

The checks, by `Mathri.Poly.supLe`, are against the Taylor polynomial `tay` of degree 10 of `(sin x - x)/x^3`.

    .venv/bin/python tools/gen/trig/gen_sinmx.py
"""
import os
import struct
import sys
from fractions import Fraction as F
from math import comb, factorial, lcm

import mpmath as mp

import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
from leanmod import as_module  # noqa: E402

ROOT = os.path.abspath(os.path.join(__file__, '../../../..'))
mp.mp.prec = 400
TAY = [F((-1) ** (n + 1), factorial(2 * n + 3)) for n in range(11)]


def word(x):
    return struct.unpack('<Q', struct.pack('<d', x))[0]


def mpq(x):
    return mp.mpf(x.numerator) / x.denominator


def lean_q(x):
    return f'({x.numerator} / {x.denominator} : ℝ)'


def series(z):
    """`(sin x - x)/x^3`."""
    return mp.fsum((-1) ** (n + 1) * z ** n / mp.factorial(2 * n + 3) for n in range(60))


def cheb(g, b, n):
    """`n` coefficients of the interpolant of `g` on `[0, b]`, as doubles."""
    xs = [b / 2 * (1 + mp.cos(mp.pi * (2 * k + 1) / (2 * n))) for k in range(n)]
    a, r = mp.matrix(n, n), mp.matrix(n, 1)
    for i, x in enumerate(xs):
        for j in range(n):
            a[i, j] = x ** j
        r[i] = g(x)
    return [float(v) for v in mp.lu_solve(a, r)]


def const(name, x, note=None):
    fr = F(x)
    return (f'/-- `{float.hex(x)}`{"" if note is None else ": " + note}. -/\n'
            f'def w{name} : Nat := 0x{word(x):016x}\ndef q{name} : ℚ := {fr.numerator} / {fr.denominator}\n'
            f'theorem q{name}_ok : decodes w{name} q{name} = true := by decide +kernel\n')


def check(name, poly, unf, coeffs, b, target, bound, doc):
    """`|poly z - target z| <= bound` on `[0, b]`: the difference in `y`, `z = b/2 (1 + y)`, times the common
    denominator is a polynomial with integer coefficients, which `Mathri.Poly.supLe` bounds."""
    n = max(len(coeffs), len(target))
    d = [(coeffs[i] if i < len(coeffs) else F(0)) - (target[i] if i < len(target) else F(0)) for i in range(n)]
    m = max(abs(mp.polyval([mpq(x) for x in d[::-1]], mpq(b) * k / 1000)) for k in range(1001))
    print(name, mp.nstr(mp.log(m, 2), 6), 'bound 2^-%d' % bound)
    assert m < mp.mpf(2) ** -bound
    c = b / 2
    e = [sum(d[i] * c ** i * comb(i, j) for i in range(j, n)) for j in range(n)]
    den = lcm(*(x.denominator for x in e))
    ints = [int(x * den) for x in e]
    lst = '[' + ', '.join(map(str, ints)) + ']'
    tgt = 'tay z'
    return f'''
private def {name}L : List ℤ := {lst}

private theorem {name}_eq (y : ℝ) : ({poly} ({lean_q(c)} * (1 + y)) - {tgt.replace('z', f'({lean_q(c)} * (1 + y))')}) * {den} =
    Poly.ev {name}L y := by
  simp only [{name}L, Poly.ev]
  unfold {poly} tay {unf}; push_cast; ring

private theorem {name}_sup : Poly.supLe {name}L {den // 2 ** bound} = true := by decide +kernel

/-- {doc} -/
theorem {name} {{z : ℝ}} (h0 : 0 ≤ z) (h1 : z ≤ {b.numerator} / {b.denominator}) :
    |{poly} z - {tgt}| ≤ 1 / 2 ^ {bound} := by
  have h := Poly.supLe_spec {name}_sup (x := z / {lean_q(c)} - 1) (by
    rw [abs_le]; constructor <;> linarith only [h0, h1])
  rw [← {name}_eq, show {lean_q(c)} * (1 + (z / {lean_q(c)} - 1)) = z by ring, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < {den})] at h
  have k : (({den // 2 ** bound} : ℕ) : ℝ) ≤ 1 / 2 ^ {bound} * {den} := by norm_num
  exact le_of_mul_le_mul_right (h.trans k) (by norm_num : (0 : ℝ) < {den})
'''


def sums(names, start=0):
    return ' + '.join(f'(q{n} : ℝ)' + ('' if i + start == 0 else f' * z ^ {i + start}') for i, n in enumerate(names))


def main():
    out = ''
    # binary32
    bu, bd = F(99, 10), F(4)
    cu = cheb(series, mpq(bu), 6)
    nu = [f'U{i}' for i in range(6)]
    out += '\n/-! ## `(sin x - x)/x³` in binary32 -/\n\n' + ''.join(const(n, c) for n, c in zip(nu, cu))
    out += const('IP', float(1 / (2 * mp.pi)), '`1/(2π)`') + const('TP', float(2 * mp.pi), '`2π`')
    out += const('Sh', 1.5 * 2.0 ** 52, 'the shift that rounds to an integer')
    out += f'\n/-- Near `(sin x - x)/x³`, `z = x²`. -/\nnoncomputable def polyU (z : ℝ) : ℝ := {sums(nu)}\n'
    out += check('polyU_tay', 'polyU', ' '.join('q' + n for n in nu), [F(c) for c in cu], bu, TAY, 31,
                 '**`polyU`** against the Taylor polynomial.')
    # binary64
    c0h = float(-mp.mpf(1) / 6)
    c0l = float(-mp.mpf(1) / 6 - mp.mpf(c0h))
    c1 = float(mp.mpf(1) / 120)
    c1h = struct.unpack('<d', struct.pack('<Q', (word(c1) + (1 << 27)) >> 28 << 28))[0]
    c1l = c1 - c1h
    assert F(c1h) + F(c1l) == F(c1)
    q = cheb(lambda z: (series(z) - mp.mpf(c0h) - mp.mpf(c0l) - mp.mpf(c1) * z) / z ** 2, mpq(bd), 8)
    nq = [f'Q{i}' for i in range(8)]
    m = 1.5 * 2.0 ** 39
    c0r = round(-2 ** 13 / 6) / 2 ** 13
    out += '\n/-! ## `(sin x - x)/x³` in binary64 -/\n\n'
    out += const('C0h', c0h) + const('C0l', c0l, '`c0h + c0l = -1/6` to 107 bits') + const('C1', c1)
    out += const('C1h', c1h, 'the head of `c1`, 25 bits') + const('C1l', c1l, '`c1 - c1h`')
    out += const('M', m, 'the shift that rounds to a multiple of `2^-13`')
    out += const('Mc', m + c0r, 'the shift, with `-1/6` to 13 bits')
    out += ''.join(const(n, c) for n, c in zip(nq, q))
    out += 'theorem c1_split : (qC1h : ℝ) + qC1l = qC1 := by unfold qC1h qC1l qC1; norm_num\n'
    out += f'\n/-- `polyD` from its `z²` on. -/\nnoncomputable def polyQ (z : ℝ) : ℝ := {sums(nq)}\n'
    out += ('\n/-- Near `(sin x - x)/x³`, `z = x²`. -/\nnoncomputable def polyD (z : ℝ) : ℝ := '
            '(qC0h : ℝ) + qC0l + qC1 * z + z ^ 2 * polyQ z\n')
    out += check('polyD_tay', 'polyD', 'polyQ qC0h qC0l qC1 ' + ' '.join('q' + n for n in nq),
                 [F(c0h) + F(c0l), F(c1)] + [F(c) for c in q], bd, TAY, 59,
                 '**`polyD`** against the Taylor polynomial.')
    tay = ' + '.join((f'{lean_q(c)}' + ('' if i == 0 else f' * z ^ {i}')) for i, c in enumerate(TAY))
    text = f'''/-
Generated by `tools/gen/trig/gen_sinmx.py`; do not edit.

The polynomials of `sinmxf` and `sinmx` (docs/sinmx.md), in `z = x²`, and their distance to the Taylor
polynomial `tay` of `(sin x - x)/x³`, checked by
`Mathri.Poly.supLe`.
-/
import Mathri.F64.Ops
import Mathri.Real.PolyBound

namespace Mathri.Special.Sinmx.Data

open Mathri.F64

/-- The Taylor polynomial of `(sin x - x)/x³` in `z = x²`. -/
noncomputable def tay (z : ℝ) : ℝ := {tay}
{out}
end Mathri.Special.Sinmx.Data
'''
    path = os.path.join(ROOT, 'Mathri/Special/Sinmx/Data.lean')
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'w', encoding='utf-8', newline='\n') as f:
        f.write(as_module(text))
    print('wrote', path)


if __name__ == '__main__':
    main()
