#!/usr/bin/env python3
"""Generate the tables and the certificates of the binary32 and binary64 kernels of `erfinv`, `erfcinv` and
`ndtri` (`Mathri.Special.Erfinv.F32.Row.Fn`, `Mathri.Special.Erfinv.F64.Row.Fn`, docs/erfinv.md):
`Mathri/Special/Erfinv/Cert/*.lean`, and `Data.lean`, `Cert.lean` and `Cert/*.lean` in `.../F32/Row`, `.../F64/Row`.

    .venv/bin/python tools/gen/erf/gen_erfinv_rows.py

A table has 256 rows, each the Chebyshev interpolation on its cell, of degree 7 (binary32) or 9 (binary64), and 6
for the rows of z^2. By their cells (the row of a tail in the binary64 table is the cell's number less 16):

* the cells 0 ... 183: erfc^-1(u), 8 to each binade from 2^-24 to 1/2. The certificates, common to both tables,
  are Taylor polynomials of degree NQ in v = c - u, of y'' = 2 y y'^2;
* near j/128, j = 0 ... 32: G(w) = erf^-1(z)/z, w = z^2, on |w - j/128| <= 1/256. The certificate is that of the
  first binary64 kernel (`Mathri.Special.Erfinv.F64.Cert.Center`);
* the cells 223 ... 267: erfc^-1(e^-s), 8 to each binade from 14 to 768. The certificates are those of the
  first binary64 kernel's rows (`Mathri.Special.Erfinv.F64.Cert`), the same cells.
"""
import struct
import sys
from fractions import Fraction as Q
from pathlib import Path

import mpmath as mp

ROOT = Path(__file__).resolve().parents[3]
import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
from leanmod import as_module  # noqa: E402

mp.mp.prec = 300
DIR = ROOT / 'Mathri/Special/Erfinv'
MOD = 'Mathri.Special.Erfinv'
NQ, KB, PER = 20, 130, 12


def word(x):
    return struct.unpack('<Q', struct.pack('<d', float(x)))[0]


def lean(q):
    return f'{q.numerator}' if q.denominator == 1 else f'{q.numerator}/{q.denominator}'


def mq(q):
    return mp.mpf(q.numerator) / q.denominator


def fq(x, k):
    return Q(int(mp.nint(x * mp.mpf(2)**k)), 2**k)


def newton(f, y):
    for _ in range(80):
        d = f(y)
        y -= d
        if abs(d) < mp.mpf(2)**-280:
            return y
    raise ArithmeticError


def tail_s(s):
    """erfc^-1(e^-s)."""
    def f(y):
        e = mp.erfc(y)
        return -(mp.log(e) + s) * e * mp.sqrt(mp.pi) / 2 * mp.exp(y * y)
    return newton(f, mp.sqrt(max(s - mp.log(1 + mp.sqrt(s)), mp.mpf(1) / 5)))


def tail_u(u):
    return tail_s(-mp.log(u))


def center(w):
    if w == 0:
        return mp.sqrt(mp.pi) / 2
    z = mp.sqrt(w)          # imaginary for w < 0: the same power series
    y = z * mp.sqrt(mp.pi) / 2
    y = newton(lambda y: (mp.erf(y) - z) * mp.sqrt(mp.pi) / 2 * mp.exp(y * y), y)
    return mp.re(y / z)


def cheb(f, c, h, n):
    """The interpolation of f on [c - h, c + h] at n + 1 Chebyshev points, in t = x - c."""
    xs = [mp.cos(mp.pi * (2 * i + 1) / (2 * n + 2)) for i in range(n + 1)]
    d = [f(c + h * x) for x in xs]
    for j in range(1, n + 1):
        for i in range(n, j - 1, -1):
            d[i] = (d[i] - d[i - 1]) / (xs[i] - xs[i - j])
    p = [d[-1]]
    for i in range(n - 1, -1, -1):
        q = [mp.mpf(0)] + p
        for k in range(len(p)):
            q[k] -= xs[i] * p[k]
        q[0] += d[i]
        p = q
    return [a / h**k for k, a in enumerate(p)]


def cell(i):
    """The middle and the half-width of the cell i of a tail."""
    b = Q(2)**(i // 8 - 24)
    return b * (1 + Q(2 * (i % 8) + 1, 16)), b / 16


def row(n, i, us, zs, ss):
    """The n coefficients of the row i of a table: its first rows are the cells `us`, the rows from `zs` on those
    of z^2, and the rows from `ss[0]` the cells `ss[1]`."""
    if i < len(us):
        c, h = cell(us[i])
        return cheb(tail_u, mq(c), mq(h), n - 1)
    if zs <= i < zs + 33:
        return cheb(center, mp.mpf(i - zs) / 128, mp.mpf(1) / 256, 6) + [mp.mpf(0)] * (n - 7)
    if 0 <= i - ss[0] < len(ss[1]):
        c, h = cell(ss[1][i - ss[0]])
        return cheb(tail_s, mq(c), mq(h), n - 1)
    return [mp.mpf(0)] * n


def erfcx_poly(c, n):
    c = mq(c)
    a = [mp.exp(c * c) * mp.erfc(c)]
    a.append(2 * c * a[0] - 2 / mp.sqrt(mp.pi))
    for m in range(1, n):
        a.append((2 * c * a[m] + 2 * a[m - 1]) / (m + 1))
    return [fq(x, KB + 10) for x in a[:n + 1]]


def ucell(i):
    """The certificate of the cell i of u."""
    c, h = cell(i)
    r = h * (1 + Q(1, 2**20))
    y0 = tail_u(mq(c))
    y, d, yd = [y0], [mp.sqrt(mp.pi) / 2 * mp.exp(y0 * y0)], []
    for m in range(NQ):
        y.append(d[m] / (m + 1))
        yd.append(sum(y[a] * d[m - a] for a in range(m + 1)))
        d.append(2 * sum(yd[a] * d[m - a] for a in range(m + 1)) / (m + 1))
    # the k-th coefficient on a grid of 2^-KB relative to the cell: |v| < 2^(i//8 - 27)
    q = [fq(a, KB + k * (i // 8 - 27)) if KB + k * (i // 8 - 27) >= 0 else Q(int(mp.nint(a)))
         for k, a in enumerate(y)]
    e = Q(0)
    for a in reversed(q):
        e = a + r * e
    c0 = Q(round(e * 64), 64)
    X = erfcx_poly(c0, 14)
    return f'''
/-- The cell {i}. -/
def c{i} : UCell where
  c := {lean(c)}
  r := {lean(r)}
  Q := [{', '.join(lean(a) for a in q)}]
  c0 := {lean(c0)}
  ρ := 1/100
  X := [{', '.join(lean(a) for a in X)}]
  n := 100
  N := 14
  k := 140
  ε := 1/2^72
  a := 1/2^64
  b := 1/2^64
  L := 1/2^64

set_option maxRecDepth 100000 in
theorem o{i} : c{i}.ok = true := by decide +kernel
'''


def write(path, title, s, imports):
    head = f'/-\nGenerated by `tools/gen/erf/gen_erfinv_rows.py`; do not edit.\n\n{title}\n-/\n'
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(as_module(head + ''.join(f'import {m}\n' for m in imports) + s), encoding='utf-8')


def words(name, doc, ws):
    return (f'\nset_option maxRecDepth 100000 in\n/-- {doc} -/\ndef {name} : List (BitVec 64) := [\n' +
            ',\n'.join('  ' + ', '.join(f'0x{w:016x}#64' for w in ws[q:q + 4]) for q in range(0, len(ws), 4)) + ']\n')


def chunks(n, k):
    return [range(a, min(a + k, n)) for a in range(0, n, k)]


def check(n, f):
    return f'\nset_option maxRecDepth 100000 in\ntheorem {n} : {f} = true := by decide +kernel\n'


def table(fmt, title, tabs, off, nu, zs, ss):
    """The certificates that the table `tabs` (its names in `Data`) keeps, `off` the cell of its row 0."""
    ns, out = f'{MOD}.{fmt}.Row', DIR / fmt / 'Row'
    T = ' '.join(f'Data.{t}' for t in tabs)
    ln = ' '.join(['(by decide +kernel)'] * len(tabs))
    op = f'\nnamespace {ns}.Cert\n\nopen {MOD}\n'
    end = f'\nend {ns}.Cert\n'
    base = [f'{ns}.Table', f'{ns}.Data']
    first = 223 - 39        # the certificate c0 of the first kernel is the cell 184
    cu, cz, cs = chunks(nu, 24), chunks(33, 6), chunks(len(ss[1]), 24)
    for b, r in enumerate(cu):
        s = op + ''.join(check(f'u{i}', f'uOK {T} {i} {MOD}.Cert.c{i + off}') for i in r) + end
        write(out / 'Cert' / f'U{b}.lean', f'The rows {r[0]} … {r[-1]} of `u`, checked.', s, base +
              [f'{MOD}.Cert.U{k}' for k in range((r[0] + off) // PER, (r[-1] + off) // PER + 1)])
    for b, r in enumerate(cz):
        s = op + ''.join(check(f'z{j}', f'cOK {T} {j} F64.Cert.cen') for j in r) + end
        write(out / 'Cert' / f'Z{b}.lean', f'The rows {zs + r[0]} … {zs + r[-1]}, of `z²`, checked.', s,
              base + [f'{MOD}.F64.Cert.Center'])
    for b, r in enumerate(cs):
        s = op + ''.join(check(f's{ss[0] + k}', f'sOK {T} {ss[0] + k} F64.Cert.c{ss[1][k] - first}') for k in r) + end
        write(out / 'Cert' / f'S{b}.lean', f'The rows {ss[0] + r[0]} … {ss[0] + r[-1]}, of `s = -ln u`, checked.', s,
              base + [f'{MOD}.F64.Cert.Rows{k}'
                      for k in range((ss[1][r[0]] - first) // 8, (ss[1][r[-1]] - first) // 8 + 1)])
    s = op + f"""
theorem u : ∀ i : ℕ, i < {nu} → ∃ e : UCell, e.ok = true ∧ uOK {T} i e = true
""" + '\n'.join(f'  | {i}, _ => ⟨_, {MOD}.Cert.o{i + off}, u{i}⟩' for i in range(nu)) + f"""
  | n + {nu}, h => absurd h (by omega)

theorem c : ∀ j : ℕ, j ≤ 32 → cOK {T} j F64.Cert.cen = true
""" + '\n'.join(f'  | {j}, _ => z{j}' for j in range(33)) + f"""
  | n + 33, h => absurd h (by omega)

theorem s : ∀ k : ℕ, k < {len(ss[1])} → ∃ e : TCell, e.okD = true ∧ e.okA = true ∧ sOK {T} ({ss[0]} + k) e = true
""" + '\n'.join(f'  | {k}, _ => ⟨_, okD_of_row F64.Cert.r{c - first}, F64.Cert.a{c - first}, s{k + ss[0]}⟩'
                for k, c in enumerate(ss[1])) + f"""
  | n + {len(ss[1])}, h => absurd h (by omega)

/-- **The rows of the table.** -/
theorem rows : Rows {T} where
  u i hi X hX := let ⟨_, h, h'⟩ := u i hi; uOK_spec {ln} (by omega) h h' hX
  s i h0 h1 X hX := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h0
    obtain ⟨_, hD, hA, h⟩ := s k (by omega)
    exact sOK_spec {ln} (by omega) hD hA h hX
  c j hj z hz0 hz hX :=
    cOK_spec {ln} hj (okC_of_cen F64.Cert.cen_ok) rfl (c j hj) hz0 hz hX
"""
    write(out / 'Cert.lean', title, s + end, [f'{ns}.Cert.{k}{b}' for k, bs in (('U', cu), ('Z', cz), ('S', cs))
                                              for b in range(len(bs))])


def main():
    for b, r in enumerate(chunks(184, PER)):
        write(DIR / 'Cert' / f'U{b}.lean', f'The certificates of the cells {r[0]} … {r[-1]} of `u`.',
              f'\nnamespace {MOD}.Cert\n' + ''.join(ucell(i) for i in r) + f'\nend {MOD}.Cert\n', [f'{MOD}.UCell'])

    us, ss = range(184), (224, range(224, 246))
    rows = [[word(a) for a in row(8, i, us, 184, ss)] for i in range(256)]
    write(DIR / 'F32/Row/Data.lean', 'The table of the binary32 kernel of `erf⁻¹`: 256 rows of 8 coefficients.',
          f'\nnamespace {MOD}.F32.Row.Data\n' + words('T', 'The rows.', sum(rows, [])) + f'\nend {MOD}.F32.Row.Data\n',
          ['Mathlib.Data.Nat.Notation'])
    table('F32', 'Every row of the table, checked.', ['T'], 0, len(us), 184, ss)

    us, ss = range(16, 184), (207, range(223, 268))
    rows = [[word(a) for a in row(10, i, us, 168, ss)] for i in range(256)]
    write(DIR / 'F64/Row/Data.lean', 'The table of the binary64 kernel of `erf⁻¹`: 256 rows of 10 coefficients.',
          f'\nnamespace {MOD}.F64.Row.Data\n' + words('T', 'The first 8 coefficients of the rows.', sum((r[:8] for r in rows), [])) +
          words('H', 'The last two.', sum((r[8:] for r in rows), [])) + f'\nend {MOD}.F64.Row.Data\n',
          ['Mathlib.Data.Nat.Notation'])
    table('F64', 'Every row of the table, checked.', ['T', 'H'], 16, len(us), 168, ss)


main()
