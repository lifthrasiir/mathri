#!/usr/bin/env python3
"""Write the cells of `mathri_erff_cr` and `mathri_erfcf_cr` outside round-to-nearest (`Mathri.Erf.dirFn`,
docs/erff.md): cells of width 1/32, 249 for `|x| < 31/8`, and 191 for `|x| < 95/32`,

* `Mathri/Erf{,c}/F32/CR/Estrin/DirData.lean`: the rows, 8 words each, relative minimax polynomials on
  `|h| <= 1/64 + 2^-10`; the row of zero is odd for `erf` and has `c0 = 1` for `erfc`;
* `Mathri/Erf{,c}/F32/CR/Estrin/DirCert/Cells<k>.lean`: the checks of the cells (`dirCellOK`);
* `Mathri/Erf{,c}/F32/CR/Estrin/DirGen.lean`: all the checks of the instance.

    .venv/bin/python tools/gen/erf/gen_erf_dir.py [erff] [erfcf]
"""
import os
import sys
from fractions import Fraction as Q
from multiprocessing import Pool

import mpmath as mp

import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
from cellfit import fit, word  # noqa: E402
from erfcell import cheb_ok, dq, lows, put, taylor  # noqa: E402

R = Q(17, 1024)
# the module's name, the function, the cell of zero, the part of the bound for the rounding errors
FAMS = {'erff': ('Erf', 'erf', 124, 13), 'erfcf': ('Erfc', 'erfc', 95, 9)}
CHUNK = 5


def _rnd(lo, hi, e):
    """`Mathri.Erf.erndFM`."""
    z = max(abs(lo), abs(hi)) + e
    return lo, hi, e + (1 if 1 <= z < 2 else z) / Q(2 ** 52) + Q(1, 2 ** 199)


def _fma(x, y, z):
    """`Mathri.Erf.bfmaFM`."""
    p = [x[0] * y[0], x[0] * y[1], x[1] * y[0], x[1] * y[1]]
    mx, my = max(abs(x[0]), abs(x[1])), max(abs(y[0]), abs(y[1]))
    return _rnd(min(p) + z[0], max(p) + z[1], x[2] * my + y[2] * mx + x[2] * y[2] + z[2])


def rounding(cs, a, b, last):
    """The rounding error of the scheme on [a, b] (`Mathri.Erf.Tr.bndFM` of `Mathri.Erf.dirS`)."""
    h, c, z = (a, b, Q(0)), [(x, x, Q(0)) for x in cs], (Q(0),) * 3
    h2 = _fma(h, h, z)
    h4 = _fma(h2, h2, z)
    if last:
        g = _fma(h4, _fma(h2, c[7], _fma(h, c[6], c[5])), _fma(h2, _fma(h, c[4], c[3]), _fma(h, c[2], c[1])))
        return _fma(h, g, c[0])[2]

    def quad(i):
        return _fma(h2, _fma(h, c[i + 3], c[i + 2]), _fma(h, c[i + 1], c[i]))
    return _fma(h4, quad(4), quad(0))[2]


def row(a):
    """The row of the cell centred on j/32."""
    name, j = a
    r = mp.mpf(R.numerator) / R.denominator
    if name == 'erff':
        if j == 0:
            c = fit(mp.erf, abs, r, [1, 3, 5, 7], npts=32)
            return [word(c.get(k, 0)) for k in range(8)]
        f = lambda h: mp.erf(mp.mpf(abs(j)) / 32 + h)  # noqa: E731
        c = fit(f, f, r, range(8), npts=20, it=10)
        return [word(-c[k] if j < 0 and k % 2 == 0 else c[k]) for k in range(8)]
    f = lambda h: mp.erfc(mp.mpf(j) / 32 + h)  # noqa: E731
    c = fit(f, f, r, range(8), fixed={0: 1.0} if j == 0 else None, npts=20, it=10)
    return [word(c[k]) for k in range(8)]


def cert(a):
    """The data of a cell's check (`Mathri.Erf.CellC`), with few pieces: for `erf`, or `erfc = 1 - erf`."""
    name, j, ws = a
    last = name == 'erfcf'
    B, sg = (Q(1, 2 ** 49), -1) if last else (Q(1, 2 ** 50), 1)
    phi = 15 if name == 'erff' and abs(j) == 1 else FAMS[name][3]
    cm = mp.mpf(j) / 32
    S = taylor(cm, 13)
    A = [(dq(ws[k]) if k < 8 else 0) - sg * Q(S[k], 2 ** 100) - (1 if last and k == 0 else 0) for k in range(len(S))]
    A = [x * 2 ** 160 for x in A]
    assert all(x.denominator == 1 for x in A)
    A, cs = [x.numerator for x in A], [dq(w) for w in ws]
    low = (lambda x, y: mp.erfc(cm + y)) if last else (lambda x, y: min(abs(mp.erf(cm + x)), abs(mp.erf(cm + y))))
    e0 = Q(1, 2 ** (80 if last else 66))
    for m in (1, 17, 34):
        L = lows(low, R, m)
        if all(rounding(cs, -R + 2 * R * Q(p, m), -R + 2 * R * Q(p + 1, m), last) + e0 <= B * Q(phi * L[p], 2 ** 84)
               for p in range(m)):
            break
    else:
        return None
    s = 0
    while (2 ** s * R / m).denominator != 1:
        s += 1
    while s < 14:
        q = int(2 ** s * R) // m
        if all(cheb_ok(A, 160, s, m * q, B * Q((16 - phi) * L[p], 2 ** 84), p * q + t) for p in range(m) for t in range(q)):
            lst = ['[' + ', '.join(map(str, v)) + ']' for v in (S, A, L)]
            return f'⟨{s}, {m}, {q},\n    {lst[0]},\n    {lst[1]},\n    {lst[2]}⟩'
        s += 1
    return None


def main():
    for name in sys.argv[1:] or FAMS:
        ns, fn, J, _ = FAMS[name]
        N = 2 * J + 1
        D, skip = f'Mathri/{ns}/F32/CR/Estrin', {J} if name == 'erff' else set()
        with Pool() as p:
            rows = p.map(row, [(name, j) for j in range(-J, N - J)], chunksize=2)
            cs = p.map(cert, [(name, i - J, rows[i]) if i not in skip else (name, 1, rows[J + 1]) for i in range(N)],
                       chunksize=2)
        bad = [i for i in range(N) if cs[i] is None and i not in skip]
        print(name, 'without a certificate:', bad, 'largest', max(len(c or '') for c in cs))
        if bad:
            sys.exit(1)
        ws = [w for r in rows for w in r]
        ws += [0] * (2048 - len(ws))
        lines = ',\n  '.join(', '.join(f'0x{w:016x}#64' for w in ws[k:k + 4]) for k in range(0, 2048, 4))
        put(f'{D}/DirData.lean', f'''/-
Generated by `tools/gen/erf/gen_erf_dir.py`; do not edit.

The rows of `mathri_{name}_cr`'s cells outside round-to-nearest (`Mathri.Erf.dirFn`): 8 coefficients of `{fn}`
around `(i - {J})/32`, `i < {N}`, padded with zeros to a power of two.
-/
import Mathri.Erf.F32.CR.Estrin.Fn

namespace Mathri.{ns}.F32.CR.Estrin.DirData

set_option maxRecDepth 100000 in
/-- The table. -/
def T : List (BitVec 64) := [
  {lines}]

end Mathri.{ns}.F32.CR.Estrin.DirData
''')
        for k in range(0, N, CHUNK):
            p = range(k, min(k + CHUNK, N))
            body = '\n'.join(f'''set_option maxRecDepth 100000 in
theorem c{i} : ∃ C, dirCellOK DirData.T {i} C = true :=
  ⟨{cs[i]}, by
    decide +kernel⟩
''' for i in p if i not in skip)
            put(f'{D}/DirCert/Cells{k // CHUNK}.lean', f'''/-
Generated by `tools/gen/erf/gen_erf_dir.py`; do not edit.

The checks of the cells {p[0]} … {p[-1]} of `mathri_{name}_cr` outside round-to-nearest
(`Mathri.{ns}.dirCellOK`).
-/
import Mathri.{ns}.F32.CR.Estrin.DirCheck
import Mathri.{ns}.F32.CR.Estrin.DirData

namespace Mathri.{ns}.F32.CR.Estrin.DirCert

open Mathri.{ns}

{body}
end Mathri.{ns}.F32.CR.Estrin.DirCert
''')
        imps = '\n'.join(f'import Mathri.{ns}.F32.CR.Estrin.DirCert.Cells{k}' for k in range((N + CHUNK - 1) // CHUNK))
        cases = '\n'.join(f'  | {i}, _, h => exact absurd rfl h' if i in skip else
                          f'  | {i}, _, _ => exact DirCert.c{i}' if skip else f'  | {i}, _ => exact DirCert.c{i}'
                          for i in range(N))
        if skip:
            w = rows[J]
            cells = f'''theorem cells : ∀ i < {N}, i ≠ {J} → ∃ C, dirCellOK DirData.T i C = true := by
  intro i hi h
  match i, hi, h with
{cases}
  | n + {N}, h, _ => exact absurd h (by omega)

set_option maxRecDepth 100000 in
theorem zero : rowOf DirData.T {J}#32 = row0W 0x{w[1]:016x} 0x{w[3]:016x} 0x{w[5]:016x} 0x{w[7]:016x} := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem row0 : row0MOK 0x{w[1]:016x} 0x{w[3]:016x} 0x{w[5]:016x} 0x{w[7]:016x} 8 80 4 = true := by
  decide +kernel
'''
            body = '''(erffD DirData.T) slow p.1 m &&
      dirSameOK (erffD DirData.T) slow (p.1 + 2 ^ 31) m'''
            ok = '⟨cells, ⟨_, _, _, _, _, _, _, zero, row0⟩, same⟩'
        else:
            cells = f'''theorem cells : ∀ i < {N}, ∃ C, Mathri.Erfc.dirCellOK DirData.T i C = true := by
  intro i hi
  match i, hi with
{cases}
  | n + {N}, h => exact absurd h (by omega)

set_option maxRecDepth 100000 in
theorem one : row1OK (rowOf DirData.T {J}#32) = true := by decide +kernel
'''
            body = '(erfcfD DirData.T) slow p.1 m'
            ok = '⟨cells, one, same⟩'
        modes = ('nearestAway', 'towardZero', 'up', 'down', 'away')
        same = '\n'.join(f'''set_option maxRecDepth 100000 in
private theorem {md} : (Mathri.TMD.{name}CellNear.all fun p =>
    dirSameOK {body.replace(' m', ' .' + md)}) = true := by decide +kernel
''' for md in modes)
        arms = '\n'.join(['  | .nearest, h => absurd rfl h'] + [f'  | .{md}, _ => {md}' for md in modes])
        put(f'{D}/DirGen.lean', f'''/-
Generated by `tools/gen/erf/gen_erf_dir.py`; do not edit.

The checks of `mathri_{name}_cr`'s cells outside round-to-nearest (`Mathri.{ns}.Dir{ns}OK`).
-/
import Mathri.{ns}.F32.CR.Estrin.DirSpec
import Mathri.{ns}.F32.CR.Estrin.DirData
import Mathri.{ns}.F32.CR.GenFma
import Mathri.{ns}.F32.Row.Shell
{imps}

namespace Mathri.{ns}.F32.CR.Estrin.DirGen

open Mathri.Erf Mathri.{ns} FloatLib.Floats

{cells}
/-- What runs outside the cells: a constant where it rounds as the result, else the program of every mode. -/
def slow : Mathri.IR.Fn1 := {name}ShellFn GenFma.fn "{name}_cr_slow" "{name}_cr_shell"

{same}
/-- The inputs the axiom lists give what the program of every mode gives, in each mode. -/
theorem same : ∀ m, m ≠ .nearest → (Mathri.TMD.{name}CellNear.all fun p =>
    dirSameOK {body}) = true
{arms}

theorem ok : Dir{ns}OK DirData.T Mathri.TMD.{name}CellNear slow := {ok}

end Mathri.{ns}.F32.CR.Estrin.DirGen
''')


if __name__ == '__main__':
    main()
