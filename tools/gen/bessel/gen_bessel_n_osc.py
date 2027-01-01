#!/usr/bin/env python3
"""The table and the polynomials of `jnf` and `ynf` in the oscillating region: `Mathri/Special/BesselN/F32/OscData.lean`
(the words), `OscCert.lean` and its parts `Osc[PQ][0-3]Cert.lean` (the bounds of the errors in the cells, checked by `Mathri.Special.BesselN.F32.oCellOK`).

With r = sqrt(x^2 - n^2), u = 1/r <= 1/8 and g = n^2 u^3 <= 1/10, P and Q are polynomials in u and g near the integer matrices
`PZ`, `QZ` of `Mathri/Special/BesselN/OscCert.lean` (in 8u and 1000g/101). On each of 4 x 4 cells they are cut to 5, 5, 4 and 2
coefficients in the Chebyshev basis. The others interpolate at Chebyshev points: `at` is (atan(sqrt w)/sqrt w - 1)/w on [0, 1/3], `co` is
cos(pi sqrt z) and `si` is sin(pi sqrt z)/sqrt z on [0, 1/4]. Needs mpmath; a few seconds; run with `python -X utf8`.
"""
import re
import struct
import sys
from fractions import Fraction as Fr
from math import comb, isqrt
from pathlib import Path

from mpmath import atan, cos, fsum, mp, mpf, pi, sin, sqrt

ROOT = Path(__file__).resolve().parents[3]
import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
from leanmod import as_module  # noqa: E402

mp.dps = 50
SHAPE = (5, 5, 4, 2)
P = 120  # the unit 2^-P of the words


def word(v):
    return struct.unpack('<Q', struct.pack('<d', float(v)))[0]


def exact(w):
    return Fr(*struct.unpack('<d', struct.pack('<Q', w))[0].as_integer_ratio())


# ---- the functions of one variable

def interp(f, n, hi):
    """The polynomial of degree n - 1 of the Chebyshev series of f on [0, hi], as words."""
    N = n + 14
    th = [pi * (k + mpf(1) / 2) / N for k in range(N)]
    v = [f(hi * (1 + cos(t)) / 2) for t in th]
    c = [fsum(v[k] * cos(j * th[k]) for k in range(N)) * 2 / N for j in range(N)]
    c[0] /= 2
    T = [[mpf(1)], [mpf(-1), 2 / hi]]
    for k in range(2, n):
        a, b = T[k - 1] + [mpf(0)], T[k - 2] + [mpf(0)] * 2
        T.append([(4 * a[i - 1] / hi if i else 0) - 2 * a[i] - b[i] for i in range(k + 1)])
    return [word(fsum(c[k] * T[k][i] for k in range(i, n))) for i in range(n)]


def at(w):
    return -mpf(1) / 3 + w / 5 if w < mpf(10)**-14 else (atan(sqrt(w)) / sqrt(w) - 1) / w


# ---- the cells

def matrix_of(name):
    s = (ROOT / 'Mathri/Special/BesselN/OscCert.lean').read_text(encoding='utf-8')
    s = s[s.index(f'def {name} :'):]
    s = s[s.index(':=') + 2:]
    return [[Fr(int(c), 2**50) for c in r.split(',')] for r in re.findall(r'\[([^\[\]]*)\]', s[:s.index(']]') + 1])]


def comp(p, b, a):
    """p(b + a x)"""
    r = [Fr(0)]
    for c in reversed(p):
        q = [Fr(0)] * (len(r) + 1)
        for k, v in enumerate(r):
            q[k] += b * v
            q[k + 1] += a * v
        q[0] += c
        r = q
    return r[:len(p)]


def both(M, f, g):
    """f on the columns, g on the rows"""
    R = [g(r) for r in M]
    C = [f([r[j] for r in R]) for j in range(len(R[0]))]
    return [[c[i] for c in C] for i in range(len(C[0]))]


def to_cheb(p):
    r = [Fr(0)] * len(p)
    for k, c in enumerate(p):
        for j in range(k % 2, k + 1, 2):
            r[j] += c * comb(k, (k - j) // 2) * Fr(1 if j == 0 else 2, 2**k)
    return r


def of_cheb(c):
    r, a, b = [Fr(0)] * len(c), [Fr(1)], [Fr(0), Fr(1)]
    for v in c:
        for i, x in enumerate(a):
            r[i] += v * x if i < len(r) else 0
        a, b = b, [(2 * b[i - 1] if i else 0) - (a[i] if i < len(a) else 0) for i in range(len(b) + 1)]
    return r


def bernstein(p):
    n = len(p) - 1
    return [sum(Fr(comb(k, m), comb(n, m)) * p[m] for m in range(k + 1)) for k in range(n + 1)]


def cell(Z, i, j):
    """The words of the cell, and a bound of the error in units of 2^-50, by the Bernstein coefficients on its quarters."""
    e = Fr(1, 8)
    M = both(Z, lambda p: comp(p, (2 * i + 1) * e, e), lambda p: comp(p, (2 * j + 1) * e, e))
    K = both(M, to_cheb, to_cheb)
    K = [[K[a][b] if b < SHAPE[a] else Fr(0) for b in range(5)] for a in range(4)]
    K = both(K, of_cheb, of_cheb)
    W = [[word(K[a][b]) for b in range(SHAPE[a])] for a in range(4)]
    D = [[-x for x in r] for r in M]
    for a, r in enumerate(W):
        for b, w in enumerate(r):
            assert (exact(w) * 2**P).denominator == 1
            D[a][b] += exact(w)
    top = Fr(0)
    for a in (-1, 0):
        for b in (-1, 0):
            B = both(both(D, lambda p: comp(p, a, 1), lambda p: comp(p, b, 1)), bernstein, bernstein)
            top = max(top, max(abs(x) for r in B for x in r))
    return [w for r in W for w in r], int(top * 2**50) + 1


def main():
    AT = interp(at, 11, mpf(1) / 3 * (1 + mpf(2)**-20))
    CO = interp(lambda z: cos(pi * sqrt(z)), 6, mpf(1) / 4)
    SI = interp(lambda z: sin(pi * sqrt(z)) / sqrt(z), 6, mpf(1) / 4)
    T, E = {}, {}
    for name in 'PQ':
        cells = [cell(matrix_of(name + 'Z'), i, j) for i in range(4) for j in range(4)]
        T[name], E[name] = [w for c in cells for w in c[0]], [c[1] for c in cells]
    # the whole error in a cell, with that of `osc_trial`, 3.29 * 6824248/2^50 * (u + g/3)
    tot = []
    for q in range(16):
        c = Fr(329, 100) * 6824248 * (Fr(q // 4 + 1, 32) + Fr(101, 1000) * Fr(q % 4 + 1, 12))
        tot.append(isqrt(E['P'][q]**2 + E['Q'][q]**2) + 1 + int(c) + 1)
    print('P', E['P'], 'Q', E['Q'], 'in all', max(tot), '%.4g' % (max(tot) / 2**50))
    out = ROOT / 'Mathri/Special/BesselN/F32'

    def table(name, doc, L):
        rows = [', '.join(f'0x{x:016x}#64' for x in L[i:i + 6]) for i in range(0, len(L), 6)]
        return f'/-- {doc} -/\ndef {name} : List (BitVec 64) :=\n  [' + ',\n   '.join(rows) + ']\n'
    def words(name, doc, L):
        rows = [', '.join(f'0x{x:016x}' for x in L[i:i + 6]) for i in range(0, len(L), 6)]
        return f'/-- {doc} -/\ndef {name} : List Nat :=\n  [' + ',\n   '.join(rows) + ']\n'
    data = f'''/-
Generated by `tools/gen/bessel/gen_bessel_n_osc.py`; do not edit.

The binary32 `J_n` and `Y_n` in the oscillating region: the coefficients of `P` and `Q` in the 16 cells, 16 for each (5, 5, 4 and 2 for
the powers of the first variable), the polynomials for the arctangent, the cosine and the sine, and bounds of the errors of `P` and `Q`.
-/

namespace Mathri.Special.BesselN.F32.OscData

{table('NP', '`P`, from the entry `16·(4i + j)`.', T['P'])}
{table('NQ', '`Q`, from the entry `16·(4i + j)`.', T['Q'])}
{words('atW', '`(arctan √w/√w - 1)/w` for `w ≤ 1/3`.', AT)}
{words('coW', '`cos(π·√z)` for `z ≤ 1/4`.', CO)}
{words('siW', '`sin(π·√z)/√z` for `z ≤ 1/4`.', SI)}
/-- The errors of `P` in the cells, in units of `2^-50`. -/
def eP : List Nat := {E['P']}

/-- The errors of `Q` in the cells, in units of `2^-50`. -/
def eQ : List Nat := {E['Q']}

end Mathri.Special.BesselN.F32.OscData
'''
    (out / 'OscData.lean').write_text(as_module(data, lean=True), encoding='utf-8', newline='\n')
    # the cells: a module for each row of four, about 4 s a cell
    for n in 'PQ':
        for i in range(4):
            cells = '\n'.join(f'theorem c{j} : oCellOK {n}Z (cw N{n} {4 * i + j}) {i} {j} (e{n}.getD {4 * i + j} 0) = true := by decide +kernel\n'
                              for j in range(4))
            part = f'''/-
Generated by `tools/gen/bessel/gen_bessel_n_osc.py`; do not edit.

The certificates of the cells {4 * i} to {4 * i + 3} of `{n}` (`Mathri.Special.BesselN.F32.oCellOK`).
-/
import Mathri.Special.BesselN.OscCert
import Mathri.Special.BesselN.F32.OscCell
import Mathri.Special.BesselN.F32.OscData

namespace Mathri.Special.BesselN.F32.Osc{n}{i}Cert

open Mathri.Special.BesselN Mathri.Special.BesselN.F32.OscData

set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

{cells}
end Mathri.Special.BesselN.F32.Osc{n}{i}Cert
'''
            (out / f'Osc{n}{i}Cert.lean').write_text(as_module(part), encoding='utf-8', newline='\n')
    parts = ''.join(f'import Mathri.Special.BesselN.F32.Osc{n}{i}Cert\n' for n in 'PQ' for i in range(4))
    certs = ''
    for n in 'PQ':
        certs += (f'theorem cell{n} : ∀ i < 4, ∀ j < 4, oCellOK {n}Z (cw N{n} (4 * i + j)) i j (e{n}.getD (4 * i + j) 0) = true := by\n'
                  '  intro i hi j hj\n  interval_cases i <;> interval_cases j\n'
                  + ''.join(f'  · exact Osc{n}{q // 4}Cert.c{q % 4}\n' for q in range(16)) + '\n')
    cert = f'''/-
Generated by `tools/gen/bessel/gen_bessel_n_osc.py`; do not edit.

The certificates of all cells of `P` and `Q` (`Mathri.Special.BesselN.F32.oCellOK`), and that their errors with that of
`Mathri.Special.BesselN.osc_trial` are at most `{max(tot)}/2^50` (`Mathri.Special.BesselN.F32.sumOK`).
-/
import Mathri.Special.BesselN.OscCert
import Mathri.Special.BesselN.F32.OscCell
import Mathri.Special.BesselN.F32.OscData
{parts}
namespace Mathri.Special.BesselN.F32.OscCert

open Mathri.Special.BesselN Mathri.Special.BesselN.F32.OscData

set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

{certs}theorem sums : ∀ i < 4, ∀ j < 4, sumOK {max(tot)} (eP.getD (4 * i + j) 0) (eQ.getD (4 * i + j) 0) i j = true := by decide +kernel

end Mathri.Special.BesselN.F32.OscCert
'''
    (out / 'OscCert.lean').write_text(as_module(cert, private_imports=r'.*\.Osc[PQ]\dCert'), encoding='utf-8', newline='\n')
    if len(sys.argv) > 1:   # for the C prototype
        f = lambda L: '{' + ','.join(float(struct.unpack('<d', struct.pack('<Q', w))[0]).hex() for w in L) + '}'
        Path(sys.argv[1]).write_text(''.join(f'static const double {n}[]={f(L)};\n' for n, L in
                                             (('NNP', T['P']), ('NNQ', T['Q']), ('NAT', AT), ('NCO', CO), ('NSI', SI))))


if __name__ == '__main__':
    main()
