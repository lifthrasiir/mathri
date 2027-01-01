#!/usr/bin/env python3
"""The strips that bound the tables of the oscillating region of the binary64 jn and yn against the form of the real-number theorem: writes
Cert/OscF.lean, and the cells of the polynomial of the arctangent, Cert/OscAt.lean, in Mathri/Special/BesselN/F64.

    gen_bessel_n64_osc.py [--check]

--check compares them with the files instead. It reads the tables from ProgData.lean and the form from OscData.lean. The search is in fixed point; the
kernel's check (`Mathri.Special.BesselN.F64.OscFit.str`) is exact. The differences of
the tables from the form (`Tb.dif`), which all strips of a table share, are evaluated by Lean, which needs OscFit built."""
import re
import sys
from fractions import Fraction as Fr
from math import comb
from pathlib import Path

import numpy as np

import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
from gen_bessel_n64_fit import dbl, table
from leanmod import as_module
from leanval import matrix_def, values

ROOT = Path(__file__).resolve().parents[3]
DST = ROOT / 'Mathri/Special/BesselN/F64'
NS = 'Mathri.Special.BesselN.F64'
W = 300  # the fixed point
WS = (792, 640, 480, 400, 320, 256, 200, 160, 128, 112, 100, 90, 80, 72, 64, 56, 48, 40, 32, 24, 16, 8, 4)
A, B = 792, 793  # the ends of the variables, in units of 2^-10
T = 500          # digits below 2^T
LP = [13, 12, 12, 11, 10, 10, 9, 8, 7, 7, 6]
LQ = [12, 11, 11, 10, 9, 8, 8, 7, 6, 6]


def data(name, brackets):
    s = (DST / name[0]).read_text(encoding='utf-8')
    return re.search(r'^def %s : %s :=(.*?)(?:\n\n|\Z)' % (name[1], brackets), s, re.M | re.S)[1]


def subst(p, a, h):
    """The coefficients of `p(a + h z)`."""
    n = len(p)
    return [sum(p[i] * comb(i, k) * a**(i - k) for i in range(k, n)) * h**k for k in range(n)]


def tr(m):
    return [list(r) for r in zip(*m)]


def diff(form, tab, L, one):
    """`2^53*(table - form)` in `a = u*2^13/463` and `b = g*2^13/254`."""
    M = [[Fr(int(x), 2**100) for x in r.split(',')] for r in re.findall(r'\[([-0-9, ]+)\]', data(('OscData.lean', form), r'List \(List ℤ\)'))]
    m = len(M[0])
    w = [dbl(x) for x in table(tab)]
    c = [dbl(int(x, 16)) for x in re.findall(r'0x([0-9a-f]{16})', data(('ProgData.lean', 'occ'), 'List Nat'))]
    M = [[x * Fr(625, 512)**(i + j) for j, x in enumerate(r)] for i, r in enumerate(M)]
    M[0][0] -= one
    t, k = [[Fr(0)] * m for _ in M], 0
    for i, l in enumerate(L):
        t[i][:l] = w[k:k + l]
        k += l
    t = [subst(r, -c[2] * c[3], c[3] * 254 / 2**13) for r in t]
    t = tr([subst(r, -c[0] * c[1], c[1] * 463 / 2**13) for r in tr(t)])
    return np.array([[int((x - y) * 2**(53 + W)) for x, y in zip(p, q)] for p, q in zip(t, M)], dtype=object)


MAT = {}


def smat(n, a0, a1):
    """The coefficients of the powers of `(a0 + a1 + (a1 - a0) z)/2^11`."""
    if (n, a0, a1) not in MAT:
        a, h, R = (a0 + a1) << W - 11, (a1 - a0) << W - 11, [[1 << W] + [0] * (n - 1)]
        for _ in range(1, n):
            p = R[-1]
            R.append([(p[j] * a >> W) + (p[j - 1] * h >> W if j else 0) for j in range(n)])
        MAT[n, a0, a1] = np.array(R, dtype=object)
    return MAT[n, a0, a1]


def boxes(D, K, b0, b1):
    """The edges of boxes of `a` that prove `|D| <= K` on the strip."""
    n, m = D.shape
    R, a, E = D.dot(smat(m, b0, b1)) >> W, 0, []
    while a < A:
        for v in WS:
            e = min(A, a + v)
            if sum(abs(x) for x in smat(n, a, e).T.dot(R).flat) >> W <= K:
                break
        else:
            return None
        E.append(e)
        a = e
        if len(E) > 20:
            return None
    return E


def strips(D, K):
    b, S = 0, []
    while b < B:
        best = None
        for w in WS:
            e = min(B, b + w)
            E = boxes(D, K, b, e)
            if E:
                c = (len(E) + 3) / (e - b)
                if best is None or c < best[0]:
                    best = c, e, E
                if c > 2 * best[0]:
                    break
        S.append((b, best[1], best[2]))
        b = best[1]
    return S


def put(name, s):
    """Writes a file or compares it; whether it differs."""
    s, f = as_module(s), DST / ('Cert/%s.lean' % name)
    if '--check' in sys.argv[1:]:
        ok = f.read_text(encoding='utf-8') == s
        print('%s: %s' % (name, 'same' if ok else 'DIFFERENT'))
        return not ok
    f.write_text(s, encoding='utf-8', newline='\n')
    return False


def main():
    dif = values(['tP.dif', 'tQ.dif'], [NS + x for x in ('.OscData', '.ProgData', '.ExpFit', '.OscFit')], [NS + '.OscFit'], 'build/bessel_n64')
    body = ''.join(matrix_def('D' + x, v) + '\ntheorem dif%s : t%s.dif = D%s := by decide +kernel\n\n' % (x, x, x) for x, v in zip('PQ', dif))
    for nm, form, tab, L, one, K in (('P', 'oP', 'OscM', LP, 1, 145), ('Q', 'oQ', 'OscP', LQ, 0, 3500)):
        D = diff(form, tab, L, one)
        k = K * 2**47 // 1000
        S = strips(D, (k - 2**12) << W - 47)
        for i, (l, h, E) in enumerate(S):
            body += 'theorem %s%d : str t%s.dif %d %d 792 %s %d %d = true := by\n  rw [dif%s]; decide +kernel\n\n' % (nm.lower(), i, nm, T, k, E, l, h, nm)
        # the smallest box around 0
        if one:
            o = sum(abs(x) for x in (smat(D.shape[0], 0, 1).T.dot(D.dot(smat(D.shape[1], 0, 1)) >> W)).flat) >> W
            k0 = 35 * 2**47 // 1000
            assert o < (k0 - 2**12) << W - 47, o / 2**W
            body += 'theorem p : str tP.dif %d %d 1 [1] 0 1 = true := by\n  rw [difP]; decide +kernel\n\n' % (T, k0)
        e = 'b0'
        body += ('/-- `%s` on the whole domain. -/\ntheorem %s {a b : ℝ} (a0 : 0 ≤ a) (a1 : 2 ^ 10 * a ≤ 792) (b0 : 0 ≤ b) (b1 : 2 ^ 10 * b ≤ 793) : Near t%s %d a b := by\n'
                 '  have b0 : ((0 : ℕ) : ℝ) ≤ 2 ^ 10 * b := by push_cast; linarith only [b0]\n') % (nm, nm, nm, k)
        for i, (l, h, E) in enumerate(S[:-1]):
            body += ('  rcases le_total (2 ^ 10 * b) ((%d : ℕ) : ℝ) with h | h\n  · exact str_in t%s_ok %s%d a0 (by exact_mod_cast a1) b0 h (by norm_num)\n'
                     '  replace b0 := h\n  clear h\n') % (h, nm, nm.lower(), i)
        body += '  exact str_in t%s_ok %s%d a0 (by exact_mod_cast a1) b0 (by exact_mod_cast b1) (by norm_num)\n\n' % (nm, nm.lower(), len(S) - 1)
    s = ('/-\nGenerated by `tools/gen/bessel/gen_bessel_n64_osc.py`; do not edit.\n\nThe tables of the oscillating region against the form, by strips (`OscFit.str`).\n-/\n'
         'import %s.OscFit\n\nnamespace %s.Cert.OscF\n\nopen %s.OscFit\n\nset_option maxRecDepth 100000\nset_option exponentiation.threshold 3000\n\n%send %s.Cert.OscF\n'
         ) % (NS, NS, NS, body, NS)
    bad = put('OscF', s)
    body = ''.join('theorem r%d : atOK %d = true := by decide +kernel\n\n' % (i, 200 * i + 100) for i in range(8))
    body += 'theorem all : ∀ i : ℕ, i < 8 → atOK (200 * i + 100) = true\n' + ''.join('  | %d, _ => r%d\n' % (i, i) for i in range(8)) + '\n'
    s = ('/-\nGenerated by `tools/gen/bessel/gen_bessel_n64_osc.py`; do not edit.\n\nThe polynomial of the arctangent of the oscillating region against the series, by cells (`atOK`).\n-/\n'
         'import %s.OscAtDef\n\nnamespace %s.Cert.OscAt\n\nopen %s\n\nset_option maxRecDepth 100000\nset_option exponentiation.threshold 3000\n\n%send %s.Cert.OscAt\n'
         ) % (NS, NS, NS, body, NS)
    bad |= put('OscAt', s)
    sys.exit(bad)


if __name__ == '__main__':
    main()
