"""Writes Mathri/Special/GammaInc/F32/Data.lean: the coefficients of Temme's form of the regularized incomplete gamma
functions (docs/gammainc.md), exact Taylor series in w = (x-a)/(x+a), and those of the pieces that only the proof uses.

python3 tools/gen/gamma/gen_gammainc.py          (needs mpmath: .venv-win)
"""
import struct
from fractions import Fraction as F
from math import comb, floor
from pathlib import Path
import mpmath as mp
mp.mp.prec = 400
ROOT = Path(__file__).resolve().parents[3]

# ---- polynomials as lists, lowest degree first (as in Mathri/Real/ListPoly.lean)
def padd(p, q):
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)]
def psmul(a, p): return [a * v for v in p]
def pmul(p, q):
    r = [0] * (len(p) + len(q) - 1) if p and q else []
    for i, a in enumerate(p):
        for j, b in enumerate(q): r[i + j] += a * b
    return r
def pval(p, x):
    r = 0
    for c in reversed(p): r = r * x + c
    return r
def pabs(p, r): return pval([abs(c) for c in p], r)
def pder(p): return [i * p[i] for i in range(1, len(p))]
def pshift(p, t):
    r = []
    for c in reversed(p): r = padd([c], pmul([t, 1], r))
    return r
def plow(p, c, r, m):
    d, w = padd(p, [-c]), 2 * r / m
    b = max([pabs(pshift(d, -r + i * w + w / 2), w / 2) for i in range(m)] + [abs(pval(d, r))])
    return c - b

# ---- 1/G(a) = sum gam_k a^-k
def bern(n):
    b = [F(1)]
    for m in range(1, n + 1): b.append(-sum(comb(m + 1, k) * b[k] for k in range(m)) / (m + 1))
    return b
def gammas(n):
    b = bern(2 * n + 2)
    s = [F(0)] * (2 * n + 2)
    for k in range(1, n + 1): s[2 * k - 1] = -b[2 * k] / (2 * k * (2 * k - 1))
    g = [F(1)]
    for i in range(1, n + 1): g.append(sum(j * s[j] * g[i - j] for j in range(1, i + 1)) / i)
    return g

# ---- the centre: Taylor series in w
def ser(a, b): return [sum(a[i] * b[k - i] for i in range(k + 1)) for k in range(min(len(a), len(b)))]
def isqrt(a):
    r = [F(1)]
    for n in range(1, len(a)):
        r.append(sum(F(-1, 2) * (n - j) * a[n - j] * r[j] - j * r[j] * a[n - j] for j in range(n)) / n)
    return r
def centre(K, M):
    gam = gammas(K + 1)
    pad = lambda p: p + [F(0)] * (M - len(p))
    m = pad([F(1), F(-1)])
    wa = [F(0)] + [F(1, i + 3) if i % 2 == 0 else F(0) for i in range(M - 1)]
    g = isqrt([p - q for p, q in zip(m, ser(ser(m, m), wa))])
    num = ser(m, psmul(-1, g)); num = [p + q for p, q in zip(m, num)]
    S = [[v / 2 for v in num[1:]]]
    th = pad([F(1, 2), F(0), F(-1, 2)])
    for k in range(1, K + 1):
        t = ser(ser(m, th), pder(S[-1])); t[0] += gam[k]; t[1] -= gam[k]
        assert t[0] == 0
        S.append([v / 2 for v in t[1:]])
    return S

# ---- a piece of a tail: Taylor series in t, lam = c(1+t)
def tail(c, K, D, N=48):
    gam = gammas(K + 1); f = lambda q: mp.mpf(q.numerator) / q.denominator; c = f(c)
    pad = lambda p: p + [mp.mpf(0)] * (N - len(p))
    mu = pad([c - 1, c])
    ph = [2 * (a - b) for a, b in zip(mu, [mp.log(c)] + [(-1) ** (k + 1) / mp.mpf(k) for k in range(1, N)])]
    eta = [mp.sqrt(ph[0])]
    for k in range(1, N): eta.append((ph[k] - mp.fsum(eta[i] * eta[k - i] for i in range(1, k))) / (2 * eta[0]))
    if c < 1: eta = [-v for v in eta]
    def quo(a, b):
        r = []
        for k in range(min(len(a), len(b))): r.append((a[k] - mp.fsum(r[i] * b[k - i] for i in range(k))) / b[0])
        return r
    g = quo(mu, eta)
    S = [quo([1 - g[0]] + [-v for v in g[1:]], mu)]
    for k in range(1, K + 1):
        d = pder(S[-1]); d = [d[j] + (d[j - 1] if j else 0) for j in range(len(d))]
        d[0] += f(gam[k]); S.append(quo(d, mu))
    rnd = lambda v: F(int(mp.nint(v * mp.mpf(2) ** 60)), 2 ** 60)
    return [[rnd(v) for v in s[:n + 1]] for s, n in zip(S, D)]

def word(v): return struct.unpack('<Q', struct.pack('<d', v))[0]
def q(v): return str(v.numerator) if v.denominator == 1 else f'{v.numerator} / {v.denominator}'
def lst(p, ind):
    out, line = [], ''
    for i, v in enumerate(p):
        s = q(v) + (', ' if i + 1 < len(p) else '')
        if len(line) + len(s) > 118 - ind: out.append(line.rstrip()); line = ''
        line += s
    out.append(line)
    return '[' + ('\n' + ' ' * (ind + 1)).join(out) + ']'
def down(v, e=10): return F(floor(v * 2 ** e), 2 ** e)

def piece(lo, hi, K, D):
    lo, hi = F(lo), F(hi); c, r = (lo + hi) / 2, (hi - lo) / (lo + hi)
    S = tail(c, K, D)
    lc = F(int(mp.nint(mp.log(mp.mpf(c.numerator) / c.denominator) * mp.mpf(2) ** 90)), 2 ** 90)
    n = [c - 1, c]
    h = psmul(2, padd(n, psmul(-1, [lc] + [F((-1) ** i, i + 1) for i in range(40)])))
    p = padd([F(1)], psmul(-1, pmul(n, S[0])))
    ch, cp = down((pval(h, r) + pval(h, -r)) / 2), down((pval(p, r) + pval(p, -r)) / 2)
    d = 2 * (F(1, 2 ** 70) + r ** 41 / (1 - r))
    h0, p0 = down(plow(h, ch, r, 8) - d), down(plow(p, cp, r, 8))
    assert h0 > 0 and p0 > 0, (lo, hi, float(h0), float(p0))
    e = ',\n      '.join(lst(s, 7) for s in S[1:])
    return f'''⟨{q(lo)}, {q(hi)}, {q(lc)}, {q(h0)}, {q(p0)}, {q(ch)}, {q(cp)},
    {lst(S[0], 5)},
    [ {e}]⟩'''

HEAD = '''/-
Generated by tools/gen/gamma/gen_gammainc.py; do not edit.

Temme's form of the regularized incomplete gamma functions for a ≥ {A} (docs/gammainc.md): the words of the coefficients
`S_k` in `w = (x-a)/(x+a)` that the programs evaluate, their values, and the pieces of the tails that only the proof uses.
-/
module

public import Mathri.Special.GammaInc.Chain

@[expose] public section

namespace Mathri.Special.GammaInc.{NS}.Data

'''

def write(ns, A, deg, right, left, D, eps):
    K = len(deg) - 1
    S = [[float(v) for v in s[:n + 1]] for s, n in zip(centre(K, max(deg) + K + 4), deg)]
    o = HEAD.format(A=A, NS=ns)
    for k, s in enumerate(S):
        o += f'def w{k} : List Nat :=\n  [' + ',\n   '.join(', '.join('0x%016x' % word(v) for v in s[i:i + 5]) for i in range(0, len(s), 5)) + ']\n'
    for k, s in enumerate(S): o += f'\ndef s{k} : List ℚ :=\n  {lst([F(v) for v in s], 3)}\n'
    for nm, bs in (('right', right), ('left', left)):
        ps = [f'{nm}{i}' for i in range(len(bs) - 1)]
        for n, a, b in zip(ps, bs, bs[1:]):
            o += f'\ndef {n} : TP :=\n  {piece(min(a, b), max(a, b), K, D)}\n'
        o += f'\ndef {nm} : List TP := [{", ".join(ps)}]\n'
    o += f'\nend Mathri.Special.GammaInc.{ns}.Data\n'
    p = ROOT / 'Mathri/Special/GammaInc' / ns / 'Data.lean'
    p.parent.mkdir(exist_ok=True); p.write_text(o, encoding='utf-8', newline='\n')
    print(p, len(o))
    # each piece's certificate in a module of its own: together they need too much memory
    d = p.parent / 'Piece'; d.mkdir(exist_ok=True)
    for f in d.glob('*.lean'): f.unlink()
    for nm, bs in (('right', right), ('left', left)):
        for i in range(len(bs) - 1):
            (d / f'{nm.capitalize()}{i}.lean').write_text(f'''/-
Generated by tools/gen/gamma/gen_gammainc.py; do not edit.

A piece of the proof of Temme's form: the certificate of `{nm}{i}`.
-/
module

public import Mathri.Special.GammaInc.{ns}.Data
public import Mathri.Special.GammaInc.GStar

@[expose] public section

namespace Mathri.Special.GammaInc.{ns}.Data

theorem {nm}{i}_ok : tpOK gamT (1 / {A}) gamE ({eps}) {'true' if nm == 'right' else 'false'} {nm}{i} = true := by decide +kernel

end Mathri.Special.GammaInc.{ns}.Data
''', encoding='utf-8', newline='\n')

def consts(n):
    ws = ['0x%016x' % word(float(i)) for i in range(n)]
    o = f'''/-
Generated by tools/gen/gamma/gen_gammainc.py; do not edit.

The binary64 words of the natural numbers below {n}.
-/
module

public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.Special.GammaInc

def wsN : List Nat :=
  [{(',' + chr(10) + '   ').join(', '.join(ws[i:i + 5]) for i in range(0, n, 5))}]
/-- The word of `n < {n}`. -/
def wN (n : Nat) : Nat := wsN.getD n 0

theorem wN_ok : ∀ n < {n}, Mathri.F64.decodes (wN n) (n : ℚ) = true := by decide +kernel

end Mathri.Special.GammaInc
'''
    p = ROOT / 'Mathri/Special/GammaInc/Const.lean'
    p.write_text(o, encoding='utf-8', newline='\n'); print(p, len(o))

def lgfit(n):
    """The coefficients of a polynomial of degree n next to log(Gamma(1+a))/a on [0, 1]: interpolation at Chebyshev's points."""
    with mp.workprec(240):
        xs = [(1 + mp.cos(mp.pi * (2 * i + 1) / (2 * n + 2))) / 2 for i in range(n + 1)]
        m = mp.matrix(n + 1, n + 1)
        for i, x in enumerate(xs):
            for j in range(n + 1): m[i, j] = x ** j
        return [float(v) for v in mp.lu_solve(m, mp.matrix([mp.loggamma(1 + x) / x for x in xs]))]

def ecxfit(n):
    """n coefficients p of erfcx(z) ~ p(t)/(1+2z), t = (z-3)/(z+3): the residual y' - 2z y + 2/sqrt(pi) is zero at Chebyshev's points."""
    with mp.workprec(200):
        m, b = mp.matrix(n, n), mp.matrix(n, 1)
        for i in range(n):
            t = mp.cos(mp.pi * (2 * i + 1) / (2 * n)); z = 3 * (1 + t) / (1 - t); g = 1 / (1 + 2 * z)
            for k in range(n):
                m[i, k] = (k * t ** (k - 1) if k else mp.mpf(0)) * (1 - t) ** 2 / 6 * g - 2 * g * (g + z) * t ** k
            b[i] = -2 / mp.sqrt(mp.pi)
        return [float(v) for v in mp.lu_solve(m, b)]

def ecxbound(p):
    """The least d of `ecOK p d` on the 32 pieces (Mathri.Special.GammaInc.Ecx)."""
    p = [F(v) for v in p]; c0 = F(int(mp.nint(2 / mp.sqrt(mp.pi) * 2 ** 50)), 2 ** 50)
    n = padd(pmul(psmul(F(1, 6), [1, -2, 1]), padd(pmul([7, -2, -5], pder(p)), psmul(-12, p))),
             padd(psmul(-6, pmul([7, 12, 5], p)), psmul(c0, [49, 70, 25])))
    cs = [F(2 * i + 1, 32) - 1 for i in range(32)]
    return max(pabs(pshift(n, c), F(1, 32)) / (7 + 5 * (c - F(1, 32))) ** 2 for c in cs)

def coefs(ns, nl, na, nx):
    gam = [F(1), F(-1, 12), F(1, 288), F(139, 51840), F(-571, 2488320), F(-163879, 209018880), F(5246819, 75246796800)]
    ls = [('wL', 'log(Γ(1+a))/a on `[0, 1]`, by powers of `a`', lgfit(nl)),
          ('wA', '`1/(2i+3)`: `(log((1+w)/(1-w)) - 2w)/(2w³)` by powers of `w²`', [1 / (2 * i + 3) for i in range(na)]),
          ('wG', "`1/G(a)`, `G` Stirling's correction of `Γ`, by powers of `1/a`", [float(v) for v in gam]),
          ('wX', '`(1 + 2z)·erfcx(z)` by powers of `(z-3)/(z+3)`', ecxfit(nx)),
          ('wP', '`j(17-j)`: `(a+1)…(a+16) = Π_{j≤8} (a² + 17a + j(17-j))`', [float(j * (17 - j)) for j in range(1, 9)])]
    print('erfcx: residual within 2^%.2f' % mp.log(mp.mpf(ecxbound(ls[-2][2]).numerator) / ecxbound(ls[-2][2]).denominator, 2))
    o = f'''/-
Generated by tools/gen/gamma/gen_gammainc.py; do not edit.

The words of the shorter polynomials of the incomplete gamma functions (docs/gammainc.md).
-/
module

public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.Special.GammaInc.{ns}.Data
'''
    for nm, doc, c in ls:
        o += f'\n/-- {doc}. -/\ndef {nm} : List Nat :=\n  [' + ',\n   '.join(', '.join('0x%016x' % word(v) for v in c[i:i + 5]) for i in range(0, len(c), 5)) + ']\n'
    o += f'\nend Mathri.Special.GammaInc.{ns}.Data\n'
    p = ROOT / 'Mathri/Special/GammaInc' / ns / 'Coef.lean'
    p.write_text(o, encoding='utf-8', newline='\n'); print(p, len(o))

if __name__ == '__main__':
    consts(40)
    coefs('F32', 14, 12, 18)
    write('F32', 8, [17, 14, 11, 8, 6, 4, 2], [F(2), F(7, 2), F(6), F(10)],
          [F(1, 2), F(17, 64), F(9, 64), F(5, 64), F(5, 128), F(5, 256), F(5, 512), F(5, 1024)], [21, 19, 17, 15, 13, 12, 10], '1 / 2 ^ 29')
