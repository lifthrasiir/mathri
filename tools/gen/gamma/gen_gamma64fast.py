#!/usr/bin/env python3
"""Generate the data of the fast paths of the correctly rounded binary64 `tgamma` and `lgamma`
(`Mathri.Lgamma.F64.CR.FastData`), and optionally the same tables as a C header for the prototype.

* `tgC`: 33 cells of `Γ(1 + t)`, `t = (k + z)/32`, `k = -16 … 16`, `|z| ≤ 1/2`: a polynomial in `z`
  whose coefficients `c0 … c3` are double-doubles (`h, l`) and `c4 … c_d` binary64 values, the
  Chebyshev fit of degree 12 (relative error below `2^-73.5` after rounding the coefficients);
* `lgC`: the same for `log Γ(1 + t)` (absolute; `c0 = 0` at `k = 0`);
* `zf`: the zero cells of `log |Γ|`, at the centers of `lgamma_p0`'s (`Mathri.Lgamma.F64.Data.zc`)
  rounded to binary64 (`c`, so that `u = x - c` is exact): `c`, `a0 = log |Γ(c)|` (double-double),
  the radius `R`, then `H(u) = (log |Γ(c + u)| - a0)/u` as `h0 … h3` double-double and the rest
  binary64 (relative error of `H` below `2^-73.5`);
* `lnR`, `lnT`: the logarithm's table, `R_i ≈ 1/(1 + (i + 1/2)/256)` (so `|m·R_i - 1| < 2^-9`)
  and `-log R_i` (double-double);
* the constants: `log 2` split at 42 bits, `log 2/4096` split at 30 bits (`ecH`) + two words,
  `4096/log 2`, Stirling's `B_2k/(2k(2k-1))` (`k = 1 … 16`, the first also its low word),
  `log(2π)/2` (double-double) and Euler's `γ`.

Words are binary64 bit patterns. The exponential uses `exp2`'s tables (`Mathri.Exp2.F64.Data.W`).

`--cert` writes instead the certificates of the cells (`Mathri.Lgamma.F64.CR.FastCheck`), one cell
per module (`FastCert/T<k>.lean`, `L<k>.lean`, `Z<k>.lean`) and `FastCert.lean` assembling them;
`--cert T5` (or `L5`, `Z5`) only that module. The number of pieces of each check is the least power
of two that passes, found numerically.

Usage: python3 tools/gen/gamma/gen_gamma64fast.py [--header FILE.h | --cert [NAME]]    (about 15 s)
"""
import math
import os
import re
import struct
import sys
from fractions import Fraction

from mpmath import mp, mpf, gamma, loggamma, log, chebyfit, bernoulli, pi

ROOT = os.path.abspath(os.path.join(__file__, '../../../..'))
import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
OUT = os.path.join(ROOT, 'Mathri', 'Lgamma', 'F64', 'CR')
from leanmod import as_module  # noqa: E402

mp.prec = 260
NDD = 4          # double-double coefficients of every cell
TARGET = mpf(2) ** -73.5


def dd(v):
    h = float(v)
    return h, float(v - mpf(h))


def word(x):
    return struct.unpack('<Q', struct.pack('<d', x))[0]


def wd(w):
    return struct.unpack('<d', struct.pack('<Q', int(w, 16)))[0]


def fit(f, R, deg):
    p = chebyfit(f, [-R, R], deg + 1)
    return list(reversed(p))


def rnd(c):
    return [dd(v) if i < NDD else (float(v), 0.0) for i, v in enumerate(c)]


def err(f, c, R, rel, n):
    m = mpf(0)
    for i in range(n + 1):
        z = -R + 2 * R * mpf(i) / n
        v = sum((mpf(h) + mpf(l)) * z ** k for k, (h, l) in enumerate(c))
        e = abs(v - f(z))
        m = max(m, e / abs(f(z)) if rel else e)
    return m


def cells(kind):
    out = []
    for k in range(-16, 17):
        f = (lambda z, k=k: gamma(1 + (k + z) / 32)) if kind == 'tg' else \
            (lambda z, k=k: loggamma(1 + (k + z) / 32))
        for deg in range(12, 40):
            c = fit(f, mpf(1) / 2, deg)
            if kind == 'lg' and k == 0:
                c[0] = mpf(0)
            r = rnd(c)
            e = err(f, r, mpf(1) / 2, kind == 'tg', 100)
            if e < TARGET:
                break
        out.append((r, e))
    return out


def lgabs(x):
    return log(abs(gamma(x)))


def zcells():
    src = open(os.path.join(ROOT, 'Mathri/Lgamma/F64/Data.lean')).read()
    zsec = src[src.index('def zc'):src.index('def ZT')]
    ents = re.findall(r'⟨(0x[0-9a-f]+), (0x[0-9a-f]+), \((\d+) : ℚ\) / (\d+)', zsec)
    out = []
    for (ch, _cl, num, den) in ents:
        c = mpf(wd(ch))
        R = mpf(int(num)) / int(den)
        a0 = lgabs(c)
        H = lambda u, c=c, a0=a0: (lgabs(c + u) - a0) / u if u != 0 else mp.diff(lgabs, c)
        for deg in range(8, 40):
            r = rnd(fit(H, R, deg))
            e = err(H, r, R, True, 80)
            if e < TARGET:
                break
        out.append((wd(ch), dd(a0), float(R), r, e))
    return out


def consts():
    l2 = log(2)
    l2h = float(mp.nint(l2 * mpf(2) ** 42) / mpf(2) ** 42)
    c = l2 / 4096
    ch = float(mp.nint(c * mpf(2) ** 42) / mpf(2) ** 42)
    cl, cll = dd(c - mpf(ch))
    st = [bernoulli(2 * k) / (2 * k * (2 * k - 1)) for k in range(1, 17)]
    hp = dd(log(2 * pi) / 2)
    return {'ln2h': l2h, 'ln2l': float(l2 - mpf(l2h)), 'ecH': ch, 'ecL': cl, 'ecLL': cll,
            'einv': float(4096 / l2), 'st': [float(v) for v in st], 'st1l': dd(st[0])[1],
            'hl2pih': hp[0], 'hl2pil': hp[1], 'eg': float(mp.euler)}


def lntab():
    rs, ls = [], []
    for i in range(256):
        R = float(1 / (1 + (mpf(i) + mpf(1) / 2) / 256))
        rs.append(R)
        ls.append(dd(-log(mpf(R))))
    return rs, ls


def flat(r):
    return [v for h, l in r[:NDD] for v in (h, l)] + [h for h, _ in r[NDD:]]


def hexw(x):
    return '0x%016x' % word(x)


def lst(ws, ind='    '):
    out, line = [], ind
    for i, w in enumerate(ws):
        s = w + (', ' if i < len(ws) - 1 else '')
        if len(line) + len(s) > 99:
            out.append(line.rstrip())
            line = ind
        line += s
    out.append(line.rstrip())
    return '[\n' + '\n'.join(out) + ']'


def lean(tg, lg, zs, C, ln):
    s = '''/-
Generated by `tools/gen/gamma/gen_gamma64fast.py`; do not edit.

The data of the fast paths of the correctly rounded binary64 `tgamma` and `lgamma` (binary64 words):
the cells of `Γ(1 + t)` (`tgC`) and `log Γ(1 + t)` (`lgC`), `t = (k + z)/32`, each
`[c0h, c0l, c1h, c1l, c2h, c2l, c3h, c3l, c4, …, c12]`; the zero cells of `log |Γ|` (`zf`:
`[c, a0h, a0l, R, h0h, h0l, …, h3h, h3l, h4, …]`); the logarithm's table (`lnR`, `lnT`) and the
constants (`fc`, in the order of `FC` below).
-/
module

@[expose] public section

namespace Mathri.Lgamma.F64.CR.FastData

set_option maxRecDepth 10000

'''
    for name, cs, doc in (('tgC', tg, '`Γ(1 + t)`'), ('lgC', lg, '`log Γ(1 + t)`')):
        s += f'/-- The cells of {doc}, `k = -16 … 16`. -/\ndef {name} : List (List Nat) := [\n'
        s += ',\n'.join('  ' + lst([hexw(v) for v in flat(r)], '    ') for r, _ in cs) + ']\n\n'
    s += '/-- The zero cells of `log |Γ|`. -/\ndef zf : List (List Nat) := [\n'
    s += ',\n'.join('  ' + lst([hexw(v) for v in [c, a0[0], a0[1], R] + flat(r)], '    ')
                    for c, a0, R, r, _ in zs) + ']\n\n'
    rs, ls = ln
    s += '/-- `R_i`. -/\ndef lnR : List Nat := ' + lst([hexw(v) for v in rs], '  ') + '\n\n'
    s += '/-- `-log R_i`, high words. -/\ndef lnTh : List Nat := ' + \
        lst([hexw(h) for h, _ in ls], '  ') + '\n\n'
    s += '/-- `-log R_i`, low words. -/\ndef lnTl : List Nat := ' + \
        lst([hexw(l) for _, l in ls], '  ') + '\n\n'
    order = ['ln2h', 'ln2l', 'ecH', 'ecL', 'ecLL', 'einv', 'st1l', 'hl2pih', 'hl2pil', 'eg']
    lnq = [float(mpf((-1) ** (k + 1)) / k) for k in range(3, 12)]
    exq = [float(1 / mp.factorial(k)) for k in range(2, 8)]
    s += ('/-- The constants: ' + ', '.join(f'`{o}`' for o in order[:6]) + ',\n' +
          ', '.join(f'`{o}`' for o in order[6:]) +
          ' (0 … 9),\nStirling\'s 16 (10 … 25), the logarithm\'s `Q`: `±1/k`, `k = 3 … 11`\n'
          '(26 … 34), the exponential\'s `q`: `1/k!`, `k = 2 … 7` (35 … 40). -/\n'
          'def fc : List Nat := ' + lst([hexw(C[o]) for o in order] + [hexw(v) for v in C['st']]
                                      + [hexw(v) for v in lnq + exq], '  ') + '\n\n')
    s += 'end Mathri.Lgamma.F64.CR.FastData\n'
    return s


def header(tg, lg, zs, C, ln):
    def h(x):
        return float(x).hex()
    o = ['/* generated by tools/gen/gamma/gen_gamma64fast.py */']
    D = max(len(flat(r)) for r, _ in tg + lg)
    o.append(f'#define TG_DEG {D - 2 * NDD + NDD - 1}\n#define LG_DEG {D - 2 * NDD + NDD - 1}')
    for name, cs in (('TGC', tg), ('LGC', lg)):
        o.append(f'static const double {name}[33][{D}] = {{')
        o += ['  {' + ', '.join(h(v) for v in flat(r)) + '},' for r, _ in cs]
        o.append('};')
    DZ = max(len(flat(r)) for _, _, _, r, _ in zs)
    o.append(f'#define NZ {len(zs)}\n#define Z_DEG {DZ - 2 * NDD + NDD - 1}')
    o.append(f'static const double ZF[NZ][{DZ + 4}] = {{')
    for c, a0, R, r, _ in zs:
        v = flat(r) + [0.0] * (DZ - len(flat(r)))
        o.append('  {' + ', '.join(h(x) for x in [c, a0[0], a0[1], R] + v) + '},')
    o.append('};')
    rs, ls = ln
    o.append('static const double LNR[256] = {' + ', '.join(h(r) for r in rs) + '};')
    o.append('static const double LNT[256][2] = {' +
             ', '.join('{%s, %s}' % (h(a), h(b)) for a, b in ls) + '};')
    o.append('static const double LN2H = %s, LN2L = %s;' % (h(C['ln2h']), h(C['ln2l'])))
    o.append('static const double E0[64][2] = {' + ', '.join(
        '{%s, %s}' % tuple(h(v) for v in dd(mpf(2) ** (mpf(i) / 64))) for i in range(64)) + '};')
    o.append('static const double E1[64][2] = {' + ', '.join(
        '{%s, %s}' % tuple(h(v) for v in dd(mpf(2) ** (mpf(i) / 4096))) for i in range(64)) + '};')
    o.append('static const double EC_H = %s, EC_L = %s, EC_LL = %s, EINV = %s;' %
             (h(C['ecH']), h(C['ecL']), h(C['ecLL']), h(C['einv'])))
    o.append('static const double ST[16] = {' + ', '.join(h(v) for v in C['st']) + '};')
    o.append('static const double ST1L = %s;' % h(C['st1l']))
    o.append('static const double HL2PI[2] = {%s, %s};' % (h(C['hl2pih']), h(C['hl2pil'])))
    o.append('static const double EG = %s;' % h(C['eg']))
    return '\n'.join(o) + '\n'


def qd(w):
    """The value of a word at full precision."""
    return mpf(struct.unpack('<d', struct.pack('<Q', w))[0])


def cell_coefs(ws):
    return [qd(ws[2 * j]) + qd(ws[2 * j + 1]) for j in range(NDD)] + [qd(w) for w in ws[2 * NDD:]]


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


def psub(a, b):
    n = max(len(a), len(b))
    return [(a[k] if k < len(a) else 0) - (b[k] if k < len(b) else 0) for k in range(n)]


def pieces(check, R):
    """The least power of two of pieces of `[-R, R]` that passes `check(mid, halfwidth)`."""
    for lm in range(11):
        m = 2 ** lm
        w = 2 * R / m
        if all(check(-R + i * w + w / 2, w / 2) for i in range(m)):
            return m
    raise SystemExit('the check fails with 1024 pieces')


def taylor_lg(c, n):
    """`log |Γ(c + h)| - log |Γ(c)|`."""
    return [mpf(0)] + [mp.psi(k - 1, c) / mp.factorial(k) for k in range(1, n + 1)]


def pexp(a, n):
    e = [mp.exp(a[0])]
    for i in range(1, n + 1):
        e.append(sum(k * a[k] * e[i - k] for k in range(1, i + 1)) / i)
    return e


# N, n, K, B, p, D, M, M0 of `Mathri.Lgamma.CellP`
CELL = (17, 100, 110, 110, 110, 18, 16, 23)


def cell_pieces(kind, k, ws):
    c = mpf(16 + k) / 32
    r = mpf(1) / 64
    P = [v * mpf(32) ** i for i, v in enumerate(cell_coefs(ws))]
    a = taylor_lg(c, 19)
    a[0] = loggamma(c)
    if kind == 'L':
        D = psub(P, a)
        return pieces(lambda x, h: pabs(pshift(D, x), h) <= mpf(2) ** -75 * (1 - mpf(2) ** -20), r)
    E = pexp(a, 18)
    D = psub(P, E)

    def check(x, h):
        q = pshift(E, x)
        lb = abs(q[0]) - h * pabs(q[1:], h)
        return pabs(pshift(D, x), h) <= mpf(2) ** -73 * lb * (1 - mpf(2) ** -20)
    return pieces(check, r)


def zparams(z):
    """`j, N, n, K, B, N', p`, the pieces and `ρ ≥ R` of a zero cell."""
    c, R = qd(z[0]), qd(z[3])
    e = math.frexp(float(R))[1] - 24
    rho = Fraction(math.ceil(float(R) * 2.0 ** -e)) * Fraction(2) ** e
    ws = z[4:]
    j = 0 if c > 0 else int(mp.ceil(-c)) + 1
    dist = min([abs(c + i) for i in range(j)] + [c + j])
    N = max(len(ws) - NDD + 2, math.ceil(90 / float(log((c + j) / R, 2))))
    Np = max(len(ws) - NDD + 2, math.ceil(90 / float(log(dist / R, 2))))
    Q = cell_coefs(ws)
    T = taylor_lg(c, len(Q) + 12)[1:]
    D = psub(Q, T)

    def check(x, h):
        q = pshift(Q, x)
        lb = abs(q[0]) - h * pabs(q[1:], h)
        return pabs(pshift(D, x), h) <= mpf(2) ** -73 * lb * (1 - mpf(2) ** -12)
    a0 = qd(z[1]) + qd(z[2])
    assert abs(a0 - (lgabs(c) if c not in (1, 2) else 0)) <= abs(a0) / mpf(2) ** 106, (c, a0)
    m = pieces(check, mpf(rho.numerator) / rho.denominator)
    return (j, N, 100, 110, 110, Np, 200, m, f'{rho.numerator} / {rho.denominator}')


CERT = OUT + '/FastCert'


def cert_module(name, stmt, what, proof):
    return f'''/-
Generated by `tools/gen/gamma/gen_gamma64fast.py`; do not edit.

{what}
-/
module

public import Mathri.Lgamma.F64.CR.FastCheck

@[expose] public section

namespace Mathri.Lgamma.F64.CR.FastCert.{name}

open Mathri.Lgamma Mathri.Lgamma.F64.CR.FastData

set_option maxRecDepth 100000 in
set_option exponentiation.threshold 2000 in
theorem ok : {stmt} := by
  {proof}

end Mathri.Lgamma.F64.CR.FastCert.{name}
'''


def cert(kind, k, ws):
    name = f'{kind}{k}'
    if kind == 'Z':
        a = zparams(ws)
        stmt = f"zfOKw (zf.getD {k} [])\n    ⟨{', '.join(map(str, a))}⟩ = true"
        what = f'The zero cell {k} of `zf` passes its check (`Mathri.Lgamma.zfOKw`).'
    else:
        data, fn, cn = ('tgC', 'tgOKw', 'Γ') if kind == 'T' else ('lgC', 'lgOKw', 'log Γ')
        m = cell_pieces(kind, k, ws)
        params = ', '.join(map(str, CELL + (m,)))
        stmt = f"{fn} ({data}.getD {k} []) (cc {k})\n    ⟨{params}⟩ = true"
        what = f'The cell {k} of `{data}` (`{cn}`) passes its check (`Mathri.Lgamma.{fn}`).'
    text = as_module(cert_module(name, stmt, what, 'decide +kernel'), lean=True)
    open(f'{CERT}/{name}.lean', 'w').write(text)


def assembly(counts):
    imports = ''.join(f'import Mathri.Lgamma.F64.CR.FastCert.{kind}{k}\n'
                      for kind, n in counts for k in range(n))
    nz = dict(counts)['Z']
    body = ''
    for kind, n, thm, stmt in (
            ('T', 33, 'tg_ok', 'tgOKw (tgC.getD k []) (cc k) a'),
            ('L', 33, 'lg_ok', 'lgOKw (lgC.getD k []) (cc k) a'),
            ('Z', nz, 'zf_ok', 'zfOKw (zf.getD k []) a')):
        P = 'ZfP' if kind == 'Z' else 'CellP'
        cases = ''.join(f'  | {k}, _ => ⟨_, {kind}{k}.ok⟩\n' for k in range(n))
        body += (f'theorem {thm} (k : ℕ) (hk : k < {n}) : ∃ a : {P}, {stmt} = true :=\n'
                 f'  match k, hk with\n{cases}  | _ + {n}, h => absurd h (by omega)\n\n')
    return f'''/-
Generated by `tools/gen/gamma/gen_gamma64fast.py`; do not edit.

Every cell of the fast paths of the correctly rounded binary64 `tgamma` and `lgamma` passes its
check: `tg_ok`, `lg_ok` (`tgC`, `lgC`) and `zf_ok` (the zero cells `zf`).
-/
module

public import Mathri.Lgamma.F64.CR.FastCheck
{imports}
@[expose] public section

namespace Mathri.Lgamma.F64.CR.FastCert

open Mathri.Lgamma Mathri.Lgamma.F64.CR.FastData

theorem zf_length : zf.length = {nz} := by rfl

{body}end Mathri.Lgamma.F64.CR.FastCert
'''


def certs(only):
    """The certificates, from the words of the data module."""
    src = open(OUT + '/FastData.lean').read()

    def table(name):
        sec = src[src.index(f'def {name} '):]
        sec = sec[:sec.index(']]')+1]
        return [[int(x, 16) for x in e.split(',')] for e in re.findall(r'\[([^\[\]]*)\]', sec)]
    tabs = {'T': table('tgC'), 'L': table('lgC'), 'Z': table('zf')}
    os.makedirs(CERT, exist_ok=True)
    for kind, t in tabs.items():
        for k, ws in enumerate(t):
            if only is None or only == f'{kind}{k}':
                cert(kind, k, ws)
    if only is None:
        text = as_module(assembly([(kind, len(t)) for kind, t in tabs.items()]), lean=True)
        open(OUT + '/FastCert.lean', 'w').write(text)


def main():
    if '--cert' in sys.argv:
        rest = sys.argv[sys.argv.index('--cert') + 1:]
        certs(rest[0] if rest else None)
        return
    tg, lg, zs, C, ln = cells('tg'), cells('lg'), zcells(), consts(), lntab()
    for name, cs in (('tg', tg), ('lg', lg)):
        print(name, 'max err 2^%.1f' % max(float(log(e, 2)) for _, e in cs), file=sys.stderr)
    print('zero max err 2^%.1f' % max(float(log(z[4], 2)) for z in zs), file=sys.stderr)
    path = os.path.join(OUT, 'FastData.lean')
    open(path, 'w').write(as_module(lean(tg, lg, zs, C, ln), lean=True))
    if '--header' in sys.argv:
        open(sys.argv[sys.argv.index('--header') + 1], 'w').write(header(tg, lg, zs, C, ln))


main()
