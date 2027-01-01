#!/usr/bin/env python3
"""Write the certificates of the zeros of the binary64 Bessel functions beyond 44 (docs/besselj.md).

For every binade, no binary64 number is within `H` of a zero of `x + φ(x) - π/4 - kπ/2` (`j`: of `a + φ(a) - 1/4 - k`, with the
phase of `J1(πa)` in turns). The zeros are taken in blocks: over a block they are nearly on a line, and one step of the Euclidean
algorithm bounds the residues of a line (Mathri/Special/BesselJ/Blocks.lean, Chunk.lean).

    .venv-win/Scripts/python.exe -X utf8 tools/gen/bessel/gen_bessel_j64_blocks.py
"""
import os
import re
import sys
from multiprocessing import Pool

import mpmath as mp

import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
import gen_bessel_j as g  # noqa: E402
from gen_bessel_j64 import HEAD, OPT, cheb, series  # noqa: E402

mp.mp.prec = 500
Q = 160
QQ = 1 << (2 * Q)
CHUNK, MODULE = 250, 16000
A0 = int(mp.nint(mp.pi * mp.mpf(2) ** (Q - 2)))
HEAD = HEAD.replace('gen_bessel_j64.py', 'gen_bessel_j64_blocks.py')
# log2 of the distance, just below the least one of the binade
NEAR = {'0': {5: -54.5, 6: -53.5, 7: -55.5, 8: -53.5, 9: -52.5}, '1': {5: -52, 6: -52, 7: -53, 8: -54.5, 9: -52}, 'j': {4: -54.5, 5: -53, 6: -52, 7: -52, 8: -53.5}}


def alt(T, p):
    v = 0
    for c in reversed(p):
        v = max(c - (T * v >> Q), 0)
    return v


def phi(p, X):
    y = QQ // X
    return y * alt(y * y >> Q, p) >> Q


def miss(M, a, b, n, w):
    """`miss` of Mathri/Special/Real/Window.lean: `(a·i + b) mod M ≥ w` for `i < n`."""
    for _ in range(400):
        e = a * (n - 1) + b
        if e + 1 <= M and w <= b:
            return True
        if M + 1 <= 2 * a and a <= M:
            a, b = M - a, e % M
        elif w <= a and a >= 1:
            M, a, b, n = a, (a - M % a) % a, b % a, e // M + 1
        else:
            return False
    return False


class Binade:
    def __init__(s, p, sg, it, e, A, H, S, last):
        s.p, s.sg, s.it, s.e, s.A, s.H, s.S = p, sg, it, e, A, H, S
        s.L, s.M, s.C = 1 << (Q + e), 1 << (Q + e - 52), last + 260
        q0 = p[1] if len(p) > 1 else 0
        s.dv = -(-p[0] * (S + 1) ** 2 * 2 ** 7 // (4 * 2 ** (3 * e) * 2 ** (2 * Q)))
        s.e3 = -(-(q0 + 2 ** (3 * e)) // 2 ** (3 * e))

    def solve(s, z, G):
        for _ in range(s.it + 1):
            f = phi(s.p, G)
            X = z - f if s.sg else z + f
            if X < s.L:
                return None
            d, G = abs(X - G), X
        return X, d

    def one(s, n, z, X, a, E):
        z1 = z + n * s.A
        r = s.solve(z1, X + a * n)
        if r is None:
            return None
        X1, d = r
        E1, a1 = (d >> (2 * s.e)) + s.C, (X1 - X) // n
        if a1 > s.S:
            return None
        if n == 1:
            m = s.H + E
            w = m + m // 128 + 2
            ok = 2 * w <= (X + w) % s.M
        else:
            m = s.H + E + E1 + (n * n * s.dv >> 7) + s.e3
            w = m + n + m // 128 + 2
            ok = miss(s.M, a1 % s.M, (X + w) % s.M, n, 2 * w)
        return (z1, X1, a1, E1) if ok else None

    def cover(s, st, k, k1):
        out, n, run = [], max(1, int(2 ** ((4 * s.e - 52) / 3.))), 0
        lim = n * 4
        while k < k1:
            m = n0 = min(n, k1 - k)
            while True:
                r = s.one(m, *st)
                if r:
                    break
                assert m > 1, (s.e, k)
                m = max(1, m * 3 // 4)
            out.append((k, st, m))
            k += m
            st = r
            if m == n:
                run += 1
                if run >= 16 and n < lim:
                    n, run = n * 5 // 4 + 1, 0
            elif m < n0:
                run = 0
                n = max(1, (n + m) // 2) if len(out) % 4 == 0 else n
        return out


def job(t):
    nm, e = t
    j, nu = nm == 'j', 0 if nm == '0' else 1
    N, it = (7, 4) if e < 7 else (5, 2) if e < 10 else (4, 1) if e < 14 else (3, 1) if e < 20 else (2, 0) if e < 40 else (1, 0)
    c = [mp.mpf(v.numerator) / v.denominator for v in series(nu, 34)[0]]
    if j:
        c = [v / mp.pi ** (2 * i + 2) for i, v in enumerate(c)]
    c = [c[0]] + cheb(c[1:30], 1 / mp.mpf(14 if j else 44) ** 2, 13)
    p = [int(mp.nint(abs(v) * 2 ** Q)) for v in c[:N]]
    A, o = (1 << Q, 1 << (Q - 2)) if j else (2 * A0, A0)
    eta = NEAR[nm].get(e, -57 if j or e == 10 else -58 if e < 16 else -61 if e < 40 else -64)
    lo = 44 if e == 5 and not j else 1 << e
    k0, k1 = max(0, ((lo << Q) - o) // A), ((2 << (e + Q)) - o) // A + 2
    b = Binade(p, nu == 1, it, e, A, int(mp.mpf(2) ** (Q + eta)), (1 << Q) * (101 if j else 159) // 100, k1)
    while b.solve(k0 * A + o, k0 * A + o) is None:
        k0 += 1
    z = k0 * A + o
    X, d = b.solve(z, z)
    out = b.cover((z, X, A, (d >> (2 * e)) + b.C), k0, k1)
    ch = [(out[i][0], out[i][1][1], out[i][1][2], [v[2] for v in out[i:i + CHUNK]]) for i in range(0, len(out), CHUNK)]
    return t, dict(p=p, s=nu == 1, i=it, e=e, A=A, o=o, M=b.M, S=b.S, H=b.H, C=b.C, dv=b.dv, e3=b.e3, lo=lo, k0=k0, k1=k1, ch=ch)


def covers():
    todo = [(n, e) for n in '01' for e in range(5, 63)] + [('j', e) for e in range(4, 25)]
    with Pool(6) as pool:
        return dict(pool.imap_unordered(job, todo[::-1]))


def modules(r, nm):
    """The binades of a function, in groups of about MODULE blocks."""
    out, n = [[]], 0
    for e in sorted(k[1] for k in r if k[0] == nm):
        m = sum(len(c[3]) for c in r[nm, e]['ch'])
        if n and n + m > MODULE:
            out.append([])
            n = 0
        out[-1].append(e)
        n += m
    return out


def main():
    r = covers()
    src = open(os.path.join(g.ROOT, 'F64/Cert/AsyC.lean'), encoding='utf-8').read()
    for nm in '01j':
        for i, es in enumerate(modules(r, nm)):
            mod = 'Blk%s%d' % (nm.upper(), i)
            what = '`J1(πa)`, with `a` and the phase in turns' if nm == 'j' else '`J_%s` and `Y_%s`' % (nm, nm)
            t = HEAD % ('The distance of the binary64 numbers from 2^%d to 2^%d to the zeros of the asymptotic form of %s.' % (es[0], es[-1] + 1, what))
            t += 'import Mathri.Special.BesselJ.Chunk\n' + ('' if nm == 'j' else 'import Mathri.Special.BesselJ.F64.Cert.AsyC\n')
            t += '\nnamespace Mathri.Special.BesselJ.F64.Cert.%s\n\nopen Mathri.Special.BesselJ.Blocks\n\n' % mod + OPT
            for e in es:
                b = r[nm, e]
                n = '%d' % e
                t += '/-! ## From 2^%d on -/\n\ndef b%s : Bn := ⟨%d, %s, %s, %d, %d, %d, %d, %d, %d, %d, %d, %d, %d⟩\n' % (
                    e, n, Q, b['p'], 'true' if b['s'] else 'false', b['i'], e, b['A'], b['o'], b['M'], b['S'], b['H'], b['C'], b['dv'], b['e3'])
                t += 'theorem ok%s : b%s.ok = true := by decide +kernel\n' % (n, n)
                t += 'theorem ed%s : edges b%s %d %d %d = true := by decide +kernel\n' % (n, n, b['lo'], b['k0'], b['k1'])
                if nm != 'j':
                    D = re.search(r'ok%sa : asyD \d+ \d+ \d+ (\d+)' % nm, src).group(1)
                    t += 'theorem ph%s : samePh b%s %d %s AsyC.p%s = true := by decide +kernel\n' % (n, n, b['lo'], D, nm)
                cs = b['ch']
                for q, (k, X, a, l) in enumerate(cs):
                    t += 'theorem c%s_%d : chunk b%s %d %d %d %s = true := by decide +kernel\n' % (n, q, n, k, X, a, l)
                ends = [c[0] for c in cs[1:]] + [b['k1']]
                one = lambda q: '(chunk_spec ok%s hτ hZ (k₁ := %d) c%s_%d (by decide))' % (n, ends[q], n, q)
                pf = one(0)
                for q in range(1, len(cs)):
                    pf = '(%s.add\n    %s)' % (pf, one(q))
                t += 'theorem cov%s {τ Z : ℝ} (hτ : |τ - b%s.A| ≤ 1) (hZ : |Z - b%s.o| ≤ 1) : Cov b%s τ Z %d %d :=\n  %s\n\n' % (
                    n, n, n, n, b['k0'], b['k1'], pf[1:-1])
            g.write('F64/Cert/%s.lean' % mod, t + 'end Mathri.Special.BesselJ.F64.Cert.%s\n' % mod)
            print(mod, es[0], es[-1], sum(len(c[3]) for e in es for c in r[nm, e]['ch']), 'blocks', len(t) // 1024, 'KB')
    near()
    near_j()
    pitop()


def near():
    """The bounds of the cold path in every binade below 2^63, `Cert/Near0.lean` and `Cert/Near1.lean`."""
    for nm, a in (('0', 4102), ('1', 12298)):
        where = {}
        for q in range(4):
            t = open('Mathri/Special/BesselJ/F64/Cert/Blk%s%d.lean' % (nm, q), encoding='utf-8').read()
            for m in re.finditer(r'theorem ed(\d+) : edges b\d+ (\d+)', t):
                where[int(m[1])] = ('Blk%s%d' % (nm, q), int(m[2]))
        es = sorted(where)
        assert es == list(range(5, 63))
        D = re.search(r'ok%sa : asyD \d+ \d+ \d+ (\d+)' % nm, open('Mathri/Special/BesselJ/F64/Cert/AsyC.lean', encoding='utf-8').read()).group(1)
        t = HEAD % ('The bounds of the cold path of `j%s` and `y%s` from 44 to 2^63, a binade at a time, and beyond.' % (nm, nm))
        t += 'import Mathri.Special.BesselJ.F64.ColdZ\nimport Mathri.Special.BesselJ.F64.ColdData\n'
        t += ''.join('import Mathri.Special.BesselJ.F64.Cert.Blk%s%d\n' % (nm, q) for q in range(4))
        t += '\nnamespace Mathri.Special.BesselJ.F64.Cert.Near%s\n\nopen Mathri.F64 Mathri.Special.BesselJ Mathri.Special.BesselJ.F64\n\n' % nm + OPT
        P = '(ph %s AsyC.p%s x)' % (D, nm)
        hF = '(hF : |ph %s AsyC.p%s x| ≤ 32 / x * ((%d : ℕ) / 2 ^ 20))' % (D, nm, a)
        for e in es:
            m, lo = where[e]
            t += 'private theorem n%d {x : ℝ} (gx : OnGrid x) (hx : ((%d : ℕ) : ℝ) ≤ x) (hx\' : x ≤ 2 ^ (%d + 1)) %s : Near ColdData.c%s (2 ^ %d) x %s :=\n' % (
                e, lo, e, hF, nm, 200 if e < 10 else 190, P)
            t += '  near_of %s.ok%d (by decide +kernel) %s.cov%d %s.ed%d %s.ph%d gx hx hx\' hF\n' % ((m, e) * 4)
        for name, part, T, top in (('nearA', es[:5], 200, 10), ('nearB', es[5:], 190, 63)):
            lo = where[part[0]][1]
            t += '\ntheorem %s {x : ℝ} (gx : OnGrid x) (hx : %d ≤ x) (hx\' : x ≤ 2 ^ %d) %s : Near ColdData.c%s (2 ^ %d) x %s := by\n' % (
                name, lo, top, hF, nm, T, P)
            t += '  have h4 : ((%d : ℕ) : ℝ) ≤ x := by exact_mod_cast hx\n  clear hx\n' % lo
            for e in part[:-1]:
                t += '  rcases le_total x (2 ^ (%d + 1)) with h | h\n  · exact n%d gx h4 h hF\n' % (e, e)
                t += '  replace h4 : ((%d : ℕ) : ℝ) ≤ x := le_trans (by norm_num) h\n  clear h\n' % 2 ** (e + 1)
            t += '  exact n%d gx h4 hx\' hF\n' % part[-1]
        t += '\ntheorem top : nearOK ColdData.c%s (2 ^ 190) %d (2 ^ 63) (3 * 2 ^ 192) = true := by decide +kernel\n' % (nm, a)
        g.write('F64/Cert/Near%s.lean' % nm, t + '\nend Mathri.Special.BesselJ.F64.Cert.Near%s\n' % nm)


def near_j():
    """The bounds of the cold path of `jincpi` in every binade below 2^51, `Jincpi/F64/Cert/Near.lean`."""
    where = {}
    for q in range(3):
        t = open('Mathri/Special/BesselJ/F64/Cert/BlkJ%d.lean' % q, encoding='utf-8').read()
        for m in re.finditer(r'theorem ed(\d+) : edges b\d+ (\d+)', t):
            where[int(m[1])] = ('BlkJ%d' % q, int(m[2]))
    es = sorted(where)
    assert es == list(range(4, 25))
    t = HEAD % 'The bounds of the cold path of `jincpi` from 2^4 to 2^51, a binade at a time.'
    t += 'import Mathri.Special.Jincpi.F64.Near\nimport Mathri.Special.BesselJ.F64.ColdData\nimport Mathri.Special.Jincpi.F64.Cert.Asy\n'
    t += ''.join('import Mathri.Special.BesselJ.F64.Cert.BlkJ%d\n' % q for q in range(3))
    t += '\nnamespace Mathri.Special.Jincpi.F64.Cert.Near\n\nopen Mathri.F64 Mathri.Special.BesselJ Mathri.Special.BesselJ.F64 Mathri.Special.BesselJ.F64.Cert\n\n' + OPT
    hF = '(hF : |φ| ≤ 8 / x * ((15657 : ℕ) / 2 ^ 20))'
    hp = '(hφ : |φ / Real.pi - ph 174 Asy.pT x| ≤ 1 / 2 ^ 100)'
    for e in es:
        m, lo = where[e]
        t += "private theorem n%d {x φ : ℝ} (gx : OnGrid x) (hx : ((%d : ℕ) : ℝ) ≤ x) (hx' : x ≤ 2 ^ (%d + 1)) %s\n    %s : NearJ ColdData.cJ (5 * 2 ^ 198) x φ :=\n" % (
            e, lo, e, hF, hp)
        t += "  nearJ_of %s.ok%d (by decide +kernel) %s.cov%d %s.ed%d (by decide +kernel) gx hx hx' hF hφ\n" % ((m, e) * 3)
    t += "\ntheorem low {x φ : ℝ} (gx : OnGrid x) (hx : 16 ≤ x) (hx' : x ≤ 2 ^ 25) %s\n    %s : NearJ ColdData.cJ (5 * 2 ^ 198) x φ := by\n" % (hF, hp)
    t += '  have h4 : ((16 : ℕ) : ℝ) ≤ x := by exact_mod_cast hx\n  clear hx\n'
    for e in es[:-1]:
        t += '  rcases le_total x (2 ^ (%d + 1)) with h | h\n  · exact n%d gx h4 h hF hφ\n' % (e, e)
        t += '  replace h4 : ((%d : ℕ) : ℝ) ≤ x := le_trans (by norm_num) h\n  clear h\n' % 2 ** (e + 1)
    t += "  exact n%d gx h4 hx' hF hφ\n" % es[-1]
    t += """
theorem big : (List.range 26).all (fun i => nearJOK ColdData.cJ (5 * 2 ^ 198) 15657 (2 ^ (25 + i)) (15 * 2 ^ 248 / 2 ^ (25 + i))) = true := by decide +kernel
"""
    g.write('../Jincpi/F64/Cert/Near.lean', t + '\nend Mathri.Special.Jincpi.F64.Cert.Near\n')


def pitop():
    """The distance to the multiples of π in the binade of 4x, x in the last binade, `Cert/PiTop.lean`."""
    import gen_pidist64 as pd
    from fractions import Fraction as F
    row = pd.binade_row(1025)
    assert pd.binade_ok(row, F(17, 2**64))
    t = HEAD % ('The numbers of 53 bits from 2^1025 to 2^1026 (`4x` for `x` in the last binade) are at least `17·2^-64` away from every multiple of π.')
    t += 'import Mathri.Special.F64.PiDist\nimport Mathri.Real.PiBounds\n\nnamespace Mathri.Special.BesselJ.F64.Cert.PiTop\n\nopen Mathri.F64\n\n' + OPT
    t += 'def row : ℤ × ℤ × ℤ × ℤ × ℤ := (%s)\n' % ', '.join(map(str, row))
    t += 'theorem row_ok : binadeOK Mathri.Real.piLo1300 Mathri.Real.piHi1300 (17 / 2 ^ 64) row = true := by decide +kernel\n'
    t += """
theorem dist {x : ℝ} (gx : OnGrid x) (h : (2 : ℝ) ^ (1025 : ℤ) ≤ |x|) (h' : |x| < 2 ^ ((1025 : ℤ) + 1)) (k : ℤ) (k0 : k ≠ 0) :
    17 / 2 ^ 64 ≤ |x - k * Real.pi| := by
  have := Mathri.Special.F64.dist_of_row Mathri.Real.piLo1300_lt Mathri.Real.lt_piHi1300 row_ok gx h h' k k0
  push_cast at this
  exact this
"""
    g.write('F64/Cert/PiTop.lean', t + '\nend Mathri.Special.BesselJ.F64.Cert.PiTop\n')


if __name__ == '__main__':
    main()
