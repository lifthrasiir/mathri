#!/usr/bin/env python3
"""Write the tables and the certificates of the binary64 modified Bessel functions (docs/besselin.md):

    i: Mathri/Special/BesselIn/F64/{Data,Cert,Cert/*}.lean
    k: Mathri/Special/BesselK/F64/{Data,Cert,Cert/*}.lean

A table has 128 rows of 16 words (K_0, K_1: 256). For I_n the rows 0 to 114 hold `2^σ·e^(-a)·I_n(a)/a^n`, σ = 4, 9, 14, around the center of
their interval of `3 + a`, 32 to a binade; the rows 115 to 117 hold `2^16·√a·e^(-a)·I_n(a)` in `1/a` around `k/64`. For K_n the
rows hold `8·e^x·K_n(x)` from 1/64 (K_0, K_1: 176) or 1 (K_2: 80) to 32, 16 to a binade of `x`, and the next three
`8·√x·e^x·K_n(x)`. A row is the slope as a pair, 8 further coefficients, the value as a pair, the center. The certificates are
those of `Mathri.Special.BesselI.F64.cellOK` and `farRowOK`.

    build/venv-m4/Scripts/python.exe -X utf8 tools/gen_bessel64.py i k
"""
import os
import sys
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Q

from mpmath import mp, mpf, polyval

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import erfrow as er  # noqa: E402
from cellfit import fit, word  # noqa: E402
from erfcell import cheb, dq  # noqa: E402
from gen_bessel import GEN, ser_far, tay_i, tay_k, words, write  # noqa: E402
from gen_fresnel64 import CFG, comp, near, up_q  # noqa: E402

mp.prec = 700
P, SIG, NT, NF = 280, (4, 9, 14), 20, 32
FAR = 3
KI = 556044384009569206937972765392017252154680  # `kI` and `kK` of FarSer.lean
KK = 1746864951874324520185341367086447298017488

GEN = GEN.replace('gen_bessel', 'gen_bessel64')


class Kind:
    def __init__(self, kind):
        self.I = kind == 'I'
        self.name, self.mod = ('BesselIn', 'Mathri.Special.BesselIn.F64') if self.I else ('BesselK', 'Mathri.Special.BesselK.F64')
        self.near = (115,) * 3 if self.I else (176, 176, 80)
        self.base = (0x8010,) * 3 if self.I else (0x3f90, 0x3f90, 0x3ff0)
        self.sh, self.delta = (47, 3) if self.I else (48, 0)

    def F(self, n):
        return f'(fun x => 2 ^ {SIG[n]} * lapI {n} 0 x)' if self.I else f'(kF {n})'

    def far(self, n):
        return (f'(gI 46 {n}) (qI {n}) (1 / 2 ^ 122) (1 / 2 ^ 43)' if self.I
                else f"(gK' 28 {n}) qK (1 / 2 ^ 122) (1 / 2 ^ 68)")


def cert(T, S, s, b, c, D=Q(0)):
    """The words and the certificate of the row with the Taylor coefficients `T`; `S` its integers in `2^-100`."""
    r = mpf(b) / 2 ** s
    f = T[1:]
    k = fit(lambda z: polyval(f[:0:-1], z), lambda z: mpf(1), r, range(8), npts=20, it=6)
    h, l = er.dd(f[0])
    ws = [h, word(float(Q(round(dq(l) * 2 ** 150), 2 ** 150)))] + [word(k[m]) for m in range(8)] + er.dd(T[0]) + [word(float(c)), 0]
    p = [dq(ws[0]) + dq(ws[1])] + [dq(w) for w in ws[2:10]]
    A = []
    for k in range(max(len(p), len(S))):
        q = (p[k] if k < len(p) else 0) * 2 ** 160
        assert Q(q).denominator == 1
        A.append(int(q) - (2 ** 60 * S[k] if k < len(S) else 0))
    m = len(A) - 1
    pol = [x * 2 ** (m - k) for k, x in enumerate(comp(s, 0, b, A))]
    E1 = up_q(Q(sum(map(abs, cheb(0, 1, pol))), 2 ** (s * m + m))) + 1
    y = near(T[0], 120)
    errc = abs(dq(ws[10]) + dq(ws[11]) - Q(y, 2 ** 120)) + Q(1, 2 ** 107)
    errp = Q(E1, 2 ** 160) + Q(4, 2 ** 64)
    R = Q(b, 2 ** s)
    Er, Lm = er.ker2(CFG, (b * 2 ** (256 - s), 0, 0, 0, 112), ws[:12], 0)
    E = up_q((Q(Er, 2 ** 256) + errc + R * errp) * 2 ** 100)
    lo = int((abs(Q(y, 2 ** 120)) - Q(1, 2 ** 107) - er.pabs([Q(0)] + p, R) - R * errp) * 2 ** 100 // 1)
    m = -int(-(E + D * 2 ** 100) * 2 ** 62 // (lo - D * 2 ** 100))
    assert 20 * Lm * 2 ** 110 <= 39 * lo * 2 ** 256
    C = f'⟨{s}, 0, {b}, {b},\n  [{", ".join(map(str, S))}],\n  {E1}, {y}, {Er}, {Lm}, {E}, {lo}⟩'
    return ws + [0, 0], C, m


def near_row(a):
    kind, n, j = a
    s = 60
    if kind == 'I':
        e, i = divmod(j + 16, 32)
        w, t, sig, M, low, NT = Q(2) ** (e + 1), 5, SIG[n], 8, 2 ** s, 20
        c, r = w * (1 + Q(2 * i + 1, 64)) - 3, w / 64
    else:
        e, i = divmod(j, 16)
        w, t, sig, M, low = Q(2) ** (e - (0 if n == 2 else 6)), 7, 3, 256, -2 ** (s - 3)
        if w < Q(1, 4):  # the rest of Taylor's formula by `tayKFs`
            t, M, low = 11, 512, -2 ** (s - 8)
        c, r = w * (1 + Q(2 * i + 1, 32)), w / 32
    b = int((r + Q(1, 2 ** 39)) * 2 ** s)
    a = int(c * 2 ** t)
    en = a * 2 ** (s - t) + low - b
    ok = lambda N: 2 ** sig * b ** N * 2 ** s * M * 2 ** 64 <= 3 * en ** (N + 1)  # noqa: E731
    if kind == 'K':
        NT = next(N for N in range(14, 40) if ok(N))
    assert ok(NT), a
    T = [x * mpf(2) ** sig for x in (tay_i if kind == 'I' else tay_k)(n, mpf(c.numerator) / c.denominator, NT + 8)]
    S = [near(x, 100) for x in T[1:NT + 1]]
    ws, C, m = cert(T, S, s, b, c)
    g = -(-a // 2 ** t)
    if kind == 'I':
        tay = f'tayIOK {P} {sig} {NT} {200 if c > 16 else 150} 130 {g} {n} {t} {a} {en}'
    else:
        tay = f'{f"tayKOKs {P}" if M == 512 else f"tayKOK {P} {sig}"} {NT} 150 110 90 {g} {a.bit_length() - 1} {n} {t} {a} {en} Const.G'
    return ws, C, m, (a, t), tay


def pshift(g, c):
    g = list(g)
    for i in range(len(g)):
        for k in range(len(g) - 2, i - 1, -1):
            g[k] += c * g[k + 1]
    return g


def far_row(a):
    kind, n, k = a
    K = Q(2 ** 16, 3 if n == 2 else 1) * Q(KI, 2 ** 140) if kind == 'I' else 8 * Q(KK, 2 ** 140)
    c = Q(k, 64)
    G = [K * x for x in pshift(ser_far(kind, n, 46 if kind == 'I' else 28), c)]
    T = [mpf(x.numerator) / x.denominator for x in G]
    S = [near(x, 100) for x in T[1:NF + 1]]
    b = 2 ** (60 - 7)
    rest = sum(abs(x - (Q(S[i], 2 ** 100) if i < min(NF, len(S)) else 0)) * Q(1, 128) ** i for i, x in enumerate(G[1:]))
    assert rest <= Q(3, 2 ** 64), float(rest * 2 ** 64)
    return cert(T, S, 60, b, c, Q(1, 2 ** (42 if kind == 'I' else 60)))


def rows(kind, per=10):
    k = Kind(kind)
    modp, out = k.mod, f'{k.name}/F64'
    keys = [(kind, n, j) for n in range(3) for j in range(k.near[n])]
    with ProcessPoolExecutor(6) as ex:
        R = {x[1:]: r for x, r in zip(keys, ex.map(near_row, keys, chunksize=5))}
    F = {(n, j): far_row((kind, n, j)) for n in range(3) for j in range(FAR)}
    fs = '`i0`, `i1`, `i2`, `i0e` and `i1e`' if k.I else '`k0`, `k1`, `k2`, `k0e` and `k1e`'
    o = [f'/-\n{GEN}\n\nThe tables of the binary64 {fs}: 128 rows of 16 words each{"" if k.I else " (`T0`, `T1`: 256)"}.\n-/', '',
         f'namespace {modp}.Data', '', 'set_option maxRecDepth 100000', '']
    for n in range(3):
        t = sum((R[n, j][0] for j in range(k.near[n])), []) + sum((F[n, j][0] for j in range(FAR)), [])
        assert len(t) == 16 * (k.near[n] + FAR)
        t += [0] * (2048 * (1 + (len(t) > 2048)) - len(t))
        doc = (f'`2^{SIG[n]}·e^(-a)·I_{n}(a)/a^{n}` and of `2^16·√a·e^(-a)·I_{n}(a)`' if k.I
               else f'`8·e^x·K_{n}(x)` and of `8·√x·e^x·K_{n}(x)`')
        o.append(words(f'T{n}', f'The rows of {doc}.', t, 'List (BitVec 64)', suf='#64', per=4))
        print(f'{kind}{n}: rows {max(R[n, j][2] for j in range(k.near[n]))}/2^62, for large a {max(F[n, j][2] for j in range(FAR))}/2^62')
    write(f'{out}/Data.lean', '\n'.join(o + [f'end {modp}.Data', '']))
    names = [[] for _ in range(3)]
    im = (['import Mathri.Special.BesselI.F64.Rows', 'import Mathri.Special.BesselI.F64.Tay'] if k.I else
          ['import Mathri.Special.BesselI.F64.Rows', 'import Mathri.Special.BesselK.F64.Rows', 'import Mathri.Special.BesselK.F64.RowsLow',
           'import Mathri.Special.BesselK.Const'])
    ns = ('open Mathri.Special.BesselI Mathri.Special.BesselI.F64 Mathri.Special.F64.TayRow' if k.I else
          'open Mathri.Special.BesselI Mathri.Special.BesselI.F64 Mathri.Special.BesselK Mathri.Special.BesselK.F64 '
          'Mathri.Special.F64.TayRow')
    for n in range(3):
        B = k.base[n]
        for i in range(0, k.near[n], per):
            nm = f'T{n}_{i // per}'
            names[n].append(nm)
            o = [f'/-\n{GEN}\n\nThe rows from {i} on of `Data.T{n}`.\n-/', f'import {modp}.Data', *[x for x in im if 'RowsLow' not in x or n < 2 and i < 64], '',
                 f'namespace {modp}.Cert.{nm}', '', 'open Mathri.Erf (rowW rwAt)', ns,
                 'open Mathri.Special.F64.LogRow (rowS)', '', 'set_option maxRecDepth 100000', '']
            for j in range(i, min(i + per, k.near[n])):
                ws, C, m, (a, t), tay = R[n, j]
                assert m <= (32 if k.I and j == 0 else 164)

                def st(x):
                    return (f'cellOK (rowW Data.T{n} (rowS {j}) (rowS {j})) (rwAt Data.T{n} (rowS {j}) 12) (({B} + {j}) * 2 ^ {k.sh})\n'
                            f'    (({B} + {j} + 1) * 2 ^ {k.sh}) {k.delta} {x} = true')
                F1 = k.F(n)
                o += [f'def C{j} : RowC := {C}', '', f'theorem t{j} : {tay} C{j} = true := by decide +kernel', '',
                      f'theorem c{j} : {st(f"{a} {t} {m} C{j}")} := by decide +kernel', '',
                      f'theorem r{j} : ∃ a t m, ∃ C : RowC, {st("a t m C")} ∧\n'
                      f'    Tay {F1} ((a : ℝ) / 2 ^ t) C := ⟨{a}, {t}, {m}, C{j}, c{j}, {"tayI" if k.I else f"tayKF{'s' if 'OKs' in tay else ''} Const.G_ok"} t{j}⟩', '']
            write(f'{out}/Cert/{nm}.lean', '\n'.join(o + [f'end {modp}.Cert.{nm}', '']), private=r'[Ctc]\d+',
                  private_imports=r'.*F64\.Tay|.*\.Const|.*\.RowsLow')
    o = [f'/-\n{GEN}\n\nThe checks of the tables of `Data` together.\n-/', f'import {modp}.Data',
         'import Mathri.Special.BesselI.F64.Rows', 'import Mathri.Special.BesselI.F64.FarSer', 'import Mathri.Special.BesselI.F64.Far',
         *([] if k.I else ['import Mathri.Special.BesselK.F64.Rows']),
         *[f'import {modp}.Cert.{x}' for x in sum(names, [])], '', f'namespace {modp}.Cert', '',
         'open Mathri.Erf (rowW rwAt)', ns, 'open Mathri.Special.F64.LogRow (rowS)', '', 'set_option maxRecDepth 100000', '']
    for n in range(3):
        B, N, nb = k.base[n], k.near[n], len(names[n])
        F1 = k.F(n)
        for b in range(nb):
            hi = min(b * per + per, N)
            o.append(f'theorem rows{n}_{b} {{j : ℕ}} (h0 : {b * per} ≤ j) (h1 : j < {hi}) : ∃ a t m, ∃ C : RowC,\n'
                     f'    cellOK (rowW Data.T{n} (rowS j) (rowS j)) (rwAt Data.T{n} (rowS j) 12) (({B} + j) * 2 ^ {k.sh})\n'
                     f'    (({B} + j + 1) * 2 ^ {k.sh}) {k.delta} a t m C = true ∧ Tay {F1} ((a : ℝ) / 2 ^ t) C := by\n  interval_cases j\n'
                     + '\n'.join(f'  · exact T{n}_{b}.r{j}' for j in range(b * per, hi)) + '\n')
        o.append(f'theorem rows{n} : RowsOK Data.T{n} {B} {k.sh} {k.delta} {N} {F1} := by\n  intro j hj\n'
                 + '\n'.join(f'  by_cases h{b + 1} : j < {b * per + per}\n  · exact rows{n}_{b} '
                             f'({"Nat.zero_le _" if b == 0 else f"not_lt.1 h{b}"}) h{b + 1}' for b in range(nb - 1))
                 + f'\n  exact rows{n}_{nb - 1} (not_lt.1 h{nb - 1}) hj\n')
        for j in range(FAR):
            o += [f'def F{n}_{j} : RowC := {F[n, j][1]}', '',
                  f'theorem far{n}_{j} : farRowOK Data.T{n} {N} {k.far(n)} {j} F{n}_{j} = true := by '
                  'decide +kernel', '']
        o += [f'theorem far{n} : FarOK Data.T{n} {N} {k.far(n)} := by\n  intro k hk\n'
              '  interval_cases k\n' + '\n'.join(f'  · exact ⟨_, far{n}_{j}⟩' for j in range(FAR)), '']
    write(f'{out}/Cert.lean', '\n'.join(o + [f'end {modp}.Cert', '']), private_imports=r'.*\.Cert\.T\d_\d+',
          private=r'rows\d_\d+|far\d_\d|F\d_\d')


if __name__ == '__main__':
    for a in sys.argv[1:]:
        rows(a.upper())
