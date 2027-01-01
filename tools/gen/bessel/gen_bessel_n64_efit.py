#!/usr/bin/env python3
"""The certificates of the tables ExpJ and ExpY of the binary64 jn and yn against the form below x = n (Mathri/Special/BesselN/F64/ExpFit.lean):

    gen_bessel_n64_efit.py [--check]

writes Mathri/Special/BesselN/F64/Cert/ExpF*.lean, or compares them with what is there. It reads the form from ExpData.lean and the tables from
ProgData.lean. For the cell k of the program and the cell j, m of the form it cuts the part of the cell where the program uses the table into strips of
g and these into boxes of omega, by the test of the checks: the sum of the magnitudes of the coefficients around the middle of the box. The numbers are
fixed point, 2^-FP. The differences of the tables from the form (`Tab.dif`), which all strips of a table share, are evaluated by Lean, which needs ExpTab
built. The strips and the differences are kept in build/bessel_n64; without them it takes a few minutes."""
import argparse
import hashlib
import json
import math
import os
import re
import struct
import sys
from fractions import Fraction as Q
from multiprocessing import Pool

import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
from leanval import matrix_def, values

ROOT = os.path.abspath(os.path.join(__file__, '../../../..'))
DIR = os.path.join(ROOT, 'Mathri', 'Special', 'BesselN', 'F64')
FP = 300
ONE = 1 << FP
S = 11          # the grid of the strips
D = 1 << S
THR = 1.23      # of the bound 5/4 of the checks
# the cells of the program, as in ExpTab.lean: 10^-9
GL = [0, 32999999, 52999999, 0, 0, 0]
GH = [33000001, 53000001] + [101000000] * 4
UL = [0, 0, 0, 35087718, 43478259, 54054053]
UH = [35087721] * 3 + [43478262, 54054055, 101000000]
LEN = {'J': [12, 11, 10, 9, 8, 7, 6, 5], 'Y': [14, 14, 14, 13, 13, 13, 12, 12, 12, 11, 11, 11, 10]}
MODS = 24
TABS = 4        # tables a module


def read(f):
    with open(os.path.join(DIR, f), encoding='utf-8') as h:
        return h.read()


def lean(s, nm):
    i = s.index(f'def {nm} :')
    j = s.index(':=', i) + 2
    t = s[j:s.find('\n\n', j)].strip()
    if t[0] != '[':
        return sum((lean(s, x.strip()) for x in t.split('++')), [])
    return json.loads(t)


def words(s, nm):
    i = s.index(f'def {nm} :')
    t = s[i:s.index(']', i)]
    return [Q(struct.unpack('>d', bytes.fromhex(x))[0]) for x in re.findall(r'0x([0-9a-f]{16})#64', t)]


def fx(q):
    return (q.numerator << FP) // q.denominator


def shift(p, a, h):
    """The coefficients of p(a + h z)."""
    p, a, h, n = list(p), fx(a), fx(h), len(p)
    for i in range(n):
        for j in range(n - 2, i - 1, -1):
            p[j] += (p[j + 1] * a) >> FP
    r = ONE
    for i in range(n):
        p[i] = (p[i] * r) >> FP
        r = (r * h) >> FP
    return p


def shift2(M, a, h, b, k):
    M = [shift(r, b, k) for r in M]
    return [list(r) for r in zip(*[shift(c, a, h) for c in zip(*M)])]


def pad(M, n):
    return [r + [0] * (n - len(r)) for r in M]


def diff(form, prog, f, k, j, m):
    """(j + a)·(form - 1 - E)/c in a = c omega - j, b = N g - m."""
    c, N = (1, 10) if f == 'J' else (4, 30)
    M = lean(form, 'wJ' if f == 'J' else f'wY{j}{m}')
    n = max(map(len, M))
    M = pad([[fx(Q(x, 1 << 100)) for x in r] for r in M], n)
    small = words(prog, 'SmallJ')
    C, r, G, q = small[8 * (k + 56):8 * (k + 56) + 4]
    if f == 'J':
        w = words(prog, 'ExpJ')
        w = w[64 * k:64 * k + 64] + small[8 * (k + 56) + 4:8 * (k + 56) + 8]
    else:
        w = words(prog, 'ExpY')
        w = w[128 * k:128 * k + 128] + w[32 * (k + 24):32 * (k + 24) + 32]
    it = iter(w)
    E = pad([[fx(next(it)) for _ in range(l)] for l in LEN[f]], max(LEN[f]))
    assert next(it, None) is None
    E = shift2(E, (Q(j, c) - C) * r, r / c, (Q(m, N) - G) * q, q / N)
    E[0][0] += ONE
    I = max(len(M), len(E))
    n = max(n, len(E[0]))
    M, E = pad(M, n) + [[0] * n] * (I - len(M)), pad(E, n) + [[0] * n] * (I - len(E))
    X = [[x - y for x, y in zip(r, s)] for r, s in zip(M, E)] + [[0] * n]
    return [[(X[i][t] * j + (X[i - 1][t] if i else 0)) // c for t in range(n)] for i in range(I + 1)]


def lo(c, N, j, m, u, b0, b1, l):
    return (5 * (j * D + l) + c * D) * (N * D) ** 2 <= 510 * (m * D + b0) ** 2 * c * D or (j * D + l) * (m * D + b1) * 10 ** 9 <= u * c * D * N * D


def hi(c, N, j, m, u, b0, h):
    return (c * D) ** 3 * (N * D) ** 2 <= 255 * (m * D + b0) ** 2 * (j * D + h) ** 3 or u * c * D * N * D <= (j * D + h) * (m * D + b0) * 10 ** 9


def rng(c, N, j, m, k, b0, b1):
    l, h = 0, D
    for i in range(S, -1, -1):
        if l + (1 << i) <= D and lo(c, N, j, m, UL[k], b0, b1, l + (1 << i)):
            l += 1 << i
        if h >= 1 << i and hi(c, N, j, m, UH[k], b0, h - (1 << i)):
            h -= 1 << i
    return l, h


def cell(key):
    """The first b, the strips [b1, l, h, edges of a], the columns, the rows and log2 of the norm in units of 2^-100."""
    f, k, j, m = key
    c, N = (1, 10) if f == 'J' else (4, 30)
    b = max(0, GL[k] * N * D // 10 ** 9 - m * D)
    if b >= D:
        return [D, [], 0, 0, 0]
    if (m * D + b) * 10 ** 9 >= GH[k] * N * D:
        return [0, [], 0, 0, 0]
    end = min(D, -(-GH[k] * N * D // 10 ** 9) - m * D)
    X = diff(read('ExpData.lean'), read('ProgData.lean'), f, k, j, m)

    def edges(b0, b1, l, h, dep):
        R = shift2(X, Q(l + h, 2 * D), Q(h - l, 2 * D), Q(b0 + b1, 2 * D), Q(b1 - b0, 2 * D))
        if sum(sum(map(abs, r)) for r in R) * (m * D + b1) / (N * D) * 2 ** 55 <= THR * ONE:
            return [h]
        if dep == 0 or h - l < 4:
            return None
        x = (l + h) // 2
        p = edges(b0, b1, l, x, dep - 1)
        q = p and edges(b0, b1, x, h, dep - 1)
        return q and p + q

    out, first = [], b
    while b < end:
        step = end - b
        while True:
            assert step > 0, key
            l, h = rng(c, N, j, m, k, b, b + step)
            e = [] if h <= l else edges(b, b + step, l, h, 4)
            if e is not None:
                break
            step = step * 3 // 4 if step > 3 else step - 1
        b += step
        out.append([b, l, h, e])
    norm = math.log2(sum(sum(map(abs, r)) for r in X) * c / ONE) + 100
    return [first, out, len(X[0]), len(X), norm]


KEYS = [('J', k, 0, 0) for k in range(6)] + [('Y', k, j, m) for k in range(6) for j in range(4) for m in range(3)]


def cells():
    h = hashlib.sha256(''.join(read(f) for f in ('ExpData.lean', 'ProgData.lean')).encode())
    with open(os.path.abspath(__file__), encoding='utf-8') as g:
        t = g.read()
        h.update(t[:t.index('\nKEYS =')].encode())
    p = os.path.join(ROOT, 'build', 'bessel_n64', f'efit-{h.hexdigest()[:16]}.json')
    if not os.path.exists(p):
        with Pool(4) as pool:
            R = []
            for i, r in enumerate(pool.imap(cell, KEYS)):
                R.append(r)
                print(KEYS[i], len(r[1]), 'strips', sum(len(s[3]) for s in r[1]), 'boxes', file=sys.stderr, flush=True)
        os.makedirs(os.path.dirname(p), exist_ok=True)
        with open(p, 'w') as g:
            json.dump(R, g)
    with open(p) as g:
        return dict(zip(KEYS, json.load(g)))


def head(what, imports, ns, opts=True):
    s = f'/-\nGenerated by tools/gen/bessel/gen_bessel_n64_efit.py. {what}\n-/\nmodule\n\n{imports}\n\n@[expose] public section\n\nnamespace Mathri.Special.BesselN.F64.Cert.{ns}\n\n'
    s += 'open Mathri.Special.BesselN.F64.ExpFit Mathri.Special.BesselN.F64.ExpData\n\n'
    return s + ('set_option maxRecDepth 100000\nset_option exponentiation.threshold 3000\n\n' if opts else '')


def files():
    R = cells()
    ths, body, tabs = [], [], []
    for key in KEYS:
        f, k, j, m = key
        b, st, n, rows, norm = R[key]
        T, M, nm = (f'jT {k}', 'wJ', f'j{k}') if f == 'J' else (f'yT {k} {j} {m}', f'wY{j}{m}', f'y{k}{j}{m}')
        P, first = [], b
        for i, (b1, l, h, e) in enumerate(st):
            if l < h:
                bits = math.ceil(norm) + 1
                c = (2 * D - b - b1) // (b1 - b)
                q = next((q for q in range(1, n) if c ** q >= 1 << bits), n) if c > 1 else n
                c = max(c, 1)
                t = (S + 1) * (n + rows - 2) + bits + 1
                ths.append((1.2 + len(e) * q * rows / 600, f'theorem {nm}_{i} : strOK ({T}) (({T}).dif {M}) {S} {t} {n} {q} {c} {json.dumps(e)} {l} {h} {b} {b1} = true := by\n  rw [{nm}_dif]; decide +kernel\n', nm))
                if (nm, T, M) not in tabs:
                    tabs.append((nm, T, M))
                P.append(f'fun _ => ⟨_, _, _, _, _, {nm}_{i}⟩')
            else:
                P.append('fun h => absurd h (by decide)')
            b = b1
        L = ', '.join(f'({x}, {l}, {h})' for x, l, h, _ in st)
        body.append((key, first, L, T, M, nm, P))
    tot = sum(t[0] for t in ths)
    print(f'{len(ths)} theorems, about {tot:.0f} s', file=sys.stderr)
    out, mod, acc = {}, [[] for _ in range(MODS)], 0
    for t in ths:
        mod[min(MODS - 1, int(acc / tot * MODS))].append(t[1:])
        acc += t[0]
    imp = 'public import Mathri.Special.BesselN.F64.ExpTab'
    B = 'Mathri.Special.BesselN.F64.'
    where, vals = {}, values([f'({T}).dif {M}' for _, T, M in tabs], [B + x for x in ('ExpData', 'ProgData', 'ExpFit', 'ExpTab')], [B + 'ExpFit', B + 'ExpData'], 'build/bessel_n64')
    for i in range(0, len(tabs), TABS):
        x = f'ExpT{i // TABS}'
        t = head('The differences of the tables of `ejK` and `eyK` from the form (`Tab.dif`), for all strips of a table.', imp, 'ExpF')
        for (nm, T, M), d in zip(tabs[i:i + TABS], vals[i:]):
            where[nm] = x
            t += matrix_def(f'{nm}_D', d) + f'\ntheorem {nm}_dif : ({T}).dif {M} = {nm}_D := by decide +kernel\n\n'
        out[x + '.lean'] = t + 'end Mathri.Special.BesselN.F64.Cert.ExpF\n'
    for i, m in enumerate(mod):
        out[f'ExpF{i}.lean'] = head('Strips of the tables of `ejK` and `eyK` against the form (`strOK`). The time is the kernel\'s.',
                                  '\n'.join([imp] + [f'import Mathri.Special.BesselN.F64.Cert.{x}' for x in dict.fromkeys(where[t[1]] for t in m)]), 'ExpF') + '\n'.join(t[0] for t in m) + \
            '\nend Mathri.Special.BesselN.F64.Cert.ExpF\n'
    s = head('The strips of every cell, and that they cover what the program uses of it.', '\n'.join([imp] + [f'import Mathri.Special.BesselN.F64.Cert.ExpF{i}' for i in range(MODS)]), 'ExpF')
    for key, first, L, T, M, nm, P in body:
        k = key[1]
        s += f'private theorem {nm} : covOK ({T}) (gLo {k}) (gHi {k}) (uLo {k}) (uHi {k}) {first} [{L}] = true ∧\n    AllS (StrP ({T}) {M}) {first} [{L}] :=\n'
        s += '  ⟨by decide +kernel, ' + ''.join(f'⟨{p},\n    ' for p in P) + 'trivial' + '⟩' * len(P) + '⟩\n\n'
    s += '/-- What the table `T` on the cell `k` needs. -/\ndef CellF (T : Tab) (M : List (List ℤ)) (k : ℕ) : Prop :=\n'
    s += '  ∃ (b₀ : ℕ) (S : List (ℕ × ℕ × ℕ)), covOK T (gLo k) (gHi k) (uLo k) (uHi k) b₀ S = true ∧ AllS (StrP T M) b₀ S\n\n'
    s += 'theorem allJ : ∀ k, k < 6 → CellF (jT k) wJ k\n' + ''.join(f'  | {k}, _ => ⟨_, _, j{k}⟩\n' for k in range(6)) + '  | _ + 6, h => absurd h (by omega)\n\n'
    s += 'theorem allY : ∀ k j m, k < 6 → j ≤ 3 → m ≤ 2 → CellF (yT k j m) (wY j m) k\n'
    s += ''.join(f'  | {k}, {j}, {m}, _, _, _ => ⟨_, _, y{k}{j}{m}⟩\n' for k in range(6) for j in range(4) for m in range(3))
    s += '  | _ + 6, _, _, h, _, _ => absurd h (by omega)\n  | _, _ + 4, _, _, h, _ => absurd h (by omega)\n  | _, _, _ + 3, _, _, h => absurd h (by omega)\n\n'
    out['ExpF.lean'] = s + 'end Mathri.Special.BesselN.F64.Cert.ExpF\n'
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--check', action='store_true')
    a = ap.parse_args()
    bad = 0
    for f, s in files().items():
        p = os.path.join(DIR, 'Cert', f)
        if a.check:
            old = open(p, encoding='utf-8').read() if os.path.exists(p) else None
            if old != s:
                print('differs:', p)
                bad = 1
        else:
            with open(p, 'w', encoding='utf-8', newline='\n') as g:
                g.write(s)
    sys.exit(bad)


if __name__ == '__main__':
    main()
