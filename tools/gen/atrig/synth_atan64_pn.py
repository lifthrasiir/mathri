#!/usr/bin/env python3
"""Write the polynomials of the binary64 `atan`, `asin` and `acos` pN programs and their instances.

For each tier `N`, in `Mathri/Atan/F64/P<N>/`:

* `AtanData`, `AsinData`: the coefficient words with their values, the polynomial `P` as a list of
  rationals (`csL`; for a shifted evaluation also `dsL`, the coefficients in `y = v - 1/2`), the
  derivative `R` of `T(z) = z + z³·P(z²)` times `2^S` (`aR`), and for `atan` the derivative of
  `v·P(v)` times `2^S` (`lR`);
* `AtanCert`, `AsinCert`: the kernel's checks (`decide +kernel`) of the polynomials whose
  nonnegativity gives the approximation bound `ε` (`Mathri.Atan.pn_atan_approx`,
  `pn_asin_approx`) and, for `atan`, the Lipschitz constant `L` (`Mathri.Atan.pn_lip`);
* `AtanPoly`, `AsinPoly`: the evaluation by Estrin's scheme (model `pe`, program `peB`), its error
  `EP` (`sq_mulB`, `sq_fmaB` with numerals), `|P| ≤ MP`, and `AtanPolyOK` / `AsinPolyOK`;
* `AtanPolyNf`, `AsinPolyNf` (the tiers in `NF`): the same coefficients evaluated without FMA (each
  `fma(a, b, c)` is `RN(RN(a·b) + c)`), with the bounds of the FMA-free tail (`pnTailG_err` with
  `nf = true`);
* `Inst`: `mathri_<f>_p<N>` (with FMA, `Mathri.Atan.pnAtanIR` …) and, for the tiers in `NF`,
  `mathri_<f>_p<N>` without FMA (`…NoFma`, `Mathri.Atan.pnAtanGIR true` …).

The coefficients below are rounding-aware fits (each coefficient rounded to binary64 in turn, the
others refitted; the shifted `atan` polynomial then adjusted by a few ulps); `--fit` recomputes the
unshifted ones (slow, minutes) and prints them.

    tools/gen/atrig/synth_atan64_pn.py            # writes the modules
    tools/gen/atrig/synth_atan64_pn.py --fit      # refits and prints the coefficients
"""
import os
import struct
import sys
from fractions import Fraction as F
from math import comb

import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
from leanmod import as_module  # noqa: E402

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../..')


def hx(s):
    return [float.fromhex(t) for t in s.split()]


# atan: N -> (shift, coefficients d₀ … in y = v - shift)
ATAN = {
    3: (F(1, 2), hx('''
        -0x1.09615e90afcd2p-2 0x1.c5e5c41d92f2ep-4 -0x1.c10b0d776cf9dp-5 0x1.dd5caa4cecc7ap-6
        -0x1.08fa5f92357b3p-6 0x1.2ee0b60033e14p-7 -0x1.618d99e2e55cap-8 0x1.a3528125abb0bp-9
        -0x1.f790391d47dffp-10 0x1.316a485080cbcp-10 -0x1.758c728cb53f1p-11 0x1.cc0fbf2edc482p-12
        -0x1.1cf89f9df0a34p-12 0x1.62bafce195a5dp-13 -0x1.bbaef9654ac89p-14 0x1.17db10b54c90fp-14
        -0x1.6168555f826bep-15 0x1.a9f17af8bfa7ep-16 -0x1.0042f2dd661aap-16 0x1.9e2cb32d1509dp-17
        -0x1.5874e876f9394p-17 0x1.1629d6eba56adp-18''')),
    12: (F(0), hx('''
        -0x1.55555555017d6p-2 0x1.99999969713b7p-3 -0x1.249243585cac4p-3 0x1.c71bab5305fe9p-4
        -0x1.7454b4788eb88p-4 0x1.3ad5d3e523307p-4 -0x1.0fc9f3d86faffp-4 0x1.d7da68fae5747p-5
        -0x1.912d238830926p-5 0x1.405deeba655e2p-5 -0x1.c706624e93942p-6 0x1.0e41f4ca37d91p-6
        -0x1.f6256198ecc02p-8 0x1.4ff77240f55a1p-9 -0x1.1cab7da1d534cp-11 0x1.c779d0ea04c99p-15''')),
    27: (F(0), hx('''
        -0x1.55553f3baa503p-2 0x1.99942a6f4f79fp-3 -0x1.244b3c9d34d81p-3 0x1.c324454ec6ac6p-4
        -0x1.62c94e7531e37p-4 0x1.0741748b36f16p-4 -0x1.4c0b7ed2bbc5cp-5 0x1.3a4e725438648p-6
        -0x1.7c7dc0a0e4509p-8 0x1.af2f7f2f1f7c7p-11''')),
}

# asin, acos: N -> coefficients c₀ … of P(v) on [0, 1/4]
# the tiers that also get an FMA-free evaluation (`…PolyNf`) and program (`…NoFma`)
NF = {'atan': [27], 'asin': [2, 10, 26]}
# `…PolyNf` without a program here: the FMA-free `atanpi` tiers run on them
NF_POLY = {'atan': [12]}

ASIN = {
    2: hx('''
        0x1.55555555556d3p-3 0x1.333333331084fp-4 0x1.6db6db82af296p-5 0x1.f1c7157fe987bp-6
        0x1.6e8c5930339dcp-6 0x1.1c42638eb36f5p-6 0x1.cac21a14a2ca0p-7 0x1.70c8fa2b78729p-7
        0x1.79b9b4b6b65aep-7 0x1.1af15e09350c2p-10 0x1.c5e5c78237aaep-6 -0x1.db4a55e4741eep-6
        0x1.323c87172e232p-5'''),
    10: hx('''
        0x1.55555554a5ac7p-3 0x1.333333cf8ced9p-4 0x1.6db6a229bf5b5p-5 0x1.f1d2624b8f41bp-6
        0x1.6de0d1a566e2bp-6 0x1.22b94209ae126p-6 0x1.79dba3301dfc9p-7 0x1.5b31f1dc7caa0p-6
        -0x1.af2b3f00da3a4p-7 0x1.26c555b319f07p-5'''),
    26: hx('''
        0x1.555521c408f9fp-3 0x1.33454bf4bd891p-4 0x1.6b36d0b404ce9p-5 0x1.0eb39aed1959ap-5
        0x1.54c9acde946c6p-7 0x1.5c95f7df7facap-5'''),
}

U = F(1, 2 ** 53)
# the most boxes of one check of degree above 17, four times as many below: the kernel's memory grows
# with them (512 boxes of degree 23: over 8 GB)
MAXBOX = 128
ETA = F(1, 2 ** 200)


# ---------------------------------------------------------------- numbers

def word(x):
    return struct.unpack('<Q', struct.pack('<d', x))[0]


def qlit(q):
    if q.denominator == 1:
        return f'{q.numerator}'
    e = q.denominator.bit_length() - 1
    if q.denominator == 1 << e:
        return f'{q.numerator} / 2 ^ {e}'
    return f'{q.numerator} / {q.denominator}'


def up(x, bits=24):
    """A dyadic `k/2^j ≥ x` with `k` of about `bits` bits."""
    x = F(x)
    if x <= 0:
        return F(0)
    j = bits - (x.numerator.bit_length() - x.denominator.bit_length())
    k = -((-x.numerator * 2 ** j) // x.denominator) if j >= 0 else -((-x.numerator) // (x.denominator * 2 ** -j))
    return F(k, 2 ** j) if j >= 0 else F(k * 2 ** -j)


def unshift(ds, y0):
    """`Σ dₖ (v - y0)^k` in powers of `v`."""
    n = len(ds)
    cs = [F(0)] * n
    for k in range(n):
        for j in range(k + 1):
            cs[j] += F(ds[k]) * comb(k, j) * (-y0) ** (k - j)
    return cs


def zadd(p, q):
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)]


def zmul(p, q):
    r = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            r[i + j] += x * y
    return r


def zshift(j, p):
    r = []
    for x in reversed(p):
        r = zadd([x], zmul([j, 1], r)) if r else [x]
    return r


def zboxes(p, m, nb):
    s = [x * 2 ** (m * (len(p) - 1 - k)) for k, x in enumerate(p)]
    for i in range(nb):
        c = zshift(2 * i + 1, s)
        if sum(abs(y) for y in c[1:]) > c[0]:
            return False
    return True


def scale_int(qs):
    """The least `S` with every `2^S·q` an integer, and those integers."""
    S = max(q.denominator.bit_length() - 1 for q in qs)
    return S, [int(q * 2 ** S) for q in qs]


def least(ok, lo, hi):
    """The least integer in `[lo, hi]` with `ok`, `ok` monotone, `ok(hi)` true."""
    assert ok(hi), 'raise the upper end'
    while lo < hi:
        mid = (lo + hi) // 2
        if ok(mid):
            hi = mid
        else:
            lo = mid + 1
    return hi


def pa_atan(RL, S, E):
    return zadd([2 ** S], zmul(zadd(RL, [-E]), [-1, -1]))


def pb_atan(RL, S, E):
    return zadd(zmul(zadd(RL, [E]), [1, 1]), [-(2 ** S)])


def pa_asin(RL, S, E):
    r = zadd(RL, [-E])
    return zadd([2 ** (2 * S)], zmul(zmul(r, r), [-1, 1]))


def pb_asin(RL, S, E):
    r = zadd(RL, [E])
    return zadd(zmul(zmul(r, r), [1, -1]), [-(2 ** (2 * S))])


def certify_eps(kind, A):
    """`(S, RL, E, m, n)`: `R = 2^-S·RL`, `ε = E/2^S` checked on boxes `zscale m`, `n` boxes."""
    R = [F(a) * (2 * k + 1) for k, a in enumerate(A)]
    S, RL = scale_int(R)
    best = None
    for m in range(6, 12):
        n = 2 ** (m - 1) if kind == 'atan' else 2 ** (m - 3)
        if n > (MAXBOX if len(A) > 17 else 4 * MAXBOX):
            break
        if kind == 'atan':
            ok = lambda E: zboxes(pa_atan(RL, S, E), m, n) and zboxes(pb_atan(RL, S, E), m, n)
        else:
            ok = lambda E: (zboxes(pa_asin(RL, S, E), m, n) and zboxes(pb_asin(RL, S, E), m, n)
                            and zboxes(zadd(RL, [E]), 3, 1))
        hi = 1
        while not ok(hi):
            hi *= 2
        E = least(ok, hi // 2, hi)
        if best is None or E < best[2] * 0.98:
            best = (S, RL, E, m, n)
        else:
            break
    return best


def lip_atan(cs):
    """`(S, RD, L, m, n)`: the derivative of `v·P(v)` is `2^-S·RD`, within `±L/2^S` on `[0, 1]`."""
    D = [F(c) * (k + 1) for k, c in enumerate(cs)]
    S, RD = scale_int(D)
    best = None
    for m in range(4, 9):
        n = 2 ** (m - 1)
        ok = lambda L: zboxes(zadd([L], zmul([-1], RD)), m, n) and zboxes(zadd([L], RD), m, n)
        hi = 1
        while not ok(hi):
            hi *= 2
        L = least(ok, hi // 2, hi)
        if best is None or L < best[2] * 0.98:
            best = (S, RD, L, m, n)
        else:
            break
    return best


def hb_abs(cs, b):
    s = F(0)
    for c in reversed(cs):
        s = abs(F(c)) + b * s
    return s


def hb_lip(cs, b):
    """`hbLip`: `hbLip (c :: cs) b = hbAbs cs b + b·hbLip cs b`."""
    if not cs:
        return F(0)
    return hb_abs(cs[1:], b) + b * hb_lip(cs[1:], b)


# ---------------------------------------------------------------- Estrin

def estrin(n, nf=False):
    """The operations of Estrin's scheme on `y` for coefficients `0 … n-1`:
    `(name, 'fma', a, b, c)` (`fma(a, b, c)`) or `(name, 'mul', a, a)`; operands are names or
    `('c', k)`. Without FMA (`nf`) each `fma(a, b, c)` is `(name + 'q', 'mul', a, b)` and
    `(name, 'add', name + 'q', c)`. Returns the operations and the name of the result."""
    terms = [('c', k) for k in range(n)]
    pw = 'y'
    ops = []
    lvl = 0
    while len(terms) > 1:
        nt = []
        for i in range(0, len(terms) - 1, 2):
            nm = f'p{lvl}_{i // 2}'
            if nf:
                ops.append((nm + 'q', 'mul', pw, terms[i + 1]))
                ops.append((nm, 'add', nm + 'q', terms[i]))
            else:
                ops.append((nm, 'fma', pw, terms[i + 1], terms[i]))
            nt.append(nm)
        if len(terms) % 2:
            nt.append(terms[-1])
        terms = nt
        if len(terms) > 1:
            npw = f'y{2 ** (lvl + 1)}'
            ops.append((npw, 'mul', pw, pw))
            pw = npw
        lvl += 1
    return ops, terms[0]


def estrin_bounds(ds, My, Ey, nf=False):
    """`(M, E)` of every node, by the side conditions of `sq_mulB`, `sq_addB` and `sq_fmaB`,
    rounded up."""
    ops, res = estrin(len(ds), nf)
    B = {'y': (F(My), F(Ey))}
    for k, d in enumerate(ds):
        B[('c', k)] = (up(abs(F(d))), F(0))
    for op in ops:
        if op[1] == 'add':
            (MA, EA), (MB, EB) = B[op[2]], B[op[3]]
            M = up(MA + MB)
            E = up(EA + EB + ((MA + EA) + (MB + EB)) * U + ETA)
            assert (MA + EA) + (MB + EB) <= 2 ** 60
        elif op[1] == 'mul':
            (MA, EA), (MB, EB) = B[op[2]], B[op[3]]
            M = up(MA * MB)
            E = up((MA + EA) * EB + MB * EA + (MA + EA) * (MB + EB) * U + ETA)
            assert (MA + EA) * (MB + EB) <= 2 ** 60
        else:
            (MA, EA), (MB, EB), (MC, EC) = B[op[2]], B[op[3]], B[op[4]]
            M = up(MA * MB + MC)
            E = up((MA + EA) * EB + MB * EA + EC + ((MA + EA) * (MB + EB) + (MC + EC)) * U + ETA)
            assert (MA + EA) * (MB + EB) + (MC + EC) <= 2 ** 60
        B[op[0]] = (M, E)
    return ops, res, B


# ---------------------------------------------------------------- Lean text

def write(N, mod, out):
    d = os.path.join(ROOT, 'Mathri', 'Atan', 'F64', f'P{N}')
    os.makedirs(d, exist_ok=True)
    text = as_module('\n'.join(out) + '\n', lean=True)
    with open(os.path.join(d, mod + '.lean'), 'w', encoding='utf-8', newline='\n') as f:
        f.write(text)


def header(w, what):
    w('/-')
    w('Generated by `tools/gen/atrig/synth_atan64_pn.py`.')
    w('Do not edit: rerun the script.')
    w('')
    for line in what:
        w(line)
    w('-/')


def qlist(qs):
    return '[' + ',\n  '.join(qlit(F(q)) for q in qs) + ']'


def zlist(zs):
    return '[' + ',\n  '.join(str(z) for z in zs) + ']'


def ir_ops(ops, res, shift, cname, rems):
    """The program `peB` on `[w]`: lets in the order of `ops`, then the result, with the remarks
    `rems` above the first."""
    env = ['w']
    lines = []
    depth = 0

    def ref(x):
        if isinstance(x, tuple):
            return f'(.f64 {cname(x[1])})'
        return f'(v# {env.index(x)})'
    if shift:
        lines.append('.let_ "y" (.sub64 (v# 0) (.f64 wHalf64))')
        env.insert(0, 'y')
        depth += 1
    else:
        env[0] = 'y'
    for op in ops:
        if op[1] == 'mul':
            e = f'(.mul64 {ref(op[2])} {ref(op[3])})'
        elif op[1] == 'add':
            e = f'(.add64 {ref(op[2])} {ref(op[3])})'
        else:
            e = f'(.fma64 {ref(op[2])} {ref(op[3])} {ref(op[4])})'
        lines.append(('(' if lines else '') + f'.let_ "{op[0]}" {e}')
        env.insert(0, op[0])
        depth += 1
    body = f'(v# {env.index(res)})'
    lines[:0] = [f'.note (.rem "{r}") <|' for r in rems]
    text = ''.join('  ' + ln + '\n' for ln in lines)
    text += '  ' + body + ')' * (depth - 1)
    return text


def emit_poly(N, kind, ds, shift, W, nf=False, base=None):
    """`Data`, `Cert` and `Poly` of one polynomial. Returns what `Inst` needs."""
    K = 'Atan' if kind == 'atan' else 'Asin'
    ns_d = f'Mathri.Atan.F64.P{N}.{K}Data'
    ns_c = f'Mathri.Atan.F64.P{N}.{K}Cert'
    ns_p = f'Mathri.Atan.F64.P{N}.{K}Poly'
    n = len(ds)
    dq = [F(d) for d in ds]
    cs = unshift(dq, shift) if shift else dq
    A = [F(1)] + cs
    fn = 'atan' if kind == 'atan' else 'asin and acos'
    dom = '[0, 1]' if kind == 'atan' else '[0, 1/4]'
    if nf:
        assert not shift and base
        S, E, eps, LS, LL = base['S'], base['E'], base['eps'], base.get('LS'), base.get('LL')
    else:
        S, RL, E, m, nb = certify_eps(kind, A)
        eps = F(E, 2 ** S)
        # ---- Data
        out = []
        w = out.append
        header(w, [f'The polynomial `P` of the binary64 {fn} p{N} on `{dom}` '
                   f'(`{"arctan" if kind == "atan" else "arcsin"} z ≈ z + z³·P(z²)`):',
                   'the coefficient words with their values' +
                   (', in `y = v - 1/2` (`dsL`), and `P` in powers of `v` (`csL`);' if shift else
                    ' (`csL`);'),
                   f'`2^{S}` times the derivative `R(v) = Σ (2k+1)·aₖ·vᵏ` of `T(z) = z·A(z²)`, '
                   '`A = 1 :: csL` (`aR`)' + ('; `2^S` times the derivative of `v·P(v)` (`lR`).'
                                              if kind == 'atan' else '.')])
        w('import Mathri.Atan.F64.PnApprox')
        w('import Mathri.F64.Ops')
        w('')
        w(f'namespace {ns_d}')
        w('')
        w('open Mathri.F64 Mathri.Atan')
        w('')
        for k, d in enumerate(ds):
            w(f'/-- `{"d" if shift else "c"}{k}`. -/')
            w(f'def wD{k} : Nat := 0x{word(d):016x}')
        w('')
        w('set_option maxRecDepth 10000')
        w('')
        for k, d in enumerate(dq):
            w(f'theorem d{k}_spec : Fin64 (d64 wD{k}) ∧ val (d64 wD{k}) = (({qlit(d)} : ℚ) : ℝ) :=')
            w(f'  of_decodes (w := wD{k}) (q := {qlit(d)}) (by decide +kernel)')
        w('')
        if shift:
            w('/-- The coefficients in `y = v - 1/2`. -/')
            w(f'def dsL : List ℚ := {qlist(dq)}')
            w('')
        w('/-- The coefficients of `P` in powers of `v`. -/')
        w(f'def csL : List ℚ := {qlist(cs)}')
        w('')
        w(f'/-- `2^{S}·(2k+1)·aₖ`, `A = 1 :: csL`. -/')
        w(f'def aR : List ℤ := {zlist(RL)}')
        if kind == 'atan':
            LS, RD, LL, lm, lnb = lip_atan(cs)
            w('')
            w(f'/-- `2^{LS}·(k+1)·cₖ`: the derivative of `v·P(v)`. -/')
            w(f'def lR : List ℤ := {zlist(RD)}')
        w('')
        w(f'end {ns_d}')
        write(N, f'{K}Data', out)
        # ---- Cert
        out = []
        w = out.append
        header(w, [f'The kernel checks on boxes (`Mathri.Atan.zboxes`) for the polynomial of the binary64 '
                   f'{fn} p{N}', f'(`{ns_d}`): the derivative of `T` within `ε = {E}/2^{S}` of '
                   + ('`1/(1 + v)`' if kind == 'atan' else '`(1 - v)^(-1/2)`') + f' on `{dom}`' +
                   ('; the derivative of `v·P(v)` within `±L`, `L = ' + f'{LL}/2^{LS}' + '`.'
                    if kind == 'atan' else '.')])
        w(f'import {ns_d}')
        w('')
        w(f'namespace {ns_c}')
        w('')
        w(f'open Mathri.Atan {ns_d}')
        w('')
        if kind == 'atan':
            w(f'theorem pa_ok : zboxes (zscale {m} (pnAtanPA aR {S} {E})) {nb} = true := by decide +kernel')
            w(f'theorem pb_ok : zboxes (zscale {m} (pnAtanPB aR {S} {E})) {nb} = true := by decide +kernel')
            w(f'theorem la_ok : zboxes (zscale {lm} (pnLipPA lR {LL})) {lnb} = true := by decide +kernel')
            w(f'theorem lb_ok : zboxes (zscale {lm} (pnLipPB lR {LL})) {lnb} = true := by decide +kernel')
        else:
            w(f'theorem pa_ok : zboxes (zscale {m} (pnAsinPA aR {S} {E})) {nb} = true := by decide +kernel')
            w(f'theorem pb_ok : zboxes (zscale {m} (pnAsinPB aR {S} {E})) {nb} = true := by decide +kernel')
            w(f'theorem pc_ok : zboxes (zscale 3 (pnAsinPC aR {E})) 1 = true := by decide +kernel')
        w('')
        w(f'end {ns_c}')
        write(N, f'{K}Cert', out)

    # ---- Poly
    if shift:
        My, Ey = F(1, 2), F(1, 2 ** 54) + ETA
    else:
        My, Ey = F(W), F(0)
    ops, res, B = estrin_bounds(dq, My, Ey, nf)
    MRes, ERes = B[res]
    EP = ERes
    if shift:
        MP = up(hb_abs(dq, F(1, 2)))
    else:
        MP = up(hb_abs(dq, F(W)))
    if kind == 'atan':
        L = F(LL, 2 ** LS)
    else:
        L = up(hb_lip([F(0)] + cs, F(1, 4)))
    if nf:
        # the tail needs `EP` with the error of the extra rounding of `m·p` inside it:
        # `EPe ≤ EP - (MP + EP)·2^-53` (`Mathri.Atan.pnEP0`)
        EPe = ERes
        EP = up((EPe + MP * U) * (1 + 2 * U))
        assert EPe <= EP - (MP + EP) * U
    assert L <= 1 and MP <= 2 and EP <= 1
    Wl = '1' if kind == 'atan' else '1 / 4'
    out = []
    w = out.append
    if nf:
        ns_p0, ns_p = ns_p, ns_p + 'Nf'
        header(w, [f'The evaluation of the polynomial of the binary64 {fn} p{N} by Estrin\'s scheme without FMA '
                   '(each `fma(a, b, c)` is `RN(RN(a·b) + c)`), as a model (`pe`) and a program',
                   f'(`peB`): on `{dom}` within `{qlit(EPe)}` of `P(w)` (`pe_err`); `ok` states it for the tail',
                   f'(`EP = {qlit(EP)}`, `Mathri.Atan.pnEP0`), with the polynomial and bounds of `{ns_p0}`.'])
        w(f'import {ns_d}')
        w(f'import {ns_p0}')
    else:
        header(w, [f'The evaluation of the polynomial of the binary64 {fn} p{N} by Estrin\'s scheme'
                   + (' on `y = RN(w - 1/2)`' if shift else '') + ', as a model (`pe`) and a program',
                   f'(`peB`): on `{dom}` within `EP = {qlit(EP)}` of `P(w)` (`pe_err`), and `|P| ≤ {qlit(MP)}`'
                   f' (`P_le`); with the approximation and Lipschitz bounds, `ok`.'])
        w(f'import {ns_d}')
        w(f'import {ns_c}')
    w('import Mathri.Atan.F64.PnEst')
    w('import Mathri.Atan.F64.P0.SqPoly')
    w('import Mathri.Atan.F64.P0.SqCore')
    w(f'import Mathri.Atan.F64.Pn{"AtanKer" if kind == "atan" else "AsinCore"}')
    w('')
    w(f'namespace {ns_p}')
    w('')
    w(f'open Mathri.IR Mathri.F64 FloatLib.Floats Mathri.Sinh Mathri.Atan {ns_d}' + ('' if nf else f' {ns_c}'))
    w('')
    w('set_option exponentiation.threshold 2000')
    w('')
    # model
    w('/-- `P(w)` by Estrin\'s scheme. -/')
    w(f'def pe ({"w" if shift else "y"} : Binary64) : Binary64 :=')

    def mref(x):
        return f'(d64 wD{x[1]})' if isinstance(x, tuple) else x
    if shift:
        w('  let y := w - d64 wHalf64')
    for op in ops:
        if op[1] == 'mul':
            w(f'  let {op[0]} := {mref(op[2])} * {mref(op[3])}')
        elif op[1] == 'add':
            w(f'  let {op[0]} := {mref(op[2])} + {mref(op[3])}')
        else:
            w(f'  let {op[0]} := ExecFloat.Binary.fma {mref(op[2])} {mref(op[3])} {mref(op[4])}')
    w(f'  {res}')
    w('')
    w('/-- `P(w)`, on `[w]`. -/')
    w('def peB : Exp [.f64] .f64 :=')
    series = 'arctan(z) = z + z^3*P(z^2)' if kind == 'atan' else 'arcsin(z) = z + z^3*P(z^2)'
    rems = [f'{series}: P(w) by Estrin\'s scheme' +
            (', in y = w - 1/2' if shift else '') +
            (', without FMA (q: the product of the multiply-add).' if nf else '.')]
    w(ir_ops(ops, res, shift, lambda k: f'wD{k}', rems))
    w('')
    w('set_option maxRecDepth 20000 in')
    w('theorem peB_eval (pool : Nat → Binary32) (w : Binary64) : peB.evalP pool (.cons w .nil) = pe w := by')
    w('  simp only [peB, pe, Exp.evalP, Env.get]')
    w('')
    if shift:
        w('theorem cs_eq (v : ℝ) : hb csL v = hb dsL (v - 1 / 2) := by')
        w('  simp only [hb, csL, dsL]; push_cast; ring')
        w('')
    # error
    EPs = EPe if nf else EP
    w(f'/-- **The evaluation**: within `{qlit(EPs)}` of `P(w)` on `{dom}`. -/')
    w(f'theorem pe_err {{w : Binary64}} (fw : Fin64 w) (h0 : 0 ≤ val w) (h1 : val w ≤ {Wl}) :')
    w(f'    Fin64 (pe w) ∧ |val (pe w) - hb csL (val w)| ≤ {qlit(EPs)} := by')
    if shift:
        w('  obtain ⟨f_y, e_y, b_y⟩ := pn_shift fw h0 h1')
    else:
        w('  have f_y := fw')
        w('  have e_y := sq_self (val w)')
        w(f'  have b_y : |val w| ≤ {Wl} := by rw [abs_of_nonneg h0]; exact h1')
    used = set()
    for op in ops:
        for x in op[2:]:
            if isinstance(x, tuple):
                used.add(x[1])
    for k in sorted(used):
        w(f'  have b_c{k} : |val (d64 wD{k})| ≤ {qlit(B[("c", k)][0])} := by rw [d{k}_spec.2]; norm_num')

    def fe(x):
        if isinstance(x, tuple):
            return f'd{x[1]}_spec.1', '(sq_self _)', f'b_c{x[1]}'
        return f'f_{x}', f'e_{x}', f'b_{x}'
    for op in ops:
        M, E_ = B[op[0]]
        if op[1] in ('mul', 'add'):
            (fa, ea, ba), (fb, eb, bb) = fe(op[2]), fe(op[3])
            lem = 'sq_mulB' if op[1] == 'mul' else 'sq_addB'
            w(f'  obtain ⟨f_{op[0]}, e_{op[0]}, b_{op[0]}⟩ := {lem} {fa} {fb} {ea} {eb} {ba} {bb}')
        else:
            (fa, ea, ba), (fb, eb, bb), (fc, ec, bc) = fe(op[2]), fe(op[3]), fe(op[4])
            w(f'  obtain ⟨f_{op[0]}, e_{op[0]}, b_{op[0]}⟩ := sq_fmaB {fa} {fb} {fc} {ea} {eb} {ec}')
            w(f'    {ba} {bb} {bc}')
        w(f'    (M := {qlit(M)}) (E := {qlit(E_)}) (by norm_num) (by norm_num) (by norm_num)')
    w(f'  refine ⟨f_{res}, ?_⟩')
    w(f'  convert e_{res} using 3')
    w('  · rfl')
    specs = ', '.join(f'd{k}_spec.2' for k in range(n))
    if shift:
        w(f'  rw [cs_eq]')
        w(f'  simp only [hb, dsL, {specs}]')
    else:
        w(f'  simp only [hb, csL, {specs}]')
    w('  push_cast')
    w('  ring')
    w('')
    if nf:
        OKn = 'AtanPolyOK' if kind == 'atan' else 'AsinPolyOK'
        w('/-- What the tier\'s polynomial satisfies, for the tail without FMA. -/')
        w(f'theorem ok : {OKn} pe (hb csL) ({base["epsq"]}) ({qlit(L)}) ({qlit(EP)}) ({qlit(MP)}) true :=')
        w(f'  ⟨{ns_p0}.approx, {ns_p0}.lip, fun _ fw h0 h1 => ⟨(pe_err fw h0 h1).1,')
        w('    (pe_err fw h0 h1).2.trans (by simp only [pnEP0, Bool.cond_true]; norm_num)⟩,')
        w(f'    fun _ h0 h1 => {ns_p0}.P_le h0 h1,')
        w('    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩')
        w('')
        w(f'end {ns_p}')
        write(N, f'{K}PolyNf', out)
        return dict(eps=base['eps'], epsq=base['epsq'], L=L, EP=EP, MP=MP, ns=ns_p)
    w(f'/-- `|P(v)| ≤ {qlit(MP)}` on `{dom}`. -/')
    w(f'theorem P_le {{v : ℝ}} (h0 : 0 ≤ v) (h1 : v ≤ {Wl}) : |hb csL v| ≤ {qlit(MP)} := by')
    if shift:
        w('  rw [cs_eq]')
        w('  have h := hb_abs_le\' dsL (x := v - 1 / 2) (b := 1 / 2) (by')
        w('    push_cast; rw [abs_le]; constructor <;> linarith only [h0, h1])')
        w(f'  have : hbAbs dsL (1 / 2) ≤ {qlit(MP)} := by simp only [hbAbs, dsL]; norm_num')
    else:
        w(f'  have h := hb_abs_le csL (b := {Wl}) h0 (by norm_num; exact h1)')
        w(f'  have : hbAbs csL ({Wl}) ≤ {qlit(MP)} := by simp only [hbAbs, csL]; norm_num')
    w('  exact h.trans (((Rat.cast_le (K := ℝ)).2 this).trans (by norm_num))')
    w('')
    # approximation
    w(f'theorem aR_eq (v : ℝ) : zev aR v = 2 ^ {S} * sqDer (1 :: csL) v := by')
    w('  simp only [aR, csL, sqDer, hb, zev]; push_cast; ring')
    w('')
    if kind == 'atan':
        w(f'/-- `arctan z` within `ε·z` of `z + z³·P(z²)` on `[0, 1]`. -/')
        w('theorem approx (z : ℝ) (h0 : 0 ≤ z) (h1 : z ≤ 1) :')
        w(f'    |Real.arctan z - (z + z ^ 3 * hb csL (z ^ 2))| ≤ {E} / 2 ^ {S} * z := by')
        w(f'  have h := pn_atan_approx (A := 1 :: csL) aR_eq (m := {m}) (n := {nb}) (by norm_num)')
        w('    (by norm_num) pa_ok pb_ok h0 h1')
    else:
        w(f'/-- `arcsin z` within `ε·z` of `z + z³·P(z²)` on `[0, 1/2]`. -/')
        w('theorem approx (z : ℝ) (h0 : 0 ≤ z) (h1 : z ≤ 1 / 2) :')
        w(f'    |Real.arcsin z - (z + z ^ 3 * hb csL (z ^ 2))| ≤ {E} / 2 ^ {S} * z := by')
        w(f'  have h := pn_asin_approx (A := 1 :: csL) aR_eq (m := {m}) (n := {nb}) (by norm_num)')
        w('    (by norm_num) (mc := 3) (nc := 1) (by norm_num) (by norm_num) pa_ok pb_ok pc_ok h0 h1')
    w('  have e : z * hb (1 :: csL) (z ^ 2) = z + z ^ 3 * hb csL (z ^ 2) := by')
    w('    simp only [hb]; push_cast; ring')
    w('  rw [e] at h')
    w('  refine h.trans (le_of_eq ?_)')
    w('  push_cast; ring')
    w('')
    w(f'/-- `v·P(v)` is `{qlit(L)}`-Lipschitz on `{dom}`. -/')
    w(f'theorem lip (x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ {Wl}) (hy0 : 0 ≤ y) (hy1 : y ≤ {Wl}) :')
    w(f'    |x * hb csL x - y * hb csL y| ≤ {qlit(L)} * |x - y| := by')
    if kind == 'atan':
        w(f'  have hRD : ∀ v : ℝ, zev lR v = 2 ^ {LS} * hbD (0 :: csL) v := by')
        w('    intro v; simp only [lR, csL, hbD, hb, zev]; push_cast; ring')
        w(f'  have h := pn_lip (A := 0 :: csL) hRD (m := {lm}) (n := {lnb}) (by norm_num) (by norm_num)')
        w('    la_ok lb_ok hx0 hx1 hy0 hy1')
        w('  simp only [hb, Rat.cast_zero, zero_add] at h')
        w('  refine h.trans (le_of_eq ?_)')
        w('  norm_num')
    else:
        w('  have h := hb_lip (0 :: csL) (b := 1 / 4) hx0 (by norm_num; exact hx1) hy0')
        w('    (by norm_num; exact hy1)')
        w('  simp only [hb, Rat.cast_zero, zero_add] at h')
        w('  refine h.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))')
        w(f'  have : hbLip (0 :: csL) (1 / 4) ≤ {qlit(L)} := by')
        w('    simp only [hbLip, hbAbs, csL]; norm_num')
        w('  exact ((Rat.cast_le (K := ℝ)).2 this).trans (by norm_num)')
    w('')
    OKn = 'AtanPolyOK' if kind == 'atan' else 'AsinPolyOK'
    w(f'/-- What the tier\'s polynomial satisfies. -/')
    w(f'theorem ok : {OKn} pe (hb csL) ({E} / 2 ^ {S}) ({qlit(L)}) ({qlit(EP)}) ({qlit(MP)}) :=')
    w('  ⟨approx, lip, fun _ fw h0 h1 => pe_err fw h0 h1, fun _ h0 h1 => P_le h0 h1,')
    w('    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩')
    w('')
    w(f'end {ns_p}')
    write(N, f'{K}Poly', out)
    return dict(eps=eps, epsq=f'{E} / 2 ^ {S}', L=L, EP=EP, MP=MP, ns=ns_p, S=S, E=E,
                LS=LS if kind == 'atan' else None, LL=LL if kind == 'atan' else None)


def kconst(EP, MP):
    return EP + (MP + EP) * (F(2, 2 ** 53) + F(1, 2 ** 105))


def p_atan(info):
    D = info['eps'] + info['L'] / 2 ** 52 + kconst(info['EP'], info['MP']) * (1 + F(1, 2 ** 50))
    need = max(F(3, 2) * D + F(1, 2 ** 52), D + F(1, 2 ** 52) + (2 + D) / 2 ** 53) * 2 ** 53
    p = 0
    while 2 ** p < need:
        p += 1
    return D, need, p


def p_asin(info):
    K = kconst(info['EP'], info['MP'])
    D = (info['eps'] + info['L'] / 2 ** 54 + K * (1 + F(1, 2 ** 50)) / 4 +
         (1 + info['MP'] / 4) / 2 ** 53 + F(1, 2 ** 89))
    need = max(D + F(1, 2 ** 52), D + (2 + D) / 2 ** 53) * 2 ** 53
    p = 0
    while 2 ** p < need:
        p += 1
    return D, need, p


def emit_inst(N, at, asn, nfat=None, nfasn=None):
    out = []
    w = out.append
    fns = (['atan'] if at else []) + (['asin', 'acos'] if asn else [])
    header(w, [f'The binary64 {", ".join(fns)} p{N}: `mathri_<f>_p{N}` with FMA, within `2^{N}` ulp with no '
               'axiom,', 'one path with selects (`Mathri.Atan.pnAtanIR`, `pnAsinIR`, `pnAcosIR`) that the '
               'SPMD versions run too;'] +
           (['and without FMA (`…NoFma`) the same program with the polynomial and the tail without FMA '
             '(`Mathri.Atan.pnAtanGIR true` …).'] if nfat or nfasn else []))
    if at:
        w(f'import Mathri.Atan.F64.P{N}.AtanPoly')
        w('import Mathri.Atan.F64.PnAtanFn')
    if asn:
        w(f'import Mathri.Atan.F64.P{N}.AsinPoly')
        w('import Mathri.Atan.F64.PnAcosFn')
    if nfat:
        w(f'import Mathri.Atan.F64.P{N}.AtanPolyNf')
    if nfasn:
        w(f'import Mathri.Atan.F64.P{N}.AsinPolyNf')
    w('import Mathri.Atan.Promise')
    w('')
    w(f'namespace Mathri.Atan.F64.P{N}.Inst')
    w('')
    w('open Mathri.Atan Mathri.F64')
    w('')

    def prog_defs(f, F_, spec, irf, cert, nm, nf):
        sfx = 'NoFma' if nf else ''
        pe = f'{nm}Nf.pe' if nf else f'{nm}.pe'
        peB = f'{nm}Nf.peB' if nf else f'{nm}.peB'
        ok = f'{nm}Nf.ok' if nf else f'{nm}.ok'
        D = 'pnAtanD' if f == 'atan' else 'pnAsinD'
        Fg = f'{F_}G true' if nf else F_
        w(f'theorem {f}_spec{sfx} : {spec} ({Fg} {pe}) {N} :=')
        w(f'  {F_}_spec (by norm_num) {ok} (by norm_num [{D}, pnK])')
        w(f'    (by norm_num [{D}, pnK]) (by norm_num [{D}, pnK])')
        w('')
        stem = f'{f}_p{N}' + ('_nf' if nf else '')
        pst = f'asin_p{N}' + ('_nf' if nf else '') if f != 'atan' else f'atan_p{N}' + ('_nf' if nf else '')
        irn = irf.replace('IR', 'GIR true') if nf else irf
        prog = f'{irn} "{stem}_tail" "{pst}_poly" {peB}'
        w(f'/-- `mathri_{f}_p{N}` ' + ('without' if nf else 'with') + ' FMA. -/')
        w(f'def {f}_p{N}{sfx} : {cert} where')
        w(f'  fn := ⟨"mathri_{f}_p{N}", {prog}⟩')
        w(f'  p := {N}')
        w(f'  theorem_ := "Mathri.Atan.F64.P{N}.Inst.{f}_p{N}{sfx}"')
        w('  sound := by')
        w(f'    have h : (⟨"mathri_{f}_p{N}", {prog}⟩ : IR.Fn1D).run = {Fg} {pe} :=')
        ev = irf.replace('IR', 'GIR_eval') if nf else f'{irf}_eval'
        w(f'      funext ({ev} {nm}{"Nf" if nf else ""}.peB_eval)')
        w(f'    rw [h]; exact {f}_spec{sfx}')
        w('')
    if at:
        nm = f'Mathri.Atan.F64.P{N}.AtanPoly'
        prog_defs('atan', 'pnAtanF', 'AtanSpec64', 'pnAtanIR', 'CertifiedAtan', nm, False)
        if nfat:
            prog_defs('atan', 'pnAtanF', 'AtanSpec64', 'pnAtanIR', 'CertifiedAtan', nm, True)
    if asn:
        nm = f'Mathri.Atan.F64.P{N}.AsinPoly'
        for f, F_, spec, irf, cert in (('asin', 'pnAsinF', 'AsinSpec64', 'pnAsinIR', 'CertifiedAsin'),
                                       ('acos', 'pnAcosF', 'AcosSpec64', 'pnAcosIR', 'CertifiedAcos')):
            prog_defs(f, F_, spec, irf, cert, nm, False)
            if nfasn:
                prog_defs(f, F_, spec, irf, cert, nm, True)
    w(f'end Mathri.Atan.F64.P{N}.Inst')
    write(N, 'Inst', out)


def fit_main():
    import mpmath as mp
    mp.mp.dps = 60

    def remez2(g, wf, lo, hi, deg, iters=25, grid=2000):
        n = deg + 2
        xs = [(lo + hi) / 2 - (hi - lo) / 2 * mp.cos(mp.pi * i / (n - 1)) for i in range(n)]
        pts = [lo + (hi - lo) * i / grid for i in range(grid + 1)]
        gs = [g(x) for x in pts]
        ws = [wf(x) for x in pts]
        for _ in range(iters):
            Am = mp.matrix(n, n)
            b = mp.matrix(n, 1)
            for i, x in enumerate(xs):
                wx = wf(x)
                for j in range(deg + 1):
                    Am[i, j] = wx * x ** j
                Am[i, deg + 1] = (-1) ** i
                b[i] = g(x)
            sol = mp.lu_solve(Am, b)
            c = [sol[j] for j in range(deg + 1)]
            vals = [wx * mp.polyval(c[::-1], x) - gx for x, gx, wx in zip(pts, gs, ws)]
            sel = []
            for i, v in enumerate(vals):
                if not (i in (0, grid) or (vals[i] - vals[i - 1]) * (vals[i + 1] - vals[i]) <= 0):
                    continue
                if sel and (sel[-1][1] > 0) == (v > 0):
                    if abs(v) > abs(sel[-1][1]):
                        sel[-1] = (pts[i], v)
                else:
                    sel.append((pts[i], v))
            while len(sel) > n:
                sel.pop(0 if abs(sel[0][1]) < abs(sel[-1][1]) else -1)
            if len(sel) < n:
                break
            xs = [x for x, _ in sel]
        return c

    def fit(f, hi, n):
        fixed = []
        for J in range(n):
            g = (lambda v, fx=list(fixed): f(v) - 1 -
                 sum((2 * k + 3) * mp.mpf(fx[k]) * v ** (k + 1) for k in range(len(fx))))
            c = remez2(g, lambda v, J=J: v ** (J + 1), mp.mpf(0), hi, n - 1 - J)
            fixed.append(float(c[0] / (2 * J + 3)))
        return fixed
    for N, (s, ds) in ATAN.items():
        if not s:
            print('atan', N, ' '.join(x.hex() for x in fit(lambda v: 1 / (1 + v), mp.mpf(1), len(ds))))
    for N, ds in ASIN.items():
        print('asin', N, ' '.join(x.hex() for x in fit(lambda v: (1 - v) ** mp.mpf(-0.5), mp.mpf(1) / 4,
                                                          len(ds))))


def main():
    if '--fit' in sys.argv:
        fit_main()
        return
    only = [int(a) for a in sys.argv[1:]]
    tiers = sorted(set(ATAN) | set(ASIN))
    for N in tiers:
        if only and N not in only:
            continue
        at = asn = None
        nfat = nfasn = None
        if N in ATAN:
            s, ds = ATAN[N]
            at = emit_poly(N, 'atan', ds, s, 1)
            if N in NF['atan'] + NF_POLY['atan']:
                nfat = emit_poly(N, 'atan', ds, s, 1, nf=True, base=at)
                D, need, p = p_atan(nfat)
                print(f'atan p{N} without FMA: EP {float(nfat["EP"] * 2 ** 53):.3f}u, need {float(need):.2f} -> p{p}')
                assert p <= N, f'atan p{N} without FMA not proved (p{p})'
            D, need, p = p_atan(at)
            print(f'atan p{N}: eps 2^{float(F(at["eps"]).numerator.bit_length() - F(at["eps"]).denominator.bit_length()):.0f}'
                  f' = {float(at["eps"] * 2 ** 53):.3f}u, L {float(at["L"]):.3f}, EP {float(at["EP"] * 2 ** 53):.3f}u,'
                  f' MP {float(at["MP"]):.3f}, D {float(D * 2 ** 53):.3f}u, need {float(need):.2f} -> p{p}')
            assert p <= N, f"atan p{N} not proved (p{p})"
        if N in ASIN:
            asn = emit_poly(N, 'asin', ASIN[N], 0, F(1, 4))
            if N in NF['asin']:
                nfasn = emit_poly(N, 'asin', ASIN[N], 0, F(1, 4), nf=True, base=asn)
                D, need, p = p_asin(nfasn)
                print(f'asin p{N} without FMA: EP {float(nfasn["EP"] * 2 ** 53):.3f}u, need {float(need):.2f} -> p{p}')
                assert p <= N, f'asin p{N} without FMA not proved (p{p})'
            D, need, p = p_asin(asn)
            print(f'asin p{N}: eps {float(asn["eps"] * 2 ** 53):.3f}u, L {float(asn["L"]):.3f}, EP '
                  f'{float(asn["EP"] * 2 ** 53):.3f}u, MP {float(asn["MP"]):.3f}, D {float(D * 2 ** 53):.3f}u,'
                  f' need {float(need):.2f} -> p{p}')
            assert p <= N, f'asin p{N} not proved'
        emit_inst(N, at, asn, nfat if N in NF['atan'] else None, nfasn)


if __name__ == '__main__':
    main()
