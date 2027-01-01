#!/usr/bin/env python3
"""Write the polynomials of the FMA-free binary32 `atanf` programs of round-to-nearest
(`Mathri.Atan.atanfFnN`): `Mathri/Atan/F32/<Prec>/NoFma/AtData.lean`, `AtCert.lean`, `AtPoly.lean`.

`arctan q ≈ T(q) = q + q³·P(q²)` on `[0, 1]`. `P` is fitted so that the derivative
`D(v) = T'(√v) = 1 + v·E(v)` is a minimax approximation of `1/(1 + v)` on `[0, 1]`
(`pₖ = eₖ/(2k+3)`), rounded to binary64. The kernel checks `|D(v) - 1/(1 + v)| ≤ ε` by integer
polynomials nonnegative on boxes (`Mathri.Atan.at_der`, `Mathri.Atan.zboxes`), so
`|arctan q - T(q)| ≤ ε·q` (`Mathri.Atan.atN_approx`).

`P` is evaluated in binary64 without FMA by Estrin's scheme (`atPoly`, `atPolyIR`); `atPoly_err`
bounds its error by a chain of `Mathri.Atan.sq_mulB` and `Mathri.Atan.nf_addB` whose bounds and
errors this script computes (rounded up to 24-bit dyadics, checked by `norm_num`). `spec` is the
program's promise: `Mathri.Atan.atanfFnN_spec` with the constants below, which this script checks
exactly before writing.

    tools/gen/atrig/synth_atanf_nf.py             # every rung
    tools/gen/atrig/synth_atanf_nf.py P13         # one rung
"""
import math
import os
import struct
import sys
from fractions import Fraction as F

import mpmath as mp

import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
from leanmod import as_module

ROOT = os.path.abspath(os.path.join(__file__, '../../../..'))

mp.mp.dps = 40

# rung: (degree of P, promise p)
RUNGS = {'P0': (9, 0), 'P13': (4, 13)}


# ---------------------------------------------------------------- fit

def remez(g, w, lo, hi, deg, iters=40, grid=3000):
    """P of degree `deg` minimizing max |w(x)·(P(x) - g(x))| on [lo, hi]."""
    n = deg + 2
    xs = [lo + (hi - lo) / 2 * (1 - mp.cos(mp.pi * i / (n - 1))) for i in range(n)]
    pts = [lo + (hi - lo) * i / grid for i in range(grid + 1)]
    gs = [g(x) for x in pts]
    ws = [w(x) for x in pts]
    c = None
    for _ in range(iters):
        A = mp.matrix(n, n)
        b = mp.matrix(n, 1)
        for i, x in enumerate(xs):
            wx = w(x)
            for j in range(deg + 1):
                A[i, j] = wx * x ** j
            A[i, deg + 1] = (-1) ** i
            b[i] = wx * g(x)
        sol = mp.lu_solve(A, b)
        c = [sol[j] for j in range(deg + 1)]
        vals = [wx * (sum(c[j] * x ** j for j in range(deg + 1)) - gx)
                for x, gx, wx in zip(pts, gs, ws)]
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
        xs = [p for p, _ in sel]
    return c


def fit(deg):
    """The binary64 coefficients of P: D(v) = 1 + v·E(v) ≈ 1/(1 + v), pₖ = eₖ/(2k+3)."""
    e = remez(lambda s: -1 / (1 + s), lambda s: s, mp.mpf(0), mp.mpf(1), deg)
    return [F(float(e[k] / (2 * k + 3))) for k in range(deg + 1)]


# ---------------------------------------------------------------- integer polynomials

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


def zboxes(p, m, n):
    s = [x * 2 ** (m * (len(p) - 1 - k)) for k, x in enumerate(p)]
    for i in range(n):
        c = zshift(2 * i + 1, s)
        if sum(abs(y) for y in c[1:]) > c[0]:
            return False
    return True


def atPA(R, E, RS):
    return zadd([2 ** RS], zmul(zadd(R, [-E]), [-1, -1]))


def atPB(R, E, RS):
    return zadd(zmul(zadd(R, [E]), [1, 1]), [-(2 ** RS)])


# ---------------------------------------------------------------- numbers

def exact(x):
    """The mpmath number `x` as a fraction."""
    return F(*map(int, mp.libmp.to_rational(x._mpf_)))


def word(q):
    return struct.unpack('<Q', struct.pack('<d', float(q)))[0]


def qlit(q):
    q = F(q)
    if q.denominator == 1:
        return f'{q.numerator}'
    e = q.denominator.bit_length() - 1
    if q.denominator == 1 << e:
        return f'{q.numerator} / 2 ^ {e}'
    return f'{q.numerator} / {q.denominator}'


def up(x):
    """`x ≥ 0` rounded up to a 24-bit dyadic `n / 2^k`."""
    x = F(x)
    if x == 0:
        return F(0)
    k = 23 - math.floor(math.log2(x))
    return F(math.ceil(x * 2 ** k), 2 ** k)


def hbAbs(cs, b):
    r = F(0)
    for c in reversed(cs):
        r = abs(c) + b * r
    return r


def hbLip(cs, b):
    r = F(0)
    for i in range(len(cs) - 1, -1, -1):
        r = hbAbs(cs[i + 1:], b) + b * r
    return r


# ---------------------------------------------------------------- Estrin

class Node:
    """A binary64 value: its Lean names, its bound `M` and error `E` against the exact value."""

    def __init__(self, name, M, E, fin, err, bnd, exact):
        self.name, self.M, self.E = name, M, E
        self.fin, self.err, self.bnd, self.exact = fin, err, bnd, exact


def estrin(nc):
    """The steps of Estrin's scheme on `nc` coefficients: a list of
    (name, op, a, b) with op 'mul' or 'add', operands names ('s', 'cK' or a step), and the root."""
    steps = []
    pows = {0: 's'}

    def pw(k):
        if k not in pows:
            prev = pw(k - 1)
            name = f's{2 ** k}'
            steps.append((name, 'mul', prev, prev))
            pows[k] = name
        return pows[k]

    terms = []
    for i in range(0, nc, 2):
        if i + 1 < nc:
            m = f'm{i + 1}'
            steps.append((m, 'mul', f'c{i + 1}', 's'))
            p = f'p{i}'
            steps.append((p, 'add', f'c{i}', m))
            terms.append(p)
        else:
            terms.append(f'c{i}')
    lvl = 1
    while len(terms) > 1:
        x = pw(lvl)
        nt = []
        for i in range(0, len(terms), 2):
            if i + 1 < len(terms):
                m = f'{terms[i + 1]}x{lvl}'
                steps.append((m, 'mul', terms[i + 1], x))
                a = f'{terms[i]}y{lvl}'
                steps.append((a, 'add', terms[i], m))
                nt.append(a)
            else:
                nt.append(terms[i])
        terms = nt
        lvl += 1
    return steps, terms[0]


def lean_model(steps, root, name='atPoly'):
    out = ['/-- `P(s)` by Estrin\'s scheme, in binary64 without FMA. -/',
           f'def {name} (s : Binary64) : Binary64 :=']
    for name, op, a, b in steps:
        ea = f'd64 wC{a[1:]}' if a[0] == 'c' and a[1:].isdigit() else a
        eb = f'd64 wC{b[1:]}' if b[0] == 'c' and b[1:].isdigit() else b
        out.append(f'  let {name} := {ea} {"*" if op == "mul" else "+"} {eb}')
    out.append(f'  {root}')
    return out


def lean_ir(steps, root, name='atPoly'):
    out = [f'/-- `{name}` on `[s, …]`. -/',
           f'def {name}IR {{Γ : List Ty}} : Exp (.f64 :: Γ) .f64 :=']
    stack = ['s']   # stack[0] is the innermost (`v# 0`)

    def ref(x):
        if x[0] == 'c' and x[1:].isdigit():
            return f'(.f64 wC{x[1:]})'
        return f'(v# {stack.index(x)})'
    body = []
    for i, (name, op, a, b) in enumerate(steps):
        e = f'(.{"mul64" if op == "mul" else "add64"} {ref(a)} {ref(b)})'
        body.append(f'  -- [{", ".join(stack[:4])}{", …" if len(stack) > 4 else ""}]')
        if i == 0:
            body.append('  .note (.rem "P(s) by Estrin\'s scheme in binary64, without FMA.") <|')
        body.append(f'  .let_ "{name}" {e}' if i == 0 else f'  (.let_ "{name}" {e}')
        stack.insert(0, name)
    body.append(f'  {ref(root)}' + ')' * (len(steps) - 1))
    out += body
    return out


def chain(steps, root, cs, sb=F(1)):
    """The error chain for `0 ≤ s ≤ sb`: Lean lines and the root's (M, E)."""
    nodes = {'s': (sb, F(0), 'fs', 'es', 'bs')}
    out = []
    for k, c in enumerate(cs):
        Mc = up(abs(c))
        out.append(f'  have bc{k} : |val (d64 wC{k})| ≤ {qlit(Mc)} := by rw [c{k}_spec.2]; norm_num')
        nodes[f'c{k}'] = (Mc, F(0), f'c{k}_spec.1', '(sq_self _)', f'bc{k}')
    u = F(1, 2 ** 53)
    for name, op, a, b in steps:
        MA, EA, fa, ea, ba = nodes[a]
        MB, EB, fb, eb, bb = nodes[b]
        if op == 'mul':
            M = up(MA * MB)
            E = up((MA + EA) * EB + MB * EA + (MA + EA) * (MB + EB) * u + F(1, 2 ** 200))
            assert (MA + EA) * (MB + EB) <= 2 ** 60
            lem = 'sq_mulB'
        else:
            M = up(MA + MB)
            E = up(EA + EB + (MA + EA + MB + EB) * u + F(1, 2 ** 200))
            assert MA + EA + MB + EB <= 2 ** 60
            lem = 'nf_addB'
        out.append(f'  obtain ⟨f_{name}, e_{name}, b_{name}⟩ := {lem} {fa} {fb} {ea} {eb} {ba} {bb}')
        out.append(f'    (M := {qlit(M)}) (E := {qlit(E)}) (by norm_num) (by norm_num) (by norm_num)')
        nodes[name] = (M, E, f'f_{name}', f'e_{name}', f'b_{name}')
    M, E, fr, er, _ = nodes[root]
    return out, M, E, fr, er


# ---------------------------------------------------------------- one rung

def rung(prec, deg, p):
    cs = fit(deg)
    nc = len(cs)
    # D = 1 + Σ (2k+3)·cₖ·v^(k+1), times 2^RS
    D = [F(1)] + [(2 * k + 3) * c for k, c in enumerate(cs)]
    RS = max(d.denominator.bit_length() - 1 for d in D)
    assert all((d * 2 ** RS).denominator == 1 for d in D)
    R = [int(d * 2 ** RS) for d in D]
    # the error of the rounded D
    vs = [mp.mpf(i) / 20000 for i in range(20001)]
    err = max(abs(sum(mp.mpf(d.numerator) / d.denominator * v ** j for j, d in enumerate(D))
                  - 1 / (1 + v)) for v in vs)
    # |P| ≤ MP = B/2^RS2 on [0, 1], by boxes on 2^RS2·P
    RS2 = max(cq.denominator.bit_length() - 1 for cq in cs)
    Pz = [int(cq * 2 ** RS2) for cq in cs]
    pmax = max(abs(sum(mp.mpf(cq.numerator) / cq.denominator * v ** j for j, cq in enumerate(cs)))
               for v in vs[::10])
    B = int(exact(pmax * mp.mpf(1.01)) * 2 ** RS2) + 1
    MP = F(B, 2 ** RS2)
    QA, QB = zadd([B], zmul(Pz, [-1])), zadd([B], Pz)
    mq = 1
    while not (zboxes(QA, mq, 2 ** (mq - 1)) and zboxes(QB, mq, 2 ** (mq - 1))):
        mq += 1
        assert mq <= 16
    nq = 2 ** (mq - 1)
    # the evaluation chain
    steps, root = estrin(nc)
    ch, Mr, EP, fr, er = chain(steps, root, cs)
    L = up(hbLip([F(0)] + cs, 1))
    u = F(1, 2 ** 53)
    C = up(((MP + EP) * u + EP) * (1 + u) * (1 + u) + MP * u * (1 + u) + (1 + MP) * u)
    assert ((1 * (MP + EP) * u + 1 * EP) * (1 + u) + 1 * MP * u) * (1 + u) + (1 + 1 * MP) * u <= C
    assert MP + EP <= 1, (MP, EP)
    assert L <= 2 ** 9
    # the largest ε the promise allows: 1/2 + 2^25·c ≤ 2^p
    cmax = (F(2) ** p - F(1, 2)) / 2 ** 25
    emax = (cmax - F(1, 2 ** 49)) / F(3, 2) - C - L * u - F(1, 2 ** 58)
    assert emax > 0
    E = int(exact(err * mp.mpf(1.02)) * 2 ** RS) + 1
    if F(E, 2 ** RS) > emax:
        raise SystemExit(f'{prec}: fit error 2^{float(mp.log(err, 2)):.2f} above the budget '
                         f'2^{math.log2(emax):.2f}')
    # take the margin the budget leaves, up to 1.5x the error, for fewer boxes
    E = max(E, min(int(emax * 2 ** RS), int(exact(err * mp.mpf(1.5)) * 2 ** RS)))
    eps = F(E, 2 ** RS)
    c = up(F(3, 2) * (eps + C + L * u + F(1, 2 ** 58)) + F(1, 2 ** 49))
    assert F(1, 2) + 2 ** 25 * c <= F(2) ** p and c <= F(1, 4)
    PA, PB = atPA(R, E, RS), atPB(R, E, RS)
    m = 1
    while not (zboxes(PA, m, 2 ** (m - 1)) and zboxes(PB, m, 2 ** (m - 1))):
        m += 1
        assert m <= 16
    n = 2 ** (m - 1)
    print(f'{prec}: deg {deg}, derivative error 2^{float(mp.log(err, 2)):.2f}, '
          f'ε = 2^{math.log2(eps):.2f}, budget 2^{math.log2(emax):.2f}, '
          f'EP = 2^{math.log2(EP):.2f}, MP = {float(MP):.4f}, L = {float(L):.3f}, '
          f'c = 2^{math.log2(c):.2f}, boxes {n}, {nq}')

    ns = f'Mathri.Atan.F32.{prec}.NoFma'
    d = os.path.join(ROOT, 'Mathri', 'Atan', 'F32', prec, 'NoFma')
    os.makedirs(d, exist_ok=True)
    hdr = ['/-', 'Generated by `tools/gen/atrig/synth_atanf_nf.py`.', 'Do not edit: rerun the script.', '']

    # AtData
    out = hdr + [
        f'The polynomial `P(s) = c₀ + c₁·s + … + c{sub(nc - 1)}·s{sup(nc - 1)}` of the FMA-free '
        f'binary32 `atanf_{prec.lower()}`',
        '(`arctan q ≈ q + q³·P(q²)` on `[0, 1]`): the coefficient words with their values, `P` as',
        '`atP`, and the derivative `D(v) = 1 + Σ (2k+3)·cₖ·v^(k+1)` of `q + q³·P(q²)` (in `v = q²`)',
        f'times `2^{RS}` (`atR`).',
        '-/',
        'import Mathri.Atan.F64.P0.SqPos', 'import Mathri.F64.Ops', '',
        f'namespace {ns}.AtData', '', 'open Mathri.F64', '']
    for k, cq in enumerate(cs):
        out.append(f'/-- `c{sub(k)}`. -/')
        out.append(f'def wC{k} : Nat := 0x{word(cq):016x}')
    out += ['', 'set_option maxRecDepth 10000', '']
    for k, cq in enumerate(cs):
        out.append(f'theorem c{k}_spec : Fin64 (d64 wC{k}) ∧ val (d64 wC{k}) = (({qlit(cq)} : ℚ) : ℝ) :=')
        out.append(f'  of_decodes (w := wC{k}) (q := {qlit(cq)}) (by decide +kernel)')
    out += ['', '/-- The coefficients of `P`. -/',
            'def atP : List ℚ := [' + ',\n  '.join(qlit(cq) for cq in cs) + ']', '',
            f'/-- `2^{RS}·D`. -/',
            'def atR : List ℤ := [' + ',\n  '.join(str(r) for r in R) + ']', '',
            f'/-- `2^{RS2}·P`. -/',
            'def atPz : List ℤ := [' + ',\n  '.join(str(z) for z in Pz) + ']', '',
            f'end {ns}.AtData']
    write(os.path.join(d, 'AtData.lean'), out)

    # AtCert
    out = hdr + [
        f'The kernel checks of `|D(v) - 1/(1 + v)| ≤ {E}/2^{RS}` and `|P(v)| ≤ {B}/2^{RS2}` on `[0, 1]`',
        f'for the polynomial of the FMA-free binary32 `atanf_{prec.lower()}` (`{ns}.AtData`), by boxes',
        '(`Mathri.Atan.zboxes`).',
        '-/',
        f'import {ns}.AtData', 'import Mathri.Atan.F32.NoFma.AtApprox', '',
        f'namespace {ns}.AtCert', '', f'open Mathri.Atan {ns}.AtData', '',
        f'theorem atA_ok : zboxes (zscale {m} (atPA atR {E} {RS})) {n} = true := by decide +kernel',
        f'theorem atB_ok : zboxes (zscale {m} (atPB atR {E} {RS})) {n} = true := by decide +kernel',
        f'theorem bndA_ok : zboxes (zscale {mq} (zadd [{B}] (zmul atPz [-1]))) {nq} = true := by',
        '  decide +kernel',
        f'theorem bndB_ok : zboxes (zscale {mq} (zadd [{B}] atPz)) {nq} = true := by decide +kernel', '',
        f'end {ns}.AtCert']
    write(os.path.join(d, 'AtCert.lean'), out)

    # AtPoly
    out = hdr + [
        f'The polynomial of the FMA-free binary32 `atanf_{prec.lower()}`, evaluated in binary64 without',
        'FMA by Estrin\'s scheme (`atPoly`, `atPolyIR`), within `EP` of `P` on `[0, 1]` (`atPoly_err`);',
        '`ok` is what `Mathri.Atan.atNK_spec` needs of it, and `spec` the program\'s promise in',
        f'round-to-nearest: within `2^{p}` ulp (`Mathri.Atan.atanfFnN_spec`).',
        '-/',
        'import Mathri.Atan.F32.NoFma.Fn', f'import {ns}.AtCert', 'import Mathri.Atan.F64.P0.SqCore',
        'import Mathri.Atan.F64.P0.SqPoly', '',
        f'namespace {ns}.AtPoly', '',
        f'open Mathri.IR Mathri.F64 Mathri.Atan Mathri.Sinh FloatLib.Floats {ns}.AtData {ns}.AtCert',
        '',
        'set_option exponentiation.threshold 2000', '']
    out += lean_model(steps, root) + ['']
    out += lean_ir(steps, root) + ['']
    out += ['set_option maxRecDepth 20000 in',
            'theorem atPolyIR_eval (pool : Nat → Binary32) {Γ : List Ty} (s : Binary64) (ρ : Env Γ) :',
            '    (atPolyIR (Γ := Γ)).evalP pool (.cons s ρ) = atPoly s := by',
            '  simp only [atPolyIR, atPoly, Exp.evalP, Env.get]', '',
            f'theorem atPoly_err {{s : Binary64}} (fs : Fin64 s) (h0 : 0 ≤ val s) (h1 : val s ≤ 1) :',
            f'    Fin64 (atPoly s) ∧ |val (atPoly s) - hb atP (val s)| ≤ {qlit(EP)} := by',
            '  have es := sq_self (val s)',
            '  have bs : |val s| ≤ 1 := by rw [abs_of_nonneg h0]; exact h1']
    out += ch
    out += [f'  refine ⟨{fr}, ?_⟩',
            f'  convert {er} using 3',
            '  · rfl',
            '  simp only [hb, atP, ' + ', '.join(f'c{k}_spec.2' for k in range(nc)) + ']',
            '  push_cast', '  ring', '',
            f'theorem atPz_ok (v : ℝ) : zev atPz v = 2 ^ {RS2} * hb atP v := by',
            '  simp only [zev, hb, atPz, atP]', '  push_cast', '  ring', '',
            'theorem atR_ok (v : ℝ) : zev atR v = 2 ^ ' + str(RS) + ' * sqDer (1 :: atP) v := by',
            '  simp only [zev, sqDer, hb, atR, atP]', '  push_cast', '  ring', '',
            f'theorem ok : AtPolyOK atPoly atP ({qlit(EP)}) ({B} / 2 ^ {RS2}) ({qlit(L)}) ({E} / 2 ^ {RS}) where',
            '  eval := fun fs h0 h1 => atPoly_err fs h0 h1',
            '  bound := fun {v} h0 h1 => by',
            f'    have h := at_bound (m := {mq}) (n := {nq}) (by norm_num) (by norm_num) atPz_ok bndA_ok',
            '      bndB_ok h0 h1',
            '    exact h.trans_eq (by norm_num)',
            '  lip := fun {v v\'} h0 h1 h0\' h1\' => by',
            '    have h := hb_lip (0 :: atP) (b := 1) h0 (by rw [Rat.cast_one]; exact h1) h0\'',
            '      (by rw [Rat.cast_one]; exact h1\')',
            '    simp only [hb, Rat.cast_zero, zero_add] at h',
            '    refine h.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))',
            f'    have : hbLip (0 :: atP) 1 ≤ {qlit(L)} := by simp only [hbLip, hbAbs, atP]; norm_num',
            '    exact ((Rat.cast_le (K := ℝ)).2 this).trans_eq (by norm_num)',
            '  approx := fun {q} h0 h1 => by',
            f'    have hd : ∀ v : ℝ, 0 ≤ v → v ≤ 1 → |sqDer (1 :: atP) v - 1 / (1 + v)| ≤',
            f'        {E} / 2 ^ {RS} := fun v a b => by',
            f'      have h := at_der (m := {m}) (n := {n}) (by norm_num) (by norm_num) atR_ok atA_ok atB_ok a b',
            '      exact h.trans_eq (by norm_num)',
            '    have h := atN_approx hd h0 h1',
            '    have e : q * hb (1 :: atP) (q ^ 2) = q + q ^ 3 * hb atP (q ^ 2) := by',
            '      simp only [hb]; push_cast; ring',
            '    rw [e] at h',
            '    exact h', '',
            f'/-- **The FMA-free `atanf_{prec.lower()}` is within `2^{p}` ulp** in round-to-nearest. -/',
            f'theorem spec (name : String) : AtanSpec32 (atanfFnN atPolyIR name).run {p} :=',
            '  atanfFnN_spec (fun pool _ s ρ => atPolyIR_eval pool s ρ) name ok (by norm_num) (by norm_num)',
            f'    (by norm_num) (by norm_num) (C := {qlit(C)}) (c := {qlit(c)}) (by norm_num) (by norm_num)',
            '    (by norm_num) (by norm_num) (by norm_num) (by norm_num)', '',
            f'end {ns}.AtPoly']
    write(os.path.join(d, 'AtPoly.lean'), out)


def sq():
    """`Mathri/Atan/F32/P0/NoFma/SqPoly.lean`: the polynomial of `asinf_p0` and `acosf_p0`
    (`Mathri.Atan.F32.P0.SqData`) by Estrin's scheme without FMA, on `[0, 1/4]`."""
    import re
    src = open(os.path.join(ROOT, 'Mathri', 'Atan', 'F32', 'P0', 'SqData.lean'),
               encoding='utf-8').read()
    words = dict((int(k), int(w, 16)) for k, w in re.findall(r'def wC(\d+) : Nat := 0x([0-9a-f]+)', src))
    cs = [F(struct.unpack('<d', struct.pack('<Q', words[k]))[0]) for k in range(len(words))]
    steps, root = estrin(len(cs))
    ch, _, EP, fr, er = chain(steps, root, cs, F(1, 4))
    print(f'SQ: EP = 2^{math.log2(EP):.2f}')
    ns = 'Mathri.Atan.F32.P0.NoFma.SqPoly'
    d = os.path.join(ROOT, 'Mathri', 'Atan', 'F32', 'P0', 'NoFma')
    os.makedirs(d, exist_ok=True)
    out = ['/-', 'Generated by `tools/gen/atrig/synth_atanf_nf.py`.', 'Do not edit: rerun the script.', '',
           'The polynomial `P` of the binary32 `asinf_p0` and `acosf_p0`',
           '(`Mathri.Atan.F32.P0.SqData`), evaluated in binary64 without FMA by Estrin\'s scheme',
           '(`nfSqPoly`, `nfSqPolyIR`), within `EP` of `P` on `[0, 1/4]` (`nfSqPoly_err`), for the',
           'FMA-free kernels of `Mathri.Atan.F32.P0.NoFma.SqFn`.',
           '-/',
           'import Mathri.Atan.F32.P0.SqData', 'import Mathri.IR', 'import Mathri.Real.Tanh',
           'import Mathri.Atan.F32.NoFma.Eval', 'import Mathri.Atan.F64.P0.SqPoly', '',
           f'namespace {ns}', '',
           'open Mathri.IR Mathri.F64 Mathri.Atan Mathri.Sinh FloatLib.Floats Mathri.Atan.F32.P0.SqData',
           '', 'set_option exponentiation.threshold 2000', '']
    out += lean_model(steps, root, 'nfSqPoly') + ['']
    out += lean_ir(steps, root, 'nfSqPoly') + ['']
    out += ['set_option maxRecDepth 20000 in',
            'theorem nfSqPolyIR_eval (pool : Nat → Binary32) {Γ : List Ty} (s : Binary64)',
            '    (ρ : Env Γ) : (nfSqPolyIR (Γ := Γ)).evalP pool (.cons s ρ) = nfSqPoly s := by',
            '  simp only [nfSqPolyIR, nfSqPoly, Exp.evalP, Env.get]', '',
            'theorem nfSqPoly_err {s : Binary64} (fs : Fin64 s) (h0 : 0 ≤ val s) (h1 : val s ≤ 1 / 4) :',
            f'    Fin64 (nfSqPoly s) ∧ |val (nfSqPoly s) - hb sfP (val s)| ≤ {qlit(EP)} := by',
            '  have es := sq_self (val s)',
            '  have bs : |val s| ≤ 1 / 4 := by rw [abs_of_nonneg h0]; exact h1']
    out += ch
    out += [f'  refine ⟨{fr}, ?_⟩',
            f'  convert {er} using 3',
            '  · rfl',
            '  simp only [hb, sfP, sfT, ' + ', '.join(f'c{k}_spec.2' for k in range(len(cs))) + ']',
            '  push_cast', '  ring', '',
            f'end {ns}']
    write(os.path.join(d, 'SqPoly.lean'), out)
    return EP


SUB = '₀₁₂₃₄₅₆₇₈₉'
SUP = '⁰¹²³⁴⁵⁶⁷⁸⁹'


def sub(k):
    return ''.join(SUB[int(ch)] for ch in str(k))


def sup(k):
    return ''.join(SUP[int(ch)] for ch in str(k))


def write(path, out):
    text = as_module('\n'.join(out) + '\n', lean=True)
    with open(path, 'w', encoding='utf-8', newline='\n') as f:
        f.write(text)
    print('wrote', os.path.relpath(path, ROOT))


def main():
    for prec in sys.argv[1:] or [*RUNGS, 'SQ']:
        if prec == 'SQ':
            sq()
        else:
            rung(prec, *RUNGS[prec])


if __name__ == '__main__':
    main()
