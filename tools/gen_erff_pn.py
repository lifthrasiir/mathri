#!/usr/bin/env python3
"""The cells of the binary32 `erff` tiers (`docs/erff.md`, `Mathri/Erf/F32/PnCell.lean`).

A tier is `erf a ≈ a·G_j(h)` on `a = |x|`, `j = ⌊8a + 1/2⌋`, `h = a - j/8` (exact, `|h| ≤ 1/16`),
`G_j` of degree `d` in binary32 coefficients; cell 0 has only even terms. This file fits the cells,
mirrors the checks of `Mathri.Erf.PCell.ok` in rational arithmetic (the enclosures taken `2^-n`
wide) and picks the parameters of each cell: the pieces `2^s`, Taylor's degree `M`, the precision
`n` and `m`.

    .venv/bin/python tools/gen_erff_pn.py DEG        # prints the cells and their `rho`
"""
import math
import os
import struct
import sys

import mpmath as mp
from gmpy2 import mpq as Q

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen_erff as G  # noqa: E402
from leanmod import as_module  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

mp.mp.prec = 400
NCELL = 32
FU, FH = Q(1, 2 ** 24), Q(1, 2 ** 150)


def f32(v):
    return struct.unpack('<f', struct.pack('<f', float(v)))[0]


def f32w(v):
    return struct.unpack('<I', struct.pack('<f', float(v)))[0]


def f32q(w):
    return Q(struct.unpack('<f', struct.pack('<I', w))[0])


def cheb(f, r, d):
    n = d + 1
    nodes = [r * mp.cos(mp.pi * (2 * k + 1) / (2 * n)) for k in range(n)]
    A = mp.matrix([[t ** j for j in range(n)] for t in nodes])
    return list(mp.lu_solve(A, mp.matrix([f(t) for t in nodes])))


def round_fit(f, r, d):
    """Chebyshev interpolation of `f` at degree `d`, each coefficient rounded to binary32 from the
    top down, the lower ones refitted after each."""
    out = [None] * (d + 1)
    cur = cheb(f, r, d)
    for k in range(d, 0, -1):
        out[k] = f32(cur[k])
        cur = cheb(lambda h, k=k, out=out: f(h) - sum(out[i] * h ** i for i in range(k, d + 1)),
                   r, k - 1) + [0] * (d + 1 - k)
    out[0] = f32(cur[0])
    return out


def g(x):
    return 2 / mp.sqrt(mp.pi) if x == 0 else mp.erf(x) / x


def fit(d):
    """The words of the 32 cells: `G_j(h) ≈ erf(j/8 + h)/(j/8 + h)`; cell 0 in `w = h²`."""
    r = mp.mpf(1) / 16
    cells = []
    for j in range(NCELL):
        c = mp.mpf(j) / 8
        if j == 0:
            Wm = r * r
            q = round_fit(lambda t: g(mp.sqrt(t + Wm / 2)) if t + Wm / 2 > 0 else g(0),
                          Wm / 2, d // 2)
            # in w = t + W/2: re-expand about w = 0 is not needed: fit directly in w on [0, W]
            q = round_fit_w(Wm, d // 2)
            ws = []
            for k, v in enumerate(q):
                ws += [f32w(v)] + ([0] if 2 * k + 1 <= d else [])
            ws = ws[:d + 1]
        else:
            ws = [f32w(v) for v in round_fit(lambda h, c=c: g(c + h), r, d)]
        cells.append(ws)
    return cells


def round_fit_w(W, d):
    """`Q(w) ≈ erf √w/√w` on `[0, W]`, coefficients rounded to binary32 (Taylor-shifted from the
    Chebyshev fit about `W/2`)."""
    def gw(w):
        return g(mp.sqrt(w)) if w > 0 else g(0)
    n = d + 1
    nodes = [W / 2 + (W / 2) * mp.cos(mp.pi * (2 * k + 1) / (2 * n)) for k in range(n)]
    A = mp.matrix([[t ** j for j in range(n)] for t in nodes])
    cur = list(mp.lu_solve(A, mp.matrix([gw(t) for t in nodes])))
    out = [None] * (d + 1)
    for k in range(d, 0, -1):
        out[k] = f32(cur[k])
        nk = k
        nodes = [W / 2 + (W / 2) * mp.cos(mp.pi * (2 * i + 1) / (2 * nk)) for i in range(nk)]
        A = mp.matrix([[t ** j for j in range(nk)] for t in nodes])
        cur = list(mp.lu_solve(A, mp.matrix(
            [gw(t) - sum(out[i] * t ** i for i in range(k, d + 1)) for t in nodes]))) + \
            [0] * (d + 1 - k)
    out[0] = f32(cur[0])
    return out


# ---- the mirror of the checks ---------------------------------------------------------------

def horner_e32(fm, R, cs):
    if len(cs) <= 1:
        return Q(0)
    e = horner_e32(fm, R, cs[1:])
    B = G.hornerB(R, cs[1:])
    p = R * e if fm else R * e + FU * (R * (B + e)) + FH
    return p + FU * (abs(cs[0]) + R * B + p) + FH


def cell_err_gen(cp, rs, P, M, n, m):
    cm = G.mpq_val(cp)
    E0, d1 = G.mid(*G.encl(mp.erf(cm), n))
    K0, d2 = G.mid(*G.encl(2 / mp.sqrt(mp.pi) * mp.exp(-cm * cm), n))
    u = [Q(0), -2 * cp, Q(-1)]
    J = G.pint(G.pexpT(u, M))
    D = G.padd(P, G.psmul(Q(-1), G.padd([E0], G.psmul(K0, J))))
    U = G.pabs(u, rs)
    assert U <= 1
    dI = U ** M * Q(M + 1, G.fact(M) * M) * rs
    return G.pbnd(D, -rs, 2 * rs / m, m) + d1 + d2 * G.pabs(J, rs) + (abs(K0) + d2) * dI


def piece_rho(fm, c, qs, M, n, m, s, i):
    rs = Q(1, 16) / 2 ** s
    dl = Q(-1, 16) + (2 * i + 1) * rs
    cp = c + dl
    Elo = G.encl(mp.erf(G.mpq_val(cp - rs)), n)[0]
    P = G.pshift(G.pmul([c, Q(1)], qs), dl)
    err = cell_err_gen(cp, rs, P, M, n, m)
    d = err / Elo
    return FU * (1 + d) + d + (1 + FU) * horner_e32(fm, Q(1, 16), qs) * (cp + rs) / Elo


def cell0_rho(fm, qs, N, n, m):
    Qe = qs[0::2]
    W = Q(1, 256)
    T = G.erfT(N) if hasattr(G, 'erfT') else [Q((-1) ** j, G.fact(j) * (2 * j + 1)) for j in range(N)]
    K0, dk = G.mid(*G.encl(2 / mp.sqrt(mp.pi), n))
    D = G.padd(Qe, G.psmul(-K0, T))
    S0 = (G.pbnd(D, Q(0), W / m, m) + dk * G.pabs(T, W) +
          (abs(K0) + dk) * W ** N / (G.fact(N) * (2 * N + 1)))
    L0 = Qe[0] - W * G.pabs(Qe[1:], W) - S0
    assert L0 > 0
    return FU * (1 + S0 / L0) + S0 / L0 + (1 + FU) * horner_e32(fm, Q(1, 16), qs) / L0


def check_cell(fm, j, ws, cands):
    qs = [f32q(w) for w in ws]
    if j == 0:
        for (N, n, m) in cands['c0']:
            rho = cell0_rho(fm, qs, N, n, m)
            return rho, dict(s=0, M=N, n=n, m=m)
    best = None
    for s in cands['s'](j):
        for (M, n, m) in cands['p']:
            c = Q(j, 8)
            rho = max(piece_rho(fm, c, qs, M, n, m, s, i) for i in range(2 ** s))
            if best is None or rho < best[0]:
                best = (rho, dict(s=s, M=M, n=n, m=m))
    return best



CHUNK = 4
CANDS = dict(c0=[(14, 90, 16)], s=lambda j: [2] if j == 1 else [0],
             p=[(10, 90, 16)])


def plan(deg):
    """The words, the cells' parameters and the least `p` that the worst cell gives."""
    cells = fit(deg)
    par, worst = [], 0
    for j, ws in enumerate(cells):
        best = None
        for fm in (True, False):
            rho, pr = check_cell(fm, j, ws, CANDS)
            best = pr
            worst = max(worst, rho)
        par.append((pr['s'], pr['M'], pr['n'], pr['m']))
    # a margin of 2%, rounded up to 1/64 of `2^-24`
    num = math.ceil(float(worst * 2 ** 24) * 1.02 * 64)
    rho = Q(num, 64 * 2 ** 24)
    p = 0
    while rho * 2 ** 24 + Q(1, 2) > 2 ** p:
        p += 1
    return cells, par, rho, p


def bv(w):
    return f'0x{w:08x}#32'


def emit(deg, name):
    """The modules of the tier `name` (`P2`, …): data, certificates and the two `Gen`s."""
    cells, par, rho, p = plan(deg)
    nm = f'Mathri.Erf.F32.{name}'
    d = os.path.join(ROOT, 'Mathri/Erf/F32', name)
    os.makedirs(os.path.join(d, 'Cert'), exist_ok=True)
    os.makedirs(os.path.join(d, 'NoFma', 'Cert'), exist_ok=True)
    def rows(xs, ind, per):
        return (',\n' + ' ' * ind).join(', '.join(xs[i:i + per]) for i in range(0, len(xs), per))

    centers = rows([bv(f32w(j / 8)) for j in range(NCELL)], 4, 6)
    tabs = ',\n    '.join('[' + rows([bv(cells[j][k]) for j in range(NCELL)], 5, 6) + ']'
                          for k in range(deg + 1))
    pars = rows([f'({s}, {M}, {n}, {m})' for (s, M, n, m) in par], 4, 6)
    hdr = f'Generated by `tools/gen_erff_pn.py {deg} {name}`; do not edit.'
    out = f"""/-
{hdr}

The data of `mathri_erff_p{p}` (`Mathri.Erf.pnFn`): the centers `j/8` of the 32 cells, one table
of 32 words per coefficient of the degree-{deg} polynomials `G_j` (cell 0 has only even terms), and the
parameters of each cell's check (`Mathri.Erf.PCell.ok`: the pieces `2^s`, Taylor's degree `M`, the
precision `n` of the enclosures and `m`).
-/
import Mathri.Erf.F32.PnSpec

namespace {nm}.Data

open Mathri.Erf

def W : PnWords := ⟨[{centers}],
  [{tabs}]⟩

/-- The parameters `(s, M, n, m)` of the cells' checks. -/
def P : List (ℕ × ℕ × ℕ × ℕ) :=
  [{pars}]

/-- The bound `ρ` of `|ŷ - erf a|` relative to `erf a`, both programs. -/
def ρ : ℚ := {rho.numerator} / {rho.denominator}

end {nm}.Data
"""
    open(os.path.join(d, 'Data.lean'), 'w').write(as_module(out))
    chunks, cur, cost = [], 0, 0
    for j in range(NCELL):
        c = 2 ** par[j][0]
        if j > cur and cost + c > CHUNK:
            chunks.append((cur, j))
            cur, cost = j, 0
        cost += c
    chunks.append((cur, NCELL))
    nch = len(chunks)
    for fm, sub, ns in ((True, 'Cert', f'{nm}.Cert'), (False, 'NoFma/Cert', f'{nm}.NoFma.Cert')):
        for k in range(nch):
            a, b = chunks[k]
            txt = f"""/-
{hdr}

The checks of the cells {a} … {b - 1} of `mathri_erff_p{p}`{'' if fm else ', FMA-free'}
(`Mathri.Erf.pnCellOK`).
-/
import {nm}.Data

namespace {ns}.Cells{k}

open Mathri.Erf {nm}.Data

set_option maxRecDepth 100000 in
theorem ok : ((List.range' {a} {b - a}).all (pnCellOK {str(fm).lower()} ρ W P)) = true := by
  decide +kernel

end {ns}.Cells{k}
"""
            open(os.path.join(d, sub, f'Cells{k}.lean'), 'w').write(as_module(txt))
    imps = lambda ns: '\n'.join(f'import {ns}.Cells{k}' for k in range(nch))
    oks = ' ++\n      '.join(f"List.range' {a} {b - a}" for a, b in chunks)
    for fm, gn, cn, sub in ((True, f'{nm}.Gen', f'{nm}.Cert', ''),
                            (False, f'{nm}.NoFma.Gen', f'{nm}.NoFma.Cert', 'NoFma/')):
        fms = str(fm).lower()
        simps = ',\n    '.join(', '.join(f'Cert.Cells{k}.ok' for k in range(r, min(nch, r + 3)))
                              for r in range(0, nch, 3))
        nf = '' if fm else ' without FMA'
        c0, an = ('certified0Fma', 'anyFma') if fm else ('certified0', 'any')
        txt = f"""/-
{hdr}

`mathri_erff_p{p}`{nf}: binary32 `erf` within `2^{p}` ulp on every input, in binary32
arithmetic (`Mathri.Erf.pnFn`) with no axiom, `|y - erf a| ≤ ρ·erf a + η` per cell
(`Mathri.Erf.PCell.spec`), with the words of `{nm}.Data` checked in `Cert`. Outside
round-to-nearest it runs
`mathri_erff_cr`{nf}, within one ulp in every mode (`p{p}_any`).
-/
module

public import {nm}.Data
public import Mathri.Erf.F32.Alt
public import Mathri.Erf.F32.CR.Any
{imps(cn).replace('import ', 'import ')}
import FloatLib.Tactic.FloatDecide

@[expose] public section

namespace {gn}

open Mathri.Erf {nm}.Data FloatLib.Floats

set_option maxRecDepth 100000 in
theorem ok : PnOK {fms} ρ {p} W P = true := by
  have e : List.range 32 =
      {oks} := by decide
  unfold PnOK
  rw [e]
  simp only [List.all_append,
    {simps}, Bool.true_and]
  decide +kernel

set_option maxRecDepth 100000 in
/-- `±0` give `±0`, by evaluation. -/
theorem zeros : PnZero {fms} W := by
  constructor <;> float_decide [pnF, erfTopF, pnSgn, pnKer, pnIdx, pnCoefs, pnTab, hornerW, W]

/-- `mathri_erff_p{p}`. -/
def fn : Mathri.IR.Fn1 := pnFn {fms} W "mathri_erff_p{p}"

/-- `mathri_erff_p{p}`, `2^{p}` ulp in round-to-nearest. -/
def p{p} : CertifiedErff where
  fn := fn
  p := {p}
  theorem_ := "{gn}.p{p}"
  sound := pnFn_spec ok zeros _

/-- `p{p}`, with `mathri_erff_cr` outside round-to-nearest, keeps its promise in every mode. -/
theorem p{p}_any (m : Mathri.IR.Mode) :
    ErfSpec32 (p{p}.fn.runAlt Mathri.Erf.F32.CR.Any.{c0}.fn m) {p} :=
  erff_alt p{p} Mathri.Erf.F32.CR.Any.{c0} Mathri.Erf.F32.CR.Any.{an} (by decide) m

end {gn}
"""
        open(os.path.join(d, sub + 'Gen.lean'), 'w').write(as_module(txt))
    print(f'{name}: deg {deg}, p {p}, rho {float(rho * 2 ** 24):.3f}·2^-24', file=sys.stderr)


if __name__ == '__main__':
    if sys.argv[1] == 'plan':
        cells, par, rho, p = plan(int(sys.argv[2]))
        print(par, float(rho * 2 ** 24), p)
    else:
        emit(int(sys.argv[1]), sys.argv[2])
