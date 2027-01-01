#!/usr/bin/env python3
"""Write the data and the certificates of the binary32 `erf` kernel (`docs/erff.md`):

* `Mathri/Erf/F32/Data.lean`: the small path's polynomial `Q` (degree 7 in `w = a²`, `a < 7/16`) and
  the 56 cells `[i/16, (i + 1)/16)`, `i = 7 … 62`: the word of the center and the 8 coefficient words
  of `P_i(h)` (degree 7, `|h| ≤ 1/32`), with the parameters of each cell's check
  (`Mathri.Erf.ECell.ok`: Taylor's degree `M - 1`, the enclosures' precision `n`, `m` pieces);
* `Mathri/Erf/F32/Cert/Cells<k>.lean`: `ECell.ok` of a few cells each, by `decide +kernel`;
* `Mathri/Erf/F32/Cert.lean`: all of them, the small path's `smallOK`, and the layout of the cells;
* `Mathri/Erf/F32/CR/Gen.lean`: `mathri_erff_cr`, with the exceptions: both signs of every input
  listed by `Mathri.TMD.erffCellNear` (`Mathri/Erf/F32/CR/TMD.lean`) return a binary64 strictly
  inside its cell, of its sign (`RN64` of `erf x` at 300 bits, moved off the cell's ends); their
  perfect hash from `tools/gen/common/exhash.py`;
* `Mathri/Erf/F32/P0/Gen.lean`: `mathri_erff_p0`;
* `Mathri/Erf/F32/CR/GenFma.lean`: `mathri_erff_cr` with FMA (the exceptions of `Gen`).

With `--gen`, only the three `Gen` modules are written (not the data and certificates).

Each polynomial is the interpolant of `erf` (of `erf √w/√w` for `Q`) at the Chebyshev nodes, its
coefficients rounded to binary64. The checks are mirrored here in rational arithmetic (with
enclosures of `erf c` and `2/√π·e^(-c²)` assumed `2^-n` wide), and `m` is the least of 4, 8, 16, 32
that passes with a margin.

    .venv/bin/python tools/gen/erf/gen_erff.py
"""
import math
import os
import re
import struct
import sys

import mpmath as mp
from gmpy2 import mpq as Q

import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
from leanmod import as_module  # noqa: E402

ROOT = os.path.abspath(os.path.join(__file__, '../../../..'))
mp.mp.prec = 300

DEG = 7
NCELL = 56          # i = 7 … 62
TABLEN = 64         # the tables' length, a power of two
R = Q(1, 32)
M_TAYLOR = 10
NPREC = 90
CHUNK = 4
SMALL_N, SMALL_M = 14, 32
B = Q(1, 2 ** 50)


def wordf(v):
    return struct.unpack('<Q', struct.pack('<d', float(v)))[0]


def cheb_fit(f, r, d):
    n = d + 1
    nodes = [r * mp.cos(mp.pi * (2 * k + 1) / (2 * n)) for k in range(n)]
    A = mp.matrix([[t ** j for j in range(n)] for t in nodes])
    c = mp.lu_solve(A, mp.matrix([f(t) for t in nodes]))
    return [c[j] for j in range(n)]


# list polynomials, lowest degree first, as Mathri.Real.ListPoly
def padd(p, q):
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)]


def psmul(a, p):
    return [a * c for c in p]


def pmul(p, q):
    if not p:
        return []
    return padd(psmul(p[0], q), [Q(0)] + pmul(p[1:], q))


def fact(n):
    f = 1
    for i in range(2, n + 1):
        f *= i
    return f


def pexpT(u, M):
    res, pw = [], [Q(1)]
    for n in range(M):
        res = padd(res, psmul(Q(1, fact(n)), pw))
        pw = pmul(pw, u)
    return res


def pint(p):
    return [Q(0)] + [c / (i + 1) for i, c in enumerate(p)]


def pshift(p, t):
    if not p:
        return []
    return padd([p[0]], pmul([t, Q(1)], pshift(p[1:], t)))


def pabs(p, r):
    s = Q(0)
    for c in reversed(p):
        s = abs(c) + r * s
    return s


def plip(p, r):
    if not p:
        return Q(0)
    return pabs(p[1:], r) + r * plip(p[1:], r)


def pbnd(p, a, w, m):
    b = Q(0)
    for j in range(m):
        b = max(b, pabs(pshift(p, a + j * w + w / 2), w / 2))
    return b


def hornerB(r, cs):
    if not cs:
        return Q(0)
    if len(cs) == 1:
        return abs(cs[0])
    return abs(cs[0]) + r * hornerB(r, cs[1:])


def hornerE(r, cs):
    hU, hH = Q(1, 2 ** 52), Q(1, 2 ** 1074)
    if len(cs) <= 1:
        return Q(0)
    e, b = hornerE(r, cs[1:]), hornerB(r, cs[1:])
    p = r * e + hU * (r * (b + e)) + hH
    return p + hU * (abs(cs[0]) + r * b + p) + hH


def encl(v, n):
    s = mp.mpf(2) ** (n + 2)
    lo, hi = Q(int(mp.floor(v * s)), int(s)), Q(int(mp.ceil(v * s)), int(s))
    return lo - Q(1, 2 ** n), hi + Q(1, 2 ** n)


def mid(lo, hi):
    e = (lo + hi) / 2
    return e, max(hi - e, e - lo)


def mpq_val(q):
    return mp.mpf(int(q.numerator)) / int(q.denominator)


def cell_err(c, P, M, n, m):
    cm = mpq_val(c)
    E0, d1 = mid(*encl(mp.erf(cm), n))
    K0, d2 = mid(*encl(2 / mp.sqrt(mp.pi) * mp.exp(-cm * cm), n))
    u = [Q(0), -2 * c, Q(-1)]
    J = pint(pexpT(u, M))
    D = padd(P, psmul(Q(-1), padd([E0], psmul(K0, J))))
    U = pabs(u, R)
    assert U <= 1
    dI = U ** M * Q(M + 1, fact(M) * M) * R
    return pbnd(D, -R, 2 * R / m, m) + d1 + d2 * pabs(J, R) + (abs(K0) + d2) * dI


def fit_cells():
    cells = []
    for i in range(7, 7 + NCELL):
        c = Q(2 * i + 1, 32)
        cm = mpq_val(c)
        ws = [wordf(v) for v in cheb_fit(lambda t: mp.erf(cm + t), mp.mpf(1) / 32, DEG)]
        P = [Q(struct.unpack('<d', struct.pack('<Q', w))[0]) for w in ws]
        lo = encl(mp.erf(cm - mp.mpf(1) / 32), NPREC)[0]
        for m in (4, 8, 16, 32):
            tot = hornerE(R, P) + cell_err(c, P, M_TAYLOR, NPREC, m)
            if tot <= B * lo * Q(15, 16):
                break
        else:
            raise SystemExit(f'cell {i}: {float(tot / lo)} over 2^-50')
        print(f'cell {i}: m = {m}, 2^{float(mp.log(mpq_val(tot / lo), 2)):.2f}', file=sys.stderr)
        cells.append((wordf(cm), ws, M_TAYLOR, NPREC, m))
    return cells


def fit_small():
    Wm = mp.mpf(49) / 256

    def g(w):
        return mp.erf(mp.sqrt(w)) / mp.sqrt(w) if w > 0 else 2 / mp.sqrt(mp.pi)
    cs = cheb_fit(lambda t: g(t + Wm / 2), Wm / 2, DEG)
    cm = [mp.mpf(0)] * (DEG + 1)
    for j, c in enumerate(cs):
        for k in range(j + 1):
            cm[k] += c * mp.binomial(j, k) * (-Wm / 2) ** (j - k)
    ws = [wordf(v) for v in cm]
    qs = [Q(struct.unpack('<d', struct.pack('<Q', w))[0]) for w in ws]
    W, WR = Q(49, 256), Q(1, 5)
    T = [Q((-1) ** j, fact(j) * (2 * j + 1)) for j in range(SMALL_N)]
    K0, dk = mid(*encl(2 / mp.sqrt(mp.pi), NPREC))
    D = padd(qs, psmul(-K0, T))
    es = (pbnd(D, Q(0), W / SMALL_M, SMALL_M) + dk * pabs(T, W) +
          (abs(K0) + dk) * W ** SMALL_N / (fact(SMALL_N) * (2 * SMALL_N + 1)))
    E = hornerE(WR, qs) + plip(qs, WR) * (W / 2 ** 51 + Q(1, 2 ** 1000)) + es
    L = qs[0] - WR * pabs(qs[1:], WR) - es
    tot = E / L + (1 + E / L) / 2 ** 52 + Q(1, 2 ** 900)
    print(f'small: 2^{float(mp.log(mpq_val(tot), 2)):.2f}, L = {float(L):.4f}', file=sys.stderr)
    assert L >= 1 and tot <= B and pabs(qs, WR) + hornerE(WR, qs) <= 2
    return ws


def hexl(ws):
    return ', '.join(f'0x{w:016x}' for w in ws)


def main():
    small = fit_small()
    cells = fit_cells()
    out = [
        '/-',
        'Generated by `tools/gen/erf/gen_erff.py`; do not edit.',
        '',
        'The data of the binary32 `erf` kernel (`Mathri.Erf.erfKerM`): the small path\'s polynomial',
        '`Q` and the cells `[i/16, (i + 1)/16)`, `i = 7 … 62`, each with its center, the coefficients of',
        '`P_i`, and the parameters of its check (`Mathri.Erf.ECell`).',
        '-/',
        'import Mathri.Erf.F32.Fn',
        'import Mathri.Erf.F32.Poly',
        '',
        'namespace Mathri.Erf.F32.Data',
        '',
        'open Mathri.Erf',
        '',
        '/-- The small path\'s polynomial, `Q(w) ≈ erf √w/√w`. -/',
        f'def smallQ : List ℕ := [{hexl(small)}]',
        '',
        '/-- The parameters of the small path\'s check (`Mathri.Erf.smallOK`). -/',
        f'def smallN : ℕ := {SMALL_N}',
        f'def smallP : ℕ := {NPREC}',
        f'def smallM : ℕ := {SMALL_M}',
        '',
        '/-- The cells. -/',
        'def cells : List ECell := [',
    ]
    for k, (c, ws, M, n, m) in enumerate(cells):
        sep = ',' if k + 1 < len(cells) else ''
        out.append(f'  ⟨0x{c:016x}, [{hexl(ws)}], {M}, {n}, {m}⟩{sep}')
    out += [
        ']',
        '',
        '/-- The words of the program: the centers and one table per degree, each padded with zeros to',
        f'{TABLEN} entries (a table\'s length is a power of two). -/',
        'def words : ErfWords :=',
        f'  ⟨smallQ, cells.map (BitVec.ofNat 64 ·.c) ++ List.replicate {TABLEN - NCELL} 0,',
        f'    (List.range {DEG + 1}).map fun k =>',
        f'      cells.map (fun e => BitVec.ofNat 64 (e.ws.getD k 0)) ++ List.replicate {TABLEN - NCELL} 0⟩',
        '',
        'end Mathri.Erf.F32.Data',
        '',
    ]
    open(os.path.join(ROOT, 'Mathri/Erf/F32/Data.lean'), 'w').write(as_module('\n'.join(out)))
    os.makedirs(os.path.join(ROOT, 'Mathri/Erf/F32/Cert'), exist_ok=True)
    nch = (NCELL + CHUNK - 1) // CHUNK
    for k in range(nch):
        a, b = k * CHUNK, min(NCELL, (k + 1) * CHUNK)
        txt = '\n'.join([
            '/-',
            'Generated by `tools/gen/erf/gen_erff.py`; do not edit.',
            '',
            f'The checks of the cells {a} … {b - 1} of the binary32 `erf` kernel (`Mathri.Erf.ECell.ok`).',
            '-/',
            'import Mathri.Erf.F32.Data',
            '',
            f'namespace Mathri.Erf.F32.Cert.Cells{k}',
            '',
            'open Mathri.Erf Mathri.Erf.F32.Data',
            '',
            'set_option maxRecDepth 100000 in',
            f'theorem ok : ((List.range\' {a} {b - a}).all fun i => (cells.getD i ⟨0, [], 0, 0, 0⟩).ok) = true := by',
            '  decide +kernel',
            '',
            f'end Mathri.Erf.F32.Cert.Cells{k}',
            '',
        ])
        open(os.path.join(ROOT, f'Mathri/Erf/F32/Cert/Cells{k}.lean'), 'w').write(as_module(txt))
    imps = '\n'.join(f'import Mathri.Erf.F32.Cert.Cells{k}' for k in range(nch))
    oks = ' ++\n      '.join(f"List.range' {k * CHUNK} {min(NCELL, (k + 1) * CHUNK) - k * CHUNK}"
                              for k in range(nch))
    txt = f'''/-
Generated by `tools/gen/erf/gen_erff.py`; do not edit.

The checks of the binary32 `erf` kernel's data: every cell (`Mathri.Erf.ECell.ok`, from
`Cert/Cells<k>`), the centers `(2i + 15)/32` and 8 coefficients of the cells, and the small path
(`Mathri.Erf.smallOK`).
-/
import Mathri.Erf.F32.Data
{imps}

namespace Mathri.Erf.F32.Cert

open Mathri.Erf Mathri.Erf.F32.Data

theorem length : cells.length = {NCELL} := by decide +kernel

set_option maxRecDepth 100000 in
/-- The layout: the centers. -/
theorem layout : ((List.range {NCELL}).all fun i =>
    decide (dq (cells.getD i ⟨0, [], 0, 0, 0⟩).c = (2 * i + 15) / 32) &&
      decide ((cells.getD i ⟨0, [], 0, 0, 0⟩).ws.length = {DEG + 1})) = true := by
  decide +kernel

theorem cells_ok : ((List.range {NCELL}).all fun i => (cells.getD i ⟨0, [], 0, 0, 0⟩).ok) = true := by
  have e : List.range {NCELL} =
      {oks} := by decide
  rw [e]
  simp only [List.all_append, {', '.join(f'Cells{k}.ok' for k in range(nch))}, Bool.and_self]

set_option maxRecDepth 100000 in
/-- The tables of the program hold the cells' words. -/
theorem tables : ((List.range {NCELL}).all fun i =>
    decide (erfCoefs words (BitVec.ofNat 32 i) = (cells.getD i ⟨0, [], 0, 0, 0⟩).ws) &&
      decide (erfTab words.C (BitVec.ofNat 32 i) = (cells.getD i ⟨0, [], 0, 0, 0⟩).c)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem small : smallOK smallQ smallN smallP smallM = true := by decide +kernel

end Mathri.Erf.F32.Cert
'''
    open(os.path.join(ROOT, 'Mathri/Erf/F32/Cert.lean'), 'w').write(as_module(txt))


def g25(n):
    return Q(n, 2 ** 150) if n < 2 ** 24 else Q(2 ** 24 + n % 2 ** 24) * Q(2) ** (n // 2 ** 24 - 151)


def f32(w):
    return struct.unpack('<f', struct.pack('<I', w))[0]


def exceptions():
    tmd = open(os.path.join(ROOT, 'Mathri/Erf/F32/CR/TMD.lean')).read()
    body = re.search(r'-- BEGIN erffCellNear\n(.*?)-- END', tmd, re.S).group(1)
    near = [(int(a, 16), int(b)) for a, b in re.findall(r'\((0x[0-9a-f]+), (\d+)\)', body)]
    X = []
    for w, n in near:
        a = mp.erf(mp.mpf(f32(w)))
        lo, hi = g25(n), g25(n + 1)
        assert mpq_val(lo) < a < mpq_val(hi), (hex(w), n)
        z = float(a)
        if Q(z) <= lo:
            z = math.nextafter(float(lo), math.inf)
        if Q(z) >= hi:
            z = math.nextafter(float(hi), 0)
        assert lo < Q(z) < hi
        X.append((w, wordf(z)))
        X.append((w + 2 ** 31, wordf(-z)))
    X.sort()
    keys = [w for w, _ in X]
    assert len(set(keys)) == len(keys)
    import exhash
    mul, bits = exhash.find(keys)
    return X, mul, bits, len(near)


def cr_gen():
    X, mul, bits, nn = exceptions()
    xs = ',\n  '.join(f'(0x{w:08x}, 0x{z:016x})' for w, z in X)
    out = f'''/-
Generated by `tools/gen/erf/gen_erff.py`; do not edit.

`mathri_erff_cr` (docs/erff.md): the binary32 `erf`, correctly rounded in every rounding mode under
`Mathri.TMD.erff_cell` (`Mathri.Erf.F32.CR.Spec`), with the words of `Mathri.Erf.F32.Data`
(checked in `Mathri.Erf.F32.Cert`). {len(X)} exceptions: both signs of the {nn} inputs listed by the
axiom, each with a binary64 inside its cell. The program has no FMA: it serves both ladders.
-/
module

public import Mathri.Erf.F32.Cert
public import Mathri.Erf.F32.CR.Spec
public import Mathri.Erf.Promise
import FloatLib.Tactic.FloatDecide

@[expose] public section

namespace Mathri.Erf.F32.CR.Gen

open Mathri.Erf Mathri.Erf.F32.Data Mathri.F64 Mathri.CellPoly
open FloatLib.Floats

/-- The exceptions: the word of `x` and that of the binary64 `z` whose rounding is returned. -/
def X : List (ℕ × ℕ) := [
  {xs}]

/-- The perfect hash of the exceptions' words (`tools/gen/common/exhash.py`). -/
def H : Mathri.IR.ExHash := ⟨0x{mul:08x}#32, {bits}⟩

set_option maxRecDepth 100000 in
theorem hashOK : cpHashOK H X = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem nearLt : Mathri.TMD.erffCellNear.all (fun p => decide (p.1 < 2 ^ 31)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cover : erfCover Mathri.TMD.erffCellNear X = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem excOK : erfExcOK X Mathri.TMD.erffCellNear = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- `±0` give `±0` in every mode, by evaluation. -/
theorem zeros (m : Mathri.IR.Mode) :
    erfCRF m words X (ExecFloat.Binary.ofNatBits 0) = ExecFloat.Binary.ofNatBits 0 ∧
      erfCRF m words X (ExecFloat.Binary.ofNatBits 0x80000000) =
        ExecFloat.Binary.ofNatBits 0x80000000 := by
  cases m <;> float_decide [erfCRF, erfCRG, cpExc, erfSgnM, erfSgnG, erfKerM, erfKerG, erfA,
    erfTabM, erfTabG, erfIdx, erfCoefs, erfTab, Mathri.Exp10m1.hornerM, extM, mul64M, f64w,
    words, smallQ, X, wSmall, wBig]

theorem ok : ErfCROK X Mathri.TMD.erffCellNear := ⟨nearLt, cover, excOK, zeros⟩

/-- `mathri_erff_cr`, with or without FMA. -/
def fn : Mathri.IR.Fn1 := erfCRFn words X H "mathri_erff_cr"

/-- **`mathri_erff_cr` is correctly rounded in every rounding mode**, under `Mathri.TMD.erff_cell`. -/
theorem spec (m : Mathri.IR.Mode) : ErfSpec32RM m (fn.runM m) :=
  erfCRFn_spec ok Mathri.TMD.erff_cell hashOK _ m

/-- The directed modes, as `Mathri.CRMode32` states them. -/
theorem isRound (m : Mathri.IR.Mode) (x : Binary32) (hx : Mathri.F32.Fin32 x)
    (hf : FloatLib.Numerics.erf (Mathri.F32.val x) ≠ 0) :
    Mathri.F32.IsRound m (FloatLib.Numerics.erf (Mathri.F32.val x)) (fn.runM m x) :=
  (spec m).1 x hx fun h => hf (by rw [h, FloatLib.Numerics.erf_zero])

/-- `mathri_erff_cr` in round-to-nearest, as the family promises (`Mathri.Erf.erff`). -/
def cr : CertifiedErffCR where
  fn := fn
  theorem_ := "Mathri.Erf.F32.CR.Gen.cr"
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸ erfSpec32CR_of_RM (spec .nearest)

end Mathri.Erf.F32.CR.Gen
'''
    open(os.path.join(ROOT, 'Mathri/Erf/F32/CR/Gen.lean'), 'w').write(as_module(out))
    print('cr:', len(X), 'exceptions, hash', hex(mul), bits, file=sys.stderr)


def cr_gen_fma():
    """`Mathri/Erf/F32/CR/GenFma.lean`: `mathri_erff_cr` with FMA, the exceptions of `cr_gen`."""
    X, mul, bits, nn = exceptions()
    xs = ',\n  '.join(f'(0x{w:08x}, 0x{z:016x})' for w, z in X)
    out = f'''/-
Generated by `tools/gen/erf/gen_erff.py --fma`; do not edit.

`mathri_erff_cr` with FMA (docs/erff.md): the program of `Mathri.Erf.F32.CR.Gen` with Horner's
scheme one FMA per step (`Mathri.Erf.erfCRFFn`), correctly rounded in every rounding mode under
`Mathri.TMD.erff_cell` (`Mathri.Erf.F32.CR.SpecFma`), with the words of `Mathri.Erf.F32.Data`
(checked in `Mathri.Erf.F32.Cert`). The exceptions are those of `Gen`: {len(X)} of them, both signs
of the {nn} inputs listed by the axiom.
-/
module

public import Mathri.Erf.F32.Cert
public import Mathri.Erf.F32.CR.SpecFma
public import Mathri.Erf.F32.CR.Gen
public import Mathri.Erf.Promise
import FloatLib.Tactic.FloatDecide

@[expose] public section

namespace Mathri.Erf.F32.CR.GenFma

open Mathri.Erf Mathri.Erf.F32.Data Mathri.F64 Mathri.CellPoly
open FloatLib.Floats
open Mathri.Exp10m1 (hornerFM)

set_option maxRecDepth 100000 in
/-- `±0` give `±0` in every mode, by evaluation. -/
theorem zeros (m : Mathri.IR.Mode) :
    erfCRFF m words Gen.X (ExecFloat.Binary.ofNatBits 0) = ExecFloat.Binary.ofNatBits 0 ∧
      erfCRFF m words Gen.X (ExecFloat.Binary.ofNatBits 0x80000000) =
        ExecFloat.Binary.ofNatBits 0x80000000 := by
  cases m <;> float_decide [erfCRFF, erfCRG, cpExc, erfSgnFM, erfSgnG, erfKerFM, erfKerG, erfA,
    erfTabG, erfIdx, erfCoefs, erfTab, hornerFM, extM, mul64M, fma64M, f64w, words, smallQ,
    Gen.X, wSmall, wBig]

theorem ok : ErfCROKG hornerFM Gen.X Mathri.TMD.erffCellNear :=
  ⟨Gen.nearLt, Gen.cover, Gen.excOK, zeros⟩

/-- `mathri_erff_cr`, with FMA. -/
def fn : Mathri.IR.Fn1 := erfCRFFn words Gen.X Gen.H "mathri_erff_cr"

/-- **`mathri_erff_cr` with FMA is correctly rounded in every rounding mode**, under
`Mathri.TMD.erff_cell`. -/
theorem spec (m : Mathri.IR.Mode) : ErfSpec32RM m (fn.runM m) :=
  erfCRFFn_spec ok Mathri.TMD.erff_cell Gen.hashOK _ m

/-- The directed modes, as `Mathri.CRMode32` states them. -/
theorem isRound (m : Mathri.IR.Mode) (x : Binary32) (hx : Mathri.F32.Fin32 x)
    (hf : FloatLib.Numerics.erf (Mathri.F32.val x) ≠ 0) :
    Mathri.F32.IsRound m (FloatLib.Numerics.erf (Mathri.F32.val x)) (fn.runM m x) :=
  (spec m).1 x hx fun h => hf (by rw [h, FloatLib.Numerics.erf_zero])

/-- `mathri_erff_cr` with FMA in round-to-nearest, as the family promises (`Mathri.Erf.erff`). -/
def cr : CertifiedErffCR where
  fn := fn
  theorem_ := "Mathri.Erf.F32.CR.GenFma.cr"
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸ erfSpec32CR_of_RM (spec .nearest)

end Mathri.Erf.F32.CR.GenFma
'''
    open(os.path.join(ROOT, 'Mathri/Erf/F32/CR/GenFma.lean'), 'w').write(as_module(out))


def p0_gen():
    out = '''/-
Generated by `tools/gen/erf/gen_erff.py`; do not edit.

`mathri_erff_p0`: faithful in every rounding mode with no axiom (`Mathri.Erf.F32.P0.Spec`), with
the words of `Mathri.Erf.F32.Data` (checked in `Mathri.Erf.F32.Cert`). The program has no FMA: it
serves both ladders.
-/
module

public import Mathri.Erf.F32.Cert
public import Mathri.Erf.F32.P0.Spec
public import Mathri.Erf.Promise
import FloatLib.Tactic.FloatDecide

@[expose] public section

namespace Mathri.Erf.F32.P0.Gen

open Mathri.Erf Mathri.Erf.F32.Data Mathri.F64 FloatLib.Floats

set_option maxRecDepth 100000 in
/-- `±0` give `±0` in every mode, by evaluation. -/
theorem zeros : ErfP0OK := by
  intro m
  cases m <;> float_decide [erfP0F, erfSgnM, erfSgnG, erfKerM, erfKerG, erfA, erfTabM, erfTabG,
    erfIdx, erfCoefs, erfTab, Mathri.Exp10m1.hornerM, Mathri.F32.rndBF, Mathri.F32.rndWF,
    extM, mul64M, f64w, words, smallQ, wSmall, wBig]

/-- `mathri_erff_p0`, with or without FMA. -/
def fn : Mathri.IR.Fn1 := erfP0Fn words "mathri_erff_p0"

/-- The faithful function, in round to nearest. -/
def certified : CertifiedErff where
  fn := fn
  p := 0
  theorem_ := "Mathri.Erf.F32.P0.Gen.certified"
  sound := erfP0Fn_spec_rn zeros _

/-- `certified` is faithful in every rounding mode. -/
theorem any (m : Mathri.IR.Mode) : ErfSpec32 (certified.fn.runM m) 0 :=
  erfP0Fn_spec zeros _ m

end Mathri.Erf.F32.P0.Gen
'''
    open(os.path.join(ROOT, 'Mathri/Erf/F32/P0/Gen.lean'), 'w').write(as_module(out))


if __name__ == '__main__':
    if '--fma' in sys.argv:
        cr_gen_fma()
    elif '--gen' in sys.argv:
        cr_gen()
        p0_gen()
        cr_gen_fma()
    else:
        main()
        cr_gen()
        p0_gen()
        cr_gen_fma()
