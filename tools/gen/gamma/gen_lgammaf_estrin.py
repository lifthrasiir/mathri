#!/usr/bin/env python3
"""Write `mathri_lgammaf_cr` by 44 cells of width 1/8 (docs/lgamma.md, `Mathri.Lgamma.lgEstFn`):

* `Mathri/Lgamma/F32/CR/Estrin/W.lean`: the literal Taylor model of `log Γ(3 + h) - log 2` on
  `|h| ≤ 9/16` (`Mathri.Tgamma.lgW 28 70 80`, printed by Lean) and its proof;
* `Mathri/Lgamma/F32/CR/Estrin/Data.lean`: the table of the cells, 16 words a row (12 used), the row
  `i` for the cell centred on `(i - 19)/8`: minimax polynomials of degree 11 of `log |Γ(x)·(x - q)|`
  next to the pole `q ≤ 0`, of `log Γ(x)` elsewhere; the 32 pairs and the polynomial of the logarithm;
* `Mathri/Lgamma/F32/CR/Estrin/Cert/Cells<k>.lean`: the checks of the cells (`Mathri.Lgamma.lcellOK`);
* `Mathri/Lgamma/F32/CR/Estrin/Cert/Same<k>.lean`: the inputs the axiom lists, one by one;
* `Mathri/Lgamma/F32/CR/Estrin/Gen.lean`: the program and its theorem.

    .venv/bin/python tools/gen/gamma/gen_lgammaf_estrin.py
"""
import os
import re
import subprocess
import itertools
import sys
import tempfile
from fractions import Fraction
from multiprocessing import Pool

import mpmath as mp

import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
from cellfit import fit, word  # noqa: E402
from erfcell import ROOT, cheb_ok, dq, put  # noqa: E402

DIR = 'Mathri/Lgamma/F32/CR/Estrin'
NS = 'Mathri.Lgamma.F32.CR.Estrin'
N, SIZE, CHUNK, XPARTS = 44, 1024, 4, 16
WARGS = '28 70 80'


def cell_q(i):
    return round(Fraction(i - 19, 8))  # ties to even


def den_a(q):
    """`Mathri.Tgamma.denA`."""
    return {3: [], 2: [2], 1: [2, 1], 0: [2, 1], -1: [2, 1, -1], -2: [2, 1, -1, -2]}[q]


def row(i):
    c, q = mp.mpf(i - 19) / 8, cell_q(i)

    def f(h):
        return mp.log(abs(mp.gamma(c + h) * (c + h - q) if q <= 0 else mp.gamma(c + h)))
    # next to 0 the constant -2^-51 rounds the tiny inputs of the axiom's list the right way
    c0 = {19: -2.0 ** -51, 27: 0.0, 35: 0.0}
    c = fit(f, (lambda h: abs(h)) if i in (27, 35) else lambda h: mp.mpf(1), mp.mpf(1) / 16, range(12),
            fixed={0: c0[i]} if i in c0 else None, npts=36, it=15)
    return [word(c[k]) for k in range(12)]


def log_table():
    """The pairs `(ic, -log ic)`, and `q` with `r + r^2 q(r) = log(1 + r)` on `|r| <= 1/63`."""
    b, rows = 0x3f320000, []
    for m in range(32):
        lo, hi = (Fraction(2 ** 23 + (w & 0x7fffff)) * Fraction(2) ** ((w >> 23) - 150)
                  for w in (b + (m << 18), b + ((m + 1) << 18)))
        ic = Fraction(1) if lo < 1 < hi else Fraction(round(2 / (lo + hi) * 2 ** 10), 2 ** 10)
        assert max(abs(lo * ic - 1), abs(hi * ic - 1)) <= Fraction(1, 63), m
        rows += [word(float(ic)), word(0.0 if ic == 1 else -mp.log(mp.mpf(ic.numerator) / ic.denominator))]
    c = fit(lambda r: (mp.log(1 + r) - r) / r ** 2, lambda r: mp.mpf(1), mp.mpf(1) / 63, range(6),
            npts=24, it=15)
    return rows, [word(c[k]) for k in range(6)]


def model():
    """The literal of `lgW`, printed by Lean: its coefficients and its error."""
    src = f'''import Mathri.Tgamma.F32.CR.Estrin.Wide
def W := Mathri.Tgamma.lgW {WARGS}
def showQ (q : ℚ) : String := s!"(({{q.num}} : ℤ), {{q.den}})"
#eval IO.println ("[" ++ ", ".intercalate (W.p.map showQ) ++ "]\\n" ++ showQ W.e)
'''
    with tempfile.TemporaryDirectory() as d:
        f = os.path.join(d, 'W.lean')
        open(f, 'w').write(src)
        out = subprocess.run([os.path.join(ROOT, 'tools/runcap.py'), 'lake', 'env', 'lean', f],
                             cwd=ROOT, check=True, capture_output=True, text=True).stdout
    q = [Fraction(int(a), int(b)) for a, b in re.findall(r'\(\((-?\d+) : ℤ\), (\d+)\)', out)]
    return q[:-1], q[-1]


def pshift(p, t):
    r = []
    for c in reversed(p):
        r = [Fraction(0)] + r
        r = [(r[k] if k < len(r) else 0) + t * (r[k + 1] if k + 1 < len(r) else 0) for k in range(len(r))]
        r[0] += c
    return r


def cert(i, ws, wp):
    """`Mathri.Lgamma.PoleCell`: the constant, the polynomial of the check, cut where it no longer counts,
    and the parts of the cell."""
    q = cell_q(i)
    t0 = Fraction(i - 19, 8) - q
    den, s = Fraction(1, 2), pshift(wp, t0)
    for a in den_a(q):
        b = t0 + a
        den *= abs(b)
        for k in range(20):
            s[k + 1] -= Fraction((-1) ** k) / ((k + 1) * b ** (k + 1))
    k80 = int(mp.nint(mp.log(mp.mpf(den.numerator) / den.denominator) * mp.mpf(2) ** 80))
    s[0] -= Fraction(k80, 2 ** 80)
    c = [(dq(ws[k]) if k < 12 else 0) - x for k, x in enumerate(s)]
    while abs(c[-1]) / 16 ** (len(c) - 1) < Fraction(1, 2 ** 62):
        c.pop()
    A = [round(x * 2 ** 160) for x in c]
    for s in range(4, 12):
        if all(cheb_ok(A, 160, s, 2 ** (s - 4), Fraction(1, 2 ** 50), t) for t in range(2 ** (s - 4))):
            return f'⟨{s}, {k80}, [{", ".join(map(str, A))}]⟩'
    raise SystemExit(f'cell {i}')


def log_cert(lq):
    """`A` of `Mathri.Lgamma.lgQOK`: `r + r^2 q(r)` minus the series of `log(1 + r)`."""
    c = [Fraction(0), Fraction(1)] + [dq(w) for w in lq]
    c += [Fraction(0)] * (11 - len(c))
    for k in range(10):
        c[k + 1] -= Fraction((-1) ** k, k + 1)
    A = [round(x * 2 ** 160) for x in c]
    assert all(cheb_ok(A, 160, 11, 33, Fraction(1, 2 ** 54), t) for t in range(33))
    return ', '.join(map(str, A))


def words(ws):
    return ',\n  '.join(', '.join(f'0x{w:016x}#64' for w in ws[k:k + 4]) for k in range(0, len(ws), 4))


MODES = ['nearest', 'towardZero', 'up', 'down']
# The modules of each part of the listed inputs, two modes each: one mode takes some 10 s.
SAME = {'Same': MODES[:2], 'SameDir': MODES[2:]}


def nofma():
    """`mathri_lgammaf_cr` without FMA (`Mathri.Lgamma.lgmFn`): the checks of the scheme in every
    mode, the listed inputs, and the program. The cells and tables are those of the program with FMA."""
    head = '''/-
Generated by `tools/gen/gamma/gen_lgammaf_estrin.py`; do not edit.

'''
    for k in range(4):
        log = '''
set_option maxRecDepth 100000 in
theorem logM : lgQMOK Data.Q = true := by decide +kernel
''' if k == 0 else ''
        put(f'{DIR}/NoFma/Cert/Scheme{k}.lean', head + f'''The bounds of the schemes of `mathri_lgammaf_cr` without FMA in every mode, cells {11 * k} … {11 * k + 10}
(`Mathri.Lgamma.lcellMOK`).
-/
import Mathri.Lgamma.F32.CR.Estrin.NoFma.Spec
import Mathri.Lgamma.F32.CR.Estrin.Data

namespace {NS}.NoFma.Cert

open Mathri.Lgamma Mathri.Tgamma

set_option maxRecDepth 100000 in
theorem cellsM{k} : (List.range 11).all (fun i => lcellMOK (row16 Data.T 12 (BitVec.ofNat 32 ({11 * k} + i)))) =
    true := by decide +kernel
{log}
end {NS}.NoFma.Cert
''')
    for k, (name, modes) in itertools.product(range(XPARTS), SAME.items()):
        thms = '\n'.join(f'''set_option maxRecDepth 100000 in
theorem s{k}_{m} : Exc.X{k}.all (lgmSameOK .{m} Data.T Data.U Data.Q) = true := by decide +kernel
''' for m in modes)
        put(f'{DIR}/NoFma/Cert/{name}{k}.lean', head + f'''The inputs `X{k}` of `Mathri.Lgamma.F32.CR.Exc`, listed by `Mathri.TMD.lgammaf_cell`, round as the
binary64 of their exceptions do in the modes {', '.join(modes)} (`Mathri.Lgamma.lgmSameOK`).
-/
import Mathri.Lgamma.F32.CR.Estrin.NoFma.Spec
import Mathri.Lgamma.F32.CR.Estrin.Data
import Mathri.Lgamma.F32.CR.Exc

namespace {NS}.NoFma.Cert

open Mathri.Lgamma

{thms}
end {NS}.NoFma.Cert
''')
    imps = '\n'.join(f'import {NS}.NoFma.Cert.{name}{k}' for k in range(XPARTS) for name in SAME)
    cases = '\n'.join(f'''  · simp only [Exc.X, List.all_append, {", ".join(f"Cert.s{k}_{m}" for k in range(XPARTS))},
      Bool.and_self]''' for m in ['nearest', 'down', 'up', 'towardZero'])
    put(f'{DIR}/NoFma.lean', head + f'''`mathri_lgammaf_cr` without FMA (docs/lgamma.md): the cells of `Mathri.Lgamma.F32.CR.Estrin.Gen` in every
rounding mode, each step a product and a sum, down to the smallest normal `|x - n|`; `+inf` at the poles
`x ≤ -2^23`; elsewhere the program of `Mathri.Lgamma.F32.CR.Gen`.
Correctly rounded in the four rounding modes of C under `Mathri.TMD.lgammaf_cell`
(`Mathri.Lgamma.F32.CR.Estrin.NoFma.Spec`). The cells have no exceptions.
-/
import Mathri.Lgamma.F32.CR.Estrin.Gen
import Mathri.Lgamma.F32.CR.Estrin.NoFma.Spec
import {NS}.NoFma.Cert.Scheme0
import {NS}.NoFma.Cert.Scheme1
import {NS}.NoFma.Cert.Scheme2
import {NS}.NoFma.Cert.Scheme3
{imps}

namespace {NS}.NoFma

open Mathri.Lgamma Mathri.Tgamma

/-- The inputs the axiom lists round as the binary64 of their exceptions do, in the modes of C. -/
theorem same : ∀ m : Mathri.IR.Mode, lgmCMode m → Exc.X.all (lgmSameOK m Data.T Data.U Data.Q) = true := by
  intro m hm
  rcases hm with rfl | rfl | rfl | rfl
{cases}

theorem cellsM : ∀ i < 44, lcellMOK (row16 Data.T 12 (BitVec.ofNat 32 i)) = true := fun i hi => by
  have h : ∀ k < 4, (List.range 11).all (fun j => lcellMOK (row16 Data.T 12 (BitVec.ofNat 32 (11 * k + j)))) =
      true := fun k hk => by
    match k, hk with
    | 0, _ => exact Cert.cellsM0
    | 1, _ => exact Cert.cellsM1
    | 2, _ => exact Cert.cellsM2
    | 3, _ => exact Cert.cellsM3
    | n + 4, h => exact absurd h (by omega)
  have := List.all_eq_true.1 (h (i / 11) (by omega)) (i % 11) (List.mem_range.2 (Nat.mod_lt _ (by omega)))
  rwa [Nat.div_add_mod] at this

theorem ok : LgmOK Data.T Data.U Data.Q W.lit Exc.X Mathri.TMD.lgammafCellNear :=
  ⟨W.tm, Data.logOK, Cert.logM, Gen.cells,
    cellsM, CR.Gen.cover, CR.Gen.excOK, same⟩

/-- `mathri_lgammaf_cr`, without FMA. -/
def fn : Mathri.IR.Fn1 :=
  lgmFn Data.T Data.U Data.Q "lgammaf_cr_nf_slow" CR.Gen.fn "mathri_lgammaf_cr"

/-- **`mathri_lgammaf_cr` without FMA is correctly rounded in the four rounding modes of C**, under
`Mathri.TMD.lgammaf_cell`. -/
theorem spec (m : Mathri.IR.Mode) (hm : lgmCMode m) : LgammaSpec32RM m (fn.runM m) :=
  lgm_spec ok Mathri.TMD.lgammaf_cell CR.Gen.spec _ _ m hm

/-- `mathri_lgammaf_cr` without FMA in round-to-nearest, as the family promises. -/
def cr : CertifiedLgammafCR where
  fn := fn
  theorem_ := "{NS}.NoFma.cr"
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸ spec .nearest (Or.inl rfl)

end {NS}.NoFma
''')


def main():
    wp, we = model()

    def lit(q):
        return f'({q.numerator} : ℚ) / {q.denominator}'
    put(f'{DIR}/W.lean', f'''/-
Generated by `tools/gen/gamma/gen_lgammaf_estrin.py`; do not edit.

The literal Taylor model of `log Γ(3 + h) - log 2` on `|h| ≤ 9/16` is the computed one
(`Mathri.Tgamma.lgW {WARGS}`).
-/
import Mathri.Lgamma.F32.CR.Estrin.Check

namespace {NS}.W

open Mathri.Lgamma

/-- The model. -/
def lit : Mathri.Real.TMod := ⟨[{", ".join(map(lit, wp))}],
  {lit(we)}⟩

set_option maxRecDepth 100000 in
theorem eq : Mathri.Tgamma.lgW {WARGS} = lit := by decide +kernel

/-- `lit` is a Taylor model of `log Γ(3 + h) - log 2`. -/
theorem tm : LogGammaWTM lit := eq ▸ tm_lgW {WARGS}

end {NS}.W
''')
    with Pool() as p:
        rows = p.map(row, range(N), chunksize=2)
    ws = [w for r in rows for w in r + [0] * 4]
    ws += [0] * (SIZE - len(ws))
    lt, lq = log_table()
    put(f'{DIR}/Data.lean', f'''/-
Generated by `tools/gen/gamma/gen_lgammaf_estrin.py`; do not edit.

The tables of `mathri_lgammaf_cr`'s cells (`Mathri.Lgamma.lgEstFn`): 12 coefficients around
`(i - 19)/8`, `i < 44`, and four zeros; the logarithm's pairs `(ic, -log ic)` and its polynomial.
-/
import Mathri.Lgamma.F32.CR.Estrin.Fn

namespace {NS}.Data

/-- The table of the cells. -/
def T : List (BitVec 64) := [
  {words(ws)}]

/-- The logarithm's table. -/
def U : List (BitVec 64) := [
  {words(lt)}]

/-- The logarithm's polynomial. -/
def Q : List ℕ := [{", ".join(f"0x{w:016x}" for w in lq)}]

set_option maxRecDepth 100000 in
theorem logOK : Mathri.Lgamma.LgOK U Q :=
  ⟨by decide +kernel, by decide +kernel, [{log_cert(lq)}],
    by decide +kernel⟩

end {NS}.Data
''')
    parts = [list(range(k, min(k + CHUNK, N))) for k in range(0, N, CHUNK)]
    for k, p in enumerate(parts):
        body = '\n'.join(f'''set_option maxRecDepth 100000 in
theorem c{i} : ∃ C, lcellOK W.lit (row16 Data.T 12 (BitVec.ofNat 32 {i})) {i} C = true :=
  ⟨{cert(i, rows[i], wp)}, by
    decide +kernel⟩
''' for i in p)
        put(f'{DIR}/Cert/Cells{k}.lean', f'''/-
Generated by `tools/gen/gamma/gen_lgammaf_estrin.py`; do not edit.

The checks of the cells {p[0]} … {p[-1]} of `mathri_lgammaf_cr` (`Mathri.Lgamma.lcellOK`).
-/
import Mathri.Lgamma.F32.CR.Estrin.Check
import Mathri.Lgamma.F32.CR.Estrin.Data
import Mathri.Lgamma.F32.CR.Estrin.W

namespace {NS}.Cert

open Mathri.Lgamma Mathri.Tgamma

{body}
end {NS}.Cert
''')
    for k in range(XPARTS):
        put(f'{DIR}/Cert/Same{k}.lean', f'''/-
Generated by `tools/gen/gamma/gen_lgammaf_estrin.py`; do not edit.

The inputs `X{k}` of `Mathri.Lgamma.F32.CR.Exc`, listed by `Mathri.TMD.lgammaf_cell`, round as the
binary64 of their exceptions do (`Mathri.Lgamma.lgSameOK`).
-/
import Mathri.Lgamma.F32.CR.Estrin.Spec
import Mathri.Lgamma.F32.CR.Estrin.Data
import Mathri.Lgamma.F32.CR.Exc

namespace {NS}.Cert

open Mathri.Lgamma

set_option maxRecDepth 100000 in
theorem s{k} : Exc.X{k}.all (lgSameOK Data.T Data.U Data.Q) = true := by decide +kernel

end {NS}.Cert
''')
    imps = '\n'.join([f'import {NS}.Cert.Cells{k}' for k in range(len(parts))] +
                     [f'import {NS}.Cert.Same{k}' for k in range(XPARTS)])
    cases = '\n'.join(f'  | {i}, _ => exact Cert.c{i}' for i in range(N))
    put(f'{DIR}/Gen.lean', f'''/-
Generated by `tools/gen/gamma/gen_lgammaf_estrin.py`; do not edit.

`mathri_lgammaf_cr` with FMA (docs/lgamma.md): 44 cells of width 1/8 on `-2.4375 < x < 3.0625` in
round-to-nearest-even; elsewhere, next to the integers and in the other modes, the program of
`Mathri.Lgamma.F32.CR.Gen`. Correctly rounded in every rounding mode under
`Mathri.TMD.lgammaf_cell` (`Mathri.Lgamma.F32.CR.Estrin.Spec`). The cells have no exceptions.
-/
import Mathri.Lgamma.F32.CR.Estrin.Spec
import Mathri.Lgamma.F32.CR.Estrin.Data
import Mathri.Lgamma.F32.CR.Estrin.W
import Mathri.Lgamma.F32.CR.Gen
import Mathri.Lgamma.Promise
{imps}

namespace {NS}.Gen

open Mathri.Lgamma Mathri.Tgamma

theorem cells : ∀ i < 44, ∃ C,
    lcellOK W.lit (row16 Data.T 12 (BitVec.ofNat 32 i)) i C = true := by
  intro i hi
  match i, hi with
{cases}
  | n + 44, h => exact absurd h (by omega)

/-- The inputs the axiom lists round as the binary64 of their exceptions do. -/
theorem same : Exc.X.all (lgSameOK Data.T Data.U Data.Q) = true := by
  simp only [Exc.X, List.all_append, {", ".join(f"Cert.s{k}" for k in range(XPARTS))}, Bool.and_self]

theorem ok : LgEstOK Data.T Data.U Data.Q W.lit Exc.X Mathri.TMD.lgammafCellNear :=
  ⟨W.tm, Data.logOK, cells, CR.Gen.cover, CR.Gen.excOK, same⟩

/-- `mathri_lgammaf_cr`, with FMA. -/
def fn : Mathri.IR.Fn1 :=
  lgEstFn Data.T Data.U Data.Q "lgammaf_cr_slow" CR.Gen.fn "mathri_lgammaf_cr"

/-- **`mathri_lgammaf_cr` with FMA is correctly rounded in every rounding mode**, under
`Mathri.TMD.lgammaf_cell`. -/
theorem spec (m : Mathri.IR.Mode) : LgammaSpec32RM m (fn.runM m) :=
  lgEst_spec ok Mathri.TMD.lgammaf_cell CR.Gen.spec _ _ m

/-- `mathri_lgammaf_cr` with FMA in round-to-nearest, as the family promises. -/
def cr : CertifiedLgammafCR where
  fn := fn
  theorem_ := "{NS}.Gen.cr"
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸ spec .nearest

end {NS}.Gen
''')


if __name__ == '__main__':
    if '--nofma' in sys.argv:
        nofma()
    else:
        main()
        nofma()
