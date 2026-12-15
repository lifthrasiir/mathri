#!/usr/bin/env python3
"""Write `Mathri/Exp/F32/CR/CellPoly/Gen.lean`: the instance of the CellPoly `mathri_expf_cr`
(docs/cellpoly.md, docs/expf.md), correctly rounded in every rounding mode under
`Mathri.TMD.expf_cell` (`Mathri.Exp.F32.CR.CellPoly.Spec`), from the C that tools/cellpoly writes.

It reads from `tools/cellpoly/generated/expf.c`:

* the table `T[j] = RN(2^(j/64))` (it must be that of `Mathri.Exp2.F32.Inst.W`, which the
  instance shares) and the coefficients `c1 … c5` of `P(r) = r·(c1 + r·(c2 + …))`;
* the exceptions (`EX`, `EZ`): words whose result is `rnd(z)`, `z` in the cell of `e^x`;

and from `Mathri/Exp/F32/CR/CellPoly/TMD.lean` the inputs listed by the axiom with their cells.
Every listed input that is not an exception becomes a hard input: this script runs the kernel
(`Mathri.Exp.efKerM`) on it in the six modes, in exact rational arithmetic, and lists the words
of its results (in the order of `Mathri.CellPoly.modeIx`); it stops if one lies outside the cell
(`cpInCellM`), which would need another exception.

Nothing computed here is trusted: the kernel checks every word (`EfCPOK`), the results of the
hard inputs by evaluation. The polynomial's accuracy (`EfPolyOK`) is proved by `interval` on `P(r)`
less the Taylor polynomial of degree 9 of `exp(r·ln2Lo)`, expanded into monomials, whose rational
coefficients this script computes.

    python tools/gen_expf_cr.py [C]    # writes Mathri/Exp/F32/CR/CellPoly/Gen.lean
"""
import os
import re
import struct
import sys
from fractions import Fraction as F
from math import factorial
from exhash import find as exhash
from leanmod import as_module

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, 'tools', 'cellpoly', 'generated', 'expf.c')
TMD = os.path.join(ROOT, 'Mathri', 'Exp', 'F32', 'CR', 'CellPoly', 'TMD.lean')
OUT = os.path.join(ROOT, 'Mathri', 'Exp', 'F32', 'CR', 'CellPoly', 'Gen.lean')

# `Mathri.Real.ln2Lo`.
LN2 = F(235865763225513294137944142764154484399, 2 ** 128)
# `Mathri.Exp.F32.Inst.E`: 1/log 2 ≈ IH + IL.
W_IH, W_IL = 0x3ff7154765000000, 0x3e05c17f0bbbe880
SH = F(3, 2) * 2 ** 46
# `Mathri.CellPoly.modeIx`
MODES = ['nearest', 'nearestAway', 'down', 'up', 'towardZero', 'away']


def word(d: float) -> int:
    return struct.unpack('<Q', struct.pack('<d', d))[0]


def dbl(w: int) -> float:
    return struct.unpack('<d', struct.pack('<Q', w))[0]


def f32(w: int) -> float:
    return struct.unpack('<f', struct.pack('<I', w))[0]


def rat(q: F, ty: str = 'ℚ') -> str:
    if q.denominator == 1:
        return f'({q.numerator} : {ty})'
    return f'({q.numerator} / {q.denominator} : {ty})'


def rnd(q: F, mode: str) -> F:
    """`q` rounded to binary64 in `mode` (normal results only)."""
    if q == 0:
        return q
    a = abs(q)
    e = a.numerator.bit_length() - a.denominator.bit_length()
    if F(2) ** e > a:
        e -= 1
    assert -1022 <= e <= 1023, q
    ulp = F(2) ** (e - 52)
    m = a / ulp
    lo = m.numerator // m.denominator
    frac = m - lo
    neg = q < 0
    if frac == 0:
        n = lo
    elif mode == 'nearest':
        n = lo + (frac > F(1, 2) or (frac == F(1, 2) and lo % 2 == 1))
    elif mode == 'nearestAway':
        n = lo + (frac >= F(1, 2))
    elif mode == 'towardZero':
        n = lo
    elif mode == 'away':
        n = lo + 1
    elif mode == 'down':
        n = lo + 1 if neg else lo
    elif mode == 'up':
        n = lo if neg else lo + 1
    else:
        raise ValueError(mode)
    v = n * ulp
    return -v if neg else v


def to_word(q: F) -> int:
    d = float(q)
    assert F(d) == q, q
    return word(d)


def kernel(T, C, w: int, mode: str) -> F:
    """`Mathri.Exp.efKerM` in `mode` at the binary32 word `w`."""
    xd = F(f32(w))
    t = rnd(xd * F(dbl(W_IH)), mode)
    s = rnd(t + SH, mode)
    kd = rnd(s - SH, mode)
    rh = rnd(t - kd, mode)
    r = rnd(rnd(xd * F(dbl(W_IL)), mode) + rh, mode)
    k = kd * 64
    assert k.denominator == 1
    k = int(k)
    te = rnd(F(T[k % 64]) * F(2) ** (k // 64), mode)
    q = rnd(r * F(C[4]), mode)
    for c in reversed(C[:4]):
        q = rnd(r * rnd(F(c) + q, mode), mode)
    return rnd(te + rnd(te * q, mode), mode)


def g25(n: int) -> F:
    if n < 2 ** 24:
        return n * F(1, 2 ** 150)
    return (2 ** 24 + n % 2 ** 24) * F(2) ** (n // 2 ** 24 - 151)


def in_cell(mode: str, n: int, y: F) -> bool:
    """`Mathri.CellPoly.cpInCellM`."""
    a, b = g25(n), g25(n + 1)
    return (0 < y and (a < y or (a == y and mode in ('down', 'towardZero')))
            and (y < b or (y == b and mode in ('up', 'away'))) and y <= 16777215 * F(2) ** 104)


def cell_sel(mode: str, n: int) -> int:
    """`Mathri.F32.cellSel`."""
    if mode in ('down', 'towardZero'):
        return n - n % 2
    if mode in ('up', 'away'):
        return n - n % 2 + 2
    return n + n % 2


def in_mode(mode: str, n: int, y: F) -> bool:
    """`Mathri.Exp.efCPInM`: in a cell that rounds like `n` in `mode`, or the binary32 selected."""
    s = cell_sel(mode, n)
    return (any(cell_sel(mode, k) == s and in_cell(mode, k, y) for k in (max(n - 1, 0), n, n + 1))
            or (0 < y and y == g25(s) and y <= 16777215 * F(2) ** 104))


def array(c: str, name: str) -> list[str]:
    m = re.search(r'\b' + name + r'\[\d+\]\s*=\s*\{([^}]*)\}', c)
    assert m, name
    return [t for t in re.split(r'[\s,]+', m.group(1)) if t]


def parse(c: str):
    T = [float.fromhex(t) for t in array(c, 'mathri_cellpoly_expf_T')]
    assert len(T) == 64
    coeffs = re.findall(r'q = r \* \(?([-0-9a-fx.p+]+)', c)
    C = [float.fromhex(t) for t in reversed(coeffs)]
    assert len(C) == 5, C
    EX = [int(t, 16) for t in array(c, 'mathri_cellpoly_expf_EX')]
    EZ = [float.fromhex(t) for t in array(c, 'mathri_cellpoly_expf_EZ')]
    assert len(EX) == len(EZ)
    return T, C, list(zip(EX, EZ))


def near_list() -> list[tuple[int, int]]:
    with open(TMD, encoding='utf-8') as f:
        s = f.read()
    body = s[s.index('\n-- BEGIN expfCellNear'):s.index('\n-- END expfCellNear')]
    return [(int(a, 16), int(b)) for a, b in re.findall(r'\((0x[0-9a-f]+), (\d+)\)', body)]


def main() -> None:
    src = sys.argv[1] if len(sys.argv) > 1 else SRC
    with open(src, encoding='utf-8') as f:
        T, C, exc = parse(f.read())
    near = near_list()
    with open(os.path.join(ROOT, 'Mathri', 'Exp2', 'F32', 'Inst.lean'), encoding='utf-8') as f:
        shared = [int(t, 16) for t in re.findall(r'0x([0-9a-f]{16})#64', f.read())]
    assert shared == [word(t) for t in T], 'the table is not that of Mathri.Exp2.F32.Inst.W'
    exw = {w for w, _ in exc}
    cells = dict(near)
    for w, z in exc:
        assert w in cells, f'exception {w:08x} is not listed by the axiom'
        a, b = g25(cells[w]), g25(cells[w] + 1)
        assert a < F(z) < b, f'exception {w:08x}: z outside the cell'
    hard = []
    for w, n in near:
        if w in exw:
            continue
        ys = [kernel(T, C, w, m) for m in MODES]
        for m, y in zip(MODES, ys):
            assert in_mode(m, n, y), f'{w:08x} in {m}: the kernel rounds away from the cell'
        hard.append((w, [to_word(y) for y in ys]))
    cq = [F(c) for c in C]
    cs = ' '.join(rat(q) for q in cq)
    d = [(cq[i - 1] if i <= 5 else 0) - LN2 ** i / factorial(i) for i in range(1, 10)]
    mono = ' + '.join(f'{rat(di, "ℝ")} * r ^ {i}' for i, di in enumerate(d, 1))
    words = '\n'.join(f'    wC{i + 1} := 0x{word(c):016x}' for i, c in enumerate(C))
    ex = ',\n  '.join(f'(0x{w:08x}, 0x{word(z):016x})' for w, z in exc)
    hd = ',\n  '.join(f'(0x{w:08x}, [' + ', '.join(f'0x{y:016x}' for y in ys) + '])' for w, ys in hard)
    hm, hb = exhash([w for w, _ in exc])
    cast = ' '.join(f'(({rat(q)} : ℚ) : ℝ)' for q in cq)
    text = f'''/-
Generated by `tools/gen_expf_cr.py` from `tools/cellpoly/generated/expf.c`; do not edit.

The CellPoly `mathri_expf_cr` (docs/cellpoly.md, docs/expf.md): the binary32 `exp` with one
polynomial, correctly rounded in every rounding mode under `Mathri.TMD.expf_cell`
(`Mathri.Exp.F32.CR.CellPoly.Spec`). The coefficients come from tools/cellpoly; the table of
`2^(j/64)` and `1/log 2 ≈ IH + IL` are those of the other binary32 `exp` programs
(`Mathri.Exp.F32.Inst`). The kernel checks every word (`EfCPOK`): {len(exc)} exceptions, and the other
{len(hard)} inputs listed by the axiom by running the kernel in each mode.
-/
import Mathri.Exp.F32.CR.CellPoly.Spec
import Mathri.Exp.F32.Inst
import FloatLib.Tactic.Interval

namespace Mathri.Exp.F32.CR.CellPoly.Gen

open Mathri.Exp Mathri.Exp2 Mathri.F64 Mathri.CellPoly

def E : EfWords where
  W := {{
{words}
    T := Mathri.Exp2.F32.Inst.W.T }}
  wIH := Mathri.Exp.F32.Inst.E.wIH
  wIL := Mathri.Exp.F32.Inst.E.wIL

/-- The exceptions: the word of `x` and that of the binary64 `z` whose rounding is returned. -/
def X : List (ℕ × ℕ) := [
  {ex}]

/-- The perfect hash of the exceptions' words (`tools/exhash.py`). -/
def H : Mathri.IR.ExHash := ⟨0x{hm:08x}#32, {hb}⟩

set_option maxRecDepth 100000 in
theorem hashOK : cpHashOK H X = true := by decide +kernel

/-- The inputs listed by the axiom that are no exceptions, with the words of the kernel's result in
the six modes (`modeIx`). -/
def hard : List (ℕ × List ℕ) := [
  {hd}]

set_option maxRecDepth 100000 in
theorem inst : CPInst E.W {cs} where
  dec := by decide +kernel
  bnd := by norm_num [abs_le]
  tab := Mathri.Exp2.F32.Inst.inst.tab

theorem poly : EfPolyOK {cs} := by
  intro r hr
  have e : e2PolyR {cast} r -
      ∑ m ∈ Finset.range 9, (r * ((Mathri.Real.ln2Lo : ℚ) : ℝ)) ^ (m + 1) / ((m + 1).factorial : ℝ) =
      {mono} := by
    simp only [e2PolyR, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
      Mathri.Real.ln2Lo]
    push_cast
    ring
  rw [e]
  interval (depth := 14) (precision := 128)

set_option maxRecDepth 100000 in
theorem cover : efCPCover Mathri.TMD.expfCellNear X hard = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem excOK : efCPExcOK X Mathri.TMD.expfCellNear = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hardOK : efCPHardOK Mathri.TMD.expfCellNear hard = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hardEval (m : Mathri.IR.Mode) : efCPHardEval m E hard = true := by
  cases m <;> float_decide [efCPHardEval, modeIx, efKerM, e2CoreM, e2PolyM, e2TabF, e2ScaleF,
    extM, f64w, wSH, wBias, E, Mathri.Exp2.F32.Inst.W, Mathri.Exp.F32.Inst.E, hard]

/-- `1/log 2 ≈ IH + IL`, as checked for `Mathri.Exp.F32.Inst.E`. -/
theorem red : EfRedInst E 387270501 (47841608693713 / 75557863725914323419136 : ℚ) :=
  let h := Mathri.Exp.F32.Inst.inst.red
  ⟨h.dec, h.n_lt, h.il_le, h.inv⟩

theorem ok : EfCPOK E {cs} 387270501 (47841608693713 / 75557863725914323419136 : ℚ) X
    Mathri.TMD.expfCellNear hard :=
  ⟨inst, red, poly, cover, excOK, hardOK, hardEval⟩

/-- `mathri_expf_cr`. -/
def fn : Mathri.IR.Fn1 := efCPFn E X H "mathri_expf_cr"

/-- **`mathri_expf_cr` is correctly rounded in every rounding mode**, under
`Mathri.TMD.expf_cell`. -/
theorem spec (m : Mathri.IR.Mode) : ExpSpec32RM m (fn.runM m) :=
  efCPFn_spec ok Mathri.TMD.expf_cell hashOK _ m

/-- `mathri_expf_cr` in round-to-nearest, as the family promises (`Mathri.Exp.expf`). -/
def cr : CertifiedExpfCR where
  fn := fn
  theorem_ := "Mathri.Exp.F32.CR.CellPoly.Gen.cr"
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸ expSpec32CR_of_RM (spec .nearest)
'''
    with open(OUT, 'w', encoding='utf-8', newline='\n') as f:
        f.write(as_module(text, private_imports=r'FloatLib\.Tactic\.Interval'))
    print(f'{len(exc)} exceptions, {len(hard)} hard inputs; wrote {OUT}')


if __name__ == '__main__':
    main()
