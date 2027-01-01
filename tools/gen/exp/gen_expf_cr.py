#!/usr/bin/env python3
"""Write `Mathri/Exp/F32/CR/Gen.lean`: the instance of `mathri_expf_cr`
(docs/cellpoly.md, docs/expf.md), correctly rounded in every rounding mode under
`Mathri.TMD.expf_cell` (`Mathri.Exp.F32.CR.Spec`), from the C that tools/cellpoly writes.

It reads from `tools/cellpoly/generated/expf.c`:

* the table `T[j] = RN(2^(j/64))` (it must be that of `Mathri.Exp2.F32.Inst.W`, which the
  instance shares) and the coefficients `c1 … c5` of `P(r) = r·(c1 + r·(c2 + …))`;
* the exceptions (`EX`, `EZ`): words whose result is `rnd(z)`, `z` in the cell of `e^x`;

and from `Mathri/Exp/F32/CR/TMD.lean` the inputs listed by the axiom with their cells.
Every listed input that is not an exception becomes a hard input: this script runs the kernel
(`Mathri.Exp.efKerM`) on it in the six modes, in exact rational arithmetic, and lists the words
of its results (in the order of `Mathri.CellPoly.modeIx`); it stops if one lies outside the cell
(`cpInCellM`), which would need another exception.

Nothing computed here is trusted: the kernel checks every word (`EfCPOK`), the results of the
hard inputs by evaluation. The polynomial's accuracy (`EfPolyOK`) is proved by `interval` on `P(r)`
less the Taylor polynomial of degree 9 of `exp(r·ln2Lo)`, expanded into monomials, whose rational
coefficients this script computes.

    python tools/gen/exp/gen_expf_cr.py [C]    # writes Mathri/Exp/F32/CR/Gen.lean

With `--fma` it writes `Mathri/Exp/F32/CR/GenFma.lean` instead: the program with FMA
(`Mathri.Exp.efFastFn` around the kernel `Mathri.Exp.efKerCPFmaM`, docs/expf.md), whose fast path
runs the kernel on every input `2^-17 <= |x| < 0x1.62e43p6`: the inputs listed by the axiom there
become its hard inputs, evaluated here with the kernel of FMA in the six modes.
"""
import os
import re
import struct
import sys
from fractions import Fraction as F
from math import factorial
import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
from exhash import find as exhash
from leanmod import as_module

ROOT = os.path.abspath(os.path.join(__file__, '../../../..'))
SRC = os.path.join(ROOT, 'tools', 'cellpoly', 'generated', 'expf.c')
TMD = os.path.join(ROOT, 'Mathri', 'Exp', 'F32', 'CR', 'TMD.lean')
OUT = os.path.join(ROOT, 'Mathri', 'Exp', 'F32', 'CR', 'Gen.lean')
OUT_FMA = os.path.join(ROOT, 'Mathri', 'Exp', 'F32', 'CR', 'GenFma.lean')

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


def kernel_fma(T, C, w: int, mode: str) -> F:
    """`Mathri.Exp.efKerCPFmaM` in `mode` at the binary32 word `w`: the reduction of `kernel`,
    `tr = te*r`, Horner's scheme with FMA for `h`, and `y = fma(tr, h, te)`."""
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
    tr = rnd(te * r, mode)
    h = rnd(r * F(C[4]) + F(C[3]), mode)
    for c in reversed(C[:3]):
        h = rnd(r * h + F(c), mode)
    return rnd(tr * h + te, mode)


def in_fast(w: int) -> bool:
    """`Mathri.Exp.efFastW`: `2^-17 <= |x| < 0x1.62e43p6`."""
    return 0x37000000 <= w % 2 ** 31 < 0x42b17218


def main_fma(T, C, exc, near) -> None:
    exw = {w for w, _ in exc}
    hard = []
    for w, n in near:
        if not in_fast(w):
            continue
        assert w not in exw, f'exception {w:08x} in the fast path'
        ys = [kernel_fma(T, C, w, m) for m in MODES]
        for m, y in zip(MODES, ys):
            assert in_mode(m, n, y), f'{w:08x} in {m}: the kernel with FMA rounds away from the cell'
        hard.append((w, [to_word(y) for y in ys]))
    hd = ',\n  '.join(f'(0x{w:08x}, [' + ', '.join(f'0x{y:016x}' for y in ys) + '])' for w, ys in hard)
    text = f'''/-
Generated by `tools/gen/exp/gen_expf_cr.py --fma` from `tools/cellpoly/generated/expf.c`; do not edit.

`mathri_expf_cr` with FMA (docs/cellpoly.md, docs/expf.md): the program of
`Mathri.Exp.F32.CR.Gen` with a fast path in front (`Mathri.Exp.efFastFn`) that runs the kernel
with the core of FMA (`Mathri.Exp.efKerCPFmaM`, the coefficients of `Gen`) on every input
`2^-17 ≤ |x| < 0x1.62e43p6`, correctly rounded in every rounding mode under
`Mathri.TMD.expf_cell` (`Mathri.Exp.F32.CR.FastSpec`). The kernel checks every word
(`EfFastOK`): the {len(hard)} inputs listed by the axiom in the fast path, by running the kernel in
each mode; no exception lies there.
-/
import Mathri.Exp.F32.CR.Gen
import Mathri.Exp.F32.CR.FastSpec

namespace Mathri.Exp.F32.CR.GenFma

open Mathri.Exp Mathri.Exp2 Mathri.F64 Mathri.CellPoly

/-- The inputs listed by the axiom in the fast path, with the words of the kernel's result in the
six modes (`modeIx`). -/
def hard : List (ℕ × List ℕ) := [
  {hd}]

set_option maxRecDepth 100000 in
theorem cover : efFastCover Mathri.TMD.expfCellNear hard = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hardOK : efCPHardOK Mathri.TMD.expfCellNear hard = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hardEval (m : Mathri.IR.Mode) : efHardEvalK (efKerCPFmaM m Gen.E) m hard = true := by
  cases m <;> float_decide [efHardEvalK, modeIx, efKerCPFmaM, e2CoreCPFmaM, e2HornerFmaM, e2TabF,
    e2ScaleF, extM, f64w, wSH, wBias, Gen.E, Mathri.Exp2.F32.Inst.W, Mathri.Exp.F32.Inst.E, hard]

theorem fastOK : EfFastOK (fun m => efKerCPFmaM m Gen.E) Mathri.TMD.expfCellNear hard where
  ker m _ hx hlo hhi := efCPKerFma_exp m Gen.ok.inst Gen.ok.red Gen.ok.poly hx hlo hhi
  cover := cover
  hardOK := hardOK
  hardEval := hardEval

/-- `mathri_expf_cr` with FMA. -/
def fn : Mathri.IR.Fn1 := efFastFn (efKerCPFmaIR Gen.E) Gen.E Gen.X Gen.H "mathri_expf_cr"

/-- **`mathri_expf_cr` with FMA is correctly rounded in every rounding mode**, under
`Mathri.TMD.expf_cell`. -/
theorem spec (m : Mathri.IR.Mode) : ExpSpec32RM m (fn.runM m) :=
  efFastFn_spec (fun m ux x => efKerCPFmaIR_evalM m Gen.E ux x) Gen.ok fastOK
    Mathri.TMD.expf_cell Gen.hashOK _ m

/-- `mathri_expf_cr` with FMA in round-to-nearest, as the family promises (`Mathri.Exp.expf`). -/
def cr : CertifiedExpfCR where
  fn := fn
  theorem_ := "Mathri.Exp.F32.CR.GenFma.cr"
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸ expSpec32CR_of_RM (spec .nearest)
'''
    with open(OUT_FMA, 'w', encoding='utf-8', newline='\n') as f:
        f.write(as_module(text))
    print(f'{len(hard)} hard inputs in the fast path; wrote {OUT_FMA}')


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
    args = [a for a in sys.argv[1:] if a != '--fma']
    src = args[0] if args else SRC
    with open(src, encoding='utf-8') as f:
        T, C, exc = parse(f.read())
    near = near_list()
    if '--fma' in sys.argv[1:]:
        main_fma(T, C, exc, near)
        return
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
Generated by `tools/gen/exp/gen_expf_cr.py` from `tools/cellpoly/generated/expf.c`; do not edit.

`mathri_expf_cr` (docs/cellpoly.md, docs/expf.md): the binary32 `exp` with one
polynomial, correctly rounded in every rounding mode under `Mathri.TMD.expf_cell`
(`Mathri.Exp.F32.CR.Spec`). The coefficients come from tools/cellpoly; the table of
`2^(j/64)` and `1/log 2 ≈ IH + IL` are those of the other binary32 `exp` programs
(`Mathri.Exp.F32.Inst`). The kernel checks every word (`EfCPOK`): {len(exc)} exceptions, and the other
{len(hard)} inputs listed by the axiom by running the kernel in each mode.
-/
import Mathri.Exp.F32.CR.Spec
import Mathri.Exp.F32.Inst
import FloatLib.Tactic.Interval

namespace Mathri.Exp.F32.CR.Gen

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

/-- The perfect hash of the exceptions' words (`tools/gen/common/exhash.py`). -/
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
  theorem_ := "Mathri.Exp.F32.CR.Gen.cr"
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸ expSpec32CR_of_RM (spec .nearest)
'''
    with open(OUT, 'w', encoding='utf-8', newline='\n') as f:
        f.write(as_module(text, private_imports=r'FloatLib\.Tactic\.Interval'))
    print(f'{len(exc)} exceptions, {len(hard)} hard inputs; wrote {OUT}')


if __name__ == '__main__':
    main()
