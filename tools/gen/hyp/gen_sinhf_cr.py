#!/usr/bin/env python3
"""Write `Mathri/Sinh/F32/CR/CellPoly/Gen{Sinh,Cosh,Tanh}.lean`: the instances of the CellPoly
`sinhf`, `coshf` and `tanhf` (docs/sinhf.md), correctly rounded in every rounding mode under
`Mathri.TMD.<f>f_cell` (`Mathri.Sinh.F32.CR.CellPoly.Spec`), from the C that tools/cellpoly writes.

It reads from `tools/cellpoly/generated/<f>f.c` the table `M[j] = RN(2^(j/64) - 1)`, the
coefficients `c1 … c6` of `q = r·(c1 + r·(c2 + …))` and the exceptions, and from
`Mathri/Sinh/F32/CR/CellPoly/TMD.lean` the inputs the axiom lists. For each listed word `w`
and `w | 2^31` (`-x`) it computes the kernel's binary64 result in the six modes (in the order of
`Mathri.CellPoly.modeIx`) by an exact emulation of the model (`hcpKerM`); the kernel checks each
word by evaluation and against the cell. The header's hard inputs of the C must agree with it.

Nothing read here is trusted: the kernel checks every word. The accuracy of the polynomial
(`HPolyOK`) is proved by `interval` on `P(r)` less the Taylor polynomial of degree 9 of
`exp(r·ln2Lo) - 1`, expanded into monomials.

    python tools/gen/hyp/gen_sinhf_cr.py [--fma] [sinh|cosh|tanh …]    # default: all three

With `--fma` it writes `Gen{Sinh,Cosh,Tanh}Fma.lean` instead: the same programs with the polynomial
evaluated with FMA (`HCPWords.fma`, `Mathri.Sinh.hcpPolyFM`). A listed input whose result then
leaves its cell (not merely onto an end) becomes an exception, returning the middle of its cell.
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
DIR = os.path.join(ROOT, 'Mathri', 'Sinh', 'F32', 'CR', 'CellPoly')
TMD = os.path.join(DIR, 'TMD.lean')

# `Mathri.Real.ln2Lo`.
LN2 = F(235865763225513294137944142764154484399, 2 ** 128)

MODES = ['RN', 'RA', 'RD', 'RU', 'RZ', 'AW']  # `Mathri.CellPoly.modeIx`


def word(d: float) -> int:
    return struct.unpack('<Q', struct.pack('<d', d))[0]


def f64(w: int) -> F:
    return F(struct.unpack('<d', struct.pack('<Q', w))[0])


def f32(w: int) -> F:
    return F(struct.unpack('<f', struct.pack('<I', w))[0])


def rat(q: F, ty: str = 'ℚ') -> str:
    if q.denominator == 1:
        return f'({q.numerator} : {ty})'
    return f'({q.numerator} / {q.denominator} : {ty})'


# ---------------------------------------------------------------- binary64 in the six modes

def rnd(q: F, m: str) -> F:
    """`q` rounded to binary64 in the mode `m` (normal range: the kernel stays in it)."""
    if q == 0:
        return q
    s = -1 if q < 0 else 1
    a = abs(q)
    e = a.numerator.bit_length() - a.denominator.bit_length()
    if F(2) ** e > a:
        e -= 1
    assert F(2) ** e <= a < F(2) ** (e + 1)
    assert -1022 <= e <= 1023, q
    u = F(2) ** (e - 52)
    n = a / u
    lo = n.numerator // n.denominator
    fr = n - lo
    if fr == 0:
        k = lo
    elif m == 'RN':
        k = lo + 1 if fr > F(1, 2) or (fr == F(1, 2) and lo % 2 == 1) else lo
    elif m == 'RA':
        k = lo + 1 if fr >= F(1, 2) else lo
    elif m == 'RZ':
        k = lo
    elif m == 'AW':
        k = lo + 1
    elif m == 'RD':
        k = lo if s > 0 else lo + 1
    elif m == 'RU':
        k = lo + 1 if s > 0 else lo
    else:
        raise ValueError(m)
    return s * k * u


def bits64(q: F) -> int:
    d = float(q)
    assert F(d) == q
    return word(d)


IH = {'sinh': 0x3ff7154765000000, 'cosh': 0x3ff7154765000000, 'tanh': 0x4007154765000000}
IL = {'sinh': 0x3e05c17f0bbbe880, 'cosh': 0x3e05c17f0bbbe880, 'tanh': 0x3e15c17f0bbbe880}
SH = f64(0x42d8000000000000)


def kernel(kind: str, C: list, M: list, ux: int, m: str, fma: bool = False) -> F:
    """`hcpKerM m W kind ux`."""
    fm = lambda a, b, c: rnd(a * b + c, m)
    add = lambda a, b: rnd(a + b, m)
    sub = lambda a, b: rnd(a - b, m)
    mul = lambda a, b: rnd(a * b, m)
    div = lambda a, b: rnd(a / b, m)
    neg = ux > 0x7fffffff
    ad = f32(ux & 0x7fffffff)
    t = mul(ad, f64(IH[kind]))
    sx = add(t, SH)
    r0a = sub(t, sub(sx, SH))
    k1 = ((bits64(sx) & 0xfffffffffffff) - 0x8000000000000) % 2 ** 64
    back = r0a < 0
    r0b = add(r0a, F(1, 64)) if back else r0a
    k2 = (k1 - 1) % 2 ** 64 if back else k1
    small = t < F(1, 64)
    r0 = t if small else r0b
    k = 0 if small else k2
    r = add(r0, mul(ad, f64(IL[kind])))
    c = [F(x) for x in C]
    if fma:
        r2 = mul(r, r)
        qq = fm(r2, fm(r2, c[5], fm(r, c[4], c[3])), fm(r, c[2], c[1]))
        q = mul(r, fm(r, qq, c[0]))
    else:
        q = mul(r, c[5])
        for ci in reversed(c[:5]):
            q = mul(r, add(ci, q))
    sc = F(2) ** (k >> 6)
    tm = mul(F(M[k & 63]), sc)
    te = add(tm, sc)
    tq = mul(te, q)
    if kind == 'cosh':
        e = add(te, tq)
        return mul(F(1, 2), add(e, div(F(1), e)))
    em = add(add(tm, sub(sc, F(1))), tq)
    if kind == 'sinh':
        return mul(F(-1, 2) if neg else F(1, 2), add(em, div(em, add(em, F(1)))))
    return div(-em if neg else em, add(em, F(2)))


# ---------------------------------------------------------------- inputs

def array(c: str, name: str) -> list:
    mm = re.search(r'\b' + name + r'\[\d+\]\s*=\s*\{([^}]*)\}', c)
    assert mm, name
    return [t for t in re.split(r'[\s,]+', mm.group(1)) if t]


def parse(kind: str, c: str):
    M = [float.fromhex(t) for t in array(c, f'mathri_cellpoly_{kind}f_M')]
    assert len(M) == 64
    coeffs = re.findall(r'q = r \* \(?([-0-9a-fx.p+]+)', c)
    C = [float.fromhex(t) for t in reversed(coeffs)]
    assert len(C) == 6, C
    exc = []
    if f'mathri_cellpoly_{kind}f_EX' in c:
        EX = [int(t, 16) for t in array(c, f'mathri_cellpoly_{kind}f_EX')]
        EZ = [float.fromhex(t) for t in array(c, f'mathri_cellpoly_{kind}f_EZ')]
        assert len(EX) == len(EZ)
        exc = list(zip(EX, EZ))
    head = c[:c.index('*/')]
    hard = {}
    if 'Hard inputs' in head:
        for line in head[head.index('Hard inputs'):].split('\n')[1:]:
            ws = [int(t, 16) for t in line.strip(' *').split()]
            if ws:
                assert len(ws) == 7, line
                hard[ws[0]] = ws[1:]
    return M, C, exc, hard


def near_list(kind: str) -> list:
    with open(TMD, encoding='utf-8') as f:
        t = f.read()
    a = t.index(f'-- BEGIN {kind}fCellNear')
    b = t.index(f'-- END {kind}fCellNear')
    return [(int(w, 16), int(n)) for w, n in re.findall(r'\((0x[0-9a-f]+), (\d+)\)', t[a:b])]


def g25(n: int) -> F:
    if n < 2 ** 24:
        return n * F(2) ** -150
    return (2 ** 24 + n % 2 ** 24) * F(2) ** (n // 2 ** 24 - 151)


MAXR = F(16777215) * F(2) ** 104


def in_cell(n: int, neg: bool, y: F) -> bool:
    return (y < 0) == neg and y != 0 and g25(n) < abs(y) < g25(n + 1) and abs(y) <= MAXR


# ---------------------------------------------------------------- Lean

NAMES = {'sinh': 'Sinh', 'cosh': 'Cosh', 'tanh': 'Tanh'}
KINDS = {'sinh': '.sinh', 'cosh': '.cosh', 'tanh': '.tanh'}


def gen(kind: str, fma: bool = False) -> None:
    src = os.path.join(ROOT, 'tools', 'cellpoly', 'generated', f'{kind}f.c')
    with open(src, encoding='utf-8') as f:
        M, C, exc, hard = parse(kind, f.read())
    near = near_list(kind)
    nmap = dict(near)
    if fma:
        # a listed input whose result leaves its cell, not merely onto an end: an exception
        exc = list(exc)
        for w, n in near:
            for ws in (w, w | 0x80000000):
                if ws in {e for e, _ in exc}:
                    continue
                neg = kind != 'cosh' and ws > 0x7fffffff
                lo, hi = g25(n), g25(n + 1)
                for m in MODES:
                    y = kernel(kind, C, M, ws, m, True)
                    if not in_cell(n, neg, y) and abs(y) not in (lo, hi):
                        z = (lo + hi) / 2
                        exc.append((ws, float(-z if neg else z)))
                        break
        exc.sort(key=lambda e: (e[0] & 0x7fffffff, e[0]))
    exw = {w for w, _ in exc}
    for w, z in exc:
        n = nmap[w & 0x7fffffff]
        assert in_cell(n, w > 0x7fffffff, F(z)), hex(w)
    ev = []
    for w, n in near:
        for ws in (w, w | 0x80000000):
            if ws in exw:
                continue
            ys = [kernel(kind, C, M, ws, m, fma) for m in MODES]
            yw = [bits64(y) for y in ys]
            if ws in hard and not fma:
                assert hard[ws] == yw, (hex(ws), [hex(v) for v in hard[ws]], [hex(v) for v in yw])
            neg = kind != 'cosh' and ws > 0x7fffffff
            pairs = []
            for m, y in zip(MODES, ys):
                y2 = y
                if not in_cell(n, neg, y):
                    # on an end of the cell: its neighbour inside, which rounds alike (checked
                    # by the kernel, `hcpEvalRun`)
                    w2 = bits64(y)
                    lo, hi = (g25(n), g25(n + 1))
                    inward = 1 if abs(y) == lo else -1 if abs(y) == hi else None
                    assert inward is not None, (hex(ws), m, y)
                    y2 = f64(w2 + inward)
                    assert in_cell(n, neg, y2), (hex(ws), m)
                pairs.append((bits64(y), bits64(y2)))
            ev.append((ws, pairs))
    for w in hard:
        assert w in {p for p, _ in ev} or w in exw, hex(w)
    Name = NAMES[kind]
    cq = [F(c) for c in C]
    cs = ' '.join(rat(q) for q in cq)
    cast = ' '.join(f'(({rat(q)} : ℚ) : ℝ)' for q in cq)
    L = LN2
    # D(r) = (P(r) - T9(r))/r and P(r) - T9(r), as monomials
    d = [(cq[i] if i < 6 else 0) - L ** (i + 1) / factorial(i + 1) for i in range(9)]
    monoD = ' + '.join(f'{rat(di, "ℝ")} * r ^ {i}' for i, di in enumerate(d))
    monoP = ' + '.join(f'{rat(di, "ℝ")} * r ^ {i + 1}' for i, di in enumerate(d))
    tab = ',\n    '.join(', '.join(f'0x{word(t):016x}#64' for t in M[i:i + 4]) for i in range(0, 64, 4))
    words = '\n'.join(f'  wC{i + 1} := 0x{word(c):016x}' for i, c in enumerate(C))
    ex = ',\n  '.join(f'(0x{w:08x}, 0x{word(z):016x})' for w, z in exc)
    if exc:
        hm, hb = exhash([w for w, _ in exc])
    fn = f'mathri_{kind}f_cr'
    sfx = 'Fma' if fma else ''
    mod = f'Mathri.Sinh.F32.CR.CellPoly.Gen{Name}{sfx}'
    ev_parts = []
    chunk = 16
    for i in range(0, len(ev), chunk):
        ev_parts.append(ev[i:i + chunk])
    evdefs = []
    evthms = []
    for j, part in enumerate(ev_parts):
        body = ',\n  '.join(f'(0x{w:08x}, [' + ', '.join(
            f'(0x{a:016x}, 0x{b:016x})' if a != b else f'(0x{a:016x}, 0x{a:016x})'
            for a, b in ys) + '])' for w, ys in part)
        evdefs.append(f'def ev{j} : List (ℕ × List (ℕ × ℕ)) := [\n  {body}]')
        evthms.append(f'''set_option maxRecDepth 100000 in
theorem run{j} (m : Mathri.IR.Mode) : hcpEvalRun m W {KINDS[kind]} ev{j} = true := by
  cases m <;> float_decide [hcpEvalRun, modeIx, hcpKerM, hcpRedM, hcpCoreM, hcpFinM, hcpPolyM,
    hcpPolyNM, hcpPolyFM, hcpScale, hcpTab, extM, f64w, hcpIH, hcpIL, wHSH, wH0, wH1, wH2, wH2m6, wHHalf, wHNHalf, W,
    ev{j}]''')
    evcat = ' ++ '.join(f'ev{j}' for j in range(len(ev_parts))) or '[]'

    run_all = 'run0 m'
    for j in range(1, len(ev_parts)):
        run_all = f'hcpEvalRun_append ({run_all}) (run{j} m)'
    if exc:
        hash_ok = f'''/-- The perfect hash of the exceptions' words (`tools/gen/common/exhash.py`). -/
def H : Mathri.IR.ExHash := ⟨0x{hm:08x}#32, {hb}⟩

set_option maxRecDepth 100000 in
theorem hashOK : E = [] ∨ cpHashOK H E = true := Or.inr (by decide +kernel)'''
    else:
        hash_ok = '''/-- No exceptions: no hash. -/
def H : Mathri.IR.ExHash := ⟨1#32, 1⟩

theorem hashOK : E = [] ∨ cpHashOK H E = true := Or.inl rfl'''
    text = f'''/-
Generated by `tools/gen/hyp/gen_sinhf_cr.py` from `tools/cellpoly/generated/{kind}f.c`; do not edit.

`{fn}` (docs/sinhf.md, CellPoly{', with FMA' if fma else ''}): the binary32 `{kind}` with one polynomial, correctly rounded in
every rounding mode under `Mathri.TMD.{kind}f_cell` (`Mathri.Sinh.F32.CR.CellPoly.Spec`). The
coefficients come from tools/cellpoly, the table holds the binary64 values nearest to
`2^(j/64) - 1`; the kernel checks every word (`HCPOK`).
-/
import Mathri.Sinh.F32.CR.CellPoly.Nearest
import FloatLib.Tactic.Interval

namespace {mod}

open Mathri.Sinh Mathri.F64 Mathri.CellPoly

def W : HCPWords where
{words}{chr(10) + '  fma := true' if fma else ''}
  M := [
    {tab}]

/-- The exceptions: the word of `x` and that of the binary64 `z` whose rounding is returned. -/
def E : List (ℕ × ℕ) := [{chr(10) + "  " + ex if exc else ""}]

{hash_ok}

/-- The listed inputs and their negatives (but the exceptions), with the words of the kernel's
result in the six modes (`modeIx`). -/
{chr(10).join(evdefs)}

set_option maxRecDepth 100000 in
theorem coeffs : HCoeffs W {cs} where
  dec := by decide +kernel
  bnd := by norm_num

set_option maxRecDepth 100000 in
theorem tab : hcpTabOK W.M = true := by decide +kernel

theorem poly : HPolyOK {cs} := by
  constructor
  · intro r hr
    have e : hcpPolyD {cast} r =
        {monoD} := by
      simp only [hcpPolyD, Mathri.Real.ln2Lo]
      push_cast
      ring
    rw [e]
    have e2 : (1 / 2 ^ 50 - 1 / 2 ^ 60 : ℝ) * ((Mathri.Real.ln2Lo : ℚ) : ℝ) =
        {rat((F(1, 2 ** 50) - F(1, 2 ** 60)) * L, "ℝ")} := by
      simp only [Mathri.Real.ln2Lo]; push_cast; ring
    rw [e2]
    interval (depth := 14) (precision := 128)
  · intro r hr
    have e : hcpPolyR {cast} r - hcpT9 r =
        {monoP} := by
      simp only [hcpPolyR, hcpT9, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
        Mathri.Real.ln2Lo]
      push_cast
      ring
    rw [e]
    interval (depth := 14) (precision := 128)

set_option maxRecDepth 100000 in
theorem excOK : hcpExcOK {KINDS[kind]} E Mathri.TMD.{kind}fCellNear = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem evalOK : hcpEvalOK {KINDS[kind]} Mathri.TMD.{kind}fCellNear ({evcat}) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cover : hcpCover Mathri.TMD.{kind}fCellNear (({evcat}).map Prod.fst ++ E.map Prod.fst) =
    true := by
  decide +kernel

{(chr(10) * 2).join(evthms)}

theorem ok : HCPOK W {KINDS[kind]} {cs} E Mathri.TMD.{kind}fCellNear ({evcat}) where
  coeffs := coeffs
  poly := poly
  tab := tab
  excOK := excOK
  evalOK := evalOK
  cover := cover
  run := fun m => {run_all}

/-- `{fn}`. -/
def fn : Mathri.IR.Fn1 := hcpFn W {KINDS[kind]} E H "{fn}"

/-- **`{fn}` is correctly rounded in every rounding mode**, under `Mathri.TMD.{kind}f_cell`. -/
theorem spec (m : Mathri.IR.Mode) : {Name}Spec32RM m (fn.runM m) :=
  hcp{Name}Fn_spec ok Mathri.TMD.{kind}f_cell hashOK _ m

/-- `{fn}` in round-to-nearest, as the family promises (`Mathri.Sinh.{kind}f`). -/
def cr : Certified{Name}fCR where
  fn := fn
  theorem_ := "{mod}.cr"
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸ {kind}Spec32CR_of_RM (spec .nearest)
'''
    out = os.path.join(DIR, f'Gen{Name}{sfx}.lean')
    with open(out, 'w', encoding='utf-8', newline='\n') as f:
        f.write(as_module(text, private_imports=r'FloatLib\.Tactic\.Interval'))
    print(f'{out}: {len(ev)} evaluated inputs, {len(exc)} exceptions, '
          f'{len(hard)} hard inputs of the C')


def main() -> None:
    args = sys.argv[1:]
    fma = '--fma' in args
    args = [a for a in args if a != '--fma']
    for kind in args or ['sinh', 'cosh', 'tanh']:
        gen(kind, fma)


if __name__ == '__main__':
    main()
