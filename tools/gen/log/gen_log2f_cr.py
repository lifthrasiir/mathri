#!/usr/bin/env python3
"""Write `Mathri/Log2/F32/CR/CellPoly/Gen.lean`: the instance of `mathri_log2f_cr` with one
polynomial (docs/cellpoly.md, docs/log2f.md), correctly rounded in every rounding mode under
`Mathri.TMD.log2f_cell` (`Mathri.Log2.F32.CR.CellPoly.Spec`), from the C that tools/cellpoly writes.
`tools/gen/log/gen_logf_cr.py` writes that of `mathri_logf_cr` with the same functions.

It reads from `tools/cellpoly/generated/log2f.c`:

* the tables `R`, `Lh`, `Ll` of the reduction (those of `Mathri.Log2.F32.Inst`) and the
  coefficients `c1 … c6` of `P(w) = w·(c1 + w·(c2 + …))`;
* the exceptions (`EX`, `EZ`), if any: words whose result is `rnd(z)`, `z` in the cell of `log x`;

and from the axiom's module the list of inputs near the grid. For each it computes the reduction
`(k, j)` the program takes (`red`), and runs the rational check of `Mathri.Log2.lcpNearOK1`; the
inputs that fail it are evaluated in each mode instead (`hard`, `Mathri.Log2.lcpHardEval`).

Nothing read here is trusted: the kernel checks every word (`LCPOK`). The polynomial's accuracy
(`CPPolyOK`) is proved by `interval` on `(P(w) - T(w)/ln2Lo)/w`, `T` the Taylor polynomial of
degree 9 of `log (1 + w)`, expanded into monomials, whose rational coefficients this script computes.

    python tools/gen/log/gen_log2f_cr.py [C]    # writes Mathri/Log2/F32/CR/CellPoly/Gen.lean
"""
import os
import re
import struct
import sys
from fractions import Fraction as F
import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
from exhash import find as exhash
from leanmod import as_module

ROOT = os.path.abspath(os.path.join(__file__, '../../../..'))

# `Mathri.Real.ln2Lo`.
LN2LO = F(235865763225513294137944142764154484399, 2 ** 128)
# The word of `LN2 = RN(log 2)` (`Mathri.Log2.wLn2`).
WLN2 = 0x3fe62e42fefa39ef
WADD = 2 ** 62 - 0x3fe66aaaaaaaaaab
WOFF = 0x3fe66aaaaaaaaaab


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


def array(c: str, name: str) -> list[str]:
    m = re.search(r'\b' + name + r'\[\d+\]\s*=\s*\{([^}]*)\}', c)
    assert m, name
    return [t for t in re.split(r'[\s,]+', m.group(1)) if t]


def parse(c: str, fn: str):
    tab = {t: [int(v, 16) for v in array(c, f'mathri_cellpoly_{fn}_{t}')] for t in ('R', 'LH', 'LL')}
    for t in tab.values():
        assert len(t) == 128
    # q = r * c6; q = r * (c5 + q); …; q = r * (c1 + q)
    coeffs = re.findall(r'q = r \* \(?([-0-9a-fx.p+]+)', c)
    C = [float.fromhex(t) for t in reversed(coeffs)]
    assert len(C) == 6, C
    exc = []
    if f'mathri_cellpoly_{fn}_EX' in c:
        EX = [int(t, 16) for t in array(c, f'mathri_cellpoly_{fn}_EX')]
        EZ = [float.fromhex(t) for t in array(c, f'mathri_cellpoly_{fn}_EZ')]
        assert len(EX) == len(EZ)
        exc = list(zip(EX, EZ))
    return tab, C, exc


def near_list(name: str) -> list[tuple[int, int]]:
    for d, _, fs in os.walk(os.path.join(ROOT, 'Mathri')):
        if 'TMD.lean' in fs:
            t = open(os.path.join(d, 'TMD.lean'), encoding='utf-8').read()
            m = re.search(rf'-- BEGIN {name}\n(.*?)-- END {name}', t, re.S)
            if m:
                return [(int(a, 0), int(b)) for a, b in
                        re.findall(r'\(\s*(0x[0-9a-fA-F]+)\s*,\s*(\d+)\s*\)', m.group(1))]
    raise SystemExit(f'no list {name}')


def g25(n: int) -> F:
    if n < 2 ** 24:
        return F(n, 2 ** 150)
    e = n // 2 ** 24 - 151
    return (2 ** 24 + n % 2 ** 24) * (F(2) ** e)


def word_abs(a: int) -> F:
    """`Mathri.Log2.wordAbsQ`."""
    return (2 ** 52 + a % 2 ** 52) * F(2) ** (a // 2 ** 52 - 1075)


def zlo(i: int) -> F:
    return word_abs(WOFF + i * 2 ** 45)


def reduction(w: int) -> tuple[int, int]:
    """The program's `(k, j)` for the binary32 word `w`."""
    ix = word(f32(w))
    u = (ix + WADD) % 2 ** 64
    return (u >> 52) - 1024, (u >> 45) & 127


def near_ok(tab, cq, s, w: int, n: int, k: int, j: int) -> bool:
    """`Mathri.Log2.lcpNearOK1`, in exact arithmetic."""
    x = F(f32(w))
    z = x / F(2) ** k
    if not (j < 128 and zlo(j) <= z < zlo(j + 1)):
        return False
    R, Lh, Ll = (F(dbl(tab[t][j])) for t in ('R', 'LH', 'LL'))
    wr = z * R - 1
    p = F(0)
    for c in reversed(cq):
        p = wr * (c + p)
    Q = k + Lh + Ll + p
    e = (abs(Q) + F(9, 2) * abs(wr) + F(1, 2 ** 43)) / 2 ** 52
    if s is None:
        V, E = Q, e
    else:
        V, E = s * Q, s * e + s * (abs(Q) + e) / 2 ** 52 + F(1, 2 ** 1000)
    return (E < abs(V) and (V < 0) == (x < 1) and g25(n) < abs(V) - E
            and abs(V) + E < g25(n + 1) and abs(V) + E <= 16777215 * F(2) ** 104)


def instance(fn: str, src: str | None = None):
    """What both instances share: the words, lists and checks, as Lean text pieces."""
    src = src or os.path.join(ROOT, 'tools', 'cellpoly', 'generated', f'{fn}.c')
    with open(src, encoding='utf-8') as f:
        tab, C, exc = parse(f.read(), fn)
    near = near_list(f'{fn}CellNear')
    s = None if fn == 'log2f' else F(dbl(WLN2))
    cq = [F(c) for c in C]
    red, hard = [], []
    excw = {w for w, _ in exc}
    for w, n in near:
        k, j = reduction(w)
        red.append((w, k, j))
        if w not in excw and not near_ok(tab, cq, s, w, n, k, j):
            hard.append(w)
    cs = '⟨' + ', '.join(rat(q) for q in cq) + '⟩'
    # (P(w) - T(w)/L)/w with T(w) = Σ_{i=1..9} (-1)^(i+1) w^i/i, as monomials of degree 0 … 8
    d = [(cq[i] if i < 6 else 0) - F((-1) ** i, (i + 1)) / LN2LO for i in range(9)]
    mono = ' + '.join(f'{rat(di, "ℝ")} * w ^ {i}' for i, di in enumerate(d))
    tabs = '\n'.join(
        f'  {t} := [\n    ' + ',\n    '.join(', '.join(f'0x{v:016x}#64' for v in vs[i:i + 4])
                                         for i in range(0, 128, 4)) + ']'
        for t, vs in (('R', tab['R']), ('Lh', tab['LH']), ('Ll', tab['LL'])))
    words = '⟨' + ', '.join(f'0x{word(c):016x}' for c in C) + ', false⟩'
    ex = ',\n  '.join(f'(0x{w:08x}, 0x{word(z):016x})' for w, z in exc)
    if exc:
        hm, hb = exhash([w for w, _ in exc])
        hashok = 'Or.inr (by decide +kernel)'
    else:
        hm, hb = 1, 1
        hashok = 'Or.inl rfl'
    rd = ',\n  '.join(f'(0x{w:08x}, ({k}, {j}))' for w, k, j in red)
    nmap = dict(near)

    def mid(w: int) -> int:
        """The word of the binary64 in the middle of the cell of `w`, with the sign of `log x`."""
        n = nmap[w]
        z = (g25(n) + g25(n + 1)) / 2
        d = float(z)
        assert F(d) == z
        return word(-d if f32(w) < 1 else d)
    hd = ',\n  '.join(f'(0x{w:08x}, 0x{mid(w):016x})' for w in hard)
    return dict(tabs=tabs, words=words, cs=cs, mono=mono, ex=ex, hm=hm, hb=hb, hashok=hashok,
                rd=rd, hd=hd, nhard=len(hard), nnear=len(near), nexc=len(exc))


def text(fn: str, p: dict) -> str:
    log2 = fn == 'log2f'
    near = f'Mathri.TMD.{fn}CellNear'
    ker = 'lcpKerM m W C' if log2 else 'lcpKerEM m W C'
    s = 'none' if log2 else 'lnS'
    func = 'log2' if log2 else 'log'
    ns = 'Mathri.Log2.F32.CR.CellPoly.Gen' if log2 else 'Mathri.Log.F32.CR.CellPoly.Gen'
    spec = 'Mathri.Log2.F32.CR.CellPoly.Spec' if log2 else 'Mathri.Log.F32.CR.CellPoly.Spec'
    ok = 'LCPOK' if log2 else 'LCPOKE'
    fnc = 'lcpFn' if log2 else 'lcpFnE'
    specfn = 'lcpFn_spec' if log2 else 'lcpFnE_spec'
    rm = 'Log2Spec32RM' if log2 else 'LogSpec32RM'
    of_rm = 'log2Spec32CR_of_RM' if log2 else 'logSpec32CR_of_RM'
    cert = 'CertifiedLog2fCR' if log2 else 'CertifiedLogfCR'
    if p['hd']:
        hard_def = f'''/-- The inputs near the grid that the rational check leaves, evaluated in each mode, with a
binary64 inside the cell of the result: the kernel's result must round as it does. -/
def hard : List (ℕ × ℕ) := [
  {p['hd']}]'''
        hard_eval = f'''set_option maxRecDepth 100000 in
theorem hardEval (m : Mathri.IR.Mode) : lcpHardEval m ({ker}) hard = true := by
  cases m <;> decide +kernel'''
    else:
        hard_def = '/-- No input near the grid is left by the rational check. -/\ndef hard : List (ℕ × ℕ) := []'
        hard_eval = f'''theorem hardEval (m : Mathri.IR.Mode) : lcpHardEval m ({ker}) hard = true :=
  rfl'''
    return f'''/-
Generated by `tools/gen/log/gen_{fn}_cr.py` from `tools/cellpoly/generated/{fn}.c`; do not edit.

`mathri_{fn}_cr` (docs/cellpoly.md, docs/{fn}.md): the binary32 `{func}` with one polynomial, correctly
rounded in every rounding mode under `Mathri.TMD.{fn}_cell` (`{spec}`). The
coefficients come from tools/cellpoly, the tables are those of `Mathri.Log2.F32.Inst`; the kernel
checks every word (`{ok}`). Of the {p['nnear']} inputs near the grid, {p['nhard']} are evaluated in each
mode, {p['nexc']} are exceptions, and the others pass the rational check.
-/
import {spec}
import FloatLib.Tactic.Interval

namespace {ns}

open {'' if log2 else 'Mathri.Log '}Mathri.Log2 Mathri.F64 Mathri.CellPoly

/-- The tables of the reduction. The coefficients of `L2Words` belong to the earlier program and
are not used here. -/
def W : L2Words where
  wC1 := 0
  wC2 := 0
  wC3 := 0
  wC4 := 0
  wC5 := 0
  wC6 := 0
  wC7 := 0
{p['tabs']}

/-- The words of the coefficients. -/
def C : CPWords := {p['words']}

/-- Their values. -/
def c : CPC := {p['cs']}

/-- The exceptions: the word of `x` and that of the binary64 `z` whose rounding is returned. -/
def E : List (ℕ × ℕ) := [
  {p['ex']}]

/-- The perfect hash of the exceptions' words (`tools/gen/common/exhash.py`). -/
def H : Mathri.IR.ExHash := ⟨0x{p['hm']:08x}#32, {p['hb']}⟩

set_option maxRecDepth 100000 in
theorem hashOK : E = [] ∨ cpHashOK H E = true := {p['hashok']}

/-- The reduction `(k, j)` of each input near the grid. -/
def red : List (ℕ × (ℤ × ℕ)) := [
  {p['rd']}]

{hard_def}

set_option maxRecDepth 100000 in
theorem inst : CPInst C c where
  dec := by decide +kernel
  bnd := by norm_num [c, abs_le]

theorem poly : CPPolyOK c := by
  intro w hw
  have e : lcpD c w = {p['mono']} := by
    simp only [lcpD, c, Mathri.Real.ln2Lo]
    push_cast
    ring
  rw [e]
  interval (depth := 10) (precision := 128)

set_option maxRecDepth 100000 in
theorem tab : l2TabOK W.R W.Lh W.Ll = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem nearOK : lcpNearOK W c ({s}) {near} red (hard.map Prod.fst ++ E.map Prod.fst) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem excOK : lcpExcOK E {near} = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hardCell : lcpExcOK hard {near} = true := by decide +kernel

{hard_eval}

theorem ok : {ok} W C c E {near} red hard :=
  ⟨tab, inst, poly, nearOK, excOK, hardCell, hardEval⟩

/-- `mathri_{fn}_cr`. -/
def fn : Mathri.IR.Fn1 := {fnc} W C E H "mathri_{fn}_cr"

/-- **`mathri_{fn}_cr` is correctly rounded in every rounding mode**, under
`Mathri.TMD.{fn}_cell`. -/
theorem spec (m : Mathri.IR.Mode) : {rm} m (fn.runM m) :=
  {specfn} ok hashOK Mathri.TMD.{fn}_cell _ m

/-- `mathri_{fn}_cr` in round-to-nearest, as the family promises. -/
def cr : {cert} where
  fn := fn
  theorem_ := "{ns}.cr"
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸ {of_rm} (spec .nearest)
'''


def main(fn: str = 'log2f') -> None:
    src = sys.argv[1] if len(sys.argv) > 1 else None
    p = instance(fn, src)
    fam = 'Log2' if fn == 'log2f' else 'Log'
    out = os.path.join(ROOT, 'Mathri', fam, 'F32', 'CR', 'CellPoly', 'Gen.lean')
    with open(out, 'w', encoding='utf-8', newline='\n') as f:
        f.write(as_module(text(fn, p),
                          private_imports=r'FloatLib\.Tactic\.Interval'))
    print(f'{out}: {p["nnear"]} near, {p["nhard"]} evaluated, {p["nexc"]} exceptions')


if __name__ == '__main__':
    main()
