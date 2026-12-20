#!/usr/bin/env python3
"""Write `Mathri/Atanpi/F32/CR/Gen.lean`: the instance of `mathri_atanpif_cr` (docs/atanpif.md),
correctly rounded in every rounding mode under `Mathri.TMD.atanpif_cell`
(`Mathri.Atanpi.F32.CR.Spec`); with `asinpif`, `AsinGen.lean`: that of `mathri_asinpif_cr`
(docs/asinpif.md) under `Mathri.TMD.asinpif_cell` (`Mathri.Atanpi.F32.CR.AsinSpec`); with
`acospif`, `AcosGen.lean`: that of `mathri_acospif_cr` (docs/acospif.md) under
`Mathri.TMD.acospif_cell` (`Mathri.Atanpi.F32.CR.AcosSpec`).

The kernel is that of `mathri_atanf_cr` (`Mathri.Atan.acpKerM` with the words of
`Mathri.Atan.F32.CR.CellPoly.Gen.W`, read here from that module) times `RN(1/π)`, on `|x|`, with the
sign of `x` put back (`Mathri.Atanpi.atpKerM`). This script reads the inputs that the axiom lists,
with their cells, from `Mathri/Atanpi/F32/CR/TMD.lean`, and runs the kernel on each in the six
modes in exact rational arithmetic. Every listed input becomes a hard input with the words of the
kernel's results (in the order of `Mathri.CellPoly.modeIx`), which the kernel checks by evaluation;
an input whose result, for one sign, does not round as its cell in some mode (`cpInCellMS`)
becomes an exception for that sign, with `z` the centre of its cell. `±1`, where
`atanpi(±1) = ±1/4`, are exceptions with `z = ±1/4`.

For `asinpif` the kernel is that of `mathri_asinf_cr` without FMA (`Mathri.Atan.asinKerCP` with the
words of `Mathri.Atan.F32.CR.CellPoly.AsinGen.W`) times `RN(1/π)` from `2^-12` on, and
`a·(RN(1/π) + a²·RN(1/(6π)))` below (`Mathri.Atanpi.aspAbsM`); `±1` give `±1/2` outside the
exceptions, which hold only listed inputs. For `acospif` the kernel is that of `mathri_acosf_cr`
without FMA (`Mathri.Atan.acosKerCPM` with `Mathri.Atan.F32.CR.CellPoly.AcosGen.W` and `Tn`) times
`RN(1/π)` on the signed `x` (`Mathri.Atanpi.aqpKerM`); `acospi` is not odd, so the listed inputs,
the hard inputs and the exceptions are signed words, and an exception's binary64 is positive.

The data go to `Mathri/Atanpi/F32/CR/Data.lean`, the evaluations to one module per mode,
`Mathri/Atanpi/F32/CR/Run/<Mode>.lean`, so that the kernel evaluates them in parallel (for
`asinpif`: `AsinData.lean`, `AsinRun/<Mode>.lean`; `acospif` likewise). Nothing computed here is trusted.

    python3 tools/gen_atanpif_cr.py [atanpif|asinpif|acospif]           # writes Gen.lean, Data.lean and Run/
    python3 tools/gen_atanpif_cr.py [atanpif|asinpif|acospif] --check   # prints the counts only
"""
import os
import re
import struct
import sys
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from exhash import find as exhash  # noqa: E402
from leanmod import as_module  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ATANF = os.path.join(ROOT, 'Mathri', 'Atan', 'F32', 'CR', 'CellPoly', 'Gen.lean')
ASINF = os.path.join(ROOT, 'Mathri', 'Atan', 'F32', 'CR', 'CellPoly', 'AsinGen.lean')
ACOSF = os.path.join(ROOT, 'Mathri', 'Atan', 'F32', 'CR', 'CellPoly', 'AcosGen.lean')
DIR = os.path.join(ROOT, 'Mathri', 'Atanpi', 'F32', 'CR')

# `Mathri.Atanpi.wAtpInvPi`: RN(1/π); `Mathri.Atanpi.wAspC3`: RN(1/(6π)).
W_IP = 0x3fd45f306dc9c883
W_C3 = 0x3fab2995e7b7b604
# `Mathri.CellPoly.modeIx`
MODES = ['nearest', 'nearestAway', 'down', 'up', 'towardZero', 'away']
PKG = 'Mathri.Atanpi.F32.CR'


def word(d: float) -> int:
    return struct.unpack('<Q', struct.pack('<d', d))[0]


def dbl(w: int) -> float:
    return struct.unpack('<d', struct.pack('<Q', w))[0]


def f32(w: int) -> float:
    return struct.unpack('<f', struct.pack('<I', w))[0]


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


def rnd_sqrt(q: F, mode: str) -> F:
    """`√q` rounded to binary64 in `mode`, `q > 0` (normal results only)."""
    assert q > 0
    e = (q.numerator.bit_length() - q.denominator.bit_length()) // 2 + 1
    while F(2) ** (2 * e) > q:
        e -= 1
    # 2^e ≤ √q < 2^(e+1)
    ulp = F(2) ** (e - 52)
    t = q / ulp ** 2
    lo = isqrt_floor(t)
    if F(lo) ** 2 == t:
        n = lo
    elif mode == 'nearest' or mode == 'nearestAway':
        assert F(2 * lo + 1, 2) ** 2 != t
        n = lo + (F(2 * lo + 1, 2) ** 2 < t)
    elif mode in ('towardZero', 'down'):
        n = lo
    else:
        n = lo + 1
    return n * ulp


def isqrt_floor(t: F) -> int:
    """`⌊√t⌋` for a positive rational `t`."""
    from math import isqrt
    n = isqrt(t.numerator // t.denominator)
    while F(n + 1) ** 2 <= t:
        n += 1
    while F(n) ** 2 > t:
        n -= 1
    return n


def atanf_words(poly=ATANF):
    with open(poly, encoding='utf-8') as f:
        p = f.read()
    cs = [int(re.search(name + r' := 0x([0-9a-f]+)', p).group(1), 16) for name in ('wC2', 'wC4', 'wC6')]
    Tn = None
    if 'def Tn' in p:
        body = p[p.index('def Tn'):]
        body = body[body.index('['):body.index(']')]
        Tn = [F(dbl(int(t, 16))) for t in re.findall(r'(0x[0-9a-f]+)#64', body)]
        assert len(Tn) >= 194
    with open(ATANF, encoding='utf-8') as f:
        s = f.read()

    def table(name):
        body = s[s.index(f'  {name} := ['):]
        body = body[:body.index(']')]
        return [int(t, 16) if t.startswith('0x') else int(t)
                for t in re.findall(r'(0x[0-9a-f]+|\d+)#64', body)]
    C, T = table('C'), table('T')
    assert len(C) == 256 and len(T) == 256
    return [F(dbl(c)) for c in cs], [F(dbl(c)) for c in C], [F(dbl(t)) for t in T], Tn


def idx(ax: int) -> int:
    """`Mathri.Atan.acpIdx`."""
    if ax < 0x3c800000:
        return 0
    if ax < 0x42800000:
        return (ax >> 19) - 1935
    return 193


def poly_tail(W, i: int, h: F, mode: str, Tn=None) -> F:
    """`T[i] + (h + h·P(h))` (`Mathri.Atan.acpPolyM`); with `Tn`, `Tn[i] - (h + h·P(h))`."""
    (c2, c4, c6), C, T = W[:3]
    r2 = rnd(h * h, mode)
    q = rnd(r2 * rnd(c2 + rnd(r2 * rnd(c4 + rnd(r2 * c6, mode), mode), mode), mode), mode)
    v = rnd(h + rnd(h * q, mode), mode)
    return rnd(T[i] + v, mode) if Tn is None else rnd(Tn[i] - v, mode)


def kernel(W, ax: int, mode: str) -> F:
    """`Mathri.Atanpi.atpAbsM`: `Mathri.Atan.acpKerM` times `RN(1/π)` in `mode` on the word `ax`."""
    (c2, c4, c6), C, T = W[:3]
    a = F(f32(ax))
    i = idx(ax)
    c = C[i]
    if ax < 0x42800000:
        h = rnd(rnd(a - c, mode) / rnd(1 + rnd(a * c, mode), mode), mode)
    else:
        h = rnd(F(-1) / a, mode)
    return rnd(poly_tail(W, i, h, mode) * F(dbl(W_IP)), mode)


def arc_idx(k: int) -> int:
    """`Mathri.Atan.arcIdx`."""
    if k < 16272:
        return 0
    if k < 16464:
        return k - 16271
    return 193


def arc_tail(W, t: F, mode: str, Tn=None) -> F:
    """`Mathri.Atan.arcKerM` on `t`."""
    (c2, c4, c6), C, T = W[:3]
    k = to_word(t) >> 48
    i = arc_idx(k)
    c = C[i]
    if k < 16464:
        h = rnd(rnd(t - c, mode) / rnd(1 + rnd(t * c, mode), mode), mode)
    else:
        h = rnd(F(-1) / t, mode)
    return poly_tail(W, i, h, mode, Tn)


def acos_kernel(W, ux: int, mode: str) -> F:
    """`Mathri.Atanpi.aqpKerM` in `mode` on the word `ux` of `x`, `0 < |x| < 1`."""
    a = F(f32(ux & 0x7fffffff))
    s = rnd_sqrt(rnd(1 - rnd(a * a, mode), mode), mode)
    t = rnd(s / a, mode)
    y = arc_tail(W, t, mode, W[3] if ux >> 31 else None)
    return rnd(y * F(dbl(W_IP)), mode)


def asin_kernel(W, ax: int, mode: str) -> F:
    """`Mathri.Atanpi.aspAbsM` in `mode` on the word `ax`, `0 < ax < 0x3f800000`."""
    (c2, c4, c6), C, T = W[:3]
    a = F(f32(ax))
    ip = F(dbl(W_IP))
    if ax < 0x39800000:
        return rnd(a * rnd(ip + rnd(rnd(a * a, mode) * F(dbl(W_C3)), mode), mode), mode)
    s = rnd_sqrt(rnd(1 - rnd(a * a, mode), mode), mode)
    t = rnd(a / s, mode)
    k = to_word(t) >> 48
    i = arc_idx(k)
    c = C[i]
    if k < 16464:
        h = rnd(rnd(t - c, mode) / rnd(1 + rnd(t * c, mode), mode), mode)
    else:
        h = rnd(F(-1) / t, mode)
    return rnd(poly_tail(W, i, h, mode) * ip, mode)


def g25(n: int) -> F:
    if n < 2 ** 24:
        return n * F(1, 2 ** 150)
    return (2 ** 24 + n % 2 ** 24) * F(2) ** (n // 2 ** 24 - 151)


def toward_zero_mag(mode: str, neg: bool) -> bool:
    return mode == 'towardZero' or (mode == 'down' and not neg) or (mode == 'up' and neg)


def away_mag(mode: str, neg: bool) -> bool:
    return mode == 'away' or (mode == 'up' and not neg) or (mode == 'down' and neg)


def in_cell_ms(mode: str, n: int, neg: bool, q: F) -> bool:
    """`Mathri.Log2.cpInCellMS`."""
    a, b = g25(n), g25(n + 1)
    return (q != 0 and (q < 0) == neg
            and (a < abs(q) or (a == abs(q) and toward_zero_mag(mode, neg)))
            and (abs(q) < b or (abs(q) == b and away_mag(mode, neg)))
            and abs(q) <= 16777215 * F(2) ** 104)


def near_list(cfg) -> list[tuple[int, int]]:
    with open(os.path.join(DIR, cfg['tmd'] + '.lean'), encoding='utf-8') as f:
        s = f.read()
    body = s[s.index(f'\n-- BEGIN {cfg["func"]}CellNear'):s.index(f'\n-- END {cfg["func"]}CellNear')]
    return [(int(a, 16), int(b)) for a, b in re.findall(r'\((0x[0-9a-f]+), (\d+)\)', body)]


def analyse(W, near, cfg):
    hard, exc = [], []
    for w, n in near:
        ys = [cfg['kernel'](W, w, m) for m in MODES]
        if not cfg['odd']:
            if not all(in_cell_ms(m, n, False, y) for m, y in zip(MODES, ys)):
                exc.append((w, float((g25(n) + g25(n + 1)) / 2)))
            hard.append((w, [to_word(y) for y in ys]))
            continue
        mid = (g25(n) + g25(n + 1)) / 2
        if not all(in_cell_ms(m, n, False, y) for m, y in zip(MODES, ys)):
            exc.append((w, float(mid)))
        if not all(in_cell_ms(m, n, True, -y) for m, y in zip(MODES, ys)):
            exc.append((w | 0x80000000, -float(mid)))
        hard.append((w, [to_word(y) for y in ys]))
    for w, z in (exc if cfg['odd'] else []):
        assert F(z) == (g25(dict(near)[w & 0x7fffffff]) + g25(dict(near)[w & 0x7fffffff] + 1)) / 2 * (
            -1 if w >> 31 else 1)
    exc += cfg['exact']
    return hard, exc


CFG = {
    'atanpif': dict(func='atanpif', kernel=kernel, poly=ATANF, tmd='TMD', odd=True,
                    exact=[(0x3f800000, 0.25), (0xbf800000, -0.25)]),
    'asinpif': dict(func='asinpif', kernel=asin_kernel, poly=ASINF, tmd='AsinTMD', odd=True,
                    exact=[]),
    'acospif': dict(func='acospif', kernel=acos_kernel, poly=ACOSF, tmd='AcosTMD', odd=False,
                    exact=[]),
}


def main() -> None:
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    cfg = CFG[args[0] if args else 'atanpif']
    W = atanf_words(cfg['poly'])
    near = near_list(cfg)
    hard, exc = analyse(W, near, cfg)
    print(f'{len(near)} listed, {len(exc)} exceptions, {len(hard)} hard inputs')
    for w, z in exc:
        print(f'  exception 0x{w:08x} -> {z.hex()}')
    if '--check' in sys.argv[1:]:
        return
    {'atanpif': write, 'asinpif': write_asin, 'acospif': write_acos}[cfg['func']](W, near, hard, exc)


HEAD = """/-
Generated by `tools/gen_atanpif_cr.py`; do not edit.

{what}
-/
module

{imports}

@[expose] public section

namespace {mod}

"""

DATA = """/-- The exceptions: `±1` with `±1/4`, and the signed words of `Mathri.TMD.atanpifCellNear` whose
kernel result misses the cell in some mode, with the centre of the cell, signed. -/
def X : List (ℕ × ℕ) := [
  {ex}]

/-- The perfect hash of the exceptions' words (`tools/exhash.py`). -/
def H : Mathri.IR.ExHash := ⟨0x{hm:08x}#32, {hb}⟩

set_option maxRecDepth 100000 in
/-- The hard inputs: every word of `Mathri.TMD.atanpifCellNear`, with the kernel's results on it in
the six modes (`Mathri.CellPoly.modeIx`). -/
def hard : List (ℕ × List ℕ) := [
  {hard}]
"""

RUN = """open Mathri.Atanpi Mathri.Atan Mathri.F64 Mathri.CellPoly

set_option maxRecDepth 100000 in
theorem run : oddHardEval .{mode} (atpAbsM .{mode} Mathri.Atan.F32.CR.CellPoly.Gen.W) {pkg}.Data.hard = true := by
  float_decide [oddHardEval, modeIx, atpAbsM, acpKerM, acpRedM, acpPolyM, acpTab, acpIdx, extM, f64w,
    wACPOne, wACPM1, wAtpInvPi, Mathri.Atan.F32.CR.CellPoly.Gen.W, {pkg}.Data.hard]
"""

GEN = """open Mathri.Atanpi Mathri.CellPoly {pkg}.Data

theorem hashOK : cpHashOK H X = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem ok : ATPOK Mathri.Atan.F32.CR.CellPoly.Gen.W {consts} X Mathri.TMD.atanpifCellNear hard where
  inst := Mathri.Atan.F32.CR.CellPoly.Gen.inst
  poly := Mathri.Atan.F32.CR.CellPoly.Gen.poly
  excOK := by decide +kernel
  exactCover := by decide +kernel
  cover := by decide +kernel
  hardOK := by decide +kernel
  hardEval m := by
    cases m with
{runs}

/-- `mathri_atanpif_cr`. -/
def fn : Mathri.IR.Fn1 := atpFn Mathri.Atan.F32.CR.CellPoly.Gen.W X H "mathri_atanpif_cr"

/-- **`mathri_atanpif_cr` is correctly rounded in every rounding mode**, under
`Mathri.TMD.atanpif_cell`. -/
theorem spec (m : Mathri.IR.Mode) : AtanpiSpec32RM m (fn.runM m) :=
  atpFn_spec ok Mathri.TMD.atanpif_cell hashOK _ m

/-- `mathri_atanpif_cr` in round-to-nearest, as the family promises. -/
def cr : CertifiedAtanpifCR where
  fn := fn
  theorem_ := "{pkg}.Gen.cr"
  sound := atpFn_cr ok Mathri.TMD.atanpif_cell hashOK _
"""


def module(mod: str, what: str, imports: list[str], body: str) -> str:
    return HEAD.format(what=what, imports='\n'.join(imports), mod=f'{PKG}.{mod}') + body + f'\nend {PKG}.{mod}\n'


def write(W, near, hard, exc) -> None:
    with open(ATANF, encoding='utf-8') as f:
        consts = re.search(r'theorem inst : ACPInst W (.*) where', f.read()).group(1)
    hm, hb = exhash([w for w, _ in exc])
    zw = lambda z: word(z) if z != 0 else 0
    files = {
        'Data': module('Data', '`mathri_atanpif_cr` (docs/atanpif.md): its exceptions with their perfect hash, and its '
                       'hard inputs\nwith the kernel\'s results.', ['public import Mathri.IR.ExHash'],
                       DATA.format(ex=',\n  '.join(f'(0x{w:08x}, 0x{zw(z):016x})' for w, z in exc), hm=hm, hb=hb,
                                   hard=',\n  '.join(f'(0x{w:08x}, [' + ', '.join(f'0x{y:016x}' for y in ys) + '])'
                                                     for w, ys in hard))),
        **{f'Run/{m[0].upper() + m[1:]}': module(
            f'Run.{m[0].upper() + m[1:]}',
            f'At every hard input of `mathri_atanpif_cr`, the kernel in the mode `{m}` gives the listed '
            'binary64, by\nevaluation.',
            [f'public import {PKG}.Spec', f'public import {PKG}.Data',
             'public import Mathri.Atan.F32.CR.CellPoly.Gen'],
            RUN.format(mode=m, pkg=PKG)) for m in MODES},
        'Gen': module('Gen', '`mathri_atanpif_cr` (docs/atanpif.md): the binary32 `atanpi`, correctly rounded in every '
                      'rounding mode\nunder `Mathri.TMD.atanpif_cell` (`Mathri.Atanpi.atpFn_spec`): the kernel of '
                      f'`mathri_atanf_cr` times `RN(1/π)`.\nOf the {len(near)} listed inputs, '
                      f'{len(exc) - 2} signed words are exceptions besides `±1`; the rest are evaluated.',
                      [f'public import {PKG}.Spec', f'public import {PKG}.Data',
                       *[f'import {PKG}.Run.{m[0].upper() + m[1:]}' for m in MODES],
                       'public import Mathri.Atan.F32.CR.CellPoly.Gen'],
                      GEN.format(pkg=PKG, consts=consts,
                                 runs='\n'.join(f'    | {m} => exact {PKG}.Run.{m[0].upper() + m[1:]}.run' for m in MODES))),
    }
    for nm, txt in files.items():
        path = os.path.join(ROOT, 'Mathri', 'Atanpi', 'F32', 'CR', nm + '.lean')
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, 'w', encoding='utf-8', newline='\n') as f:
            f.write(txt)
    print(f'hash ⟨0x{hm:08x}, {hb}⟩; wrote {len(files)} modules')


ASIN_DATA = """/-- The exceptions: the signed words of `Mathri.TMD.asinpifCellNear` whose kernel result misses the
cell in some mode, with the centre of the cell, signed. -/
def X : List (ℕ × ℕ) := [
  {ex}]

/-- The perfect hash of the exceptions' words (`tools/exhash.py`). -/
def H : Mathri.IR.ExHash := ⟨0x{hm:08x}#32, {hb}⟩

set_option maxRecDepth 100000 in
/-- The hard inputs: every word of `Mathri.TMD.asinpifCellNear`, with the kernel's results on it in
the six modes (`Mathri.CellPoly.modeIx`). -/
def hard : List (ℕ × List ℕ) := [
  {hard}]
"""

ASIN_RUN = """open Mathri.Atanpi Mathri.Atan Mathri.F64 Mathri.CellPoly

set_option maxRecDepth 100000 in
theorem run : oddHardEval .{mode} (aspAbsM .{mode} Mathri.Atan.F32.CR.CellPoly.AsinGen.W)
    {pkg}.AsinData.hard = true := by
  float_decide [oddHardEval, modeIx, aspAbsM, aspTinyM, asinKerCP, asinTM, arcKerM, arcVM, arcRedM,
    arcIdx, arcK, acpPolyM, acpTab, arcSM, extM, f64w, wACPOne, wACPM1, wAtpInvPi, wAspC3,
    Mathri.Atan.F32.CR.CellPoly.AsinGen.W, Mathri.Atan.F32.CR.CellPoly.Gen.W, {pkg}.AsinData.hard]
"""

ASIN_GEN = """open Mathri.Atanpi Mathri.CellPoly {pkg}.AsinData

theorem hashOK : cpHashOK H X = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem ok : ASPOK Mathri.Atan.F32.CR.CellPoly.AsinGen.W {consts} X Mathri.TMD.asinpifCellNear hard where
  inst := Mathri.Atan.F32.CR.CellPoly.AsinGen.inst
  poly := Mathri.Atan.F32.CR.CellPoly.AsinGen.poly
  excOK := by decide +kernel
  cover := by decide +kernel
  hardOK := by decide +kernel
  hardEval m := by
    cases m with
{runs}

/-- `mathri_asinpif_cr`. -/
def fn : Mathri.IR.Fn1 := aspFn Mathri.Atan.F32.CR.CellPoly.AsinGen.W X H "mathri_asinpif_cr"

/-- **`mathri_asinpif_cr` is correctly rounded in every rounding mode**, under
`Mathri.TMD.asinpif_cell`. -/
theorem spec (m : Mathri.IR.Mode) : AsinpiSpec32RM m (fn.runM m) :=
  aspFn_spec ok Mathri.TMD.asinpif_cell hashOK _ m

/-- `mathri_asinpif_cr` in round-to-nearest, as the family promises. -/
def cr : CertifiedAsinpifCR where
  fn := fn
  theorem_ := "{pkg}.AsinGen.cr"
  sound := aspFn_cr ok Mathri.TMD.asinpif_cell hashOK _
"""


def write_asin(W, near, hard, exc) -> None:
    with open(ASINF, encoding='utf-8') as f:
        consts = re.search(r'theorem inst : ACPInst W (.*) where', f.read()).group(1)
    hm, hb = exhash([w for w, _ in exc])
    zw = lambda z: word(z) if z != 0 else 0
    cap = lambda m: m[0].upper() + m[1:]
    files = {
        'AsinData': module('AsinData', '`mathri_asinpif_cr` (docs/asinpif.md): its exceptions with their perfect hash, and its '
                           'hard inputs\nwith the kernel\'s results.', ['public import Mathri.IR.ExHash'],
                           ASIN_DATA.format(ex=',\n  '.join(f'(0x{w:08x}, 0x{zw(z):016x})' for w, z in exc), hm=hm, hb=hb,
                                            hard=',\n  '.join(f'(0x{w:08x}, [' + ', '.join(f'0x{y:016x}' for y in ys) + '])'
                                                              for w, ys in hard))),
        **{f'AsinRun/{cap(m)}': module(
            f'AsinRun.{cap(m)}',
            f'At every hard input of `mathri_asinpif_cr`, the kernel in the mode `{m}` gives the listed '
            'binary64, by\nevaluation.',
            [f'public import {PKG}.AsinSpec', f'public import {PKG}.AsinData',
             'public import Mathri.Atan.F32.CR.CellPoly.AsinGen'],
            ASIN_RUN.format(mode=m, pkg=PKG)) for m in MODES},
        'AsinGen': module('AsinGen', '`mathri_asinpif_cr` (docs/asinpif.md): the binary32 `asinpi`, correctly rounded in '
                          'every rounding mode\nunder `Mathri.TMD.asinpif_cell` (`Mathri.Atanpi.aspFn_spec`): the kernel of '
                          '`mathri_asinf_cr` without FMA times\n`RN(1/π)`, two terms of the series below `2^-12`. '
                          f'Of the {len(near)} listed inputs, {len(exc)} signed words are\nexceptions; the rest are '
                          'evaluated.',
                          [f'public import {PKG}.AsinSpec', f'public import {PKG}.AsinData',
                           *[f'import {PKG}.AsinRun.{cap(m)}' for m in MODES],
                           'public import Mathri.Atan.F32.CR.CellPoly.AsinGen'],
                          ASIN_GEN.format(pkg=PKG, consts=consts,
                                          runs='\n'.join(f'    | {m} => exact {PKG}.AsinRun.{cap(m)}.run' for m in MODES))),
    }
    for nm, txt in files.items():
        path = os.path.join(DIR, nm + '.lean')
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, 'w', encoding='utf-8', newline='\n') as f:
            f.write(txt)
    print(f'hash ⟨0x{hm:08x}, {hb}⟩; wrote {len(files)} modules')


ACOS_DATA = ASIN_DATA.replace('asinpif', 'acospif').replace(
    'the signed words of `Mathri.TMD.acospifCellNear` whose kernel result misses the\ncell in some mode, with the centre of the cell, signed.',
    'the words of `Mathri.TMD.acospifCellNear` whose kernel result misses the cell in\nsome mode, with the centre of the cell.')

ACOS_RUN = """open Mathri.Atanpi Mathri.Atan Mathri.F64 Mathri.CellPoly

set_option maxRecDepth 100000 in
theorem run : oddHardEval .{mode} (aqpKerM .{mode} Mathri.Atan.F32.CR.CellPoly.AcosGen.W
    Mathri.Atan.F32.CR.CellPoly.AcosGen.Tn) {pkg}.AcosData.hard = true := by
  float_decide [oddHardEval, modeIx, aqpKerM, acosKerCPM, acosTM, arcKerM, arcVM, arcRedM,
    arcIdx, arcK, acpPolyM, acpTab, arcSM, extM, f64w, wACPOne, wACPM1, wAtpInvPi,
    Mathri.Atan.F32.CR.CellPoly.AcosGen.W, Mathri.Atan.F32.CR.CellPoly.AcosGen.Tn,
    Mathri.Atan.F32.CR.CellPoly.Gen.W, {pkg}.AcosData.hard]
"""

ACOS_GEN = """open Mathri.Atanpi Mathri.CellPoly {pkg}.AcosData

theorem hashOK : cpHashOK H X = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem ok : AQPOK Mathri.Atan.F32.CR.CellPoly.AcosGen.W {consts}
    Mathri.Atan.F32.CR.CellPoly.AcosGen.Tn Mathri.Atan.F32.CR.CellPoly.AcosGen.E
    Mathri.TMD.acosfCellNear X Mathri.TMD.acospifCellNear hard where
  acos := Mathri.Atan.F32.CR.CellPoly.AcosGen.ok
  excOK := by decide +kernel
  cover := by decide +kernel
  hardOK := by decide +kernel
  hardEval m := by
    cases m with
{runs}

/-- `mathri_acospif_cr`. -/
def fn : Mathri.IR.Fn1 :=
  aqpFn Mathri.Atan.F32.CR.CellPoly.AcosGen.W Mathri.Atan.F32.CR.CellPoly.AcosGen.Tn X H
    "mathri_acospif_cr"

/-- **`mathri_acospif_cr` is correctly rounded in every rounding mode**, under
`Mathri.TMD.acospif_cell`. -/
theorem spec (m : Mathri.IR.Mode) : AcospiSpec32RM m (fn.runM m) :=
  aqpFn_spec ok Mathri.TMD.acospif_cell hashOK _ m

/-- `mathri_acospif_cr` in round-to-nearest, as the family promises. -/
def cr : CertifiedAcospifCR where
  fn := fn
  theorem_ := "{pkg}.AcosGen.cr"
  sound := aqpFn_cr ok Mathri.TMD.acospif_cell hashOK _
"""


def write_acos(W, near, hard, exc) -> None:
    with open(ACOSF, encoding='utf-8') as f:
        consts = re.search(r'theorem ok : ACOK W (.*) Tn E', f.read()).group(1)
    hm, hb = exhash([w for w, _ in exc])
    zw = lambda z: word(z) if z != 0 else 0
    cap = lambda m: m[0].upper() + m[1:]
    files = {
        'AcosData': module('AcosData', '`mathri_acospif_cr` (docs/acospif.md): its exceptions with their perfect hash, and its '
                           'hard inputs\nwith the kernel\'s results.', ['public import Mathri.IR.ExHash'],
                           ACOS_DATA.format(ex=',\n  '.join(f'(0x{w:08x}, 0x{zw(z):016x})' for w, z in exc), hm=hm, hb=hb,
                                            hard=',\n  '.join(f'(0x{w:08x}, [' + ', '.join(f'0x{y:016x}' for y in ys) + '])'
                                                              for w, ys in hard))),
        **{f'AcosRun/{cap(m)}': module(
            f'AcosRun.{cap(m)}',
            f'At every hard input of `mathri_acospif_cr`, the kernel in the mode `{m}` gives the listed '
            'binary64, by\nevaluation.',
            [f'public import {PKG}.AcosSpec', f'public import {PKG}.AcosData',
             'public import Mathri.Atan.F32.CR.CellPoly.AcosGen'],
            ACOS_RUN.format(mode=m, pkg=PKG)) for m in MODES},
        'AcosGen': module('AcosGen', '`mathri_acospif_cr` (docs/acospif.md): the binary32 `acospi`, correctly rounded in '
                          'every rounding mode\nunder `Mathri.TMD.acospif_cell` (`Mathri.Atanpi.aqpFn_spec`): the kernel of '
                          '`mathri_acosf_cr` without FMA times\n`RN(1/π)`. '
                          f'Of the {len(near)} listed inputs, {len(exc)} are exceptions; the rest are evaluated.',
                          [f'public import {PKG}.AcosSpec', f'public import {PKG}.AcosData',
                           *[f'import {PKG}.AcosRun.{cap(m)}' for m in MODES],
                           'public import Mathri.Atan.F32.CR.CellPoly.AcosGen'],
                          ACOS_GEN.format(pkg=PKG, consts=consts,
                                          runs='\n'.join(f'    | {m} => exact {PKG}.AcosRun.{cap(m)}.run' for m in MODES))),
    }
    for nm, txt in files.items():
        path = os.path.join(DIR, nm + '.lean')
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, 'w', encoding='utf-8', newline='\n') as f:
            f.write(txt)
    print(f'hash ⟨0x{hm:08x}, {hb}⟩; wrote {len(files)} modules')


if __name__ == '__main__':
    main()
