#!/usr/bin/env python3
"""Write the instance modules of the CellPoly `sinpif` and `cospif` (docs/pif.md, "CellPoly"):
`Mathri/Pi/F32/CR/CellPoly/GenSin.lean` and `GenCos.lean`, correctly rounded in every rounding mode
under `Mathri.TMD.sinpif_cell` / `cospif_cell` (`Mathri.Pi.pcSinF_spec`, `pcCosF_spec`), from the C
that tools/cellpoly writes (`tools/cellpoly/generated/{sinpif,cospif}.c`).

It reads from the C:

* the coefficients `c0 … c7` of `P(S)`, `S = r²` (Horner's scheme in `S`, `y = r·P(r²)`);
* the exceptions (`EX`, `EZ`): words whose result is `rnd(z)`, `z` in the cell of `f(x)`;
* the hard inputs of its header, with the words of the program's signed binary64 in the six modes
  (in the order of `Mathri.CellPoly.modeIx`).

and the list of the axiom from `Mathri/Pi/F32/CR/CellPoly/TMD.lean`. The listed inputs whose rational
check (`pcNearOK1`, `Q(1 ± ε)` in the cell) fails are skipped there; both of their signs must be hard
inputs or exceptions (`pcSkipOK`). Hard inputs outside the list are dropped: the axiom's margin
covers them.

Nothing read here is trusted: the kernel checks every word (`PCOK`). The kernel's error relative
to `r·P(r²)` (`ε`, `rel_cert`) is proved by `interval` on `S ∈ [0, 1/4]`. Its error with the
polynomial's against `sin(πr)` (`2^-49`) goes through Taylor's polynomial of degree `2N + 1` of
`sin(πr)/r` with a binary `p` for `π` and binary coefficients (`Mathri.Pi.piSinT_t`): the residual
`R(S)` is then a polynomial with small binary coefficients, but they cancel over `2^17`, so its
bound `|R| ≤ B` (`B` the room left by `ε` and below `π·sinL(π²S)`) is two sums of squares,
`0 ≤ B ∓ R`, found by FloatLib's `scripts/coeff_cert.py` (it needs mpmath or python-flint).

    python tools/gen/trig/gen_sinpif_cr.py [sin|cos ...]   # writes GenSin.lean and/or GenCos.lean
"""
import os
import re
import struct
import subprocess
import sys
import tempfile
from fractions import Fraction as F
from math import floor
import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
from exhash import find as exhash
from leanmod import as_module

ROOT = os.path.abspath(os.path.join(__file__, '../../../..'))
DIR = os.path.join(ROOT, 'Mathri', 'Pi', 'F32', 'CR', 'CellPoly')
TMD = os.path.join(DIR, 'TMD.lean')

# π's stand-in (`Real.pi_gt_d20`), its distance bound, the lower bound `L0 - L1·S` of
# `π·sinL(π²S)` on `[0, 1/4]` (below its tangent at 0: the function is convex there)
PI50 = F(314159265358979323846264338327950288419716939937510, 10 ** 50)
PQ = F(round(PI50 * 2 ** 70), 2 ** 70)
PD = F(1, 2 ** 65)
TAU = F(1, 2 ** 110)
L0, L1 = F(31415, 10000), F(517, 100)


def up(q: F) -> F:
    """`q` rounded up to a multiple of `2^-80`."""
    return F(-((-q.numerator * 2 ** 80) // q.denominator), 2 ** 80)


# what the module uses only itself
PRIVATE = r'dec|coeffs|tC|tC_ok|pResid|rLo|rHi|lo_eq|hi_eq|lo_cert|hi_cert|rel_cert|res_cert|rhs_cert|pi_q|delta_q|rem_q'
PRIVATE_IMPORTS = r'FloatLib\.Tactic\.Interval|Mathri\.Pi\.F32\.CR\.CellPoly\.PiQ'

# ε of the rational check and of `PCKerOK.rel`, the Taylor terms of `PCKerOK.abs`
EPS = F(33, 2 ** 55)
NT = 10

FUNCS = {
    'sin': dict(name='sinpif', cos=False, lo=0x31000000, mod='GenSin', spec='pcSinF_spec',
                fn='pcSinFn', runM='pcSinFn_runM', rm='SinPiSpec32RM', cr='sinPiSpec32_of_RM',
                which='.sin', ax='sinpif_cell', near='sinpifCellNear'),
    'cos': dict(name='cospif', cos=True, lo=0x38800000, mod='GenCos', spec='pcCosF_spec',
                fn='pcCosFn', runM='pcCosFn_runM', rm='CosPiSpec32RM', cr='cosPiSpec32_of_RM',
                which='.cos', ax='cospif_cell', near='cospifCellNear'),
}


def word(d: float) -> int:
    return struct.unpack('<Q', struct.pack('<d', d))[0]


def f32(w: int) -> F:
    """The value of a finite binary32 word."""
    s, e, m = w >> 31, (w >> 23) & 0xff, w & 0x7fffff
    assert e != 0xff
    v = F(m, 2 ** 149) if e == 0 else F(m + 2 ** 23) * F(2) ** (e - 150)
    return -v if s else v


def g25(n: int) -> F:
    if n < 2 ** 24:
        return F(n, 2 ** 150)
    return F(2 ** 24 + n % 2 ** 24) * F(2) ** (n // 2 ** 24 - 151)


def rat(q: F, ty: str = 'ℚ') -> str:
    if q.denominator == 1:
        return f'({q.numerator} : {ty})'
    return f'({q.numerator} / {q.denominator} : {ty})'


def array(c: str, name: str) -> list[str]:
    m = re.search(r'\b' + name + r'\[\d+\]\s*=\s*\{([^}]*)\}', c)
    assert m, name
    return [t for t in re.split(r'[\s,]+', m.group(1)) if t]


def parse(c: str, name: str):
    # double q = c14; q = c12 + r2 * q; …; q = c0 + r2 * q
    top = re.search(r'double q = ([-0-9a-fx.p+]+);', c).group(1)
    rest = re.findall(r'q = ([-0-9a-fx.p+]+) \+ r2 \* q;', c)
    C = [float.fromhex(t) for t in reversed([top] + rest)]
    EX = [int(t, 16) for t in array(c, f'mathri_cellpoly_{name}_EX')]
    EZ = [float.fromhex(t) for t in array(c, f'mathri_cellpoly_{name}_EZ')]
    assert len(EX) == len(EZ)
    head = c[:c.index('*/')]
    hard = []
    if 'Hard inputs' in head:
        for line in head[head.index('Hard inputs'):].split('\n')[1:]:
            ws = [int(t, 16) for t in line.strip(' *').split()]
            if ws:
                assert len(ws) == 7, line
                hard.append((ws[0], ws[1:]))
    return C, list(zip(EX, EZ)), hard


def near_list(name: str) -> list[tuple[int, int]]:
    with open(TMD, encoding='utf-8') as f:
        t = f.read()
    m = re.search(rf'-- BEGIN {name}CellNear\n(.*?)-- END {name}CellNear', t, re.S)
    return [(int(a, 16), int(b)) for a, b in re.findall(r'\((0x[0-9a-f]+), (\d+)\)', m.group(1))]


def horner(S: F, cq: list[F]) -> F:
    acc = cq[-1]
    for c in reversed(cq[:-1]):
        acc = S * acc + c
    return acc


def near_ok(cos: bool, cq: list[F], w: int, n: int) -> bool:
    """`Mathri.Pi.pcNearOK1`."""
    a = f32(w)
    fr = a - floor(a)
    r = abs(F(1, 2) - fr) if cos else F(1, 2) - abs(F(1, 2) - fr)
    Q = r * horner(r * r, cq)
    return g25(n) < Q * (1 - EPS) and Q * (1 + EPS) < g25(n + 1)


def poly(cs: list[str], var: str = 'S') -> str:
    """`a0 + S * (a1 + S * (…))`."""
    s = cs[-1]
    for c in reversed(cs[:-1]):
        s = f'{c} + {var} * ({s})'
    return s


def gen(key: str) -> None:
    fd = FUNCS[key]
    name, cos = fd['name'], fd['cos']
    src = os.path.join(ROOT, 'tools', 'cellpoly', 'generated', f'{name}.c')
    with open(src, encoding='utf-8') as f:
        C, exc, hard = parse(f.read(), name)
    cq = [F(c) for c in C]
    near = near_list(name)
    nearw = {w for w, _ in near}
    hard = [(w, ys) for w, ys in hard if w % 2 ** 31 in nearw]
    HE = {w for w, _ in hard} | {w for w, _ in exc}
    skip = []
    for w, n in near:
        if not near_ok(cos, cq, w, n):
            assert w in HE and (w | 2 ** 31) in HE, f'{name}: {w:08x} fails the check, not covered'
            skip.append(w)
    for w, _ in exc:
        assert w % 2 ** 31 in nearw, f'{name}: exception {w:08x} not listed'
    cs = ' '.join(rat(q) for q in cq)
    cL = rat(cq[0])
    csL = '[' + ', '.join(rat(q) for q in cq[1:]) + ']'
    csR = '[' + ', '.join(f'({rat(q)} : ℝ)' for q in cq[1:]) + ']'
    c0R = f'({rat(cq[0])} : ℝ)'
    epsR = f'({rat(EPS)} : ℝ)'
    words = ', '.join(f'0x{word(c):016x}' for c in C[1:])
    ex = ',\n  '.join(f'(0x{w:08x}, 0x{word(z):016x})' for w, z in exc)
    hd = ',\n  '.join(f'(0x{w:08x}, [' + ', '.join(f'0x{y:016x}' for y in ys) + '])'
                      for w, ys in hard)
    hm, hb = exhash([w for w, _ in exc])
    # the binary stand-ins t_j of p^(2j+3)/(2j+3)!, and P(S) - p - pSinTT t NT S as monomials
    tq = [F(round(PQ ** (2 * j + 3) / fact(2 * j + 3) * 2 ** 110), 2 ** 110) for j in range(NT)]
    mono = [rat(cq[0] - PQ, 'ℝ')] + [
        rat((cq[k] if k < len(cq) else 0) - (-1) ** k * tq[k - 1], 'ℝ') for k in range(1, NT + 1)]
    resid = poly(mono)
    tL = '[' + ', '.join(rat(q, 'ℝ') for q in tq) + ']'
    dq = up(PD * (1 + sum(F((2 * j + 3) * 4 ** (2 * j + 2), fact(2 * j + 3)) * F(1, 4) ** (j + 1)
                          for j in range(NT))) + NT * TAU)
    rq = up(F(315, 100) ** (2 * NT + 3) * F(1, 4) ** (NT + 1) / fact(2 * NT + 3))
    pR = rat(PQ, 'ℝ')
    rows, certs = {}, {}
    B = [F(0)] * (NT + 1)
    B[0] += L0 / 2 ** 49 - dq - rq
    B[1] -= L1 / 2 ** 49
    for k, c in enumerate(cq):
        B[k] -= EPS * c
    Rq = [cq[0] - PQ] + [(cq[k] if k < len(cq) else 0) - (-1) ** k * tq[k - 1]
                         for k in range(1, NT + 1)]
    for side, sg in (('lo', -1), ('hi', 1)):
        row = [B[k] + sg * Rq[k] for k in range(NT + 1)]
        rows[side] = '[' + ', '.join(rat(q) for q in row) + ']'
        certs[side] = sos_cert(row)
    rLo, rHi, cLo, cHi = rows['lo'], rows['hi'], certs['lo'], certs['hi']
    rem = f'Real.pi ^ (2 * {NT} + 3) * (1 / 4) ^ ({NT} + 1) / ((2 * {NT} + 3).factorial : ℝ)'
    dec = '\n'.join(f'  have d{i} := of_decodes (w := 0x{word(c):016x}) (q := {rat(F(c))}) '
                    f'(by decide +kernel)' for i, c in enumerate(C))
    decs = ', '.join(f'd{i}.2' for i in range(1, len(C)))
    bullets = '\n'.join(f'  · exact ⟨d{i}.1, by rw [d{i}.2]; norm_num [abs_le]⟩'
                        for i in range(1, len(C)))
    c0w = f'0x{word(C[0]):016x}'
    pats = ' | '.join(['rfl'] * (len(C) - 1))
    unfold = ('pcHardEval, pcSigned, pcSg, pcSgC, pcSgS, pcPar, pcR, pcRC, pcRS, pcV, pcU, pcS, '
              'pcA, pcAbs, pcKer, pcHorner, modeIx, extM, add64M, sub64M, mul64M, f64w, wPCSH, '
              'wPCHalf, P, hard')
    unfold_s = ('pcExcSgn, pcSg, pcSgC, pcSgS, pcPar, pcU, pcV, pcS, pcA, pcAbs, extM, add64M, '
                'sub64M, f64w, wPCSH, wPCHalf, E')
    cosb = 'true' if cos else 'false'
    text = f'''/-
Generated by `tools/gen/trig/gen_sinpif_cr.py` from `tools/cellpoly/generated/{name}.c`; do not edit.

`mathri_{name}_cr` (docs/pif.md, "CellPoly"): the binary32 `{name[:-1]}` with one binary64
polynomial, correctly rounded in every rounding mode under `Mathri.TMD.{fd['ax']}`
(`Mathri.Pi.{fd['spec']}`). The coefficients come from tools/cellpoly; the kernel checks every
word (`PCOK`), the kernel's error by `interval` (`PCKerOK`).
-/
import Mathri.Pi.F32.CR.CellPoly.{'CosSpec' if cos else 'SinSpec'}
import Mathri.Pi.F32.CR.CellPoly.PiQ
import FloatLib.Tactic.Interval

namespace Mathri.Pi.F32.CR.CellPoly.{fd['mod']}

open Mathri.Pi Mathri.F64 Mathri.CellPoly Mathri.Kernel

set_option exponentiation.threshold 2000

/-- The polynomial: the words of `c0, c2, …, c{2 * (len(C) - 1)}`. -/
def P : PCPoly := ⟨0x{word(C[0]):016x}, [{words}]⟩

/-- The exceptions: the word of `x` and that of the binary64 `z` whose rounding is returned. -/
def E : List (ℕ × ℕ) := [
  {ex}]

/-- The perfect hash of the exceptions' words (`tools/gen/common/exhash.py`). -/
def H : Mathri.IR.ExHash := ⟨0x{hm:08x}#32, {hb}⟩

set_option maxRecDepth 100000 in
theorem hashOK : cpHashOK H E = true := by decide +kernel

/-- The hard inputs, with the words of the program's binary64 in the six modes (`modeIx`). -/
def hard : List (ℕ × List ℕ) := [
  {hd}]

/-- The listed words whose rational check is skipped. -/
def skip : List ℕ := [{', '.join(f'0x{w:08x}' for w in skip)}]

theorem dec : val (f64w P.c) = (({cL} : ℚ) : ℝ) ∧
    (P.cs.map f64w).map val = ({csL} : List ℚ).map (fun q : ℚ => (q : ℝ)) := by
{dec}
  refine ⟨d0.2, ?_⟩
  simp only [P, List.map_cons, List.map_nil, {decs}]

theorem coeffs : PCCoeffs (f64w P.c) (P.cs.map f64w) := by
{dec}
  refine ⟨d0.1, ?_, fun d hd => ?_⟩
  · show |val (f64w {c0w})| ≤ 16
    rw [d0.2]; norm_num [abs_le]
  simp only [P, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with {pats}
{bullets}

/-- The binary stand-ins of the Taylor coefficients with `p`. -/
noncomputable def tC (j : ℕ) : ℝ := ({tL} : List ℝ).getD j 0

theorem tC_ok : ∀ j < {NT}, |{pR} ^ (2 * j + 3) / ((2 * j + 3).factorial : ℝ) - tC j| ≤ {rat(TAU, 'ℝ')} := by
  intro j hj
  interval_cases j <;> norm_num [tC, Nat.factorial, abs_le]

theorem pResid (S : ℝ) :
    hornerR S {c0R} {csR} - {pR} - pSinTT tC {NT} S = {resid} := by
  simp only [hornerR, pSinTT, tC, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ,
    List.getD_cons_zero]
  push_cast
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem rel_cert : ∀ S ∈ Set.Icc (0 : ℝ) (1 / 4),
    pcKE S {c0R} {csR} + 1 / 2 ^ 1022 ≤ {epsR} * hornerR S {c0R} {csR} := by
  simp only [pcKE, pcHE, pcES, hornerR, u, η]
  push_cast
  interval (precision := 128) (depth := 20) (maxHeartbeats := 400000)

/-- `B ∓ R` in the power basis of `S`: `B` the room the bound leaves for the residual `R`. -/
def rLo : List ℚ := {rLo}

def rHi : List ℚ := {rHi}

theorem lo_eq (S : ℝ) : ∑ k ∈ Finset.range {NT + 1}, ((rLo.getD k 0 : ℚ) : ℝ) * S ^ k =
    1 / 2 ^ 49 * ({rat(L0, 'ℝ')} - {rat(L1, 'ℝ')} * S) -
      ({epsR} * hornerR S {c0R} {csR} + (({resid}) + {rat(dq, 'ℝ')} + {rat(rq, 'ℝ')})) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, rLo, List.getD_cons_succ,
    List.getD_cons_zero, hornerR]
  push_cast
  ring

theorem hi_eq (S : ℝ) : ∑ k ∈ Finset.range {NT + 1}, ((rHi.getD k 0 : ℚ) : ℝ) * S ^ k =
    1 / 2 ^ 49 * ({rat(L0, 'ℝ')} - {rat(L1, 'ℝ')} * S) -
      ({epsR} * hornerR S {c0R} {csR} + (-({resid}) + {rat(dq, 'ℝ')} + {rat(rq, 'ℝ')})) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, rHi, List.getD_cons_succ,
    List.getD_cons_zero, hornerR]
  push_cast
  ring

/-- By a sum-of-squares certificate (FloatLib's `scripts/coeff_cert.py`). -/
theorem lo_cert : ∀ S ∈ Set.Icc (0 : ℝ) (1 / 4),
    0 ≤ ∑ k ∈ Finset.range {NT + 1}, ((rLo.getD k 0 : ℚ) : ℝ) * S ^ k := by
  interval (lower := {cLo}) (maxHeartbeats := 400000)

theorem hi_cert : ∀ S ∈ Set.Icc (0 : ℝ) (1 / 4),
    0 ≤ ∑ k ∈ Finset.range {NT + 1}, ((rHi.getD k 0 : ℚ) : ℝ) * S ^ k := by
  interval (lower := {cHi}) (maxHeartbeats := 400000)

theorem res_cert : ∀ S ∈ Set.Icc (0 : ℝ) (1 / 4),
    {epsR} * hornerR S {c0R} {csR} + (|{resid}| + {rat(dq, 'ℝ')} + {rat(rq, 'ℝ')}) ≤
      1 / 2 ^ 49 * ({rat(L0, 'ℝ')} - {rat(L1, 'ℝ')} * S) := by
  intro S hS
  have a := lo_cert S hS
  have b := hi_cert S hS
  rw [lo_eq] at a
  rw [hi_eq] at b
  rcases abs_cases ({resid}) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith only [a, b]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem rhs_cert : ∀ S ∈ Set.Icc (0 : ℝ) (1 / 4),
    {rat(L0, 'ℝ')} - {rat(L1, 'ℝ')} * S ≤ Real.pi * Mathri.Real.sinL (Real.pi ^ 2 * S) := by
  simp only [Mathri.Real.sinL]
  interval (precision := 128) (depth := 20) (maxHeartbeats := 400000)

theorem pi_q : |Real.pi - {pR}| ≤ {rat(PD, 'ℝ')} := by
  have a := Real.pi_gt_d20
  have b := Real.pi_lt_d20
  rw [abs_le]
  constructor <;> norm_num at a b ⊢ <;> linarith only [a, b]

theorem delta_q : pDelta {rat(PD, 'ℝ')} {NT} + (({NT} : ℕ) : ℝ) * {rat(TAU, 'ℝ')} ≤ {rat(dq, 'ℝ')} := by
  unfold pDelta
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem rem_q : {rem} ≤ {rat(rq, 'ℝ')} := by
  have hp := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le (2 * {NT} + 3)
  calc _ ≤ (3.15 : ℝ) ^ (2 * {NT} + 3) * (1 / 4) ^ ({NT} + 1) / ((2 * {NT} + 3).factorial : ℝ) := by
        gcongr
    _ ≤ _ := by norm_num [Nat.factorial]

theorem ker : PCKerOK (f64w P.c) (P.cs.map f64w) {NT} (2 ^ (-52 : ℤ)) {epsR} := by
  obtain ⟨h0, h1⟩ := dec
  have e : 2 * η / (2 : ℝ) ^ (-52 : ℤ) = 1 / 2 ^ 1022 := by norm_num
  refine ⟨coeffs, by positivity, fun S hS => ?_, fun S hS => ?_⟩
  · rw [h0, h1, e]
    simp only [List.map_cons, List.map_nil]
    exact rel_cert S hS
  · rw [h0, h1, e]
    simp only [List.map_cons, List.map_nil]
    have k1 := rel_cert S hS
    have k2 := res_cert S hS
    have k3 := rhs_cert S hS
    have k4 := piSinT_t pi_q (by norm_num [abs_le]) {NT} tC_ok hS.1 hS.2 (hornerR S {c0R} {csR})
    rw [pResid] at k4
    have k5 := delta_q
    have k6 := rem_q
    have k7 : (1 / 2 ^ 49 : ℝ) * ({rat(L0, 'ℝ')} - {rat(L1, 'ℝ')} * S) ≤
        1 / 2 ^ 49 * (Real.pi * Mathri.Real.sinL (Real.pi ^ 2 * S)) := by gcongr
    linarith only [k1, k2, k4, k5, k6, k7]

set_option maxRecDepth 100000 in
theorem nearOK : pcNearOK {cosb} {cL} {csL} {rat(EPS)} Mathri.TMD.{fd['near']} skip = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem hardOK : pcHardOK Mathri.TMD.{fd['near']} hard = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hardEvalOK (m : Mathri.IR.Mode) : pcHardEval {cosb} m P hard = true := by
  cases m <;> float_decide [{unfold}]

set_option maxRecDepth 100000 in
theorem excOK : pcExcOK 0x{fd['lo']:08x} Mathri.TMD.{fd['near']} E = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem excSgnOK (m : Mathri.IR.Mode) : pcExcSgn {cosb} m E = true := by
  cases m <;> float_decide [{unfold_s}]

theorem skipOK : pcSkipOK skip (hard.map Prod.fst ++ E.map Prod.fst) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem tinyOK : pcNoTiny Mathri.TMD.{fd['near']} = true := by decide +kernel

theorem ok : PCOK {cosb} P {cL} {csL} {NT} {rat(EPS)} 0x{fd['lo']:08x} E Mathri.TMD.{fd['near']}
    hard skip :=
  ⟨ker, dec, nearOK, hardOK, hardEvalOK, excOK, excSgnOK, skipOK, tinyOK⟩

/-- `mathri_{name}_cr`. -/
def fn : Mathri.IR.Fn1 := {fd['fn']} P E H "mathri_{name}_cr"

/-- **`mathri_{name}_cr` is correctly rounded in every rounding mode**, under
`Mathri.TMD.{fd['ax']}`. -/
theorem spec (m : Mathri.IR.Mode) : {fd['rm']} m (fn.runM m) := by
  have e : fn.runM m = _ := funext ({fd['runM']} m P hashOK "mathri_{name}_cr")
  rw [e]
  exact {fd['spec']} ok Mathri.TMD.{fd['ax']} m

/-- `mathri_{name}_cr` in round-to-nearest, as the family promises. -/
def cr : CertifiedPi32 where
  which := {fd['which']}
  fn := fn
  p := none
  theorem_ := "Mathri.Pi.F32.CR.CellPoly.{fd['mod']}.spec"
  axiom_ := some "Mathri.TMD.{fd['ax']}"
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸ {fd['cr']} (spec .nearest)

end Mathri.Pi.F32.CR.CellPoly.{fd['mod']}
'''
    out = os.path.join(DIR, fd['mod'] + '.lean')
    with open(out, 'w', encoding='utf-8', newline='\n') as f:
        f.write(as_module(text, private=PRIVATE, private_imports=PRIVATE_IMPORTS))
    print(f'{out}: {len(hard)} hard, {len(exc)} exceptions, {len(skip)} skipped of {len(near)}')


def sos_cert(row: list[F]) -> str:
    """The factor of `interval (lower := …)` for `0 ≤ ∑ row[k]·S^k` on `[0, 1/4]`, by FloatLib's
    `scripts/coeff_cert.py` (which wants mpmath or python-flint for these tight bounds)."""
    script = os.path.join(ROOT, '.lake', 'packages', 'floatlib', 'scripts', 'coeff_cert.py')
    with tempfile.TemporaryDirectory() as d:
        src, out = os.path.join(d, 'row.txt'), os.path.join(d, 'cert.txt')
        with open(src, 'w') as f:
            f.write('\n'.join(f'{q.numerator}/{q.denominator}' for q in row) + '\n')
        subprocess.run([sys.executable, script, src, '--interval', '0', '1/4', '--lower', '0',
                        '-o', out], check=True, stdout=subprocess.DEVNULL)
        with open(out) as f:
            ints = [t for t in (line.split('#')[0].strip() for line in f) if t]
    return '[' + ', '.join(ints) + ']'


def fact(n: int) -> int:
    r = 1
    for i in range(2, n + 1):
        r *= i
    return r


def main() -> None:
    for key in sys.argv[1:] or ['sin', 'cos']:
        gen(key)


if __name__ == '__main__':
    main()
