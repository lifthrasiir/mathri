#!/usr/bin/env python3
"""Write the instance of the CellPoly `sinf` or `cosf` (docs/cellpoly.md, docs/sinf.md,
docs/cosf.md), correctly rounded in every rounding mode under `Mathri.TMD.sinf_cell` or
`Mathri.TMD.cosf_cell` (`Mathri.Sin.F32.CR.CellPoly.Spec`), from the C that tools/cellpoly writes:

    python3 tools/gen_sinf_cr.py sinf [C]   # Mathri/Sin/F32/CR/CellPoly/{Data,Cert*,Gen}.lean
    python3 tools/gen_sinf_cr.py cosf [C]   # Mathri/Cos/F32/CR/CellPoly/{Data,Cert*,Gen}.lean

`Data` holds the words and the rationals of the proof, `CertRN` … `CertAW` the evaluation of the
kernel at the axiom's listed inputs in each mode (one module per mode: each takes most of a
minute and a few GB), `Gen` the rest of the checks and the certified function.

It reads from `tools/cellpoly/generated/<f>.c` the coefficients `c0 … c7` of the even polynomial
`P(S) = c0 + S·(c1 + …)` in `S = u²`, the four Payne–Hanek tables and the exceptions (`EX`, `EZ`).
Nothing read here is trusted: the kernel checks every word (`ScpOK`). The script chooses:

* the rational `p` near `π` and the degree `N` of the Taylor polynomial of `sin(pu)/u` in `S`,
  and the bound `d0` of `|P(S) - Taylor(S)|` on `[0, scpB²]`, which `interval` proves with
  sum-of-squares certificates from FloatLib's `scripts/coeff_cert.py` (run this script with a
  Python that has python-flint or mpmath, e.g. the repository's `.venv`);
* the pieces of `[0, scpB²]` on which the analysis of Estrin's scheme (`scpPieceOK`, replicated
  here in exact rationals) meets the budget of the axiom's margin.
"""
import os
import re
import struct
import subprocess
import sys
import tempfile
from fractions import Fraction as F
from math import factorial

from exhash import find as exhash
from leanmod import as_module

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

SCPB = F(50391, 100000)
SCPE = F(1, 2 ** 52)
SCPETA2 = F(2, 2 ** 200)
N_TAYLOR = 11


def pi_bounds():
    """`Mathri.Real.piLo270` and `piHi270`, read from `Mathri/Real/PiBounds.lean`."""
    with open(os.path.join(ROOT, 'Mathri', 'Real', 'PiBounds.lean'), encoding='utf-8') as h:
        t = h.read()

    def get(name):
        m = re.search(r'def ' + name + r' : ℚ :=\s*([0-9]+) / 2 \^ ([0-9]+)', t)
        assert m, name
        return F(int(m.group(1)), 2 ** int(m.group(2)))
    return get('piLo270'), get('piHi270')


def word(d: float) -> int:
    return struct.unpack('<Q', struct.pack('<d', d))[0]


def rat(q: F, ty: str = 'ℚ') -> str:
    if q.denominator == 1:
        return f'({q.numerator} : {ty})'
    return f'({q.numerator} / {q.denominator} : {ty})'


def array(c: str, name: str) -> list[str]:
    m = re.search(r'\b' + name + r'\[\d+\]\s*=\s*\{([^}]*)\}', c)
    if not m:
        return []
    return [t for t in re.split(r'[\s,]+', m.group(1)) if t]


def estrin_coeffs(c: str, v: str) -> list[float]:
    """The coefficients of Estrin's scheme `double {v}i = c[2i] + u2 * c[2i+1];`, i < 4."""
    C = []
    for i in range(4):
        m = re.search(r'double ' + v + str(i) + r' = ([-0-9a-fx.p+]+) \+ u2 \* ([-0-9a-fx.p+]+);', c)
        assert m, (v, i)
        C += [float.fromhex(m.group(1)), float.fromhex(m.group(2))]
    return C


def parse(c: str, f: str):
    T = [[int(t, 16) for t in array(c, f'mathri_cellpoly_{f}_T{i}')] for i in range(4)]
    assert all(len(t) == 256 for t in T)
    C = estrin_coeffs(c, 'a')
    EX = [int(t, 16) for t in array(c, f'mathri_cellpoly_{f}_EX')]
    EZ = [float.fromhex(t) for t in array(c, f'mathri_cellpoly_{f}_EZ')]
    assert len(EX) == len(EZ)
    return T, C, list(zip(EX, EZ))


# The analysis of `Mathri.Sin.scpEstChk` (Estrin's scheme) and `scpPieceOK`, in exact rationals.

def av_m(a):
    return max(abs(a[0]), abs(a[1]))


def av_mul(a, b, oks):
    ps = [a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1]]
    lo, hi = min(min(ps[0], ps[1]), min(ps[2], ps[3])), max(max(ps[0], ps[1]), max(ps[2], ps[3]))
    D = a[2] * (av_m(b) + b[2]) + av_m(a) * b[2]
    P = max(abs(lo), abs(hi)) + D
    oks.append(P <= 2 ** 60)
    return (lo, hi, D + SCPE * P + SCPETA2)


def av_add(a, b, oks):
    lo, hi, D = a[0] + b[0], a[1] + b[1], a[2] + b[2]
    P = max(abs(lo), abs(hi)) + D
    oks.append(P <= 2 ** 60)
    return (lo, hi, D + SCPE * P + SCPETA2)


def chk(s0: F, s1: F, cs: list[F]):
    if len(cs) != 8:
        return (F(0), F(0), F(0), False)
    oks = []
    c = [(x, x, F(0)) for x in cs]
    S = (s0, s1, SCPE * s1 + SCPETA2)
    S2 = av_mul(S, S, oks)
    S4 = av_mul(S2, S2, oks)
    a = [av_add(c[2 * i], av_mul(S, c[2 * i + 1], oks), oks) for i in range(4)]
    b0 = av_add(a[0], av_mul(S2, a[1], oks), oks)
    b1 = av_add(a[2], av_mul(S2, a[3], oks), oks)
    q = av_add(b0, av_mul(S4, b1, oks), oks)
    return (q[0], q[1], q[2], all(oks))


def rem(p: F, N: int) -> F:
    return abs(p) ** (2 * N + 3) * SCPB ** (2 * N + 2) / factorial(2 * N + 3)


def piece_ok(cq, p, N, ep, d0, d1, s0: F, s1: F):
    lo, hi, E, ok = chk(s0, s1, cq)
    if not (ok and s0 >= 0 and lo > 0 and hi + E <= 2 ** 60):
        return False
    k = E / lo + SCPE * (1 + E / lo)
    D = d0 + max(d1 * s0, d1 * s1) + rem(p, N) + ep
    if D < 0:
        return False
    d = D / lo
    r = F(5, 2 ** 52)
    return d < 1 and r + (d + k) * (1 + r) / (1 - d) <= F(1, 2 ** 48) - F(1, 2 ** 60)


def taylor(p: F, N: int) -> list[F]:
    """The coefficients in `S` of `Σ_{j ≤ N} (-1)^j p^(2j+1)/(2j+1)! S^j`."""
    return [F((-1) ** j) * p ** (2 * j + 1) / factorial(2 * j + 1) for j in range(N + 1)]


def peval(cs: list[F], S: F) -> F:
    v = F(0)
    for c in reversed(cs):
        v = c + S * v
    return v


def sos(cs: list[F], hi: F, c: F) -> tuple[list[int], list[int]]:
    """The sum-of-squares certificates of `|sum cs[i] x^i| <= c` on `[0, hi]`, from FloatLib's
    `scripts/coeff_cert.py` (it needs python-flint or mpmath: run with the venv's Python)."""
    script = os.path.join(ROOT, '.lake', 'packages', 'floatlib', 'scripts', 'coeff_cert.py')
    with tempfile.TemporaryDirectory() as d:
        src = os.path.join(d, 'c.txt')
        with open(src, 'w', encoding='utf-8') as h:
            h.write(''.join(f'{q.numerator}/{q.denominator}\n' for q in cs))
        subprocess.run([sys.executable, script, src, '--interval', '0', str(hi), '--abs', str(c),
                        '--bits', '200', '-o', os.path.join(d, 'cert')], check=True,
                       stdout=subprocess.DEVNULL)
        out = []
        for side in ('lower', 'upper'):
            with open(os.path.join(d, f'cert_{side}.txt'), encoding='utf-8') as h:
                out.append([int(l) for l in h if l.strip() and not l.startswith('#')])
    return out[0], out[1]


def near_list(fam: str, f: str) -> dict[int, int]:
    """The listed inputs of `Mathri.TMD.<f>_cell`: word of `x > 0` -> cell of `|f(x)|`."""
    path = os.path.join(ROOT, 'Mathri', fam, 'F32', 'CR', 'CellPoly', 'TMD.lean')
    with open(path, encoding='utf-8') as h:
        t = h.read()
    t = t[t.index(f'\n-- BEGIN {f}CellNear'):t.index(f'\n-- END {f}CellNear')]
    return {int(a, 16): int(b) for a, b in re.findall(r'\(0x([0-9a-f]+), (\d+)\)', t)}


def g25(n: int) -> F:
    def f32(w):
        return F(struct.unpack('<f', struct.pack('<I', w))[0])
    return (f32(n // 2) + f32(n // 2 + 1)) / 2 if n % 2 else f32(n // 2)


def strict(c: str, f: str, near: dict[int, int]) -> str:
    """The C with more exceptions: the generator accepts a hard input whose kernel result in some
    mode lies on an end of the cell, or just outside it, when it still rounds right; the proof
    (`scpNearOK`) wants it strictly inside. Such an input and its negative become exceptions,
    returning the cell's midpoint with the sign of `f` (odd for sinf, even for cosf)."""
    ex = [int(t, 16) for t in array(c, f'mathri_cellpoly_{f}_EX')]
    ez = array(c, f'mathri_cellpoly_{f}_EZ')
    have = set(ex)
    add = {}
    for w, ys in re.findall(r'^ \*   0x([0-9a-f]{8})((?: 0x[0-9a-f]{16}){6})', c, re.M):
        w = int(w, 16)
        a = w & 0x7fffffff
        if a not in near or (a in have and a | 1 << 31 in have):
            continue
        lo, hi = g25(near[a]), g25(near[a] + 1)
        vs = [struct.unpack('<d', struct.pack('<Q', int(y, 16)))[0] for y in ys.split()]
        if all(lo < abs(F(v)) < hi for v in vs):
            continue
        z = float((lo + hi) / 2)
        assert F(z) == (lo + hi) / 2
        sz = -z if vs[0] < 0 else z
        if f == 'cosf':  # even
            add[a] = add[a | 1 << 31] = sz
        else:  # odd
            sa = sz if w == a else -sz
            add[a], add[a | 1 << 31] = sa, -sa
    if not add:
        return c
    for w in have:
        add.pop(w, None)
    print(f'{len(add)} more exceptions: ' + ' '.join(f'{w:08x}' for w in sorted(add)),
          file=sys.stderr)
    ex2 = ex + sorted(add)
    ez2 = ez + [add[w].hex() for w in sorted(add)]
    n = len(ex2)
    body = ''.join(('\n   ' if i % 6 == 0 else '') + f' 0x{w:08x},' for i, w in enumerate(ex2))
    c = re.sub(r'mathri_cellpoly_' + f + r'_EX\[\d+\] = \{[^}]*\}',
               f'mathri_cellpoly_{f}_EX[{n}] = {{{body}\n}}', c)
    body = ''.join(('\n   ' if i % 3 == 0 else '') + f' {z},' for i, z in enumerate(ez2))
    c = re.sub(r'mathri_cellpoly_' + f + r'_EZ\[\d+\] = \{[^}]*\}',
               f'mathri_cellpoly_{f}_EZ[{n}] = {{{body}\n}}', c)
    c = re.sub(r'for \(int i = 0; i < \d+; i\+\+\)', f'for (int i = 0; i < {n}; i++)', c)
    return c


def main() -> None:
    f = sys.argv[1]
    assert f in ('sinf', 'cosf'), f
    cos = f == 'cosf'
    src = sys.argv[2] if len(sys.argv) > 2 else os.path.join(ROOT, 'tools', 'cellpoly', 'generated',
                                                            f'{f}.c')
    fam = 'Cos' if cos else 'Sin'

    mod = f'Mathri.{fam}.F32.CR.CellPoly.Gen'
    with open(src, encoding='utf-8') as h:
        c = h.read()
    c2 = strict(c, f, near_list(fam, f))
    if c2 != c:
        with open(src, 'w', encoding='utf-8', newline='\n') as h:
            h.write(c2)
    T, C, exc = parse(c2, f)
    cq = [F(c) for c in C]
    lo270, hi270 = pi_bounds()
    p = F(round(lo270 * 2 ** 100), 2 ** 100)
    ep = max(hi270 - p, p - lo270)
    ep = F(int(ep * 2 ** 110) + 1, 2 ** 110)
    N = N_TAYLOR
    tay = taylor(p, N)
    diff = [(cq[i] if i < len(cq) else 0) - tay[i] for i in range(N + 1)]
    B2 = SCPB ** 2
    grid = 4096
    dmax = max(abs(peval(diff, B2 * i / grid)) for i in range(grid + 1))
    # `interval` proves |R| <= c1 for R, the difference rounded to multiples of 2^-120, with a
    # sum-of-squares certificate; the rest is below c2
    rd = [F(round(d * 2 ** 120), 2 ** 120) for d in diff]
    c1 = F(int(dmax * F(1001, 1000) * 2 ** 64) + 1, 2 ** 64)
    c2 = F(1, 2 ** 110)
    assert sum(abs(d - r) for d, r in zip(diff, rd)) < c2
    lower, upper = sos(rd, B2, c1)
    d0 = c1 + c2
    d1 = F(0)
    # the pieces: greedily as long as each passes, on the grid of `B2/256`
    pts = [F(0)]
    steps = 256
    i = 0
    while i < steps:
        j = i + 1
        if not piece_ok(cq, p, N, ep, d0, d1, B2 * i / steps, B2 * j / steps):
            raise SystemExit(f'piece [{i}, {j}]/{steps} fails: refine the grid or the bound')
        while j < steps and piece_ok(cq, p, N, ep, d0, d1, B2 * i / steps, B2 * (j + 1) / steps):
            j += 1
        pts.append(B2 * j / steps)
        i = j
    cs = ', '.join(rat(q) for q in cq)
    words = ', '.join(f'0x{word(c):016x}' for c in C)
    tabs = '\n'.join(
        f'  T{i} := [\n    ' + ',\n    '.join(', '.join(f'0x{v:08x}#64' for v in T[i][k:k + 6])
                                           for k in range(0, 256, 6)) + ']' for i in range(4))
    ex = ',\n  '.join(f'(0x{w:08x}, 0x{word(z):016x})' for w, z in exc)
    hm, hb = exhash([w for w, _ in exc]) if exc else (1, 1)
    mono = ' + '.join(f'{rat(di, "ℝ")} * S ^ {i}' for i, di in enumerate(rd))
    mono2 = ' + '.join(f'{rat(d - r, "ℝ")} * S ^ {i}' for i, (d, r) in enumerate(zip(diff, rd)))
    monox = mono.replace('S ^', 'x ^')
    acc = f'⟨{rat(p)}, {N}, {rat(ep)}, {rat(d0)}, {rat(d1)}⟩'
    rest = ', '.join(rat(q) for q in pts[1:])
    near = f'Mathri.TMD.{f}CellNear'
    spec = 'CosSpec32RM' if cos else 'SinSpec32RM'
    cert = 'Mathri.Cos.CertifiedCosCR' if cos else 'Mathri.Sin.CertifiedSinCR'
    cr_of = 'Mathri.Cos.cosSpecCR_of_RM' if cos else 'Mathri.Sin.sinSpecCR_of_RM'
    rm_of = 'Mathri.Cos.cosSpecRM_of_CR' if cos else 'Mathri.Sin.sinSpecRM_of_CR'
    old = 'Mathri.Cos.F32.CR.Gen.certified' if cos else 'Mathri.Sin.F32.CR.Gen.certified'
    lemma = 'scpF_cos' if cos else 'scpF_sin'
    cb = 'true' if cos else 'false'
    base = f'Mathri.{fam}.F32.CR.CellPoly'
    ddir = os.path.join(ROOT, 'Mathri', fam, 'F32', 'CR', 'CellPoly')
    head = f'Generated by `tools/gen_sinf_cr.py {f}` from `tools/cellpoly/generated/{f}.c`; do not edit.'
    unfold = (f'scpKerM, scpTailM, scpEstM, scpRedM, scpRedA, scpPHU, crPHFM, crPHW, scpSgn, {base}.Data.W,\n'
              f'    {base}.Data.E, {near}, wcpBig, wcp2m7, scpC, wcpMK, wcpM1, wcpM2, wcpM3, wcpC30h,\n'
              f'    wcpHalf, Mathri.Tan.wC30')
    files = {}
    files['Data'] = f"""/-
{head}

The words of the CellPoly `mathri_{f}_cr` (docs/cellpoly.md, docs/{f}.md): the coefficients of the
even polynomial `P(S)`, `S = u²`, the Payne–Hanek tables and the exceptions; and the rationals of
its proof: the coefficients exactly, `π`, the bound of `|P - Taylor|`, the pieces of `[0, scpB²]`.
-/
import Mathri.Sin.F32.CR.CellPoly.Core
import Mathri.Sin.F32.CR.CellPoly.Fn

namespace {base}.Data

open Mathri.Sin

/-- The words of the coefficients `c0 … c7`. -/
def cs : List ℕ := [{words}]

def W : ScpWords where
  cs := cs
{tabs}

/-- The exceptions: the word of `x` and that of the binary64 `z` whose rounding is returned. -/
def E : List (ℕ × ℕ) := [
  {ex}]

/-- The perfect hash of the exceptions' words (`tools/exhash.py`). -/
def H : Mathri.IR.ExHash := ⟨0x{hm:08x}#32, {hb}⟩

/-- The coefficients of `P`, exactly. -/
def cq : List ℚ := [{cs}]

/-- `π`, the Taylor polynomial's degree and the bound of `|P - Taylor|`. -/
def acc : ScpAcc := {acc}

/-- The ends of the pieces of `[0, scpB²]`. -/
def rest : List ℚ := [{rest}]
"""
    modes = [('nearest', 'RN'), ('nearestAway', 'RA'), ('down', 'RD'), ('up', 'RU'),
             ('towardZero', 'RZ'), ('away', 'AW')]
    for m, tag in modes:
        files[f'Cert{tag}'] = f"""/-
{head}

The listed inputs of `Mathri.TMD.{f}_cell` in the mode `.{m}`, by evaluation of the kernel
(`Mathri.Sin.scpNearOK`).
-/
import Mathri.Sin.F32.CR.CellPoly.Spec
import Mathri.Sin.F32.CR.CellPoly.Dual
import Mathri.{fam}.F32.CR.Gen
import Mathri.{fam}.F32.CR.CellPoly.TMD
import {base}.Data
import FloatLib.Tactic.FloatDecide

namespace {base}.Cert{tag}

open Mathri.Sin Mathri.F64

set_option maxRecDepth 100000 in
theorem ok : scpNearOK .{m} {cb} {base}.Data.W {base}.Data.E {near} = true := by
  float_decide [scpNearOK, scpCellO, scpHasExc, {unfold}]
"""
    match = '\n'.join(f'    | .{m} => {base}.Cert{tag}.ok' for m, tag in modes)
    cimports = '\n'.join(f'import {base}.Cert{tag}' for _, tag in modes)
    imports = 'import Mathri.Cos.F32.CR.CellPoly.Spec\n' if cos else ''
    files['Gen'] = f"""/-
{head}

The CellPoly `mathri_{f}_cr` (docs/cellpoly.md, docs/{f}.md): the binary32 `{f[:3]}` with one even
polynomial in the reduced argument, correctly rounded in every rounding mode under
`Mathri.TMD.{f}_cell` (`Mathri.Sin.F32.CR.CellPoly.Spec`). The words are in `{base}.Data`, the
listed inputs are checked in `{base}.Cert…`; the kernel checks every word (`ScpOK`).
-/
import Mathri.Sin.F32.CR.CellPoly.Spec
import Mathri.Sin.F32.CR.CellPoly.Dual
import Mathri.{fam}.F32.CR.Gen
import Mathri.{fam}.F32.CR.CellPoly.TMD
{imports}import {base}.Data
{cimports}
import Mathri.Real.PiBounds
import FloatLib.Tactic.Interval
import FloatLib.Tactic.FloatDecide

namespace {mod}

open Mathri.Sin Mathri.F64 Mathri.CellPoly {base}.Data

set_option maxRecDepth 100000 in
theorem hashOK : cpHashOK H E = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rows : ∀ b, 147 ≤ b → b ≤ 254 →
    crRowOK Mathri.Real.piLo270 Mathri.Real.piHi270 W.T0 W.T1 W.T2 W.T3 b = true := by
  have h : (List.range' 147 108).all
      (crRowOK Mathri.Real.piLo270 Mathri.Real.piHi270 W.T0 W.T1 W.T2 W.T3) = true := by
    decide +kernel
  intro b h1 h2
  exact List.all_eq_true.1 h b (List.mem_range'_1.2 ⟨h1, by omega⟩)

theorem pi : |Real.pi - (acc.p : ℝ)| ≤ acc.ep := by
  have h1 := Mathri.Real.piLo270_lt
  have h2 := Mathri.Real.lt_piHi270
  have k1 : ((acc.p - acc.ep : ℚ) : ℝ) ≤ (Mathri.Real.piLo270 : ℝ) :=
    Rat.cast_le.2 (by decide +kernel)
  have k2 : (Mathri.Real.piHi270 : ℝ) ≤ ((acc.p + acc.ep : ℚ) : ℝ) :=
    Rat.cast_le.2 (by decide +kernel)
  push_cast at k1 k2
  rw [abs_le]
  constructor <;> linarith only [h1, h2, k1, k2]

/-- The difference rounded to multiples of `2^-120`, by its sum-of-squares certificates. -/
theorem polyR : ∀ x ∈ Set.Icc (0 : ℝ) {rat(B2, "ℝ")}, |{monox}| ≤ {rat(c1, "ℝ")} := by
  interval (lower := [{', '.join(map(str, lower))}])
    (upper := [{', '.join(map(str, upper))}])

theorem poly : ∀ S : ℝ, 0 ≤ S → S ≤ (scpB : ℝ) ^ 2 →
    |scpHornR S (cq.map (fun c : ℚ => (c : ℝ))) - scpTaylor acc.p acc.N S| ≤
      acc.d0 + acc.d1 * S := by
  intro S h0 h1
  have hS : S ∈ Set.Icc (0 : ℝ) {rat(B2, "ℝ")} := ⟨h0, by
    have h2 := h1; simp only [scpB] at h2; push_cast at h2; norm_num at h2; exact h2⟩
  have e : scpHornR S (cq.map (fun c : ℚ => (c : ℝ))) - scpTaylor acc.p acc.N S =
      ({mono}) +
      ({mono2}) := by
    simp only [cq, acc, List.map, scpHornR, scpTaylor, Finset.sum_range_succ,
      Finset.sum_range_zero, Nat.factorial]
    push_cast
    ring
  have k2 : |{mono2}| ≤ {rat(c2, "ℝ")} := by
    clear e
    interval
  have hd : (acc.d0 : ℝ) + acc.d1 * S = {rat(c1, "ℝ")} + {rat(c2, "ℝ")} := by
    simp only [acc]; push_cast; ring
  rw [e, hd]
  exact (abs_add_le _ _).trans (add_le_add (polyR S hS) k2)

set_option maxRecDepth 100000 in
theorem dec : scpDecOK cs cq = true := by decide +kernel

set_option maxRecDepth 10000000 in
theorem pieces : scpPiecesOK cq acc (0 :: rest) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem lens : W.T0.length = 256 ∧ W.T1.length = 256 ∧ W.T2.length = 256 ∧ W.T3.length = 256 := by
  decide +kernel

theorem ker : ScpKerOK W cq acc 0 rest where
  l0 := lens.1
  l1 := lens.2.1
  l2 := lens.2.2.1
  l3 := lens.2.2.2
  rows := rows
  dec := scpDec_spec _ _ dec
  pi := pi
  poly := poly
  restNe := by simp [rest]
  pieces := pieces
  b0 := rfl
  last := by simp only [rest, scpB, List.getLast]; norm_num

set_option maxRecDepth 100000 in
theorem excOK : scpExcOK {cb} W E {near} = true := by
  float_decide [scpExcOK, {unfold}]

theorem ok : ScpOK {cb} W E H {near} cq acc 0 rest where
  ker := ker
  hash := hashOK
  excOK := excOK
  nearOK m := match m with
{match}

/-- The axiom in the form of `ScpCell`. -/
theorem cell : ScpCell {cb} {near} := fun x hx h => Mathri.TMD.{f}_cell x hx h

/-- The CellPoly program alone. -/
def fn : Mathri.IR.Fn1 := scpFn {cb} W E H "mathri_{f}_cell"

/-- **The CellPoly program is correctly rounded in every rounding mode**, under
`Mathri.TMD.{f}_cell`. -/
theorem spec (m : Mathri.IR.Mode) : {spec} m (fn.runM m) := by
  have e : fn.runM m = scpF m {cb} W E := funext fun x => scpFn_runM m {cb} W hashOK _ x
  rw [e]
  exact {lemma} ok cell m

/-- `mathri_{f}_cr`: the current program (`{old}`) in round-to-nearest-even, the
CellPoly program in the other modes (`Mathri.CellPoly.dualFn`). -/
def dual : Mathri.IR.Fn1 := dualFn "mathri_{f}_cr" {old}.fn fn

/-- **`mathri_{f}_cr` is correctly rounded in every rounding mode**: in round-to-nearest-even by
the current program's proof (under `Mathri.TMD.{f}_tmd`), in the others by the CellPoly one (under
`Mathri.TMD.{f}_cell`). -/
theorem dual_spec (m : Mathri.IR.Mode) : {spec} m (dual.runM m) :=
  dualFn_spec _ _ _ (fun m g => {spec} m g) ({rm_of} ok {old}.sound) (fun m _ => spec m) m

/-- `mathri_{f}_cr` in round-to-nearest, as the family promises. -/
def cr : {cert} where
  fn := dual
  theorem_ := "{mod}.cr"
  sound := (funext dual.runM_nearest : dual.runM .nearest = dual.run) ▸ {cr_of} (dual_spec .nearest)
"""
    for name, text in files.items():
        with open(os.path.join(ddir, f'{name}.lean'), 'w', encoding='utf-8', newline='\n') as h:
            h.write(as_module(text, private_imports=r'FloatLib\.Tactic\..*'))


if __name__ == '__main__':
    main()
