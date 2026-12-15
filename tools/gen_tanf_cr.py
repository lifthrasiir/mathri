#!/usr/bin/env python3
"""Write the instance of the CellPoly `tanf` (docs/cellpoly.md, docs/tanf.md), correctly rounded in
every rounding mode under `Mathri.TMD.tanf_cell` (`Mathri.Tan.F32.CR.CellPoly.Spec`), from the C
that tools/cellpoly writes:

    python3 tools/gen_tanf_cr.py [C]   # Mathri/Tan/F32/CR/CellPoly/{Data,HashData,Cert…,Gen}.lean

`Data` holds the words and the rationals of the proof, `HashData` the perfect hash and its tables
as literals, which `CertKeys` and `CertVals` check against `cpKeys` and `cpVals` and `CertHash`
checks in one pass (`Mathri.CellPoly.cpHashOK_of_lin`). `Cert` evaluates the kernel (in
`.nearest`) at the exceptions, for their sign, `CertRN0` … `CertAW4` at the listed inputs that are
no exception, at `x` and `-x`, in each mode, `NEAR_PART` inputs per module (`tcpNearOK`), and `Gen`
holds the rest of the checks and the certified function. Every module stays below 8 GB.

It reads from `tools/cellpoly/generated/tanf.c` the coefficients `a0 … a3` of Estrin's scheme for
`Ps(S)`, `S = u²` (`sin(πu/2) ≈ u·Ps(S)`), those `c0 … c3` of the fixed `Pc` (`cos(πu/2)`, which
must be `Mathri.Tan.tcpPC`), the four Payne–Hanek tables and the exceptions (`EX`, `EZ`, both
signs: `Gen` keeps the positive words). Nothing read here is trusted: the kernel checks every word
(`TcpOK`). The script chooses:

* the rational `p` near `π/2`, the degrees `N` and `Nc` of the Taylor polynomials of
  `sin(pu)/u` and `cos(pu)` in `S`, and the bounds `d0` and `dc` of `|Ps - Taylor|` and
  `|Pc - Taylor|` on `[0, tcpB²]`, which `interval` proves with sum-of-squares certificates from
  FloatLib's `scripts/coeff_cert.py` (run with the repository's `.venv` Python);
* the pieces of `[0, tcpB²]` on which the analysis of `Mathri.Tan.tcpPieceOK` (replicated here in
  exact rationals) meets the budget of the axiom's margin `2^-47`;
* the perfect hash with the fewest slots (`small_hash`).
"""
import os
import re
import sys
from fractions import Fraction as F
from math import factorial

from exhash import find as exhash
from leanmod import as_module
from gen_sinf_cr import (ROOT, SCPE, array, chk, estrin_coeffs, near_list, peval, pi_bounds, rat,
                         sos, taylor, word)

TCPB = F(50782, 100000)
N_TAYLOR = 11
NC_TAYLOR = 10
NEAR_PART = 90          # listed inputs per evaluation module (memory)
MODES = [('nearest', 'RN'), ('nearestAway', 'RA'), ('down', 'RD'), ('up', 'RU'), ('towardZero', 'RZ'),
         ('away', 'AW')]
PCW = [0x3ff0000000000000, 0xbff3bd3cc9be45de, 0x3fd03c1f081b5aa7, 0xbf955d3c7e3c891c,
       0x3f4e1f5068293681, 0xbefa6d1ebdfdf00f, 0x3e9f9cbca48404dd, 0xbe3b240bd1c9e9f0]


def small_hash(keys, limit=1 << 18):
    """The `ExHash` with the fewest slots among the odd multipliers below `limit`, tried in order,
    and `tools/exhash.py`'s: a multiplier of a few bits often separates the keys in half the
    slots that a random one needs (tanf: 2048 instead of 4096; no multiplier gives 1024)."""
    em, eb = exhash(keys)
    for bits in range(max(1, (len(keys) - 1).bit_length()), eb):
        sh = 32 - bits
        for m in range(1, limit, 2):
            if len({((k * m) & 0xFFFFFFFF) >> sh for k in keys}) == len(keys):
                return m, bits
    return em, eb


def parse(c: str):
    T = [[int(t, 16) for t in array(c, f'mathri_cellpoly_tanf_T{i}')] for i in range(4)]
    assert all(len(t) == 256 for t in T)
    C = estrin_coeffs(c, 'a')
    PC = estrin_coeffs(c, 'c')
    assert [word(x) for x in PC] == PCW, 'Pc is not Mathri.Tan.tcpPC'
    EX = [int(t, 16) for t in array(c, 'mathri_cellpoly_tanf_EX')]
    EZ = [float.fromhex(t) for t in array(c, 'mathri_cellpoly_tanf_EZ')]
    assert len(EX) == len(EZ)
    pos = {}
    for w, z in zip(EX, EZ):
        a, za = (w & 0x7fffffff, -z if w >> 31 else z)
        assert pos.get(a, za) == za, hex(w)
        pos[a] = za
    neg = {w & 0x7fffffff for w in EX if w >> 31}
    assert neg == set(pos), 'the exceptions come in both signs'
    return T, C, sorted(pos.items())


def taylor_c(p: F, N: int) -> list[F]:
    """The coefficients in `S` of `Σ_{j ≤ N} (-1)^j p^(2j)/(2j)! S^j`."""
    return [F((-1) ** j) * p ** (2 * j) / factorial(2 * j) for j in range(N + 1)]


def rem_s(p: F, N: int) -> F:
    return abs(p) ** (2 * N + 3) * TCPB ** (2 * N + 2) / factorial(2 * N + 3)


def dc_of(p: F, ep: F, Nc: int, dc: F) -> F:
    return dc + (abs(p) * TCPB) ** (2 * Nc + 2) / factorial(2 * Nc + 2) + ep * TCPB


def piece_ok(cq, pc, p, ep, N, d0, d1, Nc, dc, s0: F, s1: F) -> bool:
    lo, hi, E, ok = chk(s0, s1, cq)
    clo, chi, cE, cok = chk(s0, s1, pc)
    if not (ok and cok and s0 >= 0 and lo > 0 and clo > 0 and hi + E <= 2 ** 60
            and chi + cE <= 2 ** 60):
        return False
    ks = E / lo + SCPE * (1 + E / lo)
    D = d0 + max(d1 * s0, d1 * s1) + rem_s(p, N) + ep
    if D < 0:
        return False
    ds = D / lo
    Dc = dc_of(p, ep, Nc, dc)
    if not (ds < 1 and Dc >= 0):
        return False
    r = F(7, 2 ** 53)
    a_s = r + (ds + ks) / (1 - ds) * (1 + r) + F(1, 2 ** 160)
    a_c = F(1, 2 ** 50) + (cE + Dc) / F(68, 100)
    mx = max(a_s, a_c)
    if not mx < 1:
        return False
    e1 = (a_s + a_c) / (1 - mx)
    return e1 + SCPE * (1 + e1) <= F(1, 2 ** 47) - F(1, 2 ** 60)


def bound(cs: list[F], tay: list[F], B2: F):
    """`|cs - tay|` on `[0, B2]`: the difference, its rounding to multiples of `2^-120` with a
    certified bound `c1`, and the bound `c2` of the rest."""
    n = len(tay)
    diff = [(cs[i] if i < len(cs) else 0) - tay[i] for i in range(n)]
    grid = 4096
    dmax = max(abs(peval(diff, B2 * i / grid)) for i in range(grid + 1))
    rd = [F(round(d * 2 ** 120), 2 ** 120) for d in diff]
    c1 = F(int(dmax * F(1001, 1000) * 2 ** 64) + 1, 2 ** 64)
    c2 = F(1, 2 ** 110)
    assert sum(abs(d - r) for d, r in zip(diff, rd)) < c2
    lower, upper = sos(rd, B2, c1)
    return diff, rd, c1, c2, lower, upper


def main() -> None:
    src = sys.argv[1] if len(sys.argv) > 1 else os.path.join(ROOT, 'tools', 'cellpoly', 'generated',
                                                            'tanf.c')
    with open(src, encoding='utf-8') as h:
        T, C, exc = parse(h.read())
    cq = [F(c) for c in C]
    pc = [F(struct_double(w)) for w in PCW]
    lo270, hi270 = pi_bounds()
    p = F(round(lo270 / 2 * 2 ** 100), 2 ** 100)
    ep = max(hi270 / 2 - p, p - lo270 / 2)
    ep = F(int(ep * 2 ** 110) + 1, 2 ** 110)
    N, Nc = N_TAYLOR, NC_TAYLOR
    B2 = TCPB ** 2
    diff, rd, c1, c2, lower, upper = bound(cq, taylor(p, N), B2)
    cdiff, crd, cc1, cc2, clower, cupper = bound(pc, taylor_c(p, Nc), B2)
    d0, d1, dc = c1 + c2, F(0), cc1 + cc2
    pts = [F(0)]
    steps = 256
    i = 0
    while i < steps:
        j = i + 1
        if not piece_ok(cq, pc, p, ep, N, d0, d1, Nc, dc, B2 * i / steps, B2 * j / steps):
            raise SystemExit(f'piece [{i}, {j}]/{steps} fails: refine the grid or the bound')
        while j < steps and piece_ok(cq, pc, p, ep, N, d0, d1, Nc, dc, B2 * i / steps,
                                     B2 * (j + 1) / steps):
            j += 1
        pts.append(B2 * j / steps)
        i = j
    print(f'{len(pts) - 1} pieces, {len(exc)} exceptions', file=sys.stderr)
    write(T, C, exc, cq, pc, p, ep, N, Nc, d0, d1, dc, pts, B2,
          (diff, rd, c1, c2, lower, upper), (cdiff, crd, cc1, cc2, clower, cupper))


def struct_double(w: int) -> float:
    import struct
    return struct.unpack('<d', struct.pack('<Q', w))[0]


def poly_thm(name: str, horner: str, taylor_t: str, bnd: str, B2: F, b) -> str:
    diff, rd, c1, c2, lower, upper = b
    mono = ' + '.join(f'{rat(di, "ℝ")} * S ^ {i}' for i, di in enumerate(rd))
    mono2 = ' + '.join(f'{rat(d - r, "ℝ")} * S ^ {i}' for i, (d, r) in enumerate(zip(diff, rd)))
    monox = mono.replace('S ^', 'x ^')
    return f"""/-- The difference rounded to multiples of `2^-120`, by its sum-of-squares certificates. -/
theorem {name}R : ∀ x ∈ Set.Icc (0 : ℝ) {rat(B2, "ℝ")}, |{monox}| ≤ {rat(c1, "ℝ")} := by
  interval (lower := [{', '.join(map(str, lower))}])
    (upper := [{', '.join(map(str, upper))}])

theorem {name} : ∀ S : ℝ, 0 ≤ S → S ≤ (tcpB : ℝ) ^ 2 →
    |scpHornR S ({horner}.map (fun c : ℚ => (c : ℝ))) - {taylor_t} S| ≤ {bnd} := by
  intro S h0 h1
  have hS : S ∈ Set.Icc (0 : ℝ) {rat(B2, "ℝ")} := ⟨h0, by
    have h2 := h1; simp only [tcpB] at h2; push_cast at h2; norm_num at h2; exact h2⟩
  have e : scpHornR S ({horner}.map (fun c : ℚ => (c : ℝ))) - {taylor_t} S =
      ({mono}) +
      ({mono2}) := by
    simp only [{horner}, acc, List.map, scpHornR, {taylor_t.split()[0]}, Finset.sum_range_succ,
      Finset.sum_range_zero, Nat.factorial]
    push_cast
    ring
  have k2 : |{mono2}| ≤ {rat(c2, "ℝ")} := by
    clear e
    interval
  have hd : ({bnd} : ℝ) = {rat(c1, "ℝ")} + {rat(c2, "ℝ")} := by
    simp only [acc]; push_cast; ring
  rw [e, hd]
  exact (abs_add_le _ _).trans (add_le_add ({name}R S hS) k2)
"""


def write(T, C, exc, cq, pc, p, ep, N, Nc, d0, d1, dc, pts, B2, bs, bc) -> None:
    base = 'Mathri.Tan.F32.CR.CellPoly'
    mod = f'{base}.Gen'
    ddir = os.path.join(ROOT, 'Mathri', 'Tan', 'F32', 'CR', 'CellPoly')
    head = 'Generated by `tools/gen_tanf_cr.py` from `tools/cellpoly/generated/tanf.c`; do not edit.'
    cs = ', '.join(rat(q) for q in cq)
    pcs = ', '.join(rat(q) for q in pc)
    words = ', '.join(f'0x{word(c):016x}' for c in C)
    tabs = '\n'.join(
        f'  T{i} := [\n    ' + ',\n    '.join(', '.join(f'0x{v:08x}#64' for v in T[i][k:k + 6])
                                           for k in range(0, 256, 6)) + ']' for i in range(4))
    ex = ',\n  '.join(f'(0x{w:08x}, 0x{word(z):016x})' for w, z in exc)
    hm, hb = small_hash([w for w, _ in exc]) if exc else (1, 1)
    # the tables of `cpKeys` and `cpVals`, as literals: the kernel builds each once (`hK`, `hV`)
    slot = lambda k: ((k * hm) & 0xFFFFFFFF) >> (32 - hb)
    K = [exc[0][0] if exc else 0] * (1 << hb)
    V = [0] * (1 << hb)
    for w, z in reversed(exc):
        K[slot(w)] = w
        V[slot(w)] = word(z)
    klit = ',\n    '.join(', '.join(f'0x{k:08x}#32' for k in K[i:i + 8]) for i in range(0, len(K), 8))
    vlit = ',\n    '.join(', '.join(f'0x{v:016x}#64' for v in V[i:i + 4]) for i in range(0, len(V), 4))
    pl = sorted((slot(w), w) for w, _ in exc)
    plit = ',\n    '.join(', '.join(f'(0x{w:08x}#32, {i})' for i, w in pl[k:k + 4]) for k in range(0, len(pl), 4))
    acc = f'⟨{rat(p)}, {rat(ep)}, {N}, {rat(d0)}, {rat(d1)}, {Nc}, {rat(dc)}⟩'
    rest = ', '.join(rat(q) for q in pts[1:])
    near = 'Mathri.TMD.tanfCellNear'
    old = 'Mathri.Tan.F32.Inst.cr'
    unfold = (f'tcpKerM, tcpTailM, scpEstM, tcpRedM, scpRedA, tcpPHU, crPHFM, crPHW, {base}.Data.W,\n'
              f'    {base}.Data.E, wcpBig, wcp2m6, tcpPC, scpC, wcpMK, wcpM1, wcpM2, wcpM3,\n'
              f'    wcpC30h, wcpHalf, Mathri.Tan.wC30')
    nl = list(near_list('Tan', 'tanf').items())
    parts = [nl[i:i + NEAR_PART] for i in range(0, len(nl), NEAR_PART)]
    nearDefs = '\n\n'.join(
        f'/-- Listed inputs {k * NEAR_PART}… of `Mathri.TMD.tanfCellNear`. -/\n'
        f'def N{k} : List (ℕ × ℕ) := [\n  '
        + ',\n  '.join(', '.join(f'(0x{w:08x}, {n})' for w, n in ch[i:i + 4]) for i in range(0, len(ch), 4))
        + ']' for k, ch in enumerate(parts))
    files = {}
    files['Data'] = f"""/-
{head}

The words of the CellPoly `mathri_tanf_cr` (docs/cellpoly.md, docs/tanf.md): the coefficients of
`Ps(S)`, `S = u²`, the Payne–Hanek tables, the exceptions (by the word of `|x|`) and the listed
inputs in chunks (`N0`, …); and the
rationals of its proof: the coefficients of `Ps` and `Pc` exactly, `π/2`, the bounds of
`|Ps - Taylor|` and `|Pc - Taylor|`, the pieces of `[0, tcpB²]`.
-/
import Mathri.Tan.F32.CR.CellPoly.Core
import Mathri.Tan.F32.CR.CellPoly.Fn

namespace {base}.Data

open Mathri.Sin Mathri.Tan

/-- The words of the coefficients of `Ps`. -/
def cs : List ℕ := [{words}]

def W : TcpWords where
  cs := cs
{tabs}

/-- The exceptions: the word of `|x|` and that of the binary64 `z` (for `x > 0`) whose rounding,
with the sign of `x`, is returned. -/
def E : List (ℕ × ℕ) := [
  {ex}]

{nearDefs}

/-- The coefficients of `Ps`, exactly. -/
def cq : List ℚ := [{cs}]

/-- The coefficients of `Pc` (`Mathri.Tan.tcpPC`), exactly. -/
def pc : List ℚ := [{pcs}]

/-- `π/2`, the Taylor polynomials' degrees and the bounds of `|Ps - Taylor|`, `|Pc - Taylor|`. -/
def acc : TcpAcc := {acc}

/-- The ends of the pieces of `[0, tcpB²]`. -/
def rest : List ℚ := [{rest}]
"""
    files['HashData'] = f"""/-
{head}

The perfect hash of the exceptions of the CellPoly `mathri_tanf_cr` and its tables, as literals
(checked in `{base}.CertKeys`, `{base}.CertVals`, `{base}.CertHash`).
-/
import Mathri.IR.ExHash

namespace {base}.HashData

/-- The perfect hash of the exceptions' words: the fewest slots (`small_hash` of the script). -/
def H : Mathri.IR.ExHash := ⟨0x{hm:08x}#32, {hb}⟩

/-- The keys by slot (`Mathri.CellPoly.cpKeys H E`). -/
def K : List (BitVec 32) := [
    {klit}]

/-- The words of the `z` by slot (`Mathri.CellPoly.cpVals H E`). -/
def V : List (BitVec 64) := [
    {vlit}]

/-- Every key with its slot, in the order of the slots (`Mathri.CellPoly.cpHashLin`). -/
def P : List (BitVec 32 × ℕ) := [
    {plit}]
"""
    for nm, lhs, rhs, what in (('CertKeys', 'cpKeys', 'K', 'keys'), ('CertVals', 'cpVals', 'V', 'words of the `z`')):
        files[nm] = f"""/-
{head}

The {what} by slot of the CellPoly `mathri_tanf_cr`'s perfect hash are the literal table
`{base}.HashData.{rhs}`, by evaluation in the kernel.
-/
import Mathri.F32.CellPoly
import {base}.Data
import {base}.HashData

namespace {base}.{nm}

open Mathri.CellPoly

set_option maxRecDepth 100000 in
theorem eq : {lhs} {base}.HashData.H {base}.Data.E = {base}.HashData.{rhs} := by decide +kernel
"""
    files['CertHash'] = f"""/-
{head}

The check of the CellPoly `mathri_tanf_cr`'s perfect hash (`Mathri.CellPoly.cpHashOK`), on its
literal tables in one pass (`Mathri.CellPoly.cpHashOK_of_lin`).
-/
import Mathri.Tan.F32.CR.CellPoly.Hash
import {base}.CertKeys
import {base}.CertVals

namespace {base}.CertHash

open Mathri.CellPoly {base}.HashData

set_option maxRecDepth 100000 in
theorem ok : cpHashOK H {base}.Data.E = true :=
  cpHashOK_of_lin (P := P) {base}.CertKeys.eq {base}.CertVals.eq (by decide +kernel)
"""
    files['Cert'] = f"""/-
{head}

The exceptions of the CellPoly `mathri_tanf_cr`: each `z` lies strictly inside the cell listed by
`Mathri.TMD.tanf_cell`, with the sign of the kernel's result (`Mathri.Tan.tcpExcOK`).
-/
import Mathri.Tan.F32.CR.CellPoly.Spec
import Mathri.Tan.F32.CR.CellPoly.TMD
import {base}.Data
import FloatLib.Tactic.FloatDecide

namespace {base}.Cert

open Mathri.Sin Mathri.Tan Mathri.F64 Mathri.CellPoly

set_option maxRecDepth 100000 in
theorem excOK : tcpExcOK {base}.Data.W {base}.Data.E {near} = true := by
  float_decide [tcpExcOK, {near}, {unfold}]
"""
    for mode, tag in MODES:
        for k in range(len(parts)):
            files[f'Cert{tag}{k}'] = f"""/-
{head}

Listed inputs {k * NEAR_PART}… of `Mathri.TMD.tanf_cell` in the mode `.{mode}`, by evaluation of the
kernel at `x` and `-x` (`Mathri.Tan.tcpNearOK`).
-/
import Mathri.Tan.F32.CR.CellPoly.Spec
import {base}.Data
import FloatLib.Tactic.FloatDecide

namespace {base}.Cert{tag}{k}

open Mathri.Sin Mathri.Tan Mathri.F64 Mathri.CellPoly

set_option maxRecDepth 100000 in
theorem ok : tcpNearOK .{mode} {base}.Data.W {base}.Data.E {base}.Data.N{k} = true := by
  float_decide [tcpNearOK, scpCellO, scpHasExc, {base}.Data.N{k}, {unfold}]
"""
    certImports = '\n'.join(f'import {base}.Cert{t}{k}' for _, t in MODES for k in range(len(parts)))
    def chain(t):
        e = f'{base}.Cert{t}0.ok'
        for k in range(1, len(parts)):
            e = f'(tcpNearOK_append {e} {base}.Cert{t}{k}.ok)'
        return e
    nearArms = '\n'.join(f'    | .{m} => {chain(t)}' for m, t in MODES)
    polyS = poly_thm('poly', 'cq', 'scpTaylor acc.p acc.N', 'acc.d0 + acc.d1 * S', B2, bs)
    polyC = poly_thm('polyc', 'pc', 'tcpTaylorC acc.p acc.Nc', 'acc.dc', B2, bc)
    files['Gen'] = f"""/-
{head}

The CellPoly `mathri_tanf_cr` (docs/cellpoly.md, docs/tanf.md): the binary32 `tan` from one odd
polynomial and one fixed even polynomial in the reduced argument and one division, correctly
rounded in every rounding mode under `Mathri.TMD.tanf_cell` (`Mathri.Tan.F32.CR.CellPoly.Spec`).
The words are in `{base}.Data`, the exceptions are checked in `{base}.Cert`; the kernel checks
every word (`TcpOK`).
-/
import Mathri.Tan.F32.CR.CellPoly.Spec
import Mathri.Tan.F32.CR.CellPoly.Poly
import Mathri.Sin.F32.CR.CellPoly.Dual
import Mathri.Tan.F32.Inst
import Mathri.Tan.F32.CR.CellPoly.TMD
import {base}.Data
import {base}.Cert
import {base}.HashData
import {base}.CertHash
{certImports}
import Mathri.Real.PiBounds
import FloatLib.Tactic.Interval

namespace {mod}

open Mathri.Sin Mathri.Tan Mathri.F64 Mathri.CellPoly {base}.Data {base}.HashData

theorem hashOK : cpHashOK H E = true := {base}.CertHash.ok

set_option maxRecDepth 100000 in
theorem rows : ∀ b, 147 ≤ b → b ≤ 254 →
    crRowOK Mathri.Real.piLo270 Mathri.Real.piHi270 W.T0 W.T1 W.T2 W.T3 b = true := by
  have h : (List.range' 147 108).all
      (crRowOK Mathri.Real.piLo270 Mathri.Real.piHi270 W.T0 W.T1 W.T2 W.T3) = true := by
    decide +kernel
  intro b h1 h2
  exact List.all_eq_true.1 h b (List.mem_range'_1.2 ⟨h1, by omega⟩)

theorem pi : |Real.pi / 2 - (acc.p : ℝ)| ≤ acc.ep := by
  have h1 := Mathri.Real.piLo270_lt
  have h2 := Mathri.Real.lt_piHi270
  have k1 : ((2 * (acc.p - acc.ep) : ℚ) : ℝ) ≤ (Mathri.Real.piLo270 : ℝ) :=
    Rat.cast_le.2 (by decide +kernel)
  have k2 : (Mathri.Real.piHi270 : ℝ) ≤ ((2 * (acc.p + acc.ep) : ℚ) : ℝ) :=
    Rat.cast_le.2 (by decide +kernel)
  push_cast at k1 k2
  rw [abs_le]
  constructor <;> linarith only [h1, h2, k1, k2]

{polyS}
{polyC}
set_option maxRecDepth 100000 in
theorem dec : scpDecOK cs cq = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem decc : scpDecOK tcpPC pc = true := by decide +kernel

set_option maxRecDepth 10000000 in
theorem pieces : tcpPiecesOK cq pc acc (0 :: rest) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem lens : W.T0.length = 256 ∧ W.T1.length = 256 ∧ W.T2.length = 256 ∧ W.T3.length = 256 := by
  decide +kernel

theorem ker : TcpKerOK W cq pc acc 0 rest where
  l0 := lens.1
  l1 := lens.2.1
  l2 := lens.2.2.1
  l3 := lens.2.2.2
  rows := rows
  dec := scpDec_spec _ _ dec
  decc := scpDec_spec _ _ decc
  pi := pi
  poly := poly
  polyc := polyc
  restNe := by simp [rest]
  pieces := pieces
  b0 := rfl
  last := by simp only [rest, tcpB, List.getLast]; norm_num

set_option maxRecDepth 100000 in
/-- The listed inputs, in the chunks of `CertRN0` … -/
theorem near_split : {near} = {' ++ '.join(f'N{k}' for k in range(len(parts)))} := by
  decide +kernel

theorem ok : TcpOK W E H {near} cq pc acc 0 rest where
  ker := ker
  hash := hashOK
  excOK := {base}.Cert.excOK
  nearOK m := near_split ▸ match m with
{nearArms}

/-- The axiom in the form of `TcpCell`. -/
theorem cell : TcpCell {near} := fun x hx h => Mathri.TMD.tanf_cell x hx h

/-- The CellPoly program alone. -/
def fn : Mathri.IR.Fn1 := tcpFn W E H "mathri_tanf_cell"

/-- **The CellPoly program is correctly rounded in every rounding mode**, under
`Mathri.TMD.tanf_cell`. -/
theorem spec (m : Mathri.IR.Mode) : TanSpec32RM m (fn.runM m) := by
  have e : fn.runM m = tcpF m W E := funext fun x => tcpFn_runM m W hashOK _ x
  rw [e]
  exact tcpF_tan ok cell m

/-- `mathri_tanf_cr`: the current program (`{old}`) in round-to-nearest-even, the CellPoly
program in the other modes (`Mathri.CellPoly.dualFn`). -/
def dual : Mathri.IR.Fn1 := dualFn "mathri_tanf_cr" {old}.fn fn

/-- **`mathri_tanf_cr` is correctly rounded in every rounding mode**: in round-to-nearest-even by
the current program's proof, in the others by the CellPoly one (under `Mathri.TMD.tanf_cell`). -/
theorem dual_spec (m : Mathri.IR.Mode) : TanSpec32RM m (dual.runM m) :=
  dualFn_spec _ _ _ (fun m g => TanSpec32RM m g) (tanSpecRM_of_CR ok {old}.sound)
    (fun m _ => spec m) m

/-- `mathri_tanf_cr` in round-to-nearest, as the family promises. -/
def cr : CertifiedTanCR where
  fn := dual
  theorem_ := "{mod}.cr"
  sound := (funext dual.runM_nearest : dual.runM .nearest = dual.run) ▸
    tanSpecCR_of_RM ok (dual_spec .nearest)
"""
    for name, text in files.items():
        with open(os.path.join(ddir, f'{name}.lean'), 'w', encoding='utf-8', newline='\n') as h:
            h.write(as_module(text, private_imports=r'FloatLib\.Tactic\..*'))


if __name__ == '__main__':
    main()
