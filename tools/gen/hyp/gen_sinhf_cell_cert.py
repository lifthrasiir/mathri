#!/usr/bin/env python3
"""Write the kernel certificates of the axioms of the CellPoly sinhf, coshf and tanhf
(Mathri.TMD.sinhf_cell, coshf_cell, tanhf_cell; Mathri/Sinh/F32/CR/CellPoly/TMD.lean).

The axioms ask that F(x) widened by 2^-48 F(x) lie inside one cell of the 25-bit grid (binary32's
numbers and their midpoints), for every binary32 x with 2^-12 <= x below the overflow threshold
(below 10 for tanh), unless x is listed with its cell. The regions are those of
tools/gen/hyp/gen_sinhf_cert.py and tools/gen/hyp/gen_tanhf_cert.py, from 2^-12: x = (2^23 + J) 2^(e-23),
-12 <= e <= 6 (3 for tanh), k = e + 13, J = 0, 1, .... Each region is checked twice with the margin
4097 2^-60 (just above 2^-48): against the midpoints of binary32 (pt = false, `RegionH.good`,
`RegionT.good`), and against its numbers (pt = true, the twin `twinH`, `twinT`; `RegionH.far`,
`RegionT.far`), with the same constants and their own excepted lanes. A lane either check flags is
listed (a hard lane of both regions) or is checked alone with the same margin (`laneH`, `laneT`).

The listed inputs are checked one by one (CellPoly/NearCert.lean): x = n 2^-48, an enclosure of
2^170 e^x (e^(2x) for tanh) by `Mathri.F32.expOK`, and the function of its ends strictly inside the
listed cell (`Mathri.Sinh.F32.CR.CellPoly.nearOK`).

Usage: python tools/gen/hyp/gen_sinhf_cell_cert.py [--cache DIR] [--index | --near | REGION...]
  With no argument, writes every module: CellPoly/Cert/*.lean, CellPoly/TanhCert/*.lean, their
  indexes CellPoly/Cert.lean and CellPoly/TanhCert.lean, and CellPoly/NearCert.lean, checking every
  region with the kernel's arithmetic first; --index writes only the indexes, --near only NearCert;
  REGION (e.g. Sinh-12, Tanh3) writes only that region's module. --cache DIR keeps the excepted
  lanes of each region (several minutes each) between runs.
"""
import json
import math
import os
import re
import sys
from decimal import Decimal
from fractions import Fraction

import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
from lanescale import L, N, P, enc, ename, lst
import lanehyp
import lanetanh
from leanmod import as_module

# The lemmas these modules use only themselves (see `as_module`).
PRIVATE = r'check_\d+|checkP_\d+'

KC, MC = 4097, 60      # the margin 4097·2^-60 = (1 + 2^-12)·2^-48
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../..")
BASE = os.path.join(ROOT, "Mathri", "Sinh", "F32", "CR", "CellPoly")
NS = "Mathri.Sinh.F32.CR.CellPoly"
EMIN = -12             # x >= 2^-12
KMIN = EMIN + 13       # the old numbering k = e + 13 of the regions

# sinh and cosh
EMAX_H = 6
JMAX = 0x32d4fc        # the last word below the overflow threshold, 0x42b2d4fc, has e = 6
PART_H = 32            # blocks per kernel check
FUNCS = {
    # name: (sg, Q, W)
    "Sinh": (False, P + 13, 2 * P + 17),
    "Cosh": (True, P + 2, 2 * P + 6),
}

# tanh
EMAX_T = 3
JEND = 0x200000        # x < 10: the words below 0x41200000 have J < 2^21 for e = 3
PART_T = 16
QT = P + 16
WT = P + 1 + QT + 9
LS = {e: 16 if e <= -6 else 15 if e <= -3 else 14 if e <= 0 else 13 for e in range(EMIN, EMAX_T + 1)}

# the listed inputs
NEAR_P = 170           # `nearP`
EXP_Q = 176            # `Mathri.F32.expQ`
EXP_BASE_LO = 2 ** 176 + 2 ** 128 + 2 ** 79 + 2 ** 32 // 6   # `Mathri.F32.expBaseLo`


def near_list(fn):
    src = open(os.path.join(BASE, "TMD.lean"), encoding="utf-8").read()
    tag = f"{fn.lower()}fCellNear"
    body = re.search(rf"^-- BEGIN {tag}$(.*?)^-- END {tag}$", src, re.M | re.S).group(1)
    return [(int(a, 16), int(b)) for a, b in re.findall(r"\((0x[0-9a-f]+), (\d+)\)", body)]


def word_of(e, J):
    return (e + 127 << 23) + J


class Cache:
    def __init__(self, path):
        self.path = path
        if path:
            os.makedirs(path, exist_ok=True)

    def get(self, name, compute):
        if not self.path:
            return compute()
        f = os.path.join(self.path, name + ".json")
        if os.path.exists(f):
            return [tuple(x) for x in json.load(open(f))]
        v = compute()
        json.dump(v, open(f, "w"))
        return v


def region_parts(nb, part):
    return [(b0, min(part, nb - b0)) for b0 in range(0, nb, part)]


def ok_theorem(name, twin, parts, check):
    arms = " | ".join("rfl" for _ in parts)
    cases = "\n".join(f"    · exact {check}_{i}" for i in range(len(parts)))
    reg = f"({twin} region excP)" if twin else "region"
    unf = f"{twin}, region" if twin else "region"
    return f"""theorem {name} : {reg}.OK where
  cover := by decide +kernel
  parts := by
    intro p hp
    simp only [{unf}, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with {arms}
{cases}
  exc := by decide +kernel
"""


def write(path, text):
    open(path, "w", encoding="utf-8", newline="\n").write(as_module(text, private=PRIVATE))


# --------------------------------------------------------------------------------------------
# sinh and cosh

def hyp_data(fn, e):
    sg = FUNCS[fn][0]
    x0 = Decimal(2) ** e
    h = Decimal(2) ** (e - 23)
    g = (x0.exp() + (-x0).exp()) / 2 if sg else (x0.exp() - (-x0).exp()) / 2
    t = math.floor(float(g.ln() / Decimal(2).ln()))
    while Decimal(2) ** t > g:
        t -= 1
    while Decimal(2) ** (t + 1) <= g:
        t += 1
    E0 = 150 + t
    A = enc(x0, 149 - E0)
    B = enc(-x0, 149 - E0)
    cs = [enc(h * (1 << i)) for i in range(L)]
    ds = [enc(-h * (1 << i)) for i in range(L)]
    R = enc(h * N)
    S = enc(-h * N)
    nb = 128 if e < EMAX_H else -(-(JMAX + 1) // N)
    return dict(fn=fn, e=e, k=e + 13, sg=sg, cs=cs, ds=ds, R=R, S=S, st0=(A[0], A[1], B[0], B[1], E0),
                kn=max(149 - E0, 0), kp=max(E0 - 149, 0), nb=nb)


HEADER_H = """/-
Generated by tools/gen/hyp/gen_sinhf_cell_cert.py: {what}
-/
import Mathri.F32.ExpEnc
import Mathri.F32.LaneHyp
import Mathri.Sinh.F32.CR.CellPoly.Twin

namespace {ns}.Cert.{name}

open Mathri.LaneGeo Mathri.F32 {ns}

set_option maxRecDepth 100000
"""


def emit_hyp(d, exc, excP, hard):
    fn, e, k = d["fn"], d["e"], d["k"]
    sg, Q, W = FUNCS[fn]
    name = f"{fn}{ename(e)}"
    op = "+" if sg else "-"
    what = (f"the lanes of `x = (2^23 + J)·2^({e - 23})`, `{fn.lower()} x = (A·ρ^J {op} B·τ^J)·2^({d['st0'][4]}-150)`, "
            f"`ρ = e^(2^({e - 23}))`, `τ = 1/ρ`, against the midpoints and the numbers of binary32.")
    out = [HEADER_H.format(name=name, what=what, ns=NS)]
    out.append(f"/-- The lanes' parameters. -/\ndef cfg : HCfg := ⟨{W}, {P}, {Q}, {KC}, {MC}, "
               f"{'true' if sg else 'false'}, false⟩\n")
    for nm, xs in (("cLo", [x[0] for x in d["cs"]]), ("cHi", [x[1] for x in d["cs"]]),
                   ("dLo", [x[0] for x in d["ds"]]), ("dHi", [x[1] for x in d["ds"]])):
        out.append(f"def {nm} : List ℕ := {lst(xs)}\n")
    aLo, aHi, bLo, bHi, E0 = d["st0"]
    out.append(f"def st0 : HSt := ⟨{aLo}, {aHi}, {bLo}, {bHi}, {E0}⟩\n")
    out.append(f"def rLo : ℕ := {d['R'][0]}\n\ndef rHi : ℕ := {d['R'][1]}\n")
    out.append(f"def sLo : ℕ := {d['S'][0]}\n\ndef sHi : ℕ := {d['S'][1]}\n")
    out.append(f"/-- The excepted lanes of the midpoints, as (block, lane). -/\ndef exc : List (ℕ × ℕ) := "
               f"{lst(f'({b}, {l})' for b, l in exc)}\n")
    out.append(f"/-- The excepted lanes of the numbers, as (block, lane). -/\ndef excP : List (ℕ × ℕ) := "
               f"{lst(f'({b}, {l})' for b, l in excP)}\n")
    parts = region_parts(d["nb"], PART_H)
    out.append(f"""/-- The region of this module, against the midpoints. -/
def region : RegionH where
  C := cfg
  cLo := cLo
  cHi := cHi
  dLo := dLo
  dHi := dHi
  st0 := st0
  rLo := rLo
  rHi := rHi
  sLo := sLo
  sHi := sHi
  exc := exc
  Kx := {KC}
  Mx := {MC}
  hard := {lst(hard)}
  nb := {d['nb']}
  parts := {lst(f'({a}, {b})' for a, b in parts)}
""")
    n = 1 << (k + 12)
    out.append(f"theorem cs_ok : expListOK {P} {n} cLo cHi = true := by\n  decide +kernel\n")
    out.append(f"theorem ds_ok : expNListOK {P} {n} dLo dHi = true := by\n  decide +kernel\n")
    out.append(f"theorem r_ok : expOK {P} false {n << L} 0 0 rLo rHi = true := by\n  decide +kernel\n")
    out.append(f"theorem s_ok : expOK {P} true {n << L} 0 0 sLo sHi = true := by\n  decide +kernel\n")
    out.append(f"theorem a_ok : expOK {P} false {1 << (k + 35)} {d['kp']} {d['kn']} st0.aLo st0.aHi = true := by\n"
               f"  decide +kernel\n")
    out.append(f"theorem b_ok : expOK {P} true {1 << (k + 35)} {d['kp']} {d['kn']} st0.bLo st0.bHi = true := by\n"
               f"  decide +kernel\n")
    for i, (b0, nb) in enumerate(parts):
        out.append(f"theorem check_{i} : checkH cfg cLo cHi dLo dHi st0 rLo rHi sLo sHi exc {b0} {nb} = true := by\n"
                   f"  decide +kernel\n")
    for i, (b0, nb) in enumerate(parts):
        out.append(f"theorem checkP_{i} :\n    checkH {{ cfg with pt := true }} cLo cHi dLo dHi st0 rLo rHi sLo sHi excP {b0} {nb} = true := by\n"
                   f"  decide +kernel\n")
    out.append(ok_theorem("ok", None, parts, "check"))
    out.append(ok_theorem("okP", "twinH", parts, "checkP"))
    out.append(f"end {NS}.Cert.{name}\n")
    write(os.path.join(BASE, "Cert", name + ".lean"), "\n".join(out))
    return name


def index_hyp(names):
    mods = [names[(f, e)][0] for f in FUNCS for e in range(EMIN, EMAX_H + 1)]
    out = ["/-\nGenerated by tools/gen/hyp/gen_sinhf_cell_cert.py: every region of the certificates of "
           "`Mathri.TMD.sinhf_cell` and `coshf_cell`.\n-/"]
    out += [f"import {NS}.Cert.{m}" for m in mods]
    out += [f"import {NS}.TMD"]
    K = EMAX_H + 13
    out.append(f"""
namespace {NS}.Cert

open Mathri.LaneGeo Mathri.F32 {NS}

/-- A region of `x = (2^23 + J)·2^(k-36)` and the excepted lanes `excP` of its twin: their checks,
with the margin `{KC}·2^-{MC}`, and the constants `ρ = e^(2^(k-36))`, `τ = e^(-2^(k-36))`,
`A = e^(2^(k-13))·2^kn/2^kp` and `B = e^(-2^(k-13))·2^kn/2^kp`, with `E0 + kn = 149 + kp`. -/
structure HypOK (R : RegionH) (excP : List (ℕ × ℕ)) (sg : Bool) (k kp kn : ℕ) : Prop where
  ok : R.OK
  okP : (twinH R excP).OK
  parts : R.parts ≠ []
  P : R.C.P = {P}
  K : R.C.K = {KC}
  M : R.C.M = {MC}
  sg : R.C.sg = sg
  pt : R.C.pt = false
  Kx : R.Kx = {KC}
  Mx : R.Mx = {MC}
  len : R.cLo.length = {L}
  cs : expListOK {P} (2 ^ (k + 12)) R.cLo R.cHi = true
  ds : expNListOK {P} (2 ^ (k + 12)) R.dLo R.dHi = true
  r : expOK {P} false (2 ^ (k + {12 + L})) 0 0 R.rLo R.rHi = true
  s : expOK {P} true (2 ^ (k + {12 + L})) 0 0 R.sLo R.sHi = true
  a : expOK {P} false (2 ^ (k + 35)) kp kn R.st0.aLo R.st0.aHi = true
  b : expOK {P} true (2 ^ (k + 35)) kp kn R.st0.bLo R.st0.bHi = true
  E0 : R.st0.E + kn = 149 + kp
""")
    for fn in FUNCS:
        sg = FUNCS[fn][0]
        low = fn.lower()
        ds = [names[(fn, e)] for e in range(EMIN, EMAX_H + 1)]
        for field, typ, f in (("", "RegionH", lambda n, d: f"{n}.region"),
                              ("P", "List (ℕ × ℕ)", lambda n, d: f"{n}.excP"),
                              ("kp", "ℕ", lambda n, d: str(d["kp"])), ("kn", "ℕ", lambda n, d: str(d["kn"]))):
            what = {"": "The region", "P": "The excepted lanes of the twin of the region",
                    "kp": "The kp of the region", "kn": "The kn of the region"}[field]
            out.append(f"/-- {what} of `{low}` over `x = (2^23 + J)·2^(k-36)`, `{KMIN} ≤ k ≤ {K}`. -/\n"
                       f"def {low}{field} : ℕ → {typ}")
            out += [f"  | {d['k']} => {f(n, d)}" for n, d in ds]
            out.append(f"  | _ => {f(*ds[0])}\n")
        nbs = [0] * KMIN + [d["nb"] for _, d in ds]
        out.append(f"""/-- The regions of `{low}`: their checks, their blocks, and their hard lanes, which are listed. -/
theorem {low}_spec : ∀ k, {KMIN} ≤ k → k ≤ {K} →
    HypOK ({low} k) ({low}P k) {'true' if sg else 'false'} k ({low}kp k) ({low}kn k) ∧
    ({low} k).nb = {lst(nbs)}.getD k 0 ∧
    ∀ J ∈ ({low} k).hard, (Mathri.TMD.{low}fCellNear.lookup ((k + 114) * 2 ^ 23 + J)).isSome""")
        for k in range(KMIN):
            out.append(f"  | {k}, h, _ => absurd h (by omega)")
        for n, d in ds:
            out.append(f"  | {d['k']}, _, _ => ⟨⟨{n}.ok, {n}.okP, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, "
                       f"rfl, {n}.cs_ok, {n}.ds_ok, {n}.r_ok, {n}.s_ok, {n}.a_ok, {n}.b_ok, rfl⟩, rfl, "
                       f"by decide +kernel⟩")
        out.append(f"  | k + {K + 1}, _, h => absurd h (by omega)\n")
    out.append(f"end {NS}.Cert\n")
    write(os.path.join(BASE, "Cert.lean"), "\n".join(out))


def run_hyp(fn, e, cache):
    sg, Q, W = FUNCS[fn]
    d = hyp_data(fn, e)
    name = f"{fn}{ename(e)}"
    exc = cache.get(name + "-mid", lambda: lanehyp.simulate(d, W, Q, KC, MC, sg, False))
    excP = cache.get(name + "-pt", lambda: lanehyp.simulate(d, W, Q, KC, MC, sg, True))
    hard = []
    for w, _ in near_list(fn):
        J = w - word_of(e, 0)
        if 0 <= J < d["nb"] * N:
            hard.append(J)
    for pt, ex in ((False, exc), (True, excP)):
        for b, l in ex:
            J = b * N + l
            if J not in hard and not lanehyp.lane_ok(d, J, sg, KC, MC, pt):
                sys.exit(f"{name}: lane ({b}, {l}) fails alone ({'numbers' if pt else 'midpoints'}): "
                         f"an unlisted near input, word 0x{word_of(e, J):08x}")
    emit_hyp(d, exc, excP, hard)
    print(f"{name}: {d['nb']} blocks, {len(exc)} + {len(excP)} excepted, {len(hard)} listed",
          file=sys.stderr, flush=True)
    return name, d


# --------------------------------------------------------------------------------------------
# tanh

def shift(e):
    """`150 - E`: the lanes hold 2^P tanh x 2^sh, in [2^(P-1), 2^(P+2))."""
    return -e if e <= -2 else 2 if e == -1 else 1


def choose_d(e, Lb, sh):
    """The fewest powers D whose remainder `2p q^(D+1) d^(D+1)` stays below 2^(P-60) in lane units,
    at the region's first block (where it is largest)."""
    z0 = Decimal(2) ** e
    E = (2 * z0).exp()
    p = 1 / (1 + E)
    q = 1 - p
    dd = (Decimal(2) ** (e - 22 + Lb)).exp() - 1
    for D in range(1, 60):
        rem = 2 * p * (q * dd) ** (D + 1) * Decimal(2) ** (P + sh)
        if rem < Decimal(2) ** (P - 60):
            return D
    raise ValueError(e)


def tanh_data(e):
    Lb = LS[e]
    sh = shift(e)
    D = choose_d(e, Lb, sh)
    h = Decimal(2) ** (e - 23)
    z0 = Decimal(2) ** e
    cs = [enc(2 * h * (1 << i)) for i in range(Lb)]
    r = enc(2 * h * (1 << Lb))
    e0 = enc(2 * z0)
    nlanes = JEND if e == EMAX_T else 1 << 23
    nb = -(-nlanes // (1 << Lb))
    C = lanetanh.Cfg(WT, P, QT, KC, MC, D, 150 - sh, False)
    CP = lanetanh.Cfg(WT, P, QT, KC, MC, D, 150 - sh, True)
    return dict(e=e, k=e + 13, L=Lb, D=D, sh=sh, C=C, CP=CP, cs=cs, r=r, e0=e0, nb=nb, nlanes=nlanes)


HEADER_T = """/-
Generated by tools/gen/hyp/gen_sinhf_cell_cert.py: {what}
-/
import Mathri.F32.ExpEnc
import Mathri.F32.LaneTanh
import Mathri.Sinh.F32.CR.CellPoly.Twin

namespace {ns}.TanhCert.{name}

open Mathri.LaneGeo Mathri.F32 {ns}

set_option maxRecDepth 100000
"""


def emit_tanh(d, exc, excP, hard):
    e, k, Lb = d["e"], d["k"], d["L"]
    name = f"Tanh{ename(e)}"
    what = (f"the lanes of `x = 2^({e}) + J·2^({e - 23})`, `2^96·tanh x·2^{d['sh']}`, in blocks of `2^{Lb}`, "
            f"by `{d['D']}` powers of `e^(2jh) - 1`, against the midpoints and the numbers of binary32.")
    out = [HEADER_T.format(name=name, what=what, ns=NS)]
    out.append(f"/-- The lanes' parameters. -/\ndef cfg : TCfg := {d['C'].lean()}\n")
    out.append(f"/-- The enclosures of `2^96·e^(2^(i{e - 22:+d}))`. -/\ndef cs : List (ℕ × ℕ) := "
               f"{lst(f'({a}, {b})' for a, b in d['cs'])}\n")
    out.append(f"def e0 : ℕ × ℕ := ({d['e0'][0]}, {d['e0'][1]})\n")
    out.append(f"def r : ℕ × ℕ := ({d['r'][0]}, {d['r'][1]})\n")
    out.append(f"/-- The excepted lanes of the midpoints, as (block, lane). -/\ndef exc : List (ℕ × ℕ) := "
               f"{lst(f'({b}, {l})' for b, l in exc)}\n")
    out.append(f"/-- The excepted lanes of the numbers, as (block, lane). -/\ndef excP : List (ℕ × ℕ) := "
               f"{lst(f'({b}, {l})' for b, l in excP)}\n")
    parts = region_parts(d["nb"], PART_T)
    out.append(f"""/-- The region of this module, against the midpoints. -/
def region : RegionT where
  C := cfg
  cs := cs
  e0 := e0
  r := r
  exc := exc
  Kx := {KC}
  Mx := {MC}
  hard := {lst(hard)}
  nb := {d['nb']}
  parts := {lst(f'({a}, {b})' for a, b in parts)}
""")
    n = 1 << (k + 13)
    out.append(f"theorem cs_ok : expListOK {P} {n} (cs.map Prod.fst) (cs.map Prod.snd) = true := by\n"
               f"  decide +kernel\n")
    out.append(f"theorem r_ok : expOK {P} false {n << Lb} 0 0 r.1 r.2 = true := by\n  decide +kernel\n")
    out.append(f"theorem e0_ok : expOK {P} false {1 << (k + 36)} 0 0 e0.1 e0.2 = true := by\n"
               f"  decide +kernel\n")
    for i, (b0, nb) in enumerate(parts):
        out.append(f"theorem check_{i} : checkT cfg cs e0 r exc {b0} {nb} = true := by\n  decide +kernel\n")
    for i, (b0, nb) in enumerate(parts):
        out.append(f"theorem checkP_{i} : checkT {{ cfg with pt := true }} cs e0 r excP {b0} {nb} = true := by\n"
                   f"  decide +kernel\n")
    out.append(ok_theorem("ok", None, parts, "check"))
    out.append(ok_theorem("okP", "twinT", parts, "checkP"))
    out.append(f"end {NS}.TanhCert.{name}\n")
    write(os.path.join(BASE, "TanhCert", name + ".lean"), "\n".join(out))
    return name


def index_tanh(names):
    ds = [names[e] for e in range(EMIN, EMAX_T + 1)]
    K = EMAX_T + 13
    out = ["/-\nGenerated by tools/gen/hyp/gen_sinhf_cell_cert.py: every region of the certificates of "
           "`Mathri.TMD.tanhf_cell`.\n-/"]
    out += [f"import {NS}.TanhCert.{n}" for n, _ in ds]
    out += [f"import {NS}.TMD"]
    out.append(f"""
namespace {NS}.TanhCert

open Mathri.LaneGeo Mathri.F32 {NS}

/-- A region of `x = 2^(k-13) + J·2^(k-36)` and the excepted lanes `excP` of its twin: their checks,
with the margin `{KC}·2^-{MC}`, and the constants `e^(2^(k-35)·2^i)`, `e^(2^(k-35)·2^L)` and
`e^(2^(k-12))`. -/
structure TanhOK (R : RegionT) (excP : List (ℕ × ℕ)) (k : ℕ) : Prop where
  ok : R.OK
  okP : (twinT R excP).OK
  parts : R.parts ≠ []
  P : R.C.P = {P}
  K : R.C.K = {KC}
  M : R.C.M = {MC}
  pt : R.C.pt = false
  Kx : R.Kx = {KC}
  Mx : R.Mx = {MC}
  cs : expListOK {P} (2 ^ (k + 13)) (R.cs.map Prod.fst) (R.cs.map Prod.snd) = true
  r : expOK {P} false (2 ^ (k + 13) * 2 ^ R.cs.length) 0 0 R.r.1 R.r.2 = true
  e0 : expOK {P} false (2 ^ (k + 36)) 0 0 R.e0.1 R.e0.2 = true
""")
    for field, typ, f in (("", "RegionT", lambda n, d: f"{n}.region"),
                          ("P", "List (ℕ × ℕ)", lambda n, d: f"{n}.excP")):
        what = "The region" if not field else "The excepted lanes of the twin of the region"
        out.append(f"/-- {what} of `tanh` over `x = 2^(k-13) + J·2^(k-36)`, `{KMIN} ≤ k ≤ {K}`. -/\n"
                   f"def tanh{field} : ℕ → {typ}")
        out += [f"  | {d['k']} => {f(n, d)}" for n, d in ds]
        out.append(f"  | _ => {f(*ds[0])}\n")
    lanes = [0] * KMIN + [d["nb"] << d["L"] for _, d in ds]
    out.append(f"""/-- The regions of `tanh`: their checks, their lanes, and their hard lanes, which are listed. -/
theorem tanh_spec : ∀ k, {KMIN} ≤ k → k ≤ {K} →
    TanhOK (tanh k) (tanhP k) k ∧ (tanh k).nb * 2 ^ (tanh k).cs.length = {lst(lanes)}.getD k 0 ∧
    ∀ J ∈ (tanh k).hard, (Mathri.TMD.tanhfCellNear.lookup ((k + 114) * 2 ^ 23 + J)).isSome""")
    for k in range(KMIN):
        out.append(f"  | {k}, h, _ => absurd h (by omega)")
    for n, d in ds:
        out.append(f"  | {d['k']}, _, _ => ⟨⟨{n}.ok, {n}.okP, by decide, rfl, rfl, rfl, rfl, rfl, rfl, "
                   f"{n}.cs_ok, {n}.r_ok, {n}.e0_ok⟩, rfl, by decide +kernel⟩")
    out.append(f"  | k + {K + 1}, _, h => absurd h (by omega)\n")
    out.append(f"end {NS}.TanhCert\n")
    write(os.path.join(BASE, "TanhCert.lean"), "\n".join(out))


def run_tanh(e, cache):
    d = tanh_data(e)
    name = f"Tanh{ename(e)}"
    rows = lanetanh.pow_rows(d["C"], d["cs"])
    exc = cache.get(name + "-mid", lambda: lanetanh.simulate(d["C"], d["cs"], d["e0"], d["r"], d["nb"], rows))
    excP = cache.get(name + "-pt", lambda: lanetanh.simulate(d["CP"], d["cs"], d["e0"], d["r"], d["nb"], rows))
    hard = []
    for w, _ in near_list("Tanh"):
        J = w - word_of(e, 0)
        if 0 <= J < d["nlanes"]:
            hard.append(J)
    for C, ex in ((d["C"], exc), (d["CP"], excP)):
        for b, l in ex:
            J = (b << d["L"]) + l
            if J not in hard and not lanetanh.lane_ok(C, d["cs"], d["e0"], d["r"], J, KC, MC, rows):
                sys.exit(f"{name}: lane ({b}, {l}) fails alone ({'numbers' if C.pt else 'midpoints'}): "
                         f"an unlisted near input, word 0x{word_of(e, J):08x}")
    emit_tanh(d, exc, excP, hard)
    print(f"{name}: L={d['L']} D={d['D']}, {d['nb']} blocks, {len(exc)} + {len(excP)} excepted, "
          f"{len(hard)} listed", file=sys.stderr, flush=True)
    return name, d


# --------------------------------------------------------------------------------------------
# the listed inputs

def fl(Q, a, c):
    return (a * c) >> Q


def cl(Q, a, c):
    return (a * c + (1 << Q) - 1) >> Q


def pow_lo(Q, f, n, x, acc):
    for _ in range(f):
        acc = fl(Q, acc, x) if n % 2 == 1 else acc
        n //= 2
        x = fl(Q, x, x)
    return acc


def pow_hi(Q, f, n, x, acc):
    for _ in range(f):
        acc = cl(Q, acc, x) if n % 2 == 1 else acc
        n //= 2
        x = cl(Q, x, x)
    return acc


def exp_enc(n):
    """`lo, hi` that `expOK nearP false n 0 0 lo hi` accepts: 2^P e^(n 2^-48) rounded outward."""
    assert n < 1 << 64
    L0 = pow_lo(EXP_Q, 64, n, EXP_BASE_LO, 1 << EXP_Q)
    U0 = pow_hi(EXP_Q, 64, n, EXP_BASE_LO + 2, 1 << EXP_Q)
    lo = (L0 << NEAR_P) >> EXP_Q
    hi = -((-(U0 << NEAR_P)) >> EXP_Q)
    return lo, hi


def g25s(n):
    return n << 50 if n < 1 << 24 else ((1 << 24) + n % (1 << 24)) << (n // (1 << 24) + 49)


def near_check(fn, lo, hi, a, b):
    p = 1 << NEAR_P
    s = 1 << 200
    if lo < p:
        return False
    if fn == "Sinh":
        return a * (2 * lo * p) < (lo * lo - p * p) * s and (hi * hi - p * p) * s < b * (2 * hi * p)
    if fn == "Cosh":
        return a * (2 * lo * p) < (lo * lo + p * p) * s and (hi * hi + p * p) * s < b * (2 * hi * p)
    return a * (lo + p) < (lo - p) * s and (hi - p) * s < b * (hi + p)


def word_val(w):
    """The value of a positive normal binary32 word, as a `Fraction`."""
    E, F = w >> 23, w & 0x7fffff
    assert 0 < E < 255 and w >> 31 == 0
    return Fraction((1 << 23) + F) * Fraction(2) ** (E - 150)


def emit_near():
    out = ["""/-
Generated by tools/gen/hyp/gen_sinhf_cell_cert.py: the listed inputs of `Mathri.TMD.sinhf_cell`,
`coshf_cell` and `tanhf_cell`, each with `x = n·2^-48` and the enclosure of `2^170·e^x` (`e^(2x)` for
`tanh`), checked in their cells (`Mathri.Sinh.F32.CR.CellPoly.nearOK`).
-/
import Mathri.Sinh.F32.CR.CellPoly.NearDefs
import Mathri.Sinh.F32.CR.CellPoly.TMD
""", f"namespace {NS}.NearCert\n\nopen {NS}\n"]
    for i, fn in enumerate(("Sinh", "Cosh", "Tanh")):
        low = fn.lower()
        ts = []
        for w, c in near_list(fn):
            x = word_val(w) * (1 << 48)
            assert x.denominator == 1
            n = x.numerator
            lo, hi = exp_enc(2 * n if fn == "Tanh" else n)
            assert near_check(fn, lo, hi, g25s(c), g25s(c + 1)), (fn, hex(w))
            ts.append((w, c, n, lo, hi))
        out.append(f"/-- The listed inputs of `{low}`. -/\ndef {low}Near : List NearIn := [\n" +
                   ",\n".join(f"  ⟨0x{w:08x}, {c}, {n}, {lo}, {hi}⟩" for w, c, n, lo, hi in ts) + "]\n")
        out.append(f"theorem {low}Near_ok : {low}Near.all (nearOK {i}) = true := by\n  decide +kernel\n")
        out.append(f"theorem {low}Near_cover : Mathri.TMD.{low}fCellNear.all (fun p =>\n"
                   f"    {low}Near.any (fun t => t.w == p.1 && t.c == p.2)) = true := by\n  decide +kernel\n")
        print(f"{fn}: {len(ts)} listed inputs", file=sys.stderr, flush=True)
    out.append(f"end {NS}.NearCert\n")
    write(os.path.join(BASE, "NearCert.lean"), "\n".join(out))


def main():
    args = sys.argv[1:]
    cache = Cache(None)
    if args[:1] == ["--cache"]:
        cache = Cache(args[1])
        args = args[2:]
    os.makedirs(os.path.join(BASE, "Cert"), exist_ok=True)
    os.makedirs(os.path.join(BASE, "TanhCert"), exist_ok=True)
    if args == ["--near"]:
        return emit_near()
    index_only = args == ["--index"]
    hyp, tanh = {}, {}
    for fn in FUNCS:
        for e in range(EMIN, EMAX_H + 1):
            name = f"{fn}{e}"
            if index_only or (args and name not in args):
                hyp[(fn, e)] = (f"{fn}{ename(e)}", hyp_data(fn, e))
            else:
                hyp[(fn, e)] = run_hyp(fn, e, cache)
    for e in range(EMIN, EMAX_T + 1):
        if index_only or (args and f"Tanh{e}" not in args):
            tanh[e] = (f"Tanh{ename(e)}", tanh_data(e))
        else:
            tanh[e] = run_tanh(e, cache)
    if not args or index_only:
        index_hyp(hyp)
        index_tanh(tanh)
    if not args:
        emit_near()


main()
