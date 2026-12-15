#!/usr/bin/env python3
"""Write the kernel certificates of the binary32 exp table-maker's dilemma (Mathri.Exp.F32.CR.Cert).

Every finite binary32 x with 2^-25 <= |x| and -150 log 2 < x < 128 log 2 is x = m 2^(e-23) with
2^23 <= |m| < 2^24, -25 <= e <= 6. One region per sign and e (k = e + 25) covers m = m0 + J,
J = 0, 1, ...: e^x = e^(m0 h) * rho^J, h = 2^(e-23), rho = e^h, checked lane by lane by
`Mathri.LaneGeo.checkS`, whose block scalars are renormalized so that one region spans many binades
of e^x (see `Mathri.Exp.F32.CR.TMDProof`):

  Pos<e>  m0 = 2^23                       (x in [2^e, 2^(e+1)))
  Neg<e>  m0 = -(2^24 - 1), or the first m above -150 log 2 for e = 6

The constants are 2^P e^(n 2^-48) (times a power of two for A), rounded outward and checked in Lean
by `Mathri.F32.expOK`. The listed hard cases of `Mathri.TMD.expfHard` are the only lanes excepted;
each module states the rounding of its hard cases with no margin.

With the argument `cell`, the same regions are checked against every point of the 25-bit grid
(binary32 values and midpoints, `Mathri.LaneGeo.checkCellS`) with the margin 2^-49 e^x, for the
axiom `Mathri.TMD.expf_cell` of the CellPoly `mathri_expf_cr` (Mathri.Exp.F32.CR.CellPoly.Cert, see
`Mathri.Exp.F32.CR.CellPoly.TMDProof`): the excepted lanes are inputs listed in
`Mathri.TMD.expfCellNear`, and the index checks every listed input in its cell with no margin
(`Cert.near_ok`). The inputs with |x| < 2^-25 need no region there.

With the argument `in`, the same regions for |x| >= 2^-24 are checked against the binary32 points
instead of the midpoints (`SCfg.pt`), for the strict axiom `Mathri.TMD.expf_in_tmd` of the interval
version (Mathri.Exp.F32.IN.Cert, see `Mathri.Exp.F32.IN.TMDProof`): the excepted lanes are the hard
cases of `Mathri.TMD.expfInHard`, each checked with no margin to lie strictly between its two ends.

Usage: python tools/gen_expf_cert.py [in|cell]   (writes Mathri/Exp/F32/{CR,IN,CR/CellPoly}/Cert/*.lean
and Cert.lean;
checks every region with the kernel's arithmetic first, which takes a few minutes)
"""
import os
import re
import sys
from decimal import Decimal

from lanescale import (L, LN2, N, P, W, constants, grid, lane, lst, ename, simulate, rows, fl, mask,
                       small, flags, lanes_nz, step, ON)
from leanmod import as_module

# The lemmas these modules use only themselves (see `as_module`).
PRIVATE = r'check_\d+'

PART = 64              # blocks per kernel check
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
IN = sys.argv[1:] == ["in"]
CELL = sys.argv[1:] == ["cell"]
K, M = (1, 49) if CELL else (13, 55)   # margin: b(x) = 2^-49 e^x (cell), 13 2^-55 e^x
SUB = "IN" if IN else "CR.CellPoly" if CELL else "CR"   # the module segment
PT = "true" if IN or CELL else "false"
EMIN = -24 if IN else -25          # the least exponent of |x|
OUT = os.path.join(ROOT, "Mathri", "Exp", "F32", *SUB.split("."), "Cert")


def region_data(e, neg, M0, nb):
    k = e + 25
    h = Decimal(2) ** (e - 23)
    cs, R, A, E0 = constants(h, (-M0 if neg else M0) * h)
    kn, kp = max(150 - E0, 0), max(E0 - 150, 0)
    return dict(e=e, k=k, neg=neg, M0=M0, nb=nb, cs=cs, R=R, A=A, E0=E0, kn=kn, kp=kp)


def hard_params(d, J):
    """(dd, N, E) of lane J checked with no margin, as `Mathri.LaneGeo.hardS` computes them."""
    lo, hi, E = lane(d, J)
    for dd in (1, 2):
        if lo >= 1 << (P + dd - 1) and hi < 1 << (P + dd):
            s = grid(E, dd)
            a = (lo + (1 << (s - 1)) - 1) >> s
            b = (hi + (1 << (s - 1))) >> s
            assert a == b, "hard case not separated with no margin"
            return dd, b, E
    raise ValueError("hard case straddles a binade")


def hard_list():
    """The hard cases: (word, word of RN) for `_cr`, (word, word of RD) for `_in`."""
    src = open(os.path.join(ROOT, "Mathri", "Exp", "F32", SUB, "TMD.lean"), encoding="utf-8").read()
    tag = "expfInHard" if IN else "expfHard"
    body = re.search(rf"^-- BEGIN {tag}$(.*?)^-- END {tag}$", src, re.M | re.S).group(1)
    if IN:
        out = []
        for a, b, c in re.findall(r"\((0x[0-9a-f]+), (0x[0-9a-f]+), (0x[0-9a-f]+)\)", body):
            assert int(c, 16) == int(b, 16) + 1, a
            out.append((int(a, 16), int(b, 16)))
        return out
    return [(int(a, 16), int(b, 16)) for a, b in re.findall(r"\((0x[0-9a-f]+), (0x[0-9a-f]+)\)", body)]


def between_params(d, J, y):
    """(s, N, E) of lane J lying strictly between N 2^s and (N + 1) 2^s in lane units, as
    `Mathri.LaneGeo.betweenS` checks it, where N 2^s is the binary32 value of the word y."""
    lo, hi, E = lane(d, J)
    for dd in (0, 1, 2):
        s = grid(E, dd)
        n = lo >> s
        if n << s < lo and hi < (n + 1) << s and 1 << (P + dd - 1) <= lo and hi < 1 << (P + dd):
            # the word y is n * 2^ulpE(E - 151 + dd)
            KB = E - 151 + dd
            if KB >= -126:
                assert y >> 23 == KB + 127 and n == (1 << 23) + (y & 0x7fffff), hex(y)
            else:
                assert y == n, hex(y)
            return s, n, E
    raise ValueError("hard case not between two neighbours")


def word_of(d, J):
    """The binary32 word of lane J."""
    m = (-d["M0"] if d["neg"] else d["M0"]) + J
    F = abs(m) - (1 << 23)
    return (1 << 31 if d["neg"] else 0) + (d["k"] + 102 << 23) + F


# ---- the regions ----

def regions():
    out = []
    lo_dom = -150 * LN2
    hi_dom = 128 * LN2
    for e in range(EMIN, 7):
        h = Decimal(2) ** (e - 23)
        mend = min(1 << 24, int((hi_dom / h).to_integral_value(rounding="ROUND_CEILING")))
        out.append(("Pos", region_data(e, False, 1 << 23, -(-(mend - (1 << 23)) // N))))
        M0 = min((1 << 24) - 1, -int((lo_dom / h).to_integral_value(rounding="ROUND_FLOOR")) - 1)
        count = M0 - (1 << 23) + 1
        out.append(("Neg", region_data(e, True, M0, -(-count // N))))
    return out


HEADER = """/-
Generated by tools/gen_expf_cert.py: {what}
-/
import Mathri.F32.ExpEnc
import Mathri.F32.{lanemod}

namespace Mathri.Exp.F32.{sub}.Cert.{name}

open Mathri.LaneGeo Mathri.F32

set_option maxRecDepth 100000
"""


def emit(fam, d, exc, hard):
    name = f"{fam}{ename(d['e'])}"
    e, k = d["e"], d["k"]
    what = (f"the lanes of `x = (J - {d['M0']})·2^({e - 23})`, `e^x = A·2^({d['E0']}-150)·ρ^J`, "
            f"`ρ = e^(2^({e - 23}))`." if d["neg"] else
            f"the lanes of `x = (2^23 + J)·2^({e - 23})`, `e^x = A·2^({d['E0']}-150)·ρ^J`, "
            f"`ρ = e^(2^({e - 23}))`.")
    out = [HEADER.format(name=name, what=what, sub=SUB, lanemod="ScaleIn" if IN else "LaneScale")]
    out.append(f"/-- The lanes' parameters. -/\ndef cfg : SCfg := ⟨{W}, {P}, {K}, {M}, {PT}⟩\n")
    out.append(f"def cLo : List ℕ := {lst(c[0] for c in d['cs'])}\n")
    out.append(f"def cHi : List ℕ := {lst(c[1] for c in d['cs'])}\n")
    out.append(f"def aLo : ℕ := {d['A'][0]}\n\ndef aHi : ℕ := {d['A'][1]}\n")
    out.append(f"def rLo : ℕ := {d['R'][0]}\n\ndef rHi : ℕ := {d['R'][1]}\n")
    out.append(f"/-- The excepted lanes, as (block, lane). -/\ndef exc : List (ℕ × ℕ) := {lst(f'({b}, {l})' for b, l in exc)}\n")
    parts = [(b0, min(PART, d["nb"] - b0)) for b0 in range(0, d["nb"], PART)]
    out.append(f"""/-- The region of this module. -/
def region : RegionS where
  C := cfg
  cLo := cLo
  cHi := cHi
  aLo := aLo
  aHi := aHi
  E0 := {d['E0']}
  rLo := rLo
  rHi := rHi
  exc := exc
  nb := {d['nb']}
  parts := {lst(f'({a}, {b})' for a, b in parts)}
""")
    out.append(f"theorem cs_ok : expListOK {P} {1 << k} cLo cHi = true := by\n  decide +kernel\n")
    out.append(f"theorem r_ok : expOK {P} false {1 << (k + L)} 0 0 rLo rHi = true := by\n  decide +kernel\n")
    out.append(f"theorem a_ok : expOK {P} {'true' if d['neg'] else 'false'} {d['M0'] << k} {d['kp']} {d['kn']} "
               f"aLo aHi = true := by\n  decide +kernel\n")
    for i, (b0, nb) in enumerate(parts):
        out.append(f"theorem check_{i} : checkS cfg cLo cHi aLo aHi {d['E0']} rLo rHi exc {b0} {nb} = true := by\n"
                   f"  decide +kernel\n")
    arms = " | ".join("rfl" for _ in parts)
    cases = "\n".join(f"    · exact check_{i}" for i in range(len(parts)))
    out.append(f"""theorem ok : region.OK where
  cover := by decide +kernel
  parts := by
    intro p hp
    simp only [region, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with {arms}
{cases}
""")
    for (w, y, J, dd, Nn, E) in hard:
        if IN:
            out.append(f"/-- The hard case `0x{w:08x}`, between `0x{y:08x}` and the next binary32. -/\n"
                       f"theorem hard_{w:08x} : region.betweenOK {J} {dd} {Nn} {E} = true := by\n"
                       f"  decide +kernel\n")
        else:
            out.append(f"/-- The hard case `0x{w:08x}`, rounding to `0x{y:08x}`. -/\n"
                       f"theorem hard_{w:08x} : region.hardOK {J} {dd} {Nn} {E} = true := by\n"
                       f"  decide +kernel\n")
    out.append(f"end Mathri.Exp.F32.{SUB}.Cert.{name}\n")
    open(os.path.join(OUT, name + ".lean"), "w", encoding="utf-8", newline="\n").write(as_module("\n".join(out), private=PRIVATE))
    return name


def main():
    os.makedirs(OUT, exist_ok=True)
    hard = hard_list()
    hard_words = {w for w, _ in hard}
    names = {}
    for fam, d in regions():
        exc = simulate(d, K, M, pt=IN)
        flagged = {word_of(d, b * N + l): (b, l) for b, l in exc}
        if not set(flagged) <= hard_words:
            sys.exit(f"{fam}{d['e']}: lanes flagged outside the hard cases: "
                     f"{[hex(w) for w in set(flagged) - hard_words]}")
        hs = []
        for w, y in hard:
            if w in flagged and IN:
                J = flagged[w][0] * N + flagged[w][1]
                hs.append((w, y, J) + between_params(d, J, y))
            elif w in flagged:
                J = flagged[w][0] * N + flagged[w][1]
                dd, Nn, E = hard_params(d, J)
                # the result word must be N * 2^ulpE(E - 151 + dd)
                KB = E - 151 + dd
                assert KB >= -126 and y >> 23 == KB + 127 and Nn == (1 << 23) + (y & 0x7fffff), hex(w)
                hs.append((w, y, J, dd, Nn, E))
        names[(fam, d["e"])] = (emit(fam, d, exc, hs), d)
        print(f"{fam}{d['e']}: {d['nb']} blocks, {len(exc)} excepted", file=sys.stderr, flush=True)
    index(names)


def index(names):
    """`Mathri.Exp.F32.{CR,IN}.Cert`: every region of the certificate, with its checks."""
    k0 = EMIN + 25
    mods = [names[(f, e)][0] for f in ("Pos", "Neg") for e in range(EMIN, 7)]
    what = "the interval version's certificate" if IN else "certificate"
    out = [f"/-\nGenerated by tools/gen_expf_cert.py{' in' if IN else ''}: every region of the binary32 exp {what}.\n-/"]
    out += [f"import Mathri.Exp.F32.{SUB}.Cert.{m}" for m in mods]
    out.append(f"import Mathri.Exp.F32.{SUB}.TMD")
    out.append(f"""
namespace Mathri.Exp.F32.{SUB}.Cert

open Mathri.LaneGeo Mathri.F32 Mathri.TMD

/-- A region of `x = (±M0 + J)·2^(k-48)`, `e^x = A·2^(E0-150)·ρ^J`: its checks, and the constants
`ρ = e^(2^(k-48))` and `A = e^(±M0·2^(k-48))·2^kn/2^kp`, with `E0 + kn = 150 + kp`. -/
structure ExpOK (R : RegionS) (neg : Bool) (k M0 kp kn : ℕ) : Prop where
  ok : R.OK
  parts : R.parts ≠ []
  C : R.C = ⟨{W}, {P}, {K}, {M}, {PT}⟩
  len : R.cLo.length = {L}
  cs : expListOK {P} (2 ^ k) R.cLo R.cHi = true
  r : expOK {P} false (2 ^ (k + {L})) 0 0 R.rLo R.rHi = true
  a : expOK {P} neg (M0 * 2 ^ k) kp kn R.aLo R.aHi = true
  E0 : R.E0 + kn = 150 + kp
""")
    lookup = "expfInHard" if IN else "expfHard"
    rng = f"{k0} ≤ k → k ≤ 31" if k0 else "k ≤ 31"
    for fam, neg in (("Pos", False), ("Neg", True)):
        low = fam.lower()
        ds = [names[(fam, e)] for e in range(EMIN, 7)]
        doc = "`x = (2^23 + J)·2^(k-48)`" if not neg else "`x = (J - M0)·2^(k-48)`"
        for field, f in (("region", lambda n, d: f"{n}.region"), ("M0", lambda n, d: str(d["M0"])),
                         ("kp", lambda n, d: str(d["kp"])), ("kn", lambda n, d: str(d["kn"]))):
            typ = "RegionS" if field == "region" else "ℕ"
            nm = low if field == "region" else f"{low}{field}"
            krange = f"{k0} ≤ k = e + 25 ≤ 31" if k0 else "k = e + 25 ≤ 31"
            out.append(f"/-- The {field} of the region of {doc}, `{krange}`. -/\ndef {nm} : ℕ → {typ}")
            out += [f"  | {k0 + i} => {f(n, d)}" for i, (n, d) in enumerate(ds)]
            out.append(f"  | _ => {f(*ds[0])}\n")
        sb = 1 << 31 if neg else 0
        if neg:
            wexpr = f"{sb} + (k + 102) * 2 ^ 23 + ({low}M0 k - 2 ^ 23 - (p.1 * 2 ^ {L} + p.2))"
        else:
            wexpr = f"(k + 102) * 2 ^ 23 + (p.1 * 2 ^ {L} + p.2)"
        nbs = lst(d["nb"] for _, d in ds)
        if k0:
            nbs = lst([0] * k0 + [d["nb"] for _, d in ds])
        out.append(f"""/-- The regions of {doc}: their checks, their blocks, and their excepted lanes, which are
hard cases. -/
theorem {low}_spec : ∀ k, {rng} →
    ExpOK ({low} k) {'true' if neg else 'false'} k ({low}M0 k) ({low}kp k) ({low}kn k) ∧
    ({low} k).nb = {nbs}.getD k 0 ∧
    ∀ p ∈ ({low} k).exc, ({lookup}.lookup ({wexpr})).isSome""")
        for i, (n, d) in enumerate(ds):
            args = f"{k0 + i}, _, _" if k0 else f"{i}, _"
            out.append(f"  | {args} => ⟨⟨{n}.ok, by decide, rfl, rfl, {n}.cs_ok, {n}.r_ok, {n}.a_ok, rfl⟩, rfl,\n"
                       f"      by decide +kernel⟩")
        if k0:
            out.append("  | k + 32, _, h => absurd h (by omega)")
            out += [f"  | {k}, h, _ => absurd h (by decide)" for k in range(k0)]
            out.append("")
        else:
            out.append("  | k + 32, h => absurd h (by omega)\n")
    out.append(f"end Mathri.Exp.F32.{SUB}.Cert\n")
    path = os.path.join(ROOT, "Mathri", "Exp", "F32", SUB, "Cert.lean")
    open(path, "w", encoding="utf-8", newline="\n").write(as_module("\n".join(out), private=PRIVATE))



# ---- the cell certificates (`cell`) ----

def grid_cell(E, dd):
    """`Mathri.LaneGeo.gridC`: the points of the 25-bit grid, half the binary32 ulp."""
    return grid(E, dd) - 1


def simulate_cell(d):
    """Run `checkCellS` over every block of a region; return the flagged lanes (block, lane)."""
    cLo, cHi = [c[0] for c in d["cs"]], [c[1] for c in d["cs"]]
    bl, bh = rows(cLo, cHi)
    st = (d["A"][0], d["A"][1], d["E0"])
    rLo, rHi = d["R"]
    bad = []
    for b in range(d["nb"]):
        aLo, aHi, E = st
        assert aLo < 1 << (P + 2) and aHi < 1 << (P + 2) and aLo >= 1 << (P - 1)
        lo = ((bl * aLo) >> P) & mask(W - P)
        hi = ((bh * aHi + ON * ((1 << P) - 1)) >> P) & mask(W - P)
        mg = ((hi * K + ON * ((1 << M) - 1)) >> M) & mask(W - M)
        assert small(lo, P + 2) and small(hi, P + 2)
        dds = [1] + ([0] if aLo < 1 << P else []) + ([] if small(hi, P + 1) else [2])
        for dd in dds:
            s = grid_cell(E, dd)
            assert small(mg, s - 1)
            bad += [(b, l) for l in lanes_nz(flags(s, lo, hi, mg, True))]
        st = step(st, rLo, rHi)
    return sorted(set(bad))


def near_list():
    """The listed inputs of `Mathri.TMD.expfCellNear`, with their cells."""
    src = open(os.path.join(ROOT, "Mathri", "Exp", "F32", "CR", "CellPoly", "TMD.lean"),
               encoding="utf-8").read()
    body = re.search(r"^-- BEGIN expfCellNear$(.*?)^-- END expfCellNear$", src, re.M | re.S).group(1)
    return [(int(a, 16), int(b)) for a, b in re.findall(r"\((0x[0-9a-f]+), ([0-9]+)\)", body)]


def cell_of_lane(d, J):
    """The cell of lane J checked with no margin, as `Mathri.LaneGeo.cellNearS` finds it."""
    lo, hi, E = lane(d, J)
    for dd in (0, 1, 2):
        if lo >= 1 << (P + dd - 1) and hi < 1 << (P + dd):
            s = grid_cell(E, dd)
            assert (lo + (1 << s) - 1) >> s == (hi + (1 << s)) >> s, "listed input on the grid"
            Nn = ((hi + (1 << s)) >> s) - 1
            return (s + E - P) * (1 << 24) + Nn if Nn >= 1 << 24 else Nn
    raise ValueError("listed input straddles a binade")


CELL_HEADER = """/-
Generated by tools/gen_expf_cert.py cell: {what}
-/
import Mathri.F32.ExpEnc
import Mathri.F32.ScaleCell

namespace Mathri.Exp.F32.CR.CellPoly.Cert.{name}

open Mathri.LaneGeo Mathri.F32

set_option maxRecDepth 100000
"""


def emit_cell(fam, d, exc):
    name = f"{fam}{ename(d['e'])}"
    e, k = d["e"], d["k"]
    what = (f"the lanes of `x = (J - {d['M0']})·2^({e - 23})`, `e^x = A·2^({d['E0']}-150)·ρ^J`, "
            f"`ρ = e^(2^({e - 23}))`." if d["neg"] else
            f"the lanes of `x = (2^23 + J)·2^({e - 23})`, `e^x = A·2^({d['E0']}-150)·ρ^J`, "
            f"`ρ = e^(2^({e - 23}))`.")
    out = [CELL_HEADER.format(name=name, what=what)]
    out.append(f"/-- The lanes' parameters. -/\ndef cfg : SCfg := ⟨{W}, {P}, {K}, {M}, true⟩\n")
    out.append(f"def cLo : List ℕ := {lst(c[0] for c in d['cs'])}\n")
    out.append(f"def cHi : List ℕ := {lst(c[1] for c in d['cs'])}\n")
    out.append(f"def aLo : ℕ := {d['A'][0]}\n\ndef aHi : ℕ := {d['A'][1]}\n")
    out.append(f"def rLo : ℕ := {d['R'][0]}\n\ndef rHi : ℕ := {d['R'][1]}\n")
    out.append(f"/-- The excepted lanes, as (block, lane). -/\ndef exc : List (ℕ × ℕ) := {lst(f'({b}, {l})' for b, l in exc)}\n")
    parts = [(b0, min(PART, d["nb"] - b0)) for b0 in range(0, d["nb"], PART)]
    out.append(f"""/-- The region of this module. -/
def region : RegionS where
  C := cfg
  cLo := cLo
  cHi := cHi
  aLo := aLo
  aHi := aHi
  E0 := {d['E0']}
  rLo := rLo
  rHi := rHi
  exc := exc
  nb := {d['nb']}
  parts := {lst(f'({a}, {b})' for a, b in parts)}
""")
    out.append(f"theorem cs_ok : expListOK {P} {1 << k} cLo cHi = true := by\n  decide +kernel\n")
    out.append(f"theorem r_ok : expOK {P} false {1 << (k + L)} 0 0 rLo rHi = true := by\n  decide +kernel\n")
    out.append(f"theorem a_ok : expOK {P} {'true' if d['neg'] else 'false'} {d['M0'] << k} {d['kp']} {d['kn']} "
               f"aLo aHi = true := by\n  decide +kernel\n")
    for i, (b0, nb) in enumerate(parts):
        out.append(f"theorem check_{i} : checkCellS cfg cLo cHi aLo aHi {d['E0']} rLo rHi exc {b0} {nb} = true := by\n"
                   f"  decide +kernel\n")
    arms = " | ".join("rfl" for _ in parts)
    cases = "\n".join(f"    · exact check_{i}" for i in range(len(parts)))
    out.append(f"""theorem ok : region.CellOK where
  cover := by decide +kernel
  parts := by
    intro p hp
    simp only [region, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with {arms}
{cases}
""")
    out.append(f"end Mathri.Exp.F32.CR.CellPoly.Cert.{name}\n")
    open(os.path.join(OUT, name + ".lean"), "w", encoding="utf-8", newline="\n").write(
        as_module("\n".join(out), private=PRIVATE))
    return name


def main_cell():
    os.makedirs(OUT, exist_ok=True)
    near = dict(near_list())
    names, regs = {}, {}
    for fam, d in regions():
        exc = simulate_cell(d)
        flagged = {word_of(d, b * N + l) for b, l in exc}
        if not flagged <= set(near):
            sys.exit(f"{fam}{d['e']}: lanes flagged outside the listed inputs: "
                     f"{sorted(hex(w) for w in flagged - set(near))}")
        regs[(fam, d["e"])] = d
        names[(fam, d["e"])] = (emit_cell(fam, d, exc), d)
        print(f"{fam}{d['e']}: {d['nb']} blocks, {len(exc)} excepted", file=sys.stderr, flush=True)
    # every listed input, in its cell with no margin
    for w, n in near.items():
        E, F = (w >> 23) & 255, w & 0x7fffff
        assert 102 <= E <= 133, hex(w)
        d = regs[("Neg" if w >> 31 else "Pos", E - 127)]
        J = d["M0"] - (1 << 23) - F if w >> 31 else F
        assert J >= 0 and word_of(d, J) == w, hex(w)
        c = cell_of_lane(d, J)
        assert c == n, f"{w:#x}: cell {c}, listed {n}"
    index_cell(names)


def index_cell(names):
    """`Mathri.Exp.F32.CR.CellPoly.Cert`: every region of the certificate, with its checks, and the
    check of the listed inputs."""
    mods = [names[(f, e)][0] for f in ("Pos", "Neg") for e in range(EMIN, 7)]
    out = ["/-\nGenerated by tools/gen_expf_cert.py cell: every region of the certificate of "
           "`Mathri.TMD.expf_cell`.\n-/"]
    out += [f"import Mathri.Exp.F32.CR.CellPoly.Cert.{m}" for m in mods]
    out.append("import Mathri.Exp.F32.CR.CellPoly.TMD")
    out.append(f"""
namespace Mathri.Exp.F32.CR.CellPoly.Cert

open Mathri.LaneGeo Mathri.F32 Mathri.TMD

/-- A region of `x = (±M0 + J)·2^(k-48)`, `e^x = A·2^(E0-150)·ρ^J`: its checks against the 25-bit
grid, and the constants `ρ = e^(2^(k-48))` and `A = e^(±M0·2^(k-48))·2^kn/2^kp`, with
`E0 + kn = 150 + kp`. -/
structure ExpOK (R : RegionS) (neg : Bool) (k M0 kp kn : ℕ) : Prop where
  ok : R.CellOK
  C : R.C = ⟨{W}, {P}, {K}, {M}, true⟩
  len : R.cLo.length = {L}
  cs : expListOK {P} (2 ^ k) R.cLo R.cHi = true
  r : expOK {P} false (2 ^ (k + {L})) 0 0 R.rLo R.rHi = true
  a : expOK {P} neg (M0 * 2 ^ k) kp kn R.aLo R.aHi = true
  E0 : R.E0 + kn = 150 + kp
""")
    for fam, neg in (("Pos", False), ("Neg", True)):
        low = fam.lower()
        ds = [names[(fam, e)] for e in range(EMIN, 7)]
        doc = "`x = (2^23 + J)·2^(k-48)`" if not neg else "`x = (J - M0)·2^(k-48)`"
        for field, f in (("region", lambda n, d: f"{n}.region"), ("M0", lambda n, d: str(d["M0"])),
                         ("kp", lambda n, d: str(d["kp"])), ("kn", lambda n, d: str(d["kn"]))):
            typ = "RegionS" if field == "region" else "ℕ"
            nm = low if field == "region" else f"{low}{field}"
            out.append(f"/-- The {field} of the region of {doc}, `k = e + 25 ≤ 31`. -/\ndef {nm} : ℕ → {typ}")
            out += [f"  | {i} => {f(n, d)}" for i, (n, d) in enumerate(ds)]
            out.append(f"  | _ => {f(*ds[0])}\n")
        sb = 1 << 31 if neg else 0
        if neg:
            wexpr = f"{sb} + (k + 102) * 2 ^ 23 + ({low}M0 k - 2 ^ 23 - (p.1 * 2 ^ {L} + p.2))"
        else:
            wexpr = f"(k + 102) * 2 ^ 23 + (p.1 * 2 ^ {L} + p.2)"
        nbs = lst(d["nb"] for _, d in ds)
        out.append(f"""/-- The regions of {doc}: their checks, their blocks, and their excepted lanes, which are
listed inputs. -/
theorem {low}_spec : ∀ k, k ≤ 31 →
    ExpOK ({low} k) {'true' if neg else 'false'} k ({low}M0 k) ({low}kp k) ({low}kn k) ∧
    ({low} k).nb = {nbs}.getD k 0 ∧
    ∀ p ∈ ({low} k).exc, (expfCellNear.lookup ({wexpr})).isSome""")
        for i, (n, d) in enumerate(ds):
            out.append(f"  | {i}, _ => ⟨⟨{n}.ok, rfl, rfl, {n}.cs_ok, {n}.r_ok, {n}.a_ok, rfl⟩, rfl,\n"
                       f"      by decide +kernel⟩")
        out.append("  | k + 32, h => absurd h (by omega)\n")
    out.append("""/-- A listed input `w` with its cell `n`: its exponent field `E` is `102 … 133`, so that
`x = ±(2^23 + F)·2^(k-48)`, `k = E - 102`, and its lane lies, with no margin, in the cell `n`. -/
def nearOK (w n : ℕ) : Bool :=
  let E := w / 2 ^ 23 % 256
  let F := w % 2 ^ 23
  Nat.ble 102 E && Nat.ble E 133 && Nat.blt w (2 ^ 32) &&
    if w / 2 ^ 31 = 0 then (pos (E - 102)).cellNear F n
    else Nat.ble (2 ^ 23 + F) (negM0 (E - 102)) &&
      (neg (E - 102)).cellNear (negM0 (E - 102) - 2 ^ 23 - F) n

/-- **The listed inputs**, each in its cell. -/
theorem near_ok : expfCellNear.all (fun p => nearOK p.1 p.2) = true := by
  decide +kernel
""")
    out.append("end Mathri.Exp.F32.CR.CellPoly.Cert\n")
    path = os.path.join(ROOT, "Mathri", "Exp", "F32", "CR", "CellPoly", "Cert.lean")
    open(path, "w", encoding="utf-8", newline="\n").write(as_module("\n".join(out), private=PRIVATE))


if CELL:
    main_cell()
else:
    main()
