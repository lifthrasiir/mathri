#!/usr/bin/env python3
"""Write the kernel certificates of the binary32 asin table-maker's dilemma, from the output side
(Mathri.Atan.F32.CR.Cert).

If F(x) - b and F(x) + b round apart (F = arcsin, b = 12 2^-53 |F(x)|), a midpoint mu of the
binary32 grid lies within b of F(x), and x = sin F(x) lies within K 2^-M sin(mu) of sin(mu). For each
output binade 2^KB, -12 <= KB <= 0 (k = KB + 12), the midpoints are mu_J = (2^24 + 2J + 1) 2^(KB-24),
and

  sin(mu_J) = A sin(mu0 + J d),  d = 2^(KB-23),  mu0 = (2^24 + 1) 2^(KB-24),

which `Mathri.LaneGeo.checkR` checks against the binary32 grid points (`pt`) by rotations. A lane the
rows flag is checked alone; failing that, it is near exactly one binary32 number
(`Mathri.LaneGeo.nearR`), a listed hard case of `Mathri.TMD.asinfHard`, checked directly (a cell);
or, in the last binade, it lies above every midpoint near an input below 1 (`TOP`).

With the argument `cell`, the lanes are every point of the 25-bit grid (binary32 values and
midpoints), mu_J = (2^24 + J) 2^(KB-24), d = 2^(KB-24), with the margin 2^-49 F of
`Mathri.TMD.asinf_cell` (K = 3218 >= 2^11 (pi/2) (1 + 2^-48)); a lane near one binary32 number must
be near an input of `Mathri.TMD.asinfCellNear`, which is checked directly in its listed cell
(`Mathri.Atan.F32.CR.CellPoly.scellOK`). It writes Mathri/Atan/F32/CR/CellPoly/CertAsin/*.lean and
CertAsin.lean.

Usage: python tools/gen_asinf_cert.py [--index | cell | REGION...]
"""
import math
import os
import re
import struct
import sys
from decimal import Decimal, getcontext

from lanescale import L, N, P, cl, ename, grid, lst
from lanerot import lane, lane_ok, simulate, trig_enc, trig_ok
from leanmod import as_module

# The lemmas these modules use only themselves (see `as_module`).
PRIVATE = r'check_\d+|near_of'

getcontext().prec = 80
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
DIR = os.path.join(ROOT, "Mathri", "Atan", "F32", "CR")
OUT = os.path.join(DIR, "Cert")
MG = 60                 # the margin is K/2^MG of the lane
K = 2414                # >= 12 2^(MG-53) (pi/2) (1 + 2^-48): |x - sin mu| <= |F - mu| <= b, mu <= (pi/2) sin mu
Q = P + 14              # the scalar of cos mu reaches 2^(P+13) at mu = 2^-12
W = 2 * P + 18
KBS = range(-12, 1)
TOP = 4786204           # in the last binade, mu_J >= 1.57056 > pi/2 - 2^-12 + b from J = TOP on
PART = 32


def dsin(t):
    s, term, k = Decimal(0), t, 1
    while abs(term) > Decimal(10) ** -75:
        s += term
        term = -term * t * t / ((2 * k) * (2 * k + 1))
        k += 1
    return s


def dcos(t):
    s, term, k = Decimal(0), Decimal(1), 1
    while abs(term) > Decimal(10) ** -75:
        s += term
        term = -term * t * t / ((2 * k - 1) * (2 * k))
        k += 1
    return s


def dasin(x):
    t = Decimal(math.asin(float(x)))
    for _ in range(8):
        t -= (dsin(t) - x) / dcos(t)
    return t


def f2w(f):
    return struct.unpack("<I", struct.pack("<f", f))[0]


def wval(w):
    e = w >> 23
    m = w & 0x7fffff
    return Decimal(m) * Decimal(2) ** -149 if e == 0 else Decimal((1 << 23) + m) * Decimal(2) ** (e - 150)


def region_data(KB):
    k = KB + 12
    nd = 1 << (k + 13)
    n0 = ((1 << 24) + 1) << (k + 12)
    s0 = dsin(Decimal(n0) / Decimal(2) ** 48)
    t = math.floor(float(s0.ln() / Decimal(2).ln()))
    while Decimal(2) ** t > s0:
        t -= 1
    while Decimal(2) ** (t + 1) <= s0:
        t += 1
    E0 = 150 + t
    kp, kn = max(E0 - 150, 0), max(150 - E0, 0)
    cs = [trig_enc(nd << i) for i in range(L)]
    R = trig_enc(nd << L)
    c0 = trig_enc(n0, kp, kn)
    for i, c in enumerate(cs):
        assert trig_ok(nd << i, 0, 0, *c)
    assert trig_ok(nd << L, 0, 0, *R) and trig_ok(n0, kp, kn, *c0)
    return dict(KB=KB, k=k, nd=nd, n0=n0, cs=cs, R=R, st0=(c0[2], c0[3], c0[0], c0[1], E0), kp=kp, kn=kn,
                nb=128 if KB < 0 else 74)


def hard_list():
    src = open(os.path.join(DIR, "TMD.lean"), encoding="utf-8").read()
    body = re.search(r"^-- BEGIN asinfHard$(.*?)^-- END asinfHard$", src, re.M | re.S).group(1)
    return [(int(a, 16), int(b, 16)) for a, b in re.findall(r"\((0x[0-9a-f]+), (0x[0-9a-f]+)\)", body)]


def near_params(d, J):
    """(dd, N, E): lane J has exactly one grid point N 2^s within its margin, in one binade dd."""
    lo, hi, E = lane(d, J)
    mg = cl(hi, K, MG)
    for dd in (0, 1, 2):
        if lo - mg >= 1 << (P + dd - 1) and hi + mg < 1 << (P + dd):
            s = grid(E, dd)
            n = (hi + mg) >> s
            assert lo - mg > (n - 1) << s and n << s >= lo - mg, ("near", J)
            return dd, n, E
    return None


def word_of_point(E, dd, n):
    """The binary32 word of N 2^ulpE(E - 151 + dd)."""
    KB = E - 151 + dd
    if KB >= -126:
        assert 1 << 23 <= n < 1 << 24
        return (KB + 127 << 23) + n - (1 << 23)
    assert n < 1 << 23
    return n


def word_q(w):
    """`Mathri.Log.F32.CR.wordQ`."""
    e, m = w >> 23 & 255, w & 0x7fffff
    if e == 0:
        return m, 1 << 149
    if e >= 150:
        return ((1 << 23) + m) << (e - 150), 1
    return (1 << 23) + m, 1 << (150 - e)


def cell_lo(Ng, kk):
    return (2 ** 25 - 1) << (kk - 1) if Ng == 1 << 23 else (2 * Ng - 1) << kk


def cell_hi(Ng, kk):
    return (2 * Ng + 1) << kk


def make_cell(w):
    """`Mathri.Atan.F32.CR.TCell` of input w (its result's cell), checked as `cellOK` checks it."""
    x = wval(w)
    F = dasin(x)
    r = f2w(float(F))
    Fr = wval(r)
    if Fr > F and abs(Fr - F) > abs(wval(r - 1) - F):
        r -= 1
    if Fr < F and abs(Fr - F) > abs(wval(r + 1) - F):
        r += 1
    Ng, kk = (1 << 23) + (r & 0x7fffff), (r >> 23) - 103
    lo, hi = cell_lo(Ng, kk), cell_hi(Ng, kk)
    a, b = trig_enc(lo), trig_enc(hi)
    xn, xd = word_q(w)
    ok = (1 <= kk <= 30 and hi <= 3 << 47 and trig_ok(lo, 0, 0, *a) and trig_ok(hi, 0, 0, *b)
          and a[3] * xd < (1 << P) * xn < b[2] * xd)
    return ((w, Ng, kk, a, b) if ok else None), r


HEADER = """/-
Generated by tools/gen_asinf_cert.py: {what}
-/
{imports}

namespace Mathri.Atan.F32.CR.{ns}

open Mathri.LaneGeo Mathri.F32

set_option maxRecDepth 100000
"""


def rq(c):
    return "⟨" + ", ".join(str(x) for x in c) + "⟩"


def emit_cells(hc):
    out = [HEADER.format(what="the hard cases of the binary32 asin, checked directly.",
                         imports="import Mathri.Atan.F32.CR.Cell\nimport Mathri.Atan.F32.CR.TMD", ns="Cells")]
    out.append("open Mathri.Atan.F32.CR Mathri.TMD\n")
    cells = [f"⟨{w}, {Ng}, {kk}, {rq(a)}, {rq(b)}⟩" for w, Ng, kk, a, b in hc]
    out.append(f"/-- The hard cases of `asin`. -/\ndef asinHard : List TCell := {lst(cells)}\n")
    out.append("theorem asinHard_ok : asinHard.all (hardCellOK asinfHard) = true := by\n  decide +kernel\n")
    out.append("theorem asinHard_cover : asinfHard.all (fun p => asinHard.any (·.w == p.1)) = true := by\n"
               "  decide +kernel\n")
    out.append("/-- The words checked directly. -/\ndef asinListed (w : ℕ) : Bool := (asinfHard.lookup w).isSome\n")
    out.append("end Mathri.Atan.F32.CR.Cells\n")
    open(os.path.join(DIR, "Cells.lean"), "w", encoding="utf-8", newline="\n").write(as_module("\n".join(out), private=PRIVATE))


def emit(d, exc, near, skip):
    KB, k = d["KB"], d["k"]
    name = f"Asin{ename(KB)}"
    E0 = d["st0"][4]
    what = (f"the midpoints `μ_J = (2^24 + 2J + 1)·2^({KB}-24)` of `asin`, "
            f"`sin μ_J = sin(μ0 + J·d)·2^{d['kn']}/2^{d['kp']}·2^({E0}-150)`, `d = 2^({KB}-23)`.")
    out = [HEADER.format(what=what, ns=f"Cert.{name}",
                         imports="import Mathri.F32.TrigEnc")]
    out.append(f"/-- The lanes' parameters. -/\ndef cfg : HCfg := ⟨{W}, {P}, {Q}, {K}, {MG}, true, true⟩\n")
    out.append(f"/-- `cos` and `sin` at `2^i·d`. -/\ndef cs : List RQ := {lst(rq(c) for c in d['cs'])}\n")
    out.append(f"/-- `cos` and `sin` at `2^{L}·d`. -/\ndef c : RQ := {rq(d['R'])}\n")
    aLo, aHi, bLo, bHi, _ = d["st0"]
    out.append(f"def st0 : HSt := ⟨{aLo}, {aHi}, {bLo}, {bHi}, {E0}⟩\n")
    out.append(f"/-- The excepted lanes, as (block, lane). -/\ndef exc : List (ℕ × ℕ) := "
               f"{lst(f'({b}, {l})' for b, l in exc)}\n")
    out.append(f"/-- The excepted lanes near one binary32 number: (J, dd, N, E). -/\n"
               f"def near : List (ℕ × ℕ × ℕ × ℕ) := {lst(f'({J}, {dd}, {n}, {E})' for J, dd, n, E, _ in near)}\n")
    out.append(f"/-- The excepted lanes above every midpoint near an input below 1. -/\n"
               f"def top : List ℕ := {lst(str(J) for J in skip)}\n")
    parts = [(b0, min(PART, d["nb"] - b0)) for b0 in range(0, d["nb"], PART)]
    out.append(f"""/-- The region of this module. -/
def region : RegionR where
  C := cfg
  cs := cs
  st0 := st0
  c := c
  exc := exc
  Kx := {K}
  Mx := {MG}
  hard := near.map (·.1) ++ top
  nb := {d['nb']}
  parts := {lst(f'({a}, {b})' for a, b in parts)}
""")
    out.append(f"theorem cs_ok : trigListOK {P} {d['nd']} cs = true := by\n  decide +kernel\n")
    out.append(f"theorem c_ok : trigQ {P} {d['nd'] << L} 0 0 c = true := by\n  decide +kernel\n")
    out.append(f"theorem st0_ok : trigOK {P} {d['n0']} {d['kp']} {d['kn']} st0.bLo st0.bHi st0.aLo st0.aHi = true := by\n"
               f"  decide +kernel\n")
    for i, (b0, nb) in enumerate(parts):
        out.append(f"theorem check_{i} : checkR cfg cs st0 c exc {b0} {nb} = true := by\n  decide +kernel\n")
    arms = " | ".join("rfl" for _ in parts)
    cases = "\n".join(f"    · exact check_{i}" for i in range(len(parts)))
    out.append(f"""theorem ok : region.OK where
  cover := by decide +kernel
  parts := by
    intro p hp
    simp only [region, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with {arms}
{cases}
  exc := by decide +kernel
""")
    out.append("""/-- Each excepted lane near a binary32 number (`Mathri.Atan.F32.CR.Cert` checks that the number is
a hard case). -/
theorem near_ok : near.all (fun c => region.nearOK c.1 c.2.1 c.2.2.1 c.2.2.2) = true := by
  decide +kernel
""")
    out.append(f"theorem top_ok : top.all (fun J => {k} == 12 && Nat.ble {TOP} J) = true := by\n  decide +kernel\n")
    out.append(f"end Mathri.Atan.F32.CR.Cert.{name}\n")
    open(os.path.join(OUT, name + ".lean"), "w", encoding="utf-8", newline="\n").write(as_module("\n".join(out), private=PRIVATE))
    return name


def index(names):
    out = ["/-\nGenerated by tools/gen_asinf_cert.py: every region of the binary32 asin certificates.\n-/"]
    out += [f"import Mathri.Atan.F32.CR.Cert.{names[KB][0]}" for KB in KBS]
    out.append("import Mathri.Atan.F32.CR.Cells")
    out.append(f"""
namespace Mathri.Atan.F32.CR.Cert

open Mathri.LaneGeo Mathri.F32

/-- A region of the midpoints `μ = (2^24 + 2J + 1)·2^(k-36)`: its checks of points, with the margin
`{K}·2^-{MG}`, and the constants `cos`, `sin` at `2^i·d`, `d = 2^(k-35)`, and at
`μ0 = (2^24 + 1)·2^(k-36)` times `2^kn/2^kp`, with `E0 + kn = 150 + kp`; each excepted lane is near
one listed word (`listed`), or in the last binade (`k = 12`) at `J ≥ {TOP}`. -/
structure AsinOK (R : RegionR) (listed : ℕ → Bool) (k kp kn : ℕ) : Prop where
  ok : R.OK
  parts : R.parts ≠ []
  P : R.C.P = {P}
  K : R.C.K = {K}
  M : R.C.M = {MG}
  pt : R.C.pt = true
  Kx : R.Kx = {K}
  Mx : R.Mx = {MG}
  len : R.cs.length = {L}
  cs : trigListOK {P} (2 ^ (k + 13)) R.cs = true
  c : trigQ {P} (2 ^ (k + {13 + L})) 0 0 R.c = true
  st0 : trigOK {P} ((2 ^ 24 + 1) * 2 ^ (k + 12)) kp kn R.st0.bLo R.st0.bHi R.st0.aLo R.st0.aHi = true
  E0 : R.st0.E + kn = 150 + kp
  near : ∀ J ∈ R.hard, (∃ dd N E : ℕ, R.nearOK J dd N E = true ∧ listed (nearWord E dd N) = true) ∨
    (k = 12 ∧ {TOP} ≤ J)

theorem near_of {{R : RegionR}} {{k : ℕ}} {{near : List (ℕ × ℕ × ℕ × ℕ)}} {{top : List ℕ}}
    {{listed : ℕ → Bool}} (hh : R.hard = near.map (·.1) ++ top)
    (ha : near.all (fun c => R.nearOK c.1 c.2.1 c.2.2.1 c.2.2.2) = true)
    (hl : near.all (fun c => listed (nearWord c.2.2.2 c.2.1 c.2.2.1)) = true)
    (ht : top.all (fun J => k == 12 && Nat.ble {TOP} J) = true) :
    ∀ J ∈ R.hard, (∃ dd N E : ℕ, R.nearOK J dd N E = true ∧ listed (nearWord E dd N) = true) ∨
      (k = 12 ∧ {TOP} ≤ J) := by
  intro J hJ
  rw [hh, List.mem_append, List.mem_map] at hJ
  rcases hJ with ⟨c, hc, rfl⟩ | hJ
  · exact Or.inl ⟨c.2.1, c.2.2.1, c.2.2.2, List.all_eq_true.1 ha c hc, List.all_eq_true.1 hl c hc⟩
  · have := List.all_eq_true.1 ht J hJ
    simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at this
    exact Or.inr this
""")
    for field, f in (("region", lambda n, d: f"{n}.region"), ("kp", lambda n, d: str(d["kp"])),
                     ("kn", lambda n, d: str(d["kn"]))):
        typ = "RegionR" if field == "region" else "ℕ"
        nm = "asin" if field == "region" else f"asin{field}"
        out.append(f"/-- The {field} of the region of `asin` over the midpoints `μ = (2^24 + 2J + 1)·2^(k-36)`. -/\n"
                   f"def {nm} : ℕ → {typ}")
        out += [f"  | {names[KB][1]['k']} => {f(*names[KB])}" for KB in KBS]
        out.append(f"  | _ => {f(*names[KBS[0]])}\n")
    out.append(f"""/-- The regions of `asin`: their checks and their blocks. -/
theorem asin_spec : ∀ k, k ≤ 12 →
    AsinOK (asin k) Cells.asinListed k (asinkp k) (asinkn k) ∧
    (asin k).nb = (if k < 12 then 128 else {names[0][1]['nb']})""")
    for KB in KBS:
        n, d = names[KB]
        out.append(f"  | {d['k']}, _ => ⟨⟨{n}.ok, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, {n}.cs_ok, "
                   f"{n}.c_ok, {n}.st0_ok, rfl, near_of rfl {n}.near_ok (by decide +kernel) {n}.top_ok⟩, rfl⟩")
    out.append("  | k + 13, h => absurd h (by omega)")
    out.append("")
    out.append("end Mathri.Atan.F32.CR.Cert\n")
    open(os.path.join(DIR, "Cert.lean"), "w", encoding="utf-8", newline="\n").write(as_module("\n".join(out), private=PRIVATE))


# ---- the cell certificates (`cell`) ----

KCELL = 3218           # >= 2^(60-49) (pi/2) (1 + 2^-48): b = 2^-49 F, mu <= (pi/2) sin mu
TOP_CELL = 9572409     # in the last binade, mu_J >= 1.57056 > pi/2 - 2^-12 + b from J = TOP_CELL on
NB_TOP = -(-TOP_CELL // N)
OUT_CELL = os.path.join(DIR, "CellPoly", "CertAsin")


def region_cell(KB):
    k = KB + 12
    nd = 1 << (k + 12)
    n0 = 1 << (k + 36)
    s0 = dsin(Decimal(n0) / Decimal(2) ** 48)
    t = math.floor(float(s0.ln() / Decimal(2).ln()))
    while Decimal(2) ** t > s0:
        t -= 1
    while Decimal(2) ** (t + 1) <= s0:
        t += 1
    E0 = 150 + t
    kp, kn = max(E0 - 150, 0), max(150 - E0, 0)
    cs = [trig_enc(nd << i) for i in range(L)]
    R = trig_enc(nd << L)
    c0 = trig_enc(n0, kp, kn)
    for i, c in enumerate(cs):
        assert trig_ok(nd << i, 0, 0, *c)
    assert trig_ok(nd << L, 0, 0, *R) and trig_ok(n0, kp, kn, *c0)
    return dict(KB=KB, k=k, nd=nd, n0=n0, cs=cs, R=R, st0=(c0[2], c0[3], c0[0], c0[1], E0), kp=kp, kn=kn,
                nb=(1 << (24 - L)) if KB < 0 else NB_TOP)


def near_list():
    src = open(os.path.join(DIR, "CellPoly", "TMD.lean"), encoding="utf-8").read()
    body = re.search(r"^-- BEGIN asinfCellNear$(.*?)^-- END asinfCellNear$", src, re.M | re.S).group(1)
    return [(int(a, 16), int(b)) for a, b in re.findall(r"\((0x[0-9a-f]+), ([0-9]+)\)", body)]


def near_params_k(d, J, K_, M_):
    lo, hi, E = lane(d, J)
    mg = cl(hi, K_, M_)
    for dd in (0, 1, 2):
        if lo - mg >= 1 << (P + dd - 1) and hi + mg < 1 << (P + dd):
            s = grid(E, dd)
            n = (hi + mg) >> s
            assert lo - mg > (n - 1) << s and n << s >= lo - mg, ("near", J)
            return dd, n, E
    return None


def g25n48(n):
    """`g25 n·2^48` (`Mathri.Atan.F32.CR.CellPoly.g25N48`), for n >= 103·2^24."""
    return ((1 << 24) + n % (1 << 24)) << (n // (1 << 24) - 103)


def g25_of(F):
    """The cell n of the 25-bit grid that holds F > 2^-50 (not on the grid)."""
    e = math.floor(float(F.ln() / Decimal(2).ln()))
    while Decimal(2) ** e > F:
        e -= 1
    while Decimal(2) ** (e + 1) <= F:
        e += 1
    q = int(F / Decimal(2) ** (e - 24))
    n = (e + 127) * (1 << 24) + q - (1 << 24)
    assert Decimal(g25n48(n)) / Decimal(2) ** 48 < F < Decimal(g25n48(n + 1)) / Decimal(2) ** 48
    return n


DL = (1 << 48) * ((1 << 49) - 1)
DU = (1 << 48) * ((1 << 49) + 1)


def make_scell(w, mg):
    """`Mathri.Atan.F32.CR.CellPoly.SCell` of the input w in its cell n, checked as `scellOK`: with
    the margin 2^-49 F when mg (an input near a flagged lane, not listed)."""
    x = wval(w)
    n = g25_of(dasin(x))
    lo, hi = g25n48(n), g25n48(n + 1)
    a, b = trig_enc(lo), trig_enc(hi)
    xn, xd = word_q(w)
    dl, du = (lo, hi) if mg else (0, 0)
    assert (n >= 103 << 24 and (1 << 49) * lo <= ((1 << 49) - 1) * (3 << 47) and hi <= 3 << 47
            and trig_ok(lo, 0, 0, *a) and trig_ok(hi, 0, 0, *b)
            and (a[3] * DL + dl * a[1]) * xd < (1 << P) * DL * xn
            and (1 << 97) * DU ** 2 * xn + (2 * du * b[1] * DU + (1 << 96) * du ** 2) * xd
            < 2 * b[2] * DU ** 2 * xd), hex(w)
    return w, n, mg, a, b


def cell_job(KB):
    d = region_cell(KB)
    exc = simulate(d, W, Q, KCELL, MG, pt=True)
    return KB, d, exc


CELL_HEADER = """/-
Generated by tools/gen_asinf_cert.py cell: {what}
-/
import Mathri.F32.TrigEnc

namespace Mathri.Atan.F32.CR.CellPoly.CertAsin.{name}

open Mathri.LaneGeo Mathri.F32

set_option maxRecDepth 100000
"""


def emit_cell(d, exc, near, skip):
    KB, k = d["KB"], d["k"]
    name = f"Asin{ename(KB)}"
    E0 = d["st0"][4]
    what = (f"the points `μ_J = (2^24 + J)·2^({KB}-24)` of the 25-bit grid for `asin`, "
            f"`sin μ_J = sin(μ0 + J·d)·2^{d['kn']}/2^{d['kp']}·2^({E0}-150)`, `d = 2^({KB}-24)`.")
    out = [CELL_HEADER.format(what=what, name=name)]
    out.append(f"/-- The lanes' parameters. -/\ndef cfg : HCfg := ⟨{W}, {P}, {Q}, {KCELL}, {MG}, true, true⟩\n")
    out.append(f"/-- `cos` and `sin` at `2^i·d`. -/\ndef cs : List RQ := {lst(rq(c) for c in d['cs'])}\n")
    out.append(f"/-- `cos` and `sin` at `2^{L}·d`. -/\ndef c : RQ := {rq(d['R'])}\n")
    aLo, aHi, bLo, bHi, _ = d["st0"]
    out.append(f"def st0 : HSt := ⟨{aLo}, {aHi}, {bLo}, {bHi}, {E0}⟩\n")
    out.append(f"/-- The excepted lanes, as (block, lane). -/\ndef exc : List (ℕ × ℕ) := "
               f"{lst(f'({b}, {l})' for b, l in exc)}\n")
    out.append(f"/-- The excepted lanes near one binary32 number: (J, dd, N, E). -/\n"
               f"def near : List (ℕ × ℕ × ℕ × ℕ) := {lst(f'({J}, {dd}, {n}, {E})' for J, dd, n, E, _ in near)}\n")
    out.append(f"/-- The excepted lanes above every point near an input below 1. -/\n"
               f"def top : List ℕ := {lst(str(J) for J in skip)}\n")
    parts = [(b0, min(PART, d["nb"] - b0)) for b0 in range(0, d["nb"], PART)]
    out.append(f"""/-- The region of this module. -/
def region : RegionR where
  C := cfg
  cs := cs
  st0 := st0
  c := c
  exc := exc
  Kx := {KCELL}
  Mx := {MG}
  hard := near.map (·.1) ++ top
  nb := {d['nb']}
  parts := {lst(f'({a}, {b})' for a, b in parts)}
""")
    out.append(f"theorem cs_ok : trigListOK {P} {d['nd']} cs = true := by\n  decide +kernel\n")
    out.append(f"theorem c_ok : trigQ {P} {d['nd'] << L} 0 0 c = true := by\n  decide +kernel\n")
    out.append(f"theorem st0_ok : trigOK {P} {d['n0']} {d['kp']} {d['kn']} st0.bLo st0.bHi st0.aLo st0.aHi = true := by\n"
               f"  decide +kernel\n")
    for i, (b0, nb) in enumerate(parts):
        out.append(f"theorem check_{i} : checkR cfg cs st0 c exc {b0} {nb} = true := by\n  decide +kernel\n")
    arms = " | ".join("rfl" for _ in parts)
    cases = "\n".join(f"    · exact check_{i}" for i in range(len(parts)))
    out.append(f"""theorem ok : region.OK where
  cover := by decide +kernel
  parts := by
    intro p hp
    simp only [region, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with {arms}
{cases}
  exc := by decide +kernel
""")
    out.append("""/-- Each excepted lane near a binary32 number (`Mathri.Atan.F32.CR.CellPoly.CertAsin` checks that
the number is listed). -/
theorem near_ok : near.all (fun c => region.nearOK c.1 c.2.1 c.2.2.1 c.2.2.2) = true := by
  decide +kernel
""")
    out.append(f"theorem top_ok : top.all (fun J => {k} == 12 && Nat.ble {TOP_CELL} J) = true := by\n  decide +kernel\n")
    out.append(f"end Mathri.Atan.F32.CR.CellPoly.CertAsin.{name}\n")
    open(os.path.join(OUT_CELL, name + ".lean"), "w", encoding="utf-8", newline="\n").write(
        as_module("\n".join(out), private=PRIVATE))
    return name


def index_cell(names, cells):
    sc = [f"⟨{w}, {n}, {'true' if mg else 'false'}, {rq(a)}, {rq(b)}⟩" for w, n, mg, a, b in cells]
    out = ["/-\nGenerated by tools/gen_asinf_cert.py cell: every region of the certificate of "
           "`Mathri.TMD.asinf_cell`, and its listed inputs.\n-/"]
    out += [f"import Mathri.Atan.F32.CR.CellPoly.CertAsin.{names[KB][0]}" for KB in KBS]
    out.append("import Mathri.Atan.F32.CR.CellPoly.CellTrig")
    out.append("import Mathri.Atan.F32.CR.CellPoly.TMD")
    out.append(f"""
namespace Mathri.Atan.F32.CR.CellPoly.CertAsin

open Mathri.LaneGeo Mathri.F32 Mathri.Atan.F32.CR.CellPoly

set_option maxRecDepth 100000

/-- The inputs of `asin` checked directly: the listed ones, each in its cell, then those near a
flagged lane but not listed, with the margin. -/
def cells : List SCell := {lst(sc)}

/-- The words checked directly with the margin. -/
def mlisted (w : ℕ) : Bool := cells.any (fun c => c.mg && c.w == w)

/-- The words listed in `Mathri.TMD.asinfCellNear`, and those checked directly with the margin. -/
def listed (w : ℕ) : Bool := (Mathri.TMD.asinfCellNear.lookup w).isSome || mlisted w

/-- A region of the points `μ = (2^24 + J)·2^(k-36)` of the 25-bit grid: its checks of points, with
the margin `{KCELL}·2^-{MG}`, and the constants `cos`, `sin` at `2^i·d`, `d = 2^(k-36)`, and at
`μ0 = 2^(k-12)` times `2^kn/2^kp`, with `E0 + kn = 150 + kp`; each excepted lane is near one listed
word, or in the last binade (`k = 12`) at `J ≥ {TOP_CELL}`. -/
structure AsinCellOK (R : RegionR) (k kp kn : ℕ) : Prop where
  ok : R.OK
  parts : R.parts ≠ []
  P : R.C.P = {P}
  K : R.C.K = {KCELL}
  M : R.C.M = {MG}
  pt : R.C.pt = true
  Kx : R.Kx = {KCELL}
  Mx : R.Mx = {MG}
  len : R.cs.length = {L}
  cs : trigListOK {P} (2 ^ (k + 12)) R.cs = true
  c : trigQ {P} (2 ^ (k + {12 + L})) 0 0 R.c = true
  st0 : trigOK {P} (2 ^ (k + 36)) kp kn R.st0.bLo R.st0.bHi R.st0.aLo R.st0.aHi = true
  E0 : R.st0.E + kn = 150 + kp
  near : ∀ J ∈ R.hard, (∃ dd N E : ℕ, R.nearOK J dd N E = true ∧ listed (nearWord E dd N) = true) ∨
    (k = 12 ∧ {TOP_CELL} ≤ J)

theorem near_of {{R : RegionR}} {{k : ℕ}} {{near : List (ℕ × ℕ × ℕ × ℕ)}} {{top : List ℕ}}
    (hh : R.hard = near.map (·.1) ++ top)
    (ha : near.all (fun c => R.nearOK c.1 c.2.1 c.2.2.1 c.2.2.2) = true)
    (hl : near.all (fun c => listed (nearWord c.2.2.2 c.2.1 c.2.2.1)) = true)
    (ht : top.all (fun J => k == 12 && Nat.ble {TOP_CELL} J) = true) :
    ∀ J ∈ R.hard, (∃ dd N E : ℕ, R.nearOK J dd N E = true ∧ listed (nearWord E dd N) = true) ∨
      (k = 12 ∧ {TOP_CELL} ≤ J) := by
  intro J hJ
  rw [hh, List.mem_append, List.mem_map] at hJ
  rcases hJ with ⟨c, hc, rfl⟩ | hJ
  · exact Or.inl ⟨c.2.1, c.2.2.1, c.2.2.2, List.all_eq_true.1 ha c hc, List.all_eq_true.1 hl c hc⟩
  · have := List.all_eq_true.1 ht J hJ
    simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at this
    exact Or.inr this
""")
    for field, f in (("region", lambda n, d: f"{n}.region"), ("kp", lambda n, d: str(d["kp"])),
                     ("kn", lambda n, d: str(d["kn"]))):
        typ = "RegionR" if field == "region" else "ℕ"
        nm = "asin" if field == "region" else f"asin{field}"
        out.append(f"/-- The {field} of the region of `asin` over the points `μ = (2^24 + J)·2^(k-36)`. -/\n"
                   f"def {nm} : ℕ → {typ}")
        out += [f"  | {names[KB][1]['k']} => {f(*names[KB])}" for KB in KBS]
        out.append(f"  | _ => {f(*names[KBS[0]])}\n")
    out.append(f"""/-- The regions of `asin`: their checks and their blocks. -/
theorem asin_spec : ∀ k, k ≤ 12 →
    AsinCellOK (asin k) k (asinkp k) (asinkn k) ∧
    (asin k).nb = (if k < 12 then {1 << (24 - L)} else {NB_TOP})""")
    for KB in KBS:
        n, d = names[KB]
        out.append(f"  | {d['k']}, _ => ⟨⟨{n}.ok, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, {n}.cs_ok, "
                   f"{n}.c_ok, {n}.st0_ok, rfl, near_of rfl {n}.near_ok (by decide +kernel) {n}.top_ok⟩, rfl⟩")
    out.append("  | k + 13, h => absurd h (by omega)\n")
    out.append("theorem cells_ok : cells.all scellOK = true := by\n  decide +kernel\n")
    out.append("theorem cells_cover :\n    Mathri.TMD.asinfCellNear.all (fun p => cells.any (fun c => c.w == p.1 && c.n == p.2)) = true := by\n"
               "  decide +kernel\n")
    out.append("end Mathri.Atan.F32.CR.CellPoly.CertAsin\n")
    open(os.path.join(DIR, "CellPoly", "CertAsin.lean"), "w", encoding="utf-8", newline="\n").write(
        as_module("\n".join(out), private=PRIVATE))


def main_cell():
    os.makedirs(OUT_CELL, exist_ok=True)
    near_l = dict(near_list())
    import pickle
    cache = os.path.join(ROOT, ".lake", "gen_asinf_cert_cell.pkl")
    sims = pickle.load(open(cache, "rb")) if os.path.exists(cache) else {}
    todo = [KB for KB in KBS if KB not in sims or sims[KB][0] != region_cell(KB)]
    if todo:
        from multiprocessing import Pool
        with Pool(int(os.environ.get("NJOBS", "4"))) as pool:
            for KB, d, exc in pool.imap_unordered(cell_job, todo):
                sims[KB] = (d, exc)
        pickle.dump(sims, open(cache, "wb"))
    names, results, unlisted = {}, {}, []
    for KB in KBS:
        d, exc = sims[KB]
        names[KB] = (f"Asin{ename(KB)}", d)
        near, skip = [], []
        for b, l in exc:
            J = b * N + l
            if lane_ok(d, J, KCELL, MG, pt=True):
                continue
            p = near_params_k(d, J, KCELL, MG)
            if p is None:
                assert KB == 0 and J >= TOP_CELL, ("lane straddles a binade", KB, J)
                skip.append(J)
                continue
            dd, n, E = p
            w = word_of_point(E, dd, n)
            if w not in near_l:
                if KB == 0 and J >= TOP_CELL:
                    skip.append(J)
                    continue
                unlisted.append(w)
            near.append((J, dd, n, E, w))
        results[KB] = (d, exc, near, skip)
        print(f"Asin{KB}: {d['nb']} blocks, {len(exc)} excepted, {len(near)} near, {len(skip)} top",
              file=sys.stderr, flush=True)
    print("near lanes at unlisted words, checked with the margin: " + ", ".join(f"{w:#x}" for w in unlisted),
          file=sys.stderr, flush=True)
    cells = [make_scell(w, False) for w, _ in near_list()] + [make_scell(w, True) for w in sorted(set(unlisted))]
    for (w, n), c in zip(near_list(), cells):
        assert c[1] == n, ("listed cell", hex(w))
    for KB, (d, exc, near, skip) in results.items():
        emit_cell(d, exc, near, skip)
    index_cell(names, cells)


def main():
    only = sys.argv[1:]
    if only == ["cell"]:
        return main_cell()
    index_only = only == ["--index"]
    os.makedirs(OUT, exist_ok=True)
    hard = dict(hard_list())
    names = {}
    results = {}
    nears = set()
    for KB in KBS:
        d = region_data(KB)
        names[KB] = (f"Asin{ename(KB)}", d)
        if index_only or (only and f"Asin{KB}" not in only):
            continue
        exc = simulate(d, W, Q, K, MG, pt=True)
        near, skip = [], []
        for b, l in exc:
            J = b * N + l
            if lane_ok(d, J, K, MG, pt=True):
                continue
            p = near_params(d, J)
            if p is None:
                assert KB == 0 and J >= TOP, ("lane straddles a binade", KB, J)
                skip.append(J)
                continue
            dd, n, E = p
            w = word_of_point(E, dd, n)
            assert w in hard, ("near lane at an unlisted word", KB, J, hex(w))
            near.append((J, dd, n, E, w))
            nears.add(w)
        results[KB] = (d, exc, near, skip)
        print(f"Asin{KB}: {d['nb']} blocks, {len(exc)} excepted, {len(near)} near, {len(skip)} top",
              file=sys.stderr, flush=True)
    if index_only:
        index(names)
        return
    hc = []
    for w, y in hard_list():
        c, r = make_cell(w)
        assert c is not None and r == y, (hex(w), hex(r), hex(y))
        hc.append(c)
    print(f"asin: {len(hc)} hard cells", file=sys.stderr)
    if only:
        return
    emit_cells(hc)
    for KB, (d, exc, near, skip) in results.items():
        emit(d, exc, near, skip)
    index(names)


if __name__ == "__main__":
    main()
