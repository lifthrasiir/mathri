#!/usr/bin/env python3
"""Write the kernel certificates of the binary32 asinh and acosh table-maker's dilemma, from the output
side (Mathri.Asinh.F32.CR.Cert).

If F(y) - b and F(y) + b round apart (F = asinh or acosh, b = 16 2^-53 |F(y)|), a midpoint mu of the
binary32 grid lies within b of F(y), and y lies within K 2^-M G(mu) of G(mu), G = sinh or cosh. For
each output binade 2^KB, -13 <= KB <= 6 (k = KB + 13), the midpoints are
mu_J = (2^24 + 2J + 1) 2^(KB-24), and

  G(mu_J) = (A rho^J -+ B tau^J) 2^(E0-150),  rho = e^(2^(KB-23)), tau = 1/rho,

which `Mathri.LaneGeo.checkH` checks against the binary32 grid points (`pt`). A lane the rows flag is
checked alone; failing that, it is near exactly one binary32 number (`Mathri.LaneGeo.nearH`), which is
a listed hard case of `Mathri.TMD.asinhfHard` (`acoshfHard`) or is checked directly (a cell).

Usage: python tools/gen/hyp/gen_asinhf_cert.py [--index | REGION...]
"""
import math
import os
import re
import struct
import sys
from decimal import Decimal, getcontext

import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
from lanescale import L, N, P, cl, enc, ename, grid, lst
from lanehyp import lane, lane_ok, simulate
from leanmod import as_module

# The lemmas these modules use only themselves (see `as_module`).
PRIVATE = r'check_\d+|near_of'

getcontext().prec = 80
EMIN = -13
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../..")
OUT = os.path.join(ROOT, "Mathri", "Asinh", "F32", "CR", "Cert")
MG = 60                 # the margin is K/2^MG of the lane
FUNCS = {
    # name: (sg, KBmin, Q, W)
    "Asinh": (False, -13, P + 13, 2 * P + 17),
    "Acosh": (True, -12, P + 2, 2 * P + 6),
}
TOP = Decimal(2) ** 128


def wide(q, sh=0):
    """`enc` with room for `Mathri.F32.expOK`'s own error at exponents that are not powers of two."""
    lo, hi = enc(q, sh)
    s = (hi >> 72) + 64
    return max(lo - s, 0), hi + s


def margin_k(fn, KB):
    """K with |y - G(mu)| <= K 2^-MG G(mu) whenever |F(y) - mu| <= 16 2^-53 |F(y)|, mu < 2^(KB+1)."""
    mu = Decimal(2) ** (KB + 1)
    f = (1 + mu) if fn == "Asinh" else mu
    return int((16 * f * Decimal(2) ** (MG - 53) * (1 + Decimal(2) ** -20)).to_integral_value("ROUND_CEILING"))


def gfun(fn, x):
    return (x.exp() + (-x).exp()) / 2 if fn == "Acosh" else (x.exp() - (-x).exp()) / 2


def ffun(fn, y):
    return (y + (y * y - 1).sqrt()).ln() if fn == "Acosh" else (y + (y * y + 1).sqrt()).ln()


def f2w(f):
    return struct.unpack("<I", struct.pack("<f", f))[0]


def region_data(fn, KB):
    sg = FUNCS[fn][0]
    mu0 = Decimal((1 << 24) + 1) * Decimal(2) ** (KB - 24)
    h = Decimal(2) ** (KB - 23)
    g = gfun(fn, mu0)
    t = math.floor(float(g.ln() / Decimal(2).ln()))
    while Decimal(2) ** t > g:
        t -= 1
    while Decimal(2) ** (t + 1) <= g:
        t += 1
    E0 = 150 + t
    A = wide(mu0, 149 - E0)
    B = wide(-mu0, 149 - E0)
    cs = [enc(h * (1 << i)) for i in range(L)]
    ds = [enc(-h * (1 << i)) for i in range(L)]
    # the midpoints up to the first above F(2^128)
    if KB < 6:
        nb = 128
    else:
        top = ffun(fn, TOP)
        J = int((top / h - (1 << 23) - Decimal(1) / 2).to_integral_value("ROUND_FLOOR")) + 1
        nb = -(-(J + 1) // N)
    return dict(fn=fn, KB=KB, k=KB - EMIN, sg=sg, cs=cs, ds=ds, R=enc(h * N), S=enc(-h * N),
                st0=(A[0], A[1], B[0], B[1], E0), kn=max(149 - E0, 0), kp=max(E0 - 149, 0), nb=nb,
                K=margin_k(fn, KB))


def hard_list(fn):
    src = open(os.path.join(ROOT, "Mathri", "Asinh", "F32", "CR", "TMD.lean"), encoding="utf-8").read()
    body = re.search(rf"^-- BEGIN {fn.lower()}fHard$(.*?)^-- END {fn.lower()}fHard$", src, re.M | re.S).group(1)
    return [(int(a, 16), int(b, 16)) for a, b in re.findall(r"\((0x[0-9a-f]+), (0x[0-9a-f]+)\)", body)]


def near_params(d, J):
    """(dd, N, E): lane J has exactly one grid point N 2^s within its margin, in one binade dd."""
    lo, hi, E = lane(d, J, d["sg"])
    mg = cl(hi, d["K"], MG)
    for dd in (0, 1, 2):
        if lo - mg >= 1 << (P + dd - 1) and hi + mg < 1 << (P + dd):
            s = grid(E, dd)
            n = (hi + mg) >> s
            assert lo - mg > (n - 1) << s and n << s >= lo - mg, ("near", J)
            return dd, n, E
    raise ValueError(("near lane straddles a binade", d["fn"], d["KB"], J))


def word_of_point(E, dd, n):
    """The binary32 word of N 2^ulpE(E - 151 + dd)."""
    KB = E - 151 + dd
    if KB >= -126:
        assert 1 << 23 <= n < 1 << 24
        return (KB + 127 << 23) + n - (1 << 23)
    assert n < 1 << 23
    return n


def wval(w):
    e = w >> 23
    m = w & 0x7fffff
    return Decimal(m) * Decimal(2) ** -149 if e == 0 else Decimal((1 << 23) + m) * Decimal(2) ** (e - 150)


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


def make_cell(fn, w, bn, bd):
    """`Mathri.Asinh.F32.CR.HCell` of input w (its result's cell), checked as `cellOK` checks it."""
    y = wval(w)
    F = ffun(fn, y)
    r = f2w(float(F))
    Fr = wval(r)
    if Fr > F and abs(Fr - F) > abs(wval(r - 1) - F):
        r -= 1
    if Fr < F and abs(Fr - F) > abs(wval(r + 1) - F):
        r += 1
    Ng, kk = (1 << 23) + (r & 0x7fffff), (r >> 23) - 103
    lo, hi = cell_lo(Ng, kk), cell_hi(Ng, kk)
    p = wide(Decimal(lo) / Decimal(2) ** 48)
    q = wide(-Decimal(lo) / Decimal(2) ** 48)
    p2 = wide(Decimal(hi) / Decimal(2) ** 48)
    q2 = wide(-Decimal(hi) / Decimal(2) ** 48)
    c = (w, Ng, kk, p[0], p[1], q[0], q[1], p2[0], p2[1], q2[0], q2[1])
    xn, xd = word_q(w)
    D, U, Dm = bd * bd, bd * bd + bn * bd + bn * bn, bd * bd - bn * bd
    assert 1 <= kk <= 30 and 2 * bn <= bd
    if FUNCS[fn][0]:
        ok = (p[1] * U + q[1] * D) * xd < 2 ** 97 * xn * D < (p2[0] * Dm + q2[0] * D) * xd
    else:
        ok = p[1] * U * xd < 2 ** 97 * xn * D + q[0] * Dm * xd and \
            2 ** 97 * xn * D + q2[1] * U * xd < p2[0] * Dm * xd
    return c if ok else None, r


HEADER = """/-
Generated by tools/gen/hyp/gen_asinhf_cert.py: {what}
-/
{imports}

namespace Mathri.Asinh.F32.CR.{ns}

open Mathri.LaneGeo Mathri.F32

set_option maxRecDepth 100000
"""
PART = 32


def cell_str(c):
    return "⟨" + ", ".join(str(x) for x in c) + "⟩"


def emit_cells(cells):
    out = [HEADER.format(what="the inputs of the binary32 asinh and acosh checked directly: the hard "
                              "cases, and the other inputs near an excepted lane.",
                         imports="import Mathri.Asinh.F32.CR.Cell\nimport Mathri.Asinh.F32.CR.TMD", ns="Cells")]
    out.append("open Mathri.Asinh.F32.CR Mathri.TMD\n")
    for fn in FUNCS:
        low, sg = fn.lower(), "true" if FUNCS[fn][0] else "false"
        hc, gc = cells[fn]
        out.append(f"/-- The hard cases of `{low}`. -/\ndef {low}Hard : List HCell := {lst(cell_str(c) for c in hc)}\n")
        out.append(f"/-- The other inputs of `{low}` near an excepted lane. -/\n"
                   f"def {low}Good : List HCell := {lst(cell_str(c) for c in gc)}\n")
        out.append(f"theorem {low}Hard_ok : {low}Hard.all (hardCellOK {sg} {low}fHard) = true := by\n  decide +kernel\n")
        out.append(f"theorem {low}Good_ok : {low}Good.all (goodCellOK {sg}) = true := by\n  decide +kernel\n")
        out.append(f"theorem {low}Hard_cover : {low}fHard.all (fun p => {low}Hard.any (·.w == p.1)) = true := by\n"
                   f"  decide +kernel\n")
        out.append(f"/-- The words checked directly. -/\ndef {low}Listed (w : ℕ) : Bool :=\n"
                   f"  ({low}fHard.lookup w).isSome || {low}Good.any (·.w == w)\n")
    out.append("end Mathri.Asinh.F32.CR.Cells\n")
    open(os.path.join(ROOT, "Mathri", "Asinh", "F32", "CR", "Cells.lean"), "w", encoding="utf-8",
         newline="\n").write(as_module("\n".join(out), private=PRIVATE))


def emit(d, exc, near):
    fn, KB, k = d["fn"], d["KB"], d["k"]
    sg, _, Q, W = FUNCS[fn]
    low = fn.lower()
    name = f"{fn}{ename(KB)}"
    g = "cosh" if sg else "sinh"
    op = "+" if sg else "-"
    what = (f"the midpoints `μ = (2^24 + 2J + 1)·2^({KB}-24)` of `{low}`, `{g} μ = (A·ρ^J {op} B·τ^J)·2^({d['st0'][4]}-150)`, "
            f"`ρ = e^(2^({KB}-23))`, `τ = 1/ρ`.")
    out = [HEADER.format(what=what, ns=f"Cert.{name}", imports="import Mathri.F32.ExpEnc\nimport Mathri.F32.LaneHyp\n"
                                                              "import Mathri.Asinh.F32.CR.Cells")]
    out.append(f"/-- The lanes' parameters. -/\ndef cfg : HCfg := ⟨{W}, {P}, {Q}, {d['K']}, {MG}, "
               f"{'true' if sg else 'false'}, true⟩\n")
    for nm, xs in (("cLo", [x[0] for x in d["cs"]]), ("cHi", [x[1] for x in d["cs"]]),
                   ("dLo", [x[0] for x in d["ds"]]), ("dHi", [x[1] for x in d["ds"]])):
        out.append(f"def {nm} : List ℕ := {lst(xs)}\n")
    aLo, aHi, bLo, bHi, E0 = d["st0"]
    out.append(f"def st0 : HSt := ⟨{aLo}, {aHi}, {bLo}, {bHi}, {E0}⟩\n")
    out.append(f"def rLo : ℕ := {d['R'][0]}\n\ndef rHi : ℕ := {d['R'][1]}\n")
    out.append(f"def sLo : ℕ := {d['S'][0]}\n\ndef sHi : ℕ := {d['S'][1]}\n")
    out.append(f"/-- The excepted lanes, as (block, lane). -/\ndef exc : List (ℕ × ℕ) := "
               f"{lst(f'({b}, {l})' for b, l in exc)}\n")
    out.append(f"/-- The excepted lanes near one binary32 number: (J, dd, N, E). -/\n"
               f"def near : List (ℕ × ℕ × ℕ × ℕ) := {lst(f'({J}, {dd}, {n}, {E})' for J, dd, n, E, _, _ in near)}\n")
    parts = [(b0, min(PART, d["nb"] - b0)) for b0 in range(0, d["nb"], PART)]
    out.append(f"""/-- The region of this module. -/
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
  Kx := {d['K']}
  Mx := {MG}
  hard := near.map (·.1)
  nb := {d['nb']}
  parts := {lst(f'({a}, {b})' for a, b in parts)}
""")
    n = 1 << (k + 12)
    m0 = ((1 << 24) + 1) << (k + 11)
    out.append(f"theorem cs_ok : expListOK {P} {n} cLo cHi = true := by\n  decide +kernel\n")
    out.append(f"theorem ds_ok : expNListOK {P} {n} dLo dHi = true := by\n  decide +kernel\n")
    out.append(f"theorem r_ok : expOK {P} false {n << L} 0 0 rLo rHi = true := by\n  decide +kernel\n")
    out.append(f"theorem s_ok : expOK {P} true {n << L} 0 0 sLo sHi = true := by\n  decide +kernel\n")
    out.append(f"theorem a_ok : expOK {P} false {m0} {d['kp']} {d['kn']} st0.aLo st0.aHi = true := by\n"
               f"  decide +kernel\n")
    out.append(f"theorem b_ok : expOK {P} true {m0} {d['kp']} {d['kn']} st0.bLo st0.bHi = true := by\n"
               f"  decide +kernel\n")
    for i, (b0, nb) in enumerate(parts):
        out.append(f"theorem check_{i} : checkH cfg cLo cHi dLo dHi st0 rLo rHi sLo sHi exc {b0} {nb} = true := by\n"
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
  exc := by decide +kernel
""")
    out.append(f"""/-- Each excepted lane near a binary32 number: the number is checked directly. -/
theorem near_ok : near.all (fun c => region.nearOK c.1 c.2.1 c.2.2.1 c.2.2.2 &&
    Cells.{low}Listed (nearWord c.2.2.2 c.2.1 c.2.2.1)) = true := by
  decide +kernel
""")
    out.append(f"end Mathri.Asinh.F32.CR.Cert.{name}\n")
    open(os.path.join(OUT, name + ".lean"), "w", encoding="utf-8", newline="\n").write(
        as_module("\n".join(out), private=PRIVATE, private_imports=r"Mathri\.F32\.ExpEnc"))
    return name


def index(names):
    mods = [names[(f, KB)][0] for f in FUNCS for KB in range(FUNCS[f][1], 7)]
    out = ["/-\nGenerated by tools/gen/hyp/gen_asinhf_cert.py: every region of the binary32 asinh and acosh "
           "certificates.\n-/"]
    out += [f"import Mathri.Asinh.F32.CR.Cert.{m}" for m in mods]
    out.append(f"""
namespace Mathri.Asinh.F32.CR.Cert

open Mathri.LaneGeo Mathri.F32

/-- A region of the midpoints `μ = (2^24 + 2J + 1)·2^(k-37)`: its checks of points, with the margin
`K·2^-{MG}`, and the constants `ρ = e^(2^(k-36))`, `τ = 1/ρ`, `A = e^μ0·2^kn/2^kp` and
`B = e^-μ0·2^kn/2^kp`, `μ0 = (2^24 + 1)·2^(k-37)`, with `E0 + kn = 149 + kp`; each excepted lane
near a binary32 number is near one listed word (`listed`). -/
structure HypOK (R : RegionH) (sg : Bool) (listed : ℕ → Bool) (Km k kp kn : ℕ) : Prop where
  ok : R.OK
  parts : R.parts ≠ []
  P : R.C.P = {P}
  K : R.C.K = Km
  M : R.C.M = {MG}
  sg : R.C.sg = sg
  pt : R.C.pt = true
  Kx : R.Kx = Km
  Mx : R.Mx = {MG}
  len : R.cLo.length = {L}
  cs : expListOK {P} (2 ^ (k + 12)) R.cLo R.cHi = true
  ds : expNListOK {P} (2 ^ (k + 12)) R.dLo R.dHi = true
  r : expOK {P} false (2 ^ (k + {12 + L})) 0 0 R.rLo R.rHi = true
  s : expOK {P} true (2 ^ (k + {12 + L})) 0 0 R.sLo R.sHi = true
  a : expOK {P} false ((2 ^ 24 + 1) * 2 ^ (k + 11)) kp kn R.st0.aLo R.st0.aHi = true
  b : expOK {P} true ((2 ^ 24 + 1) * 2 ^ (k + 11)) kp kn R.st0.bLo R.st0.bHi = true
  E0 : R.st0.E + kn = 149 + kp
  near : ∀ J ∈ R.hard, ∃ dd N E : ℕ, R.nearOK J dd N E = true ∧ listed (nearWord E dd N) = true

theorem near_of {{R : RegionH}} {{near : List (ℕ × ℕ × ℕ × ℕ)}} {{listed : ℕ → Bool}}
    (hh : R.hard = near.map (·.1))
    (ha : near.all (fun c => R.nearOK c.1 c.2.1 c.2.2.1 c.2.2.2 &&
      listed (nearWord c.2.2.2 c.2.1 c.2.2.1)) = true) :
    ∀ J ∈ R.hard, ∃ dd N E : ℕ, R.nearOK J dd N E = true ∧ listed (nearWord E dd N) = true := by
  intro J hJ
  rw [hh, List.mem_map] at hJ
  obtain ⟨c, hc, rfl⟩ := hJ
  have := List.all_eq_true.1 ha c hc
  simp only [Bool.and_eq_true] at this
  exact ⟨c.2.1, c.2.2.1, c.2.2.2, this.1, this.2⟩
""")
    for fn in FUNCS:
        sg, kbmin, _, _ = FUNCS[fn]
        low = fn.lower()
        kmin = kbmin - EMIN
        ds = [names[(fn, KB)] for KB in range(kbmin, 7)]
        for field, f in (("region", lambda n, d: f"{n}.region"), ("kp", lambda n, d: str(d["kp"])),
                         ("kn", lambda n, d: str(d["kn"])), ("K", lambda n, d: str(d["K"]))):
            typ = "RegionH" if field == "region" else "ℕ"
            nm = low if field == "region" else f"{low}{field}"
            out.append(f"/-- The {field} of the region of `{low}` over the midpoints `μ = (2^24 + 2J + 1)·2^(k-37)`. -/\n"
                       f"def {nm} : ℕ → {typ}")
            out += [f"  | {d['k']} => {f(n, d)}" for n, d in ds]
            out.append(f"  | _ => {f(*ds[0])}\n")
        nbs = [d["nb"] for _, d in ds]
        out.append(f"""/-- The regions of `{low}`: their checks and their blocks. -/
theorem {low}_spec : ∀ k, {kmin} ≤ k → k ≤ 19 →
    HypOK ({low} k) {'true' if sg else 'false'} Cells.{low}Listed ({low}K k) k ({low}kp k) ({low}kn k) ∧
    ({low} k).nb = (if k < 19 then 128 else {nbs[-1]})""")
        for n, d in ds:
            out.append(f"  | {d['k']}, _, _ => ⟨⟨{n}.ok, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, {n}.cs_ok, "
                       f"{n}.ds_ok, {n}.r_ok, {n}.s_ok, {n}.a_ok, {n}.b_ok, rfl, near_of rfl {n}.near_ok⟩, rfl⟩")
        for k0 in range(kmin):
            out.append(f"  | {k0}, h, _ => absurd h (by omega)")
        out.append(f"  | k + 20, _, h => absurd h (by omega)")
        out.append("")
    out.append("end Mathri.Asinh.F32.CR.Cert\n")
    open(os.path.join(ROOT, "Mathri", "Asinh", "F32", "CR", "Cert.lean"), "w", encoding="utf-8",
         newline="\n").write(as_module("\n".join(out), private=PRIVATE))


def main():
    only = sys.argv[1:]
    index_only = only == ["--index"]
    os.makedirs(OUT, exist_ok=True)
    names = {}
    nears = {fn: set() for fn in FUNCS}
    results = {}
    for fn in FUNCS:
        sg, kbmin, Q, W = FUNCS[fn]
        hard = dict(hard_list(fn))
        for KB in range(kbmin, 7):
            d = region_data(fn, KB)
            names[(fn, KB)] = (f"{fn}{ename(KB)}", d)
            if index_only or (only and f"{fn}{KB}" not in only):
                continue
            exc = simulate(d, W, Q, d["K"], MG, sg, pt=True)
            near = []
            for b, l in exc:
                J = b * N + l
                if lane_ok(d, J, sg, d["K"], MG, pt=True):
                    continue
                dd, n, E = near_params(d, J)
                w = word_of_point(E, dd, n)
                near.append((J, dd, n, E, w, w in hard))
                nears[fn].add(w)
            results[(fn, KB)] = (d, exc, near)
            print(f"{fn}{KB}: {d['nb']} blocks, {len(exc)} excepted, {len(near)} near", file=sys.stderr, flush=True)
    if index_only:
        index(names)
        return
    # the cells: every hard case, and every other input near an excepted lane
    cells = {}
    for fn in FUNCS:
        hard = hard_list(fn)
        hc = []
        for w, y in hard:
            c, r = make_cell(fn, w, 0, 1)
            assert c is not None and r == y, (fn, hex(w), hex(r), hex(y))
            hc.append(c)
        gc = []
        hw = {w for w, _ in hard}
        for w in sorted(nears[fn] - hw):
            c, _ = make_cell(fn, w, 0, 1)
            Ng, kk = c[1], c[2]
            c, _ = make_cell(fn, w, 16 * cell_hi(Ng, kk), 1 << 101)
            assert c is not None, (fn, "good cell fails", hex(w))
            gc.append(c)
        cells[fn] = (hc, gc)
        print(f"{fn}: {len(hc)} hard cells, {len(gc)} good cells", file=sys.stderr)
    if only:
        return
    emit_cells(cells)
    for (fn, KB), (d, exc, near) in results.items():
        emit(d, exc, near)
    index(names)


main()
