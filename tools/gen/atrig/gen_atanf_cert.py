#!/usr/bin/env python3
"""Write the kernel certificates of the binary32 atan cell axiom `Mathri.TMD.atanf_cell`
(Mathri.Atan.F32.CR.CellPoly.CertAtan).

Every binary32 x with 2^-12 <= x < 2^26 is x = (2^23 + J) 2^(e-23), -12 <= e <= 25. One region per e
(k = e + 12) covers J = 0 … 2^23 - 1: x = (Cn0 + J Un/2^L)/A with A = 2^max(23-e, 0). Its lanes,
blocks of 2^L, hold 2^P arctan x 2^sh by the Taylor series of `Mathri.LaneGeo.checkA`
(Mathri/F32/LaneAtan.lean). The enclosure of arctan at the first block of region 0, x = 2^-12, comes
from the series of arctan at 0 (`CertAtan.base`); every region ends inside the enclosure the next one
starts from. The regions are checked against every point of the 25-bit grid (binary32 values and
midpoints, `Mathri.LaneGeo.checkCellA`) with the margin 2^-50 arctan x of the axiom: every flagged
lane must be an input of `Mathri.TMD.atanfCellNear`, whose lane each module checks with no margin in
its listed cell (`Mathri.LaneGeo.RegionA.cellNear`).

Usage: python tools/gen/atrig/gen_atanf_cert.py cell
  writes Mathri/Atan/F32/CR/CellPoly/CertAtan/*.lean and CertAtan.lean.
"""
import json
import os
import re
import sys
import time
from decimal import getcontext
from fractions import Fraction

import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
from lanescale import ename, lst
from laneatan import G, a_rows, cdiv, lane
from lanetanh import Cfg, Rows
from leanmod import as_module


getcontext().prec = 120
P = 96
Q = P + 16
W = P + 1 + Q + 9
KC, MC = 12, 53
EMIN, EMAX = -12, 25
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../..")
LS = {e: 16 if e <= -6 else 15 if e <= -3 else 14 if e <= -2 else 13 for e in range(EMIN, EMAX + 1)}


def shift(e):
    """`150 - E`: the lanes hold 2^P arctan x 2^sh, in [2^(P-1), 2^(P+2))."""
    return -e if e <= -2 else 2 if e == -1 else 1


def geom(e, L):
    a = max(23 - e, 0)
    t = max(e - 23, 0)
    return 1 << a, (1 << 23) << t, (1 << L) << t


def choose_d(e, L, sh):
    """The fewest powers Dn whose remainder 2 ρ^(2H) stays below 2^(P-62) in lane units at the first
    block, where ρ is largest."""
    A, Cn0, Un = geom(e, L)
    rho2 = Fraction(Un * Un, A * A + Cn0 * Cn0)
    for Dn in range(1, 17):
        H = (Dn + 1) // 2
        if 2 * rho2 ** H * 2 ** (P + sh) < Fraction(2) ** (P - 62):
            assert L * Dn <= P, (e, L, Dn)
            return Dn
    raise ValueError(e)


def base_enc():
    """2^(P+12) arctan 2^-12, outward: h - h^3/3 + h^5/5 within h^7/(1 - h^2)."""
    h = Fraction(1, 1 << 12)
    s = h - h ** 3 / 3 + h ** 5 / 5
    err = h ** 7 / (1 - h ** 2)
    S = 1 << (P + 12)
    lo, hi = (s - err) * S, (s + err) * S
    return lo.numerator // lo.denominator, cdiv(hi.numerator, hi.denominator)


def region_params(e):
    L = LS[e]
    sh = shift(e)
    Dn = choose_d(e, L, sh)
    C = Cfg(W, P, Q, KC, MC, 2 * Dn, 150 - sh, False)
    return C, G(L, Dn, *geom(e, L)), 1 << (23 - L)


def rescale(t, sh0, sh1):
    """An enclosure at scale 2^sh0 as one at 2^sh1, outward."""
    if sh1 >= sh0:
        return t[0] << (sh1 - sh0), t[1] << (sh1 - sh0)
    d = sh0 - sh1
    return t[0] >> d, cdiv(t[1], 1 << d)


# ---- the cell certificates (`cell`) ----

KCELL, MCELL = 1, 50       # the margin 2^-50 arctan x of `Mathri.TMD.atanf_cell`
PART_CELL = 16
OUT_CELL = os.path.join(ROOT, "Mathri", "Atan", "F32", "CR", "CellPoly", "CertAtan")
CACHE_CELL = os.path.join(ROOT, ".lake", "gen_atanf_cert_cell")
CHUNK = 8                  # blocks per simulation job


def cell_params(e):
    C, g, nb = region_params(e)
    return Cfg(C.W, C.P, C.Q, KCELL, MCELL, C.D, C.E, True), g, nb


def near_list():
    """The listed inputs of `Mathri.TMD.atanfCellNear`, with their cells."""
    src = open(os.path.join(ROOT, "Mathri", "Atan", "F32", "CR", "CellPoly", "TMD.lean"),
               encoding="utf-8").read()
    body = re.search(r"^-- BEGIN atanfCellNear$(.*?)^-- END atanfCellNear$", src, re.M | re.S).group(1)
    return [(int(a, 16), int(b)) for a, b in re.findall(r"\((0x[0-9a-f]+), ([0-9]+)\)", body)]


def chain_cell():
    """The enclosure at the start of every block of every region (the chain alone, cheap)."""
    from laneatan import step, view_at
    ts = {}
    t = base_enc()
    for e in range(EMIN, EMAX + 1):
        C, g, nb = cell_params(e)
        ts[e] = []
        for b in range(nb):
            ts[e].append(t)
            t = step(C.D, view_at(C, g, b, t))
        ts[e].append(t)
        t = rescale(t, shift(e), shift(e + 1)) if e < EMAX else t
    return ts


def cell_job(args):
    """Run `blockCellT` over blocks b0 … b1 - 1 of region e; return the flagged lanes."""
    from lanescale import grid
    from lanetanh import Rows, block, flags
    from laneatan import view_at
    e, b0, b1, ts = args
    path = os.path.join(CACHE_CELL, f"{e}_{b0}.json")
    if os.path.exists(path):
        d = json.load(open(path))
        if d["ts"] == [list(t) for t in ts]:
            return e, b0, d["bad"]
    C, g, nb = cell_params(e)
    rw = Rows(C.W)
    rows = a_rows(C.W, C.P, g.L, g.Dn)
    m = 1 << g.L
    P = C.P
    bad = []
    for b, t in zip(range(b0, b1), ts):
        lo, hi, ok = block(C, rw, m, rows, rows, view_at(C, g, b, t))
        assert ok, ("view", e, b)
        assert rw.small(m, lo, P + 2) and rw.small(m, hi, P + 2), ("lanes", e, b)
        assert rw.all_ge(m, lo, P - 1), ("low lanes", e, b)
        mg = rw.rcl(C.M, m, hi, C.K)
        dds = (([] if rw.all_ge(m, lo, P + 1) else [1]) + ([] if rw.all_ge(m, lo, P) else [0])
               + ([] if rw.small(m, hi, P + 1) else [2]))
        for dd in dds:
            s = grid(C.E, dd) - 1
            assert rw.small(m, mg, s - 1), ("margin", e, b)
            bad += [(b, l) for l in rw.nz(flags(C, rw, m, s, lo, hi, mg))]
    bad = sorted(set(bad))
    json.dump(dict(ts=[list(t) for t in ts], bad=bad), open(path, "w"))
    return e, b0, bad


def cell_of_lane(C, g, t, b, j):
    """The cell of a lane checked with no margin, as `Mathri.LaneGeo.nearCellA` finds it."""
    from lanescale import grid
    lo, hi = lane(C, g, b, t, j)
    P = C.P
    for dd in (0, 1, 2):
        if lo >= 1 << (P + dd - 1) and hi < 1 << (P + dd):
            s = grid(C.E, dd) - 1
            assert (lo + (1 << s) - 1) >> s == (hi + (1 << s)) >> s, "listed input on the grid"
            Nn = ((hi + (1 << s)) >> s) - 1
            return dd, ((s + C.E - P) * (1 << 24) + Nn if Nn >= 1 << 24 else Nn)
    raise ValueError("listed input straddles a binade")


CELL_HEADER = """/-
Generated by tools/gen/atrig/gen_atanf_cert.py cell: {what}
-/
import Mathri.F32.CertLane

namespace Mathri.Atan.F32.CR.CellPoly.CertAtan.{name}

open Mathri.LaneGeo

set_option maxRecDepth 100000
"""


def emit_cell(e, C, g, nb, ts, exc, near):
    name = f"Atan{ename(e)}"
    what = (f"the lanes of `x = 2^({e}) + J·2^({e - 23})`, `2^96·arctan x·2^{150 - C.E}`, in blocks of "
            f"`2^{g.L}`, by `{g.Dn}` powers of `j`, against the 25-bit grid.")
    out = [CELL_HEADER.format(name=name, what=what)]
    out.append(f"/-- The lanes' parameters. -/\ndef cfg : TCfg := {C.lean()}\n")
    out.append(f"/-- The geometry of the region. -/\ndef geo : ACfg := {g.lean()}\n")
    parts = [(b0, min(PART_CELL, nb - b0), ts[b0]) for b0 in range(0, nb, PART_CELL)]
    out.append(f"/-- The excepted lanes, as (block, lane). -/\ndef exc : List (ℕ × ℕ) := "
               f"{lst(f'({b}, {l})' for b, l in exc)}\n")
    out.append(f"""/-- The region of this module. -/
def region : RegionA where
  C := cfg
  G := geo
  parts := {lst(f'({a}, {n}, ({t[0]}, {t[1]}))' for a, n, t in parts)}
  tEnd := ({ts[nb][0]}, {ts[nb][1]})
  exc := exc
  Kx := {KCELL}
  Mx := {MCELL}
  hard := {lst(J for _, _, J in near)}
  nb := {nb}
""")
    for i in range(len(parts)):
        out.append(f"theorem check_{i} : checkCellA cfg geo exc (region.parts.getD {i} (0, 0, (0, 0))).1\n"
                   f"    (region.parts.getD {i} (0, 0, (0, 0))).2.1 (region.parts.getD {i} (0, 0, (0, 0))).2.2\n"
                   f"    (region.target {i}) = true := by\n  decide +kernel\n")
    cases = "\n".join(f"    · exact check_{i}" for i in range(len(parts)))
    out.append(f"""theorem ok : region.CellOK where
  cover := by decide +kernel
  parts := by
    intro i hi
    change i < {len(parts)} at hi
    interval_cases i
{cases}
  exc := by decide +kernel
""")
    for (w, n, J) in near:
        out.append(f"/-- The listed input `0x{w:08x}`, in the cell `{n}`. -/\n"
                   f"theorem near_{w:08x} : region.cellNear {J} {n} = true := by\n  decide +kernel\n")
    out.append(f"end Mathri.Atan.F32.CR.CellPoly.CertAtan.{name}\n")
    open(os.path.join(OUT_CELL, name + ".lean"), "w", encoding="utf-8", newline="\n").write(
        as_module("\n".join(out), private=r'check_\d+'))
    return name


def index_cell(names, nears):
    K = EMAX - EMIN
    b = base_enc()
    out = ["/-\nGenerated by tools/gen/atrig/gen_atanf_cert.py cell: every region of the certificate of "
           "`Mathri.TMD.atanf_cell`.\n-/"]
    out += [f"import Mathri.Atan.F32.CR.CellPoly.CertAtan.{m}" for m in names]
    out += ["import Mathri.Atan.F32.CR.CellPoly.TMD"]
    out.append(f"""
namespace Mathri.Atan.F32.CR.CellPoly.CertAtan

open Mathri.LaneGeo

/-- A region of `x = 2^(k-12) + J·2^(k-35)` checked against the 25-bit grid, with the margin
`2^-50`: its geometry `x = (Cn0 + J·Un/2^L)/A` with `Cn0/A = 2^(k-12)` and `Un/A = 2^L·2^(k-35)`,
and its lanes' scale. -/
structure AtanCellOK (R : RegionA) (k : ℕ) : Prop where
  ok : R.CellOK
  P : R.C.P = {P}
  K : R.C.K = {KCELL}
  M : R.C.M = {MCELL}
  E : R.C.E = 150 - (if k ≤ 10 then 12 - k else if k = 11 then 2 else 1)
  x0 : (R.G.Cn0 : ℚ) / R.G.A = 2 ^ k / 2 ^ 12
  h : (R.G.Un : ℚ) / R.G.A = 2 ^ R.G.L * 2 ^ k / 2 ^ 35
  lanes : R.nb * 2 ^ R.G.L = 2 ^ 23

/-- The enclosure of `2^108·arctan 2^-12` the first region starts from. -/
def base : ℕ × ℕ := ({b[0]}, {b[1]})
""")
    out.append(f"/-- The region of `arctan` over `x = 2^(k-12) + J·2^(k-35)`, `k ≤ {K}`. -/\n"
               "def atan : ℕ → RegionA")
    out += [f"  | {k} => {n}.region" for k, n in enumerate(names)]
    out.append(f"  | _ => {names[0]}.region\n")
    out.append(f"""/-- The regions of `arctan`: their checks, and their listed lanes, which are listed inputs. -/
theorem atan_spec : ∀ k, k ≤ {K} →
    AtanCellOK (atan k) k ∧
    ∀ J ∈ (atan k).hard, (Mathri.TMD.atanfCellNear.lookup ((k + {127 + EMIN}) * 2 ^ 23 + J)).isSome""")
    for k, n in enumerate(names):
        out.append(f"  | {k}, _ => ⟨⟨{n}.ok, rfl, rfl, rfl, rfl, by norm_num [atan, {n}.region, {n}.geo], "
                   f"by norm_num [atan, {n}.region, {n}.geo], rfl⟩, by decide +kernel⟩")
    out.append(f"  | k + {K + 1}, h => absurd h (by omega)\n")
    out.append(f"""/-- The first region starts from `base`. -/
theorem atan_start : ((atan 0).parts.getD 0 (0, 0, (0, 0))).2.2 = base := rfl

/-- Each region ends inside the enclosure the next one starts from, at the scale of each. -/
theorem atan_chain : ∀ k < {K},
    ((atan (k + 1)).parts.getD 0 (0, 0, (0, 0))).2.2.1 * 2 ^ (150 - (atan k).C.E) ≤
      (atan k).tEnd.1 * 2 ^ (150 - (atan (k + 1)).C.E) ∧
    (atan k).tEnd.2 * 2 ^ (150 - (atan (k + 1)).C.E) ≤
      ((atan (k + 1)).parts.getD 0 (0, 0, (0, 0))).2.2.2 * 2 ^ (150 - (atan k).C.E) := by
  decide +kernel
""")
    out.append("/-- The listed inputs: the word `w`, its cell `n`, its region `k` and its lane `J`. -/\n"
               "def nears : List (ℕ × ℕ × ℕ × ℕ) := [\n" +
               ",\n".join(f"  (0x{w:08x}, {n}, {k}, {J})" for w, n, k, J, _ in nears) + "]\n")
    cases = "\n".join(f"  · exact ⟨by norm_num, by norm_num, by norm_num, {m}.near_{w:08x}⟩"
                      for w, n, k, J, m in nears)
    alts = " | ".join("rfl" for _ in nears)
    out.append(f"""/-- Each listed input is its lane, in its cell with no margin. -/
theorem nears_ok : ∀ c ∈ nears, c.2.2.1 ≤ {K} ∧ c.2.2.2 < 2 ^ 23 ∧
    c.1 = (c.2.2.1 + {127 + EMIN}) * 2 ^ 23 + c.2.2.2 ∧ (atan c.2.2.1).cellNear c.2.2.2 c.2.1 = true := by
  intro c hc
  simp only [nears, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with {alts}
{cases}

/-- Every listed input is in `nears`. -/
theorem nears_cover :
    Mathri.TMD.atanfCellNear.all (fun p => nears.any (fun c => c.1 == p.1 && c.2.1 == p.2)) = true := by
  decide +kernel
""")
    out.append("end Mathri.Atan.F32.CR.CellPoly.CertAtan\n")
    path = os.path.join(ROOT, "Mathri", "Atan", "F32", "CR", "CellPoly", "CertAtan.lean")
    open(path, "w", encoding="utf-8", newline="\n").write(as_module("\n".join(out)))


def main_cell():
    os.makedirs(OUT_CELL, exist_ok=True)
    os.makedirs(CACHE_CELL, exist_ok=True)
    near = near_list()
    ts = chain_cell()
    print("chain done", file=sys.stderr, flush=True)
    jobs = []
    for e in range(EMIN, EMAX + 1):
        C, g, nb = cell_params(e)
        for b0 in range(0, nb, CHUNK):
            b1 = min(nb, b0 + CHUNK)
            jobs.append((e, b0, b1, ts[e][b0:b1]))
    from multiprocessing import Pool
    bad = {e: [] for e in range(EMIN, EMAX + 1)}
    tm = time.time()
    with Pool(int(os.environ.get("NJOBS", "8"))) as pool:
        for i, (e, b0, bb) in enumerate(pool.imap_unordered(cell_job, jobs)):
            bad[e] += [tuple(x) for x in bb]
            if i % 50 == 0:
                print(f"{i}/{len(jobs)} jobs, {time.time() - tm:.0f}s", file=sys.stderr, flush=True)
    if os.environ.get("SIMULATE_ONLY"):
        return
    names, nears = [], []
    listed = set()
    for e in range(EMIN, EMAX + 1):
        C, g, nb = cell_params(e)
        w0 = (e + 127) << 23
        rnear = []
        for w, n in near:
            J = w - w0
            if 0 <= J < nb << g.L:
                bj, j = J >> g.L, J & ((1 << g.L) - 1)
                dd, c = cell_of_lane(C, g, ts[e][bj], bj, j)
                assert c == n, f"{w:#x}: cell {c}, listed {n}"
                rnear.append((w, n, J))
                listed.add(w)
        hj = {J for _, _, J in rnear}
        exc = sorted(set(bad[e]))
        for b, l in exc:
            if (b << g.L) + l not in hj:
                sys.exit(f"Atan{e}: lane ({b}, {l}), word {w0 + (b << g.L) + l:#x}, is flagged but not listed")
        name = emit_cell(e, C, g, nb, ts[e], exc, rnear)
        names.append(name)
        nears += [(w, n, e - EMIN, J, name) for w, n, J in rnear]
        print(f"{name}: {nb} blocks, {len(exc)} excepted, {len(rnear)} listed", file=sys.stderr, flush=True)
    assert listed == {w for w, _ in near}, "a listed input outside the regions"
    index_cell(names, nears)


def main():
    if sys.argv[1:] != ["cell"]:
        sys.exit("usage: python tools/gen/atrig/gen_atanf_cert.py cell")
    main_cell()

if __name__ == "__main__":
    main()
