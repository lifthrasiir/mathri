#!/usr/bin/env python3
"""Write the kernel certificates of the binary32 atanh table-maker's dilemma, from the output side
(Mathri.Asinh.F32.CR.AtanhCert).

If artanh(y) - b and artanh(y) + b round apart (b = 16 2^-53 artanh y), a midpoint mu of the binary32
grid lies within b of artanh y, and y lies within K 2^-60 tanh(mu) of tanh(mu). For each output
binade 2^KB, -13 <= KB <= 3 (k = KB + 13), the midpoints are mu_J = z0 + J h with
z0 = (2^24 + 1) 2^(KB-24) and h = 2^(KB-23), and `Mathri.LaneGeo.checkT` (Mathri/F32/LaneTanh.lean)
checks 2^P tanh(mu_J) 2^sh against the binary32 grid points (`pt`), by the series of tools/gen/common/lanetanh.py.
A lane the rows flag is checked alone; failing that, it is near exactly one binary32 number
(`Mathri.LaneGeo.nearT`), which is a listed hard case of `Mathri.TMD.atanhfHard` or is checked
directly (a cell, `Mathri.Asinh.F32.CR.TCell`).

Usage: python tools/gen/hyp/gen_atanhf_cert.py [--index | REGION...]
  With no argument, writes Mathri/Asinh/F32/CR/AtanhCert/*.lean, AtanhCells.lean and AtanhCert.lean,
  checking every region with the kernel's arithmetic first; --index writes only AtanhCert.lean;
  REGION (e.g. Atanh-12) only checks that region.
"""
import os
import re
import struct
import sys
import time
from decimal import Decimal, getcontext

import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
from lanescale import P, cl, enc, ename, grid, lst
from lanetanh import Cfg, lane, lane_ok, pow_rows, simulate
from leanmod import as_module

# The lemmas these modules use only themselves (see `as_module`).
PRIVATE = r'check_\d+|near_of'

getcontext().prec = 80
Q = P + 16
W = P + 1 + Q + 9
MG = 60                # the margin is K/2^MG of the lane
PART = 16
EMIN, EMAX = -13, 3
FB = Decimal("8.6644")  # artanh(1 - 2^-24) < FB, the bound the proof uses
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../..")
OUT = os.path.join(ROOT, "Mathri", "Asinh", "F32", "CR", "AtanhCert")
LS = {e: 16 if e <= -6 else 15 if e <= -3 else 14 if e <= 0 else 13 for e in range(EMIN, EMAX + 1)}


def shift(e):
    """`150 - E`: the lanes hold 2^P tanh(mu) 2^sh, in [2^(P-1), 2^(P+2))."""
    return -e if e <= -2 else 2 if e == -1 else 1


def choose_d(e, L, sh):
    """As tools/gen/hyp/gen_tanhf_cert.py: the remainder below 2^(P-60) in lane units."""
    z0 = Decimal(2) ** e
    E = (2 * z0).exp()
    p = 1 / (1 + E)
    q = 1 - p
    d = (Decimal(2) ** (e - 22 + L)).exp() - 1
    for D in range(1, 60):
        if 2 * p * (q * d) ** (D + 1) * Decimal(2) ** (P + sh) < Decimal(2) ** (P - 60):
            return D
    raise ValueError(e)


def wide(q, sh=0):
    """`enc` with room for `Mathri.F32.expOK`'s own error at exponents that are not powers of two."""
    lo, hi = enc(q, sh)
    s = (hi >> 72) + 64
    return max(lo - s, 0), hi + s


def margin_k(KB):
    """K with |y - tanh mu| <= K 2^-MG tanh mu whenever |artanh y - mu| <= 16 2^-53 artanh y,
    mu < 2^(KB+1): 2^11 (1 + mu) (1 + 2^-20) of the proof."""
    mu = Decimal(2) ** (KB + 1)
    return int((16 * (1 + mu) * Decimal(2) ** (MG - 53) * (1 + Decimal(2) ** -20)).to_integral_value("ROUND_CEILING"))


def region_data(KB):
    k = KB - EMIN
    L = LS[KB]
    sh = shift(KB)
    D = choose_d(KB, L, sh)
    h = Decimal(2) ** (KB - 23)
    z0 = Decimal((1 << 24) + 1) * Decimal(2) ** (KB - 24)
    if KB < EMAX:
        nlanes = 1 << 23
    else:
        # the midpoints below FB (1 + 2^-40)
        nlanes = int(((FB * (1 + Decimal(2) ** -40) / h - (1 << 23) - Decimal(1) / 2)).to_integral_value("ROUND_FLOOR")) + 1
    nb = -(-nlanes // (1 << L))
    K = margin_k(KB)
    C = Cfg(W, P, Q, K, MG, D, 150 - sh, True)
    return dict(KB=KB, k=k, L=L, D=D, sh=sh, C=C, K=K, nb=nb,
                cs=[enc(2 * h * (1 << i)) for i in range(L)], r=enc(2 * h * (1 << L)), e0=wide(2 * z0))


def hard_list():
    src = open(os.path.join(ROOT, "Mathri", "Asinh", "F32", "CR", "TMD.lean"), encoding="utf-8").read()
    body = re.search(r"^-- BEGIN atanhfHard$(.*?)^-- END atanhfHard$", src, re.M | re.S).group(1)
    return [(int(a, 16), int(b, 16)) for a, b in re.findall(r"\((0x[0-9a-f]+), (0x[0-9a-f]+)\)", body)]


def near_params(d, J, rows):
    """(dd, N): lane J has exactly one grid point N 2^s within its margin, as `nearT` checks."""
    C = d["C"]
    lo, hi = lane(C, d["cs"], d["e0"], d["r"], J, rows)
    mg = cl(hi, C.K, MG)
    for dd in (0, 1, 2):
        if lo >= (1 << (P + dd - 1)) + mg and hi + mg < 1 << (P + dd):
            s = grid(C.E, dd)
            n = (hi + mg) >> s
            if (n - 1 << s) + mg < lo and hi + mg < (n + 1) << s:
                assert n < 1 << 24 and (C.E + dd < 25 or n >= 1 << 23), ("near", J)
                return dd, n
    raise ValueError(("near lane not near one point", d["KB"], J))


def near_word(E, dd, n):
    """`Mathri.LaneGeo.nearWord`."""
    return (E + dd - 24 << 23) + n - (1 << 23) if E + dd >= 25 else n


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


def f2w(f):
    return struct.unpack("<I", struct.pack("<f", f))[0]


def atanh(y):
    return ((1 + y) / (1 - y)).ln() / 2


def make_cell(w, bn, bd):
    """`Mathri.Asinh.F32.CR.TCell` of input w (its result's cell), checked as `tcellOK` checks it."""
    y = wval(w)
    F = atanh(y)
    r = f2w(float(F))
    Fr = wval(r)
    if Fr > F and abs(Fr - F) > abs(wval(r - 1) - F):
        r -= 1
    if Fr < F and abs(Fr - F) > abs(wval(r + 1) - F):
        r += 1
    Ng, kk = (1 << 23) + (r & 0x7fffff), (r >> 23) - 103
    lo, hi = cell_lo(Ng, kk), cell_hi(Ng, kk)
    e = wide(2 * Decimal(lo) / Decimal(2) ** 48)
    e2 = wide(2 * Decimal(hi) / Decimal(2) ** 48)
    c = (w, Ng, kk, e[0], e[1], e2[0], e2[1])
    xn, xd = word_q(w)
    D, U, Dm = bd * bd, bd * bd + 2 * bn * bd + 4 * bn * bn, bd * bd - 2 * bn * bd
    S = 1 << 96
    assert 1 <= kk <= 30 and 4 * bn <= bd and xn < xd
    ok = ((xd - xn) * (e[1] * U + S * D) < 2 * S * D * xd < (xd - xn) * (e2[0] * Dm + S * D))
    return c if ok else None, r


HEADER = """/-
Generated by tools/gen/hyp/gen_atanhf_cert.py: {what}
-/
{imports}

namespace Mathri.Asinh.F32.CR.{ns}

open Mathri.LaneGeo Mathri.F32

set_option maxRecDepth 100000
"""


def cell_str(c):
    return "⟨" + ", ".join(str(x) for x in c) + "⟩"


def emit_cells(hc, gc):
    out = [HEADER.format(what="the inputs of the binary32 atanh checked directly: the hard cases, and the "
                              "other inputs near an excepted lane.",
                         imports="import Mathri.Asinh.F32.CR.AtanhCell", ns="AtanhCells")]
    out.append("open Mathri.Asinh.F32.CR Mathri.TMD\n")
    out.append(f"/-- The hard cases. -/\ndef hard : List TCell := {lst(cell_str(c) for c in hc)}\n")
    out.append(f"/-- The other inputs near an excepted lane. -/\ndef good : List TCell := {lst(cell_str(c) for c in gc)}\n")
    out.append("theorem hard_ok : hard.all hardTCellOK = true := by\n  decide +kernel\n")
    out.append("theorem good_ok : good.all goodTCellOK = true := by\n  decide +kernel\n")
    out.append("theorem hard_cover : atanhfHard.all (fun p => hard.any (·.w == p.1)) = true := by\n  decide +kernel\n")
    out.append("/-- The words checked directly. -/\ndef listed (w : ℕ) : Bool :=\n"
               "  (atanhfHard.lookup w).isSome || good.any (·.w == w)\n")
    out.append("end Mathri.Asinh.F32.CR.AtanhCells\n")
    open(os.path.join(ROOT, "Mathri", "Asinh", "F32", "CR", "AtanhCells.lean"), "w", encoding="utf-8",
         newline="\n").write(as_module("\n".join(out), private=PRIVATE))


def emit(d, exc, near):
    KB, k, L = d["KB"], d["k"], d["L"]
    name = f"Atanh{ename(KB)}"
    what = (f"the midpoints `μ = (2^24 + 2J + 1)·2^({KB}-24)` of `atanh`, `2^96·tanh μ·2^{d['sh']}`, in blocks "
            f"of `2^{L}`, by `{d['D']}` powers of `e^(2jh) - 1`.")
    out = [HEADER.format(what=what, ns=f"AtanhCert.{name}",
                         imports="import Mathri.F32.ExpEnc\nimport Mathri.F32.LaneTanh\nimport Mathri.Asinh.F32.CR.AtanhCells")]
    out.append(f"/-- The lanes' parameters. -/\ndef cfg : TCfg := {d['C'].lean()}\n")
    out.append(f"/-- The enclosures of `2^96·e^(2^(i{KB - 22:+d}))`. -/\ndef cs : List (ℕ × ℕ) := "
               f"{lst(f'({a}, {b})' for a, b in d['cs'])}\n")
    out.append(f"def e0 : ℕ × ℕ := ({d['e0'][0]}, {d['e0'][1]})\n")
    out.append(f"def r : ℕ × ℕ := ({d['r'][0]}, {d['r'][1]})\n")
    out.append(f"/-- The excepted lanes, as (block, lane). -/\ndef exc : List (ℕ × ℕ) := "
               f"{lst(f'({b}, {l})' for b, l in exc)}\n")
    out.append(f"/-- The excepted lanes near one binary32 number: (J, dd, N). -/\n"
               f"def near : List (ℕ × ℕ × ℕ) := {lst(f'({J}, {dd}, {n})' for J, dd, n, _ in near)}\n")
    parts = [(b0, min(PART, d["nb"] - b0)) for b0 in range(0, d["nb"], PART)]
    out.append(f"""/-- The region of this module. -/
def region : RegionT where
  C := cfg
  cs := cs
  e0 := e0
  r := r
  exc := exc
  Kx := {d['K']}
  Mx := {MG}
  hard := near.map (·.1)
  nb := {d['nb']}
  parts := {lst(f'({a}, {b})' for a, b in parts)}
""")
    n = 1 << (k + 13)
    out.append(f"theorem cs_ok : expListOK {P} {n} (cs.map Prod.fst) (cs.map Prod.snd) = true := by\n"
               f"  decide +kernel\n")
    out.append(f"theorem r_ok : expOK {P} false {n << L} 0 0 r.1 r.2 = true := by\n  decide +kernel\n")
    out.append(f"theorem e0_ok : expOK {P} false {((1 << 24) + 1) << (k + 12)} 0 0 e0.1 e0.2 = true := by\n"
               f"  decide +kernel\n")
    for i, (b0, nb) in enumerate(parts):
        out.append(f"theorem check_{i} : checkT cfg cs e0 r exc {b0} {nb} = true := by\n  decide +kernel\n")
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
theorem near_ok : near.all (fun c => region.nearOK c.1 c.2.1 c.2.2 &&
    AtanhCells.listed (nearWord cfg.E c.2.1 c.2.2)) = true := by
  decide +kernel
""")
    out.append(f"end Mathri.Asinh.F32.CR.AtanhCert.{name}\n")
    open(os.path.join(OUT, name + ".lean"), "w", encoding="utf-8", newline="\n").write(
        as_module("\n".join(out), private=PRIVATE, private_imports=r"Mathri\.F32\.ExpEnc"))
    return name


def index(names):
    mods = [names[KB][0] for KB in range(EMIN, EMAX + 1)]
    ds = [names[KB] for KB in range(EMIN, EMAX + 1)]
    K = EMAX - EMIN
    out = ["/-\nGenerated by tools/gen/hyp/gen_atanhf_cert.py: every region of the binary32 atanh certificates.\n-/"]
    out += [f"import Mathri.Asinh.F32.CR.AtanhCert.{m}" for m in mods]
    out.append(f"""
namespace Mathri.Asinh.F32.CR.AtanhCert

open Mathri.LaneGeo Mathri.F32

/-- A region of the midpoints `μ = (2^24 + 2J + 1)·2^(k-37)`: its checks of points, with the margin
`Km·2^-{MG}`, and the constants `e^(2^(k-35)·2^i)`, `e^(2^(k-35)·2^L)` and `e^(2μ0)`,
`μ0 = (2^24 + 1)·2^(k-37)`; each excepted lane near a binary32 number is near one listed word
(`listed`). -/
structure AtanhOK (R : RegionT) (listed : ℕ → Bool) (Km k : ℕ) : Prop where
  ok : R.OK
  parts : R.parts ≠ []
  P : R.C.P = {P}
  K : R.C.K = Km
  M : R.C.M = {MG}
  pt : R.C.pt = true
  Kx : R.Kx = Km
  Mx : R.Mx = {MG}
  cs : expListOK {P} (2 ^ (k + 13)) (R.cs.map Prod.fst) (R.cs.map Prod.snd) = true
  r : expOK {P} false (2 ^ (k + 13) * 2 ^ R.cs.length) 0 0 R.r.1 R.r.2 = true
  e0 : expOK {P} false ((2 ^ 24 + 1) * 2 ^ (k + 12)) 0 0 R.e0.1 R.e0.2 = true
  near : ∀ J ∈ R.hard, ∃ dd N : ℕ, R.nearOK J dd N = true ∧ listed (nearWord R.C.E dd N) = true

theorem near_of {{R : RegionT}} {{near : List (ℕ × ℕ × ℕ)}} {{listed : ℕ → Bool}}
    (hh : R.hard = near.map (·.1))
    (ha : near.all (fun c => R.nearOK c.1 c.2.1 c.2.2 && listed (nearWord R.C.E c.2.1 c.2.2)) = true) :
    ∀ J ∈ R.hard, ∃ dd N : ℕ, R.nearOK J dd N = true ∧ listed (nearWord R.C.E dd N) = true := by
  intro J hJ
  rw [hh, List.mem_map] at hJ
  obtain ⟨c, hc, rfl⟩ := hJ
  have := List.all_eq_true.1 ha c hc
  simp only [Bool.and_eq_true] at this
  exact ⟨c.2.1, c.2.2, this.1, this.2⟩
""")
    for field, f in (("region", lambda n, d: f"{n}.region"), ("K", lambda n, d: str(d["K"]))):
        typ = "RegionT" if field == "region" else "ℕ"
        nm = "atanh" if field == "region" else "atanhK"
        out.append(f"/-- The {field} of the region of `atanh` over the midpoints `μ = (2^24 + 2J + 1)·2^(k-37)`. -/\n"
                   f"def {nm} : ℕ → {typ}")
        out += [f"  | {d['k']} => {f(n, d)}" for n, d in ds]
        out.append(f"  | _ => {f(*ds[0])}\n")
    lanes = [d["nb"] << d["L"] for _, d in ds]
    out.append(f"""/-- The regions of `atanh`: their checks and their lanes. -/
theorem atanh_spec : ∀ k, k ≤ {K} →
    AtanhOK (atanh k) AtanhCells.listed (atanhK k) k ∧
    (atanh k).nb * 2 ^ (atanh k).cs.length = {lst(lanes)}.getD k 0""")
    for n, d in ds:
        out.append(f"  | {d['k']}, _ => ⟨⟨{n}.ok, by decide, rfl, rfl, rfl, rfl, rfl, rfl, {n}.cs_ok, "
                   f"{n}.r_ok, {n}.e0_ok, near_of rfl {n}.near_ok⟩, rfl⟩")
    out.append(f"  | k + {K + 1}, h => absurd h (by omega)\n")
    out.append("end Mathri.Asinh.F32.CR.AtanhCert\n")
    open(os.path.join(ROOT, "Mathri", "Asinh", "F32", "CR", "AtanhCert.lean"), "w", encoding="utf-8",
         newline="\n").write(as_module("\n".join(out), private=PRIVATE))


def main():
    only = sys.argv[1:]
    index_only = only == ["--index"]
    os.makedirs(OUT, exist_ok=True)
    names = {}
    nears = set()
    results = {}
    hard = dict(hard_list())
    for KB in range(EMIN, EMAX + 1):
        d = region_data(KB)
        names[KB] = (f"Atanh{ename(KB)}", d)
        if index_only or (only and f"Atanh{KB}" not in only):
            continue
        t = time.time()
        rows = pow_rows(d["C"], d["cs"])
        exc = simulate(d["C"], d["cs"], d["e0"], d["r"], d["nb"], rows)
        near = []
        for b, l in exc:
            J = (b << d["L"]) + l
            if lane_ok(d["C"], d["cs"], d["e0"], d["r"], J, d["K"], MG, rows):
                continue
            dd, n = near_params(d, J, rows)
            w = near_word(d["C"].E, dd, n)
            near.append((J, dd, n, w))
            nears.add(w)
        results[KB] = (d, exc, near)
        print(f"Atanh{KB}: L={d['L']} D={d['D']} K={d['K']}, {d['nb']} blocks, {len(exc)} excepted, "
              f"{len(near)} near, {time.time() - t:.0f}s", file=sys.stderr, flush=True)
    if index_only:
        index(names)
        return
    hc = []
    for w, y in hard_list():
        c, r = make_cell(w, 0, 1)
        assert c is not None and r == y, (hex(w), hex(r), hex(y))
        hc.append(c)
    gc = []
    for w in sorted(nears - set(hard)):
        c, _ = make_cell(w, 0, 1)
        c, _ = make_cell(w, 16 * cell_hi(c[1], c[2]), 1 << 101)
        assert c is not None, ("good cell fails", hex(w))
        gc.append(c)
    print(f"{len(hc)} hard cells, {len(gc)} good cells", file=sys.stderr)
    if only:
        return
    emit_cells(hc, gc)
    for KB, (d, exc, near) in results.items():
        emit(d, exc, near)
    index(names)


main()
