#!/usr/bin/env python3
"""Write the kernel certificates of the binary32 tanpi table-maker's dilemma
(Mathri.Pi.F32.CR.TanCert).

Every input reduces to tan(pi r), r a binary32 number in (0, 1/2) (`Mathri.Pi.F32.CR.TMDTan`). The
axiom's bound is b = 2^-48 |tan| + 2 2^-190 (1 + |tan|)/|cos|, within 4097 2^-60 |tan|. The lanes are
those of `Mathri.LaneGeo.checkTn` (Mathri/F32/LaneTan.lean) along x = pi (n0 + J) 2^-s: tan by its
Taylor series at the start of each block, or x itself (`lin`):

* `T k`, k = 3..26: tan(pi r), r = (2^23 + J) 2^-(k+23) in [2^-k, 2^(1-k)).
* `P k`, k = 3..19: tan(pi r), r = 1/2 - m 2^-25 with 2^(25-k) <= m < 2^(26-k), J from the
  smallest r, the function divided by 2^(k-3).
* `C m`, m = 1..63: the input r = 1/2 - m 2^-25 alone, a region of one lane with no step, the
  function divided by 2^eC(m).
* `L`: x = pi (2^23 + J) 2^-49 with the margin 7600 2^-60. It stands for every r < 2^-26 whose
  tan(pi r) is normal: tan(tau x)/tau lies in [x, x + x^3/4], tau <= 1/2, and rounding commutes
  with powers of two (`Mathri.Pi.F32.CR.tgood_scaled`).
* `D j`, j = 0..21: x = pi m 2^-(26+j), 2^j <= m < 2^(j+1), against the points of the grid: the
  subnormal tan(pi m 2^-149) (`Mathri.Pi.F32.CR.tgood_sub`).
* `H w`: each hard case alone, a region of one lane with no step, whose rounding the module states
  with no margin (`Mathri.LaneGeo.RegionTn.hardOK`).

A region starts from enclosures of sin and cos at its first input (`trigPiOK`), or of pi
(`Mathri.Real.piLo`, `piHi`); its parts follow each other, each from the enclosure the previous one
ends inside. A lane the rows flag is a hard case of `Mathri.TMD.tanpifHard`, whose input the index
lists (`hardR`), or is checked alone with the region's margin. The simulations are cached in
.lake/gen_tanpif_cert.

Usage: python tools/gen/trig/gen_tanpif_cert.py [--index | --probe]
"""
import json
import os
import re
import sys
import time

import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
from gen_pif_cert import PIHI, PILO, trig_pi, word_val
from laneatan import a_rows, cdiv, step
from lanescale import lst
from lanetan import G, lane, lane_ok, scale, simulate, view_at
from lanetanh import Cfg
from leanmod import as_module

# The lemmas these modules use only themselves (see `as_module`).
PRIVATE = r'check_\d+|ok_[0-9a-f]{8}|round_[0-9a-f]{8}'

P = 96
Q = P + 16
W = P + 1 + Q + 9
M = 60
KT = 4097               # tan: b <= 4097 2^-60 tan
KL = 7600               # L: the scaled inputs
PART = 16               # blocks per kernel check
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../..")
DIR = os.path.join(ROOT, "Mathri", "Pi", "F32", "CR")
OUT = os.path.join(DIR, "TanCert")
CACHE_DIR = os.path.join(ROOT, ".lake", "gen_tanpif_cert")


def kd(j):
    """`kD j` of the index."""
    return 4100 + ((1 << 20) + (3 << j) - 1) // (3 << j)


def eC(m):
    """`eC m` of the index: `tan(π/2 - π·m·2^-25)/2^eC` lies in `[1/2, 4)`."""
    return 23 - m.bit_length()


def regions():
    return ([("T", k) for k in range(3, 27)] + [("P", k) for k in range(3, 20)]
            + [("C", m) for m in range(1, 64)] + [("L", 0)] + [("D", j) for j in range(22)]
            + [("H", w) for w, _ in hard_inputs()])


def rname(key):
    if key[0] == "H":
        return f"TanH{key[1]:08x}"
    return f"Tan{key[0]}" + ("" if key[0] == "L" else str(key[1]))


def hard_inputs():
    """The hard cases `(w, y)`, all below `1/2`."""
    hl = hard_list()
    assert all(w < 0x3f000000 for w, _ in hl)
    return hl


def parent(w):
    """The region of `T`, `P` or `C` whose lanes hold the input `w`, and the lane."""
    for key in regions():
        if key[0] in "TPC":
            J = lane_of(key, w)
            if J is not None:
                return key, J
    raise ValueError(hex(w))


def eps_ok(C, g, t):
    """The remainder stays below 2^(P-56) lane units, far below the margin."""
    return view_at(C, g, t)[4] < 1 << (P - 56)


def tan_dec(s, n):
    from gen_pif_cert import dcos, dsin, PI
    from decimal import Decimal
    x = PI * Decimal(n) / Decimal(2) ** s
    return dsin(x) / dcos(x)


def spec(key):
    """(s, n0, count, E, e0, lin, pt, K, L)."""
    kind, k = key
    if kind == "T":
        return k + 23, 1 << 23, 1 << 23, 151 - k, 0, False, False, KT, 16
    if kind == "P":
        return 25, (1 << 24) - (1 << (26 - k)) + 1, 1 << (25 - k), 150, k - 3, False, False, KT, min(16, 19 - k)
    if kind == "C":
        return 25, (1 << 24) - k, 1, 150, eC(k), False, False, KT, 0
    if kind == "H":
        pk, J = parent(k)
        s_, n0, _, E, e0 = spec(pk)[:5]
        return s_, n0 + J, 1, E, e0, False, False, KT, 0
    if kind == "L":
        return 49, 1 << 23, 1 << 23, 125, 0, True, False, KL, 16
    return 26 + k, 1 << k, 1 << k, 125, 0, True, True, kd(k), min(k, 16)


def start(key, C, g):
    s, n0 = spec(key)[:2]
    S = scale(C, g)
    if g.lin:
        return None, ((n0 * PILO) << S) >> (s + 230), cdiv((n0 * PIHI) << S, 1 << (s + 230))
    q = trig_pi(s, n0)
    clo, chi, slo, shi = q
    return q, (slo << S) // chi, cdiv(shi << S, clo)


def params(key):
    """The configuration of a region: the fewest powers whose remainder is small at its last block,
    with fewer lanes per block when L·Dn would pass P."""
    s, n0, cnt, E, e0, lin, pt, K, L = spec(key)
    if key[0] in "CH":
        return Cfg(W, P, Q, K, M, 2, E, pt), G(0, 1, 0, 0, 0, e0, False)
    if lin:
        C = Cfg(W, P, Q, K, M, 2, E, pt)
        g = G(L, 1, PILO, PIHI, s + 230 - L, e0, True)
        return C, g
    # tan at the region's last block start, from Decimal
    while True:
        last = n0 + cnt - (1 << L)
        for Dn in range(1, 17):
            if L * Dn > P:
                break
            C = Cfg(W, P, Q, K, M, 2 * Dn, E, pt)
            g = G(L, Dn, PILO, PIHI, s + 230 - L, e0, False)
            S = scale(C, g)
            tv = tan_dec(s, last)
            t = (int(tv * 2 ** S) - 2, int(tv * 2 ** S) + 2)
            if 2 * t[1] * PIHI >= 1 << (S + g.G):
                break
            if eps_ok(C, g, t):
                return C, g
        L -= 1
        assert L >= 0, key


def hard_list():
    src = open(os.path.join(DIR, "TMD.lean"), encoding="utf-8").read()
    body = re.search(r"^-- BEGIN tanpifHard$(.*?)^-- END tanpifHard$", src, re.M | re.S).group(1)
    return [(int(a, 16), int(b, 16)) for a, b in re.findall(r"\((0x[0-9a-f]+), (0x[0-9a-f]+)\)", body)]


def lane_of(key, w):
    """The lane J of the input word `w` in region `key`, or None."""
    s, n0, cnt = spec(key)[:3]
    n, ss = word_val(w)
    if ss > s:
        return None
    n = n << (s - ss)
    J = n - n0
    return J if 0 <= J < cnt else None


def hard_params(C, g, t, j, rows):
    from lanescale import grid
    lo, hi = lane(C, g, t, j, rows)
    for dd in (1, 2):
        if lo >= 1 << (P + dd - 1) and hi < 1 << (P + dd):
            s = grid(C.E, dd)
            a = (lo + (1 << (s - 1)) - 1) >> s
            bb = (hi + (1 << (s - 1))) >> s
            assert a == bb, "hard case not separated with no margin"
            return dd, bb
    raise ValueError("hard case straddles a binade")


def region_job(key):
    """Simulate one region; cache (flagged lanes, enclosure at each block, end)."""
    name = rname(key)
    path = os.path.join(CACHE_DIR, f"{name}.json")
    C, g = params(key)
    cnt = spec(key)[2]
    nb = cnt >> g.L
    q, tl, th = start(key, C, g)
    t0 = (tl, th)
    if os.path.exists(path):
        d = json.load(open(path))
        if tuple(d["t0"]) == t0 and (d["Dn"], d["L"], d["K"], d.get("E")) == (g.Dn, g.L, C.K, C.E):
            return key, d
    tm = time.time()
    bad, ts, tEnd = simulate(C, g, t0, nb)
    d = dict(t0=t0, q=q, Dn=g.Dn, L=g.L, K=C.K, E=C.E, bad=bad, ts=ts, tEnd=tEnd, secs=time.time() - tm)
    json.dump(d, open(path, "w"))
    return key, d


HEADER = """/-
Generated by tools/gen/trig/gen_tanpif_cert.py: {what}
-/
import Mathri.F32.LaneTan
import Mathri.F32.LaneRot

open Mathri.LaneGeo

set_option maxRecDepth 100000
"""


def body(key, C, g, nb, d, hard):
    """The declarations of one region, in its namespace."""
    name = rname(key)
    out = [f"namespace Mathri.Pi.F32.CR.TanCert.{name}\n"]
    out.append(f"/-- The lanes' parameters. -/\ndef cfg : TCfg := {C.lean()}\n")
    out.append(f"/-- The geometry of the region. -/\ndef geo : TnCfg := {g.lean()}\n")
    ts = [tuple(t) for t in d["ts"]]
    parts = [(b0, min(PART, nb - b0), ts[b0]) for b0 in range(0, nb, PART)]
    exc = [tuple(x) for x in d["bad"]]
    out.append(f"/-- The excepted lanes, as (block, lane). -/\ndef exc : List (ℕ × ℕ) := "
               f"{lst(f'({b}, {l})' for b, l in exc)}\n")
    tEnd = d["tEnd"]
    out.append(f"""/-- The region. -/
def region : RegionTn where
  C := cfg
  G := geo
  parts := {lst(f'({a}, {n}, ({t[0]}, {t[1]}))' for a, n, t in parts)}
  tEnd := ({tEnd[0]}, {tEnd[1]})
  exc := exc
  Kx := {C.K}
  Mx := {M}
  hard := {lst(J for _, _, J, _, _ in hard)}
  nb := {nb}
""")
    q = d["q"] or (0, 0, 0, 0)
    out.append(f"/-- `2^96·cos` and `2^96·sin` at the first input (unused by `x`). -/\n"
               f"def q0 : RQ := ⟨{q[0]}, {q[1]}, {q[2]}, {q[3]}⟩\n")
    for i in range(len(parts)):
        out.append(f"theorem check_{i} : checkTn cfg geo exc (region.parts.getD {i} (0, 0, (0, 0))).1\n"
                   f"    (region.parts.getD {i} (0, 0, (0, 0))).2.1 (region.parts.getD {i} (0, 0, (0, 0))).2.2\n"
                   f"    (region.target {i}) = true := by\n  decide +kernel\n")
    if len(parts) == 1:
        pc = "    intro i hi\n    obtain rfl : i = 0 := by change i < 1 at hi; omega\n    exact check_0"
    else:
        cases = "\n".join(f"    · exact check_{i}" for i in range(len(parts)))
        pc = f"    intro i hi\n    change i < {len(parts)} at hi\n    interval_cases i\n{cases}"
    out.append(f"""theorem ok : region.OK where
  cover := by decide +kernel
  parts := by
{pc}
  exc := by decide +kernel
""")
    for (w, y, J, dd, Nn) in [h for h in hard if h[3] is not None]:
        out.append(f"/-- The hard case `0x{w:08x}`, rounding to `0x{y:08x}`. -/\n"
                   f"theorem hard_{w:08x} : region.hardOK {J} {dd} {Nn} = true := by\n  decide +kernel\n")
    out.append(f"end Mathri.Pi.F32.CR.TanCert.{name}\n")
    return "\n".join(out)


def emit(key, C, g, nb, d, hard):
    s, n0 = spec(key)[:2]
    f = "x" if g.lin else "tan x"
    what = (f"the lanes of `x = π·({n0} + J)·2^-{s}`, `2^96·({f})/2^{g.e0}·2^({150 - C.E})`, in blocks "
            f"of `2^{g.L}`, by `{g.Dn}` powers of `j`.")
    path = os.path.join(OUT, rname(key) + ".lean")
    open(path, "w", encoding="utf-8", newline="\n").write(as_module(HEADER.format(what=what) + "\n" +
                                                          body(key, C, g, nb, d, hard), private=PRIVATE))


def emit_cells(name, what, items):
    """Regions of one lane each, with no step, in one module."""
    out = [HEADER.format(what=what)] + [body(*it) for it in items]
    open(os.path.join(OUT, name + ".lean"), "w", encoding="utf-8", newline="\n").write(as_module("\n".join(out), private=PRIVATE))


def check_region(key, d, hl):
    """The hard lanes of a region, and the check of its other excepted lanes alone. A hard case is a
    lane of its region, excepted, and a cell of its own (`H`), which states its rounding."""
    C, g = params(key)
    ts = [tuple(t) for t in d["ts"]]
    rows = None
    hard = []
    if key[0] == "H":
        y = dict(hl)[key[1]]
        rows = a_rows(C.W, C.P, g.L, g.Dn)
        dd, Nn = hard_params(C, g, ts[0], 0, rows)
        KB = C.E - 151 + dd + g.e0
        assert y >> 23 == KB + 127 and Nn == (1 << 23) + (y & 0x7fffff), hex(key[1])
        hard.append((key[1], y, 0, dd, Nn))
    elif key[0] in "TPC":
        for w, y in hl:
            J = lane_of(key, w)
            if J is not None:
                hard.append((w, y, J, None, None))
    hj = {J for _, _, J, _, _ in hard}
    for b, l in d["bad"]:
        J = (b << g.L) + l
        if J not in hj:
            rows = rows or a_rows(C.W, C.P, g.L, g.Dn)
            if not lane_ok(C, g, ts[b], l, C.K, M, rows):
                sys.exit(f"{rname(key)}: lane ({b}, {l}) fails alone: an unlisted hard case")
    return hard


def probe():
    for key in regions():
        C, g = params(key)
        print(rname(key), f"L={g.L} Dn={g.Dn} E={C.E} e0={g.e0} nb={spec(key)[2] >> g.L}", flush=True)


def index(info):
    """The index module: the regions by family, their specs, and the hard cases."""
    out = ["/-\nGenerated by tools/gen/trig/gen_tanpif_cert.py: every region of the binary32 tanpi certificates.\n-/"]
    mods = sorted({(f"Tan{f}" if f in "CH" else n) for (f, k), n in info["names"]})
    out += [f"import Mathri.Pi.F32.CR.TanCert.{m}" for m in mods]
    out += ["import Mathri.Pi.F32.CR.TMDTanLanes", "import Mathri.Pi.F32.CR.TMD"]
    hard = info["hard"]
    out.append(f"""
namespace Mathri.Pi.F32.CR.TanCert

open Mathri.LaneGeo Mathri.Pi.F32.CR Mathri.F32 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 100000

/-- The hard inputs `n·2^-s`, `2^23 ≤ n < 2^24`. -/
def hardR : List (ℕ × ℕ) := {lst(f'({h[3]}, {h[4]})' for h in hard)}

/-- The margin of `D j`: `4100 + ⌈2^20/(3·2^j)⌉`. -/
def kD (j : ℕ) : ℕ := 4100 + (2 ^ 20 + 3 * 2 ^ j - 1) / (3 * 2 ^ j)

/-- The scale of the cell `m`: `tan(π/2 - π·m·2^-25)/2^eC(m)` lies in `[1/2, 4)`. -/
def eC (m : ℕ) : ℕ :=
  if m < 2 then 22 else if m < 4 then 21 else if m < 8 then 20 else if m < 16 then 19 else
    if m < 32 then 18 else 17
""")
    fams = {"T": (range(3, 27), "the region `T k` of `tan(πr)`, `r = (2^23 + J)·2^-(k+23)`"),
            "P": (range(3, 20), "the region `P k` of `tan(πr)`, `r = 1/2 - m·2^-25`, "
                  "`2^(25-k) ≤ m < 2^(26-k)`, from the largest `m`"),
            "C": (range(1, 64), "the cell `m` of `tan(πr)`, `r = 1/2 - m·2^-25`"),
            "D": (range(0, 22), "the region `D j` of `x = π·m·2^-(26+j)`, `2^j ≤ m < 2^(j+1)`")}
    names = dict(info["names"])
    for f, (rng, doc) in fams.items():
        lo = rng[0]
        out.append(f"/-- {doc[0].upper() + doc[1:]}. -/\ndef tan{f} : ℕ → RegionTn")
        out += [f"  | {k} => {names[(f, k)]}.region" for k in rng]
        out.append(f"  | _ => {names[(f, lo)]}.region\n")
        out.append(f"/-- The enclosures at the first input of {doc[4:]}. -/\ndef q{f} : ℕ → RQ")
        out += [f"  | {k} => {names[(f, k)]}.q0" for k in rng]
        out.append(f"  | _ => {names[(f, lo)]}.q0\n")
    out.append("/-- The region of the scaled inputs: `x = π·(2^23 + J)·2^-49`. -/\n"
               f"def tanL : RegionTn := {names[('L', 0)]}.region\n")
    args = {"T": ("k + 23", "2 ^ 23", "2 ^ 23", "0", "151 - k", "4097", "false", "false"),
            "P": ("25", "2 ^ 24 - 2 ^ (26 - k) + 1", "2 ^ (25 - k)", "k - 3", "150", "4097", "false", "false"),
            "C": ("25", "2 ^ 24 - k", "1", "eC k", "150", "4097", "false", "false"),
            "D": ("26 + k", "2 ^ k", "2 ^ k", "0", "125", "kD k", "true", "true")}
    tail = "rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl"
    for f, (rng, doc) in fams.items():
        a = " ".join(f"({x})" for x in args[f])
        out.append(f"theorem {f}_ok : ∀ k, {rng[0]} ≤ k → k ≤ {rng[-1]} →\n"
                   f"    TanOK hardR (tan{f} k) {a}")
        for k in rng:
            out.append(f"  | {k}, _, _ => ⟨{names[(f, k)]}.ok, {tail}, ⟨q{f} {k}, by decide +kernel⟩,\n"
                       f"      by decide +kernel, by decide +kernel⟩")
        for k in range(rng[0]):
            out.append(f"  | {k}, h, _ => absurd h (by norm_num)")
        out.append(f"  | k + {rng[-1] + 1}, _, h => absurd h (by omega)\n")
    out.append("""/-- The regions of `x` have no hard lanes. -/
theorem L_hard : tanL.hard = [] := rfl

theorem D_hard (j : ℕ) : (tanD j).hard = [] := by
  unfold tanD; split <;> rfl

/-- The margins of `D j`, as `Mathri.Pi.F32.CR.tgood_sub` takes them. -/
theorem kD_ok : ∀ j, j ≤ 21 → 3 * 2 ^ j * 4100 + 2 ^ 20 ≤ 3 * 2 ^ j * kD j := by decide

/-- The scales of the cells. -/
theorem eC_le : ∀ m, eC m ≤ 22 := by
  intro m; unfold eC; split_ifs <;> omega
""")
    out.append(f"theorem L_ok : TanOK hardR tanL 49 (2 ^ 23) (2 ^ 23) 0 125 7600 true false :=\n"
               f"  ⟨{names[('L', 0)]}.ok, {tail}, ⟨⟨0, 0, 0, 0⟩, by decide +kernel⟩, by decide +kernel,\n"
               f"    by decide +kernel⟩\n")
    for w, y, name, n, s_, dd, Nn, E, e0 in hard:
        out.append(f"/-- The cell of the hard case `0x{w:08x}`. -/\n"
                   f"theorem ok_{w:08x} : TanOK hardR {name}.region {s_} {n} 1 {e0} {E} 4097 false false :=\n"
                   f"  ⟨{name}.ok, {tail}, ⟨{name}.q0, by decide +kernel⟩, by decide +kernel,\n"
                   f"    by decide +kernel⟩\n")
        out.append(f"/-- The hard case `0x{w:08x}`, rounding to `0x{y:08x}`. -/\n"
                   f"theorem round_{w:08x} : Model.roundAt fmt (Real.tan (Real.pi *\n"
                   f"    val (ExecFloat.Binary.ofNatBits 0x{w:08x} : Binary32))) =\n"
                   f"      val (ExecFloat.Binary.ofNatBits 0x{y:08x} : Binary32) :=\n"
                   f"  TanOK.round_word ok_{w:08x} (J := 0) (by norm_num) {name}.hard_{w:08x}\n"
                   f"    (by decide +kernel) (by decide +kernel) (by norm_num)\n")
    alts = " | ".join("rfl" for _ in hard)
    out.append(f"""/-- The hard cases of `tanpi`. -/
theorem hard_round : ∀ p ∈ Mathri.TMD.tanpifHard, Model.roundAt fmt (Real.tan (Real.pi *
    val (ExecFloat.Binary.ofNatBits p.1 : Binary32))) = val (ExecFloat.Binary.ofNatBits p.2 : Binary32) := by
  intro p hp
  simp only [Mathri.TMD.tanpifHard, List.mem_cons, List.not_mem_nil, or_false] at hp
  obtain {alts} := hp
""" + "\n".join(f"  · exact round_{h[0]:08x}" for h in hard) + "\n")
    out.append("end Mathri.Pi.F32.CR.TanCert\n")
    path = os.path.join(DIR, "TanCert.lean")
    open(path, "w", encoding="utf-8", newline="\n").write(as_module("\n".join(out), private=PRIVATE))


def main():
    args = sys.argv[1:]
    if args == ["--probe"]:
        return probe()
    if args == ["--index"]:
        info = json.load(open(os.path.join(CACHE_DIR, "index.json")))
        info["names"] = [((f, k), n) for (f, k), n in info["names"]]
        return index(info)
    os.makedirs(OUT, exist_ok=True)
    os.makedirs(CACHE_DIR, exist_ok=True)
    keys = regions()
    hl = hard_inputs()
    from multiprocessing import Pool
    jobs = int(os.environ.get("NJOBS", "8"))
    sims = {}
    with Pool(jobs) as pool:
        for key, d in pool.imap_unordered(region_job, keys):
            sims[key] = d
            if d["secs"] > 5:
                print(f"{rname(key)}: {len(d['bad'])} flagged, {d['secs']:.0f}s", file=sys.stderr, flush=True)
    found = []
    cells = {"C": [], "H": []}
    for key in keys:
        d = sims[key]
        C, g = params(key)
        hard = check_region(key, d, hl)
        s_, n0 = spec(key)[:2]
        if key[0] == "H":
            E, e0 = spec(key)[3:5]
            found += [(w, y, rname(key), n0, s_, dd, Nn, E, e0) for w, y, J, dd, Nn in hard]
        it = (key, C, g, spec(key)[2] >> g.L, d, hard)
        if key[0] in cells:
            cells[key[0]].append(it)
        else:
            emit(*it)
    emit_cells("TanC", "the inputs `1/2 - m·2^-25`, `m < 64`: each a region of one lane, "
               "`2^96·tan(π·(2^24 - m)·2^-25)/2^eC(m)`, with no step.", cells["C"])
    emit_cells("TanH", "the hard cases: each a region of one lane, `2^96·tan(π·a)/2^e0`, with no "
               "step, and its rounding.", cells["H"])
    info = dict(names=[(k, rname(k)) for k in keys], hard=sorted(found))
    json.dump(info, open(os.path.join(CACHE_DIR, "index.json"), "w"))
    info["names"] = [(tuple(k), n) for k, n in info["names"]]
    index(info)





# ---- the cell certificates (`cell`) ----
#
# With the argument `cell`, the regions are checked against every point of the 25-bit grid
# (`Mathri.F32.g25`) with the margin 2^-47 of `Mathri.TMD.tanpif_cell` (K = 8192 at M = 60), into
# Mathri/Pi/F32/CR/CellPoly/CertTan:
#
# * `T k`, k = 3..29, `P k`, `C m` as above.
# * `L`: x = pi (2^23 + J) 2^-49, the identity, with the margin KL_TAN 2^-60, which also covers
#   tan(pi r) - pi r <= (pi r)^3 (`Mathri.Pi.F32.CR.tan_cube`) for r < 2^-29; it stands for every
#   normal r < 2^-29.
# * `D j`, j = 0..22: pi m 2^-149 itself, against the subnormal grid (`gen_pif_cert.lin_params`).
#
# A flagged lane must be the reduced argument of a listed input (`Mathri.TMD.tanpifCellNear`).

KT_CELL = 8192
KL_TAN = 8240
KD_TAN = 8193
CELL_OUT_T = os.path.join(DIR, "CellPoly", "CertTan")
CELL_CACHE_T = os.path.join(ROOT, ".lake", "gen_tanpif_cert_cell")


def tan_near():
    from gen_pif_cert import near_list
    return near_list("tanpifCellNear")


def cell_regions_t():
    return ([("T", k) for k in range(3, 30)] + [("P", k) for k in range(3, 20)]
            + [("C", m) for m in range(1, 64)] + [("L", 0)] + [("D", j) for j in range(23)])


def cname_t(key):
    return key[0] + ("" if key[0] == "L" else str(key[1]))


def params_cell(key):
    """(C, g, s, n0, cnt) of a region of the cell certificates."""
    from gen_pif_cert import lin_params
    if key[0] in "LD":
        return lin_params(key, KL_TAN, KD_TAN)
    C, g = params(key)
    s, n0, cnt = spec(key)[:3]
    return Cfg(C.W, C.P, C.Q, KT_CELL, M, C.D, C.E, True), g, s, n0, cnt


def start_cell(key, C, g, s, n0):
    """The enclosure at the first block, and the enclosures `q` of `trigPiOK` (tan)."""
    from gen_pif_cert import lin_start
    if g.lin:
        return None, lin_start(C, g, s, n0)
    q = trig_pi(s, n0)
    S = scale(C, g)
    return q, ((q[2] << S) // q[1], cdiv(q[3] << S, q[0]))


def cell_job_t(key):
    from gen_pif_cert import _cache, tn_cell_sim
    os.makedirs(CELL_CACHE_T, exist_ok=True)
    tm = time.time()
    C, g, s, n0, cnt = params_cell(key)
    q, t0 = start_cell(key, C, g, s, n0)
    ck = f"{C.K}:{C.E}:{g.e0}:{g.L}:{g.Dn}:{t0}"

    def run():
        bad, ts, tEnd = tn_cell_sim(C, g, t0, cnt >> g.L)
        return dict(bad=bad, ts=ts, tEnd=tEnd, q=q)
    res = _cache(os.path.join(CELL_CACHE_T, cname_t(key) + ".json"), ck, run)
    return key, res, time.time() - tm


def lane_of_cell(key, w):
    """The lane of the input word `w` in a region `T`, `P` or `C`, or None."""
    C, g, s, n0, cnt = params_cell(key)
    n, ss = word_val(w)
    if ss > s or (key[0] in "LD"):
        return None
    J = (n << (s - ss)) - n0
    return J if 0 <= J < cnt else None


def emit_tn_cell(key, res, hard):
    from gen_pif_cert import tn_cell_body
    name = cname_t(key)
    C, g, s, n0, cnt = params_cell(key)
    nb = cnt >> g.L
    f = "x" if g.lin else "tan x"
    what = (f"the lanes of `x = π·({n0} + J)·2^-{s}`, `2^96·({f})/2^{g.e0}·2^({150 - C.E})`, in blocks "
            f"of `2^{g.L}`, by `{g.Dn}` powers of `j`, against the 25-bit grid.")
    head = (f"/-\nGenerated by tools/gen/trig/gen_tanpif_cert.py cell: {what}\n-/\n"
            "import Mathri.Pi.F32.CR.CellPoly.CertLaneTn\nimport Mathri.F32.LaneRot\n\nopen Mathri.LaneGeo\n\n"
            "set_option maxRecDepth 100000\n")
    body = tn_cell_body(f"Mathri.Pi.F32.CR.CellPoly.CertTan.{name}", C, g, nb, res, hard, PART)
    q = res["q"] or (0, 0, 0, 0)
    body = body.replace("theorem ok :", f"/-- `2^96·cos` and `2^96·sin` at the first input (unused by `x`). -/\n"
                        f"def q0 : RQ := ⟨{q[0]}, {q[1]}, {q[2]}, {q[3]}⟩\n\ntheorem ok :", 1)
    return head, body


def main_cell(args):
    from multiprocessing import Pool
    keys = cell_regions_t()
    if args:
        keys = [k for k in keys if cname_t(k) in args]
    jobs = int(os.environ.get("NJOBS", "6"))
    res = {}
    with Pool(jobs) as pool:
        for key, r, secs in pool.imap_unordered(cell_job_t, keys):
            res[key] = r
            print(f"{cname_t(key)}: {len(r['bad'])} flagged, {secs:.0f}s", file=sys.stderr, flush=True)
    if os.environ.get("SIM_ONLY"):
        return
    near = tan_near()
    ok = True
    cells = []
    os.makedirs(CELL_OUT_T, exist_ok=True)
    for key in keys:
        r = res[key]
        C, g, s, n0, cnt = params_cell(key)
        flagged = sorted({(b << g.L) + l for b, l in r["bad"]})
        if key[0] in "TPC":
            hard = sorted({J for w, _ in near if 0x31000000 <= w < 0x3f000000 for J in [lane_of_cell(key, w)]
                           if J is not None})
        else:
            hard = flagged
        extra = [J for J in flagged if J not in hard]
        if extra:
            ok = False
            print(f"{cname_t(key)}: unlisted flagged lanes {extra}", file=sys.stderr)
        head, body = emit_tn_cell(key, r, hard)
        if key[0] == "C":
            cells.append((head, body))
            continue
        open(os.path.join(CELL_OUT_T, cname_t(key) + ".lean"), "w", encoding="utf-8", newline="\n").write(
            as_module(head + "\n" + body, private=PRIVATE))
    if cells:
        head = cells[0][0].split("\n-/\n", 1)
        txt = ("/-\nGenerated by tools/gen/trig/gen_tanpif_cert.py cell: the inputs `1/2 - m·2^-25`, `m < 64`: each a "
               "region of one lane, `2^96·tan(π·(2^24 - m)·2^-25)/2^eC(m)`, with no step, against the 25-bit "
               "grid.\n-/\n" + head[1] + "\n" + "\n".join(b for _, b in cells))
        open(os.path.join(CELL_OUT_T, "C.lean"), "w", encoding="utf-8", newline="\n").write(
            as_module(txt, private=PRIVATE))
    assert ok, "flagged lanes outside the listed inputs"
    emit_cell_index_t(res)


def emit_cell_index_t(res):
    """`CertTan.lean`: the regions of the cell certificates of `tanpif` by family, and what the proof
    takes of them; `CertNearTan.lean`: the listed inputs."""
    from gen_pif_cert import check_reduced, emit_near, near_list
    near = tan_near()
    R = sorted(set(word_val(w) for w, _ in near if w < 0x3f000000))
    out = ["/-\nGenerated by tools/gen/trig/gen_tanpif_cert.py cell: every region of the cell certificates of "
           "`tanpif`.\n-/"]
    mods = [f"T{k}" for k in range(3, 30)] + [f"P{k}" for k in range(3, 20)] + ["C", "L"] + \
        [f"D{j}" for j in range(23)]
    out += [f"import Mathri.Pi.F32.CR.CellPoly.CertTan.{m}" for m in mods]
    out.append("import Mathri.Pi.F32.CR.CellPoly.CertDefs")
    out.append("import Mathri.Pi.F32.CR.CellPoly.TMD")
    out.append(f"""
namespace Mathri.Pi.F32.CR.CellPoly.CertTan

open Mathri.LaneGeo Mathri.F32 Mathri.Pi.F32.CR Mathri.Pi.F32.CR.CellPoly

set_option maxRecDepth 100000

/-- The listed arguments `r = n·2^-s < 1/2` of `tan(πr)`. -/
def tanNearR : List (ℕ × ℕ) := {lst(f'({n}, {s_})' for n, s_ in R)}

/-- The scale of the cell `m`: `tan(π/2 - π·m·2^-25)/2^eC(m)` lies in `[1/2, 4)`. -/
def eC (m : ℕ) : ℕ :=
  if m < 2 then 22 else if m < 4 then 21 else if m < 8 then 20 else if m < 16 then 19 else
    if m < 32 then 18 else 17
""")
    fams = {"T": (range(3, 30), "the region `T k` of `tan(πr)`, `r = (2^23 + J)·2^-(k+23)`"),
            "P": (range(3, 20), "the region `P k` of `tan(πr)`, `r = 1/2 - m·2^-25`, "
                  "`2^(25-k) ≤ m < 2^(26-k)`, from the largest `m`"),
            "C": (range(1, 64), "the cell `m` of `tan(πr)`, `r = 1/2 - m·2^-25`"),
            "D": (range(0, 23), "the region `D j` of `x = π·m·2^-149`, `2^j ≤ m < 2^(j+1)`")}
    for f, (rng, doc) in fams.items():
        lo = rng[0]
        out.append(f"/-- {doc[0].upper() + doc[1:]}. -/\ndef tan{f} : ℕ → RegionTn")
        out += [f"  | {k} => {f}{k}.region" for k in rng]
        out.append(f"  | _ => {f}{lo}.region\n")
        out.append(f"/-- The enclosures at the first input of {doc[4:]}. -/\ndef q{f} : ℕ → RQ")
        out += [f"  | {k} => {f}{k}.q0" for k in rng]
        out.append(f"  | _ => {f}{lo}.q0\n")
    out.append("/-- The region of the scaled inputs: `x = π·(2^23 + J)·2^-49`. -/\n"
               "def tanL : RegionTn := L.region\n")
    args = {"T": ("k + 23", "2 ^ 23", "2 ^ 23", "0", "151 - k", "false", "2 ^ 23 + J", "k + 23", KT_CELL),
            "P": ("25", "2 ^ 24 - 2 ^ (26 - k) + 1", "2 ^ (25 - k)", "k - 3", "150", "false",
                  "2 ^ 24 - 2 ^ (26 - k) + 1 + J", "25", KT_CELL),
            "C": ("25", "2 ^ 24 - k", "1", "eC k", "150", "false", "2 ^ 24 - k + J", "25", KT_CELL),
            "D": ("26 + k", "2 ^ k", "2 ^ k", "123 - k", "k + 2", "true", "2 ^ k + J", "149", KD_TAN)}
    for f, (rng, doc) in fams.items():
        s_, n0, cnt, e0, E, lin, u, us, K = args[f]
        out.append(f"theorem {f}_ok : ∀ k, {rng[0]} ≤ k → k ≤ {rng[-1]} →\n"
                   f"    TnCellOK (tan{f} k) ({s_}) ({n0}) ({cnt}) ({e0}) ({E}) {lin}\n"
                   f"      (fun J => memR tanNearR ({u}) ({us})) ∧ (tan{f} k).C.K = {K}")
        for k in rng:
            q = f"q{f} {k}" if f != "D" else "⟨0, 0, 0, 0⟩"
            geo = "Or.inl (by decide +kernel)" if f != "C" else "Or.inr ⟨rfl, rfl⟩"
            out.append(f"  | {k}, _, _ => ⟨⟨{f}{k}.ok, rfl, rfl, rfl, rfl, rfl, by decide, ⟨{q}, by decide +kernel⟩,\n"
                       f"      {geo}, by decide +kernel⟩, rfl⟩")
        for k in range(rng[0]):
            out.append(f"  | {k}, h, _ => absurd h (by norm_num)")
        out.append(f"  | k + {rng[-1] + 1}, _, h => absurd h (by omega)\n")
    out.append(f"""/-- The region of `πr`, `r = M·2^-k`, `53 ≤ k ≤ 149`: lanes `π·M·2^-49`. -/
theorem L_ok : TnCellOK tanL 49 (2 ^ 23) (2 ^ 23) 0 125 true
      (fun J => (List.range' 53 97).all (fun k => memR tanNearR (2 ^ 23 + J) k)) ∧
    tanL.C.K = {KL_TAN} :=
  ⟨⟨L.ok, rfl, rfl, rfl, rfl, rfl, by decide, ⟨⟨0, 0, 0, 0⟩, by decide +kernel⟩,
    Or.inl (by decide +kernel), by decide +kernel⟩, rfl⟩

/-- The scales of the cells. -/
theorem eC_le : ∀ m, eC m ≤ 22 := by
  intro m; unfold eC; split_ifs <;> omega
""")
    out.append("""/-! The reduced arguments of the listed inputs are listed (`Mathri.Pi.F32.CR.CellPoly.dirOK`,
`modeOK`, `multOK`). -/

theorem dir_ok : dirOK Mathri.TMD.tanpifCellNear tanNearR = true := by decide +kernel

theorem mode_ok : modeOK Mathri.TMD.tanpifCellNear tanNearR 24 (2 ^ 24) false = true := by
  decide +kernel

theorem mult_ok : multOK Mathri.TMD.tanpifCellNear tanNearR = true := by decide +kernel
""")
    out.append("end Mathri.Pi.F32.CR.CellPoly.CertTan\n")
    # The certificates stay private imports, and the definitions keep their bodies to this module:
    # a proof that imports the index loads only it.
    text = as_module("\n".join(out), private_imports=r"Mathri\.Pi\.F32\.CR\.CellPoly\.CertTan\..*")
    open(os.path.join(DIR, "CellPoly", "CertTan.lean"), "w", encoding="utf-8", newline="\n").write(
        text.replace("@[expose] public section", "public section"))
    ck = check_reduced(near, R, 2)
    assert ck["dir"](R) and ck["mode"](R, 24, 1 << 24, False) and ck["mult"](R), "tan reduced"
    emit_near(2, "tanpifCellNear", "CertNearTan", os.path.join(DIR, "CellPoly", "CertNearTan.lean"))


if __name__ == "__main__":
    if sys.argv[1:2] == ["cell"]:
        main_cell(sys.argv[2:])
    else:
        main()
