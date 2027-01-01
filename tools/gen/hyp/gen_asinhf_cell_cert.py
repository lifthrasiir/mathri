#!/usr/bin/env python3
"""Write the kernel certificates of the axioms `Mathri.TMD.asinhf_cell`, `acoshf_cell` and
`atanhf_cell` (Mathri/Asinh/F32/CR/CellPoly/TMD.lean), from the output side
(Mathri.Asinh.F32.CR.CellPoly.Cert, NearCert).

If F(y) - b and F(y) + b (F = arsinh, arcosh or artanh, b = 3 2^-50 F(y)) are not in one cell of the
25-bit grid, a point g = (2^24 + J) 2^(KB-24) of that grid lies within b of F(y), and y lies within
K 2^-60 G(g) of G(g), G = sinh, cosh or tanh. For each output binade 2^KB the points form one region
of lanes:

  sinh, cosh: G(g_J) = (A rho^J -+ B tau^J) 2^(E0-150), rho = e^(2^(KB-24)), tau = 1/rho, checked by
              `Mathri.LaneGeo.checkH` (tools/gen/common/lanehyp.py);
  tanh:       2^P tanh(g_J) 2^sh, by the series of `Mathri.LaneGeo.checkT` (tools/gen/common/lanetanh.py),

against the binary32 numbers (`pt`). A lane the rows flag is checked alone; failing that, it is near
exactly one binary32 number (`nearH`, `nearT`): a listed input of `<f>fCellNear`, or an input checked
directly (`NearCert`, `goodOK`: F(y) +- b in one cell). The listed inputs are checked directly too
(`listedOK`: F(y) strictly inside the listed cell).

Usage: python3 tools/gen/hyp/gen_asinhf_cell_cert.py [--cache DIR] [--index | REGION...]
  With no REGION, writes Mathri/Asinh/F32/CR/CellPoly/Cert/*.lean, Cert.lean and NearCert.lean;
  --index writes only Cert.lean; REGION (e.g. Asinh-3) only checks that region. --cache DIR keeps the
  flagged lanes of each region there (they take a few seconds each).
"""
import json
import os
import re
import struct
import sys
import time
from decimal import Decimal, getcontext

import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
import lanehyp
import lanetanh
from lanescale import L, N, P, cl, enc, ename, grid, lst
from leanmod import as_module

# The lemmas these modules use only themselves (see `as_module`).
PRIVATE = r'check_\d+|near_of'

getcontext().prec = 90
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../..")
BASE = os.path.join(ROOT, "Mathri", "Asinh", "F32", "CR", "CellPoly")
NS = "Mathri.Asinh.F32.CR.CellPoly"
MG = 60                 # the margin is K/2^MG of the lane
PART_H = 32             # blocks per check of sinh, cosh
PART_T = 16             # blocks per check of tanh
TOP_H = Decimal("89.44")    # F(2^128) + b < TOP_H for arsinh, arcosh
TOP_T = Decimal("8.6645")   # artanh(1 - 2^-24) + b < TOP_T
FUNCS_H = {
    # name: (sg, KBmin, KBmax, Q, W)
    "Asinh": (False, -13, 6, P + 13, 2 * P + 17),
    "Acosh": (True, -12, 6, P + 2, 2 * P + 6),
}
T_KB = (-12, 3)
Q_T = P + 16
W_T = P + 1 + Q_T + 9
NEAR = {"Asinh": "asinhfCellNear", "Acosh": "acoshfCellNear", "Atanh": "atanhfCellNear"}


def near_list(fn):
    src = open(os.path.join(BASE, "TMD.lean"), encoding="utf-8").read()
    tag = NEAR[fn]
    body = re.search(rf"^-- BEGIN {tag}$(.*?)^-- END {tag}$", src, re.M | re.S).group(1)
    return [(int(a, 16), int(b)) for a, b in re.findall(r"\((0x[0-9a-f]+), (\d+)\)", body)]


def wide(q, sh=0):
    """`enc` with room for `Mathri.F32.expOK`'s own error at exponents that are not powers of two."""
    lo, hi = enc(q, sh)
    s = (hi >> 72) + 64
    return max(lo - s, 0), hi + s


def ceil_div(a, b):
    return -(-a // b)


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


def write(path, text, private_imports=None):
    open(path, "w", encoding="utf-8", newline="\n").write(
        as_module(text, private=PRIVATE, private_imports=private_imports))


def parts_of(nb, part):
    return [(b0, min(part, nb - b0)) for b0 in range(0, nb, part)]


def ok_theorem(parts):
    arms = " | ".join("rfl" for _ in parts)
    cases = "\n".join(f"    · exact check_{i}" for i in range(len(parts)))
    return f"""theorem ok : region.OK where
  cover := by decide +kernel
  parts := by
    intro p hp
    simp only [region, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with {arms}
{cases}
  exc := by decide +kernel
"""


def top_lanes(top, KB):
    """The points `(2^24 + J) 2^(KB-24)` below `top`: `J < top_lanes`."""
    return int((top * Decimal(2) ** (24 - KB) - (1 << 24)).to_integral_value("ROUND_FLOOR")) + 1


# --------------------------------------------------------------------------------------------
# the real functions and the words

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


def ffun(fn, y):
    if fn == "Asinh":
        return (y + (y * y + 1).sqrt()).ln()
    if fn == "Acosh":
        return (y + (y * y - 1).sqrt()).ln()
    return ((1 + y) / (1 - y)).ln() / 2


def g25s(n):
    """`2^200 g25 n`."""
    return n << 50 if n < 1 << 24 else ((1 << 24) + n % (1 << 24)) << (n // (1 << 24) + 49)


def cell_of(F):
    """The cell `n` of the 25-bit grid with `g25 n <= F < g25 (n + 1)`, F >= 2^-126."""
    KB = 0
    while Decimal(2) ** KB > F:
        KB -= 1
    while Decimal(2) ** (KB + 1) <= F:
        KB += 1
    j = int((F / Decimal(2) ** (KB - 24)).to_integral_value("ROUND_FLOOR")) - (1 << 24)
    assert 0 <= j < 1 << 24
    return (KB + 127 << 24) + j


def near_word(E, dd, n):
    """`Mathri.LaneGeo.nearWord`."""
    return (E + dd - 24 << 23) + n - (1 << 23) if E + dd >= 25 else n


# --------------------------------------------------------------------------------------------
# the direct checks (`Mathri.Asinh.F32.CR.CellPoly.NearDefs`)

def dcell(fn, w, c, bn, bd):
    """The `DCell` of word w in the cell c, or None if `dcellOK` (`tcellOK`) fails."""
    lo, hi = g25s(c), g25s(c + 1)
    assert lo % (1 << 152) == 0 and hi % (1 << 152) == 0
    lo >>= 152
    hi >>= 152
    xn, xd = word_q(w)
    if fn == "Atanh":
        e = wide(2 * Decimal(lo) / Decimal(2) ** 48)
        e2 = wide(2 * Decimal(hi) / Decimal(2) ** 48)
        D, U, Dm = bd * bd, bd * bd + 2 * bn * bd + 4 * bn * bn, bd * bd - 2 * bn * bd
        S = 1 << 96
        ok = 4 * bn <= bd and xn < xd and 0 < lo and \
            (xd - xn) * (e[1] * U + S * D) < 2 * S * D * xd < (xd - xn) * (e2[0] * Dm + S * D)
        return (w, c, lo, hi, e[0], e[1], 0, 0, e2[0], e2[1], 0, 0) if ok else None
    p = wide(Decimal(lo) / Decimal(2) ** 48)
    q = wide(-Decimal(lo) / Decimal(2) ** 48)
    p2 = wide(Decimal(hi) / Decimal(2) ** 48)
    q2 = wide(-Decimal(hi) / Decimal(2) ** 48)
    D, U, Dm = bd * bd, bd * bd + bn * bd + bn * bn, bd * bd - bn * bd
    if fn == "Acosh":
        V, Up = bd * bd + bn * bn - bn * bd, bd * bd + bn * bd
        ok = (p[1] * U + q[1] * V) * xd < 2 ** 97 * xn * D < (p2[0] * Dm + q2[0] * Up) * xd
    else:
        ok = p[1] * U * xd < 2 ** 97 * xn * D + q[0] * Dm * xd and \
            2 ** 97 * xn * D + q2[1] * U * xd < p2[0] * Dm * xd
    ok = ok and 2 * bn <= bd and 0 < lo
    return (w, c, lo, hi, p[0], p[1], q[0], q[1], p2[0], p2[1], q2[0], q2[1]) if ok else None


def listed_cell(fn, w, c):
    d = dcell(fn, w, c, 0, 1)
    assert d is not None, ("listed cell fails", fn, hex(w), c)
    return d


def good_cell(fn, w):
    """An unlisted word near a lane: F(y) +- 3 2^-50 F(y) in one cell."""
    F = ffun(fn, wval(w))
    c = cell_of(F)
    hi = g25s(c + 1) >> 152
    d = dcell(fn, w, c, 3 * hi, 1 << 98)
    assert d is not None, ("good cell fails", fn, hex(w), c)
    return d


# --------------------------------------------------------------------------------------------
# sinh and cosh

def margin_h(sg, k):
    """Km with 3 2^10 (2^k or 2^12 + 2^k) (2^20 + 1) <= Km 2^32 (`margin_lane`)."""
    x = (1 << k) if sg else (1 << 12) + (1 << k)
    return ceil_div(3 * (1 << 10) * x * ((1 << 20) + 1), 1 << 32)


def hyp_data(fn, KB):
    sg, _, KBmax, _, _ = FUNCS_H[fn]
    x0 = Decimal(2) ** KB
    h = Decimal(2) ** (KB - 24)
    g = (x0.exp() + (-x0).exp()) / 2 if sg else (x0.exp() - (-x0).exp()) / 2
    t = 0
    while Decimal(2) ** t > g:
        t -= 1
    while Decimal(2) ** (t + 1) <= g:
        t += 1
    E0 = 150 + t
    A = wide(x0, 149 - E0)
    B = wide(-x0, 149 - E0)
    k = KB + 13
    nb = (1 << 24) // N if KB < KBmax else ceil_div(top_lanes(TOP_H, KB), N)
    return dict(fn=fn, KB=KB, k=k, sg=sg, cs=[enc(h * (1 << i)) for i in range(L)],
                ds=[enc(-h * (1 << i)) for i in range(L)], R=enc(h * N), S=enc(-h * N),
                st0=(A[0], A[1], B[0], B[1], E0), kn=max(149 - E0, 0), kp=max(E0 - 149, 0), nb=nb,
                K=margin_h(sg, k))


def near_params_h(d, J):
    """(dd, N, E): lane J has exactly one binary32 number within its margin (`nearH`)."""
    lo, hi, E = lanehyp.lane(d, J, d["sg"])
    mg = cl(hi, d["K"], MG)
    for dd in (0, 1, 2):
        if lo >= (1 << (P + dd - 1)) + mg and hi + mg < 1 << (P + dd):
            s = grid(E, dd)
            n = (hi + mg) >> s
            if ((n - 1) << s) + mg < lo and hi + mg < (n + 1) << s:
                assert n < 1 << 24 and (E + dd < 25 or n >= 1 << 23), ("near", J)
                return dd, n, E
    raise ValueError(("near lane not near one point", d["fn"], d["KB"], J))


HEADER = """/-
Generated by tools/gen/hyp/gen_asinhf_cell_cert.py: {what}
-/
{imports}

namespace {ns}

open Mathri.LaneGeo Mathri.F32

set_option maxRecDepth 100000
"""


def emit_hyp(d, exc, near):
    fn, KB, k = d["fn"], d["KB"], d["k"]
    sg, _, _, Q, W = FUNCS_H[fn]
    name = f"{fn}{ename(KB)}"
    g = "cosh" if sg else "sinh"
    op = "+" if sg else "-"
    what = (f"the points `g = (2^24 + J)·2^({KB}-24)` of the 25-bit grid for `{fn.lower()}`, "
            f"`{g} g = (A·ρ^J {op} B·τ^J)·2^({d['st0'][4]}-150)`, `ρ = e^(2^({KB}-24))`, `τ = 1/ρ`, "
            f"against the binary32 numbers.")
    out = [HEADER.format(what=what, ns=f"{NS}.Cert.{name}",
                         imports=f"import Mathri.F32.ExpEnc\nimport Mathri.F32.LaneHyp\nimport {NS}.NearCert")]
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
               f"def near : List (ℕ × ℕ × ℕ × ℕ) := {lst(f'({J}, {dd}, {n}, {E})' for J, dd, n, E, _ in near)}\n")
    parts = parts_of(d["nb"], PART_H)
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
    n = 1 << (k + 11)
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
    out.append(ok_theorem(parts))
    out.append(f"""/-- Each excepted lane near a binary32 number: the number is checked directly. -/
theorem near_ok : near.all (fun c => region.nearOK c.1 c.2.1 c.2.2.1 c.2.2.2 &&
    NearCert.{fn.lower()}Known (nearWord c.2.2.2 c.2.1 c.2.2.1)) = true := by
  decide +kernel
""")
    out.append(f"end {NS}.Cert.{name}\n")
    write(os.path.join(BASE, "Cert", name + ".lean"), "\n".join(out), private_imports=r"Mathri\.F32\.ExpEnc")
    return name


def run_hyp(fn, KB, cache, known):
    sg, _, _, Q, W = FUNCS_H[fn]
    d = hyp_data(fn, KB)
    name = f"{fn}{ename(KB)}"
    t = time.time()
    exc = cache.get(name, lambda: lanehyp.simulate(d, W, Q, d["K"], MG, sg, pt=True))
    near = []
    for b, l in exc:
        J = b * N + l
        if lanehyp.lane_ok(d, J, sg, d["K"], MG, pt=True):
            continue
        dd, n, E = near_params_h(d, J)
        w = near_word(E, dd, n)
        near.append((J, dd, n, E, w))
    print(f"{name}: K={d['K']}, {d['nb']} blocks, {len(exc)} excepted, {len(near)} near "
          f"({sum(1 for x in near if x[4] not in known)} unlisted), {time.time() - t:.0f}s",
          file=sys.stderr, flush=True)
    return d, exc, near


# --------------------------------------------------------------------------------------------
# tanh

def shift(e):
    """`150 - E`: the lanes hold 2^P tanh g 2^sh, in [2^(P-1), 2^(P+2))."""
    return -e if e <= -2 else 2 if e == -1 else 1


def lanes_t(KB):
    return 16 if KB <= -5 else 15 if KB <= -2 else 14 if KB <= 1 else 13


def choose_d(e, Lb, sh):
    """The fewest powers D whose remainder `2p (q d)^(D+1)` stays below 2^(P-60) in lane units, at
    the region's first block (where it is largest)."""
    z0 = Decimal(2) ** e
    E = (2 * z0).exp()
    p = 1 / (1 + E)
    q = 1 - p
    d = (Decimal(2) ** (e - 23 + Lb)).exp() - 1
    for D in range(1, 60):
        if 2 * p * (q * d) ** (D + 1) * Decimal(2) ** (P + sh) < Decimal(2) ** (P - 60):
            return D
    raise ValueError(e)


def margin_t(k):
    """Km with 3 2^10 (2^11 + 2^k) (2^20 + 1) <= Km 2^31 (`margin_lane_tanh`), k = KB + 12."""
    return ceil_div(3 * (1 << 10) * ((1 << 11) + (1 << k)) * ((1 << 20) + 1), 1 << 31)


def tanh_data(KB):
    k = KB + 12
    Lb = lanes_t(KB)
    sh = shift(KB)
    D = choose_d(KB, Lb, sh)
    h = Decimal(2) ** (KB - 24)
    nlanes = (1 << 24) if KB < T_KB[1] else top_lanes(TOP_T, KB)
    K = margin_t(k)
    C = lanetanh.Cfg(W_T, P, Q_T, K, MG, D, 150 - sh, True)
    return dict(fn="Atanh", KB=KB, k=k, L=Lb, D=D, sh=sh, C=C, K=K, nb=ceil_div(nlanes, 1 << Lb),
                cs=[enc(2 * h * (1 << i)) for i in range(Lb)], r=enc(2 * h * (1 << Lb)),
                e0=wide(2 * Decimal(2) ** KB))


def near_params_t(d, J, rows):
    """(dd, N): lane J has exactly one binary32 number within its margin (`nearT`)."""
    C = d["C"]
    lo, hi = lanetanh.lane(C, d["cs"], d["e0"], d["r"], J, rows)
    mg = cl(hi, C.K, MG)
    for dd in (0, 1, 2):
        if lo >= (1 << (P + dd - 1)) + mg and hi + mg < 1 << (P + dd):
            s = grid(C.E, dd)
            n = (hi + mg) >> s
            if ((n - 1) << s) + mg < lo and hi + mg < (n + 1) << s:
                assert n < 1 << 24 and (C.E + dd < 25 or n >= 1 << 23), ("near", J)
                return dd, n
    raise ValueError(("near lane not near one point", d["KB"], J))


def emit_tanh(d, exc, near):
    KB, k, Lb = d["KB"], d["k"], d["L"]
    name = f"Atanh{ename(KB)}"
    what = (f"the points `g = (2^24 + J)·2^({KB}-24)` of the 25-bit grid for `atanh`, `2^96·tanh g·2^{d['sh']}`, "
            f"in blocks of `2^{Lb}`, by `{d['D']}` powers of `e^(2jh) - 1`, against the binary32 numbers.")
    out = [HEADER.format(what=what, ns=f"{NS}.Cert.{name}",
                         imports=f"import Mathri.F32.ExpEnc\nimport Mathri.F32.LaneTanh\nimport {NS}.NearCert")]
    out.append(f"/-- The lanes' parameters. -/\ndef cfg : TCfg := {d['C'].lean()}\n")
    out.append(f"/-- The enclosures of `2^96·e^(2^(i{KB - 23:+d}))`. -/\ndef cs : List (ℕ × ℕ) := "
               f"{lst(f'({a}, {b})' for a, b in d['cs'])}\n")
    out.append(f"def e0 : ℕ × ℕ := ({d['e0'][0]}, {d['e0'][1]})\n")
    out.append(f"def r : ℕ × ℕ := ({d['r'][0]}, {d['r'][1]})\n")
    out.append(f"/-- The excepted lanes, as (block, lane). -/\ndef exc : List (ℕ × ℕ) := "
               f"{lst(f'({b}, {l})' for b, l in exc)}\n")
    out.append(f"/-- The excepted lanes near one binary32 number: (J, dd, N). -/\n"
               f"def near : List (ℕ × ℕ × ℕ) := {lst(f'({J}, {dd}, {n})' for J, dd, n, _ in near)}\n")
    parts = parts_of(d["nb"], PART_T)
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
    out.append(f"theorem r_ok : expOK {P} false {n << Lb} 0 0 r.1 r.2 = true := by\n  decide +kernel\n")
    out.append(f"theorem e0_ok : expOK {P} false {1 << (k + 37)} 0 0 e0.1 e0.2 = true := by\n"
               f"  decide +kernel\n")
    for i, (b0, nb) in enumerate(parts):
        out.append(f"theorem check_{i} : checkT cfg cs e0 r exc {b0} {nb} = true := by\n  decide +kernel\n")
    out.append(ok_theorem(parts))
    out.append(f"""/-- Each excepted lane near a binary32 number: the number is checked directly. -/
theorem near_ok : near.all (fun c => region.nearOK c.1 c.2.1 c.2.2 &&
    NearCert.atanhKnown (nearWord cfg.E c.2.1 c.2.2)) = true := by
  decide +kernel
""")
    out.append(f"end {NS}.Cert.{name}\n")
    write(os.path.join(BASE, "Cert", name + ".lean"), "\n".join(out), private_imports=r"Mathri\.F32\.ExpEnc")
    return name


def run_tanh(KB, cache, known):
    d = tanh_data(KB)
    name = f"Atanh{ename(KB)}"
    t = time.time()
    rows = lanetanh.pow_rows(d["C"], d["cs"])
    exc = cache.get(name, lambda: lanetanh.simulate(d["C"], d["cs"], d["e0"], d["r"], d["nb"], rows))
    near = []
    for b, l in exc:
        J = (b << d["L"]) + l
        if lanetanh.lane_ok(d["C"], d["cs"], d["e0"], d["r"], J, d["K"], MG, rows):
            continue
        dd, n = near_params_t(d, J, rows)
        w = near_word(d["C"].E, dd, n)
        near.append((J, dd, n, w))
    print(f"{name}: L={d['L']} D={d['D']} K={d['K']}, {d['nb']} blocks, {len(exc)} excepted, "
          f"{len(near)} near ({sum(1 for x in near if x[3] not in known)} unlisted), {time.time() - t:.0f}s",
          file=sys.stderr, flush=True)
    return d, exc, near


# --------------------------------------------------------------------------------------------
# the directly checked inputs and the index

def emit_near(cells):
    out = [HEADER.format(what="the inputs of `asinhf_cell`, `acoshf_cell` and `atanhf_cell` checked "
                              "directly: the listed inputs, and the other inputs near an excepted lane.",
                         imports=f"import {NS}.NearDefs\nimport {NS}.TMD", ns=f"{NS}.NearCert")]
    out.append(f"open {NS} Mathri.TMD\n")
    for fn in ("Asinh", "Acosh", "Atanh"):
        low = fn.lower()
        sg = {"Asinh": "0", "Acosh": "1", "Atanh": "2"}[fn]   # `Mathri.Asinh.F32.CR.CellPoly.dcellOK`
        lc, gc = cells[fn]
        cs = lambda c: "⟨" + ", ".join(str(x) for x in c) + "⟩"
        out.append(f"/-- The listed inputs of `{low}`. -/\ndef {low}Listed : List DCell := {lst(cs(c) for c in lc)}\n")
        out.append(f"/-- The other inputs of `{low}` near an excepted lane. -/\n"
                   f"def {low}Good : List DCell := {lst(cs(c) for c in gc)}\n")
        out.append(f"theorem {low}Listed_ok : {low}Listed.all (listedOK {sg} {NEAR[fn]}) = true := by\n"
                   f"  decide +kernel\n")
        out.append(f"theorem {low}Listed_cover : {NEAR[fn]}.all (fun p => {low}Listed.any (·.w == p.1)) = true := by\n"
                   f"  decide +kernel\n")
        out.append(f"theorem {low}Good_ok : {low}Good.all (goodOK {sg}) = true := by\n  decide +kernel\n")
        out.append(f"/-- The words checked directly. -/\ndef {low}Known (w : ℕ) : Bool :=\n"
                   f"  ({NEAR[fn]}.lookup w).isSome || {low}Good.any (·.w == w)\n")
    out.append(f"end {NS}.NearCert\n")
    write(os.path.join(BASE, "NearCert.lean"), "\n".join(out))


def index(names, tnames):
    mods = [names[(f, KB)][0] for f in FUNCS_H for KB in range(FUNCS_H[f][1], FUNCS_H[f][2] + 1)]
    mods += [tnames[KB][0] for KB in range(T_KB[0], T_KB[1] + 1)]
    out = ["/-\nGenerated by tools/gen/hyp/gen_asinhf_cell_cert.py: every region of the certificates of "
           "`Mathri.TMD.asinhf_cell`, `acoshf_cell` and `atanhf_cell`.\n-/"]
    out += [f"import {NS}.Cert.{m}" for m in mods]
    out.append(f"import {NS}.CertDefs")
    out.append(f"\nnamespace {NS}.Cert\n\nopen Mathri.LaneGeo Mathri.F32\n")
    for fn in FUNCS_H:
        sg, kbmin, kbmax, _, _ = FUNCS_H[fn]
        low = fn.lower()
        kmin, kmax = kbmin + 13, kbmax + 13
        ds = [names[(fn, KB)] for KB in range(kbmin, kbmax + 1)]
        for field, typ, f in (("", "RegionH", lambda n, d: f"{n}.region"), ("kp", "ℕ", lambda n, d: str(d["kp"])),
                              ("kn", "ℕ", lambda n, d: str(d["kn"])), ("K", "ℕ", lambda n, d: str(d["K"]))):
            what = {"": "The region", "kp": "The kp of the region", "kn": "The kn of the region",
                    "K": "The margin of the region"}[field]
            out.append(f"/-- {what} of `{low}` over the points `g = (2^24 + J)·2^(k-37)`. -/\n"
                       f"def {low}{field} : ℕ → {typ}")
            out += [f"  | {d['k']} => {f(n, d)}" for n, d in ds]
            out.append(f"  | _ => {f(*ds[0])}\n")
        out.append(f"""/-- The regions of `{low}`: their checks and their blocks. -/
theorem {low}_spec : ∀ k, {kmin} ≤ k → k ≤ {kmax} →
    HypOK ({low} k) {'true' if sg else 'false'} NearCert.{low}Known ({low}K k) k ({low}kp k) ({low}kn k) ∧
    ({low} k).nb = (if k < {kmax} then 256 else {ds[-1][1]['nb']}) ∧
    3 * 2 ^ 10 * (if {'true' if sg else 'false'} then 2 ^ k else 2 ^ 12 + 2 ^ k) * (2 ^ 20 + 1) ≤
      {low}K k * 2 ^ 32""")
        for k0 in range(kmin):
            out.append(f"  | {k0}, h, _ => absurd h (by omega)")
        for n, d in ds:
            out.append(f"  | {d['k']}, _, _ => ⟨⟨{n}.ok, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, "
                       f"{n}.cs_ok, {n}.ds_ok, {n}.r_ok, {n}.s_ok, {n}.a_ok, {n}.b_ok, rfl, "
                       f"near_of rfl {n}.near_ok⟩, rfl, by decide⟩")
        out.append(f"  | k + {kmax + 1}, _, h => absurd h (by omega)\n")
    ds = [tnames[KB] for KB in range(T_KB[0], T_KB[1] + 1)]
    kmax = T_KB[1] + 12
    for field, typ, f in (("", "RegionT", lambda n, d: f"{n}.region"), ("K", "ℕ", lambda n, d: str(d["K"]))):
        what = {"": "The region", "K": "The margin of the region"}[field]
        out.append(f"/-- {what} of `atanh` over the points `g = (2^24 + J)·2^(k-36)`. -/\n"
                   f"def atanh{field} : ℕ → {typ}")
        out += [f"  | {d['k']} => {f(n, d)}" for n, d in ds]
        out.append(f"  | _ => {f(*ds[0])}\n")
    lanes = [d["nb"] << d["L"] for _, d in ds]
    out.append(f"""/-- The regions of `atanh`: their checks and their lanes. -/
theorem atanh_spec : ∀ k, k ≤ {kmax} →
    TanhOK (atanh k) NearCert.atanhKnown (atanhK k) k ∧
    (atanh k).nb * 2 ^ (atanh k).cs.length = (if k < {kmax} then 2 ^ 24 else {lanes[-1]}) ∧
    3 * 2 ^ 10 * (2 ^ 11 + 2 ^ k) * (2 ^ 20 + 1) ≤ atanhK k * 2 ^ 31""")
    for n, d in ds:
        out.append(f"  | {d['k']}, _ => ⟨⟨{n}.ok, by decide, rfl, rfl, rfl, rfl, rfl, rfl, {n}.cs_ok, "
                   f"{n}.r_ok, {n}.e0_ok, near_ofT rfl {n}.near_ok⟩, rfl, by decide⟩")
    out.append(f"  | k + {kmax + 1}, h => absurd h (by omega)\n")
    out.append(f"end {NS}.Cert\n")
    write(os.path.join(BASE, "Cert.lean"), "\n".join(out))


def main():
    args = sys.argv[1:]
    cache = Cache(None)
    if args[:1] == ["--cache"]:
        cache = Cache(args[1])
        args = args[2:]
    index_only = args == ["--index"]
    only = [] if index_only else args
    os.makedirs(os.path.join(BASE, "Cert"), exist_ok=True)
    lists = {fn: near_list(fn) for fn in NEAR}
    listed = {fn: {w for w, _ in lists[fn]} for fn in NEAR}
    names, tnames, results = {}, {}, {}
    nears = {fn: set() for fn in NEAR}
    for fn in FUNCS_H:
        for KB in range(FUNCS_H[fn][1], FUNCS_H[fn][2] + 1):
            name = f"{fn}{ename(KB)}"
            names[(fn, KB)] = (name, hyp_data(fn, KB))
            if index_only or (only and f"{fn}{KB}" not in only):
                continue
            d, exc, near = run_hyp(fn, KB, cache, listed[fn])
            results[name] = ("h", d, exc, near)
            nears[fn] |= {x[4] for x in near}
    for KB in range(T_KB[0], T_KB[1] + 1):
        name = f"Atanh{ename(KB)}"
        tnames[KB] = (name, tanh_data(KB))
        if index_only or (only and f"Atanh{KB}" not in only):
            continue
        d, exc, near = run_tanh(KB, cache, listed["Atanh"])
        results[name] = ("t", d, exc, near)
        nears["Atanh"] |= {x[3] for x in near}
    if index_only:
        index(names, tnames)
        return
    cells = {}
    for fn in NEAR:
        lc = [listed_cell(fn, w, c) for w, c in lists[fn]]
        gc = [good_cell(fn, w) for w in sorted(nears[fn] - listed[fn])]
        cells[fn] = (lc, gc)
        print(f"{fn}: {len(lc)} listed, {len(gc)} good", file=sys.stderr, flush=True)
    if only:
        return
    emit_near(cells)
    for name, (kind, d, exc, near) in results.items():
        (emit_hyp if kind == "h" else emit_tanh)(d, exc, near)
    index(names, tnames)


if __name__ == "__main__":
    main()
