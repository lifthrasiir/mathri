#!/usr/bin/env python3
"""Write the kernel certificates of the binary32 sinpi and cospi table-maker's dilemma, from the input
side (Mathri.Pi.F32.CR.PiCert).

Both functions reduce to sin(pi r), r a binary32 number in (0, 1/2), and cos(pi a) for a < 2^-2;
the axiom's bound is b = 25 2^-54 |f| + 2^-190. The lanes are rotations, sin(phi0 + J d) with
d = pi u (u the ulp of the inputs), so that `Mathri.LaneGeo.checkR` runs on them, against the
midpoints of the output (`pt = false`):

* `S k`, k = 2..26: sin(pi r), r = (2^23 + J) 2^-(k+23) in [2^-k, 2^(1-k)). The region S 26, with
  a wider margin, stands for every smaller normal r and the subnormals 2^22 2^-149 <= r: there
  sin(pi r) is pi r to within (pi r)^3/6, and rounding commutes with powers of two.
* `D j`, j = 0..21: sin(pi r), r = m 2^-149, 2^j <= m < 2^(j+1), where sin(pi r) is subnormal:
  the lanes sin(pi m 2^-(26+j)), against the points of the grid (`pt = true`), which the
  midpoints of the subnormal grid scale to.
* `C k`, k = 3..14: cos(pi a), a = (2^24 - 1 - J) 2^-(k+23) in [2^-k, 2^(1-k)), as
  sin(pi/2 - pi a). Below 2^-14, cos(pi a) rounds to 1.

A region starts from enclosures of sin and cos at phi0 (`trigPiOK`, `pi` from `Mathri.Real.piLo`
and `piHi`). Its margin K 2^-60 bounds b/|f| over the region. A lane the rows flag is checked
alone, or it is the lane of a listed hard case.

Usage: python tools/gen_pif_cert.py [--index | REGION...]
"""
import json
import os
import re
import struct
import sys
from decimal import Decimal, getcontext
from math import factorial

from lanehyp import Rows, sep
from lanerot import rgeo, rows, step
from lanescale import P, cl, fl, grid, lst
from leanmod import as_module

# The lemmas these modules use only themselves (see `as_module`).
PRIVATE = r'check_\d+'

getcontext().prec = 100
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
DIR = os.path.join(ROOT, "Mathri", "Pi", "F32", "CR")
OUT = os.path.join(DIR, "Cert")
MG = 60
PART = 32
TK = 48
PILO = 5420618905004357163313551884557751754721900482898837774377646313875002
PIHI = 5420618905004357163313551884557751754721900482898837774377646313875005
KREP = 3400             # the margin of S 26, standing for every smaller input


def trig_terms(T, n):
    """`tpartT`, the remainder and `tdenT`: the Taylor sums of `e^(i·n·2^-T)`."""
    parts = [0, 0, 0, 0]
    fK = factorial(TK)
    for m in range(TK):
        parts[m % 4] += n ** m * (1 << (T * (TK - m))) * (fK // factorial(m))
    return parts, 2 * n ** TK, fK << (T * TK)


def trig_pi(s, n, kp=0, kn=0):
    """Enclosures `(clo, chi, slo, shi)` of `2^P·cos(π·n·2^-s)·2^kn/2^kp` and of `sin`, as `trigPiOK`
    checks them."""
    T = s + 230
    (h0, h1, h2, h3), Rh, D = trig_terms(T, n * PIHI)
    (l0, l1, l2, l3), Rl, _ = trig_terms(T, n * PILO)
    num = 1 << (P + kn)
    den = D << kp
    clo = (num * (h0 - h2 - Rh)) // den
    chi = -((-num * (l0 - l2 + Rl)) // den)
    slo = (num * (l1 - l3 - Rl)) // den
    shi = -((-num * (h1 - h3 + Rh)) // den)
    assert clo >= 0 and slo >= 0, ("enclosure sign", s, n)
    q = (clo, chi, slo, shi)
    assert trig_pi_ok(s, n, kp, kn, *q)
    return q


def trig_pi_ok(s, n, kp, kn, clo, chi, slo, shi):
    T = s + 230
    nl, nh = n * PILO, n * PIHI
    (h0, h1, h2, h3), Rh, D = trig_terms(T, nh)
    (l0, l1, l2, l3), Rl, _ = trig_terms(T, nl)
    num = 1 << (P + kn)
    den = D << kp
    return (2 * nh <= (1 << s) * PILO and clo * den + num * (h2 + Rh) <= num * h0
            and num * (l0 + Rl) <= chi * den + num * l2
            and slo * den + num * (l3 + Rl) <= num * l1 and num * (h1 + Rh) <= shi * den + num * h3)


PI = Decimal(PILO + PIHI) / 2 / Decimal(2) ** 230


def dsin(t):
    s, term, k = Decimal(0), t, 1
    while abs(term) > Decimal(10) ** -95 * max(abs(t), Decimal(10) ** -60):
        s += term
        term = -term * t * t / ((2 * k) * (2 * k + 1))
        k += 1
    return s


def dcos(t):
    s, term, k = Decimal(0), Decimal(1), 1
    while abs(term) > Decimal(10) ** -95:
        s += term
        term = -term * t * t / ((2 * k - 1) * (2 * k))
        k += 1
    return s


def regions():
    return [("S", k) for k in range(2, 27)] + [("D", j) for j in range(22)] + [("C", k) for k in range(3, 15)]


def rname(key):
    return f"Pi{key[0]}{key[1]}"


def word_val(w):
    e, m = w >> 23 & 255, w & 0x7fffff
    return (m, 149) if e == 0 else ((1 << 23) + m, 150 - e)   # value n·2^-s


def hard_list(name):
    src = open(os.path.join(DIR, "TMD.lean"), encoding="utf-8").read()
    body = re.search(rf"^-- BEGIN {name}$(.*?)^-- END {name}$", src, re.M | re.S).group(1)
    return [(int(a, 16), int(b, 16)) for a, b in re.findall(r"\((0x[0-9a-f]+), (0x[0-9a-f]+)\)", body)]


def sin_hard_r():
    """The hard `r < 1/2` of `sin(πr)`, as `(n, s)`, `r = n·2^-s`."""
    return [word_val(w) for w, _ in hard_list("sinpifHard") if w < 0x3f000000]


def cos_hard_a():
    """The hard `a < 2^-2` of `cos(πa)`."""
    return [word_val(w) for w, _ in hard_list("cospifHard") if w < 0x3e800000]


def region(key):
    kind, k = key
    if kind == "S":
        s, n0, ln, nb, cnt = k + 23, 1 << 23, 16, 128, 1 << 23
        v0 = dsin(PI * Decimal(n0) / Decimal(2) ** s)
        K = KREP if k == 26 else 1601
    elif kind == "D":
        s, n0, cnt = 26 + k, 1 << k, 1 << k
        ln = min(k, 16)
        nb = cnt >> ln
        v0 = dsin(PI * Decimal(n0) / Decimal(2) ** s)
        K = KREP + -(-(1 << (19 + 30)) // (3 << (k + 30)))
    else:
        s, n0, ln, nb, cnt = k + 23, (1 << 24) - 1, 16, 128, 1 << 23
        v0 = dcos(PI * Decimal(n0) / Decimal(2) ** s)
        K = 1601
    t = int(v0.ln() / Decimal(2).ln()) - 2
    while Decimal(2) ** (t + 1) <= v0:
        t += 1
    E0 = 150 + t
    kp, kn = max(E0 - 150, 0), max(150 - E0, 0)
    q0 = trig_pi(s, n0, kp, kn)
    st0 = (q0[2], q0[3], q0[0], q0[1], E0) if kind != "C" else (q0[0], q0[1], q0[2], q0[3], E0)
    cs = [trig_pi(s, 1 << i) for i in range(ln)]
    R = trig_pi(s, 1 << ln)
    q = max(st0[1], st0[3]).bit_length() - P + 1
    Q = P + max(q, 14)
    W = max(P + Q + 4, 2 * P + 18)
    assert K < 1 << (P + 2)
    if kind == "C":
        hard = [((1 << 24) - 1 - (n << (s - ss))) for n, ss in cos_hard_a() if ss <= s
                and (1 << 23) << (s - ss) <= (n << (s - ss)) < (1 << 24) << (s - ss) and (s - ss) == 0]
    else:
        hard = []
        for n, ss in sin_hard_r():
            if ss >= s and (n % (1 << (ss - s))) == 0:
                m = n >> (ss - s)
                if n0 <= m < n0 + cnt:
                    hard.append(m - n0)
    return dict(kind=kind, k=k, s=s, n0=n0, len=ln, nb=nb, cnt=cnt, cs=cs, R=R, st0=st0, kp=kp, kn=kn,
                K=K, Q=Q, W=W, hard=sorted(hard), pt=kind == "D")


def simulate(d):
    rw = Rows(d["W"])
    rw.on = rw.ones(1 << d["len"])
    K, Q = d["K"], d["Q"]
    cL, cH, sL, sH = rows(rw, d["cs"])
    st = d["st0"]
    bad = []
    for b in range(d["nb"]):
        aLo, aHi, bLo, bHi, E = st
        assert max(aLo, aHi, bLo, bHi) < 1 << Q, ("scalars", b)
        lo = rw.rfl(cL, aLo) + rw.rfl(sL, bLo)
        hi = rw.rcl(cH, aHi) + rw.rcl(sH, bHi)
        mg = rw.rcl(hi, K, MG)
        assert rw.small(lo, P + 2) and rw.small(hi, P + 2), ("lanes", b)
        assert rw.all_ge(lo, P - 1), ("low lanes", b)
        dds = [1] + ([] if rw.all_ge(lo, P) else [0]) + ([] if rw.small(hi, P + 1) else [2])
        for dd in dds:
            s = grid(E, dd)
            assert rw.small(mg, s - 1), ("margin", b)
            bad += [(b, l) for l in rw.lanes(rw.flags(s, lo, hi, mg, d["pt"]))]
        st = step(st, d["R"])
    return sorted(set(bad))


def lane(d, i):
    st = d["st0"]
    for _ in range(i >> d["len"]):
        st = step(st, d["R"])
    Clo, Chi, Slo, Shi = rgeo(d["cs"], i & ((1 << d["len"]) - 1))
    return fl(Clo, st[0]) + fl(Slo, st[2]), cl(Chi, st[1]) + cl(Shi, st[3]), st[4]


def lane_ok(d, i, K):
    lo, hi, E = lane(d, i)
    mg = cl(hi, K, MG)
    pt = d["pt"]
    return (lo >= 1 << (P - 1) and hi < 1 << (P + 2) and (lo >= 1 << (P + 1) or sep(pt, grid(E, 1), lo, hi, mg))
            and (lo >= 1 << P or sep(pt, grid(E, 0), lo, hi, mg))
            and (hi < 1 << (P + 1) or sep(pt, grid(E, 2), lo, hi, mg)))


def f2w(f):
    return struct.unpack("<I", struct.pack("<f", f))[0]


def wval(w):
    n, e = word_val(w)
    return Decimal(n) / Decimal(2) ** e


def cell_lo(Ng, kk):
    return (2 ** 25 - 1) << (kk - 1) if Ng == 1 << 23 else (2 * Ng - 1) << kk


def cell_hi(Ng, kk):
    return (2 * Ng + 1) << kk


def make_cell(fn, w, y):
    """`Mathri.Pi.F32.CR.PCell` of the hard case `(w, y)` of `fn`, checked as `pcellOK` checks it."""
    n, s = word_val(w)
    a = Decimal(n) / Decimal(2) ** s
    if a < Decimal(1) / 2:
        mode, tn, ts = 0, n, s
    elif fn == "sin":
        mode, tn, ts = 1, (1 << s) - n, s
    else:
        mode, tn, ts = 2, 2 * n - (1 << s), s + 1
    q = trig_pi(ts, tn)
    t = Decimal(tn) / Decimal(2) ** ts
    v = dcos(PI * t) if (fn == "cos" and mode == 0) else dsin(PI * t)
    neg = mode == 2
    assert (y >> 31) == (1 if neg else 0), (hex(w), hex(y))
    Ng, kk = (1 << 23) + (y & 0x7fffff), ((y >> 23) & 255) - 103
    assert 1 <= kk <= 30
    lo, hi = (q[0], q[1]) if (fn == "cos" and mode == 0) else (q[2], q[3])
    assert cell_lo(Ng, kk) << 48 < lo and hi < cell_hi(Ng, kk) << 48, (hex(w), float(v))
    return (w, tn, ts, mode, Ng, kk, q)


HEADER = """/-
Generated by tools/gen_pif_cert.py: {what}
-/
{imports}

namespace Mathri.Pi.F32.CR.{ns}

open Mathri.LaneGeo Mathri.F32 Mathri.Pi.F32.CR

set_option maxRecDepth 100000
"""


def rq(c):
    return "⟨" + ", ".join(str(x) for x in c) + "⟩"


def emit_cells():
    out = [HEADER.format(what="the hard cases of the binary32 sinpi and cospi, checked directly, and their "
                              "reduced arguments.",
                         imports="import Mathri.Pi.F32.CR.PiCell", ns="PiCells")]
    out.append("open Mathri.TMD\n")
    out.append("/-- The hard `r < 1/2` of `sin(πr)`, as `(n, s)`, `r = n·2^-s`. -/\n"
               f"def sinHardR : List (ℕ × ℕ) := {lst(f'({n}, {e})' for n, e in sin_hard_r())}\n")
    out.append("/-- The hard `a < 1/4` of `cos(πa)`, as `(n, s)`. -/\n"
               f"def cosHardA : List (ℕ × ℕ) := {lst(f'({n}, {e})' for n, e in cos_hard_a())}\n")
    for fn, nm in (("sin", "sinpifHard"), ("cos", "cospifHard")):
        cells = [make_cell(fn, w, y) for w, y in hard_list(nm)]
        txt = [f"⟨{w}, {tn}, {ts}, {mode}, {Ng}, {kk}, {rq(q)}⟩" for w, tn, ts, mode, Ng, kk, q in cells]
        out.append(f"/-- The hard cases of `{fn}pi`. -/\ndef {fn}Cells : List PCell := {lst(txt)}\n")
        out.append(f"theorem {fn}Cells_ok : {fn}Cells.all (hardPCellOK .{fn} {nm}) = true := by\n"
                   f"  decide +kernel\n")
        out.append(f"theorem {fn}Cells_cover : {nm}.all (fun p => {fn}Cells.any (·.w == p.1)) = true := by\n"
                   f"  decide +kernel\n")
    out.append("end Mathri.Pi.F32.CR.PiCells\n")
    open(os.path.join(DIR, "PiCells.lean"), "w", encoding="utf-8", newline="\n").write(as_module("\n".join(out), private=PRIVATE))


def emit(key, d, exc):
    name = rname(key)
    kind, k = key
    E0 = d["st0"][4]
    what = {"S": f"lanes `sin(π·(2^23 + J)·2^-{d['s']})`",
            "D": f"lanes `sin(π·(2^{k} + J)·2^-{d['s']})`, against the points of the grid",
            "C": f"lanes `cos(π·(2^24 - 1 - J)·2^-{d['s']})`"}[kind]
    out = [HEADER.format(what=what + f", as rotations by `π·2^-{d['s']}`.", ns=f"Cert.{name}",
                         imports="import Mathri.Pi.F32.CR.PiEnc")]
    out.append(f"/-- The lanes' parameters. -/\ndef cfg : HCfg := ⟨{d['W']}, {P}, {d['Q']}, {d['K']}, {MG}, true, "
               f"{'true' if d['pt'] else 'false'}⟩\n")
    out.append(f"/-- `cos` and `sin` at `2^i·d`. -/\ndef cs : List RQ := {lst(rq(c) for c in d['cs'])}\n")
    out.append(f"/-- `cos` and `sin` at `2^{d['len']}·d`. -/\ndef c : RQ := {rq(d['R'])}\n")
    aLo, aHi, bLo, bHi, _ = d["st0"]
    out.append(f"def st0 : HSt := ⟨{aLo}, {aHi}, {bLo}, {bHi}, {E0}⟩\n")
    out.append(f"/-- The excepted lanes, as (block, lane). -/\ndef exc : List (ℕ × ℕ) := "
               f"{lst(f'({bb}, {l})' for bb, l in exc)}\n")
    parts = [(b0, min(PART, d["nb"] - b0)) for b0 in range(0, d["nb"], PART)]
    out.append(f"""/-- The region of this module. -/
def region : RegionR where
  C := cfg
  cs := cs
  st0 := st0
  c := c
  exc := exc
  Kx := {d['K']}
  Mx := {MG}
  hard := {lst(d['hard'])}
  nb := {d['nb']}
  parts := {lst(f'({a}, {bb})' for a, bb in parts)}
""")
    out.append(f"theorem cs_ok : trigPiListOK {P} {d['s']} 1 cs = true := by\n  decide +kernel\n")
    out.append(f"theorem c_ok : trigPiQ {P} {d['s']} {1 << d['len']} c = true := by\n  decide +kernel\n")
    sw = "false" if kind == "C" else "true"
    out.append(f"theorem st0_ok : trigPiSt {sw} {P} {d['s']} {d['n0']} {d['kp']} {d['kn']} st0.aLo st0.aHi "
               f"st0.bLo st0.bHi = true := by\n  decide +kernel\n")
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
    out.append(f"end Mathri.Pi.F32.CR.Cert.{name}\n")
    open(os.path.join(OUT, name + ".lean"), "w", encoding="utf-8", newline="\n").write(as_module("\n".join(out), private=PRIVATE))


def index(data):
    keys = list(data)
    out = ["/-\nGenerated by tools/gen_pif_cert.py: every region of the binary32 sinpi and cospi certificates.\n-/"]
    out += [f"import Mathri.Pi.F32.CR.Cert.{rname(key)}" for key in keys]
    out.append("import Mathri.Pi.F32.CR.PiCells")
    out.append("""
namespace Mathri.Pi.F32.CR.PiCert

open Mathri.LaneGeo Mathri.F32 Mathri.Pi.F32.CR

set_option maxRecDepth 100000
""")
    for kind, doc in (("S", "`sin(πr)`, `r ∈ [2^-k, 2^(1-k))`"), ("D", "`sin(πr)`, `r = m·2^-149`, "
                      "`2^j ≤ m < 2^(j+1)`"), ("C", "`cos(πa)`, `a ∈ [2^-k, 2^(1-k))`")):
        ks = [key for key in keys if key[0] == kind]
        first = ks[0]
        for nm, typ, f in (("", "RegionR", lambda key: f"Cert.{rname(key)}.region"),
                           ("Kp", "ℕ", lambda key: str(data[key]["kp"])),
                           ("Kn", "ℕ", lambda key: str(data[key]["kn"]))):
            out.append(f"/-- The {'region' if not nm else nm} of {doc}. -/\ndef pi{kind}{nm} : ℕ → {typ}")
            out += [f"  | {key[1]} => {f(key)}" for key in ks] + [f"  | _ => {f(first)}\n"]

    def base(key):
        n = f"Cert.{rname(key)}"
        return f"⟨{n}.ok, by decide, rfl, rfl, rfl, rfl, rfl, {n}.cs_ok, {n}.c_ok, {n}.st0_ok, rfl⟩"
    out.append("""/-- The regions of `sin(πr)`, `2^-26 ≤ r < 1/2`, and the margin of `S 26`, which stands for every
smaller `r` with a normal `sin(πr)`. -/
theorem S_ok : ∀ k, 2 ≤ k → k ≤ 26 →
    PiOK (piS k) false true (k + 23) (2 ^ 23) (piSKp k) (piSKn k) ∧ (piS k).nb = 128 ∧
      (piS k).cs.length = 16 ∧ (if k = 26 then 3400 else 1601) ≤ (piS k).C.K ∧
      (piS k).hard.all (fun J => memR PiCells.sinHardR (2 ^ 23 + J) (k + 23)) = true""")
    for key in keys:
        if key[0] == "S":
            out.append(f"  | {key[1]}, _, _ => ⟨{base(key)}, rfl, rfl, by decide, by decide +kernel⟩")
    out.append("  | 0, h, _ => absurd h (by omega)\n  | 1, h, _ => absurd h (by omega)\n"
               "  | k + 27, _, h => absurd h (by omega)\n")
    out.append("""/-- `S 26` has no hard lanes. -/
theorem S26_hard : (piS 26).hard = [] := rfl
""")
    out.append("""/-- The regions of the subnormal `sin(πr)`, `r = m·2^-149`, `2^j ≤ m < 2^(j+1)`: the lanes
`sin(π·m·2^-(26+j))`, against the points of the grid. -/
theorem D_ok : ∀ j, j ≤ 21 →
    PiOK (piD j) true true (26 + j) (2 ^ j) (piDKp j) (piDKn j) ∧
      (piD j).nb * 2 ^ (piD j).cs.length = 2 ^ j ∧
      3 * 2 ^ j * 3400 + 2 ^ 19 ≤ 3 * 2 ^ j * (piD j).C.K ∧ (piD j).hard = []""")
    for key in keys:
        if key[0] == "D":
            out.append(f"  | {key[1]}, _ => ⟨{base(key)}, by decide, by decide, rfl⟩")
    out.append("  | j + 22, h => absurd h (by omega)\n")
    out.append("""/-- The regions of `cos(πa)`, `2^-14 ≤ a < 1/4`, lanes `a = (2^24 - 1 - J)·2^-(k+23)`. -/
theorem C_ok : ∀ k, 3 ≤ k → k ≤ 14 →
    PiOK (piC k) false false (k + 23) (2 ^ 24 - 1) (piCKp k) (piCKn k) ∧ (piC k).nb = 128 ∧
      (piC k).cs.length = 16 ∧ 1601 ≤ (piC k).C.K ∧
      (piC k).hard.all (fun J => memR PiCells.cosHardA (2 ^ 24 - 1 - J) (k + 23)) = true""")
    for key in keys:
        if key[0] == "C":
            out.append(f"  | {key[1]}, _, _ => ⟨{base(key)}, rfl, rfl, by decide, by decide +kernel⟩")
    out.append("  | 0, h, _ => absurd h (by omega)\n  | 1, h, _ => absurd h (by omega)\n"
               "  | 2, h, _ => absurd h (by omega)\n  | k + 15, _, h => absurd h (by omega)\n")
    out.append("end Mathri.Pi.F32.CR.PiCert\n")
    open(os.path.join(DIR, "PiCert.lean"), "w", encoding="utf-8", newline="\n").write(as_module("\n".join(out), private=PRIVATE))


CACHE = os.path.join(ROOT, ".lake", "gen_pif_sim.json")


def save(cache):
    """Write the cache; Dropbox may hold the file for a moment after the last write."""
    import time
    for _ in range(20):
        try:
            with open(CACHE + ".tmp", "w") as f:
                json.dump(cache, f)
            os.replace(CACHE + ".tmp", CACHE)
            return
        except OSError:
            time.sleep(0.5)
    raise OSError("cannot write " + CACHE)


def main():
    only = sys.argv[1:]
    index_only = only == ["--index"]
    os.makedirs(OUT, exist_ok=True)
    cache = json.load(open(CACHE)) if os.path.exists(CACHE) else {}
    data, results = {}, {}
    for key in regions():
        name = rname(key)
        if only and not index_only and name not in only:
            continue
        d = region(key)
        data[key] = d
        if index_only:
            continue
        ck = f"{name}:{d['K']}:{d['nb']}:{d['st0']}"
        exc = [tuple(x) for x in cache[ck]] if ck in cache else simulate(d)
        cache[ck] = exc
        save(cache)
        bad = []
        for bb, l in exc:
            i = (bb << d["len"]) + l
            if i in d["hard"] or lane_ok(d, i, d["K"]):
                continue
            bad.append(i)
        results[key] = (d, exc)
        print(f"{name}: {d['nb']} blocks of 2^{d['len']}, K = {d['K']}, {len(exc)} excepted, "
              f"hard {d['hard']}, failing {bad}", file=sys.stderr, flush=True)
        assert not bad, ("lanes fail", name, bad)
    if index_only:
        index(data)
        return
    emit_cells()
    if only:
        return
    for key, (d, exc) in results.items():
        emit(key, d, exc)
    index(data)


if __name__ == "__main__":
    main()
