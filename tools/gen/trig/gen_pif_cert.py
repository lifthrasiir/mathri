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

Usage: python tools/gen/trig/gen_pif_cert.py [--index | REGION...]
"""
import json
import os
import re
import struct
import sys
from decimal import Decimal, getcontext
from math import factorial

import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
from lanehyp import Rows, sep
from lanerot import rgeo, rows, step
from lanescale import P, cl, fl, grid, lst
from leanmod import as_module

# The lemmas these modules use only themselves (see `as_module`).
PRIVATE = r'check_\d+'

getcontext().prec = 100
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../..")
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
Generated by tools/gen/trig/gen_pif_cert.py: {what}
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
    out = ["/-\nGenerated by tools/gen/trig/gen_pif_cert.py: every region of the binary32 sinpi and cospi certificates.\n-/"]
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





# ---- the cell certificates (`cell`) ----
#
# With the argument `cell`, the regions are checked against every point of the 25-bit grid
# (`Mathri.F32.g25`) with the margin 2^-49 of `Mathri.TMD.sinpif_cell` and `cospif_cell`, into
# Mathri/Pi/F32/CR/CellPoly/CertPi:
#
# * `S k`, `C k`: the rotations above (`Mathri.LaneGeo.checkRCell`), K = 2048 = 2^11 at M = 60.
# * `L`: x = pi (2^23 + J) 2^-49, the lanes of the identity (`Mathri.LaneGeo.checkCellTn`), with
#   the margin KL_SIN 2^-60, which also covers |sin(pi r) - pi r| <= (pi r)^3/6 for r < 2^-26. It
#   stands for every normal r < 2^-26: the cells of g25 scale with powers of two.
# * `D j`, j = 0..22: x = pi m 2^-(26+j), 2^j <= m < 2^(j+1), the identity divided by 2^(123-j),
#   that is pi m 2^-149 itself, checked against the binade of E = j + 2: the subnormal grid 2^-150.
#
# A flagged lane must be the reduced argument of a listed input (`Mathri.TMD.sinpifCellNear`,
# `cospifCellNear`); the listed inputs are checked alone, in their cells (`NCell`).

KC = 2048                  # 2^-49 at M = 60
KL_SIN = 2048 + 422        # 2^-49 + (pi 2^-26)^2/6
KD_SIN = 2049              # 2^-49, and sin(pi r) against pi r for r < 2^-127
PART_TN = 16
CELL_OUT = os.path.join(DIR, "CellPoly", "CertPi")
CELL_CACHE = os.path.join(ROOT, ".lake", "gen_pif_cert_cell")
CELL_TMD = os.path.join(DIR, "CellPoly", "TMD.lean")


def near_list(name):
    """The listed inputs `(w, n)` of `Mathri.TMD.<name>`."""
    src = open(CELL_TMD, encoding="utf-8").read()
    body = re.search(rf"^-- BEGIN {name}$(.*?)^-- END {name}$", src, re.M | re.S).group(1)
    return [(int(a, 16), int(b)) for a, b in re.findall(r"\((0x[0-9a-f]+), ([0-9]+)\)", body)]


def sin_near_r():
    """The listed `r < 1/2` of `sin(pi r)`, as `(n, s)`."""
    return [word_val(w) for w, _ in near_list("sinpifCellNear") if w < 0x3f000000]


def cos_near_a():
    """The listed `a < 1/4` of `cos(pi a)`, as `(n, s)`."""
    return [word_val(w) for w, _ in near_list("cospifCellNear") if w < 0x3e800000]


def cell_rot_regions():
    return [("S", k) for k in range(2, 27)] + [("C", k) for k in range(3, 15)]


def cell_lin_regions():
    return [("L", 0)] + [("D", j) for j in range(23)]


def cname(key):
    return key[0] + ("" if key[0] == "L" else str(key[1]))


def region_cell(key):
    """`region` with the margin 2^-49 and the reduced arguments of the listed inputs."""
    d = region(key)
    d["K"] = KC
    kind, k = key
    s, n0, cnt = d["s"], d["n0"], d["cnt"]
    hard = []
    if kind == "C":
        for n, ss in cos_near_a():
            if ss == s and (1 << 23) <= n < (1 << 24):
                hard.append(n0 - n)
    else:
        for n, ss in sin_near_r():
            if ss >= s and n % (1 << (ss - s)) == 0:
                m = n >> (ss - s)
                if n0 <= m < n0 + cnt:
                    hard.append(m - n0)
    d["hard"] = sorted(hard)
    return d


def simulate_cell(d):
    """`checkRCell` over every block: the flagged lanes (block, lane)."""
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
        dds = (([] if rw.all_ge(lo, P + 1) else [1]) + ([] if rw.all_ge(lo, P) else [0])
               + ([] if rw.small(hi, P + 1) else [2]))
        for dd in dds:
            s = grid(E, dd) - 1
            assert rw.small(mg, s - 1), ("margin", b)
            bad += [(b, l) for l in rw.lanes(rw.flags(s, lo, hi, mg, True))]
        st = step(st, d["R"])
    return sorted(set(bad))


def tn_cell_sim(C, g, t0, nb):
    """`checkCellTn` over every block of a region of `tan` or the identity: the flagged lanes, the
    enclosure at each block, and the end (as `Mathri.LaneGeo.blockCellT` checks them)."""
    from laneatan import a_rows, step as astep
    from lanetan import tn_ok, view_at
    from lanetanh import Rows as TRows, block, flags as tflags
    rw = TRows(C.W)
    rows_ = a_rows(C.W, C.P, g.L, g.Dn)
    m = 1 << g.L
    t = t0
    bad, ts = [], []
    for b in range(nb):
        ts.append(t)
        assert tn_ok(C, g, t), ("tnOK", b)
        v = view_at(C, g, t)
        lo, hi, ok = block(C, rw, m, rows_, rows_, v)
        assert ok, ("view", b)
        assert rw.small(m, lo, P + 2) and rw.small(m, hi, P + 2), ("lanes", b)
        assert rw.all_ge(m, lo, P - 1), ("low lanes", b)
        mg = rw.rcl(C.M, m, hi, C.K)
        dds = (([] if rw.all_ge(m, lo, P + 1) else [1]) + ([] if rw.all_ge(m, lo, P) else [0])
               + ([] if rw.small(m, hi, P + 1) else [2]))
        for dd in dds:
            s = grid(C.E, dd) - 1
            assert rw.small(m, mg, s - 1), ("margin", b)
            bad += [(b, l) for l in rw.nz(tflags(C, rw, m, s, lo, hi, mg))]
        t = astep(C.D, v)
    return sorted(set(bad)), ts, t


def lin_params(key, kl=KL_SIN, kd=KD_SIN):
    """(C, g, s, n0, cnt) of a region of the identity: `L` or `D j`."""
    from lanetan import G as TnG
    from lanetanh import Cfg
    Pq = P + 16
    Wq = P + 1 + Pq + 9
    kind, j = key
    if kind == "L":
        s, n0, cnt, E, e0, L, K = 49, 1 << 23, 1 << 23, 125, 0, 16, kl
    else:
        s, n0, cnt, E, e0, L, K = 26 + j, 1 << j, 1 << j, j + 2, 123 - j, min(j, 16), kd
    C = Cfg(Wq, P, Pq, K, MG, 2, E, True)
    g = TnG(L, 1, PILO, PIHI, s + 230 - L, e0, True)
    return C, g, s, n0, cnt


def lin_start(C, g, s, n0):
    from laneatan import cdiv
    S = C.P + 150 - C.E - g.e0
    return ((n0 * PILO) << S) >> (s + 230), cdiv((n0 * PIHI) << S, 1 << (s + 230))


def _cache(path, key, run):
    if os.path.exists(path):
        try:
            d = json.load(open(path))
            if d.get("key") == key:
                return d
        except ValueError:
            pass
    d = run()
    d["key"] = key
    with open(path + ".tmp", "w") as f:
        json.dump(d, f)
    os.replace(path + ".tmp", path)
    return d


def cell_job(key):
    """Simulate one region of the cell certificates (cached)."""
    import time
    os.makedirs(CELL_CACHE, exist_ok=True)
    path = os.path.join(CELL_CACHE, cname(key) + ".json")
    tm = time.time()
    if key[0] in "SC":
        d = region_cell(key)
        ck = f"{d['K']}:{d['nb']}:{d['st0']}"
        res = _cache(path, ck, lambda: dict(bad=simulate_cell(d)))
    else:
        C, g, s, n0, cnt = lin_params(key)
        t0 = lin_start(C, g, s, n0)
        ck = f"{C.K}:{C.E}:{g.e0}:{g.L}:{t0}"

        def run():
            bad, ts, tEnd = tn_cell_sim(C, g, t0, cnt >> g.L)
            return dict(bad=bad, ts=ts, tEnd=tEnd)
        res = _cache(path, ck, run)
    return key, res, time.time() - tm


CELL_HEADER = """/-
Generated by tools/gen/trig/gen_pif_cert.py cell: {what}
-/
import {imp}

namespace Mathri.Pi.F32.CR.CellPoly.CertPi.{ns}

open Mathri.LaneGeo

set_option maxRecDepth 100000
"""


def emit_rot_cell(key, d, exc):
    name = cname(key)
    kind, k = key
    what = {"S": f"lanes `sin(π·(2^23 + J)·2^-{d['s']})`",
            "C": f"lanes `cos(π·(2^24 - 1 - J)·2^-{d['s']})`"}[kind]
    out = [CELL_HEADER.format(what=what + f", as rotations by `π·2^-{d['s']}`, against the 25-bit grid.",
                              ns=name, imp="Mathri.Pi.F32.CR.CellPoly.CertLaneRot\nimport Mathri.Pi.F32.CR.PiEnc")]
    out.append(f"/-- The lanes' parameters. -/\ndef cfg : HCfg := ⟨{d['W']}, {P}, {d['Q']}, {d['K']}, {MG}, true, "
               f"true⟩\n")
    out.append(f"/-- `cos` and `sin` at `2^i·d`. -/\ndef cs : List RQ := {lst(rq(c) for c in d['cs'])}\n")
    out.append(f"/-- `cos` and `sin` at `2^{d['len']}·d`. -/\ndef c : RQ := {rq(d['R'])}\n")
    aLo, aHi, bLo, bHi, E0 = d["st0"]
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
        out.append(f"theorem check_{i} : checkRCell cfg cs st0 c exc {b0} {nb} = true := by\n  decide +kernel\n")
    arms = " | ".join("rfl" for _ in parts)
    cases = "\n".join(f"    · exact check_{i}" for i in range(len(parts)))
    out.append(f"""theorem ok : region.CellOK where
  cover := by decide +kernel
  parts := by
    intro p hp
    simp only [region, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with {arms}
{cases}
  exc := by decide +kernel
""")
    out.append(f"end Mathri.Pi.F32.CR.CellPoly.CertPi.{name}\n")
    os.makedirs(CELL_OUT, exist_ok=True)
    open(os.path.join(CELL_OUT, name + ".lean"), "w", encoding="utf-8", newline="\n").write(
        as_module("\n".join(out), private=PRIVATE))


def tn_cell_body(ns, C, g, nb, res, hard, part=PART_TN):
    """The declarations of one region of `tan` or the identity checked against the 25-bit grid."""
    out = [f"namespace {ns}\n"]
    out.append(f"/-- The lanes' parameters. -/\ndef cfg : TCfg := {C.lean()}\n")
    out.append(f"/-- The geometry of the region. -/\ndef geo : TnCfg := {g.lean()}\n")
    ts = [tuple(t) for t in res["ts"]]
    parts = [(b0, min(part, nb - b0), ts[b0]) for b0 in range(0, nb, part)]
    exc = [tuple(x) for x in res["bad"]]
    out.append(f"/-- The excepted lanes, as (block, lane). -/\ndef exc : List (ℕ × ℕ) := "
               f"{lst(f'({b}, {l})' for b, l in exc)}\n")
    tEnd = res["tEnd"]
    out.append(f"""/-- The region. -/
def region : RegionTn where
  C := cfg
  G := geo
  parts := {lst(f'({a}, {n}, ({t[0]}, {t[1]}))' for a, n, t in parts)}
  tEnd := ({tEnd[0]}, {tEnd[1]})
  exc := exc
  Kx := {C.K}
  Mx := {C.M}
  hard := {lst(hard)}
  nb := {nb}
""")
    for i in range(len(parts)):
        out.append(f"theorem check_{i} : checkCellTn cfg geo exc (region.parts.getD {i} (0, 0, (0, 0))).1\n"
                   f"    (region.parts.getD {i} (0, 0, (0, 0))).2.1 (region.parts.getD {i} (0, 0, (0, 0))).2.2\n"
                   f"    (region.target {i}) = true := by\n  decide +kernel\n")
    if len(parts) == 1:
        pc = "    intro i hi\n    obtain rfl : i = 0 := by change i < 1 at hi; omega\n    exact check_0"
    else:
        cases = "\n".join(f"    · exact check_{i}" for i in range(len(parts)))
        pc = f"    intro i hi\n    change i < {len(parts)} at hi\n    interval_cases i\n{cases}"
    out.append(f"""theorem ok : region.CellOK where
  cover := by decide +kernel
  parts := by
{pc}
  exc := by decide +kernel
""")
    out.append(f"end {ns}\n")
    return "\n".join(out)


def emit_lin_cell(key, res):
    name = cname(key)
    C, g, s, n0, cnt = lin_params(key)
    nb = cnt >> g.L
    what = (f"the lanes of `x = π·({n0} + J)·2^-{s}`, `2^96·x/2^{g.e0}·2^({150 - C.E})`, in blocks of "
            f"`2^{g.L}`, against the 25-bit grid.")
    head = (f"/-\nGenerated by tools/gen/trig/gen_pif_cert.py cell: {what}\n-/\n"
            "import Mathri.Pi.F32.CR.CellPoly.CertLaneTn\n\nopen Mathri.LaneGeo\n\nset_option maxRecDepth 100000\n")
    body = tn_cell_body(f"Mathri.Pi.F32.CR.CellPoly.CertPi.{name}", C, g, nb, res, [])
    os.makedirs(CELL_OUT, exist_ok=True)
    open(os.path.join(CELL_OUT, name + ".lean"), "w", encoding="utf-8", newline="\n").write(
        as_module(head + "\n" + body, private=PRIVATE))


def main_cell(args):
    from multiprocessing import Pool
    keys = cell_rot_regions() + cell_lin_regions()
    if args:
        keys = [k for k in keys if cname(k) in args]
    jobs = int(os.environ.get("NJOBS", "6"))
    res = {}
    with Pool(jobs) as pool:
        for key, r, secs in pool.imap_unordered(cell_job, keys):
            res[key] = r
            print(f"{cname(key)}: {len(r['bad'])} flagged, {secs:.0f}s", file=sys.stderr, flush=True)
    if os.environ.get("SIM_ONLY"):
        return
    ok = True
    for key in keys:
        r = res[key]
        if key[0] in "SC":
            d = region_cell(key)
            flagged = sorted({(b << d["len"]) + l for b, l in r["bad"]})
            extra = [J for J in flagged if J not in d["hard"]]
            if extra:
                ok = False
                print(f"{cname(key)}: unlisted flagged lanes {extra}", file=sys.stderr)
            emit_rot_cell(key, d, [tuple(x) for x in r["bad"]])
        else:
            if r["bad"]:
                ok = False
                print(f"{cname(key)}: flagged lanes {r['bad']}", file=sys.stderr)
            emit_lin_cell(key, r)
    assert ok, "flagged lanes outside the listed inputs"
    emit_cell_index({k: region_cell(k) for k in cell_rot_regions()})


def g25_frac(n):
    """`Mathri.F32.g25 n`, exactly."""
    from fractions import Fraction
    if n < 1 << 24:
        return Fraction(n, 1 << 150)
    e = n // (1 << 24) - 151
    m = (1 << 24) + n % (1 << 24)
    return Fraction(m) * (Fraction(2) ** e)


def ncell(fn, w, c):
    """The `NCell` of the listed input `w` with the cell `c`: `x = k ± t`, `t = n·2^-s ≤ 1/2`, and the
    enclosures of `2^(96+kn)·cos(πt)`, `2^(96+kn)·sin(πt)`; checked here as `ncellOK` checks it."""
    from fractions import Fraction
    n, s = word_val(w)
    k = (n + (1 << (s - 1))) >> s
    d = n - (k << s)
    neg, tn = d < 0, abs(d)
    assert 0 < tn and 2 * tn < 1 << s, ("t", hex(w))
    kn = max(0, s - tn.bit_length() + 2)
    q = trig_pi(s, tn, 0, kn)
    lo, hi = g25_frac(c), g25_frac(c + 1)
    if fn == 0:
        ok = lo * 2 ** (96 + kn) < q[2] and q[3] < hi * 2 ** (96 + kn)
    elif fn == 1:
        ok = lo * 2 ** (96 + kn) < q[0] and q[1] < hi * 2 ** (96 + kn)
    else:
        ok = q[0] > 0 and lo * q[1] < q[2] and q[3] < hi * q[0]
    assert ok, ("cell", fn, hex(w), c)
    return f"⟨0x{w:08x}, {k}, {'true' if neg else 'false'}, {tn}, {s}, {kn}, {c}, {rq(q)}⟩"


def listed_word(near, w, v):
    """`listedAt`: `w` is listed and is the binary32 `v` (a Fraction)."""
    from fractions import Fraction
    words = {a for a, _ in near}
    if w >= 1 << 31 or w not in words:
        return False
    n, s = word_val(w)
    return Fraction(n, 1 << s) == v


def check_reduced(near, L, fn):
    """`dirOK`, `modeOK`, `noHit23`, `multOK`, as the proofs use them, in Python: each list of
    reduced arguments maps back to listed inputs."""
    from fractions import Fraction

    def wordNS(p):
        return p[0] if p[0] < 1 << 23 else (150 - p[1]) * (1 << 23) + (p[0] - (1 << 23))

    def dir_ok(L):
        return all(listed_word(near, wordNS(p), Fraction(p[0], 1 << p[1])) for p in L)

    def mode_ok(L, k, C, plus):
        for p in L:
            Y = C * (1 << p[1]) + p[0] * (1 << k) if plus else C * (1 << p[1]) - p[0] * (1 << k)
            if Y < 0:
                Y = 0
            if Y % (1 << p[1]) != 0:
                continue
            M = Y >> p[1]
            if not (1 << 23) <= M < 1 << 24:
                continue
            if not listed_word(near, (150 - k) * (1 << 23) + (M - (1 << 23)), Fraction(M, 1 << k)):
                return False
        return True

    def no_hit23(L):
        return all(p[0] * (1 << 23) % (1 << p[1]) != 0 for p in L)

    def mult_ok(L):
        for p in L:
            if p[0] * (1 << 23) % (1 << p[1]) != 0:
                continue
            t = p[0] * (1 << 23) // (1 << p[1])
            r = Fraction(p[0], 1 << p[1])
            if not (p[0] * (1 << 22) % (1 << p[1]) != 0 and p[0] < 1 << p[1]
                    and listed_word(near, 127 * (1 << 23) + t, 1 + r)
                    and listed_word(near, 127 * (1 << 23) + ((1 << 23) - t), 2 - r)):
                return False
        return True
    return dict(dir=dir_ok, mode=mode_ok, hit23=no_hit23, mult=mult_ok)


NEAR_HEADER = """/-
Generated by tools/gen/trig/gen_pif_cert.py: the listed inputs of `Mathri.TMD.{name}`, each checked alone
in its cell (`Mathri.Pi.F32.CR.CellPoly.nearOK`).
-/
import Mathri.Pi.F32.CR.CellPoly.CertDefs
import Mathri.Pi.F32.CR.CellPoly.TMD

namespace Mathri.Pi.F32.CR.CellPoly.{ns}

open Mathri.LaneGeo Mathri.Pi.F32.CR.CellPoly

set_option maxRecDepth 100000
"""


def emit_near(fn, name, ns, path, chunk=64):
    """The module of the listed inputs of `name` (`fn`: 0 sin, 1 cos, 2 tan), in chunks."""
    near = near_list(name)
    cells = [ncell(fn, w, c) for w, c in near]
    out = [NEAR_HEADER.format(name=name, ns=ns)]
    chunks = [cells[i:i + chunk] for i in range(0, len(cells), chunk)]
    for i, ch in enumerate(chunks):
        body = ",\n  ".join(ch)
        out.append(f"/-- Listed inputs, part {i}. -/\ndef cells{i} : List NCell := [\n  {body}]\n")
        out.append(f"theorem cells{i}_ok : cells{i}.all (ncellOK {fn} Mathri.TMD.{name}) = true := by\n"
                   f"  decide +kernel\n")
    allc = " ++ ".join(f"cells{i}" for i in range(len(chunks)))
    out.append(f"/-- Every listed input. -/\ndef cells : List NCell := {allc}\n")
    lem = ["cells"] + (["List.all_append", "Bool.and_self"] if len(chunks) > 1 else [])
    lem += [f"cells{i}_ok" for i in range(len(chunks))]
    out.append(f"""theorem near_ok : nearOK {fn} Mathri.TMD.{name} cells = true := by
  unfold nearOK
  rw [Bool.and_eq_true]
  refine ⟨?_, by decide +kernel⟩
  simp only [{", ".join(lem)}]
""")
    out.append(f"end Mathri.Pi.F32.CR.CellPoly.{ns}\n")
    open(path, "w", encoding="utf-8", newline="\n").write(as_module("\n".join(out)))


def emit_cell_index(data):
    """`CertPi.lean`: the regions of the cell certificates by family, and what the proof takes of
    them."""
    sinR = sorted(set(sin_near_r()))
    cosA = sorted(set(cos_near_a()))
    names = [cname(k) for k in cell_rot_regions() + cell_lin_regions()]
    out = ["/-\nGenerated by tools/gen/trig/gen_pif_cert.py cell: every region of the cell certificates of "
           "`sinpif` and `cospif`.\n-/"]
    out += [f"import Mathri.Pi.F32.CR.CellPoly.CertPi.{n}" for n in names]
    out.append("import Mathri.Pi.F32.CR.CellPoly.CertDefs")
    out.append("import Mathri.Pi.F32.CR.CellPoly.TMD")
    out.append(f"""
namespace Mathri.Pi.F32.CR.CellPoly.CertPi

open Mathri.LaneGeo Mathri.F32 Mathri.Pi.F32.CR Mathri.Pi.F32.CR.CellPoly

set_option maxRecDepth 100000

/-- The listed arguments `r = n·2^-s < 1/2` of `sin(πr)`. -/
def sinNearR : List (ℕ × ℕ) := {lst(f'({n}, {s_})' for n, s_ in sinR)}

/-- The listed arguments `a = n·2^-s < 1/4` of `cos(πa)`. -/
def cosNearA : List (ℕ × ℕ) := {lst(f'({n}, {s_})' for n, s_ in cosA)}
""")
    for kind, rng, doc in (("S", range(2, 27), "`sin(πr)`, `r ∈ [2^-k, 2^(1-k))`"),
                           ("C", range(3, 15), "`cos(πa)`, `a ∈ [2^-k, 2^(1-k))`")):
        first = rng[0]
        for nm, typ, f in (("", "RegionR", lambda k: f"{kind}{k}.region"),
                           ("Kp", "ℕ", lambda k: str(data[(kind, k)]["kp"])),
                           ("Kn", "ℕ", lambda k: str(data[(kind, k)]["kn"]))):
            out.append(f"/-- The {'region' if not nm else nm} of {doc}. -/\ndef pi{kind}{nm} : ℕ → {typ}")
            out += [f"  | {k} => {f(k)}" for k in rng] + [f"  | _ => {f(first)}\n"]
    out.append("/-- The region of `x = π·(2^23 + J)·2^-49`: `sin(πr) ≈ πr`, `r < 2^-26`. -/\n"
               "def piL : RegionTn := L.region\n")
    out.append("/-- The region of `π·m·2^-149`, `2^j ≤ m < 2^(j+1)`. -/\ndef piD : ℕ → RegionTn")
    out += [f"  | {j} => D{j}.region" for j in range(23)] + ["  | _ => D0.region\n"]

    def rot(k, kind):
        return (f"⟨⟨{kind}{k}.ok, by decide, rfl, rfl, {kind}{k}.cs_ok, {kind}{k}.c_ok, {kind}{k}.st0_ok, rfl,\n"
                f"      by decide +kernel⟩, rfl, rfl, rfl⟩")
    out.append(f"""/-- The regions of `sin(πr)`, `2^-26 ≤ r < 1/2`. -/
theorem S_ok : ∀ k, 2 ≤ k → k ≤ 26 →
    RotCellOK (piS k) true (k + 23) (2 ^ 23) (piSKp k) (piSKn k)
      (fun J => memR sinNearR (2 ^ 23 + J) (k + 23)) ∧
    (piS k).nb = 128 ∧ (piS k).cs.length = 16 ∧ (piS k).C.K = {KC}""")
    out += [f"  | {k}, _, _ => {rot(k, 'S')}" for k in range(2, 27)]
    out.append("  | 0, h, _ => absurd h (by omega)\n  | 1, h, _ => absurd h (by omega)\n"
               "  | k + 27, _, h => absurd h (by omega)\n")
    out.append(f"""/-- The regions of `cos(πa)`, `2^-14 ≤ a < 1/4`, lanes `a = (2^24 - 1 - J)·2^-(k+23)`. -/
theorem C_ok : ∀ k, 3 ≤ k → k ≤ 14 →
    RotCellOK (piC k) false (k + 23) (2 ^ 24 - 1) (piCKp k) (piCKn k)
      (fun J => memR cosNearA (2 ^ 24 - 1 - J) (k + 23)) ∧
    (piC k).nb = 128 ∧ (piC k).cs.length = 16 ∧ (piC k).C.K = {KC}""")
    out += [f"  | {k}, _, _ => {rot(k, 'C')}" for k in range(3, 15)]
    out.append("  | 0, h, _ => absurd h (by omega)\n  | 1, h, _ => absurd h (by omega)\n"
               "  | 2, h, _ => absurd h (by omega)\n  | k + 15, _, h => absurd h (by omega)\n")

    def tn(nm):
        return (f"⟨⟨{nm}.ok, rfl, rfl, rfl, rfl, rfl, by decide, ⟨⟨0, 0, 0, 0⟩, by decide +kernel⟩,\n"
                f"      Or.inl (by decide +kernel), by decide +kernel⟩, rfl⟩")
    out.append(f"""/-- The region of `πr`, `r = M·2^-k`, `50 ≤ k ≤ 149`: lanes `π·M·2^-49`. -/
theorem L_ok : TnCellOK piL 49 (2 ^ 23) (2 ^ 23) 0 125 true
      (fun J => (List.range' 50 100).all (fun k => memR sinNearR (2 ^ 23 + J) k)) ∧
    piL.C.K = {KL_SIN} :=
  {tn('L')}
""")
    out.append(f"""/-- The regions of the subnormal `sin(πr)`, `r = m·2^-149`, `2^j ≤ m < 2^(j+1)`: lanes
`π·m·2^-149`. -/
theorem D_ok : ∀ j, j ≤ 22 →
    TnCellOK (piD j) (26 + j) (2 ^ j) (2 ^ j) (123 - j) (j + 2) true
      (fun J => memR sinNearR (2 ^ j + J) 149) ∧ (piD j).C.K = {KD_SIN}""")
    out += [f"  | {j}, _ => {tn(f'D{j}')}" for j in range(23)]
    out.append("  | j + 23, h => absurd h (by omega)\n")
    out.append("""/-! The reduced arguments of the listed inputs are listed (`Mathri.Pi.F32.CR.CellPoly.dirOK`,
`modeOK`), and none is a multiple of `2^-23` (`noHit23`). -/

theorem sin_dir : dirOK Mathri.TMD.sinpifCellNear sinNearR = true := by decide +kernel

theorem sin_mode : modeOK Mathri.TMD.sinpifCellNear sinNearR 24 (2 ^ 24) false = true := by
  decide +kernel

theorem cos_dir : dirOK Mathri.TMD.cospifCellNear cosNearA = true := by decide +kernel

theorem cos_mode1 : modeOK Mathri.TMD.cospifCellNear sinNearR 25 (2 ^ 24) false = true := by
  decide +kernel

theorem cos_mode2 : modeOK Mathri.TMD.cospifCellNear sinNearR 24 (2 ^ 23) true = true := by
  decide +kernel

theorem sin_hit23 : noHit23 sinNearR = true := by decide +kernel
""")
    out.append("end Mathri.Pi.F32.CR.CellPoly.CertPi\n")
    # The certificates stay private imports, and the definitions keep their bodies to this module:
    # a proof that imports the index loads only it.
    text = as_module("\n".join(out), private_imports=r"Mathri\.Pi\.F32\.CR\.CellPoly\.CertPi\..*")
    open(os.path.join(DIR, "CellPoly", "CertPi.lean"), "w", encoding="utf-8", newline="\n").write(
        text.replace("@[expose] public section", "public section"))
    # the reduced arguments and the listed inputs
    sn, cn = near_list("sinpifCellNear"), near_list("cospifCellNear")
    cs, cc = check_reduced(sn, sinR, 0), check_reduced(cn, sinR, 1)
    assert cs["dir"](sinR) and cs["mode"](sinR, 24, 1 << 24, False) and cs["hit23"](sinR), "sin reduced"
    ca = check_reduced(cn, cosA, 1)
    assert ca["dir"](cosA) and cc["mode"](sinR, 25, 1 << 24, False) and cc["mode"](sinR, 24, 1 << 23, True), \
        "cos reduced"
    emit_near(0, "sinpifCellNear", "CertNearSin", os.path.join(DIR, "CellPoly", "CertNearSin.lean"))
    emit_near(1, "cospifCellNear", "CertNearCos", os.path.join(DIR, "CellPoly", "CertNearCos.lean"))


if __name__ == "__main__":
    if sys.argv[1:2] == ["cell"]:
        main_cell(sys.argv[2:])
    else:
        main()
