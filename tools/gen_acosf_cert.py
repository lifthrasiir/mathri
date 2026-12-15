#!/usr/bin/env python3
"""Write the kernel certificates of the binary32 acos table-maker's dilemma, from the output side
(Mathri.Atan.F32.CR.AcosCert).

If F(x) - b and F(x) + b round apart (F = arccos, b = 12 2^-53 |F(x)|), a midpoint mu of the
binary32 grid lies within b of F(x), mu_J = (2^24 + 2J + 1) 2^(KB-24) in the output binade 2^KB
(k = KB + 12), and |x - cos mu| <= |F - mu| (sin mu + |F - mu|/2). The lanes are |cos mu|, as the
sine of an angle phi <= pi/2 that grows along the region, so that `Mathri.LaneGeo.checkR` runs:

* x > 0, mu < pi/2: phi = pi/2 - mu, J decreasing. For KB < 0 one region per binade, from
  J = 2^23 - 1; for KB = 0 the bands J = Jtop - J', 2^m <= J' < 2^(m+1), Jtop the last midpoint
  below pi/2 (J' = 0 is next to pi/2, where the inputs are below 2^-25: `Mathri.Atan.F32.CR`
  proves them apart).
* x < 0, mu > pi/2: phi = mu - pi/2, J increasing. For KB = 0 the bands J = Jtop + J', for KB = 1
  one region from J = 0, up to mu < 3.14135 (`TOP`); an input above -1 has F <= pi - 2^-12.

A region starts at J = Jst with the scalars A |cos mu|, A sin mu (`trigOK`, or `trigNOK` for
-cos), A = 2^kn/2^kp, and its margin K 2^-60 of the lanes bounds b (sin mu + 2^-40) over the region
(`marginOK`, from the start's enclosures: the lanes grow and sin mu shrinks along it). A lane the
rows flag is checked alone; failing that, it is near exactly one binary32 number, a listed hard
case (`nearR`, checked directly as a cell); or it is checked alone with a margin of its own
(`aloneOK`, from its own enclosure and mu); or it lies above `TOP`.

With the argument `cell`, the lanes are every point of the 25-bit grid (binary32 values and
midpoints), mu_J = (2^24 + J) 2^(KB-24), d = 2^(KB-24), with the margin 2^-49 F of
`Mathri.TMD.acosf_cell`; a lane near one binary32 number must be near an input of
`Mathri.TMD.acosfCellNear`, checked directly in its listed cell (`Mathri.Atan.F32.CR.CellPoly.ccellOK`),
or is checked directly with the margin. It writes Mathri/Atan/F32/CR/CellPoly/CertAcos/*.lean and
CertAcos.lean.

Usage: python tools/gen_acosf_cert.py [--index | cell | REGION...]
"""
import json
import math
import os
import re
import struct
import sys
from decimal import Decimal, getcontext

from lanehyp import Rows, sep
from lanerot import TK, rgeo, rows, step, trig_terms
from lanescale import P, cl, fl, grid, lst
from leanmod import as_module

# The lemmas these modules use only themselves (see `as_module`).
PRIVATE = r'check_\d+'

getcontext().prec = 80
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
DIR = os.path.join(ROOT, "Mathri", "Atan", "F32", "CR")
OUT = os.path.join(DIR, "Cert")
MG = 60
PART = 32
TOP = 4787169           # KB = 1: mu_J >= 3.14135 > pi - 2^-12 + b from J = TOP on
PI = Decimal("3.14159265358979323846264338327950288419716939937510582097494459")


def dcos(t):
    s, term, k = Decimal(0), Decimal(1), 1
    while abs(term) > Decimal(10) ** -75:
        s += term
        term = -term * t * t / ((2 * k - 1) * (2 * k))
        k += 1
    return s


def dsin(t):
    s, term, k = Decimal(0), t, 1
    while abs(term) > Decimal(10) ** -75:
        s += term
        term = -term * t * t / ((2 * k) * (2 * k + 1))
        k += 1
    return s


def dacos(x):
    t = Decimal(math.acos(float(x)))
    for _ in range(8):
        t += (dcos(t) - x) / dsin(t)
    return t


def trig_enc(n, kp=0, kn=0, neg=False):
    """Enclosures of `2^P·cos(n·2^-48)·2^kn/2^kp` (of `-cos` when `neg`) and of `sin`, as `trigOK`
    (`trigNOK`) checks them."""
    (c0, c1, c2, c3), R, D = trig_terms(TK, n)
    num = 1 << (P + kn)
    den = D << kp
    cc = c2 - c0 if neg else c0 - c2
    clo = (num * (cc - R)) // den
    chi = -((-num * (cc + R)) // den)
    slo = (num * (c1 - c3 - R)) // den
    shi = -((-num * (c1 - c3 + R)) // den)
    assert clo >= 0 and slo >= 0, ("enclosure sign", n, neg)
    return clo, chi, slo, shi


def trig_ok(n, kp, kn, clo, chi, slo, shi, neg=False):
    (c0, c1, c2, c3), R, D = trig_terms(TK, n)
    if neg:
        c0, c2 = c2, c0
    num = 1 << (P + kn)
    den = D << kp
    return (n * 2 <= (TK + 1) << 48 and clo * den + num * (c2 + R) <= num * c0
            and num * (c0 + R) <= chi * den + num * c2
            and slo * den + num * (c3 + R) <= num * c1 and num * (c1 + R) <= shi * den + num * c3)


def mun(k, J):
    """mu_J in units of 2^-48."""
    return ((1 << 24) + 2 * J + 1) << (k + 12)


def mud(k, J):
    return Decimal(mun(k, J)) / Decimal(2) ** 48


JTOP = max(J for J in range(4788180, 4788200) if mud(12, J) < PI / 2)


def margin_lhs(k, J, kp, kn, bHi):
    """`12·(2^24 + 2J + 1)·2^k·(2^48 + 1)·(bHi·2^(kp+40) + 2^(P+kn))`: b (sin mu + 2^-40) at mu_J,
    times 2^(177+P+kn-kp)... as `marginOK` and `aloneOK` state it."""
    return 12 * ((1 << 24) + 2 * J + 1) * (1 << k) * ((1 << 48) + 1) * ((bHi << (kp + 40)) + (1 << (P + kn)))


def region(neg, k, m):
    """Region (neg, k, m): lanes i, J = Jst - i (x > 0) or Jst + i (x < 0)."""
    if not neg and k < 12:
        Jst, ln, nb, cnt = (1 << 23) - 1, 16, 128, 1 << 23
    elif neg and k == 13:
        Jst, ln = 0, 16
        nb = -(-TOP // (1 << ln))
        cnt = TOP
    else:
        Jst = JTOP - (1 << m) if not neg else JTOP + (1 << m)
        hi = min(1 << (m + 1), JTOP + 1 if not neg else (1 << 23) - JTOP)
        cnt = hi - (1 << m)
        ln = min(m, 16)
        nb = -(-cnt // (1 << ln))
    Jlast = Jst - (cnt - 1) if not neg else Jst + nb * (1 << ln) - 1
    n0 = mun(k, Jst)
    v0 = -dcos(mud(k, Jst)) if neg else dcos(mud(k, Jst))
    t = math.floor(math.log2(float(v0)))
    while Decimal(2) ** t > v0:
        t -= 1
    while Decimal(2) ** (t + 1) <= v0:
        t += 1
    E0 = 150 + t
    kp, kn = max(E0 - 150, 0), max(150 - E0, 0)
    nd = 1 << (k + 13)
    c0 = trig_enc(n0, kp, kn, neg)
    assert trig_ok(n0, kp, kn, *c0, neg=neg)
    cs = [trig_enc(nd << i) for i in range(ln)]
    R = trig_enc(nd << ln)
    for i, c in enumerate(cs):
        assert trig_ok(nd << i, 0, 0, *c)
    assert trig_ok(nd << ln, 0, 0, *R)
    st0 = (c0[0], c0[1], c0[2], c0[3], E0)
    Jmax = Jst if not neg else Jlast        # the largest mu of the region
    lhs = margin_lhs(k, Jmax, kp, kn, c0[3]) << MG
    rd = c0[0] << (kp + 177)
    K = -(-lhs // rd)
    q = max(c0[1], c0[3]).bit_length() - P + 1
    Q = P + max(q, 14)
    W = max(P + Q + 4, 2 * P + 18)
    assert K < 1 << (P + 2)
    return dict(neg=neg, k=k, m=m, Jst=Jst, len=ln, nb=nb, cnt=cnt, nd=nd, n0=n0, cs=cs, R=R, st0=st0,
                kp=kp, kn=kn, K=K, Q=Q, W=W, Jmax=Jmax)


def rname(neg, k, m):
    if neg:
        return "AcosN13" if k == 13 else f"AcosNB{m}"
    return f"AcosP{k}" if k < 12 else f"AcosPB{m}"


def regions():
    out = [(False, k, 0) for k in range(12)]
    m = 0
    while (1 << m) <= JTOP:
        out.append((False, 12, m))
        m += 1
    nmax = m
    m = 0
    while (1 << m) <= (1 << 23) - 1 - JTOP:
        out.append((True, 12, m))
        m += 1
    out.append((True, 13, 0))
    return out


def lane_J(d, i):
    return d["Jst"] - i if not d["neg"] else d["Jst"] + i


def simulate(d, pt=True):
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
            bad += [(b, l) for l in rw.lanes(rw.flags(s, lo, hi, mg, pt))]
        st = step(st, d["R"])
    return sorted(set(bad))


def lane(d, i):
    st = d["st0"]
    for _ in range(i >> d["len"]):
        st = step(st, d["R"])
    Clo, Chi, Slo, Shi = rgeo(d["cs"], i & ((1 << d["len"]) - 1))
    return fl(Clo, st[0]) + fl(Slo, st[2]), cl(Chi, st[1]) + cl(Shi, st[3]), st[4]


def lane_ok(d, i, K, pt=True):
    lo, hi, E = lane(d, i)
    mg = cl(hi, K, MG)
    return (lo >= 1 << (P - 1) and hi < 1 << (P + 2) and (lo >= 1 << (P + 1) or sep(pt, grid(E, 1), lo, hi, mg))
            and (lo >= 1 << P or sep(pt, grid(E, 0), lo, hi, mg))
            and (hi < 1 << (P + 1) or sep(pt, grid(E, 2), lo, hi, mg)))


def alone_K(d, i):
    """The margin of lane i alone, from its own enclosure and mu (`aloneOK`)."""
    lo, hi, E = lane(d, i)
    J = lane_J(d, i)
    lhs = margin_lhs(d["k"], J, d["kp"], d["kn"], d["st0"][3]) << (MG + 150 + P)
    rd = (lo << (E + 177 + P + d["kn"]))
    return -(-lhs // rd)


def near_params(d, i):
    lo, hi, E = lane(d, i)
    mg = cl(hi, d["K"], MG)
    for dd in (0, 1, 2):
        if lo - mg >= 1 << (P + dd - 1) and hi + mg < 1 << (P + dd):
            s = grid(E, dd)
            n = (hi + mg) >> s
            if lo - mg > (n - 1) << s and n << s >= lo - mg:
                return dd, n, E
            return None
    return None


def word_of_point(E, dd, n):
    KB = E - 151 + dd
    if KB >= -126:
        assert 1 << 23 <= n < 1 << 24
        return (KB + 127 << 23) + n - (1 << 23)
    assert n < 1 << 23
    return n


def hard_list():
    src = open(os.path.join(DIR, "TMD.lean"), encoding="utf-8").read()
    body = re.search(r"^-- BEGIN acosfHard$(.*?)^-- END acosfHard$", src, re.M | re.S).group(1)
    return [(int(a, 16), int(b, 16)) for a, b in re.findall(r"\((0x[0-9a-f]+), (0x[0-9a-f]+)\)", body)]


def f2w(f):
    return struct.unpack("<I", struct.pack("<f", f))[0]


def wval(w):
    s = -1 if w >> 31 else 1
    e = w >> 23 & 255
    m = w & 0x7fffff
    return s * (Decimal(m) * Decimal(2) ** -149 if e == 0 else Decimal((1 << 23) + m) * Decimal(2) ** (e - 150))


def word_q(w):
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
    """`Mathri.Atan.F32.CR.CCell` of input w: `cos` (or `-cos`, past pi/2) at its result's cell ends,
    checked as `ccellOK` checks it."""
    x = wval(w)
    F = dacos(x)
    r = f2w(float(F))
    for _ in range(2):
        if abs(wval(r - 1) - F) < abs(wval(r) - F):
            r -= 1
        elif abs(wval(r + 1) - F) < abs(wval(r) - F):
            r += 1
    Ng, kk = (1 << 23) + (r & 0x7fffff), (r >> 23) - 103
    lo, hi = cell_lo(Ng, kk), cell_hi(Ng, kk)
    nlo = Decimal(lo) / Decimal(2) ** 48 > PI / 2
    nhi = Decimal(hi) / Decimal(2) ** 48 > PI / 2
    a, b = trig_enc(lo, neg=nlo), trig_enc(hi, neg=nhi)
    xn, xd = word_q(w & 0x7fffffff)
    sg = w >> 31
    ok = 1 <= kk <= 30 and hi <= 3 << 48 and trig_ok(lo, 0, 0, *a, neg=nlo) and trig_ok(hi, 0, 0, *b, neg=nhi)
    if not sg:
        ok = ok and not nlo and xn << P < a[0] * xd
        ok = ok and ((nhi and b[0] > 0) or (not nhi and b[1] * xd < xn << P))
    else:
        ok = ok and xn > 0 and (not nlo or a[1] * xd < xn << P)
        ok = ok and nhi and xn << P < b[0] * xd
    return ((w, Ng, kk, nlo, a, nhi, b) if ok else None), r


HEADER = """/-
Generated by tools/gen_acosf_cert.py: {what}
-/
{imports}

namespace Mathri.Atan.F32.CR.{ns}

open Mathri.LaneGeo Mathri.F32

set_option maxRecDepth 100000
"""


def rq(c):
    return "⟨" + ", ".join(str(x) for x in c) + "⟩"


def b(x):
    return "true" if x else "false"


def emit_cells(hc):
    out = [HEADER.format(what="the hard cases of the binary32 acos, checked directly.",
                         imports="import Mathri.Atan.F32.CR.AcosCell\nimport Mathri.Atan.F32.CR.TMD", ns="AcosCells")]
    out.append("open Mathri.Atan.F32.CR Mathri.TMD\n")
    cells = [f"⟨{w}, {Ng}, {kk}, {b(nlo)}, {rq(a)}, {b(nhi)}, {rq(bb)}⟩" for w, Ng, kk, nlo, a, nhi, bb in hc]
    out.append(f"/-- The hard cases of `acos`. -/\ndef acosHard : List CCell := {lst(cells)}\n")
    out.append("theorem acosHard_ok : acosHard.all (hardCCellOK acosfHard) = true := by\n  decide +kernel\n")
    out.append("theorem acosHard_cover : acosfHard.all (fun p => acosHard.any (·.w == p.1)) = true := by\n"
               "  decide +kernel\n")
    out.append("/-- The words checked directly (of `|x|`, with the sign `neg`). -/\n"
               "def acosListed (neg : Bool) (w : ℕ) : Bool :=\n"
               "  (acosfHard.lookup (if neg then 2 ^ 31 + w else w)).isSome\n")
    out.append("end Mathri.Atan.F32.CR.AcosCells\n")
    open(os.path.join(DIR, "AcosCells.lean"), "w", encoding="utf-8", newline="\n").write(as_module("\n".join(out), private=PRIVATE))


def emit(key, d, exc, near, alone, top):
    name = rname(*key)
    neg, k = d["neg"], d["k"]
    E0 = d["st0"][4]
    what = (f"lanes {'J = Jst + i' if neg else 'J = Jst - i'}, `Jst = {d['Jst']}`, of the midpoints "
            f"`μ_J = (2^24 + 2J + 1)·2^({k}-36)` of `acos`: "
            f"`|cos μ_J| = sin(φ0 + i·d)·2^{d['kn']}/2^{d['kp']}·2^({E0}-150)`, `d = 2^({k}-35)`.")
    out = [HEADER.format(what=what, ns=f"Cert.{name}", imports="import Mathri.F32.TrigEnc")]
    out.append(f"/-- The lanes' parameters. -/\ndef cfg : HCfg := ⟨{d['W']}, {P}, {d['Q']}, {d['K']}, {MG}, true, true⟩\n")
    out.append(f"/-- `cos` and `sin` at `2^i·d`. -/\ndef cs : List RQ := {lst(rq(c) for c in d['cs'])}\n")
    out.append(f"/-- `cos` and `sin` at `2^{d['len']}·d`. -/\ndef c : RQ := {rq(d['R'])}\n")
    aLo, aHi, bLo, bHi, _ = d["st0"]
    out.append(f"def st0 : HSt := ⟨{aLo}, {aHi}, {bLo}, {bHi}, {E0}⟩\n")
    out.append(f"/-- The excepted lanes, as (block, lane). -/\ndef exc : List (ℕ × ℕ) := "
               f"{lst(f'({bb}, {l})' for bb, l in exc)}\n")
    out.append(f"/-- The excepted lanes near one binary32 number: (i, dd, N, E). -/\n"
               f"def near : List (ℕ × ℕ × ℕ × ℕ) := {lst(f'({i}, {dd}, {n}, {E})' for i, dd, n, E, _ in near)}\n")
    out.append(f"/-- The excepted lanes checked alone with margins of their own: (i, K). -/\n"
               f"def alone : List (ℕ × ℕ) := {lst(f'({i}, {K})' for i, K in alone)}\n")
    out.append(f"/-- The excepted lanes above every midpoint near an input above -1. -/\n"
               f"def top : List ℕ := {lst(str(i) for i in top)}\n")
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
  hard := near.map (·.1) ++ alone.map (·.1) ++ top
  nb := {d['nb']}
  parts := {lst(f'({a}, {bb})' for a, bb in parts)}
""")
    out.append(f"theorem cs_ok : trigListOK {P} {d['nd']} cs = true := by\n  decide +kernel\n")
    out.append(f"theorem c_ok : trigQ {P} {d['nd'] << d['len']} 0 0 c = true := by\n  decide +kernel\n")
    fn = "trigNOK" if neg else "trigOK"
    out.append(f"theorem st0_ok : {fn} {P} {d['n0']} {d['kp']} {d['kn']} st0.aLo st0.aHi st0.bLo st0.bHi = true := by\n"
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
    out.append("""/-- Each excepted lane near a binary32 number (`Mathri.Atan.F32.CR.AcosCert` checks that the number
is a hard case). -/
theorem near_ok : near.all (fun c => region.nearOK c.1 c.2.1 c.2.2.1 c.2.2.2) = true := by
  decide +kernel
""")
    out.append(f"end Mathri.Atan.F32.CR.Cert.{name}\n")
    open(os.path.join(OUT, name + ".lean"), "w", encoding="utf-8", newline="\n").write(as_module("\n".join(out), private=PRIVATE))
    return name


CACHE = os.path.join(ROOT, ".lake", "gen_acosf_sim.json")


def main():
    only = sys.argv[1:]
    if only == ["cell"]:
        return main_cell()
    index_only = only == ["--index"]
    os.makedirs(OUT, exist_ok=True)
    hard = dict(hard_list())
    cache = json.load(open(CACHE)) if os.path.exists(CACHE) else {}
    keys = regions()
    data = {}
    results = {}
    for key in keys:
        d = region(*key)
        name = rname(*key)
        data[key] = d
        if index_only or (only and name not in only):
            continue
        ck = f"{name}:{d['K']}:{d['nb']}:{d['st0']}"
        exc = [tuple(x) for x in cache[ck]] if ck in cache else simulate(d)
        cache[ck] = exc
        near, alone, top = [], [], []
        for bb, l in exc:
            i = (bb << d["len"]) + l
            J = lane_J(d, i)
            if lane_ok(d, i, d["K"]):
                continue
            if d["neg"] and d["k"] == 13 and J >= TOP:
                top.append(i)
                continue
            p = near_params(d, i)
            if p is not None:
                dd, n, E = p
                w = word_of_point(E, dd, n) + (1 << 31 if d["neg"] else 0)
                if w in hard:
                    near.append((i, dd, n, E, w))
                    continue
            Ki = alone_K(d, i)
            assert lane_ok(d, i, Ki), ("lane fails alone", name, i, J)
            alone.append((i, Ki))
        results[key] = (d, exc, near, alone, top)
        print(f"{name}: {d['nb']} blocks of 2^{d['len']}, K = {d['K']}, {len(exc)} excepted, {len(near)} near, "
              f"{len(alone)} alone, {len(top)} top", file=sys.stderr, flush=True)
    json.dump(cache, open(CACHE, "w"))
    if index_only:
        index(data)
        return
    hc = []
    for w, y in hard_list():
        c, r = make_cell(w)
        assert c is not None and r == y, (hex(w), hex(r), hex(y))
        hc.append(c)
    print(f"acos: {len(hc)} hard cells", file=sys.stderr)
    if only:
        return
    emit_cells(hc)
    for key, (d, exc, near, alone, top) in results.items():
        emit(key, d, exc, near, alone, top)
    index(data)


def index(data):
    keys = list(data)
    out = ["/-\nGenerated by tools/gen_acosf_cert.py: every region of the binary32 acos certificates.\n-/"]
    out += [f"import Mathri.Atan.F32.CR.Cert.{rname(*key)}" for key in keys]
    out.append("import Mathri.Atan.F32.CR.AcosCells")
    out.append("""
namespace Mathri.Atan.F32.CR.AcosCert

open Mathri.LaneGeo Mathri.F32 Mathri.Atan.F32.CR

set_option maxRecDepth 100000
""")
    def arms(f, default):
        return [f"  | {b(key[0])}, {key[1]}, {key[2]} => {f(key, data[key])}" for key in keys] + \
            [f"  | _, _, _ => {default}\n"]
    first = keys[0]
    for nm, typ, f in (("acosR", "RegionR", lambda key, d: f"Cert.{rname(*key)}.region"),
                       ("acosKp", "ℕ", lambda key, d: str(d["kp"])),
                       ("acosKn", "ℕ", lambda key, d: str(d["kn"])),
                       ("acosJmax", "ℕ", lambda key, d: str(d["Jmax"]))):
        out.append(f"/-- The {nm[4:]} of the region `(neg, k, m)` of `acos`. -/\ndef {nm} : Bool → ℕ → ℕ → {typ}")
        out += arms(f, f(first, data[first]))

    def proof(key, d, extra):
        n = f"Cert.{rname(*key)}"
        return (f"⟨⟨{n}.ok, by decide, rfl, rfl, rfl, rfl, rfl, {n}.cs_ok, {n}.c_ok, {n}.st0_ok, rfl,\n"
                f"      by decide +kernel,\n"
                f"      acos_hard_of rfl {n}.near_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,\n"
                f"      {extra}⟩")
    L = "AcosCells.acosListed"
    out.append(f"""/-- The regions of `acos` for `x > 0` and `μ < 1`: one per binade, from `J = 2^23 - 1`. -/
theorem pos_low : ∀ k, k < 12 →
    AcosOK (acosR false k 0) {L} false k (2 ^ 23 - 1) (2 ^ 23 - 1) (acosKp false k 0) (acosKn false k 0) ∧
      (acosR false k 0).nb = 128 ∧ (acosR false k 0).cs.length = 16""")
    for key in keys:
        if not key[0] and key[1] < 12:
            out.append(f"  | {key[1]}, _ => {proof(key, data[key], 'rfl, rfl')}")
    out.append("  | k + 12, h => absurd h (by omega)\n")
    nbp = max(key[2] for key in keys if not key[0] and key[1] == 12)
    out.append(f"""/-- The bands of `acos` for `x > 0` and `1 ≤ μ < π/2`: `J = {JTOP} - J'`, `2^m ≤ J' < 2^(m+1)`. -/
theorem pos_band : ∀ m, m ≤ {nbp} →
    AcosOK (acosR false 12 m) {L} false 12 ({JTOP} - 2 ^ m) ({JTOP} - 2 ^ m) (acosKp false 12 m)
        (acosKn false 12 m) ∧
      min (2 ^ m) ({JTOP + 1} - 2 ^ m) ≤ (acosR false 12 m).nb * 2 ^ (acosR false 12 m).cs.length""")
    for key in keys:
        if not key[0] and key[1] == 12:
            out.append(f"  | {key[2]}, _ => {proof(key, data[key], 'by decide')}")
    out.append(f"  | m + {nbp + 1}, h => absurd h (by omega)\n")
    nbn = max(key[2] for key in keys if key[0] and key[1] == 12)
    out.append(f"""/-- The bands of `acos` for `x < 0` and `π/2 < μ < 2`: `J = {JTOP} + J'`, `2^m ≤ J' < 2^(m+1)`. -/
theorem neg_band : ∀ m, m ≤ {nbn} →
    AcosOK (acosR true 12 m) {L} true 12 ({JTOP} + 2 ^ m) (acosJmax true 12 m) (acosKp true 12 m)
        (acosKn true 12 m) ∧
      acosJmax true 12 m = {JTOP} + 2 ^ m + (acosR true 12 m).nb * 2 ^ (acosR true 12 m).cs.length - 1 ∧
      min (2 ^ m) ({(1 << 23) - JTOP} - 2 ^ m) ≤ (acosR true 12 m).nb * 2 ^ (acosR true 12 m).cs.length""")
    for key in keys:
        if key[0] and key[1] == 12:
            out.append(f"  | {key[2]}, _ => {proof(key, data[key], 'rfl, by decide')}")
    out.append(f"  | m + {nbn + 1}, h => absurd h (by omega)\n")
    key = (True, 13, 0)
    out.append(f"""/-- The region of `acos` for `x < 0` and `2 ≤ μ`, from `J = 0` up to `J = {TOP}`. -/
theorem neg_top : AcosOK (acosR true 13 0) {L} true 13 0 (acosJmax true 13 0) (acosKp true 13 0)
      (acosKn true 13 0) ∧
    acosJmax true 13 0 = (acosR true 13 0).nb * 2 ^ (acosR true 13 0).cs.length - 1 ∧
    {TOP} ≤ (acosR true 13 0).nb * 2 ^ (acosR true 13 0).cs.length :=
  {proof(key, data[key], 'rfl, by decide')}
""")
    out.append("end Mathri.Atan.F32.CR.AcosCert\n")
    open(os.path.join(DIR, "AcosCert.lean"), "w", encoding="utf-8", newline="\n").write(as_module("\n".join(out), private=PRIVATE))



# ---- the cell certificates (`cell`) ----
#
# The lanes are every point of the 25-bit grid, mu_J = (2^24 + J) 2^(KB-24), d = 2^(k-36), with the
# margin b = 2^-49 F of `Mathri.TMD.acosf_cell`. A lane near one binary32 number must be near an
# input of `Mathri.TMD.acosfCellNear` (checked directly in its cell, `ccellOK`), or near an input
# checked directly with the margin; else it is checked alone (`aloneOK`) or lies above `TOP_CELL`.

OUT_CELL = os.path.join(DIR, "CellPoly", "CertAcos")
CACHE_CELL = os.path.join(ROOT, ".lake", "gen_acosf_cert_cell.json")


def mun_c(k, J):
    """mu_J in units of 2^-48."""
    return ((1 << 24) + J) << (k + 12)


def mud_c(k, J):
    return Decimal(mun_c(k, J)) / Decimal(2) ** 48


NEG_M0 = 2              # x < 0: the bands from J' = 4 on, |x| >= 2^-22; below, segments (`CSeg`)
JTOP_CELL = max(J for J in range(9576300, 9576400) if mud_c(12, J) < PI / 2)
TOP_CELL = min(J for J in range(9574200, 9574500) if mud_c(13, J) >= Decimal("3.14135"))


def margin_lhs_c(k, J, kp, kn, bHi):
    """`16·(2^24 + J)·2^k·(2^48 + 1)·(bHi·2^(kp+40) + 2^(P+kn))` (`marginN`)."""
    return 16 * ((1 << 24) + J) * (1 << k) * ((1 << 48) + 1) * ((bHi << (kp + 40)) + (1 << (P + kn)))


def region_c(neg, k, m):
    """Region (neg, k, m): lanes i, J = Jst - i (x > 0) or Jst + i (x < 0)."""
    if not neg and k < 12:
        Jst, ln, nb, cnt = (1 << 24) - 1, 16, 256, 1 << 24
    elif neg and k == 13:
        Jst, ln = 0, 16
        nb = -(-TOP_CELL // (1 << ln))
        cnt = TOP_CELL
    else:
        Jst = JTOP_CELL - (1 << m) if not neg else JTOP_CELL + (1 << m)
        hi = min(1 << (m + 1), JTOP_CELL + 1 if not neg else (1 << 24) - JTOP_CELL)
        cnt = hi - (1 << m)
        ln = min(m, 16)
        nb = -(-cnt // (1 << ln))
    Jlast = Jst - (cnt - 1) if not neg else Jst + nb * (1 << ln) - 1
    n0 = mun_c(k, Jst)
    v0 = -dcos(mud_c(k, Jst)) if neg else dcos(mud_c(k, Jst))
    t = math.floor(math.log2(float(v0)))
    while Decimal(2) ** t > v0:
        t -= 1
    while Decimal(2) ** (t + 1) <= v0:
        t += 1
    E0 = 150 + t
    kp, kn = max(E0 - 150, 0), max(150 - E0, 0)
    nd = 1 << (k + 12)
    c0 = trig_enc(n0, kp, kn, neg)
    assert trig_ok(n0, kp, kn, *c0, neg=neg)
    cs = [trig_enc(nd << i) for i in range(ln)]
    R = trig_enc(nd << ln)
    for i, c in enumerate(cs):
        assert trig_ok(nd << i, 0, 0, *c)
    assert trig_ok(nd << ln, 0, 0, *R)
    st0 = (c0[0], c0[1], c0[2], c0[3], E0)
    Jmax = Jst if not neg else Jlast
    lhs = margin_lhs_c(k, Jmax, kp, kn, c0[3]) << MG
    rd = c0[0] << (kp + 177)
    K = -(-lhs // rd)
    q = max(c0[1], c0[3]).bit_length() - P + 1
    Q = P + max(q, 14)
    W = max(P + Q + 4, 2 * P + 18)
    assert K < 1 << (P + 2)
    return dict(neg=neg, k=k, m=m, Jst=Jst, len=ln, nb=nb, cnt=cnt, nd=nd, n0=n0, cs=cs, R=R, st0=st0,
                kp=kp, kn=kn, K=K, Q=Q, W=W, Jmax=Jmax)


def regions_c():
    out = [(False, k, 0) for k in range(12)]
    m = 0
    while (1 << m) <= JTOP_CELL:
        out.append((False, 12, m))
        m += 1
    m = NEG_M0
    while (1 << m) <= (1 << 24) - 1 - JTOP_CELL:
        out.append((True, 12, m))
        m += 1
    out.append((True, 13, 0))
    return out


def alone_K_c(d, i):
    lo, hi, E = lane(d, i)
    J = lane_J(d, i)
    lhs = margin_lhs_c(d["k"], J, d["kp"], d["kn"], d["st0"][3]) << (MG + 150 + P)
    rd = (lo << (E + 177 + P + d["kn"]))
    return -(-lhs // rd)


def near_list_c():
    src = open(os.path.join(DIR, "CellPoly", "TMD.lean"), encoding="utf-8").read()
    body = re.search(r"^-- BEGIN acosfCellNear$(.*?)^-- END acosfCellNear$", src, re.M | re.S).group(1)
    return [(int(a, 16), int(b)) for a, b in re.findall(r"\((0x[0-9a-f]+), ([0-9]+)\)", body)]


def g25n48(n):
    return ((1 << 24) + n % (1 << 24)) << (n // (1 << 24) - 103)


def g25_of(F):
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


def make_ccell(w, mg):
    """`Mathri.Atan.F32.CR.CellPoly.CCell` of input w in its cell n, checked as `ccellOK`: with the
    margin 2^-49 F when mg."""
    x = wval(w)
    n = g25_of(dacos(x))
    lo, hi = g25n48(n), g25n48(n + 1)
    nlo = Decimal(lo) / Decimal(2) ** 48 > PI / 2
    nhi = Decimal(hi) / Decimal(2) ** 48 > PI / 2
    a, b = trig_enc(lo, neg=nlo), trig_enc(hi, neg=nhi)
    xn, xd = word_q(w & 0x7fffffff)
    X = -xn if w >> 31 else xn
    dl, du = (lo, hi) if mg else (0, 0)
    cosLo = -a[1] if nlo else a[0]
    cosHi = -b[0] if nhi else b[1]
    assert (n >= 103 << 24 and (1 << 49) * lo <= ((1 << 49) - 1) * (3 << 48) and hi <= 3 << 48
            and trig_ok(lo, 0, 0, *a, neg=nlo) and trig_ok(hi, 0, 0, *b, neg=nhi)
            and (1 << 97) * DL ** 2 * X < (2 * cosLo * DL ** 2 - 2 * dl * a[3] * DL - (1 << 96) * dl ** 2) * xd
            and (2 * cosHi * DU ** 2 + 2 * du * b[3] * DU + (1 << 96) * du ** 2) * xd < (1 << 97) * DU ** 2 * X), hex(w)
    return w, n, mg, nlo, a, nhi, b


SEG_P = (0x32800001, 0x32ffffff)    # x > 0, 2^-26 < x < 2^-25: segments, then the bands from J' = 1
SEG_N = (0x32800001, 0x347fffff)    # x < 0, 2^-26 < |x| < 2^-22: segments, then the bands from J' = 4


def cell_of_word(w):
    return g25_of(dacos(wval(w)))


def cseg_ok(neg, alo, ahi, n, nlo, a, nhi, b_):
    lo, hi = g25n48(n), g25n48(n + 1)
    (pl, ql), (ph, qh) = word_q(alo), word_q(ahi)
    X1, xd1, X2, xd2 = (-pl, ql, -ph, qh) if neg else (ph, qh, pl, ql)
    cosLo = -a[1] if nlo else a[0]
    cosHi = -b_[0] if nhi else b_[1]
    return (n >= 103 << 24 and (1 << 49) * lo <= ((1 << 49) - 1) * (3 << 48) and hi <= 3 << 48
            and trig_ok(lo, 0, 0, *a, neg=nlo) and trig_ok(hi, 0, 0, *b_, neg=nhi)
            and (1 << 97) * DL ** 2 * X1 < (2 * cosLo * DL ** 2 - 2 * lo * a[3] * DL - (1 << 96) * lo ** 2) * xd1
            and (2 * cosHi * DU ** 2 + 2 * hi * b_[3] * DU + (1 << 96) * hi ** 2) * xd2 < (1 << 97) * DU ** 2 * X2)


def make_segs(neg, lo_w, hi_w, listed):
    """Segments covering the words of |x| from lo_w to hi_w, minus the listed ones, each in one cell
    with the margin (`csegOK`)."""
    sg = 1 << 31 if neg else 0
    pieces, a = [], lo_w
    while a <= hi_w:
        if a + sg in listed:
            a += 1
            continue
        b_ = a
        while b_ + 1 <= hi_w and b_ + 1 + sg not in listed:
            b_ += 1
        pieces.append((a, b_))
        a = b_ + 1
    segs = []
    while pieces:
        a, b_ = pieces.pop(0)
        na, nb = cell_of_word(a + sg), cell_of_word(b_ + sg)
        if na != nb:
            lo, hi = a, b_
            while hi - lo > 1:
                mid = (lo + hi) // 2
                if cell_of_word(mid + sg) == na:
                    lo = mid
                else:
                    hi = mid
            pieces[:0] = [(a, lo), (hi, b_)]
            continue
        n = na
        lo, hi = g25n48(n), g25n48(n + 1)
        nlo = Decimal(lo) / Decimal(2) ** 48 > PI / 2
        nhi = Decimal(hi) / Decimal(2) ** 48 > PI / 2
        ea, eb = trig_enc(lo, neg=nlo), trig_enc(hi, neg=nhi)
        assert cseg_ok(neg, a, b_, n, nlo, ea, nhi, eb), ("segment", neg, hex(a), hex(b_))
        segs.append((neg, a, b_, n, nlo, ea, nhi, eb))
    return segs


def rname_c(neg, k, m):
    if neg:
        return "AcosN13" if k == 13 else f"AcosNB{m}"
    return f"AcosP{k}" if k < 12 else f"AcosPB{m}"


CELL_HEADER = """/-
Generated by tools/gen_acosf_cert.py cell: {what}
-/
import Mathri.F32.TrigEnc

namespace Mathri.Atan.F32.CR.CellPoly.CertAcos.{name}

open Mathri.LaneGeo Mathri.F32

set_option maxRecDepth 100000
"""


def emit_c(key, d, exc, near, alone, top):
    name = rname_c(*key)
    neg, k = d["neg"], d["k"]
    E0 = d["st0"][4]
    what = (f"lanes {'J = Jst + i' if neg else 'J = Jst - i'}, `Jst = {d['Jst']}`, of the points "
            f"`μ_J = (2^24 + J)·2^({k}-36)` of the 25-bit grid for `acos`: "
            f"`|cos μ_J| = sin(φ0 + i·d)·2^{d['kn']}/2^{d['kp']}·2^({E0}-150)`, `d = 2^({k}-36)`.")
    out = [CELL_HEADER.format(what=what, name=name)]
    out.append(f"/-- The lanes' parameters. -/\ndef cfg : HCfg := ⟨{d['W']}, {P}, {d['Q']}, {d['K']}, {MG}, true, true⟩\n")
    out.append(f"/-- `cos` and `sin` at `2^i·d`. -/\ndef cs : List RQ := {lst(rq(c) for c in d['cs'])}\n")
    out.append(f"/-- `cos` and `sin` at `2^{d['len']}·d`. -/\ndef c : RQ := {rq(d['R'])}\n")
    aLo, aHi, bLo, bHi, _ = d["st0"]
    out.append(f"def st0 : HSt := ⟨{aLo}, {aHi}, {bLo}, {bHi}, {E0}⟩\n")
    out.append(f"/-- The excepted lanes, as (block, lane). -/\ndef exc : List (ℕ × ℕ) := "
               f"{lst(f'({bb}, {l})' for bb, l in exc)}\n")
    out.append(f"/-- The excepted lanes near one binary32 number: (i, dd, N, E). -/\n"
               f"def near : List (ℕ × ℕ × ℕ × ℕ) := {lst(f'({i}, {dd}, {n}, {E})' for i, dd, n, E, _ in near)}\n")
    out.append(f"/-- The excepted lanes checked alone with margins of their own: (i, K). -/\n"
               f"def alone : List (ℕ × ℕ) := {lst(f'({i}, {K})' for i, K in alone)}\n")
    out.append(f"/-- The excepted lanes above every point near an input above -1. -/\n"
               f"def top : List ℕ := {lst(str(i) for i in top)}\n")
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
  hard := near.map (·.1) ++ alone.map (·.1) ++ top
  nb := {d['nb']}
  parts := {lst(f'({a}, {bb})' for a, bb in parts)}
""")
    out.append(f"theorem cs_ok : trigListOK {P} {d['nd']} cs = true := by\n  decide +kernel\n")
    out.append(f"theorem c_ok : trigQ {P} {d['nd'] << d['len']} 0 0 c = true := by\n  decide +kernel\n")
    fn = "trigNOK" if neg else "trigOK"
    out.append(f"theorem st0_ok : {fn} {P} {d['n0']} {d['kp']} {d['kn']} st0.aLo st0.aHi st0.bLo st0.bHi = true := by\n"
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
    out.append("""/-- Each excepted lane near a binary32 number (`Mathri.Atan.F32.CR.CellPoly.CertAcos` checks that
the number is checked directly). -/
theorem near_ok : near.all (fun c => region.nearOK c.1 c.2.1 c.2.2.1 c.2.2.2) = true := by
  decide +kernel
""")
    out.append(f"end Mathri.Atan.F32.CR.CellPoly.CertAcos.{name}\n")
    open(os.path.join(OUT_CELL, name + ".lean"), "w", encoding="utf-8", newline="\n").write(
        as_module("\n".join(out), private=PRIVATE))
    return name


def index_c(data, cells, segs):
    keys = list(data)
    sgs = {neg: [f"⟨{b(neg)}, {a}, {hb}, ⟨0, {n}, true, {b(nlo)}, {rq(ea)}, {b(nhi)}, {rq(eb)}⟩⟩"
                 for neg_, a, hb, n, nlo, ea, nhi, eb in segs if neg_ == neg] for neg in (False, True)}
    cc = [f"⟨{w}, {n}, {b(mg)}, {b(nlo)}, {rq(a)}, {b(nhi)}, {rq(bb)}⟩" for w, n, mg, nlo, a, nhi, bb in cells]
    out = ["/-\nGenerated by tools/gen_acosf_cert.py cell: every region of the certificate of "
           "`Mathri.TMD.acosf_cell`, and the inputs checked directly.\n-/"]
    out += [f"import Mathri.Atan.F32.CR.CellPoly.CertAcos.{rname_c(*key)}" for key in keys]
    out.append("import Mathri.Atan.F32.CR.CellPoly.AcosLane")
    out.append("import Mathri.Atan.F32.CR.CellPoly.CellTrig")
    out.append("import Mathri.Atan.F32.CR.CellPoly.TMD")
    out.append(f"""
namespace Mathri.Atan.F32.CR.CellPoly.CertAcos

open Mathri.LaneGeo Mathri.F32 Mathri.Atan.F32.CR.CellPoly

set_option maxRecDepth 100000

/-- The inputs of `acos` checked directly: the listed ones, each in its cell, then those near a
flagged lane but not listed, with the margin. -/
def cells : List CCell := {lst(cc)}

/-- The words checked directly with the margin. -/
def mlisted (w : ℕ) : Bool := cells.any (fun c => c.mg && c.w == w)

/-- The words checked directly (of `|x|`, with the sign `neg`). -/
def listed (neg : Bool) (w : ℕ) : Bool :=
  (Mathri.TMD.acosfCellNear.lookup (if neg then 2 ^ 31 + w else w)).isSome ||
    mlisted (if neg then 2 ^ 31 + w else w)

theorem cells_ok : cells.all ccellOK = true := by
  decide +kernel

theorem cells_cover :
    Mathri.TMD.acosfCellNear.all (fun p => cells.any (fun c => c.w == p.1 && c.n == p.2)) = true := by
  decide +kernel

/-- The segments of `x > 0` near `π/2`: `|x|` from `{SEG_P[0]:#x}` to `{SEG_P[1]:#x}`. -/
def segsP : List CSeg := {lst(sgs[False])}

/-- The segments of `x < 0` near `π/2`: `|x|` from `{SEG_N[0]:#x}` to `{SEG_N[1]:#x}`. -/
def segsN : List CSeg := {lst(sgs[True])}

theorem segs_ok : (segsP ++ segsN).all csegOK = true := by
  decide +kernel

theorem segsP_cover : segCover (listed false) {SEG_P[0]} segsP {SEG_P[1]} = true := by
  decide +kernel

theorem segsN_cover : segCover (listed true) {SEG_N[0]} segsN {SEG_N[1]} = true := by
  decide +kernel

theorem segs_neg : (segsP.all (fun s => !s.neg) && segsN.all (·.neg)) = true := by
  decide +kernel
""")
    def arms(f, default):
        return [f"  | {b(key[0])}, {key[1]}, {key[2]} => {f(key, data[key])}" for key in keys] + \
            [f"  | _, _, _ => {default}\n"]
    first = keys[0]
    for nm, typ, f in (("acosR", "RegionR", lambda key, d: f"{rname_c(*key)}.region"),
                       ("acosKp", "ℕ", lambda key, d: str(d["kp"])),
                       ("acosKn", "ℕ", lambda key, d: str(d["kn"])),
                       ("acosJmax", "ℕ", lambda key, d: str(d["Jmax"]))):
        out.append(f"/-- The {nm[4:]} of the region `(neg, k, m)` of `acos`. -/\ndef {nm} : Bool → ℕ → ℕ → {typ}")
        out += arms(f, f(first, data[first]))

    def proof(key, d, extra):
        n = rname_c(*key)
        return (f"⟨⟨{n}.ok, by decide, rfl, rfl, rfl, rfl, rfl, {n}.cs_ok, {n}.c_ok, {n}.st0_ok, rfl,\n"
                f"      by decide +kernel,\n"
                f"      acos_hard_of rfl {n}.near_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,\n"
                f"      {extra}⟩")
    out.append(f"""/-- The regions of `acos` for `x > 0` and `μ < 1`: one per binade, from `J = 2^24 - 1`. -/
theorem pos_low : ∀ k, k < 12 →
    AcosCellOK (acosR false k 0) listed false k (2 ^ 24 - 1) (2 ^ 24 - 1) (acosKp false k 0)
        (acosKn false k 0) ∧
      (acosR false k 0).nb = 256 ∧ (acosR false k 0).cs.length = 16""")
    for key in keys:
        if not key[0] and key[1] < 12:
            out.append(f"  | {key[1]}, _ => {proof(key, data[key], 'rfl, rfl')}")
    out.append("  | k + 12, h => absurd h (by omega)\n")
    nbp = max(key[2] for key in keys if not key[0] and key[1] == 12)
    out.append(f"""/-- The bands of `acos` for `x > 0` and `1 ≤ μ < π/2`: `J = {JTOP_CELL} - J'`, `2^m ≤ J' < 2^(m+1)`. -/
theorem pos_band : ∀ m, m ≤ {nbp} →
    AcosCellOK (acosR false 12 m) listed false 12 ({JTOP_CELL} - 2 ^ m) ({JTOP_CELL} - 2 ^ m)
        (acosKp false 12 m) (acosKn false 12 m) ∧
      min (2 ^ m) ({JTOP_CELL + 1} - 2 ^ m) ≤ (acosR false 12 m).nb * 2 ^ (acosR false 12 m).cs.length""")
    for key in keys:
        if not key[0] and key[1] == 12:
            out.append(f"  | {key[2]}, _ => {proof(key, data[key], 'by decide')}")
    out.append(f"  | m + {nbp + 1}, h => absurd h (by omega)\n")
    nbn = max(key[2] for key in keys if key[0] and key[1] == 12)
    out.append(f"""/-- The bands of `acos` for `x < 0` and `π/2 < μ < 2`: `J = {JTOP_CELL} + J'`, `2^m ≤ J' < 2^(m+1)`. -/
theorem neg_band : ∀ m, {NEG_M0} ≤ m → m ≤ {nbn} →
    AcosCellOK (acosR true 12 m) listed true 12 ({JTOP_CELL} + 2 ^ m) (acosJmax true 12 m)
        (acosKp true 12 m) (acosKn true 12 m) ∧
      acosJmax true 12 m = {JTOP_CELL} + 2 ^ m + (acosR true 12 m).nb * 2 ^ (acosR true 12 m).cs.length - 1 ∧
      min (2 ^ m) ({(1 << 24) - JTOP_CELL} - 2 ^ m) ≤ (acosR true 12 m).nb * 2 ^ (acosR true 12 m).cs.length""")
    for key in keys:
        if key[0] and key[1] == 12:
            out.append(f"  | {key[2]}, _, _ => {proof(key, data[key], 'rfl, by decide')}")
    out += [f"  | {m}, h, _ => absurd h (by omega)" for m in range(NEG_M0)]
    out.append(f"  | m + {nbn + 1}, _, h => absurd h (by omega)\n")
    key = (True, 13, 0)
    out.append(f"""/-- The region of `acos` for `x < 0` and `2 ≤ μ`, from `J = 0` up to `J = {TOP_CELL}`. -/
theorem neg_top : AcosCellOK (acosR true 13 0) listed true 13 0 (acosJmax true 13 0) (acosKp true 13 0)
      (acosKn true 13 0) ∧
    acosJmax true 13 0 = (acosR true 13 0).nb * 2 ^ (acosR true 13 0).cs.length - 1 ∧
    {TOP_CELL} ≤ (acosR true 13 0).nb * 2 ^ (acosR true 13 0).cs.length :=
  {proof(key, data[key], 'rfl, by decide')}
""")
    out.append("end Mathri.Atan.F32.CR.CellPoly.CertAcos\n")
    open(os.path.join(DIR, "CellPoly", "CertAcos.lean"), "w", encoding="utf-8", newline="\n").write(
        as_module("\n".join(out), private=PRIVATE))


def sim_job(key):
    d = region_c(*key)
    return key, simulate(d)


def main_cell():
    os.makedirs(OUT_CELL, exist_ok=True)
    near_l = dict(near_list_c())
    cache = json.load(open(CACHE_CELL)) if os.path.exists(CACHE_CELL) else {}
    keys = regions_c()
    data = {key: region_c(*key) for key in keys}

    def ckey(key):
        d = data[key]
        return f"{rname_c(*key)}:{d['K']}:{d['nb']}:{d['st0']}"
    todo = [key for key in keys if ckey(key) not in cache]
    if todo:
        from multiprocessing import Pool
        with Pool(int(os.environ.get("NJOBS", "4"))) as pool:
            for key, exc in pool.imap_unordered(sim_job, todo):
                cache[ckey(key)] = exc
                json.dump(cache, open(CACHE_CELL, "w"))
                print(f"{rname_c(*key)}: simulated", file=sys.stderr, flush=True)
    results, unlisted = {}, []
    for key in keys:
        d = data[key]
        name = rname_c(*key)
        exc = [tuple(x) for x in cache[ckey(key)]]
        near, alone, top = [], [], []
        for bb, l in exc:
            i = (bb << d["len"]) + l
            J = lane_J(d, i)
            if lane_ok(d, i, d["K"]):
                continue
            if d["neg"] and d["k"] == 13 and J >= TOP_CELL:
                top.append(i)
                continue
            p = near_params(d, i)
            if p is not None:
                dd, n, E = p
                w = word_of_point(E, dd, n) + (1 << 31 if d["neg"] else 0)
                if w in near_l:
                    near.append((i, dd, n, E, w))
                    continue
            Ki = alone_K_c(d, i)
            if lane_ok(d, i, Ki):
                alone.append((i, Ki))
                continue
            assert p is not None, ("lane fails alone", name, i, J)
            unlisted.append(w)
            near.append((i, dd, n, E, w))
        results[key] = (d, exc, near, alone, top)
        print(f"{name}: {d['nb']} blocks of 2^{d['len']}, K = {d['K']}, {len(exc)} excepted, {len(near)} near, "
              f"{len(alone)} alone, {len(top)} top", file=sys.stderr, flush=True)
    print("near lanes at unlisted words, checked with the margin: " + ", ".join(f"{w:#x}" for w in sorted(set(unlisted))),
          file=sys.stderr, flush=True)
    cells = [make_ccell(w, False) for w, _ in near_list_c()] + [make_ccell(w, True) for w in sorted(set(unlisted))]
    for (w, n), c in zip(near_list_c(), cells):
        assert c[1] == n, ("listed cell", hex(w))
    lw = set(near_l) | {c[0] for c in cells}
    segs = make_segs(False, *SEG_P, lw) + make_segs(True, *SEG_N, lw)
    print(f"{len(segs)} segments", file=sys.stderr, flush=True)
    if os.environ.get("SIMULATE_ONLY"):
        return
    for key, (d, exc, near, alone, top) in results.items():
        emit_c(key, d, exc, near, alone, top)
    index_c(data, cells, segs)

if __name__ == "__main__":
    main()
