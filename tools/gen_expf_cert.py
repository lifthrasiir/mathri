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

Usage: python tools/gen_expf_cert.py   (writes Mathri/Exp/F32/CR/Cert/*.lean and Cert.lean; checks
every region with the kernel's arithmetic first, which takes a few minutes)
"""
import math
import os
import re
import sys
from decimal import Decimal, getcontext

getcontext().prec = 200
P, W = 96, 197         # fraction bits (lanes below 2^(P+2)), lane width
K, M = 13, 55          # margin: b(x) = 13 2^-55 e^x
L = 16                 # 2^L lanes per row
PART = 64              # blocks per kernel check
LN2 = Decimal(2).ln()
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
OUT = os.path.join(ROOT, "Mathri", "Exp", "F32", "CR", "Cert")
N = 1 << L


# ---- the kernel's arithmetic (Mathri.LaneGeo, Mathri.LaneGeo.LaneScale) ----

def fl(a, c):
    return (a * c) >> P


def cl(a, c):
    return (a * c + (1 << P) - 1) >> P


def ones(n):
    return ((1 << (W * n)) - 1) // ((1 << W) - 1)


ON = ones(N)


def mask(b):
    return ON * ((1 << b) - 1)


def geo(op, x, cs, j):
    for c in cs:
        if j % 2 == 1:
            x = op(x, c)
        j //= 2
    return x


def rows(cs, ds):
    lo = hi = 1 << P
    n = 1
    for c, d in zip(cs, ds):
        lo = lo + ((((lo * c) >> P) & ones(n) * ((1 << (W - P)) - 1)) << (W * n))
        hi = hi + ((((hi * d + ones(n) * ((1 << P) - 1)) >> P) & ones(n) * ((1 << (W - P)) - 1)) << (W * n))
        n *= 2
    return lo, hi


def small(row, b):
    return ((row >> b) & mask(W - b)) == 0


def grid(E, dd):
    return P - 24 + max(dd, 25 - E)


def flags(s, lo, hi, mg):
    a = ((lo + ON * ((1 << (s - 1)) - 1) - mg) >> s) & mask(W - s)
    b = ((hi + mg + ON * (1 << (s - 1))) >> s) & mask(W - s)
    return a ^ b


def lanes_nz(x):
    out = []
    while x:
        lb = (x & -x).bit_length() - 1
        out.append(lb // W)
        x &= ~(((1 << W) - 1) << (W * (lb // W)))
    return out


def step(st, rLo, rHi):
    lo, hi, E = fl(st[0], rLo), cl(st[1], rHi), st[2]
    if hi >= 1 << (P + 1):
        return lo // 2, (hi + 1) // 2, E + 1
    return lo, hi, E


# ---- constants ----

def enc(q, sh=0):
    """Outward bounds of 2^P e^q 2^sh."""
    v = q.exp() * Decimal(2) ** (P + sh)
    f = int(v.to_integral_value(rounding="ROUND_FLOOR"))
    return f - 1, f + 2


def region_data(e, neg, M0, nb):
    k = e + 25
    h = Decimal(2) ** (e - 23)
    cs = [enc(h * (1 << i)) for i in range(L)]
    R = enc(h * N)
    q0 = (-M0 if neg else M0) * h
    t = math.floor(float(q0 / LN2))          # e^q0 = 2^t * [1, 2)
    for t in (t - 1, t, t + 1):
        A = enc(q0, -t)
        if A[0] >= 1 << P and A[1] < 1 << (P + 1):
            break
    else:
        raise ValueError((e, neg))
    E0 = t + 150
    assert E0 >= 0
    kn, kp = max(150 - E0, 0), max(E0 - 150, 0)
    return dict(e=e, k=k, neg=neg, M0=M0, nb=nb, cs=cs, R=R, A=A, E0=E0, kn=kn, kp=kp)


def simulate(d):
    """Run the kernel's check over every block; return the flagged lanes (block, lane)."""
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
            s = grid(E, dd)
            assert small(mg, s - 1)
            bad += [(b, l) for l in lanes_nz(flags(s, lo, hi, mg))]
        st = step(st, rLo, rHi)
    return sorted(set(bad))


def hard_params(d, J):
    """(dd, N, E) of lane J checked with no margin, as `Mathri.LaneGeo.hardS` computes them."""
    cLo, cHi = [c[0] for c in d["cs"]], [c[1] for c in d["cs"]]
    st = (d["A"][0], d["A"][1], d["E0"])
    for _ in range(J >> L):
        st = step(st, *d["R"])
    j = J & (N - 1)
    lo = fl(geo(fl, 1 << P, cLo, j), st[0])
    hi = cl(geo(cl, 1 << P, cHi, j), st[1])
    E = st[2]
    for dd in (1, 2):
        if lo >= 1 << (P + dd - 1) and hi < 1 << (P + dd):
            s = grid(E, dd)
            a = (lo + (1 << (s - 1)) - 1) >> s
            b = (hi + (1 << (s - 1))) >> s
            assert a == b, "hard case not separated with no margin"
            return dd, b, E
    raise ValueError("hard case straddles a binade")


def hard_list():
    src = open(os.path.join(ROOT, "Mathri", "Exp", "F32", "CR", "TMD.lean"), encoding="utf-8").read()
    body = re.search(r"^-- BEGIN expfHard$(.*?)^-- END expfHard$", src, re.M | re.S).group(1)
    return [(int(a, 16), int(b, 16)) for a, b in re.findall(r"\((0x[0-9a-f]+), (0x[0-9a-f]+)\)", body)]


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
    for e in range(-25, 7):
        h = Decimal(2) ** (e - 23)
        mend = min(1 << 24, int((hi_dom / h).to_integral_value(rounding="ROUND_CEILING")))
        out.append(("Pos", region_data(e, False, 1 << 23, -(-(mend - (1 << 23)) // N))))
        M0 = min((1 << 24) - 1, -int((lo_dom / h).to_integral_value(rounding="ROUND_FLOOR")) - 1)
        count = M0 - (1 << 23) + 1
        out.append(("Neg", region_data(e, True, M0, -(-count // N))))
    return out


def ename(e):
    return f"M{-e}" if e < 0 else str(e)


def lst(xs):
    return "[" + ", ".join(str(x) for x in xs) + "]"


HEADER = """/-
Generated by tools/gen_expf_cert.py: {what}
-/
import Mathri.F32.ExpEnc
import Mathri.F32.LaneScale

namespace Mathri.Exp.F32.CR.Cert.{name}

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
    out = [HEADER.format(name=name, what=what)]
    out.append(f"/-- The lanes' parameters. -/\ndef cfg : SCfg := ⟨{W}, {P}, {K}, {M}⟩\n")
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
        out.append(f"/-- The hard case `0x{w:08x}`, rounding to `0x{y:08x}`. -/\n"
                   f"theorem hard_{w:08x} : region.hardOK {J} {dd} {Nn} {E} = true := by\n  decide +kernel\n")
    out.append(f"end Mathri.Exp.F32.CR.Cert.{name}\n")
    open(os.path.join(OUT, name + ".lean"), "w", encoding="utf-8", newline="\n").write("\n".join(out))
    return name


def main():
    os.makedirs(OUT, exist_ok=True)
    hard = hard_list()
    hard_words = {w for w, _ in hard}
    names = {}
    for fam, d in regions():
        exc = simulate(d)
        flagged = {word_of(d, b * N + l): (b, l) for b, l in exc}
        if not set(flagged) <= hard_words:
            sys.exit(f"{fam}{d['e']}: lanes flagged outside the hard cases: "
                     f"{[hex(w) for w in set(flagged) - hard_words]}")
        hs = []
        for w, y in hard:
            if w in flagged:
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
    """`Mathri.Exp.F32.CR.Cert`: every region of the certificate, with its checks."""
    mods = [names[(f, e)][0] for f in ("Pos", "Neg") for e in range(-25, 7)]
    out = ["/-\nGenerated by tools/gen_expf_cert.py: every region of the binary32 exp certificate.\n-/"]
    out += [f"import Mathri.Exp.F32.CR.Cert.{m}" for m in mods]
    out.append("import Mathri.Exp.F32.CR.TMD")
    out.append(f"""
namespace Mathri.Exp.F32.CR.Cert

open Mathri.LaneGeo Mathri.F32 Mathri.TMD

/-- A region of `x = (±M0 + J)·2^(k-48)`, `e^x = A·2^(E0-150)·ρ^J`: its checks, and the constants
`ρ = e^(2^(k-48))` and `A = e^(±M0·2^(k-48))·2^kn/2^kp`, with `E0 + kn = 150 + kp`. -/
structure ExpOK (R : RegionS) (neg : Bool) (k M0 kp kn : ℕ) : Prop where
  ok : R.OK
  parts : R.parts ≠ []
  C : R.C = ⟨{W}, {P}, {K}, {M}⟩
  len : R.cLo.length = {L}
  cs : expListOK {P} (2 ^ k) R.cLo R.cHi = true
  r : expOK {P} false (2 ^ (k + {L})) 0 0 R.rLo R.rHi = true
  a : expOK {P} neg (M0 * 2 ^ k) kp kn R.aLo R.aHi = true
  E0 : R.E0 + kn = 150 + kp
""")
    for fam, neg in (("Pos", False), ("Neg", True)):
        low = fam.lower()
        ds = [names[(fam, e)] for e in range(-25, 7)]
        doc = "`x = (2^23 + J)·2^(k-48)`" if not neg else "`x = (J - M0)·2^(k-48)`"
        for field, f in (("region", lambda n, d: f"{n}.region"), ("M0", lambda n, d: str(d["M0"])),
                         ("kp", lambda n, d: str(d["kp"])), ("kn", lambda n, d: str(d["kn"]))):
            typ = "RegionS" if field == "region" else "ℕ"
            nm = low if field == "region" else f"{low}{field}"
            out.append(f"/-- The {field} of the region of {doc}, `k = e + 25 ≤ 31`. -/\ndef {nm} : ℕ → {typ}")
            out += [f"  | {k} => {f(n, d)}" for k, (n, d) in enumerate(ds)]
            out.append(f"  | _ => {f(*ds[0])}\n")
        sb = 1 << 31 if neg else 0
        if neg:
            wexpr = f"{sb} + (k + 102) * 2 ^ 23 + ({low}M0 k - 2 ^ 23 - (p.1 * 2 ^ {L} + p.2))"
        else:
            wexpr = f"(k + 102) * 2 ^ 23 + (p.1 * 2 ^ {L} + p.2)"
        nbs = ", ".join(str(d["nb"]) for _, d in ds)
        out.append(f"""/-- The regions of {doc}: their checks, their blocks, and their excepted lanes, which are
hard cases. -/
theorem {low}_spec : ∀ k, k ≤ 31 →
    ExpOK ({low} k) {'true' if neg else 'false'} k ({low}M0 k) ({low}kp k) ({low}kn k) ∧
    ({low} k).nb = {lst(d['nb'] for _, d in ds)}.getD k 0 ∧
    ∀ p ∈ ({low} k).exc, (expfHard.lookup ({wexpr})).isSome""")
        for k, (n, d) in enumerate(ds):
            out.append(f"  | {k}, _ => ⟨⟨{n}.ok, by decide, rfl, rfl, {n}.cs_ok, {n}.r_ok, {n}.a_ok, rfl⟩, rfl,\n"
                       f"      by decide +kernel⟩")
        out.append("  | k + 32, h => absurd h (by omega)\n")
    out.append("end Mathri.Exp.F32.CR.Cert\n")
    path = os.path.join(ROOT, "Mathri", "Exp", "F32", "CR", "Cert.lean")
    open(path, "w", encoding="utf-8", newline="\n").write("\n".join(out))


main()
