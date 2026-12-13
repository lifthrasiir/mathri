#!/usr/bin/env python3
"""Write the kernel certificates of the binary32 log2 table-maker's dilemma (Mathri.Log2.F32.CR.Cert).

The check is that of tools/gen_logf_cert.py in base 2. If log2 x - b and log2 x + b round apart, a
midpoint mu of the output grid lies within b of log2 x, so x lies within about b·log 2·2^mu of 2^mu.
For each sign and output binade 2^KB, -24 <= KB <= 7 (k = KB + 24), lane J holds
2^((c0 + 2J) 2^(KB-24)), checked with the margin K/2^M = (64c + 1) 2^(KB-58) of logf (`logK`):

  Pos<KB>  c0 = 2^24 + 1        (log2 x > 0; for KB = 7 only the first lane, past 128)
  Neg<KB>  c0 = -Q, Q = 2^25 - 1, or the first odd Q above 149 / 2^(KB-24) for KB = 7

The constants are 2^P 2^(n 2^-48) (times a power of two for A), checked by `Mathri.F32.exp2OK`.
A lane that the check flags is excepted, and `nearS` checks that it is near one input only, which
is listed: an input whose log2, checked directly (`Mathri.Log2.F32.CR.goodCellOK`), stays inside one
rounding cell, in Cert/Cells.lean (`Mathri.TMD.log2fHard` is empty).

With the argument `in`, the certificate of the strict axiom `Mathri.TMD.log2f_in_tmd`
(Mathri.Log2.F32.IN.Cert): if a binary32 y lies within b of log2 x, x lies within the same margin of
2^y, so the lanes are the binary32 points of the output (c0 = 2^24 and Q = 2^25 - 2, even), and an
excepted lane is either an integer y (`Mathri.Log2.F32.IN.intLane`), where x can only be 2^y itself, or
near one input only, whose log2, checked directly, lies between two binary32 numbers with room b on
both sides (`Mathri.Log2.F32.IN.ptCellOK`, in Cert/Cells.lean).

Usage: python tools/gen_log2f_cert.py [in]   (writes Mathri/Log2/F32/{CR,IN}/Cert/*.lean and Cert.lean;
checks every region with the kernel's arithmetic first, which takes a few minutes)
"""
import math
import os
import re
import sys
from decimal import Decimal

from lanescale import L, LN2, N, P, W, cl, constants, ename, grid, lane, lst, simulate
from leanmod import as_module

# The lemmas these modules use only themselves (see `as_module`).
PRIVATE = r'check_\d+|exc_of|hard_ok|hard_cover'

PART = 64              # blocks per kernel check
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
IN = sys.argv[1:] == ["in"]
SUB = "IN" if IN else "CR"
OUT = os.path.join(ROOT, "Mathri", "Log2", "F32", SUB, "Cert")
SLACK = Decimal(2) ** -20          # room above the domain's bounds on |log2 x|


def logK(k):
    return 577 if k <= 19 else 257


def region_data(KB, neg):
    k = KB + 24
    u = Decimal(2) ** (KB - 24)               # half an ulp of the output
    if IN:
        # the points q·u, q even, of the binade: up from 2^24 (log2 x > 0, up to 128) or down
        # from 2^25 - 2 (log2 x < 0, from 149 for KB = 7)
        top = (1 << 25) - 2
        if KB == 7:
            top = int(((128 if not neg else 149) / u).to_integral_value(rounding="ROUND_FLOOR")) & ~1
        cnt = (top - (1 << 24)) // 2 + 1
        q0 = top if neg else 1 << 24
    elif not neg:
        c0 = (1 << 24) + 1
        if KB == 7:
            lim = 128 + SLACK
            q = int((lim / u).to_integral_value(rounding="ROUND_CEILING")) | 1
            cnt = (q - c0) // 2 + 1
        else:
            cnt = 1 << 23
        q0 = c0
    else:
        Q = (1 << 25) - 1
        if KB == 7:
            lim = 149 + SLACK
            Q = int((lim / u).to_integral_value(rounding="ROUND_CEILING")) | 1
        cnt = (Q - ((1 << 24) + 1)) // 2 + 1
        q0 = Q
    nb = -(-cnt // N)
    cs, R, A, E0 = constants(2 * u * LN2, (-q0 if neg else q0) * u * LN2)
    kn, kp = max(150 - E0, 0), max(E0 - 150, 0)
    return dict(KB=KB, k=k, neg=neg, q0=q0, nb=nb, cnt=cnt, K=logK(k), M=82 - k, cs=cs, R=R, A=A,
                E0=E0, kn=kn, kp=kp)


def mu(d, J):
    """The midpoint of lane J."""
    return ((-d["q0"] if d["neg"] else d["q0"]) + 2 * J) * Decimal(2) ** (d["KB"] - 24)


def val(w):
    E, F = w >> 23 & 0xff, w & 0x7fffff
    s = -1 if w >> 31 else 1
    if E == 0:
        return s * Decimal(F) * Decimal(2) ** -149
    return s * Decimal((1 << 23) + F) * Decimal(2) ** (E - 150)


def near_word(E, dd, N):
    """`nearWord`: the binary32 word of `N·2^s` of `nearS`."""
    return (E + dd - 24 << 23) + N - (1 << 23) if E + dd >= 25 else N


def near(d, J):
    """(dd, N, E, word, hit) of an excepted lane, as `nearS` and `nearHit` check them."""
    lo, hi, E = lane(d, J)
    mg = cl(hi, d["K"], d["M"])
    for dd in (0, 1, 2):
        if lo >= (1 << (P + dd - 1)) + mg and hi + mg < 1 << (P + dd):
            s = grid(E, dd)
            Nn = (hi + mg) >> s
            assert (Nn - 1) * (1 << s) + mg < lo and hi + mg < (Nn + 1) << s, "two points near a lane"
            assert Nn < 1 << 24 and (E + dd < 25 or Nn >= 1 << 23) and dd <= 2
            hit = lo <= (Nn << s) + mg and Nn << s <= hi + mg
            return dd, Nn, E, near_word(E, dd, Nn), hit
    raise ValueError("lane straddles a binade")


def binade(V):
    KB = math.floor(float(V.ln() / Decimal(2).ln()))
    while Decimal(2) ** KB > V:
        KB -= 1
    while Decimal(2) ** (KB + 1) <= V:
        KB += 1
    return KB


def cell(w, b_of, Ng=None, kk=None):
    """The cell (neg, Ng, kk) of log2 x, checked here with room b_of(|log2 x| bound)."""
    x = val(w)
    y = x.ln() / LN2
    neg = y < 0
    if Ng is None:
        KB = binade(abs(y))
        kk = KB + 24
        Ng = int((abs(y) / Decimal(2) ** (KB - 23)).to_integral_value(rounding="ROUND_HALF_EVEN"))
        if Ng == 1 << 24:
            Ng, kk = 1 << 23, kk + 1
    lo = Decimal(2) ** (kk - 1 - 48) * ((1 << 25) - 1) if Ng == 1 << 23 else (2 * Ng - 1) * Decimal(2) ** (kk - 48)
    hi = (2 * Ng + 1) * Decimal(2) ** (kk - 48)
    t = b_of(Ng, kk)
    # as `cellOK` checks it: 2^lo (1 + t + t^2) < |x|^±1 < 2^hi (1 - t)
    X = x if not neg else 1 / x
    assert (lo * LN2).exp() * (1 + t + t * t) < X < (hi * LN2).exp() * (1 - t), ("cell", hex(w))
    assert kk >= 1
    return neg, Ng, kk


def pow2(Nn):
    return Nn & (Nn - 1) == 0


def pt_cell(w):
    """(w, neg, Ng, kk, c): |log2 x| ± b lies strictly between the points Ng·2^(kk-47), (Ng+1)·2^(kk-47)."""
    x = val(w)
    y = x.ln() / LN2
    neg = y < 0
    KB = binade(abs(y))
    kk = KB + 24
    Ng = int(abs(y) / Decimal(2) ** (KB - 23))
    assert 1 << 23 <= Ng < 1 << 24 and 1 <= kk <= 31
    c = 2 if kk >= 20 else 8
    lo, hi = 2 * Ng * Decimal(2) ** (kk - 48), (2 * Ng + 2) * Decimal(2) ** (kk - 48)
    t = c * (Ng + 1) * Decimal(2) ** (kk - 100)
    X = x if not neg else 1 / x
    assert (lo * LN2).exp() * (1 + t + t * t) < X < (hi * LN2).exp() * (1 - t), ("cell", hex(w))
    return w, neg, Ng, kk, c


def emit_pt_cells(cells):
    out = ["""/-
Generated by tools/gen_log2f_cert.py in: the inputs of the binary32 log2 near an excepted lane that
are not powers of two, checked one by one (`ptCells`, `(word, log2 x < 0, Ng, kk, c)`): `|log2 x|`
lies strictly between the binary32 numbers `Ng·2^(kk-47)` and `(Ng+1)·2^(kk-47)`, with room `b(x)`.
-/
import Mathri.Log2.F32.IN.Cell

namespace Mathri.Log2.F32.IN.Cert

open Mathri.Log2.F32.IN
"""]
    out.append("/-- The inputs checked one by one. -/\ndef ptCells : List (ℕ × Bool × ℕ × ℕ × ℕ) := [\n" +
               ",\n".join(f"  (0x{w:08x}, {'true' if n else 'false'}, {Ng}, {kk}, {c})"
                          for w, n, Ng, kk, c in cells) + "]\n")
    out.append("""/-- An input checked one by one, or a word past the finite ones. -/
def listed (w : ℕ) : Bool := Nat.ble 0x7f800000 w || ptCells.any (·.1 == w)

theorem cells_ok : ptCells.all ptCellOK = true := by
  decide +kernel

end Mathri.Log2.F32.IN.Cert
""")
    open(os.path.join(OUT, "Cells.lean"), "w", encoding="utf-8", newline="\n").write(as_module("\n".join(out), private=PRIVATE))


def hard_list():
    src = open(os.path.join(ROOT, "Mathri", "Log2", "F32", "CR", "TMD.lean"), encoding="utf-8").read()
    body = re.search(r"^-- BEGIN log2fHard$(.*?)^-- END log2fHard$", src, re.M | re.S).group(1)
    return [(int(a, 16), int(b, 16)) for a, b in re.findall(r"\((0x[0-9a-f]+), (0x[0-9a-f]+)\)", body)]


HEADER = """/-
Generated by tools/gen_log2f_cert.py: {what}
-/
import Mathri.F32.ExpEnc
import Mathri.F32.LaneScale{imp}

namespace Mathri.Log2.F32.{sub}.Cert.{name}

open Mathri.LaneGeo Mathri.F32

set_option maxRecDepth 100000
"""


def emit(fam, d, exc):
    name = f"{fam}{ename(d['KB'])}"
    KB = d["KB"]
    sign = "-" if d["neg"] else ""
    c0 = f"-{d['q0']}" if d["neg"] else str(d["q0"])
    what = (f"the lanes of the output midpoints `μ = ({c0} + 2J)·2^({KB - 24})`, "
            f"`e^μ = A·2^({d['E0']}-150)·ρ^J`, `ρ = e^(2^({KB - 23}))`, against the binary32 grid.")
    if IN:
        what = what.replace("output midpoints", "output points")
    out = [HEADER.format(name=name, what=what, sub=SUB, imp="\nimport Mathri.Log2.F32.IN.Cell" if IN else "")]
    out.append(f"/-- The lanes' parameters. -/\ndef cfg : SCfg := ⟨{W}, {P}, {d['K']}, {d['M']}, true⟩\n")
    out.append(f"def cLo : List ℕ := {lst(c[0] for c in d['cs'])}\n")
    out.append(f"def cHi : List ℕ := {lst(c[1] for c in d['cs'])}\n")
    out.append(f"def aLo : ℕ := {d['A'][0]}\n\ndef aHi : ℕ := {d['A'][1]}\n")
    out.append(f"def rLo : ℕ := {d['R'][0]}\n\ndef rHi : ℕ := {d['R'][1]}\n")
    out.append(f"/-- The excepted lanes, as (block, lane). -/\ndef exc : List (ℕ × ℕ) := "
               f"{lst(f'({b}, {l})' for b, l, *_ in exc)}\n")
    words = [near_word(E, dd, Nn) for _, _, dd, Nn, E, hit in exc if dd is not None and hit]
    out.append(f"/-- The inputs near an excepted lane, checked in `Mathri.Log2.F32.{SUB}.Cert`. -/\n"
               f"def words : List ℕ := {lst(f'0x{w:08x}' for w in words)}\n")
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
    k = d["k"]
    out.append(f"theorem cs_ok : exp2ListOK {P} {1 << (k + 1)} cLo cHi = true := by\n  decide +kernel\n")
    out.append(f"theorem r_ok : exp2OK {P} false {1 << (k + 1 + L)} 0 0 rLo rHi = true := by\n  decide +kernel\n")
    out.append(f"theorem a_ok : exp2OK {P} {'true' if d['neg'] else 'false'} {d['q0'] << k} {d['kp']} {d['kn']} "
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
    if exc:
        arms = " | ".join("rfl" for _ in exc)
        def arm(dd, Nn, E, hit):
            if dd is None:
                return "Or.inl (by decide +kernel)"
            a = (f"⟨{dd}, {Nn}, {E}, by decide +kernel, "
                 f"{'Or.inr (by decide)' if hit else 'Or.inl (by decide +kernel)'}⟩")
            return f"Or.inr {a}" if IN else a
        cases = "\n".join(f"  · exact {arm(dd, Nn, E, hit)}" for _, _, dd, Nn, E, hit in exc)
        body = f"""  intro p hp
  simp only [region, exc, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with {arms}
{cases}"""
    else:
        body = "  intro p hp\n  simp [region, exc] at hp"
    if IN:
        neg = "true" if d["neg"] else "false"
        out.append(f"""/-- Each excepted lane is an integer, or near one input only, which is in `words`. -/
theorem exc_ok : ∀ p ∈ region.exc, intLane {neg} {d['k']} {d['q0']} (p.1 * 2 ^ {L} + p.2) = true ∨
    ∃ dd N E, region.nearOK (p.1 * 2 ^ {L} + p.2) dd N E = true ∧
      (region.nearHit (p.1 * 2 ^ {L} + p.2) dd N E = false ∨ nearWord E dd N ∈ words) := by
{body}
""")
    else:
        out.append(f"""/-- Each excepted lane is near one input only, which is in `words`. -/
theorem exc_ok : ∀ p ∈ region.exc, ∃ dd N E, region.nearOK (p.1 * 2 ^ {L} + p.2) dd N E = true ∧
    (region.nearHit (p.1 * 2 ^ {L} + p.2) dd N E = false ∨
      nearWord E dd N ∈ words) := by
{body}
""")
    out.append(f"end Mathri.Log2.F32.{SUB}.Cert.{name}\n")
    open(os.path.join(OUT, name + ".lean"), "w", encoding="utf-8", newline="\n").write(as_module("\n".join(out), private=PRIVATE))
    return name


def emit_cells(hard_cells, good_cells):
    out = ["""/-
Generated by tools/gen_log2f_cert.py: the inputs of the binary32 log2 checked one by one, the hard
cases of `Mathri.TMD.log2fHard` (`hardCells`, `(word, log2 x < 0, Ng, kk)`) and the inputs near an
excepted lane (`goodCells`, `(word, log2 x < 0, Ng, kk, c)`): `log2 x` lies in the rounding cell of
`±Ng·2^(kk-47)`.
-/
import Mathri.Log2.F32.CR.Cell

namespace Mathri.Log2.F32.CR.Cert

open Mathri.Log2.F32.CR Mathri.TMD
"""]
    out.append("/-- The hard cases. -/\ndef hardCells : List (ℕ × Bool × ℕ × ℕ) := [\n" +
               ",\n".join(f"  (0x{w:08x}, {'true' if n else 'false'}, {Ng}, {kk})" for w, n, Ng, kk in hard_cells)
               + "]\n")
    out.append("/-- The other inputs near an excepted lane. -/\ndef goodCells : List (ℕ × Bool × ℕ × ℕ × ℕ) := [\n" +
               ",\n".join(f"  (0x{w:08x}, {'true' if n else 'false'}, {Ng}, {kk}, {c})"
                          for w, n, Ng, kk, c in good_cells) + "]\n")
    out.append("""/-- The inputs checked one by one. -/
def listed (w : ℕ) : Bool := (log2fHard.lookup w).isSome || goodCells.any (·.1 == w)

theorem hard_ok : hardCells.all hardCellOK = true := by
  decide +kernel

theorem hard_cover : log2fHard.all (fun p => hardCells.any (·.1 == p.1)) = true := by
  decide +kernel

theorem good_ok : goodCells.all goodCellOK = true := by
  decide +kernel

end Mathri.Log2.F32.CR.Cert
""")
    open(os.path.join(OUT, "Cells.lean"), "w", encoding="utf-8", newline="\n").write(as_module("\n".join(out), private=PRIVATE))


def main():
    os.makedirs(OUT, exist_ok=True)
    hard = dict(hard_list())
    names, flagged = {}, {}
    for KB in range(-24, 8):
        for fam, neg in (("Pos", False), ("Neg", True)):
            d = region_data(KB, neg)
            exc = []
            for b, l in simulate(d, d["K"], d["M"], pt=True):
                J = b * N + l
                if IN and mu(d, J) == int(mu(d, J)):
                    exc.append((b, l, None, None, None, None))
                    continue
                dd, Nn, E, w, hit = near(d, J)
                if hit:
                    assert abs(val(w) / (mu(d, J) * LN2).exp() - 1) < Decimal(2) ** -40, hex(w)
                    flagged[w] = KB
                    assert not (IN and pow2(Nn)), ("a power of two off an integer", hex(w))
                exc.append((b, l, dd, Nn, E, hit))
            names[(fam, KB)] = (emit(fam, d, exc), d)
            print(f"{fam}{KB}: {d['nb']} blocks, {len(exc)} excepted", file=sys.stderr, flush=True)
    if IN:
        # a lane past 128 may be near a word past the finite ones, which no input has
        cells = [pt_cell(w) for w in sorted(flagged) if w < 0x7f800000]
        emit_pt_cells(cells)
        index_in(names)
        print(f"{len(cells)} inputs checked one by one", file=sys.stderr)
        return
    assert set(hard) <= set(flagged), "a hard case escaped the lanes"
    hard_cells = []
    for w, y in sorted(hard.items()):
        yv = val(y)
        KB = binade(abs(yv))
        Ng = int(abs(yv) / Decimal(2) ** (KB - 23))
        n, Ng, kk = cell(w, lambda Ng, kk: Decimal(0), Ng, KB + 24)
        hard_cells.append((w, n, Ng, kk))
    good_cells = []
    for w in sorted(set(flagged) - set(hard)):
        x = val(w)
        KBy = binade(abs(x.ln() / LN2))
        c = 2 if KBy + 24 >= 20 else 8
        n, Ng, kk = cell(w, lambda Ng, kk: c * (Ng + 1) * Decimal(2) ** (kk - 100))
        good_cells.append((w, n, Ng, kk, c))
    emit_cells(hard_cells, good_cells)
    index(names)
    print(f"{len(hard_cells)} hard, {len(good_cells)} other inputs checked one by one", file=sys.stderr)


def index(names):
    """`Mathri.Log2.F32.CR.Cert`: every region of the certificate, with its checks."""
    mods = [names[(f, KB)][0] for f in ("Pos", "Neg") for KB in range(-24, 8)]
    out = ["/-\nGenerated by tools/gen_log2f_cert.py: every region of the binary32 log2 certificate.\n-/"]
    out += ["import Mathri.Log2.F32.CR.Cert.Cells"] + [f"import Mathri.Log2.F32.CR.Cert.{m}" for m in mods]
    out.append(f"""
namespace Mathri.Log2.F32.CR.Cert

open Mathri.LaneGeo Mathri.F32 Mathri.Log.F32.CR Mathri.Log2.F32.CR

/-- A region of the output midpoints `μ = (±q0 + 2J)·2^(k-48)` of the binade `2^(k-24)`,
`2^μ = A·2^(E0-150)·ρ^J`: its checks, and the constants `ρ = 2^(2^(k+1-48))` and
`A = 2^(±q0·2^(k-48))·2^kn/2^kp`, with `E0 + kn = 150 + kp`. -/
structure Log2OK (R : RegionS) (neg : Bool) (k q0 kp kn : ℕ) : Prop where
  ok : R.OK
  parts : R.parts ≠ []
  C : R.C = ⟨{W}, {P}, logK k, 82 - k, true⟩
  len : R.cLo.length = {L}
  cs : exp2ListOK {P} (2 ^ (k + 1)) R.cLo R.cHi = true
  r : exp2OK {P} false (2 ^ (k + {1 + L})) 0 0 R.rLo R.rHi = true
  a : exp2OK {P} neg (q0 * 2 ^ k) kp kn R.aLo R.aHi = true
  E0 : R.E0 + kn = 150 + kp
  exc : ∀ p ∈ R.exc, ∃ dd N E, R.nearOK (p.1 * 2 ^ {L} + p.2) dd N E = true ∧
    (R.nearHit (p.1 * 2 ^ {L} + p.2) dd N E = false ∨
      listed (nearWord E dd N) = true)

theorem exc_of {{R : RegionS}} {{ws : List ℕ}}
    (h : ∀ p ∈ R.exc, ∃ dd N E, R.nearOK (p.1 * 2 ^ {L} + p.2) dd N E = true ∧
      (R.nearHit (p.1 * 2 ^ {L} + p.2) dd N E = false ∨ nearWord E dd N ∈ ws))
    (hw : ws.all listed = true) :
    ∀ p ∈ R.exc, ∃ dd N E, R.nearOK (p.1 * 2 ^ {L} + p.2) dd N E = true ∧
      (R.nearHit (p.1 * 2 ^ {L} + p.2) dd N E = false ∨
        listed (nearWord E dd N) = true) := by
  intro p hp
  obtain ⟨dd, N, E, h1, h2⟩ := h p hp
  exact ⟨dd, N, E, h1, h2.imp_right (List.all_eq_true.1 hw _)⟩
""")
    for fam, neg in (("Pos", False), ("Neg", True)):
        low = fam.lower()
        ds = [names[(fam, KB)] for KB in range(-24, 8)]
        doc = "`log2 x > 0`" if not neg else "`log2 x < 0`"
        for field, f in (("region", lambda n, d: f"{n}.region"), ("q0", lambda n, d: str(d["q0"])),
                         ("kp", lambda n, d: str(d["kp"])), ("kn", lambda n, d: str(d["kn"]))):
            typ = "RegionS" if field == "region" else "ℕ"
            nm = low if field == "region" else f"{low}{field}"
            out.append(f"/-- The {field} of the region of {doc} in the output binade `2^(k-24)`, `k ≤ 31`. -/\n"
                       f"def {nm} : ℕ → {typ}")
            out += [f"  | {k} => {f(n, d)}" for k, (n, d) in enumerate(ds)]
            out.append(f"  | _ => {f(*ds[0])}\n")
        out.append(f"""/-- The regions of {doc}: their checks and their blocks. -/
theorem {low}_spec : ∀ k, k ≤ 31 →
    Log2OK ({low} k) {'true' if neg else 'false'} k ({low}q0 k) ({low}kp k) ({low}kn k) ∧
    ({low} k).nb = {lst(d['nb'] for _, d in ds)}.getD k 0""")
        for k, (n, d) in enumerate(ds):
            out.append(f"  | {k}, _ => ⟨⟨{n}.ok, by decide, rfl, rfl, {n}.cs_ok, {n}.r_ok, {n}.a_ok, rfl, "
                       f"exc_of {n}.exc_ok (by decide +kernel)⟩, rfl⟩")
        out.append("  | k + 32, h => absurd h (by omega)\n")
    out.append("end Mathri.Log2.F32.CR.Cert\n")
    path = os.path.join(ROOT, "Mathri", "Log2", "F32", "CR", "Cert.lean")
    open(path, "w", encoding="utf-8", newline="\n").write(as_module("\n".join(out), private=PRIVATE))


def index_in(names):
    """`Mathri.Log2.F32.IN.Cert`: every region of the certificate of the strict axiom."""
    mods = [names[(f, KB)][0] for f in ("Pos", "Neg") for KB in range(-24, 8)]
    out = ["/-\nGenerated by tools/gen_log2f_cert.py in: every region of the certificate of the binary32 "
           "log2's\nstrict axiom.\n-/"]
    out += ["import Mathri.Log2.F32.IN.Cert.Cells"] + [f"import Mathri.Log2.F32.IN.Cert.{m}" for m in mods]
    out.append(f"""
namespace Mathri.Log2.F32.IN.Cert

open Mathri.LaneGeo Mathri.F32 Mathri.Log.F32.CR Mathri.Log2.F32.IN

/-- A region of the output points `y = (±q0 + 2J)·2^(k-48)` of the binade `2^(k-24)`,
`2^y = A·2^(E0-150)·ρ^J`: its checks, and the constants `ρ = 2^(2^(k+1-48))` and
`A = 2^(±q0·2^(k-48))·2^kn/2^kp`, with `E0 + kn = 150 + kp`. -/
structure Log2OK (R : RegionS) (neg : Bool) (k q0 kp kn : ℕ) : Prop where
  ok : R.OK
  parts : R.parts ≠ []
  C : R.C = ⟨{W}, {P}, logK k, 82 - k, true⟩
  len : R.cLo.length = {L}
  cs : exp2ListOK {P} (2 ^ (k + 1)) R.cLo R.cHi = true
  r : exp2OK {P} false (2 ^ (k + {1 + L})) 0 0 R.rLo R.rHi = true
  a : exp2OK {P} neg (q0 * 2 ^ k) kp kn R.aLo R.aHi = true
  E0 : R.E0 + kn = 150 + kp
  exc : ∀ p ∈ R.exc, intLane neg k q0 (p.1 * 2 ^ {L} + p.2) = true ∨
    ∃ dd N E, R.nearOK (p.1 * 2 ^ {L} + p.2) dd N E = true ∧
      (R.nearHit (p.1 * 2 ^ {L} + p.2) dd N E = false ∨ listed (nearWord E dd N) = true)

theorem exc_of {{R : RegionS}} {{neg : Bool}} {{k q0 : ℕ}} {{ws : List ℕ}}
    (h : ∀ p ∈ R.exc, intLane neg k q0 (p.1 * 2 ^ {L} + p.2) = true ∨
      ∃ dd N E, R.nearOK (p.1 * 2 ^ {L} + p.2) dd N E = true ∧
        (R.nearHit (p.1 * 2 ^ {L} + p.2) dd N E = false ∨ nearWord E dd N ∈ ws))
    (hw : ws.all listed = true) :
    ∀ p ∈ R.exc, intLane neg k q0 (p.1 * 2 ^ {L} + p.2) = true ∨
      ∃ dd N E, R.nearOK (p.1 * 2 ^ {L} + p.2) dd N E = true ∧
        (R.nearHit (p.1 * 2 ^ {L} + p.2) dd N E = false ∨ listed (nearWord E dd N) = true) := by
  intro p hp
  refine (h p hp).imp_right fun ⟨dd, N, E, h1, h2⟩ => ⟨dd, N, E, h1, ?_⟩
  exact h2.imp_right (List.all_eq_true.1 hw _)
""")
    for fam, neg in (("Pos", False), ("Neg", True)):
        low = fam.lower()
        ds = [names[(fam, KB)] for KB in range(-24, 8)]
        doc = "`log2 x > 0`" if not neg else "`log2 x < 0`"
        for field, f in (("region", lambda n, d: f"{n}.region"), ("q0", lambda n, d: str(d["q0"])),
                         ("kp", lambda n, d: str(d["kp"])), ("kn", lambda n, d: str(d["kn"]))):
            typ = "RegionS" if field == "region" else "ℕ"
            nm = low if field == "region" else f"{low}{field}"
            out.append(f"/-- The {field} of the region of {doc} in the output binade `2^(k-24)`, `k ≤ 31`. -/\n"
                       f"def {nm} : ℕ → {typ}")
            out += [f"  | {k} => {f(n, d)}" for k, (n, d) in enumerate(ds)]
            out.append(f"  | _ => {f(*ds[0])}\n")
        out.append(f"""/-- The regions of {doc}: their checks and their blocks. -/
theorem {low}_spec : ∀ k, k ≤ 31 →
    Log2OK ({low} k) {'true' if neg else 'false'} k ({low}q0 k) ({low}kp k) ({low}kn k) ∧
    ({low} k).nb = {lst(d['nb'] for _, d in ds)}.getD k 0""")
        for k, (n, d) in enumerate(ds):
            out.append(f"  | {k}, _ => ⟨⟨{n}.ok, by decide, rfl, rfl, {n}.cs_ok, {n}.r_ok, {n}.a_ok, rfl, "
                       f"exc_of {n}.exc_ok (by decide +kernel)⟩, rfl⟩")
        out.append("  | k + 32, h => absurd h (by omega)\n")
    out.append("end Mathri.Log2.F32.IN.Cert\n")
    path = os.path.join(ROOT, "Mathri", "Log2", "F32", "IN", "Cert.lean")
    open(path, "w", encoding="utf-8", newline="\n").write(as_module("\n".join(out), private=PRIVATE))


main()
