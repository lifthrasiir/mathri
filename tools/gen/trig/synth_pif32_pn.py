#!/usr/bin/env python3
"""Write the kernel certificate of one tier of the binary32 `sinpif`, `cospif`, `tanpif` on one odd
kernel (`Mathri.Pi.F32.Mod1.Fn`): `Mathri/Pi/F32/P<n>/Cert.lean`, with the coefficient words, the
`interval` check of the kernel's error (`Mathri.Pi.F32.Mod1.Kernel`) on `S = r² ∈ [0, 1/4]`, the
proof of `KOK` and the IEEE words at the special points (`spOK`, by evaluation).

    K(r) = r · P(r·r),  P(S) = c0 + c1·S + … by Horner in binary32 FMAs,  |r| ≤ 1/2

With `--nofma`, Horner takes a product and a sum per step (`Mathri.Pi.F32.Mod1.NoFma.Kernel`), and
the certificate is `Mathri/Pi/F32/P<n>/NoFma/Cert.lean`.

The coefficients come from the fit of `~/scratch` (constrained so that `K(1/2)` rounds to `1`);
they are given here as words. `--eps` is the relative bound `ε·2^24` to check: the maximum of
the proof's error function over `S` (`--check` prints it) plus a margin.

Usage: synth_pif32_pn.py --dir P2 --eps 171/50 [--split 4] [--nofma] --words 0x40490fdb,...  [--check]

`--split k` checks `S` in `k` pieces, separate theorems. `--precision` is the bits of the
`interval` arithmetic: 48 is enough for the margins here, and 3–8 times faster than 128.
"""
import argparse
import os
import struct
from fractions import Fraction as F

import mpmath as mp
import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
from leanmod import as_module

mp.mp.dps = 50

ROOT = os.path.abspath(os.path.join(__file__, '../../../..'))
U = mp.mpf(2) ** -24
ETA = mp.mpf(2) ** -150
N = 7  # Taylor terms through S^N in the residual


def wval(w):
    """The exact value of a binary32 word."""
    s, e, m = w >> 31, (w >> 23) & 0xff, w & 0x7fffff
    assert e not in (0, 0xff)
    v = F(m | 0x800000) * F(2) ** (e - 150)
    return -v if s else v


def mpq(q):
    return mp.mpf(q.numerator) / q.denominator


def ratio(cs, nf=False):
    """The maximum over `S ∈ [0, 1/4]` of `(kRnd + kTay) / (π·sinL(π²S))`, in units of `2^-24`."""
    def h_r(S, c):
        v = c[-1]
        for x in reversed(c[:-1]):
            v = S * v + x
        return v

    def h_e(S, es, c):
        if len(c) == 1:
            return mp.mpf(0)
        E, R = h_e(S, es, c[1:]), h_r(S, c[1:])
        if nf:  # hornerME: the product's rounding, then the sum's
            return ((1 + U) * ((1 + U) * ((abs(S) + es) * E + es * abs(R)) + U * abs(S * R) + ETA) +
                    U * abs(S * R + c[0]) + ETA)
        return (abs(S) + es) * E + es * abs(R) + U * (abs(S * R + c[0]) + ((abs(S) + es) * E + es * abs(R))) + ETA

    def tay(S):
        return sum((-1) ** (j + 1) * mp.pi ** (2 * j + 3) / mp.factorial(2 * j + 3) * S ** (j + 1) for j in range(N))

    rem = mp.pi ** (2 * N + 3) * mp.mpf(1 / 4) ** (N + 1) / mp.factorial(2 * N + 3)
    best = 0
    for i in range(4001):
        S = mp.mpf(i) / 16000
        es = U * S + ETA
        E, P = h_e(S, es, cs), h_r(S, cs)
        lhs = U * (abs(P) + E) + E + abs(cs[0] - mp.pi + (S * h_r(S, cs[1:]) - tay(S))) + rem
        t = mp.pi ** 2 * S
        best = max(best, lhs / (mp.pi * (1 - t / 6 + t ** 2 / 120 - t ** 3 / 5040)) / U)
    return best


def lq(q):
    return f"({q.numerator}/{q.denominator} : ℝ)" if q.denominator != 1 else f"({q.numerator} : ℝ)"


def resid(qs):
    """`c0 - π + (S·hornerR S c1 [c2, …] - piSinT N S)` with the polynomial expanded in Horner form."""
    terms = []
    for j in range(N):
        sign = '+' if j % 2 == 0 else '-'
        pj = f"Real.pi ^ {2 * j + 3} / {mp.factorial(2 * j + 3):.0f}"
        if j + 1 < len(qs):
            terms.append(f"({lq(qs[j + 1])} {sign} {pj})")
        else:
            terms.append(f"({'' if sign == '+' else '-'}{pj})")
    body = terms[-1]
    for t in reversed(terms[:-1]):
        body = f"{t} + S * ({body})"
    return f"{lq(qs[0])} - Real.pi + S * ({body})"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--dir', required=True)
    ap.add_argument('--eps', required=True)
    ap.add_argument('--words', required=True)
    ap.add_argument('--check', action='store_true')
    ap.add_argument('--split', type=int, default=1)
    ap.add_argument('--precision', type=int, default=48)
    ap.add_argument('--nofma', action='store_true')
    a = ap.parse_args()
    ws = [int(w, 16) for w in a.words.split(',')]
    qs = [wval(w) for w in ws]
    eps = F(a.eps)
    nf = a.nofma
    r = ratio([mpq(q) for q in qs], nf)
    print(f"max (kRnd + kTay)/(π·sinL) = {mp.nstr(r, 8)}·2^-24, checking {float(eps)}")
    assert r < eps, "eps below the maximum"
    if a.check:
        return
    mod = f"Mathri.Pi.F32.{a.dir}.NoFma.Cert" if nf else f"Mathri.Pi.F32.{a.dir}.Cert"
    krnd, herr, kerr, nfb = ("kRndM", "hornerME", "kK_err_nf", "true") if nf else ("kRnd", "hornerE", "kK_err", "false")
    imports = "import Mathri.Pi.F32.Mod1.Spec\nimport Mathri.Pi.F32.Mod1.NoFma.Kernel" if nf else "import Mathri.Pi.F32.Mod1.Spec"
    hdr = " --nofma" if nf else ""
    what = ",\nwithout FMA (a product and a sum per Horner step)" if nf else ""
    W = lambda w: f"0x{w:08X}"
    ob = lambda w: f"ExecFloat.Binary.ofNatBits {W(w)}"
    rem = f"Real.pi ^ {2 * N + 3} * (1 / 4) ^ {N + 1} / {mp.factorial(2 * N + 3):.0f}"
    qlist = ", ".join(lq(q) for q in qs[2:])
    ex = resid(qs)
    lhs = (f"{krnd} {lq(qs[0])} [{', '.join(lq(q) for q in qs[1:])}] S +\n"
           f"      (|{ex}| + {rem}) ≤\n"
           f"      ({eps.numerator} / {eps.denominator} / 2 ^ 24) * (Real.pi * Mathri.Real.sinL (Real.pi ^ 2 * S))")
    k = a.split
    bounds = [F(i, 4 * k) for i in range(k + 1)]
    lb = lambda q: f"({q.numerator} / {q.denominator} : ℝ)" if q.denominator != 1 else f"({q.numerator} : ℝ)"
    pcs = []
    for i in range(k):
        pcs.append(f"""set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem cert_{i} : ∀ S ∈ Set.Icc {lb(bounds[i])} {lb(bounds[i + 1])},
    {lhs} := by
  simp only [{krnd}, kEs, {herr}, hornerR, u, η, Mathri.Real.sinL]
  interval (precision := {a.precision}) (depth := 20)
""")
    steps = []
    for i in range(k - 1):
        lo = "hS.1" if i == 0 else f"h{i - 1}.le"
        steps.append(f"  rcases le_or_gt S {lb(bounds[i + 1])} with h{i} | h{i}\n  · exact cert_{i} S ⟨{lo}, h{i}⟩")
    last_lo = "hS.1" if k == 1 else f"h{k - 2}.le"
    steps.append(f"  exact cert_{k - 1} S ⟨{last_lo}, hS.2⟩")
    pcs.append(f"""theorem cert : ∀ S ∈ Set.Icc (0 : ℝ) (1 / 4),
    {lhs} := by
  intro S hS
""" + "\n".join(steps) + "\n")
    pieces = "\n".join(pcs)
    out = []
    out.append(f"""/-
Generated by `tools/gen/trig/synth_pif32_pn.py --dir {a.dir} --eps {a.eps} --split {a.split} --precision {a.precision}{hdr} --words {a.words}`.
Do not edit: rerun the script.

The kernel `K(r) = r·P(r·r)` of the binary32 `sinpif`, `cospif`, `tanpif` of
`Mathri.Pi.F32.Mod1.Fn` at this tier{what}: `P` of degree {len(qs) - 1} in `S = r²`, within
`ε = {eps}·2^-24` of `sin(πr)` (relative, plus `η`) on `|r| ≤ 1/2`, checked by `interval`; and
the IEEE words at the special points, by evaluation.
-/

{imports}
import FloatLib.Tactic.Interval

namespace {mod}

open Mathri.Pi Mathri.Pi.Mod1 Mathri.Kernel Mathri.F32 FloatLib.Floats

/-- The coefficient words, `c0 ≈ π` first. -/
def c : Nat := {W(ws[0])}
def cs : List Nat := [{", ".join(W(w) for w in ws[1:])}]

/-- `ε`. -/
noncomputable def ε : ℝ := {eps.numerator} / {eps.denominator} / 2 ^ 24
""")
    for i, (w, q) in enumerate(zip(ws, qs)):
        out.append(f"""theorem d_{i} : Fin32 ({ob(w)} : Binary32) ∧ val ({ob(w)} : Binary32) = {lq(q)} := by
  have h := Mathri.F32.of_decodes (w := {W(w)}) (q := {q.numerator}/{q.denominator}) (by decide +kernel)
  push_cast at h; exact h
""")
    out.append(f"""theorem resid (S : ℝ) :
    {lq(qs[0])} - Real.pi + (S * hornerR S {lq(qs[1])} [{qlist}] - piSinT {N} S) =
      {ex} := by
  simp only [hornerR, piSinT, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  push_cast
  ring

{pieces}
theorem ker_ok : KOK {nfb} (ExecFloat.Binary.ofNatBits c) (cs.map ExecFloat.Binary.ofNatBits) ε := by
  show KOK {nfb} ({ob(ws[0])}) ({ob(ws[1])} :: [{", ".join(ob(w) for w in ws[2:])}]) ε
  refine ⟨fun r hr h2 => ?_, by unfold ε; positivity, by unfold ε; norm_num⟩
  refine {kerr} d_0.1 d_1.1 ?_ (by rw [d_0.2]; norm_num [abs_le]) (by rw [d_1.2]; norm_num [abs_le])
    ?_ (by unfold ε; positivity) (N := {N}) ?_ hr h2
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with {" | ".join("rfl" for _ in ws[2:])}
    exacts [{", ".join(f"d_{i}.1" for i in range(2, len(ws)))}]
  · intro e he
    simp only [List.map_cons, List.map_nil, {", ".join(f"d_{i}.2" for i in range(2, len(ws)))}, List.mem_cons,
      List.not_mem_nil, or_false] at he
    rcases he with {" | ".join("rfl" for _ in ws[2:])}{" <;>" if len(ws) > 3 else ";"} norm_num [abs_le]
  · intro S hS
    have h := cert S hS
    simp only [List.map_cons, List.map_nil, {", ".join(f"d_{i}.2" for i in range(len(ws)))}]
    unfold kTay; rw [resid]; unfold ε
    convert h using 3; norm_num [Nat.factorial]

set_option maxRecDepth 100000 in
theorem sp_ok : spOK {nfb} (ExecFloat.Binary.ofNatBits c) (cs.map ExecFloat.Binary.ofNatBits) = true := by
  decide +kernel

end {mod}
""")
    text = as_module("\n".join(out), private_imports=r"FloatLib\.Tactic\.Interval")
    path = os.path.join(ROOT, "Mathri", "Pi", "F32", a.dir, *(["NoFma"] if nf else []), "Cert.lean")
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'w', encoding='utf-8', newline='\n') as f:
        f.write(text)
    print("wrote", path)


if __name__ == '__main__':
    main()
