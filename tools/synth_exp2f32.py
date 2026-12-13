#!/usr/bin/env python3
"""Synthesize the kernel of the binary32 `exp2f_p1` computed in binary32 (`Mathri.Exp2.F32.P1.Fn`),
and write `Mathri/Exp2/F32/P1/Cert.lean`: the coefficient words, the `interval` certificate of the
kernel bound and the proof of the kernel's promise (`ker_ok`).

    2^r ≈ p = fma(r, fma(r, … fma(r, c6, c5) …, c1), 1)        |r| ≤ 1/2

c1 … c6 are the relative least-squares fit of `2^r` on Chebyshev nodes of [-1/2, 1/2] with the
constant term fixed to 1, each rounded to binary32. The bound ε is the maximum of the proof's own
error function (`Mathri.Exp2.e2pK_rel`: `hornerE r 0 1 [c1, …]`, the distance to the Taylor
polynomial `e2T 10 r` and its remainder `2^-36`) over `2^r` on a grid, rounded up with a margin;
`interval` checks it.

Usage: synth_exp2f32.py [--deg 6]
"""
import argparse
import math
import os
import struct
from fractions import Fraction as F

import mpmath as mp
from leanmod import as_module

mp.mp.dps = 50

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT = os.path.join(ROOT, "Mathri", "Exp2", "F32", "P1", "Cert.lean")

U = mp.mpf(2) ** -24
ETA = mp.mpf(2) ** -150
N = 10  # Taylor terms `e2T N` below degree N
TAIL = F(1, 2 ** 36)  # `e2T_near`


def f32(x):
    return struct.unpack('<f', struct.pack('<f', float(x)))[0]


def word(x):
    return struct.unpack('<I', struct.pack('<f', x))[0]


def fit(deg):
    """Relative least squares of `(2^r - 1)/r` on `c1 … c_deg`, Chebyshev nodes of [-1/2, 1/2]."""
    n = 400
    xs = [mp.cos(mp.pi * (i + mp.mpf(1) / 2) / n) / 2 for i in range(n)]
    A = mp.matrix(n, deg)
    b = mp.matrix(n, 1)
    for i, r in enumerate(xs):
        w = mp.mpf(2) ** r
        for j in range(deg):
            A[i, j] = r ** (j + 1) / w
        b[i] = (w - 1) / w
    c = mp.lu_solve(A.T * A, A.T * b)
    return [f32(c[j]) for j in range(deg)]


def h_r(S, cs):
    v = mp.mpf(cs[-1])
    for c in reversed(cs[:-1]):
        v = S * v + c
    return v


def h_e(S, es, cs):
    """`hornerE S es c cs` for `cs = [c, cs…]`."""
    if len(cs) == 1:
        return mp.mpf(0)
    E = h_e(S, es, cs[1:])
    R = h_r(S, cs[1:])
    return (abs(S) + es) * E + es * abs(R) + U * (abs(S * R + cs[0]) + ((abs(S) + es) * E + es * abs(R))) + ETA


def ratio(r, cs):
    """The left side of `e2pK_rel`'s `hnum` over `2^r`."""
    full = [mp.mpf(1)] + [mp.mpf(c) for c in cs]
    t = mp.mpf(2) ** r
    taylor = sum((r * mp.log(2)) ** i / mp.factorial(i) for i in range(N))
    return (h_e(r, 0, full) + abs(h_r(r, full) - taylor) + mpq(TAIL)) / t


def mpq(q):
    return mp.mpf(q.numerator) / q.denominator


def up2(x):
    """`x·2^24` rounded up to two decimals, plus 0.02."""
    return F(math.ceil(float(x * 2 ** 24) * 100) + 2, 100)


def lq(q):
    q = F(q)
    return f"({q.numerator}/{q.denominator} : ℝ)" if q.denominator != 1 else f"({q.numerator} : ℝ)"


def resid(cs):
    """Horner form of `(P(r) - e2T N r)/r`, `P(r) = 1 + c1·r + …`."""
    terms = []
    for i in range(1, N):
        t = f"Real.log 2 ^ {i} / {math.factorial(i)}"
        terms.append(f"{lq(cs[i - 1])} - {t}" if i <= len(cs) else f"-({t})")
    out = f"({terms[-1]})"
    for tm in reversed(terms[:-1]):
        out = f"(({tm}) + r * {out})"
    return out


KEROK = """theorem ker_ok : ∀ r : Binary32, Fin32 r → |val r| ≤ 1 / 2 →
    Fin32 (e2pK (cw.map fun w => (ExecFloat.Binary.ofNatBits w : Binary32)) r) ∧
      |val (e2pK (cw.map fun w => (ExecFloat.Binary.ofNatBits w : Binary32)) r) - (2 : ℝ) ^ val r| ≤
        ε * (2 : ℝ) ^ val r := by
  refine fun r hr h => e2pK_rel ?_ ?_ (fun S hS => ?_) hr h
  · intro d hd
    simp only [cw, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with {rfls}
    exacts [{fins}]
  · intro d hd
    simp only [cw, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with {rfls} <;> simp only [{vals}] <;> norm_num [abs_le]
  · have h := cert S hS
    simp only [cw, List.map_cons, List.map_nil, {vals}]
    rw [resid]; unfold ε
    exact h

"""


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--deg', type=int, default=6)
    a = ap.parse_args()

    cs = fit(a.deg)
    if len(cs) >= N:
        raise SystemExit("more coefficients than Taylor terms")
    if any(abs(c) > 1 for c in cs):
        raise SystemExit("a coefficient above 1 (`horner_le1`)")

    grid = [mp.mpf(i) / 8000 - mp.mpf(1) / 2 for i in range(8001)]
    m = max(ratio(r, cs) for r in grid)
    eps = up2(m)
    print("coefficients:", ", ".join(c.hex() for c in cs))
    print(f"ε·2^24 ≤ {float(eps)} (grid maximum {float(m * 2 ** 24):.4f}): {float(eps)} ulp")
    if eps > 2:
        raise SystemExit("the bound is above 2 ulp")

    qs = [F(c) for c in cs]
    ls = "[" + ", ".join(lq(q) for q in qs) + "]"
    rs = resid(cs)
    dec = []
    for i, x in enumerate(cs):
        q = F(x)
        dec.append(f"theorem d_c{i + 1} : Fin32 (ExecFloat.Binary.ofNatBits 0x{word(x):08X} : Binary32) ∧\n"
                   f"    val (ExecFloat.Binary.ofNatBits 0x{word(x):08X} : Binary32) = {lq(q)} := by\n"
                   f"  have h := Mathri.F32.of_decodes (w := 0x{word(x):08X}) (q := {q.numerator}/{q.denominator})"
                   f" (by decide +kernel)\n  push_cast at h; exact h\n")
    fmt = dict(rfls=" | ".join(["rfl"] * len(cs)),
               fins=", ".join(f"d_c{i + 1}.1" for i in range(len(cs))),
               vals=", ".join(f"d_c{i + 1}.2" for i in range(len(cs))))

    text = (f'''/-
Generated by `tools/synth_exp2f32.py --deg {a.deg}`.
Do not edit: rerun the script.

The kernel of the binary32 `exp2f_p1` (`Mathri.Exp2.F32.P1.Fn`): `p ≈ 2^r` of degree {a.deg} on
`|r| ≤ 1/2`, with the relative error `ε = {eps}·2^-24` checked by `interval`.
-/
import Mathri.Exp2.F32.P1.Poly
import FloatLib.Tactic.Interval

namespace Mathri.Exp2.F32.P1.Cert

open Mathri.Exp2 Mathri.Kernel Mathri.F32 FloatLib.Floats Finset

/-- The coefficient words `c1 … c{a.deg}`. -/
def cw : List Nat := [{", ".join(f"0x{word(x):08X}" for x in cs)}]

/-! ## The constants -/

{chr(10).join(dec)}
/-! ## The certificate -/

theorem resid (r : ℝ) :
    hornerR r 1 {ls} - e2T {N} r = r * {rs} := by
  simp only [hornerR, e2T, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  push_cast
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem cert : ∀ r ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
    hornerE r 0 1 {ls} + (|r * {rs}| + 1 / 2 ^ 36) ≤
      ({eps.numerator} / {eps.denominator} / 2 ^ 24) * (2 : ℝ) ^ r := by
  simp only [hornerE, hornerR, u, η]
  interval (precision := 128) (degree := 40) (depth := 20)

/-! ## The kernel's promise -/

/-- `ε`. -/
noncomputable def ε : ℝ := {eps.numerator} / {eps.denominator} / 2 ^ 24

theorem ε_le : ε ≤ 1 / 2 ^ 23 := by unfold ε; norm_num

''' + KEROK.format(**fmt) + '''end Mathri.Exp2.F32.P1.Cert
''')
    with open(OUT, 'w', encoding='utf-8', newline='\n') as f:
        f.write(as_module(text))
    print("wrote", os.path.relpath(OUT, ROOT))


if __name__ == '__main__':
    main()
