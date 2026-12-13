#!/usr/bin/env python3
"""Synthesize the kernel of the binary32 `expf_p1` computed in binary32 (`Mathri.Exp.F32.P1.Fn`),
and write `Mathri/Exp/F32/P1/Cert.lean`: the coefficient words, the `interval` certificate of the
kernel bound and the proof of the kernel's promise (`ker_ok`).

    e^r ≈ p = fma(r, fma(r, … fma(r, c6, c5) …, 1), 1)        |r| ≤ 0.3466

c2 … c6 are the relative least-squares fit of `e^r` on Chebyshev nodes of `|r| ≤ 1.002·log 2/2`
with the terms of degree 0 and 1 fixed to 1, each rounded to binary32. The bound εk is the maximum
of the proof's own error function (`Mathri.Exp.epK_rel`: `hornerE r 0 1 [1, c2, …]`, the distance to
the Taylor polynomial `eT 10 r` and its remainder `2^-36`) over `e^r` on a grid of `|r| ≤ 0.3466`,
rounded up with a margin; `interval` checks it. The reduction adds `0.347·2^-24`
(`Mathri.Exp.epFast_spec`), and the result is within `εk·2^24 + 0.347` ulp.

Usage: synth_expf32.py [--deg 6]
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
OUT = os.path.join(ROOT, "Mathri", "Exp", "F32", "P1", "Cert.lean")

U = mp.mpf(2) ** -24
ETA = mp.mpf(2) ** -150
N = 10  # Taylor terms `eT N` below degree N
TAIL = F(1, 2 ** 36)  # `eT_near`
RB = F(1733, 5000)  # the bound on |r|
RED = F(347, 1000)  # the reduction's share, in units of 2^-24


def f32(x):
    return struct.unpack('<f', struct.pack('<f', float(x)))[0]


def word(x):
    return struct.unpack('<I', struct.pack('<f', x))[0]


def fit(deg):
    """Relative least squares of `(e^r - 1 - r)/r^2` on `c2 … c_deg`, Chebyshev nodes of
    `|r| ≤ 1.002·log 2/2`."""
    n = 400
    b = mp.mpf('1.002') * mp.log(2) / 2
    xs = [b * mp.cos(mp.pi * (i + mp.mpf(1) / 2) / n) for i in range(n)]
    A = mp.matrix(n, deg - 1)
    v = mp.matrix(n, 1)
    for i, r in enumerate(xs):
        e = mp.exp(r)
        for j in range(deg - 1):
            A[i, j] = r ** (j + 2) / e
        v[i] = (e - 1 - r) / e
    c = mp.lu_solve(A.T * A, A.T * v)
    return [1.0] + [f32(c[j]) for j in range(deg - 1)]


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
    """The left side of `epK_rel`'s `hnum` over `e^r`."""
    full = [mp.mpf(1)] + [mp.mpf(c) for c in cs]
    t = mp.exp(r)
    taylor = sum(r ** i / mp.factorial(i) for i in range(N))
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
    """Horner form of `(P(r) - eT N r)/r`, `P(r) = 1 + c1·r + …`: exact rationals."""
    ds = [F(cs[i - 1]) if i <= len(cs) else F(0) for i in range(1, N)]
    ds = [d - F(1, math.factorial(i)) for i, d in zip(range(1, N), ds)]
    out = lq(ds[-1])
    for d in reversed(ds[:-1]):
        out = f"({lq(d)} + r * {out})"
    return out


KEROK = """theorem ker_ok : ∀ r : Binary32, Fin32 r → |val r| ≤ 1733 / 5000 →
    Fin32 (e2pK (cw.map fun w => (ExecFloat.Binary.ofNatBits w : Binary32)) r) ∧
      |val (e2pK (cw.map fun w => (ExecFloat.Binary.ofNatBits w : Binary32)) r) - Real.exp (val r)| ≤
        ε * Real.exp (val r) := by
  refine fun r hr h => epK_rel ?_ ?_ (fun S hS => ?_) hr h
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
    if any(abs(c) > 1 for c in cs):  # `horner_le1`
        raise SystemExit("a coefficient above 1 (`horner_le1`)")

    grid = [mpq(RB) * (mp.mpf(i) / 4000 - 1) for i in range(8001)]
    m = max(ratio(r, cs) for r in grid)
    eps = up2(m)
    print("coefficients:", ", ".join(c.hex() for c in cs))
    print(f"εk·2^24 ≤ {float(eps)} (grid maximum {float(m * 2 ** 24):.4f}): "
          f"{float(eps + RED)} ulp")
    if eps + RED > 2:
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
        if q.denominator == 1:
            dec[-1] = dec[-1].replace(f"(q := {q.numerator}/1)", f"(q := {q.numerator})")
    fmt = dict(rfls=" | ".join(["rfl"] * len(cs)),
               fins=", ".join(f"d_c{i + 1}.1" for i in range(len(cs))),
               vals=", ".join(f"d_c{i + 1}.2" for i in range(len(cs))))

    text = (f'''/-
Generated by `tools/synth_expf32.py --deg {a.deg}`.
Do not edit: rerun the script.

The kernel of the binary32 `expf_p1` (`Mathri.Exp.F32.P1.Fn`): `p ≈ e^r` of degree {a.deg} on
`|r| ≤ 0.3466`, with the relative error `εk = {eps}·2^-24` checked by `interval`.
-/
import Mathri.Exp.F32.P1.Poly
import FloatLib.Tactic.Interval

namespace Mathri.Exp.F32.P1.Cert

open Mathri.Exp Mathri.Exp2 Mathri.Kernel Mathri.F32 FloatLib.Floats Finset

/-- The coefficient words `1, c2 … c{a.deg}`. -/
def cw : List Nat := [{", ".join(f"0x{word(x):08X}" for x in cs)}]

/-! ## The constants -/

{chr(10).join(dec)}
/-! ## The certificate -/

theorem resid (r : ℝ) :
    hornerR r 1 {ls} - eT {N} r = r * {rs} := by
  simp only [hornerR, eT, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  push_cast
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem cert : ∀ r ∈ Set.Icc (-1733 / 5000 : ℝ) (1733 / 5000),
    hornerE r 0 1 {ls} + (|r * {rs}| + 1 / 2 ^ 36) ≤
      ({eps.numerator} / {eps.denominator} / 2 ^ 24) * Real.exp r := by
  simp only [hornerE, hornerR, u, η]
  interval (precision := 128) (degree := 40) (depth := 20)

/-! ## The kernel's promise -/

/-- `εk`. -/
noncomputable def ε : ℝ := {eps.numerator} / {eps.denominator} / 2 ^ 24

theorem ε_nonneg : 0 ≤ ε := by unfold ε; norm_num

/-- With the reduction's `0.347·2^-24`, within 2 ulp. -/
theorem ε_le : ε + {RED.numerator} / {RED.denominator} / 2 ^ 24 ≤ 1 / 2 ^ 23 := by unfold ε; norm_num

''' + KEROK.format(**fmt) + '''end Mathri.Exp.F32.P1.Cert
''')
    with open(OUT, 'w', encoding='utf-8', newline='\n') as f:
        f.write(as_module(text))
    print("wrote", os.path.relpath(OUT, ROOT))


if __name__ == '__main__':
    main()
