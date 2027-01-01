#!/usr/bin/env python3
"""Synthesize the binary64 kernels of the FMA-free binary32 `sinpif_p1`, `cospif_p1`
(`Mathri.Pi.F32.P1.NoFma.Kernel`), and write `Mathri/Pi/F32/P1/NoFma/PolyCert.lean`: the coefficient
words, the `interval` certificates of the kernel bounds and the proof of `PQKerOK`.

    sin(πr) ≈ rnd(d·P(d·d))           d = r in binary64, |r| ≤ 1/4
    cos(πr) ≈ rnd(1 + s·Q(s))         s = d·d

P and Q are weighted least-squares fits on S ∈ [0, 1/16], rounded to binary64, evaluated by Horner's
rule with a product and a sum per step. The bounds εs, εc, εa are the maxima of the proof's own
error functions (`Mathri.Pi.F32.P1.NoFma.Kernel`: `pcKE`, `pcHE` and the Taylor residual through
`S^N`, then the rounding to binary32) on a grid, rounded up with a margin; `interval` checks them.

Usage: synth_pif32_p1nofma.py [--ns 4] [--nc 4]
"""
import argparse
import math
import os
import struct
from fractions import Fraction as F

import mpmath as mp
import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
from leanmod import as_module
from synth_pif32 import B, N, h_r, lq, resid, up2

ROOT = os.path.abspath(os.path.join(__file__, '../../../..'))
OUT = os.path.join(ROOT, "Mathri", "Pi", "F32", "P1", "NoFma", "PolyCert.lean")
U32 = mp.mpf(2) ** -24
ETA32 = mp.mpf(2) ** -150
U = mp.mpf(2) ** -53
ETA = mp.mpf(2) ** -1075
RLO = mp.mpf(2) ** -39


def word64(x):
    return struct.unpack('<Q', struct.pack('<d', x))[0]


def fit64(fun, wgt, deg):
    n = 400
    xs = [B * (1 - mp.cos(mp.pi * (i + mp.mpf(1) / 2) / n)) / 2 for i in range(n)]
    A = mp.matrix(n, deg + 1)
    b = mp.matrix(n, 1)
    for i, S in enumerate(xs):
        for j in range(deg + 1):
            A[i, j] = S ** j / wgt(S)
        b[i] = fun(S) / wgt(S)
    c = mp.lu_solve(A.T * A, A.T * b)
    return [float(c[j]) for j in range(deg + 1)]


def pc_he(S, es, cs):
    """`pcHE S es c cs` for `cs = [c, cs…]`."""
    if len(cs) == 1:
        return mp.mpf(0)
    E = pc_he(S, es, cs[1:])
    R = h_r(S, cs[1:])
    return ((1 + 2 * U) * ((1 + 2 * U) * ((abs(S) + es) * E + es * abs(R)) + 2 * U * (abs(S) * abs(R))
                           + 2 * ETA) + 2 * U * abs(S * R + cs[0]) + 2 * ETA)


def pc_es(S):
    return 2 * U * S + 2 * ETA


def sin_bound(S, sc):
    """`hsin`'s left side over `π·sinL(π²S)`: `εs - u` must exceed it."""
    E = pc_he(S, pc_es(S), sc)
    K = E + 2 * U * (abs(h_r(S, sc)) + E)
    res = S * h_r(S, sc[1:]) - sum((-1) ** (j + 1) * mp.pi ** (2 * j + 3) / mp.factorial(2 * j + 3) * S ** (j + 1)
                                   for j in range(N))
    tail = mp.pi ** (2 * N + 3) * B ** (N + 1) / mp.factorial(2 * N + 3)
    lhs = (1 + U32) * (K + 2 * ETA / RLO + abs(sc[0] - mp.pi) + abs(res) + tail) + ETA32 / RLO
    t = mp.pi ** 2 * S
    return lhs / (mp.pi * (1 - t / 6 + t ** 2 / 120 - t ** 3 / 5040))


def cos_parts(S, cc):
    E = pc_he(S, pc_es(S), [mp.mpf(1)] + cc)
    res = S * h_r(S, cc) - sum((-1) ** (j + 1) * mp.pi ** (2 * j + 2) / mp.factorial(2 * j + 2) * S ** (j + 1)
                               for j in range(N))
    tail = mp.pi ** (2 * N + 2) * B ** (N + 1) / mp.factorial(2 * N + 2)
    k = (1 + U32) * (E + abs(res) + tail) + ETA32
    return U32 + k, k / (1 - mp.pi ** 2 * S / 2)


KEROK = """theorem ker_ok : PQKerOK ks kc εs εc εa := by
  refine pqKerOK_dk (N := {N}) (M := {N}) ?_ ?_ (by unfold εs; norm_num) (by unfold εc; norm_num)
    (by unfold εa; norm_num) (fun S hS => ?_) (fun S hS => ?_) (fun S hS => ?_)
  · refine ⟨d_s0.1, by rw [d_s0.2]; norm_num [abs_le], fun d hd => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with {sc_rfl}
    {sc_each}
  · refine ⟨d_c0.1, by rw [d_c0.2]; norm_num [abs_le], fun d hd => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with {cc_rfl}
    {cc_each}
  · have h := sin_cert S hS
    simp only [List.map_cons, List.map_nil, {sin_vals}]
    rw [sin_resid]; unfold εs
    convert h using 3; norm_num [Nat.factorial]
  · have h := cos_cert_rel S hS
    simp only [List.map_cons, List.map_nil, {cos_vals}]
    rw [cos_resid]; unfold εc
    convert h using 3; norm_num [Nat.factorial]
  · have h := cos_cert_abs S hS
    simp only [List.map_cons, List.map_nil, {cos_vals}]
    rw [cos_resid]; unfold εa
    convert h using 3; norm_num [Nat.factorial]

"""


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--ns', type=int, default=4)
    ap.add_argument('--nc', type=int, default=4)
    a = ap.parse_args()

    sq = lambda S: mp.sin(mp.pi * mp.sqrt(S)) / mp.sqrt(S) if S > 0 else mp.pi
    cfun = lambda S: (mp.cos(mp.pi * mp.sqrt(S)) - 1) / S if S > 0 else -mp.pi ** 2 / 2
    sc = fit64(sq, sq, a.ns - 1)
    cc = fit64(cfun, lambda S: 1, a.nc - 1)
    if len(sc) - 1 > N or len(cc) > N:
        raise SystemExit("more coefficients than Taylor terms")
    if any(abs(c) > 16 for c in sc + cc):
        raise SystemExit("a coefficient above 16 (`PCCoeffs`)")

    grid = [B * i / 4000 for i in range(4001)]
    ms = U32 + max(sin_bound(S, [mp.mpf(c) for c in sc]) for S in grid)
    ca = [cos_parts(S, [mp.mpf(c) for c in cc]) for S in grid]
    ma = max(x[0] for x in ca)
    mc = U32 + max(x[1] for x in ca)
    es, ea, ec = up2(ms), up2(ma), up2(mc)
    print(f"εs·2^24 ≤ {float(es)}, εa·2^24 ≤ {float(ea)}, εc·2^24 ≤ {float(ec)}")
    print(f"sinpi, cospi: {float(max(es, ea))} ulp; tanpi: {float(es + ec + 2)} ulp")

    qs = [F(c) for c in sc]
    qc = [F(c) for c in cc]
    sin_t = lambda j: (2 * j + 3, math.factorial(2 * j + 3))
    cos_t = lambda j: (2 * j + 2, math.factorial(2 * j + 2))
    rs = resid(sc[1:], sin_t)
    rc = resid(cc, cos_t)
    ls = lambda qq: "[" + ", ".join(lq(q) for q in qq) + "]"
    ws = lambda xs: "[" + ", ".join(f"0x{word64(x):016X}" for x in xs) + "]"

    dec = []
    for name, x in [(f's{i}', x) for i, x in enumerate(sc)] + [(f'c{i}', x) for i, x in enumerate(cc)]:
        hv = (f"  have h := Mathri.F64.of_decodes (w := 0x{word64(x):016X}) (q := {F(x).numerator}/{F(x).denominator})"
              f" (by decide +kernel)")
        if len(hv) > 100:
            hv = hv.replace(" (q := ", " (q :=\n      ", 1)
        if len(hv.split("\n")[-1]) > 100:
            hv = hv.replace(" (by decide", "\n      (by decide", 1)
        dec.append(f"theorem d_{name} : Fin64 (ExecFloat.Binary.ofNatBits 0x{word64(x):016X} : Binary64) ∧\n"
                   f"    val (ExecFloat.Binary.ofNatBits 0x{word64(x):016X} : Binary64) =\n"
                   f"      {lq(F(x))} := by\n"
                   f"{hv}\n  push_cast at h; exact h\n")

    cs_w = lambda xs: "[" + ", ".join(f"ExecFloat.Binary.ofNatBits 0x{word64(x):016X}" for x in xs) + "]"
    sin_tail = f"Real.pi ^ {2 * N + 3} * (1 / 16) ^ {N + 1} / {math.factorial(2 * N + 3)}"
    cos_tail = f"Real.pi ^ {2 * N + 2} * (1 / 16) ^ {N + 1} / {math.factorial(2 * N + 2)}"

    def each(prefix, n):
        return "exacts [" + ", ".join(
            f"⟨d_{prefix}{i}.1, by rw [d_{prefix}{i}.2]; norm_num [abs_le]⟩" for i in range(1, n)) + "]"

    nsc, ncc = len(sc) - 1, len(cc) - 1
    fmt = dict(N=N,
               sc_rfl=" | ".join(["rfl"] * nsc), cc_rfl=" | ".join(["rfl"] * ncc),
               sc_each=each('s', len(sc)), cc_each=each('c', len(cc)),
               sin_vals=", ".join(f"d_s{i}.2" for i in range(len(sc))),
               cos_vals=", ".join(f"d_c{i}.2" for i in range(len(cc))))

    simp_c = "pcHE, pcES, hornerR, u, η, Mathri.F32.u, Mathri.F32.η, z24, z53, z150, z1075"
    simp_e = "pcKE, " + simp_c
    text = (f'''/-
Generated by `tools/gen/trig/synth_pif32_p1nofma.py --ns {a.ns} --nc {a.nc}`.
Do not edit: rerun the script.

The binary64 kernels of the FMA-free binary32 `sinpif_p1` and `cospif_p1`
(`Mathri.Pi.F32.P1.NoFma.Kernel`): a degree-{2 * a.ns - 1} odd `sin(πr)` and a degree-{2 * a.nc} even
`cos(πr)` on `|r| ≤ 1/4`, rounded to binary32, with `εs = {es}·2^-24` (relative),
`εc = {ec}·2^-24` (relative) and `εa = {ea}·2^-24` (absolute), each checked by `interval`.
-/
import Mathri.Pi.F32.P1.NoFma.Kernel
import FloatLib.Tactic.Interval

namespace Mathri.Pi.F32.P1.NoFma.PolyCert

open Mathri.Pi Mathri.Kernel Mathri.F64 Mathri.IR FloatLib.Floats Finset

/-! ## The kernels -/

/-- `sin(πr)`. -/
def ks : Binary32 → Binary32 :=
  sinDK (ExecFloat.Binary.ofNatBits 0x{word64(sc[0]):016X})
    {cs_w(sc[1:])}

/-- `cos(πr)`. -/
def kc : Binary32 → Binary32 :=
  cosDK (ExecFloat.Binary.ofNatBits 0x{word64(cc[0]):016X})
    {cs_w(cc[1:])}

/-- `ks` on `r` (variable 0). -/
def ksIR {{Γ : List Ty}} : Exp (.f32 :: Γ) .f32 :=
  .note (.rem "sin(pi*r) = r*Q(r^2) in binary64, then rounded to binary32: no FMA needed.") <|
  .let_ "rd" (.ext (v# 0)) (.let_ "r2" (.mul64 (v# 0) (v# 0))
    (.rnd (.mul64 (v# 1) (hornerDIR 0x{word64(sc[0]):016X}
      {ws(sc[1:])}))))

/-- `kc` on `r` (variable 0). -/
def kcIR {{Γ : List Ty}} : Exp (.f32 :: Γ) .f32 :=
  .note (.rem "cos(pi*r) = 1 + r^2*P(r^2), in binary64, then rounded to binary32.") <|
  .let_ "rd" (.ext (v# 0)) (.let_ "r2" (.mul64 (v# 0) (v# 0))
    (.rnd (hornerDIR 0x3FF0000000000000
      {ws(cc)})))

theorem ksIR_ok : PKerIR ksIR ks := by
  intro Γ r ρ
  simp only [ksIR, Exp.evalP, Env.get, hornerDIR_eval]
  rfl

theorem kcIR_ok : PKerIR kcIR kc := by
  intro Γ r ρ
  simp only [kcIR, Exp.evalP, Env.get, hornerDIR_eval]
  rfl

/-! ## The constants -/

{chr(10).join(dec)}
/-! ## The certificates -/

private theorem z24 : (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 := by norm_num
private theorem z53 : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
private theorem z150 : (2 : ℝ) ^ (-150 : ℤ) = 1 / 2 ^ 150 := by norm_num
private theorem z1075 : (2 : ℝ) ^ (-1075 : ℤ) = 1 / 2 ^ 1075 := by norm_num

theorem sin_resid (S : ℝ) :
    S * hornerR S {lq(qs[1])} {ls(qs[2:])} - piSinT {N} S = S * {rs} := by
  simp only [hornerR, piSinT, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  push_cast
  ring

theorem cos_resid (S : ℝ) :
    S * hornerR S {lq(qc[0])} {ls(qc[1:])} - piCosT {N} S = S * {rc} := by
  simp only [hornerR, piCosT, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  push_cast
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem sin_cert : ∀ S ∈ Set.Icc (0 : ℝ) (1 / 16),
    (1 + Mathri.F32.u) * (pcKE S {lq(qs[0])} {ls(qs[1:])} + 2 * η / (1 / 549755813888) +
        (|{lq(qs[0])} - Real.pi| + |S * {rs}| + {sin_tail})) +
      Mathri.F32.η / (1 / 549755813888) ≤
      ({es.numerator} / {es.denominator} / 2 ^ 24 - Mathri.F32.u) *
        (Real.pi * Mathri.Real.sinL (Real.pi ^ 2 * S)) := by
  simp only [{simp_e}, Mathri.Real.sinL]
  interval (precision := 128) (depth := 20)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem cos_cert_rel : ∀ S ∈ Set.Icc (0 : ℝ) (1 / 16),
    (1 + Mathri.F32.u) * (pcHE S (pcES S) 1 {ls(qc)} + (|S * {rc}| + {cos_tail})) +
      Mathri.F32.η ≤ ({ec.numerator} / {ec.denominator} / 2 ^ 24 - Mathri.F32.u) * (1 - Real.pi ^ 2 * S / 2) := by
  simp only [{simp_c}]
  interval (precision := 128) (depth := 20)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem cos_cert_abs : ∀ S ∈ Set.Icc (0 : ℝ) (1 / 16),
    Mathri.F32.u + (1 + Mathri.F32.u) * (pcHE S (pcES S) 1 {ls(qc)} + (|S * {rc}| + {cos_tail})) +
      Mathri.F32.η ≤ {ea.numerator} / {ea.denominator} / 2 ^ 24 := by
  simp only [{simp_c}]
  interval (precision := 128) (depth := 20)

/-! ## The kernels' promise -/

/-- `εs`. -/
noncomputable def εs : ℝ := {es.numerator} / {es.denominator} / 2 ^ 24
/-- `εc`. -/
noncomputable def εc : ℝ := {ec.numerator} / {ec.denominator} / 2 ^ 24
/-- `εa`. -/
noncomputable def εa : ℝ := {ea.numerator} / {ea.denominator} / 2 ^ 24

''' + KEROK.format(**fmt) + '''end Mathri.Pi.F32.P1.NoFma.PolyCert
''')
    with open(OUT, 'w', encoding='utf-8', newline='\n') as f:
        f.write(as_module(text))
    print("wrote", os.path.relpath(OUT, ROOT))


if __name__ == '__main__':
    main()
