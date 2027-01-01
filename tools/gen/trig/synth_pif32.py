#!/usr/bin/env python3
"""Synthesize the kernels of the binary32 `pN` `sinpif`, `cospif`, `tanpif` computed in binary32
(`Mathri.Pi.F32.PolyFn`), and write `Mathri/Pi/F32/PolyCert.lean`: the coefficient words, the
`interval` certificates of the kernel bounds and the proof of `PQKerOK`.

    sin(πr) ≈ fma(r, PH, fma(r, PL, (r·s)·Qs(s)))    s = r², |r| ≤ 1/4
    cos(πr) ≈ fma(s, Qc(s), 1)

Qs and Qc are weighted least-squares fits on S ∈ [0, 1/16], rounded to binary32. The bounds εs, εc,
εa are the maxima of the proof's own error functions (`Mathri.Pi.F32.Poly`: `sA`, `sB`, `hornerE`
and the Taylor residual through `S^N`) on a grid, rounded up with a margin; `interval` checks them.

Usage: synth_pif32.py [--ns 3] [--nc 4]
"""
import argparse
import math
import os
import struct
from fractions import Fraction as F

import mpmath as mp
import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
from leanmod import as_module

mp.mp.dps = 50

ROOT = os.path.abspath(os.path.join(__file__, '../../../..'))
OUT = os.path.join(ROOT, "Mathri", "Pi", "F32", "PolyCert.lean")

U = mp.mpf(2) ** -24
ETA = mp.mpf(2) ** -150
B = mp.mpf(1) / 16
RLO = F(1, 2 ** 39)
N = 5  # Taylor terms through S^N in the residual


def f32(x):
    return struct.unpack('<f', struct.pack('<f', float(x)))[0]


def word(x):
    return struct.unpack('<I', struct.pack('<f', x))[0]


def mpq(q):
    return mp.mpf(q.numerator) / q.denominator


def fit(fun, wgt, deg):
    n = 400
    xs = [B * (1 - mp.cos(mp.pi * (i + mp.mpf(1) / 2) / n)) / 2 for i in range(n)]
    A = mp.matrix(n, deg + 1)
    b = mp.matrix(n, 1)
    for i, S in enumerate(xs):
        for j in range(deg + 1):
            A[i, j] = S ** j / wgt(S)
        b[i] = fun(S) / wgt(S)
    c = mp.lu_solve(A.T * A, A.T * b)
    return [f32(c[j]) for j in range(deg + 1)]


def h_r(S, cs):
    v = cs[-1]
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


def kEs(S):
    return U * S + ETA


def sin_bound(S, PH, PL, sc):
    """The left side of `sinPK_rel`'s `hnum` over its right side without `εk`."""
    es = kEs(S)
    E = h_e(S, es, sc)
    R = h_r(S, sc)
    g = U * (S + es) + es
    tA = (S + g) * E + g * abs(R) + U * ((S + g) * (abs(R) + E))
    tB = (1 + U) * ETA * (E + abs(R)) + ETA
    sA = U * (abs(PH) + (1 + U) * (abs(PL) + S * abs(R) + tA)) + U * (abs(PL) + S * abs(R) + tA) + tA
    sB = U * ((1 + U) * tB + ETA) + ETA + (U * tB + ETA) + tB
    res = S * R - sum((-1) ** (j + 1) * mp.pi ** (2 * j + 3) / mp.factorial(2 * j + 3) * S ** (j + 1)
                      for j in range(N))
    tail = mp.pi ** (2 * N + 3) * B ** (N + 1) / mp.factorial(2 * N + 3)
    lhs = sA + sB / mpq(RLO) + (abs(PH + PL - mp.pi) + abs(res) + tail)
    t = mp.pi ** 2 * S
    return lhs / (mp.pi * (1 - t / 6 + t ** 2 / 120 - t ** 3 / 5040))


def cos_parts(S, cc):
    E = h_e(S, kEs(S), [mp.mpf(1)] + cc)
    R = h_r(S, cc)
    res = S * R - sum((-1) ** (j + 1) * mp.pi ** (2 * j + 2) / mp.factorial(2 * j + 2) * S ** (j + 1)
                      for j in range(N))
    tail = mp.pi ** (2 * N + 2) * B ** (N + 1) / mp.factorial(2 * N + 2)
    lhs = E + abs(res) + tail
    return lhs, lhs / (1 - mp.pi ** 2 * S / 2)


def up2(x):
    """`x·2^24` rounded up to two decimals, plus 0.02."""
    return F(math.ceil(float(x * 2 ** 24) * 100) + 2, 100)


def lq(q):
    q = F(q)
    return f"({q.numerator}/{q.denominator} : ℝ)" if q.denominator != 1 else f"({q.numerator} : ℝ)"


def resid(cs, t):
    """Horner form of `S·Q(S) - (Taylor terms through S^N)` divided by `S`."""
    terms = []
    for j in range(N):
        c = lq(F(cs[j])) if j < len(cs) else None
        sign = '+' if (-1) ** (j + 1) < 0 else '-'  # minus the Taylor term
        tt = f"Real.pi ^ {t(j)[0]} / {t(j)[1]}"
        terms.append(f"{c} {sign} {tt}" if c else f"{'' if sign == '+' else '-'}{tt}")
    out = f"({terms[-1]})"
    for tm in reversed(terms[:-1]):
        out = f"(({tm}) + S * {out})"
    return out


KEROK = """theorem ker_ok : PQKerOK ks kc εs εc εa := by
  refine pqKerOK_of (N := {N}) (M := {N}) d_PH.1 d_PL.1 (by rw [d_PH.2]; norm_num [abs_le])
    (by rw [d_PL.2]; norm_num [abs_le]) d_s0.1 ?_ d_c0.1 ?_ ?_ (by unfold εs; norm_num)
    (by unfold εc; norm_num) (by unfold εa; norm_num) (fun S hS => ?_) (fun S hS => ?_)
    (fun S hS => ?_)
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with {sc_rfl}
    exacts [{sc_fin}]
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with {cc_rfl}
    exacts [{cc_fin}]
  · simp only [List.map_cons, List.map_nil, {all_vals}]
    refine ⟨by norm_num [abs_le], ?_, by norm_num [abs_le], ?_⟩ <;>
    · intro d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with {any_rfl} <;> norm_num [abs_le]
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
    ap.add_argument('--ns', type=int, default=3)
    ap.add_argument('--nc', type=int, default=4)
    a = ap.parse_args()

    sfun = lambda S: (mp.sin(mp.pi * mp.sqrt(S)) / mp.sqrt(S) - mp.pi) / S if S > 0 else -mp.pi ** 3 / 6
    sw = lambda S: (mp.sin(mp.pi * mp.sqrt(S)) / mp.sqrt(S) if S > 0 else mp.pi) / max(S, mp.mpf(1e-30))
    cfun = lambda S: (mp.cos(mp.pi * mp.sqrt(S)) - 1) / S if S > 0 else -mp.pi ** 2 / 2
    cw = lambda S: mp.cos(mp.pi * mp.sqrt(S)) / max(S, mp.mpf(1e-30))
    sc = fit(sfun, sw, a.ns - 1)
    cc = fit(cfun, cw, a.nc - 1)
    PH = f32(math.pi)
    PL = f32(mp.pi - PH)
    if len(sc) > N or len(cc) > N:
        raise SystemExit("more coefficients than Taylor terms")
    if any(abs(c) > 8 for c in sc + cc):
        raise SystemExit("a coefficient above 8 (`horner_le8`)")

    grid = [B * i / 4000 for i in range(4001)]
    ms = max(sin_bound(S, mp.mpf(PH), mp.mpf(PL), [mp.mpf(c) for c in sc]) for S in grid)
    ca = [cos_parts(S, [mp.mpf(c) for c in cc]) for S in grid]
    ma = max(x[0] for x in ca)
    mc = max(x[1] for x in ca)
    es, ea, ec = up2(ms), up2(ma), up2(mc)
    print(f"εs·2^24 ≤ {float(es)}, εa·2^24 ≤ {float(ea)}, εc·2^24 ≤ {float(ec)}")
    print(f"sinpi, cospi: {float(max(es, ea))} ulp; tanpi: {float(es + ec + 2)} ulp")

    qs = [F(c) for c in sc]
    qc = [F(c) for c in cc]
    sin_t = lambda j: (2 * j + 3, math.factorial(2 * j + 3))
    cos_t = lambda j: (2 * j + 2, math.factorial(2 * j + 2))
    rs = resid(sc, sin_t)
    rc = resid(cc, cos_t)
    ls = lambda qq: "[" + ", ".join(lq(q) for q in qq) + "]"
    ws = lambda xs: "[" + ", ".join(f"0x{word(x):08X}" for x in xs) + "]"

    dec = []
    for name, x in [('PH', PH), ('PL', PL)] + [(f's{i}', x) for i, x in enumerate(sc)] + \
            [(f'c{i}', x) for i, x in enumerate(cc)]:
        hv = (f"  have h := Mathri.F32.of_decodes (w := 0x{word(x):08X}) (q := {F(x).numerator}/{F(x).denominator})"
              f" (by decide +kernel)")
        if len(hv) > 100:
            hv = hv.replace(" (q := ", " (q :=\n      ", 1)
        dec.append(f"theorem d_{name} : Fin32 (ExecFloat.Binary.ofNatBits 0x{word(x):08X} : Binary32) ∧\n"
                   f"    val (ExecFloat.Binary.ofNatBits 0x{word(x):08X} : Binary32) = {lq(F(x))} := by\n"
                   f"{hv}\n  push_cast at h; exact h\n")

    cs_w = lambda xs, p: "[" + ", ".join(f"ExecFloat.Binary.ofNatBits 0x{word(x):08X}" for x in xs) + "]"
    sin_tail = f"Real.pi ^ {2 * N + 3} * (1 / 16) ^ {N + 1} / {math.factorial(2 * N + 3)}"
    cos_tail = f"Real.pi ^ {2 * N + 2} * (1 / 16) ^ {N + 1} / {math.factorial(2 * N + 2)}"

    nsc, ncc = len(sc) - 1, len(cc) - 1
    fmt = dict(N=N,
               sc_rfl=" | ".join(["rfl"] * nsc), cc_rfl=" | ".join(["rfl"] * ncc),
               any_rfl=" | ".join(["rfl"] * max(nsc, ncc)),
               sc_fin=", ".join(f"d_s{i}.1" for i in range(1, len(sc))),
               cc_fin=", ".join(f"d_c{i}.1" for i in range(1, len(cc))),
               all_vals=", ".join([f"d_s{i}.2" for i in range(len(sc))] +
                                  [f"d_c{i}.2" for i in range(len(cc))]),
               sin_vals=", ".join(["d_PH.2", "d_PL.2"] + [f"d_s{i}.2" for i in range(len(sc))]),
               cos_vals=", ".join(f"d_c{i}.2" for i in range(len(cc))))

    text = (f'''/-
Generated by `tools/gen/trig/synth_pif32.py --ns {a.ns} --nc {a.nc}`.
Do not edit: rerun the script.

The kernels of the binary32 `pN` `sinpif`, `cospif`, `tanpif` (`Mathri.Pi.F32.PolyFn`): a degree-{2 * a.ns + 1}
odd `sin(πr)` and a degree-{2 * a.nc} even `cos(πr)` on `|r| ≤ 1/4`, with `εs = {es}·2^-24` (relative),
`εc = {ec}·2^-24` (relative) and `εa = {ea}·2^-24` (absolute), each checked by `interval`.
-/
import Mathri.Pi.F32.PolySpec
import Mathri.Sin.F32.OddPolyIR
import FloatLib.Tactic.Interval

namespace Mathri.Pi.F32.PolyCert

open Mathri.Pi Mathri.Kernel Mathri.F32 Mathri.IR FloatLib.Floats Finset

/-! ## The kernels -/

/-- `sin(πr)`. -/
def ks : Binary32 → Binary32 :=
  sinPK (ExecFloat.Binary.ofNatBits 0x{word(PH):08X}) (ExecFloat.Binary.ofNatBits 0x{word(PL):08X})
    (ExecFloat.Binary.ofNatBits 0x{word(sc[0]):08X}) {cs_w(sc[1:], 0)}

/-- `cos(πr)`. -/
def kc : Binary32 → Binary32 :=
  cosPK (ExecFloat.Binary.ofNatBits 0x3F800000) (ExecFloat.Binary.ofNatBits 0x{word(cc[0]):08X})
    {cs_w(cc[1:], 0)}

/-- `ks` on `r` (variable 0). -/
def ksIR {{Γ : List Ty}} : Exp (.f32 :: Γ) .f32 :=
  .note (.rem "sin(pi*r) = pi*r + r^3*Q(r^2) on |r| <= 1/4, pi in two words.") <|
  .let_ "r2" (.mul (v# 0) (v# 0))
    (.fma (v# 1) (.f32 0x{word(PH):08X})
      (.fma (v# 1) (.f32 0x{word(PL):08X})
        (.mul (.mul (v# 1) (v# 0)) (hornerIR 0x{word(sc[0]):08X} {ws(sc[1:])}))))

/-- `kc` on `r` (variable 0). -/
def kcIR {{Γ : List Ty}} : Exp (.f32 :: Γ) .f32 :=
  .note (.rem "cos(pi*r) = 1 + r^2*P(r^2), by Horner's rule.") <|
  .let_ "r2" (.mul (v# 0) (v# 0)) (hornerIR 0x3F800000 {ws(cc)})

theorem ksIR_ok : PKerIR ksIR ks := by
  intro Γ r ρ
  simp only [ksIR, Exp.evalP, Env.get, hornerIR_eval]
  rfl

theorem kcIR_ok : PKerIR kcIR kc := by
  intro Γ r ρ
  simp only [kcIR, Exp.evalP, Env.get, hornerIR_eval]
  rfl

/-! ## The constants -/

{chr(10).join(dec)}
/-! ## The certificates -/

theorem sin_resid (S : ℝ) :
    S * hornerR S {lq(qs[0])} {ls(qs[1:])} - piSinT {N} S = S * {rs} := by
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
    sA {lq(F(PH))} {lq(F(PL))} {lq(qs[0])} {ls(qs[1:])} S +
      sB {lq(qs[0])} {ls(qs[1:])} S / {lq(RLO)} +
      (|{lq(F(PH))} + {lq(F(PL))} - Real.pi| + |S * {rs}| + {sin_tail}) ≤
      ({es.numerator} / {es.denominator} / 2 ^ 24) * (Real.pi * Mathri.Real.sinL (Real.pi ^ 2 * S)) := by
  simp only [sA, sB, sTA, sTB, sG, kEs, hornerE, hornerR, u, η, Mathri.Real.sinL]
  interval (precision := 128) (depth := 20)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem cos_cert_rel : ∀ S ∈ Set.Icc (0 : ℝ) (1 / 16),
    hornerE S (kEs S) 1 {ls(qc)} + (|S * {rc}| + {cos_tail}) ≤
      ({ec.numerator} / {ec.denominator} / 2 ^ 24) * (1 - Real.pi ^ 2 * S / 2) := by
  simp only [kEs, hornerE, hornerR, u, η]
  interval (precision := 128) (depth := 20)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem cos_cert_abs : ∀ S ∈ Set.Icc (0 : ℝ) (1 / 16),
    hornerE S (kEs S) 1 {ls(qc)} + (|S * {rc}| + {cos_tail}) ≤
      {es.numerator if False else ea.numerator} / {ea.denominator} / 2 ^ 24 := by
  simp only [kEs, hornerE, hornerR, u, η]
  interval (precision := 128) (depth := 20)

/-! ## The kernels' promise -/

/-- `εs`. -/
noncomputable def εs : ℝ := {es.numerator} / {es.denominator} / 2 ^ 24
/-- `εc`. -/
noncomputable def εc : ℝ := {ec.numerator} / {ec.denominator} / 2 ^ 24
/-- `εa`. -/
noncomputable def εa : ℝ := {ea.numerator} / {ea.denominator} / 2 ^ 24

''' + KEROK.format(**fmt) + '''end Mathri.Pi.F32.PolyCert
''')
    with open(OUT, 'w', encoding='utf-8') as f:
        f.write(as_module(text))
    print("wrote", os.path.relpath(OUT, ROOT))


if __name__ == '__main__':
    main()
