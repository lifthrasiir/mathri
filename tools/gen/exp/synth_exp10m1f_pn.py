#!/usr/bin/env python3
"""Synthesize the kernel of a binary32 `exp10m1f` tier in binary32 arithmetic (`exp10m1f_p4`,
`exp10m1f_p14`) and write its certificate `Mathri/Exp10m1/F32/P<N>[/NoFma]/Cert.lean`: the
coefficient words, the `interval` certificate of the kernel bound, the kernel's promise (`ker_ok`)
and the tier's two conditions of `Mathri.Exp10m1.e10m1pF_spec` (`ok0`, `ok1`).

    10^r - 1 ≈ q = fma(r·r, P(r), r·C1)     with FMA (`Mathri.Exp2m1.e2m1K`)
    10^r - 1 ≈ q = r·r·P(r) + r·C1          without (`Mathri.Exp2m1.e2m1KN`)

on `|r| ≤ 0.15052`, `C1` the binary32 `log 10`, `P(r) = c0 + c1·r + …` by Horner's scheme.
c0 … c_deg are the relative minimax fit of `(10^r - 1 - C1·r)/r^2` (Lawson's iteration on
Chebyshev nodes), each rounded to binary32. The bound ε (relative, against `10^r - 1`) is the
maximum of the proof's own error function (`Mathri.Exp10m1.e10m1K_rel`, `e10m1KN_rel`:
`e2m1KA`/`e2m1KNA`, the distance to `hT`, `log 10·gT(r·log 10)`, and its remainder `2^-36`) over a
grid, raised by a margin of up to 20% within what the tier allows, which keeps `interval` fast.

The reduction's error Δ (`--red`: `two` 2^-26, `one` 1.8·10^-6, `nofma` 2^-26,
`Mathri.Exp10m1.e10m1Red2`, `e10m1Red1`, `e10m1RedN`) enters the condition at `n ≠ 0`. The tier
`N` must satisfy

    ε·2^24 + 9/2 ≤ 2^N                                        (n = 0: the result is q)
    Kfin ε ((1 + ε)·(D + D²) + 13η) + 2^-100 ≤ 2^(N-24)       (n ≠ 0), D = 2.31·Δ

Usage: synth_exp10m1f_pn.py [--nofma] --red {two,one,nofma} N NCOEF
"""
import argparse
import math
import os
import struct
from fractions import Fraction as F

import mpmath as mp
import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
from leanmod import as_module

mp.mp.dps = 40

ROOT = os.path.abspath(os.path.join(__file__, '../../../..'))
U = mp.mpf(2) ** -24
ETA = mp.mpf(2) ** -150
L = mp.log(10)
A = mp.mpf(3763) / 25000
NT = 10
TAIL = mp.mpf(2) ** -36
REDS = {'two': (F(1, 2 ** 26), "1 / 2 ^ 26"), 'one': (F(18, 10 ** 7), "18 / 10 ^ 7"),
        'nofma': (F(1, 2 ** 26), "1 / 2 ^ 26")}


def f32(x):
    return struct.unpack('<f', struct.pack('<f', float(x)))[0]


def word(x):
    return struct.unpack('<I', struct.pack('<f', x))[0]


C1 = f32(L)


def h(r):
    return (mp.power(10, r) - 1) / r if r != 0 else L


def fit(n, a=A, K=200, iters=200):
    """Relative minimax of `10^r - 1` on `[-a, a]` by `C1·r + r^2·(c0 + … + c_{n-1}·r^(n-1))`."""
    xs = [a * mp.cos(mp.pi * (i + mp.mpf(1) / 2) / K) for i in range(K)]
    fs = [h(x) for x in xs]
    w = [mp.mpf(1) / K] * K
    for _ in range(iters):
        M = mp.matrix(n, n)
        b = mp.matrix(n, 1)
        for x, f, wi in zip(xs, fs, w):
            row = [x ** (j + 1) / f for j in range(n)]
            rhs = (f - C1) / f
            for i in range(n):
                b[i] += wi * row[i] * rhs
                for j in range(n):
                    M[i, j] += wi * row[i] * row[j]
        c = mp.lu_solve(M, b)
        errs = [abs((C1 + sum(c[j] * x ** (j + 1) for j in range(n))) / f - 1) for x, f in zip(xs, fs)]
        s = sum(wi * e for wi, e in zip(w, errs))
        w = [wi * e / s for wi, e in zip(w, errs)]
    return [f32(c[j]) for j in range(n)]


def h_r(S, cs):
    v = mp.mpf(cs[-1])
    for c in reversed(cs[:-1]):
        v = S * v + c
    return v


def h_e(S, cs):
    """`hornerE S 0 c cs` for `cs = [c, cs…]`."""
    if len(cs) == 1:
        return mp.mpf(0)
    E = h_e(S, cs[1:])
    R = h_r(S, cs[1:])
    return abs(S) * E + U * (abs(S * R + cs[0]) + abs(S) * E) + ETA


def h_en(S, cs):
    """`hornerNE S c cs` for `cs = [c, cs…]`."""
    if len(cs) == 1:
        return mp.mpf(0)
    E = h_en(S, cs[1:])
    R = h_r(S, cs[1:])
    D = abs(S) * E + (U * (abs(S * R) + abs(S) * E) + ETA)
    return D + (U * (abs(S * R + cs[0]) + D) + ETA)


def hT(x):
    return L * sum((x * L) ** i / mp.factorial(i + 1) for i in range(NT))


def ratio(x, cs, nofma):
    PR = h_r(x, cs)
    C = mp.mpf(C1)
    if nofma:
        E = h_en(x, cs)
        KA = (U * abs(C + x * PR) + (1 + U) * ((1 + U) * (abs(x) * (U * (abs(PR) + E) + E))
                                              + U * (abs(x) * abs(PR)) + U * abs(C)))
    else:
        E = h_e(x, cs)
        KA = U * abs(C + x * PR) + (1 + U) * (abs(x) * (U * (abs(PR) + E) + E) + U * abs(C))
    return (KA + abs(C + x * PR - hT(x)) + TAIL) / (hT(x) - TAIL)


def kfin(eq, ea):
    return 2 * U + (1 + U) * (mp.mpf(143) / 100 * eq + mp.mpf(7) / 2 * ea + mp.mpf(143) / 100 * U) + U ** 2


def ok(eps, N, delta):
    e = mp.mpf(eps)
    D = mp.mpf(231) / 100 * mp.mpf(delta.numerator) / delta.denominator
    return (e * 2 ** 24 + mp.mpf(9) / 2 <= 2 ** N and e <= mp.mpf(1) / 32 and
            kfin(e, (1 + e) * (D + D ** 2) + 13 * ETA) + mp.mpf(2) ** -100 <= mp.mpf(2) ** (N - 24))


def lq(q):
    q = F(q)
    return f"({q.numerator}/{q.denominator} : ℝ)" if q.denominator != 1 else f"({q.numerator} : ℝ)"


def resid(c1, cs):
    """`C1 + x·P(x) - hT(x)` by Horner's scheme: the constant term is `C1 - log 10`, the
    coefficient of `x^(i+1)` is `c_i - (log 10)^(i+2)/(i+2)!`."""
    terms = [f"{lq(c1)} - Real.log 10"]
    for i in range(NT - 1):
        t = f"Real.log 10 ^ {i + 2} / {math.factorial(i + 2)}"
        terms.append(f"{lq(cs[i])} - {t}" if i < len(cs) else f"-({t})")
    out = f"({terms[-1]})"
    for tm in reversed(terms[:-1]):
        out = f"(({tm}) + x * {out})"
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--nofma', action='store_true')
    ap.add_argument('--red', choices=sorted(REDS), required=True)
    ap.add_argument('tier', type=int)
    ap.add_argument('ncoef', type=int)
    a = ap.parse_args()
    delta, dlean = REDS[a.red]
    sub = ['NoFma'] if a.nofma else []
    out = os.path.join(ROOT, 'Mathri', 'Exp10m1', 'F32', f'P{a.tier}', *sub, 'Cert.lean')

    cs = fit(a.ncoef)
    if any(abs(c) > 3 for c in cs):
        raise SystemExit("a coefficient above 3")
    mcs = [mp.mpf(c) for c in cs]
    m = max(ratio(-A + 2 * A * i / 4000, mcs, a.nofma) for i in range(4001))
    # the largest ε the tier allows, by bisection in units of 2^-24/100
    lo, hi = 0, 2 ** 40
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if ok(F(mid, 100) / 2 ** 24, a.tier, delta):
            lo = mid
        else:
            hi = mid - 1
    room = lo * 0.97 / 100
    eps = F(math.ceil(min(float(m * 2 ** 24) * 1.2, room) * 100), 100)
    print("coefficients:", ", ".join(c.hex() for c in cs))
    print(f"ε·2^24 ≤ {float(eps)} (grid maximum {float(m * 2 ** 24):.4f}, the tier allows {lo / 100})")
    if eps < F(math.ceil(float(m * 2 ** 24) * 1.002 * 100) + 2, 100) or not ok(eps / 2 ** 24, a.tier, delta):
        raise SystemExit("no room for the tier")

    q1 = F(C1)
    w1 = word(C1)
    qs = [F(c) for c in cs]
    ws = [word(c) for c in cs]
    ls = "[" + ", ".join(lq(q) for q in qs[1:]) + "]"
    rs = resid(q1, qs)
    dec = []
    for nm, x, w in [("d_C1", q1, w1)] + [(f"d_c{i}", x, w) for i, (x, w) in enumerate(zip(qs, ws))]:
        dec.append(f"theorem {nm} : Fin32 (ExecFloat.Binary.ofNatBits 0x{w:08X} : Binary32) ∧\n"
                   f"    val (ExecFloat.Binary.ofNatBits 0x{w:08X} : Binary32) = {lq(x)} := by\n"
                   f"  have h := Mathri.F32.of_decodes (w := 0x{w:08X}) (q := {x.numerator}/{x.denominator})"
                   f" (by decide +kernel)\n  push_cast at h; exact h\n")
    n1 = len(cs) - 1
    rfls = " | ".join(["rfl"] * n1)
    fins = ", ".join(f"d_c{i}.1" for i in range(1, len(cs)))
    vals = ", ".join(f"d_c{i}.2" for i in range(len(cs)))
    seq = " <;> " if len(cs) > 2 else "; "
    fvals = ", ".join(f"d_c{i}.2" for i in range(1, len(cs)))
    rel = 'e10m1KN_rel' if a.nofma else 'e10m1K_rel'
    KA = 'e2m1KNA' if a.nofma else 'e2m1KA'
    kern = 'e2m1KN' if a.nofma else 'e2m1K'
    c1arg = "d_C1.1 (by rw [d_C1.2]; norm_num [abs_le])"
    if a.nofma:
        pairs = ", ".join(f"⟨d_c{i}.1, by rw [d_c{i}.2]; norm_num [abs_le]⟩" for i in range(1, len(cs)))
        csarg = f"""(fun d hd => by
    simp only [cw, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with {rfls}
    exacts [{pairs}])"""
        args = f"{c1arg}\n    d_c0.1 (by rw [d_c0.2]; norm_num [abs_le])\n    {csarg}"
    else:
        finarg = f"""(fun d hd => by
    simp only [cw, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with {rfls}
    exacts [{fins}])"""
        absarg = f"""(fun d hd => by
    simp only [cw, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with {rfls}{seq}simp only [{fvals}]{seq}norm_num [abs_le])"""
        args = f"{c1arg}\n    d_c0.1 {finarg}\n    (by rw [d_c0.2]; norm_num [abs_le]) {absarg}"
    ns = f"Mathri.Exp10m1.F32.P{a.tier}{'.NoFma' if a.nofma else ''}.Cert"
    redname = {'two': 'e10m1Red2', 'one': 'e10m1Red1', 'nofma': 'e10m1RedN'}[a.red]
    text = f'''/-
Generated by `tools/gen/exp/synth_exp10m1f_pn.py {'--nofma ' if a.nofma else ''}--red {a.red} {a.tier} {a.ncoef}`.
Do not edit: rerun the script.

The kernel of the binary32 `exp10m1f_p{a.tier}`{' without FMA' if a.nofma else ''}: `q ≈ 10^r - 1` on `|r| ≤ 0.15052`,
`{'r·r·P(r) + r·C1' if a.nofma else 'fma(r·r, P(r), r·C1)'}` with `P` of degree {n1} by Horner's scheme (`Mathri.Exp2m1.{kern}`), with the
relative error `ε = {eps}·2^-24` checked by `interval`, and the tier's conditions of
`Mathri.Exp10m1.e10m1pF_spec` for the reduction `Mathri.Exp10m1.{redname}` (`Δ = {dlean}`).
-/
import Mathri.Exp10m1.F32.PnFn
import FloatLib.Tactic.Interval

namespace {ns}

open Mathri.Exp10m1 Mathri.Exp2m1 Mathri.Expm1 Mathri.Exp2 Mathri.Kernel Mathri.F32 FloatLib.Floats

/-- The coefficient words `c1 … c{n1}`. -/
def cw : List Nat := [{", ".join(f"0x{w:08X}" for w in ws[1:])}]

/-- The coefficient word `c0`. -/
def cw0 : Nat := 0x{ws[0]:08X}

/-- The word of `C1`, the binary32 `log 10`. -/
def cwL : Nat := 0x{w1:08X}

/-! ## The constants -/

{chr(10).join(dec)}
/-! ## The certificate -/

theorem resid (x : ℝ) :
    {lq(q1)} + x * hornerR x {lq(qs[0])} {ls} - hT x = {rs} := by
  simp only [hornerR, hT, gT]
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem cert : ∀ x ∈ Set.Icc (-3763 / 25000 : ℝ) (3763 / 25000),
    {KA} x {lq(q1)} {lq(qs[0])} {ls} + |{rs}| + 1 / 2 ^ 36 ≤
      ({eps.numerator} / {eps.denominator} / 2 ^ 24) * (hT x - 1 / 2 ^ 36) := by
  simp only [{KA}, {'hornerNE, hornerND' if a.nofma else 'hornerE'}, hornerR, hT, gT, u, η]
  interval (precision := 128) (degree := 40) (depth := 20)

/-! ## The kernel's promise -/

/-- `ε`. -/
noncomputable def ε : ℝ := {eps.numerator} / {eps.denominator} / 2 ^ 24

theorem ε_nonneg : 0 ≤ ε := by unfold ε; norm_num

theorem ε_le : ε ≤ 1 / 32 := by unfold ε; norm_num

theorem ok0 : ε * 2 ^ 24 + 9 / 2 ≤ (2 : ℝ) ^ ({a.tier} : ℤ) := by unfold ε; norm_num

theorem ok1 : Kfin ε ((1 + ε) * (231 / 100 * ({dlean}) + (231 / 100 * ({dlean})) ^ 2) + 13 * η) +
    1 / 2 ^ 100 ≤ (2 : ℝ) ^ ({a.tier} : ℤ) * 2 ^ (-24 : ℤ) := by
  unfold Kfin ε; norm_num [u, η]

theorem ker_ok : ∀ r : Binary32, Fin32 r → |val r| ≤ 3763 / 25000 →
    Fin32 ({kern} (ExecFloat.Binary.ofNatBits cwL) (ExecFloat.Binary.ofNatBits cw0)
      (cw.map fun w => ExecFloat.Binary.ofNatBits w) r) ∧
      |val ({kern} (ExecFloat.Binary.ofNatBits cwL) (ExecFloat.Binary.ofNatBits cw0)
        (cw.map fun w => ExecFloat.Binary.ofNatBits w) r) - ((10 : ℝ) ^ val r - 1)| ≤
        ε * |(10 : ℝ) ^ val r - 1| + 9 * η :=
  {rel} _ _ _ {args}
    ε_nonneg (fun x hx => by
      simp only [cw, List.map_cons, List.map_nil, d_C1.2, {vals}]
      rw [resid]; unfold ε
      exact cert x hx)

end {ns}
'''
    os.makedirs(os.path.dirname(out), exist_ok=True)
    with open(out, 'w', encoding='utf-8', newline='\n') as f:
        f.write(as_module(text))
    print("wrote", os.path.relpath(out, ROOT))


if __name__ == '__main__':
    main()
