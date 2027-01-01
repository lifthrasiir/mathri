#!/usr/bin/env python3
"""Synthesize the Horner kernels of the coarse binary32 tiers of `exp2f` and `expf` (`exp2f_p6`,
`exp2f_p16`, `expf_p6`, `expf_p16`), and write their certificates `Mathri/<Exp2|Exp>/F32/P<N>/Cert.lean`:
the coefficient words, the `interval` certificate of the kernel bound and the kernel's promise
(`ker_ok`).

    exp2f:  2^r ≈ p = fma(r, fma(r, … fma(r, c_n, c_{n-1}) …, c1), 1)        |r| ≤ 1/2
    expf:   e^r ≈ p, the same scheme                                       |r| ≤ 0.3466

c1 … c_n are the relative minimax fit (Lawson's iteration on Chebyshev nodes) with the constant
term fixed to 1, each rounded to binary32. The bound ε is the maximum of the proof's own error
function (`Mathri.Exp2.e2pKL_rel`, `Mathri.Exp.epKL_rel`: `hornerE r 0 1 [c1, …]`, the distance to
the Taylor polynomial of degree 9 and its remainder `2^-36`) over the function on a grid, rounded
up with a margin of up to 20% (as the tier allows), which keeps `interval` fast; `interval` checks it. The tier `N` must then satisfy `ε ≤ 2^(N-24)` (`exp2f`) or
`ε + 1/4000000 ≤ 2^(N-24)` (`expf`, the error of its one-term reduction), and `ε ≤ 2^-8`.

With --nofma the kernel is Horner's scheme without FMA, a rounded product and a rounded sum per
step (`Mathri.Exp2.e2pKN`, error function `hornerNE`, `Mathri.Exp2.e2pKNL_rel`,
`Mathri.Exp.epKNL_rel`), and the certificate goes to `Mathri/<Exp2|Exp>/F32/P<N>/NoFma/Cert.lean`;
for `expf` the reduction without FMA costs `2^-24` (`Mathri.Exp.epFastN_spec`) in place of
`1/4000000`.

Usage: synth_expf32_pn.py [--nofma] {exp2f,expf} N DEG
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
NT = 10  # Taylor terms below degree NT
TAIL = F(1, 2 ** 36)


def f32(x):
    return struct.unpack('<f', struct.pack('<f', float(x)))[0]


def word(x):
    return struct.unpack('<I', struct.pack('<f', x))[0]


def fit(deg, a, s, K=300, iters=300):
    """Relative minimax of `e^(s·r)` on `[-a, a]` by `1 + c1·r + … + c_deg·r^deg` (Lawson)."""
    xs = [a * mp.cos(mp.pi * (i + mp.mpf(1) / 2) / K) for i in range(K)]
    fs = [mp.exp(s * x) for x in xs]
    w = [mp.mpf(1) / K] * K
    for _ in range(iters):
        A = mp.matrix(deg, deg)
        b = mp.matrix(deg, 1)
        for x, f, wi in zip(xs, fs, w):
            row = [x ** (j + 1) / f for j in range(deg)]
            t = (f - 1) / f
            for p in range(deg):
                b[p] += wi * row[p] * t
                for q in range(deg):
                    A[p, q] += wi * row[p] * row[q]
        c = mp.lu_solve(A, b)
        cs = [c[i] for i in range(deg)]
        errs = [abs((1 + sum(cs[j] * x ** (j + 1) for j in range(deg)) - f) / f) for x, f in zip(xs, fs)]
        tot = sum(wi * e for wi, e in zip(w, errs))
        w = [wi * e / tot for wi, e in zip(w, errs)]
    return [f32(x) for x in cs]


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
    """`hornerNE S c cs` for `cs = [c, cs…]`: Horner's scheme without FMA."""
    if len(cs) == 1:
        return mp.mpf(0)
    E = h_en(S, cs[1:])
    R = h_r(S, cs[1:])
    D = abs(S) * E + (U * (abs(S * R) + abs(S) * E) + ETA)
    return D + (U * (abs(S * R + cs[0]) + D) + ETA)


def mpq(q):
    return mp.mpf(q.numerator) / q.denominator


def lq(q):
    q = F(q)
    return f"({q.numerator}/{q.denominator} : ℝ)" if q.denominator != 1 else f"({q.numerator} : ℝ)"


FAM = {
    'exp2f': dict(mod='Exp2', ns='Mathri.Exp2', a=F(1, 2), alean='1 / 2', aneg='-1 / 2',
                  s=lambda: mp.log(2), fn=lambda r: mp.mpf(2) ** r, T='e2T', tf='(2 : ℝ) ^ r',
                  tfv='(2 : ℝ) ^ val r', rel='e2pKL_rel', imp='Mathri.Exp2.F32.PnPoly',
                  tterm=lambda i: f"Real.log 2 ^ {i} / {math.factorial(i)}", red=F(0),
                  scheme='`2^r` on `|r| ≤ 1/2`'),
    'expf': dict(mod='Exp', ns='Mathri.Exp', a=F(1733, 5000), alean='1733 / 5000', aneg='-1733 / 5000',
                 s=lambda: mp.mpf(1), fn=lambda r: mp.exp(r), T='eT', tf='Real.exp r',
                 tfv='Real.exp (val r)', rel='epKL_rel', imp='Mathri.Exp.F32.PnFn',
                 tterm=lambda i: f"1 / {math.factorial(i)}", red=F(1, 4000000),
                 scheme='`e^r` on `|r| ≤ 0.3466`'),
}


def taylor(fam, r):
    s = fam['s']()
    return sum((r * s) ** i / mp.factorial(i) for i in range(NT))


def ratio(fam, r, cs, he=h_e):
    full = [mp.mpf(1)] + [mp.mpf(c) for c in cs]
    return (he(r, full) + abs(h_r(r, full) - taylor(fam, r)) + mpq(TAIL)) / fam['fn'](r)


def resid(fam, cs):
    """Horner form of `(P(r) - T(r))/r`, `P(r) = 1 + c1·r + …`, `T` the Taylor polynomial."""
    terms = []
    for i in range(1, NT):
        t = fam['tterm'](i)
        terms.append(f"{lq(cs[i - 1])} - {t}" if i <= len(cs) else f"-({t})")
    out = f"({terms[-1]})"
    for tm in reversed(terms[:-1]):
        out = f"(({tm}) + r * {out})"
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--nofma', action='store_true')
    ap.add_argument('func', choices=FAM)
    ap.add_argument('tier', type=int)
    ap.add_argument('deg', type=int)
    a = ap.parse_args()
    fam = dict(FAM[a.func])
    sub = ['NoFma'] if a.nofma else []
    if a.nofma:
        fam.update(rel={'exp2f': 'e2pKNL_rel', 'expf': 'epKNL_rel'}[a.func],
                   imp={'exp2f': 'Mathri.Exp2.F32.NoFma.PnPoly', 'expf': 'Mathri.Exp.F32.NoFma.PnFn'}[a.func])
        if a.func == 'expf':
            fam['red'] = F(1, 2 ** 24)
    he = h_en if a.nofma else h_e
    kern = 'e2pKN' if a.nofma else 'e2pK'
    hE = 'hornerNE r 1' if a.nofma else 'hornerE r 0 1'
    hEs = 'hornerNE, hornerND' if a.nofma else 'hornerE'
    out = os.path.join(ROOT, 'Mathri', fam['mod'], 'F32', f'P{a.tier}', *sub, 'Cert.lean')

    cs = fit(a.deg, mpq(fam['a']), fam['s']())
    if any(abs(c) > 2 for c in cs):
        raise SystemExit("a coefficient above 2 (`horner_le2`)")
    A = mpq(fam['a'])
    grid = [-A + 2 * A * i / 8000 for i in range(8001)]
    m = max(ratio(fam, r, cs, he) for r in grid)
    bound = F(2) ** (a.tier - 24)
    # a wide margin, up to 20%, keeps `interval` fast
    room = float((bound - fam['red']) * 2 ** 24) * 0.97
    eps = F(math.ceil(min(float(m * 2 ** 24) * 1.2, room) * 100), 100)
    if eps < F(math.ceil(float(m * 2 ** 24) * 1.002 * 100) + 2, 100):
        raise SystemExit("no room for a margin")
    print("coefficients:", ", ".join(c.hex() for c in cs))
    print(f"ε·2^24 ≤ {float(eps)} (grid maximum {float(m * 2 ** 24):.4f}); "
          f"with the reduction {float(eps + fam['red'] * 2 ** 24):.2f} ulp against 2^{a.tier} = {2 ** a.tier}")
    if eps / 2 ** 24 + fam['red'] > bound or eps / 2 ** 24 > F(1, 2 ** 8):
        raise SystemExit("the bound is above the tier")

    qs = [F(c) for c in cs]
    ls = "[" + ", ".join(lq(q) for q in qs) + "]"
    rs = resid(fam, cs)
    dec = []
    for i, x in enumerate(cs):
        q = F(x)
        dec.append(f"theorem d_c{i + 1} : Fin32 (ExecFloat.Binary.ofNatBits 0x{word(x):08X} : Binary32) ∧\n"
                   f"    val (ExecFloat.Binary.ofNatBits 0x{word(x):08X} : Binary32) = {lq(q)} := by\n"
                   f"  have h := Mathri.F32.of_decodes (w := 0x{word(x):08X}) (q := {q.numerator}/{q.denominator})"
                   f" (by decide +kernel)\n  push_cast at h; exact h\n")
    rfls = " | ".join(["rfl"] * len(cs))
    fins = ", ".join(f"d_c{i + 1}.1" for i in range(len(cs)))
    vals = ", ".join(f"d_c{i + 1}.2" for i in range(len(cs)))
    if a.func == 'exp2f':
        eps_le = (f"theorem ε_le : ε ≤ 2 ^ ({a.tier} : ℤ) * 2 ^ (-24 : ℤ) := by unfold ε; norm_num\n")
    else:
        red = '1 / 2 ^ 24' if a.nofma else '1 / 4000000'
        eps_le = (f"theorem ε_le : ε + {red} ≤ 2 ^ ({a.tier} : ℤ) * 2 ^ (-24 : ℤ) := by unfold ε; norm_num\n\n"
                  f"theorem ε_nonneg : 0 ≤ ε := by unfold ε; norm_num\n")
    ns = f"{fam['ns']}.F32.P{a.tier}{'.NoFma' if a.nofma else ''}.Cert"
    text = f'''/-
Generated by `tools/gen/exp/synth_expf32_pn.py {'--nofma ' if a.nofma else ''}{a.func} {a.tier} {a.deg}`.
Do not edit: rerun the script.

The kernel of the binary32 `{a.func}_p{a.tier}`{' without FMA' if a.nofma else ''}: `p ≈ {fam['scheme'][1:].split('`')[0]}` of degree {a.deg} on
`{fam['scheme'].split('`')[3]}` by Horner's scheme{' without FMA' if a.nofma else ''} (`Mathri.Exp2.{kern}`), with the relative error
`ε = {eps}·2^-24` checked by `interval`.
-/
import {fam['imp']}
import FloatLib.Tactic.Interval

namespace {ns}

open {'Mathri.Exp2' if a.func == 'exp2f' else 'Mathri.Exp2 Mathri.Exp'} Mathri.Kernel Mathri.F32 FloatLib.Floats Finset

/-- The coefficient words `c1 … c{a.deg}`. -/
def cw : List Nat := [{", ".join(f"0x{word(x):08X}" for x in cs)}]

/-! ## The constants -/

{chr(10).join(dec)}
/-! ## The certificate -/

theorem resid (r : ℝ) :
    hornerR r 1 {ls} - {fam['T']} {NT} r = r * {rs} := by
  simp only [hornerR, {fam['T']}, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  push_cast
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem cert : ∀ r ∈ Set.Icc ({fam['aneg']} : ℝ) ({fam['alean']}),
    {hE} {ls} + (|r * {rs}| + 1 / 2 ^ 36) ≤
      ({eps.numerator} / {eps.denominator} / 2 ^ 24) * {fam['tf']} := by
  simp only [{hEs}, hornerR, u, η]
  interval (precision := 64) (degree := 40) (depth := 20)

/-! ## The kernel's promise -/

/-- `ε`. -/
noncomputable def ε : ℝ := {eps.numerator} / {eps.denominator} / 2 ^ 24

{eps_le}
theorem ε_le8 : ε ≤ 1 / 2 ^ 8 := by unfold ε; norm_num

theorem ker_ok : ∀ r : Binary32, Fin32 r → |val r| ≤ {fam['alean']} →
    Fin32 ({kern} (cw.map fun w => (ExecFloat.Binary.ofNatBits w : Binary32)) r) ∧
      |val ({kern} (cw.map fun w => (ExecFloat.Binary.ofNatBits w : Binary32)) r) - {fam['tfv']}| ≤
        ε * {fam['tfv']} := by
  refine fun r hr h => {fam['rel']} ?_ ?_ (fun S hS => ?_) hr h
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

end {ns}
'''
    os.makedirs(os.path.dirname(out), exist_ok=True)
    with open(out, 'w', encoding='utf-8', newline='\n') as f:
        f.write(as_module(text))
    print("wrote", os.path.relpath(out, ROOT))


if __name__ == '__main__':
    main()
