#!/usr/bin/env python3
"""Synthesize an FMA-free binary32 `sin` instance for `Mathri.Sin.F32.NoFma.Cut`: the Cody–Waite
path of `Mathri.Sin.Nf.sinCWNfIR` below `M` (a power of two) and `mathri_sinf_nofma` above, as one
Lean module: constants, kernel coefficients, residual polynomial, the π-distance table and the
error budget.

Usage: synth_sinf_nf.py --p 3 --M 256 --deg 9 --name mathri_sinf_p3 [--module Mathri.Sin.F32.P3.NoFma.Gen]

The three Cody–Waite constants have at most `24 - bits(Kmax)` bits, so that `kf·p` is exact
(`Mathri.Sin.Nf.NfExtra`). Nothing here is trusted: every number ends up in a Lean hypothesis that
the kernel checks (`decide +kernel`, `interval`).
"""
import argparse
import math
import os
import sys
from fractions import Fraction as F

import mpmath as mp

import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
import synth_sinf as S
from synth_sinf import (ETA, PI_HI, PI_LO, U, absdist, down, f32_round, f32_word, floor_log2,
                        lean_q, make_binade, pow2, remez, sinL, up)
from modname import instance_module, module_path
from leanmod import as_module

ROOT = os.path.abspath(os.path.join(__file__, '../../../..'))
u_, eta_ = mp.mpf(2)**-24, mp.mpf(2)**-150


def hornerME(Sv, es, c, cs):
    """`hornerME` of `Mathri.Sinh.F32.NoFma.Horner`, in mpf."""
    if not cs:
        return mp.mpf(0)
    d, ds = cs[0], cs[1:]
    E = hornerME(Sv, es, d, ds)
    R = S.horner_r(Sv, d, ds)
    mD = (abs(Sv) + es) * E + es * abs(R)
    mD1 = mD + u_ * (abs(Sv * R) + mD) + eta_
    return mD1 + u_ * (abs(Sv * R + c) + mD1) + eta_


def mk(c, cs, Sv):
    es = u_ * Sv + eta_
    E, Q = hornerME(Sv, es, c, cs), S.horner_r(Sv, c, cs)
    g = u_ * (Sv + es) + es
    alpha = Sv * E + g * (E + abs(Q))
    beta = eta_ * (E + abs(Q))
    A = (1 + u_) * ((1 + u_) * alpha + u_ * Sv * abs(Q)) + u_ * abs(1 + Sv * Q)
    B = (1 + u_) * ((1 + u_) * beta + eta_) + eta_
    return A, B


def trunc_bits(v, bits):
    """`v` rounded to `bits` significant bits: (m, g) with v ≈ m·2^g, |m| < 2^bits."""
    e = int(mp.floor(mp.log(abs(v), 2)))
    g = e - bits + 1
    m = int(mp.nint(v / mp.mpf(2)**g))
    return m, g


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--p", type=int, required=True)
    ap.add_argument("--M", type=int, required=True)
    ap.add_argument("--deg", type=int, required=True)
    ap.add_argument("--N", type=int, default=None)
    ap.add_argument("--name", required=True)
    ap.add_argument("--module", default=None)
    ap.add_argument("--tiny-exp", type=int, default=-12)
    ap.add_argument("--cos", action="store_true",
                    help="cos: `Mathri.Cos.F32.NoFma.Cut`, around the odd multiples of pi/2")
    args = ap.parse_args()
    p, M = args.p, F(args.M)
    assert M.denominator == 1 and (int(M) & (int(M) - 1)) == 0
    m = (args.deg - 1) // 2
    N = args.N if args.N is not None else max(m, 7)
    mod = args.module or instance_module(args.name).replace('.Gen', '.NoFma.Gen')
    eps = pow2(p - 24)
    lo, hi = PI_LO, PI_HI
    log = lambda *a: print(*a, file=sys.stderr)

    tT = pow2(args.tiny_exp)
    wT = f32_word(float(tT))
    wIP, ip = f32_round(1 / mp.pi)
    wSH = 0x4B400000
    kappa = up(U * (M * abs(ip)) + ETA, 64)
    A = M * abs(ip)
    ev = up(U * A + ETA + U * ((1 + U) * A + ETA + F(1, 2)) + ETA, 64)
    Kmax = math.ceil(2 * A + 1 + 2 * ev) if args.cos else math.ceil(A + F(1, 2) + kappa)
    assert M * abs(ip) <= 2097152 and abs(ip) <= F(1, 2)
    # constants with `bits` significant bits: Kmax·|m| < 2^24
    bits = 24
    while Kmax * 2**bits >= 2**24:
        bits -= 1
    rem = mp.pi
    ms, gs, ps = [], [], []
    for i in range(3):
        mi, gi = trunc_bits(rem, bits)
        assert Kmax * abs(mi) < 2**24
        pi_ = F(mi) * F(2)**gi
        ms.append(mi); gs.append(gi); ps.append(pi_)
        rem = rem - mp.mpf(pi_.numerator) / pi_.denominator
    p1, p2, p3 = ps
    wP1, wP2, wP3 = (f32_word(float(-q)) for q in ps)
    assert [S.f32_val(w) for w in (wP1, wP2, wP3)] == [-q for q in ps]
    binade_row, binade_ok = make_binade(lo, hi)
    Emin = 1
    Etop = floor_log2(2 * M if args.cos else M)
    rowsd = [binade_row(E) for E in range(Emin, Etop + 1)]
    rows = [r for r, _ in rowsd]
    assert (2 * M if args.cos else M) < pow2(Emin + len(rows))
    dmin = min(d for _, d in rowsd)
    if args.cos:
        # `Mathri.Cos.cosCWG_spec`: constants q = p/2, δ against 2x (halved below)
        q1, q2, q3 = p1 / 2, p2 / 2, p3 / 2
        wQ1, wQ2, wQ3 = (f32_word(float(-q)) for q in (q1, q2, q3))
        assert [S.f32_val(w) for w in (wQ1, wQ2, wQ3)] == [-q1, -q2, -q3]
        assert ev <= F(1, 4) and Kmax < 2**23
        m1 = q1 / F(2)**-23
        assert m1.denominator == 1
        m1 = int(m1)
        B0 = up(hi * (F(1, 2) + ev + M * absdist(1 / hi, 1 / lo, ip)), 40)
        tau1 = absdist(lo / 2, hi / 2, q1)
        assert B0 + Kmax * tau1 < 2 and tau1 <= F(1, 4)
        tau2 = absdist(lo / 2, hi / 2, q1 + q2)
        tau = absdist(lo / 2, hi / 2, q1 + q2 + q3)
        assert Kmax * tau2 <= 1 and Kmax * tau <= 1
        delta = down(dmin, 20 - floor_log2(dmin))
        while not all(binade_ok(r, delta) for r in rows) or pow2(Emin) + delta > lo:
            delta /= 2
        dc = delta / 2
        ered_exact = (U * (2 + U) + (U + 2 * (U * tau1 + ETA)) * (1 + U)**2 +
                      ((1 + U) * (U * Kmax * tau2 + Kmax * tau + ETA) + ETA) / dc)
    else:
        m1 = p1 / F(2)**-22
        assert m1.denominator == 1
        m1 = int(m1)
        B0 = up(hi * (F(1, 2) + kappa + M * absdist(1 / hi, 1 / lo, ip)), 40)
        assert B0 + Kmax * absdist(lo, hi, p1) < 2
        tau2 = absdist(lo, hi, p1 + p2)
        tau = absdist(lo, hi, p1 + p2 + p3)
        assert Kmax * tau2 <= 1 and Kmax * tau <= 1
        delta = pow2(floor_log2(dmin))
        while not all(binade_ok(r, delta) for r in rows) or pow2(Emin) + delta > lo:
            delta /= 2
        assert delta <= tT
        dc = delta
        ered_exact = U * (2 + U) + ((1 + U) * (U * Kmax * tau2 + Kmax * tau + ETA) + ETA) / dc
    log(f"Kmax = {Kmax}, {bits}-bit constants, min distance ≥ 2^{math.log2(dmin):.2f}, "
        f"δ = 2^{math.log2(delta):.1f}")
    ered = up(ered_exact, 64)
    rlo = down(dc * (1 - ered), 64)
    B = up(B0 * (1 + ered), 40)
    assert B <= 4 and B**2 <= 16 and B0**2 <= 42
    t0 = B0**2
    lmin = 1 - t0 / 6 + t0**2 / 120 - t0**3 / 5040
    log(f"B0 = {float(B0):.10f}, B = {float(B):.10f}, εred ~ 2^{math.log2(ered):.3f}, Lmin = {float(lmin):.5f}")

    Bm = mp.mpf(B.numerator) / B.denominator
    creal = remez(Bm, m)
    cw = [f32_round(ci) for ci in creal]
    cwords = [w for w, _ in cw]
    cvals = [v for _, v in cw]
    assert all(abs(v) <= 1 for v in cvals) and m - 1 <= 18
    nq = max(m, N) + 1
    q = [F(0)] * nq
    for j, v in enumerate(cvals):
        q[j + 1] += v
    for j in range(N):
        q[j + 1] -= F((-1)**(j + 1), math.factorial(2 * j + 3))
    BB = up(B**2, 32)
    BBs = f"{float(BB):.12g}"
    while F(BBs) < B**2:
        BBs = f"{float(F(BBs)) * (1 + 1e-11):.12g}"
    BBf = mp.mpf(F(BBs).numerator) / F(BBs).denominator
    qm = [mp.mpf(c.numerator) / c.denominator for c in q]
    qpoly = lambda t: sum(c * t**k for k, c in enumerate(qm))
    tay = up(B**(2 * N + 2) / math.factorial(2 * N + 3), 80)
    taym = mp.mpf(tay.numerator) / tay.denominator
    cm = [mp.mpf(v.numerator) / v.denominator for v in cvals]
    rlom = mp.mpf(rlo.numerator) / rlo.denominator

    def ratio_at(t):
        A, Bk = mk(cm[0], cm[1:], t)
        return (A + Bk / rlom + abs(qpoly(t)) + taym) / sinL(t)
    ratio = max(ratio_at(t) for t in mp.linspace(0, BBf, 4000))
    eks = f"{float(ratio * (1 + 2e-3)):.6e}"
    ek = F(eks)
    total = ek + (1 + ek) * ered / lmin
    log(f"εk ≈ 2^{math.log2(ek):.3f}; total relative ≈ 2^{math.log2(total):.3f} vs ε = 2^{p - 24}")
    if total > eps:
        log("budget fails: no module written")
        sys.exit(1)
    assert args.cos or tT**2 / 6 <= eps * (1 - tT**2 / 6)

    def qlist(xs):
        return "[" + ", ".join(lean_q(x) for x in xs) + "]"

    def hexs(ws):
        return "[" + ", ".join(f"0x{w:08X}" for w in ws) + "]"

    deg_list = ", ".join(f"({lean_q(v)} : ℝ)" for v in cvals[1:])
    qhorner = f"({lean_q(q[-1])} : ℝ)"
    for c in reversed(q[:-1]):
        qhorner = f"({lean_q(c)} : ℝ) + S * ({qhorner})" if c != 0 else f"S * ({qhorner})"
    rows_lean = ", ".join("(" + ", ".join(str(v) for v in r) + ")" for r in rows)
    wM = f32_word(float(M))
    flag = " --cos" if args.cos else ""
    lean = f'''/-
Generated by `tools/gen/trig/synth_sinf_nf.py --p {p} --M {args.M} --deg {args.deg} --name {args.name}{flag}`.
Do not edit: rerun the script.

`{args.name}`: binary32 `sin` on every binary32 input, without FMA, within 2^{p} ulp: Cody–Waite
below {args.M} (a product and a sum per step, constants of {bits} bits so that the products are exact,
odd degree-{args.deg} kernel), `mathri_sinf_nofma` above.
-/
module

public import Mathri.Sin.F32.NoFma.Cut
public import Mathri.Real.PiBounds
public import FloatLib.Tactic.Interval
public import FloatLib.Tactic.Interval.Constraints

@[expose] public section

namespace {mod}

open Mathri.Sin Mathri.Sin.Nf Mathri.Sinh.NoFma Mathri.Kernel Mathri.F32 Finset

def P : CWParams where
  wT := 0x{wT:08X}
  wIP := 0x{wIP:08X}
  wSH := 0x{wSH:08X}
  wP1 := 0x{wP1:08X}
  wP2 := 0x{wP2:08X}
  wP3 := 0x{wP3:08X}
  tT := {lean_q(tT)}
  ip := {lean_q(ip)}
  p1 := {lean_q(p1)}
  p2 := {lean_q(p2)}
  p3 := {lean_q(p3)}
  m1 := {m1}
  M := {lean_q(M)}
  Kmax := {Kmax}
  Emin := {Emin}
  rows := [{rows_lean}]
  lo := Mathri.Real.piLo
  hi := Mathri.Real.piHi
  δ := {lean_q(delta)}
  τ2 := {lean_q(tau2)}
  τ := {lean_q(tau)}
  εred := {lean_q(ered)}
  B0 := {lean_q(B0)}
  B := {lean_q(B)}
  rlo := {lean_q(rlo)}
  εk := {lean_q(ek)}
  p := {p}

def X : NfExtra where
  m1 := {ms[0]}
  g1 := {gs[0]}
  m2 := {ms[1]}
  g2 := {gs[1]}
  m3 := {ms[2]}
  g3 := {gs[2]}
  κ := {lean_q(kappa)}

def K : KParams where
  c := 0x{cwords[0]:08X}
  cs := {hexs(cwords[1:])}
  qc := {lean_q(cvals[0])}
  qcs := {qlist(cvals[1:])}
  N := {N}
  q := {qlist(q)}
  tay := {lean_q(tay)}

theorem P_ok : P.ok = true := by decide +kernel

theorem X_ok : X.ok P = true := by decide +kernel

theorem K_ok : K.ok P = true := by decide +kernel

theorem pi_lo : ((P.lo : ℚ) : ℝ) < Real.pi := Mathri.Real.piLo_lt

theorem pi_hi : Real.pi < ((P.hi : ℚ) : ℝ) := Mathri.Real.lt_piHi

theorem hB2 : ((P.B : ℚ) : ℝ) ^ 2 ≤ {BBs} := by simp only [P]; norm_num

theorem hq : ∀ t : ℝ, oddResid K.qc (K.qcs.map (↑)) K.N t = K.resid t := by
  intro t
  simp [oddResid, KParams.resid, K, hornerR, Finset.sum_range_succ, Nat.factorial]
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem safe_bound : ∀ S ∈ Set.Icc (0 : ℝ) {BBs},
    mkSafe ({lean_q(cvals[0])} : ℝ) [{deg_list}] S := by
  intro S hS
  simp only [mkSafe, mα, mγ, mQ, mE, hornerME, hornerMSafe, mD', mD, hornerR, kEs, u, η]
  and_intros <;> first | trivial | interval (precision := 80)

theorem hsafe : ∀ S ∈ Set.Icc (0 : ℝ) (((P.B : ℚ) : ℝ) ^ 2),
    mkSafe K.qc (K.qcs.map (↑)) S := by
  intro S hS
  have := safe_bound S ⟨hS.1, hS.2.trans hB2⟩
  simp only [K, List.map_cons, List.map_nil]
  push_cast
  exact this

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem num_bound : ∀ S ∈ Set.Icc (0 : ℝ) {BBs},
    mkA ({lean_q(cvals[0])} : ℝ) [{deg_list}] S +
      mkB ({lean_q(cvals[0])} : ℝ) [{deg_list}] S / ({lean_q(rlo)} : ℝ) +
      (|{qhorner}| + ({lean_q(tay)} : ℝ)) ≤
      ({eks} : ℝ) * Mathri.Real.sinL S := by
  simp only [mkA, mkB, mα, mβ, mγ, mQ, mE, hornerME, mD', mD, hornerR, kEs, u, η, Mathri.Real.sinL]
  interval (precision := 80)

theorem hnum : ∀ S ∈ Set.Icc (0 : ℝ) (((P.B : ℚ) : ℝ) ^ 2),
    mkA K.qc (K.qcs.map (↑)) S + mkB K.qc (K.qcs.map (↑)) S / P.rlo + (|K.resid S| + K.tay) ≤
      P.εk * Mathri.Real.sinL S := by
  intro S hS
  have := num_bound S ⟨hS.1, hS.2.trans hB2⟩
  have e : K.resid S = {qhorner} := by
    simp [KParams.resid, K, Finset.sum_range_succ]
    ring
  rw [e]
  simp only [K, P, List.map_cons, List.map_nil]
  push_cast
  convert this using 2; norm_num

/-- The Cody–Waite path alone. -/
theorem cw_spec : SinSpec (sinCWNfFn P K "{args.name}").run ((P.M : ℚ) : ℝ) P.p :=
  sinCWNf_spec P X K "{args.name}" P_ok X_ok K_ok pi_lo pi_hi hq hsafe hnum

/-- The certified function. -/
def fn : Mathri.IR.Fn1 := sinNfCutFn P K 0x{wM:08X} "{args.name}"

theorem sin_spec : SinSpecFull fn.run P.p :=
  sinNfCut_spec P K 0x{wM:08X} "{args.name}" cw_spec (by decide +kernel) (by norm_num) (by norm_num)
    (by simp only [Mathri.F32.wordAbs32, P]; norm_num) (by simp only [P]; norm_num)
    (sinCWNfFn_zero P K "{args.name}" P_ok) (by norm_num [P])

def certified : CertifiedSinFull := ⟨fn, P.p, "{mod}.sin_spec", sin_spec⟩

end {mod}
'''
    if args.cos:
        cw = lambda v: f"0x{v:08X}"
        pdef = "def P : CosCWParams where\n" + "".join(f"  {k} := {v}\n" for k, v in [
            ("wIP", cw(wIP)), ("wH", cw(f32_word(0.5))), ("wSH", cw(wSH)),
            ("wTWO", cw(f32_word(2.0))), ("wNONE", cw(f32_word(-1.0))),
            ("wQ1", cw(wQ1)), ("wQ2", cw(wQ2)), ("wQ3", cw(wQ3)), ("ip", lean_q(ip)),
            ("q1", lean_q(q1)), ("q2", lean_q(q2)), ("q3", lean_q(q3)), ("m1", m1),
            ("M", lean_q(M)), ("Kmax", Kmax), ("Emin", Emin), ("rows", f"[{rows_lean}]"),
            ("lo", "Mathri.Real.piLo"), ("hi", "Mathri.Real.piHi"), ("δ", lean_q(delta)),
            ("ev", lean_q(ev)), ("τ1", lean_q(tau1)), ("τ2", lean_q(tau2)), ("τ", lean_q(tau)),
            ("εred", lean_q(ered)), ("B0", lean_q(B0)), ("B", lean_q(B)), ("rlo", lean_q(rlo)),
            ("εk", lean_q(ek)), ("p", p)])
        xdef = "def X : CosNfExtra where\n" + "".join(
            f"  m{i + 1} := {ms[i]}\n  g{i + 1} := {gs[i] - 1}\n" for i in range(3))
        x0, x1 = lean.index("def P : CWParams where"), lean.index("def K : KParams where")
        lean = lean[:x0] + pdef + "\n" + xdef + "\n" + lean[x1:]
        for a_, b_ in [
                ("Mathri.Sin.F32.NoFma.Cut", "Mathri.Cos.F32.NoFma.Cut"),
                ("open Mathri.Sin Mathri.Sin.Nf", "open Mathri.Sin Mathri.Cos Mathri.Cos.Nf"),
                ("K.ok P = true", "K.okB P.B = true"),
                ("theorem cw_spec : SinSpec (sinCWNfFn", "theorem cw_spec : CosSpec (cosCWNfFn"),
                ("sinCWNf_spec P X", "cosCWNf_spec P X"),
                ("sinNfCutFn", "cosNfCutFn"), ("theorem sin_spec : SinSpecFull",
                                              "theorem cos_spec : CosSpecFull"),
                ("sinNfCut_spec", "cosNfCut_spec"), ("CertifiedSinFull", "CertifiedCosFull"),
                (".sin_spec\", sin_spec", ".cos_spec\", cos_spec"), ("binary32 `sin`",
                                                                  "binary32 `cos`"),
                ("`mathri_sinf_nofma` above", "`mathri_cosf_nofma` above")]:
            assert a_ in lean, a_
            lean = lean.replace(a_, b_)
        t0 = lean.index("    (by simp only [Mathri.F32.wordAbs32, P]")
        t1 = lean.index("def certified")
        lean = (lean[:t0] + "    (by simp only [Mathri.F32.wordAbs32, P]; norm_num) "
                "(by norm_num [P])\n\n" + lean[t1:])
    out = module_path(mod)
    os.makedirs(os.path.dirname(out), exist_ok=True)
    with open(out, "w") as f:
        f.write(as_module(lean))
    log(f"wrote {os.path.relpath(out, ROOT)}")


if __name__ == "__main__":
    main()
