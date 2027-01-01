#!/usr/bin/env python3
"""Synthesize a faithful (`p = 0`) binary32 `sin` instance for `Mathri.Sin.F32.P0.CWFn`: reduction
modulo π/2 to `hi + lo`, a sine-tail and a cosine kernel, written out as one Lean module.

Usage: synth_sinf_q.py --M 32768 --name mathri_sinf_p0_m32768
       synth_sinf_q.py --M 32768 --name mathri_sinf_p0 --full    (Payne–Hanek above M: every input)
       synth_sinf_q.py --cos ...                                  (`cos`: `Mathri.Cos.F32.P0.Fn`)

With `--cos` the program is the same with the quadrant word plus one (`cos x = sin(x + π/2)`): its
kernel needs the distance to odd multiples of π/2, half that of `2x` to odd multiples of π, so the
binade rows reach `2M` (and `2^128`) and the budget `h0` fits in half their distance.

Nothing here is trusted: every number ends up in a Lean hypothesis that the kernel checks
(`decide +kernel`, `interval`). The script checks the four budget inequalities numerically first
and refuses to write a module whose proof cannot pass.
"""
import argparse
import math
import os
import sys
from fractions import Fraction as F

import mpmath as mp
import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
from modname import instance_module, module_path  # noqa: E402

from synth_sinf import (ROOT, PI_LO, PI_HI, U, ETA, f32_word, f32_val, f32_round, up, down,  # noqa: E402
                        absdist, pow2, floor_log2, lean_q, make_binade)
from leanmod import as_module

mp.mp.prec = 256


def mpf(q):
    q = F(q)
    return mp.mpf(q.numerator) / q.denominator


def remez_abs(basis, target, B, m):
    """Minimax of `Σ c_i basis_i(x) - target(x)` on (0, B]."""
    pts = [B * mp.sin(mp.pi / 2 * (k + mp.mpf(1) / 2) / (m + 1)) for k in range(m + 1)]
    c = None
    for _ in range(40):
        A = [[b(x) for b in basis] + [(-1)**k] for k, x in enumerate(pts)]
        sol = mp.lu_solve(mp.matrix(A), mp.matrix([target(x) for x in pts]))
        c = [sol[i] for i in range(m)]
        f = lambda x: sum(ci * b(x) for ci, b in zip(c, basis)) - target(x)
        grid = [B * mp.mpf(i) / 3000 for i in range(1, 3001)]
        v = [f(x) for x in grid]
        ext = [i for i in range(len(v)) if (i == 0 or abs(v[i]) >= abs(v[i - 1])) and
               (i == len(v) - 1 or abs(v[i]) >= abs(v[i + 1]))]
        ext = sorted(ext, key=lambda i: -abs(v[i]))[:m + 1]
        new = sorted(grid[i] for i in ext)
        if len(new) == m + 1:
            pts = new
    return c


def horner_r(S, c, cs):
    return c if not cs else S * horner_r(S, cs[0], cs[1:]) + c


def horner_e(S, es, c, cs):
    if not cs:
        return mp.mpf(0)
    d, ds = cs[0], cs[1:]
    E, R = horner_e(S, es, d, ds), horner_r(S, d, ds)
    u, eta = mpf(U), mpf(ETA)
    inner = (abs(S) + es) * E + es * abs(R)
    return inner + u * (abs(S * R + c) + inner) + eta


def s_lo_err(c, cs, S, lam, er):
    """`Mathri.Kernel.sLoErr`."""
    u, eta = mpf(U), mpf(ETA)
    es = u * S + eta
    R3 = (1 + u) * (S + es) + er
    D3 = es + u * (S + es) + er
    Pa, Ea = abs(horner_r(S, c, cs)), horner_e(S, es, c, cs)
    Da = u * lam / 2 + er
    Dw = Da * (S + es) + lam * es / 2
    Wb = lam * (1 + S / 2) + Dw
    Dl = u * Wb + er
    Dv = R3 * Ea + D3 * Pa + Dl + Dw
    Tb = S * Pa + lam * (1 + S / 2)
    return Dv + u * (Tb + Dv) + er


def c_lo_err(c, cs, S, h, l):
    """`Mathri.Kernel.cLoErr`."""
    u, eta = mpf(U), mpf(ETA)
    es = u * S + eta
    DH = u * (1 + (S + es) / 2) + eta
    DLr = u * DH + eta
    Lb = DH + DLr
    D2 = es * (2 * S + es) + u * (S + es)**2 + eta
    Qr, Eq = horner_r(S, c, cs), horner_e(S, es, c, cs)
    Dq = (S**2 + D2) * Eq + D2 * abs(Qr)
    Di = u * (Lb + h * l) + eta
    Vb = S**2 * abs(Qr) + Dq + Lb + h * l + Di
    return DLr + es / 2 + (u * Vb + eta) + Dq + Di


def sinL(t):
    return 1 - t / 6 + t**2 / 120 - t**3 / 5040


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--M", type=int, required=True, help="domain |x| <= M")
    ap.add_argument("--name", required=True)
    ap.add_argument("--module", default=None, help="Lean module name (default: from --name, by tools/modname.py)")
    ap.add_argument("--sdeg", type=int, default=7, help="odd sine kernel degree")
    ap.add_argument("--cdeg", type=int, default=8, help="even cosine kernel degree")
    ap.add_argument("--N", type=int, default=6, help="Taylor order of both residuals")
    ap.add_argument("--tiny-exp", type=int, default=-12)
    ap.add_argument("--full", action="store_true",
                    help="every input: Payne–Hanek above M (a power of two), NaN for NaN/inf")
    ap.add_argument("--cos", action="store_true", help="cos in place of sin")
    args = ap.parse_args()

    M = F(args.M)
    mod = args.module or instance_module(args.name)
    lo, hi = PI_LO, PI_HI
    log = lambda *a: print(*a, file=sys.stderr)
    u, eta = U, ETA

    # constants: 2/π, and π/2 = p1 + p2 + p3 with p1 a multiple of 2^-23
    tT = pow2(args.tiny_exp)
    wT = f32_word(float(tT))
    assert f32_val(wT) == tT
    wIP, ip = f32_round(2 / mp.pi)
    wSH = 0x4B400000
    m1 = int(mp.nint(mp.pi / 2 * 2**23))
    p1 = F(m1, 2**23)
    wP2, p2 = f32_round(mp.pi / 2 - mpf(p1))
    wP3, p3 = f32_round(mp.pi / 2 - mpf(p1) - mpf(p2))
    wP1 = f32_word(float(-p1))
    assert f32_val(wP1) == -p1
    e2 = floor_log2(abs(p2)) - 23
    m2 = p2 / pow2(e2)
    assert m2.denominator == 1 and abs(m2) < 2**24 and e2 >= -149
    m2 = int(m2)
    wMH, wONE = f32_word(-0.5), f32_word(1.0)

    Kmax = math.ceil(M * abs(ip) + F(1, 2))
    assert M * abs(ip) <= 2097152 and Kmax < 2**24
    B0 = up(hi / 2 * (F(1, 2) + M * absdist(2 / hi, 2 / lo, ip)), 40)
    assert B0 + Kmax * absdist(lo / 2, hi / 2, p1) + 2 * Kmax * abs(p2) + F(1, 16) < 1
    tau = up(absdist(lo / 2, hi / 2, p1 + p2 + p3), 120)

    # distance from binary32 values to nonzero multiples of π (the even quotients)
    binade_row, binade_ok = make_binade(lo, hi)
    Emin = 1
    # (`--cos`: of `2x`, to odd multiples)
    Mr = 2 * M if args.cos else M
    rowsd = [binade_row(E) for E in range(Emin, floor_log2(Mr) + 1)]
    rows = [r for r, _ in rowsd]
    assert Mr < pow2(Emin + len(rows))
    dmin = min(d for _, d in rowsd)
    # `cos` halves the distance, which its budget feels: keep 20 bits of it, not a power of two
    delta = down(dmin, 20 - floor_log2(dmin)) if args.cos else pow2(floor_log2(dmin))
    while not all(binade_ok(r, delta) for r in rows) or pow2(Emin) + delta > lo:
        delta /= 2

    # the reduction's error terms (`redA0`, `redL0`) and the budget parameters of `sinQ_spec`
    redM = (1 + u) * (Kmax * abs(p3) + u * Kmax * abs(p2) + eta) + eta
    A0 = Kmax * tau + u * (Kmax * abs(p3) + u * Kmax * abs(p2) + eta) + eta + u * (2 * eta + redM) + eta
    L0 = (1 + u) * (2 * eta + redM) + eta
    cA, cL = u**2 * (1 + 2 * u), u * (1 + 2 * u) * (1 + u)
    dk = delta / 2 if args.cos else delta  # the distance the kernel sees
    h0 = min(tT, down((dk - A0 - L0) / (1 + cA + cL), 64))
    assert h0 > 0 and eta <= h0
    lam = up(L0 / h0 + cL, 64)
    mu = up(A0 / h0 + cA, 80)
    Bh = up((B0 + A0 + L0) / (1 - cA - cL), 40)
    lm = up(L0 + cL * Bh, 80)
    assert Bh <= F(7, 8) and lam <= 1 and lm <= 1
    log(f"Kmax = {Kmax}, δ = 2^{math.log2(delta):.0f}, A0 ~ 2^{math.log2(A0):.1f}, "
        f"L0 ~ 2^{math.log2(L0):.1f}, h0 ~ 2^{math.log2(h0):.2f}, λ ~ 2^{math.log2(lam):.2f}, Bh = {float(Bh):.8f}")
    Bm = mpf(Bh)

    if args.full:
        # Payne–Hanek above M: its own distance bound, reduction errors (`phHiLo_spec`) and budget
        e = floor_log2(M)
        assert M == pow2(e), "--full needs M a power of two"
        bmin = e + 127
        wM = f32_word(float(M))
        wCh, ch = f32_round(mp.pi / 2**63)
        wCl, cl = f32_round(mp.pi / 2**63 - mpf(ch))
        assert ch == F(13176795, 2**85) and cl == F(-6151831, 2**109)
        assert absdist(lo / 2**63, hi / 2**63, ch + cl) <= F(1, 2**110)
        kappa = hi * (2**32 + 2**24) / 2**95
        rowsd_ph = [binade_row(E) for E in range(1, 129 if args.cos else 128)]
        rows_ph = [r for r, _ in rowsd_ph]
        dmin_ph = min(d for _, d in rowsd_ph)
        delta_ph = down(dmin_ph, 20 - floor_log2(dmin_ph)) if args.cos else pow2(floor_log2(dmin_ph))
        while not all(binade_ok(r, delta_ph) for r in rows_ph) or 2 + delta_ph > lo:
            delta_ph /= 2
        A0p, L0p, cAp, cLp = F(1, 2**68) + kappa, F(1, 2**68), F(1, 2**43), F(1, 2**24) + F(1, 2**43)
        h0p = down(((delta_ph / 2 if args.cos else delta_ph) - A0p - L0p) / (1 + cAp + cLp), 64)
        assert h0p > 0 and eta <= h0p and delta_ph <= M
        lamp = up(L0p / h0p + cLp, 64)
        mup = up(A0p / h0p + cAp, 80)
        B0p = up(hi / 4 + kappa, 40)
        assert B0p + A0p + L0p <= Bh * (1 - cAp - cLp), "Payne–Hanek B0 beyond Bh"
        lmp = up(L0p + cLp * Bh, 80)
        assert lamp <= 1 and lmp <= 1 and B0p <= 1
        log(f"Payne–Hanek above 2^{e}: δ = 2^{math.log2(delta_ph):.0f}, h0 ~ 2^{math.log2(h0p):.2f}, "
            f"λ ~ 2^{math.log2(lamp):.2f}, μ ~ 2^{math.log2(mup):.2f}")

    # kernels: absolute minimax on (0, Bh], coefficients rounded to binary32
    ms, mc = (args.sdeg - 1) // 2, (args.cdeg - 2) // 2
    cs_real = remez_abs([lambda x, i=i: x**(3 + 2 * i) for i in range(ms)], lambda x: mp.sin(x) - x, Bm, ms)
    cc_real = remez_abs([lambda x, i=i: x**(4 + 2 * i) for i in range(mc)],
                        lambda x: mp.cos(x) - 1 + x**2 / 2, Bm, mc)
    sw = [f32_round(c) for c in cs_real]
    cw = [f32_round(c) for c in cc_real]
    sv, cv = [v for _, v in sw], [v for _, v in cw]
    assert all(abs(v) <= 1 for v in sv + cv)
    N = args.N
    tays = up(Bh**(2 * N + 2) / math.factorial(2 * N + 3), 100)
    tayc = up(Bh**(2 * N + 4) / math.factorial(2 * N + 4), 100)

    # residuals: oddResid / evenResid as polynomials in S
    oq = [F(0)] * (max(ms, N) + 1)
    for i, v in enumerate(sv):
        oq[i + 1] += v
    for j in range(N):
        oq[j + 1] -= F((-1)**(j + 1), math.factorial(2 * j + 3))
    eq = [F(0)] * (max(mc, N) + 2)
    for i, v in enumerate(cv):
        eq[i + 2] += v
    for j in range(N):
        eq[j + 2] -= F((-1)**(j + 2), math.factorial(2 * j + 4))
    poly = lambda cs, S: sum(mpf(c) * S**k for k, c in enumerate(cs))

    # h1: the sine is at least 1/2 above it
    lmm, mum = mpf(lm), mpf(mu)
    h1 = F(5000, 10000)
    while mpf(h1) * sinL(mpf(h1)**2) - lmm - mum * mpf(h1) < mp.mpf(1) / 2 + mp.mpf(10)**-6:
        h1 += F(1, 10000)
    assert h1 < Bh

    # the four budget checks of each path, sampled (the proof uses `interval`)
    svm, cvm = [mpf(v) for v in sv], [mpf(v) for v in cv]
    budget = mp.mpf(2)**-25

    def check(what, h0_, lam_, mu_, lm_, L0_, cL_, A0_, cA_):
        er, laml, mum_, lmm_ = mpf(ETA / h0_), mpf(lam_), mpf(mu_), mpf(lm_)
        s_tot = lambda S: (s_lo_err(svm[0], svm[1:], S, laml, er) + abs(poly(oq, S)) + mpf(tays) +
                           laml * lmm_ / 2 + laml * lmm_**2 / 6 + lmm_ * S * Bm * mp.mpf(5) / 96 + mum_)
        rel = max(s_tot(S) / (sinL(S) - laml - mum_) for S in mp.linspace(0, mpf(h1)**2, 2000)) / budget
        ab = max(h * s_tot(h**2) for h in mp.linspace(mpf(h1), Bm, 2000)) / budget
        ab2 = min(h * sinL(h**2) - lmm_ - mum_ * h for h in mp.linspace(mpf(h1), Bm, 2000))
        L0m, cLm, A0m, cAm = mpf(L0_), mpf(cL_), mpf(A0_), mpf(cA_)

        def c_tot(h):
            l = L0m + cLm * h
            return (c_lo_err(cvm[0], cvm[1:], h**2, h, l) + abs(poly(eq, h**2)) + mpf(tayc) +
                    l**2 / 2 + h * (l**3 / 6) + l * (h**3 / 6) + (A0m + cAm * h))
        co = max(c_tot(h) for h in mp.linspace(0, Bm, 2000)) / budget
        log(f"{what}: budget use (≤ 1): sine relative {float(rel):.4f}, sine absolute {float(ab):.4f}, "
            f"cosine {float(co):.4f}  (in ulp: x0.5)")
        if max(rel, ab, co) > 0.995 or ab2 < mp.mpf(1) / 2:
            log("budget fails: no module written")
            sys.exit(1)

    log(f"h1 = {float(h1)}")
    check("Cody–Waite", h0, lam, mu, lm, L0, cL, A0, cA)
    if args.full:
        check("Payne–Hanek", h0p, lamp, mup, lmp, L0p, cLp, A0p, cAp)

    # Lean module
    def qlist(xs):
        return "[" + ", ".join(lean_q(x) for x in xs) + "]"

    def rlist(xs):
        return "[" + ", ".join(f"({lean_q(x)} : ℝ)" for x in xs) + "]"

    def hexs(ws):
        return "[" + ", ".join(f"0x{w:08X}" for w in ws) + "]"

    def horner_txt(cs, var):
        out = f"({lean_q(cs[-1])} : ℝ)"
        for c in reversed(cs[:-1]):
            out = f"(({lean_q(c)} : ℝ) + {var} * {out})"
        return out

    rows_txt = ", ".join("(" + ", ".join(str(v) for v in r) + ")" for r in rows)

    def obligations(sfx, S):
        """The four `interval` obligations of a path whose budget lives in structure `S`."""
        cnum = ("(redL0Q P.Kmax P.p2 P.p3) cLQ\n      (redA0Q P.Kmax P.p2 P.p3 P.τ) cAQ" if S == "P"
                else "phL0 phcL (phA0 R.κ) phcA")
        crw = ("  rw [hA0, hL0, hcA, hcL]\n" if S == "P"
               else "  simp only [phL0, phcL, phA0, phcA, R]\n")
        return f'''set_option maxRecDepth 100000 in
theorem hrel{sfx} : ∀ S ∈ Set.Icc (0 : ℝ) (((P.h1 : ℚ) : ℝ) ^ 2),
    sTot ((P.qsc : ℚ) : ℝ) (P.qscs.map (↑)) P.Ns S {S}.lam (η / {S}.h0) P.tays {S}.lm P.Bh {S}.mu ≤
      2 ^ (-25 : ℤ) * (Mathri.Real.sinL S - {S}.lam - {S}.mu) := by
  simp only [P, {"" if S == "P" else "R, "}List.map_cons, List.map_nil]
  push_cast
  intro S hS
  unfold sTot
  rw [hoq, show (2 : ℝ) ^ (-25 : ℤ) = 1 / 33554432 by norm_num]
  simp only [sLoErr, kEs, hornerE, hornerR, u, η, Mathri.Real.sinL]
  interval

set_option maxRecDepth 100000 in
theorem habs{sfx} : ∀ h ∈ Set.Icc ((P.h1 : ℚ) : ℝ) P.Bh,
    h * sTot ((P.qsc : ℚ) : ℝ) (P.qscs.map (↑)) P.Ns (h ^ 2) {S}.lam (η / {S}.h0) P.tays {S}.lm P.Bh
      {S}.mu ≤ 2 ^ (-25 : ℤ) := by
  simp only [P, {"" if S == "P" else "R, "}List.map_cons, List.map_nil]
  push_cast
  intro h hh
  unfold sTot
  rw [hoq, show (2 : ℝ) ^ (-25 : ℤ) = 1 / 33554432 by norm_num]
  simp only [sLoErr, kEs, hornerE, hornerR, u, η]
  interval

set_option maxRecDepth 100000 in
theorem habs2{sfx} : ∀ h ∈ Set.Icc ((P.h1 : ℚ) : ℝ) P.Bh,
    1 / 2 ≤ h * Mathri.Real.sinL (h ^ 2) - {S}.lm - {S}.mu * h := by
  simp only [P{"" if S == "P" else ", R"}]
  push_cast
  intro h hh
  simp only [Mathri.Real.sinL]
  interval

set_option maxRecDepth 100000 in
theorem hnum{sfx} : ∀ h ∈ Set.Icc (0 : ℝ) P.Bh,
    cTot ((P.qcc : ℚ) : ℝ) (P.qccs.map (↑)) P.Nc h {cnum} P.tayc ≤ 2 ^ (-25 : ℤ) := by
{crw}  simp only [P, List.map_cons, List.map_nil]
  push_cast
  intro h hh
  unfold cTot
  rw [heq, show (2 : ℝ) ^ (-25 : ℤ) = 1 / 33554432 by norm_num]
  simp only [cLoErr, kEs, hornerE, hornerR, u, η]
  interval

'''

    if args.full:
        rows_ph_txt = ", ".join("(" + ", ".join(str(v) for v in r) + ")" for r in rows_ph)
        tail = f'''def R : QPHParams where
  wM := 0x{wM:08X}
  bmin := {bmin}
  wCh := 0x{wCh:08X}
  wCl := 0x{wCl:08X}
  κ := {lean_q(kappa)}
  Emin := 1
  rows := [{rows_ph_txt}]
  δ := {lean_q(delta_ph)}
  B0 := {lean_q(B0p)}
  h0 := {lean_q(h0p)}
  lam := {lean_q(lamp)}
  mu := {lean_q(mup)}
  lm := {lean_q(lmp)}

theorem R_ok : R.ok P = true := by decide +kernel
''' + (f'''
{obligations("'", "R")}/-- The certified function. -/
def fn : Mathri.IR.Fn1 := sinQFullFn P R "{args.name}"

theorem sin_spec : SinSpecFull fn.run 0 :=
  sinQFullIR_spec P R "{args.name}" P_ok R_ok pi_lo pi_hi hrel habs habs2 hnum hrel' habs' habs2'
    hnum'

def certified : CertifiedSinFull := ⟨fn, 0, "{mod}.sin_spec", sin_spec⟩
''' if not args.cos else f'''
theorem R_cos : R.cosOK = true := by decide +kernel

{obligations("'", "R")}/-- The certified function. -/
def fn : Mathri.IR.Fn1 := cosQFullFn P R "{args.name}"

theorem cos_spec : CosSpecFull fn.run 0 :=
  cosQFullIR_spec P R "{args.name}" P_ok P_cos R_ok R_cos pi_lo pi_hi hrel habs habs2 hnum hrel'
    habs' habs2' hnum'

def certified : CertifiedCosFull := ⟨fn, 0, "{mod}.cos_spec", cos_spec⟩
''')
    else:
        tail = f'''/-- The certified function. -/
def fn : Mathri.IR.Fn1 := sinQFn P "{args.name}"

theorem sin_spec : SinSpec fn.run ((P.M : ℚ) : ℝ) 0 :=
  sinQIR_spec P "{args.name}" P_ok pi_lo pi_hi hrel habs habs2 hnum

def certified : CertifiedSin := ⟨fn, P.M, 0, "{mod}.sin_spec", sin_spec⟩
''' if not args.cos else f'''/-- The certified function. -/
def fn : Mathri.IR.Fn1 := cosQFn P "{args.name}"

theorem cos_spec : CosSpec fn.run ((P.M : ℚ) : ℝ) 0 :=
  cosQIR_spec P "{args.name}" P_ok P_cos pi_lo pi_hi hrel habs habs2 hnum

def certified : CertifiedCos := ⟨fn, P.M, 0, "{mod}.cos_spec", cos_spec⟩
'''
    flag = (" --full" if args.full else "") + (" --cos" if args.cos else "")
    fname = "cos" if args.cos else "sin"
    what = (f"every binary32 input (Cody–Waite below {args.M}, Payne–Hanek above)" if args.full
            else f"`|x| ≤ {args.M}`")
    ohorn, ehorn = horner_txt(oq, "S"), horner_txt(eq, "S")
    lean = f'''/-
Generated by `tools/gen/trig/synth_sinf_q.py --M {args.M} --name {args.name}{flag}`.
Do not edit: rerun the script.

`{args.name}`: binary32 `{fname}` on {what}
within 1 ulp (faithful; FMA, reduction modulo π/2 to `hi + lo`, odd degree-{args.sdeg} sine and
even degree-{args.cdeg} cosine kernels).
-/
import Mathri.{"Cos.F32.P0.Fn" if args.cos else "Sin.F32.P0.Fn" if args.full else "Sin.F32.P0.CWFn"}
import Mathri.Real.PiBounds
import FloatLib.Tactic.Interval
import FloatLib.Tactic.Interval.Constraints

namespace {mod}

open Mathri.Sin {"Mathri.Cos " if args.cos else ""}Mathri.Kernel Mathri.F32

def P : QParams where
  wT := 0x{wT:08X}
  wIP := 0x{wIP:08X}
  wSH := 0x{wSH:08X}
  wP1 := 0x{wP1:08X}
  wP2 := 0x{wP2:08X}
  wP3 := 0x{wP3:08X}
  wMH := 0x{wMH:08X}
  wONE := 0x{wONE:08X}
  tT := {lean_q(tT)}
  ip := {lean_q(ip)}
  p1 := {lean_q(p1)}
  p2 := {lean_q(p2)}
  p3 := {lean_q(p3)}
  m1 := {m1}
  m2 := {m2}
  e2 := {e2}
  M := {lean_q(M)}
  Kmax := {Kmax}
  Emin := {Emin}
  rows := [{rows_txt}]
  lo := Mathri.Real.piLo
  hi := Mathri.Real.piHi
  δ := {lean_q(delta)}
  B0 := {lean_q(B0)}
  τ := {lean_q(tau)}
  h0 := {lean_q(h0)}
  lam := {lean_q(lam)}
  mu := {lean_q(mu)}
  Bh := {lean_q(Bh)}
  lm := {lean_q(lm)}
  h1 := {lean_q(h1)}
  tays := {lean_q(tays)}
  tayc := {lean_q(tayc)}
  sc := 0x{sw[0][0]:08X}
  scs := {hexs([w for w, _ in sw[1:]])}
  qsc := {lean_q(sv[0])}
  qscs := {qlist(sv[1:])}
  Ns := {N}
  cc := 0x{cw[0][0]:08X}
  ccs := {hexs([w for w, _ in cw[1:]])}
  qcc := {lean_q(cv[0])}
  qccs := {qlist(cv[1:])}
  Nc := {N}

theorem P_ok : P.ok = true := by decide +kernel
{"" if not args.cos else chr(10) + "theorem P_cos : P.cosOK = true := by decide +kernel" + chr(10)}
theorem pi_lo : ((P.lo : ℚ) : ℝ) < Real.pi := Mathri.Real.piLo_lt

theorem pi_hi : Real.pi < ((P.hi : ℚ) : ℝ) := Mathri.Real.lt_piHi

theorem hoq (S : ℝ) : oddResid ({lean_q(sv[0])} : ℝ) {rlist(sv[1:])} {N} S = {ohorn} := by
  simp [oddResid, hornerR, Finset.sum_range_succ, Nat.factorial]
  ring

theorem heq (S : ℝ) : evenResid ({lean_q(cv[0])} : ℝ) {rlist(cv[1:])} {N} S = {ehorn} := by
  simp [evenResid, hornerR, Finset.sum_range_succ, Nat.factorial]
  ring

theorem hA0 : redA0Q P.Kmax P.p2 P.p3 P.τ = {lean_q(A0)} := by decide +kernel
theorem hL0 : redL0Q P.Kmax P.p2 P.p3 = {lean_q(L0)} := by decide +kernel
theorem hcA : cAQ = {lean_q(cA)} := by decide +kernel
theorem hcL : cLQ = {lean_q(cL)} := by decide +kernel

{obligations('', 'P')}{tail}
end {mod}
'''
    out = module_path(mod)
    os.makedirs(os.path.dirname(out), exist_ok=True)
    with open(out, "w") as f:
        f.write(as_module(lean))
    log(f"wrote {os.path.relpath(out, ROOT)}")


if __name__ == "__main__":
    main()
