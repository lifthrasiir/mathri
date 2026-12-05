#!/usr/bin/env python3
"""Synthesize a faithful (`p = 0`) binary32 `sin` instance for `Mathri.Sin.F32QInst`: reduction
modulo π/2 to `hi + lo`, a sine-tail and a cosine kernel, written out as one Lean module.

Usage: synth_sinf_q.py --M 32768 --name mathri_sinf_p0_m32768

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

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from synth_sinf import (ROOT, PI_LO, PI_HI, U, ETA, f32_word, f32_val, f32_round, up, down,  # noqa: E402
                        absdist, pow2, floor_log2, lean_q, make_binade)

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
    ap.add_argument("--module", default=None, help="Lean module name under Mathri.Gen")
    ap.add_argument("--sdeg", type=int, default=7, help="odd sine kernel degree")
    ap.add_argument("--cdeg", type=int, default=8, help="even cosine kernel degree")
    ap.add_argument("--N", type=int, default=6, help="Taylor order of both residuals")
    ap.add_argument("--tiny-exp", type=int, default=-12)
    args = ap.parse_args()

    M = F(args.M)
    mod = args.module or "".join(w.capitalize() for w in args.name.split("_"))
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
    rowsd = [binade_row(E) for E in range(Emin, floor_log2(M) + 1)]
    rows = [r for r, _ in rowsd]
    assert M < pow2(Emin + len(rows))
    dmin = min(d for _, d in rowsd)
    delta = pow2(floor_log2(dmin))
    while not all(binade_ok(r, delta) for r in rows) or pow2(Emin) + delta > lo:
        delta /= 2

    # the reduction's error terms (`redA0`, `redL0`) and the budget parameters of `sinQ_spec`
    redM = (1 + u) * (Kmax * abs(p3) + u * Kmax * abs(p2) + eta) + eta
    A0 = Kmax * tau + u * (Kmax * abs(p3) + u * Kmax * abs(p2) + eta) + eta + u * (2 * eta + redM) + eta
    L0 = (1 + u) * (2 * eta + redM) + eta
    cA, cL = u**2 * (1 + 2 * u), u * (1 + 2 * u) * (1 + u)
    h0 = min(tT, down((delta - A0 - L0) / (1 + cA + cL), 64))
    assert h0 > 0 and eta <= h0
    lam = up(L0 / h0 + cL, 64)
    mu = up(A0 / h0 + cA, 80)
    Bh = up((B0 + A0 + L0) / (1 - cA - cL), 40)
    lm = up(L0 + cL * Bh, 80)
    assert Bh <= F(7, 8) and lam <= 1 and lm <= 1
    log(f"Kmax = {Kmax}, δ = 2^{math.log2(delta):.0f}, A0 ~ 2^{math.log2(A0):.1f}, "
        f"L0 ~ 2^{math.log2(L0):.1f}, h0 ~ 2^{math.log2(h0):.2f}, λ ~ 2^{math.log2(lam):.2f}, Bh = {float(Bh):.8f}")
    Bm = mpf(Bh)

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

    # the four budget checks, sampled (the proof uses `interval`)
    er = mpf(ETA / h0)
    laml = mpf(lam)
    svm, cvm = [mpf(v) for v in sv], [mpf(v) for v in cv]
    s_tot = lambda S: (s_lo_err(svm[0], svm[1:], S, laml, er) + abs(poly(oq, S)) + mpf(tays) +
                       laml * lmm / 2 + laml * lmm**2 / 6 + lmm * S * Bm * mp.mpf(5) / 96 + mum)
    budget = mp.mpf(2)**-25
    rel = max(s_tot(S) / (sinL(S) - laml - mum) for S in mp.linspace(0, mpf(h1)**2, 2000)) / budget
    ab = max(h * s_tot(h**2) for h in mp.linspace(mpf(h1), Bm, 2000)) / budget
    L0m, cLm, A0m, cAm = mpf(L0), mpf(cL), mpf(A0), mpf(cA)

    def c_tot(h):
        l = L0m + cLm * h
        return (c_lo_err(cvm[0], cvm[1:], h**2, h, l) + abs(poly(eq, h**2)) + mpf(tayc) + l**2 / 2 +
                h * (l**3 / 6) + l * (h**3 / 6) + (A0m + cAm * h))
    co = max(c_tot(h) for h in mp.linspace(0, Bm, 2000)) / budget
    log(f"h1 = {float(h1)}; budget use (≤ 1): sine relative {float(rel):.4f}, sine absolute {float(ab):.4f}, "
        f"cosine {float(co):.4f}  (in ulp: x0.5)")
    if max(rel, ab, co) > 0.995:
        log("budget fails: no module written")
        sys.exit(1)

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
    ohorn, ehorn = horner_txt(oq, "S"), horner_txt(eq, "S")
    lean = f'''/-
Generated by `tools/synth_sinf_q.py --M {args.M} --name {args.name}`.
Do not edit: rerun the script.

`{args.name}`: binary32 `sin` on `|x| ≤ {args.M}` within 1 ulp (faithful; FMA, reduction modulo
π/2 to `hi + lo`, odd degree-{args.sdeg} sine and even degree-{args.cdeg} cosine kernels).
-/
import Mathri.Sin.F32QInst
import Mathri.Real.PiBounds
import FloatLib.Tactic.Interval

namespace Mathri.Gen.{mod}

open Mathri.Sin Mathri.Kernel Mathri.F32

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

set_option maxRecDepth 100000 in
theorem hrel : ∀ S ∈ Set.Icc (0 : ℝ) (((P.h1 : ℚ) : ℝ) ^ 2),
    sTot ((P.qsc : ℚ) : ℝ) (P.qscs.map (↑)) P.Ns S P.lam (η / P.h0) P.tays P.lm P.Bh P.mu ≤
      2 ^ (-25 : ℤ) * (Mathri.Real.sinL S - P.lam - P.mu) := by
  simp only [P, List.map_cons, List.map_nil]
  push_cast
  intro S hS
  unfold sTot
  rw [hoq, show (2 : ℝ) ^ (-25 : ℤ) = 1 / 33554432 by norm_num]
  simp only [sLoErr, kEs, hornerE, hornerR, u, η, Mathri.Real.sinL]
  interval

set_option maxRecDepth 100000 in
theorem habs : ∀ h ∈ Set.Icc ((P.h1 : ℚ) : ℝ) P.Bh,
    h * sTot ((P.qsc : ℚ) : ℝ) (P.qscs.map (↑)) P.Ns (h ^ 2) P.lam (η / P.h0) P.tays P.lm P.Bh
      P.mu ≤ 2 ^ (-25 : ℤ) := by
  simp only [P, List.map_cons, List.map_nil]
  push_cast
  intro h hh
  unfold sTot
  rw [hoq, show (2 : ℝ) ^ (-25 : ℤ) = 1 / 33554432 by norm_num]
  simp only [sLoErr, kEs, hornerE, hornerR, u, η]
  interval

set_option maxRecDepth 100000 in
theorem habs2 : ∀ h ∈ Set.Icc ((P.h1 : ℚ) : ℝ) P.Bh,
    1 / 2 ≤ h * Mathri.Real.sinL (h ^ 2) - P.lm - P.mu * h := by
  simp only [P]
  push_cast
  intro h hh
  simp only [Mathri.Real.sinL]
  interval

set_option maxRecDepth 100000 in
theorem hnum : ∀ h ∈ Set.Icc (0 : ℝ) P.Bh,
    cTot ((P.qcc : ℚ) : ℝ) (P.qccs.map (↑)) P.Nc h (redL0Q P.Kmax P.p2 P.p3) cLQ
      (redA0Q P.Kmax P.p2 P.p3 P.τ) cAQ P.tayc ≤ 2 ^ (-25 : ℤ) := by
  rw [hA0, hL0, hcA, hcL]
  simp only [P, List.map_cons, List.map_nil]
  push_cast
  intro h hh
  unfold cTot
  rw [heq, show (2 : ℝ) ^ (-25 : ℤ) = 1 / 33554432 by norm_num]
  simp only [cLoErr, kEs, hornerE, hornerR, u, η]
  interval

/-- The certified function. -/
def fn : Mathri.IR.Fn1 := sinQFn P "{args.name}"

theorem sin_spec : SinSpec fn.run ((P.M : ℚ) : ℝ) 0 :=
  sinQIR_spec P "{args.name}" P_ok pi_lo pi_hi hrel habs habs2 hnum

def certified : CertifiedSin := ⟨fn, P.M, 0, "Mathri.Gen.{mod}.sin_spec", sin_spec⟩

end Mathri.Gen.{mod}
'''
    out = os.path.join(ROOT, "Mathri", "Gen", f"{mod}.lean")
    with open(out, "w") as f:
        f.write(lean)
    log(f"wrote {os.path.relpath(out, ROOT)}")


if __name__ == "__main__":
    main()
