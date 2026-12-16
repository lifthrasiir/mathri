#!/usr/bin/env python3
"""Synthesize the rational binary32 `tanf` instance (`Mathri.Tan.tanRatFullIR`).

Usage: synth_tanf_rat.py [--p 3] [--m 2] [--n 2] [--name mathri_tanf_p3]
                         [--module Mathri.Tan.F32.P3.Gen]

On `[-π/4, π/4]`, `tan r ≈ r·P(r²)/Q(r²)` with `deg P = m`, `deg Q = n`, `P(0) = Q(0) = 1`, the
relative minimax on the input range `B` of the kernel (the reduced argument's bound with its
error), coefficients rounded to binary32. The script computes the reduction's constants and error,
the kernel's rounding errors `e1`, `e2` and the approximation error `ea` (sampled, with a margin;
the module checks each with `interval`), and writes the module, whose theorem is checked by the
kernel: nothing here is trusted.
"""
import argparse
import math
import os
import sys
from fractions import Fraction as F

import mpmath as mp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import synth_sinf as s  # noqa: E402
from leanmod import as_module  # noqa: E402
from modname import module_path  # noqa: E402

mp.mp.prec = 256
U, ETA = s.U, s.ETA


def mpf(x):
    x = F(x)
    return mp.mpf(x.numerator) / x.denominator


def fit(m, n, B):
    """Relative minimax of `tan` on (0, B] by x·P(x²)/Q(x²), P(0) = Q(0) = 1 (Remez on the
    linearized error)."""
    N = m + n + 1
    pts = [B * (mp.mpf(k) + mp.mpf(1) / 2) / (N + 1) for k in range(N + 1)]
    Q = lambda S: mp.mpf(1)
    p = q = None
    for _ in range(40):
        A, b = [], []
        for k, x in enumerate(pts):
            S, t = x * x, mp.tan(x)
            A.append([x * S**i for i in range(1, m + 1)] + [-t * S**j for j in range(1, n + 1)] +
                     [-(-1)**k * t * Q(S)])
            b.append(t - x)
        sol = mp.lu_solve(mp.matrix(A), mp.matrix(b))
        p = [mp.mpf(1)] + [sol[i] for i in range(m)]
        q = [mp.mpf(1)] + [sol[m + j] for j in range(n)]
        Q = lambda S, q=q: sum(c * S**j for j, c in enumerate(q))
        f = lambda x: x * sum(c * (x * x)**i for i, c in enumerate(p)) / Q(x * x) / mp.tan(x) - 1
        g = [B * mp.mpf(i) / 1500 for i in range(1, 1501)]
        v = [f(x) for x in g]
        ext = [i for i in range(len(v))
               if (i == 0 or abs(v[i]) >= abs(v[i - 1])) and (i == len(v) - 1 or abs(v[i]) >= abs(v[i + 1]))]
        ext = sorted(sorted(ext, key=lambda i: -abs(v[i]))[:N + 1])
        if len(ext) == N + 1:
            pts = [g[i] for i in ext]
    return p, q


def polymul(a, b):
    r = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r


def polysub(a, b):
    n = max(len(a), len(b))
    a = a + [F(0)] * (n - len(a))
    b = b + [F(0)] * (n - len(b))
    return [x - y for x, y in zip(a, b)]


def horner_lean(cs):
    """`c0 + S * (c1 + S * (…))` with rational literals."""
    out = f"({s.lean_q(cs[-1])} : ℝ)"
    for c in reversed(cs[:-1]):
        out = f"(({s.lean_q(c)} : ℝ) + S * {out})"
    return out


def dec_up(x, digits=12):
    """A decimal string at least `x`."""
    t = f"{float(x):.{digits}g}"
    while F(t) < x:
        t = f"{float(F(t)) * (1 + 10**-(digits - 1)):.{digits}g}"
    return t


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--p", type=int, default=3)
    ap.add_argument("--m", type=int, default=2)
    ap.add_argument("--n", type=int, default=2)
    ap.add_argument("--name", default="mathri_tanf_p3")
    ap.add_argument("--module", default=None)
    args = ap.parse_args()
    log = lambda m: print(m, file=sys.stderr)
    mod = args.module or "Mathri.Tan.F32.P3.Gen"
    assert args.m >= 1 and args.n >= 1

    lo, hi = s.PI_LO, s.PI_HI
    # the reduction: x = k·π/2 + ρ, the constants of the shift and of π/2
    wT, tT = 0x39800000, F(1, 4096)
    wIP = s.f32_word(2 / mp.pi)
    ip = s.f32_val(wIP)
    wSH = 0x4B400000
    wP1 = s.f32_word(mp.pi / 2)
    p1 = s.f32_val(wP1)
    wP2 = s.f32_word(mp.pi / 2 - mpf(p1))
    p2 = s.f32_val(wP2)
    wP3 = s.f32_word(mp.pi / 2 - mpf(p1) - mpf(p2))
    p3 = s.f32_val(wP3)
    wNP1, wNP2, wNP3 = (w ^ 0x80000000 for w in (wP1, wP2, wP3))
    m1 = p1 * 2**23
    assert m1.denominator == 1
    wM, M = 0x47000000, F(32768)
    Kmax = math.ceil(M * abs(ip) + F(1, 2))
    B0 = s.up(hi / 2 * (F(1, 2) + M * s.absdist(2 / hi, 2 / lo, ip)), 40)
    assert B0 + Kmax * s.absdist(lo / 2, hi / 2, p1) < 1
    tau2 = s.absdist(lo / 2, hi / 2, p1 + p2)
    tau = s.absdist(lo / 2, hi / 2, p1 + p2 + p3)
    assert Kmax * tau2 <= 1 and Kmax * tau <= 1
    delta = F(1, 2**31)
    ered = s.up(U * (2 + U) + ((1 + U) * (U * Kmax * tau2 + Kmax * tau + ETA) + ETA) / delta, 64)
    assert ered < 1
    rlo = s.down(delta * (1 - ered), 64)
    B = s.up(B0 * (1 + ered), 40)
    assert B <= 1
    log(f"B0 = {float(B0):.10f}, B = {float(B):.10f}, εred = {float(ered / U):.4f}u")

    # the rational kernel
    p, q = fit(args.m, args.n, mpf(B))
    aw = [s.f32_round(c) for c in p[1:]]
    bw = [s.f32_round(c) for c in q[1:]]
    a = [v for _, v in aw]
    b = [v for _, v in bw]
    assert all(abs(v) <= 1 for v in a + b)
    log(f"a = {[float(v) for v in a]}, b = {[float(v) for v in b]}")
    Pq = [F(1)] + a                     # P(S) = 1 + a1 S + a2 S² …
    Qq = [F(1)] + b
    cosT = [F((-1)**j, math.factorial(2 * j)) for j in range(7)]
    sinT = [F((-1)**j, math.factorial(2 * j + 1)) for j in range(7)]
    Rq = polysub(polymul(Pq, cosT), polymul(Qq, sinT))
    assert Rq[0] == 0
    tc = s.up(B**13 / 87178291200, 80)
    ts = tc

    BB = dec_up(B**2)
    BBm = mpf(F(BB))
    grid = list(mp.linspace(0, BBm, 6000))
    am = [mpf(v) for v in a]
    bm = [mpf(v) for v in b]
    Pm = lambda S: 1 + S * s.horner_r(S, am[0], am[1:])
    Qm = lambda S: s.horner_r(S, mp.mpf(1), bm)
    Rm = lambda S: sum(mpf(c) * S**k for k, c in enumerate(Rq))
    rlom = mpf(rlo)
    e1r = max((s.kA(am[0], am[1:], S) + s.kB(am[0], am[1:], S) / rlom) / Pm(S) for S in grid)
    e2r = max(s.horner_e(S, mp.mpf(2)**-24 * S + mp.mpf(2)**-150, mp.mpf(1), bm) / Qm(S)
              for S in grid)
    ear = max((abs(Rm(S)) + abs(Pm(S)) * mpf(tc) + abs(Qm(S)) * mpf(ts)) / (Qm(S) * s.sinL(S))
              for S in grid)
    e1 = F(f"{float(e1r * (1 + 4e-3)):.6e}")
    e2 = F(f"{float(e2r * (1 + 4e-3)):.6e}")
    ea = F(f"{float(ear * (1 + 0.05)):.6e}")
    log(f"e1 = {float(e1 / U):.4f}u, e2 = {float(e2 / U):.4f}u, ea = {float(ea / U):.4f}u")

    Lm = 1 - B**2 / 6 + B**4 / 120 - B**6 / 5040
    Cm = 1 - B**2 / 2
    G = s.up(ered / ((1 - ered) * Lm * Cm), 64)
    eps0 = s.up(ea / (1 - ea) * (1 + G) + G, 64)
    E = (e1 + e2 + F(1, 2**38)) * (1 + eps0) + eps0
    total = U * (1 + E) + E + F(1, 2**60)
    log(f"G = {float(G / U):.4f}u, ε0 = {float(eps0 / U):.4f}u, total = {float(total / U):.4f}u "
        f"vs {2**args.p}u")
    assert args.p == 3, "the module states the bound 2^3 of `tanRatF_spec`"
    if total > F(1, 2**21):
        log("budget fails: no module written")
        sys.exit(1)

    q_ = s.lean_q
    hexs = lambda ws: "[" + ", ".join(f"0x{w:08X}" for w in ws) + "]"
    alist = "[" + ", ".join(f"({q_(v)} : ℝ)" for v in a[1:]) + "]"
    blist = "[" + ", ".join(f"({q_(v)} : ℝ)" for v in b) + "]"
    a1 = f"({q_(a[0])} : ℝ)"
    Pl = "(1 + S * " + horner_lean(a) + ")"
    Ql = "(1 + S * " + horner_lean(b) + ")"
    Rl = "S * " + horner_lean(Rq[1:])
    cmd = " ".join(["tools/synth_tanf_rat.py"] + sys.argv[1:])
    body = f'''/-
Generated by `{cmd}`.

`{args.name}`: binary32 `tan` within 2^{args.p} ulp, `r·P(r²)/Q(r²)` on the reduction modulo π/2
(`Mathri.Tan.tanRatFullIR`), with `deg P = {args.m}`, `deg Q = {args.n}`; above 2^15 and on NaN and
infinities, the program of `mathri_tanf_p0`'s reductions (`Mathri.Tan.tanQFullIR`).

Outside round-to-nearest it runs `mathri_tanf_p0`, faithful in every mode (`any`).
-/
import Mathri.Tan.F32.P3.RatFn
import Mathri.Tan.F32.P3.Alt
import Mathri.Cos.F32.P0.Gen
import Mathri.Tan.F32.P0.Gen
import Mathri.Real.PiBounds
import FloatLib.Tactic.Interval

namespace {mod}

open Mathri.Sin Mathri.Cos Mathri.Tan Mathri.Kernel Mathri.F32 Mathri.Real FloatLib.Floats

def R : RatParams where
  wT := 0x{wT:08X}
  wIP := 0x{wIP:08X}
  wSH := 0x{wSH:08X}
  wP1 := 0x{wNP1:08X}
  wP2 := 0x{wNP2:08X}
  wP3 := 0x{wNP3:08X}
  wONE := 0x3F800000
  wM := 0x{wM:08X}
  wa := 0x{aw[0][0]:08X}
  was := {hexs([w for w, _ in aw[1:]])}
  wbs := {hexs([w for w, _ in bw])}

theorem decs : decodes R.wT ({q_(tT)}) = true ∧ decodes R.wIP ({q_(ip)}) = true ∧
    decodes R.wSH 12582912 = true ∧ decodes R.wP1 ({q_(-p1)}) = true ∧
    decodes R.wP2 ({q_(-p2)}) = true ∧ decodes R.wP3 ({q_(-p3)}) = true ∧
    decodes R.wONE 1 = true ∧ decodes R.wa ({q_(a[0])}) = true ∧
    decodes R.wM 32768 = true ∧ (R.was.zip [{", ".join(f"({q_(v)} : ℚ)" for v in a[1:])}]).all
      (fun wq => decodes wq.1 wq.2) = true ∧
    (R.wbs.zip [{", ".join(f"({q_(v)} : ℚ)" for v in b)}]).all (fun wq => decodes wq.1 wq.2) = true := by
  decide +kernel

theorem hBB : (({q_(B)} : ℚ) : ℝ) ^ 2 ≤ {BB} := by norm_num

theorem i_safe : ∀ S ∈ Set.Icc (0 : ℝ) ((({q_(B)} : ℚ) : ℝ) ^ 2),
    kSafe {a1} {alist} S ∧ hornerSafe S (kEs S) 1 {blist} := by
  intro S hS
  have h16 : S ≤ 16 := hS.2.trans (by norm_num)
  refine ⟨kSafe_of_small (by norm_num) (by simp; norm_num) (by simp) hS.1 h16, ?_⟩
  rcases horner_small hS.1 h16 1 {blist} (by norm_num) (by simp; norm_num) with h | h
  · exact h.2.2.1
  · simp at h

theorem i_pos : ∀ S ∈ Set.Icc (0 : ℝ) {BB}, 0 < {Pl} ∧ 0 < {Ql} := by
  intro S hS
  constructor
  · revert S; interval
  · revert S; interval

theorem i_N : ∀ S ∈ Set.Icc (0 : ℝ) {BB},
    kA {a1} {alist} S + kB {a1} {alist} S / ({q_(rlo)} : ℝ) ≤ ({q_(e1)} : ℝ) * {Pl} := by
  simp only [kA, kB, kEs, hornerE, hornerR, u, η]
  interval

theorem i_D : ∀ S ∈ Set.Icc (0 : ℝ) {BB},
    hornerE S (kEs S) 1 {blist} ≤ ({q_(e2)} : ℝ) * {Ql} := by
  simp only [hornerE, hornerR, kEs, u, η]
  interval

theorem i_A : ∀ S ∈ Set.Icc (0 : ℝ) {BB},
    |{Rl}| + |{Pl}| * ({q_(tc)} : ℝ) + |{Ql}| * ({q_(ts)} : ℝ) ≤
      ({q_(ea)} : ℝ) * {Ql} * Mathri.Real.sinL S := by
  simp only [Mathri.Real.sinL]
  interval

theorem hR (S : ℝ) : (1 + S * hornerR S {a1} {alist}) * cosT S - hornerR S 1 {blist} * sinT S =
    {Rl} := by
  simp only [cosT, sinT, hornerR]; ring

theorem hP (S : ℝ) : 1 + S * hornerR S {a1} {alist} = {Pl} := by simp only [hornerR]; ring

theorem hQ (S : ℝ) : hornerR S 1 {blist} = {Ql} := by simp only [hornerR]; ring

/-- `mathri_tanf_p0`'s reductions and kernels, above the cutoff (`mathri_tanf_p3`'s former
program). -/
theorem old_spec : TanSpecFull (tanQFullFn Mathri.Cos.F32.P0.Gen.P Mathri.Cos.F32.P0.Gen.R
    "mathri_tanf_p3").run 3 := by
  open Mathri.Cos.F32.P0.Gen in
  exact tanQFullIR_spec Mathri.Cos.F32.P0.Gen.P Mathri.Cos.F32.P0.Gen.R "mathri_tanf_p3"
    "mathri_sinf_p0" "mathri_cosf_p0"
    (sinQFullIR_spec Mathri.Cos.F32.P0.Gen.P Mathri.Cos.F32.P0.Gen.R _ P_ok R_ok pi_lo pi_hi hrel
      habs habs2 hnum hrel' habs' habs2' hnum')
    (sinQIR_spec Mathri.Cos.F32.P0.Gen.P _ P_ok pi_lo pi_hi hrel habs habs2 hnum) cos_spec
    (fun x hx hM => cosQSF_spec Mathri.Cos.F32.P0.Gen.P P_ok P_cos pi_lo pi_hi hrel habs habs2
      hnum x hx hM)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- The certified function. -/
def fn : Mathri.IR.Fn1 :=
  tanRatFullFn R Mathri.Cos.F32.P0.Gen.P Mathri.Cos.F32.P0.Gen.R "{args.name}"

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem tan_spec : TanSpecFull fn.run 3 := by
  obtain ⟨dT, dIP, dSH, dP1, dP2, dP3, dONE, da, dM, das, dbs⟩ := decs
  obtain ⟨hTf, hTv⟩ := of_decodes dT
  obtain ⟨hIPf, hIPv⟩ := of_decodes dIP
  obtain ⟨hSHf, hSHv⟩ := of_decodes dSH
  obtain ⟨hP1f, hP1v⟩ := of_decodes dP1
  obtain ⟨hP2f, hP2v⟩ := of_decodes dP2
  obtain ⟨hP3f, hP3v⟩ := of_decodes dP3
  obtain ⟨hONEf, hONEv⟩ := of_decodes dONE
  obtain ⟨haf, hav⟩ := of_decodes da
  obtain ⟨hasf, hasv⟩ := of_decodes_list (by rfl) das
  obtain ⟨hbsf, hbsv⟩ := of_decodes_list (by rfl) dbs
  have hA : Mathri.F32.val (ExecFloat.Binary.ofNatBits R.wa : Binary32) = {a1} := by
    rw [hav]; norm_num
  have hAs : (R.was.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32))).map
      Mathri.F32.val = {alist} := by rw [hasv]; norm_num
  have hBs : (R.wbs.map (fun w => (ExecFloat.Binary.ofNatBits w : Binary32))).map
      Mathri.F32.val = {blist} := by rw [hbsv]; norm_num
  obtain ⟨c1, c2, c3, c4⟩ := ratPi_checks (ip := {q_(ip)}) (p1 := {q_(p1)}) (p2 := {q_(p2)})
    (p3 := {q_(p3)}) (M := 32768) (B0 := {q_(B0)}) (Kmax := {Kmax}) (τ2 := {q_(tau2)})
    (τ := {q_(tau)}) piLo_lt lt_piHi (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hB2 : ∀ S ∈ Set.Icc (0 : ℝ) ((({q_(B)} : ℚ) : ℝ) ^ 2), S ∈ Set.Icc (0 : ℝ) {BB} :=
    fun S hS => ⟨hS.1, hS.2.trans hBB⟩
  refine tanRatFullIR_spec R Mathri.Cos.F32.P0.Gen.P Mathri.Cos.F32.P0.Gen.R _ "{args.name}"
    old_spec (Mr := ((32768 : ℚ) : ℝ)) (by decide) (by decide)
    (by simp only [wordAbs32, R]; norm_num) dM rfl (by rw [hTv]; norm_num) hTf ?_
  intro x hx hM
  refine tanRatF_spec (tT := (({q_(tT)} : ℚ) : ℝ)) (ip := (({q_(ip)} : ℚ) : ℝ))
    (p1 := (({q_(p1)} : ℚ) : ℝ)) (p2 := (({q_(p2)} : ℚ) : ℝ)) (p3 := (({q_(p3)} : ℚ) : ℝ))
    (M := ((32768 : ℚ) : ℝ)) (B0 := (({q_(B0)} : ℚ) : ℝ)) (B := (({q_(B)} : ℚ) : ℝ))
    (rlo := (({q_(rlo)} : ℚ) : ℝ)) (τ2 := (({q_(tau2)} : ℚ) : ℝ)) (τ := (({q_(tau)} : ℚ) : ℝ))
    (εred := (({q_(ered)} : ℚ) : ℝ)) (ea := (({q_(ea)} : ℚ) : ℝ)) (tc := (({q_(tc)} : ℚ) : ℝ))
    (ts := (({q_(ts)} : ℚ) : ℝ)) (Lm := Mathri.Real.sinL ((({q_(B)} : ℚ) : ℝ) ^ 2))
    (Cm := 1 - (({q_(B)} : ℚ) : ℝ) ^ 2 / 2) (G := (({q_(G)} : ℚ) : ℝ))
    (ε0 := (({q_(eps0)} : ℚ) : ℝ)) (e1 := (({q_(e1)} : ℚ) : ℝ)) (e2 := (({q_(e2)} : ℚ) : ℝ))
    (m1 := {m1.numerator}) (Kmax := {Kmax})
    hTf hIPf hSHf hP1f hP2f hP3f hONEf haf hasf hbsf hTv hIPv (by rw [hSHv]; norm_num)
    (by rw [hP1v]; push_cast; ring) (by rw [hP2v]; push_cast; ring)
    (by rw [hP3v]; push_cast; ring) (by norm_num) (by rw [hONEv]; norm_num)
    (by norm_num) (by norm_num) (by norm_num [abs_of_pos]) (by norm_num [abs_of_pos])
    (by norm_num [abs_of_pos]) c1 c2 c3 (by norm_num) c4 (by norm_num)
    (by simp only [Mathri.F32.u, Mathri.F32.η]; norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by rw [hA, hAs, hBs]; exact i_safe)
    (by
      rw [hA, hAs, hBs]; intro S hS
      rw [hP S, hQ S]; exact i_pos S (hB2 S hS))
    (by
      rw [hA, hAs]; intro S hS
      have h := i_N S (hB2 S hS)
      rw [hP S]; push_cast; exact h)
    (by
      rw [hBs]; intro S hS
      have h := i_D S (hB2 S hS)
      rw [hQ S]; push_cast; exact h)
    (by norm_num) (by norm_num)
    (by
      rw [hA, hAs, hBs]; intro S hS
      have h := i_A S (hB2 S hS)
      rw [hR S, hP S, hQ S]; push_cast; exact h)
    (by norm_num) (by norm_num) (by norm_num [Mathri.Real.sinL])
    (fun t ht => Mathri.Sin.sinL_anti ht.2) (by norm_num) le_rfl
    (by norm_num [Mathri.Real.sinL]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by simp only [Mathri.F32.u]; norm_num) x hx hM

def certified : CertifiedTanFull := ⟨fn, 3, "{mod}.tan_spec", tan_spec⟩

/-- `certified` in round-to-nearest, `mathri_tanf_p0` in the other modes, keeps the promise of
`p3` in every mode. -/
theorem any (m : Mathri.IR.Mode) :
    TanSpecFull (certified.fn.runAlt Mathri.Tan.F32.P0.Gen.certified.fn m) 3 :=
  tanf_alt certified Mathri.Tan.F32.P0.Gen.certified Mathri.Tan.F32.P0.Gen.any (by decide) m

end {mod}
'''
    path = module_path(mod)
    with open(path, "w") as f:
        f.write(as_module(body))
    log(f"wrote {os.path.relpath(path, s.ROOT)}")


if __name__ == "__main__":
    main()
