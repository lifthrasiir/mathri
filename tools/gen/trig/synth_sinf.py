#!/usr/bin/env python3
"""Synthesize a binary32 `sin` instance for `Mathri.Sin.F32.CWFn`: constants, kernel coefficients,
the residual polynomial, the π-distance table and the error budget, written out as one Lean module.

Usage: synth_sinf.py --p 3 --M 256 --deg 9 --name mathri_sinf_p3_m256 [--N 7]
       synth_sinf.py --cos ...                       (`cos`: `Mathri.Cos.F32.CWFn`, |x| <= M only)

Nothing here is trusted. Every number ends up in a Lean hypothesis that the kernel checks
(`decide +kernel`, `interval`), and a wrong choice only makes the build fail. The script checks
the budget numerically first and refuses to write a module whose proof cannot pass.
"""
import argparse
import math
import os
import struct
import sys
from fractions import Fraction as F

import mpmath as mp
import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
from modname import instance_module, module_path  # noqa: E402
from leanmod import as_module

mp.mp.prec = 256
ROOT = os.path.abspath(os.path.join(__file__, '../../../..'))



def _pi_bounds():
    """`Mathri.Real.piLo` / `piHi`, read from the Lean source so the two cannot drift apart."""
    import re
    src = open(os.path.join(ROOT, "Mathri", "Real", "PiBounds.lean")).read()
    get = lambda n: F(int(re.search(rf"def {n} : ℚ := (\d+) / 2 \^ 230", src).group(1)), 2**230)
    return get("piLo"), get("piHi")


PI_LO, PI_HI = _pi_bounds()
U = F(1, 2**24)
ETA = F(1, 2**150)


def f32_word(x):
    return struct.unpack("<I", struct.pack("<f", float(x)))[0]


def f32_val(w):
    return F(struct.unpack("<f", struct.pack("<I", w))[0])


def f32_round(x):
    """Nearest binary32 to an mpf (via double, exact enough away from ties)."""
    w = f32_word(float(x))
    return w, f32_val(w)


def up(x, bits):
    """Round a Fraction up to a multiple of 2^-bits."""
    s = 2**bits
    return F(math.ceil(x * s), s)


def down(x, bits):
    s = 2**bits
    return F(math.floor(x * s), s)


def absdist(lo, hi, c):
    return max(hi - c, c - lo)


def pow2(e):
    return F(2) ** e


def floor_log2(x):
    """floor(log2(x)) for a positive Fraction."""
    e = x.numerator.bit_length() - x.denominator.bit_length()
    while pow2(e) > x:
        e -= 1
    while pow2(e + 1) <= x:
        e += 1
    return e


def lean_q(x):
    x = F(x)
    return f"{x.numerator}" if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


# --- the kernel ----------------------------------------------------------------------------------

def remez(B, m):
    """Relative minimax for sin on (0, B] with x + x^3 Q(x^2), deg Q = m - 1."""
    rel = lambda c, x: (x + x**3 * sum(ci * x**(2 * i) for i, ci in enumerate(c))) / mp.sin(x) - 1
    pts = [B * mp.sin(mp.pi / 2 * (k + 1) / (m + 1)) for k in range(m + 1)]
    c = None
    for _ in range(30):
        A = [[x**3 * x**(2 * i) / mp.sin(x) for i in range(m)] + [(-1)**k] for k, x in enumerate(pts)]
        b = [1 - x / mp.sin(x) for x in pts]
        sol = mp.lu_solve(mp.matrix(A), mp.matrix(b))
        c = [sol[i] for i in range(m)]
        grid = [B * mp.mpf(i) / 3000 for i in range(1, 3001)]
        v = [rel(c, x) for x in grid]
        ext = [i for i in range(len(v))
               if (i == 0 or abs(v[i]) >= abs(v[i - 1])) and (i == len(v) - 1 or abs(v[i]) >= abs(v[i + 1]))]
        ext = sorted(ext, key=lambda i: -abs(v[i]))[:m + 1]
        new = sorted(grid[i] for i in ext)
        if len(new) == m + 1:
            pts = new
    return c


def horner_r(S, c, cs):
    if not cs:
        return c
    return S * horner_r(S, cs[0], cs[1:]) + c


def horner_e(S, es, c, cs):
    """`hornerE` of `Mathri.Sin.F32.OddPoly`, in mpf."""
    if not cs:
        return mp.mpf(0)
    d, ds = cs[0], cs[1:]
    E = horner_e(S, es, d, ds)
    R = horner_r(S, d, ds)
    u, eta = mp.mpf(2)**-24, mp.mpf(2)**-150
    inner = (abs(S) + es) * E + es * abs(R)
    return inner + u * (abs(S * R + c) + inner) + eta


def kA(c, cs, S):
    u, eta = mp.mpf(2)**-24, mp.mpf(2)**-150
    es = u * S + eta
    E, Q = horner_e(S, es, c, cs), horner_r(S, c, cs)
    return (1 + u) * (S * E + (u * (S + es) + es) * (E + abs(Q))) + u * abs(1 + S * Q)


def kB(c, cs, S):
    u, eta = mp.mpf(2)**-24, mp.mpf(2)**-150
    es = u * S + eta
    E, Q = horner_e(S, es, c, cs), horner_r(S, c, cs)
    return (1 + u) * eta * (E + abs(Q)) + eta


def sinL(t):
    return 1 - t / 6 + t**2 / 120 - t**3 / 5040


# --- main ----------------------------------------------------------------------------------------

def make_binade(lo, hi):
    # distance to nonzero multiples of π, one row per binade (`binadeOK`): consecutive convergents
    # (p₁/q₁, p₂/q₂) of β = π·2^(23-E) with q₂π beyond the binade bound |m - kβ| ≥ |p₁ - q₁β|
    def binade_row(E):
        beta = (lo + hi) / 2 * pow2(23 - E)
        blo, bhi = lo * pow2(23 - E), hi * pow2(23 - E)
        h0, h1, k0, k1 = 1, math.floor(beta), 0, 1  # convergents p_{n-1}, p_n / q_{n-1}, q_n
        x = beta - math.floor(beta)
        conv = [(h1, k1)]
        while len(conv) < 64 and x != 0:
            x = 1 / x
            a = math.floor(x)
            x -= a
            h0, h1, k0, k1 = h1, a * h1 + h0, k1, a * k1 + k0
            conv.append((h1, k1))
        for (a1, b1), (a2, b2) in zip(conv, conv[1:]):
            if b1 < b2 and b2 * lo > pow2(E + 1):
                e1lo, e1hi = a1 - b1 * bhi, a1 - b1 * blo
                assert e1lo > 0 or e1hi < 0, "π bounds too coarse"
                return (E, a1, b1, a2, b2), min(abs(e1lo), abs(e1hi)) * pow2(E - 23)
        raise AssertionError(f"no convergent pair for binade {E}")

    def binade_ok(r, d):
        E, a1, b1, a2, b2 = r
        blo, bhi, dd = lo * pow2(23 - E), hi * pow2(23 - E), d * pow2(23 - E)
        return (0 < b1 < b2 and a1 * b2 - a2 * b1 in (1, -1) and pow2(E + 1) + d <= b2 * lo and
                ((dd <= a1 - b1 * bhi and a2 - b2 * blo <= 0) or
                 (dd <= b1 * blo - a1 and 0 <= a2 - b2 * bhi)))
    return binade_row, binade_ok


def synth_ph(M, lo, hi, binade_row, binade_ok, log, cos=False):
    """Payne–Hanek constants (`PHParams`) for |x| ≥ M = 2^(bmin-127). For `cos` the binade rows
    cover 2x through 2^128 and the distance to the odd multiples of π/2 is half theirs."""
    e = floor_log2(M)
    assert M == pow2(e), "--full needs M a power of two"
    bmin = e + 127
    wM = f32_word(float(M))
    c = mp.pi / 2**63
    wCh, ch = f32_round(c)
    wCl, cl = f32_round(c - mp.mpf(ch.numerator) / ch.denominator)
    CL = abs(cl)
    # exact rationals: these are far below the 2^-64 grid of `up`/`down`
    gamma = absdist(lo / 2**63, hi / 2**63, ch + cl)
    c0 = lo / 2**63
    kappa = hi * (2**32 + 2**24) / 2**95
    rowsd = [binade_row(E) for E in range(1, 129 if cos else 128)]
    rows = [r for r, _ in rowsd]
    dmin = min(d for _, d in rowsd)
    # cos needs the distance nearly whole (the kernel bound is tight at `rlo = δ/2`); six bits of it
    # keep the binade checks cheap
    delta = down(dmin, 6 - floor_log2(dmin)) if cos else pow2(floor_log2(dmin))
    while not all(binade_ok(r, delta) for r in rows) or 2 + delta > lo:
        delta /= 2
    dc = delta / 2 if cos else delta
    A = (1 + U)**2 * (gamma + U * CL) / c0 + U * (2 + U)
    C = (1 + U) * (ETA * (gamma + U * CL) + 2 * ETA) + ETA + kappa
    ered = up(A + (kappa * A + C) / dc, 64)
    B0 = up(hi / 2 + kappa, 40)
    rlo = down(dc * (1 - ered), 64)
    B = up(B0 * (1 + ered), 40)
    log(f"Payne–Hanek above 2^{e}: δ = 2^{math.log2(delta):.0f}, εred ~ 2^{math.log2(ered):.3f}")
    return dict(wM=wM, bmin=bmin, wCh=wCh, wCl=wCl, ch=ch, cl=cl, γ=gamma, CL=CL, c0=c0,
                κ=kappa, rows=rows, δ=delta, εred=ered, B0=B0, rlo=rlo, B=B)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--p", type=int, required=True)
    ap.add_argument("--M", type=int, required=True, help="domain |x| <= M")
    ap.add_argument("--deg", type=int, required=True, help="odd kernel degree (7, 9, ...)")
    ap.add_argument("--N", type=int, default=None, help="Taylor order: sin through x^(2N+1)")
    ap.add_argument("--name", required=True)
    ap.add_argument("--module", default=None, help="Lean module name (default: from --name, by tools/modname.py)")
    ap.add_argument("--tiny-exp", type=int, default=-12)
    ap.add_argument("--full", action="store_true",
                    help="every input: Cody–Waite below M (a power of two), Payne–Hanek above")
    ap.add_argument("--cos", action="store_true",
                    help="cos: reduction around the odd multiples of π/2 with halved constants")
    args = ap.parse_args()

    p, M = args.p, F(args.M)
    m = (args.deg - 1) // 2  # coefficients after the leading 1
    N = args.N if args.N is not None else max(m, 7)
    mod = args.module or instance_module(args.name)
    eps = pow2(p - 24)
    lo, hi = PI_LO, PI_HI
    log = lambda *a: print(*a, file=sys.stderr)

    # constants
    tT = pow2(args.tiny_exp)
    wT = f32_word(float(tT))
    assert f32_val(wT) == tT
    wIP, ip = f32_round(1 / mp.pi)
    wSH = 0x4B400000
    assert f32_val(wSH) == 12582912
    m1 = int(mp.nint(mp.pi * 2**22))
    p1 = F(m1, 2**22)
    assert f32_val(f32_word(float(p1))) == p1
    pi_mp = mp.pi
    w2, p2 = f32_round(pi_mp - mp.mpf(p1.numerator) / p1.denominator)
    w3, p3 = f32_round(pi_mp - mp.mpf(p1.numerator) / p1.denominator - mp.mpf(p2.numerator) / p2.denominator)
    wP1, wP2, wP3 = f32_word(float(-p1)), w2 ^ 0x80000000, w3 ^ 0x80000000
    assert (f32_val(wP1), f32_val(wP2), f32_val(wP3)) == (-p1, -p2, -p3)

    if args.cos:
        # `Mathri.Cos.cosCW_spec`: m = 2j - 1 odd, constants q = p/2, δ against 2x (halved below)
        q1, q2, q3 = p1 / 2, p2 / 2, p3 / 2
        wQ1, wQ2, wQ3 = (f32_word(float(-q)) for q in (q1, q2, q3))
        assert (f32_val(wQ1), f32_val(wQ2), f32_val(wQ3)) == (-q1, -q2, -q3)
        assert M * abs(ip) <= 1048576 and abs(ip) <= F(1, 2)
        ev = up(U * (M * abs(ip) + F(1, 2)) + ETA, 64)
        assert ev <= F(1, 4)
        Kmax = math.ceil(2 * M * abs(ip) + 1 + 2 * ev)
        assert Kmax < 2**23
        B0 = up(hi * (F(1, 2) + ev + M * absdist(1 / hi, 1 / lo, ip)), 40)
        tau1 = absdist(lo / 2, hi / 2, q1)
        assert B0 + Kmax * tau1 < 2 and tau1 <= F(1, 4)
        tau2 = absdist(lo / 2, hi / 2, q1 + q2)
        tau = absdist(lo / 2, hi / 2, q1 + q2 + q3)
        assert Kmax * tau2 <= 1 and Kmax * tau <= 1

        binade_row, binade_ok = make_binade(lo, hi)
        Emin = 1
        Etop = floor_log2(2 * M)
        rowsd = [binade_row(E) for E in range(Emin, Etop + 1)]
        rows = [r for r, _ in rowsd]
        assert 2 * M < pow2(Emin + len(rows))
        dmin = min(d for _, d in rowsd)
        # keep 20 bits of the distance rather than a power of two: halving it doubles c/δ
        delta = down(dmin, 20 - floor_log2(dmin))
        while not all(binade_ok(r, delta) for r in rows) or pow2(Emin) + delta > lo:
            delta /= 2
        dc = delta / 2
        log(f"Kmax = {Kmax}, min distance to odd·π/2 ≥ 2^{math.log2(dmin / 2):.2f}")
        ered_exact = (U * (2 + U) + (U + 2 * (U * tau1 + ETA)) * (1 + U)**2 +
                      ((1 + U) * (U * Kmax * tau2 + Kmax * tau + ETA) + ETA) / dc)
        ered = up(ered_exact, 64)
        rlo = down(dc * (1 - ered), 64)
        B = up(B0 * (1 + ered), 40)
    else:
        Kmax = math.ceil(M * abs(ip) + F(1, 2))
        assert M * abs(ip) <= 2097152 and abs(ip) <= F(1, 2)
        B0 = up(hi * (F(1, 2) + M * absdist(1 / hi, 1 / lo, ip)), 40)
        assert B0 + Kmax * absdist(lo, hi, p1) < 2
        tau2 = absdist(lo, hi, p1 + p2)
        tau = absdist(lo, hi, p1 + p2 + p3)
        assert Kmax * tau2 <= 1 and Kmax * tau <= 1

        binade_row, binade_ok = make_binade(lo, hi)

        Emin = 1
        Etop = floor_log2(M)
        rowsd = [binade_row(E) for E in range(Emin, Etop + 1)]
        rows = [r for r, _ in rowsd]
        assert M < pow2(Emin + len(rows))
        dmin = min(d for _, d in rowsd)
        delta = pow2(floor_log2(dmin))
        while not all(binade_ok(r, delta) for r in rows) or pow2(Emin) + delta > lo:
            delta /= 2
        assert delta <= tT
        log(f"Kmax = {Kmax}, min distance to kπ ≥ 2^{math.log2(dmin):.2f}, δ = 2^{math.log2(delta):.0f}")

        ered_exact = U * (2 + U) + ((1 + U) * (U * Kmax * tau2 + Kmax * tau + ETA) + ETA) / delta
        ered = up(ered_exact, 64)
        rlo = down(delta * (1 - ered), 64)
        B = up(B0 * (1 + ered), 40)
    if args.full:
        ph = synth_ph(M, lo, hi, binade_row, binade_ok, log, cos=args.cos)
        rlo = min(rlo, ph["rlo"])
        B = max(B, ph["B"])
    assert B <= 4 and B**2 <= 16 and B0**2 <= 42
    t0 = B0**2
    lmin = 1 - t0 / 6 + t0**2 / 120 - t0**3 / 5040  # `lminQ`: sinL(B0²), sinL decreases
    log(f"B0 = {float(B0):.10f}, B = {float(B):.10f}, εred ~ 2^{math.log2(ered):.3f}, Lmin = {float(lmin):.5f}")

    # kernel coefficients
    Bm = mp.mpf(B.numerator) / B.denominator
    creal = remez(Bm, m)
    cw = [f32_round(ci) for ci in creal]
    cwords = [w for w, _ in cw]
    cvals = [v for _, v in cw]
    assert all(abs(v) <= 1 for v in cvals) and m - 1 <= 18

    # residual q(t) = t*Q(t) - sum_{j<N} (-1)^(j+1) t^(j+1)/(2j+3)!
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
    qmax = max(abs(qpoly(t)) for t in mp.linspace(0, BBf, 4000))
    log(f"kernel degree {args.deg}: |residual| ≤ ~2^{float(mp.log(qmax, 2)):.2f}, Taylor ~2^{math.log2(tay):.1f}")

    # kernel relative budget εk: sup of (kA + kB/rlo + |q| + Taylor) / sinL over [0, BB]
    cm = [mp.mpf(v.numerator) / v.denominator for v in cvals]
    rlom = mp.mpf(rlo.numerator) / rlo.denominator
    ratio = max((kA(cm[0], cm[1:], S) + kB(cm[0], cm[1:], S) / rlom + abs(qpoly(S)) + taym) / sinL(S)
                for S in mp.linspace(0, BBf, 4000))
    eks = f"{float(ratio * (1 + 2e-3)):.6e}"
    ek = F(eks)
    total = ek + (1 + ek) * ered / lmin
    log(f"εk ≈ 2^{math.log2(ek):.3f}; total relative ≈ 2^{math.log2(total):.3f} vs ε = 2^{p - 24}")
    if args.full:
        b0 = ph["B0"] ** 2
        ph_lmin = 1 - b0 / 6 + b0**2 / 120 - b0**3 / 5040
        ph_total = ek + (1 + ek) * ph["εred"] / ph_lmin
        log(f"Payne–Hanek: total relative ≈ 2^{math.log2(ph_total):.3f}")
        total = max(total, ph_total)
    if total > eps:
        log("budget fails: no module written")
        sys.exit(1)
    assert args.cos or tT**2 / 6 <= eps * (1 - tT**2 / 6)

    # Lean module
    def qlist(xs):
        return "[" + ", ".join(lean_q(x) for x in xs) + "]"

    def hexs(ws):
        return "[" + ", ".join(f"0x{w:08X}" for w in ws) + "]"

    deg_list = ", ".join(f"({lean_q(v)} : ℝ)" for v in cvals[1:])
    qhorner = f"({lean_q(q[-1])} : ℝ)"
    for c in reversed(q[:-1]):
        qhorner = f"({lean_q(c)} : ℝ) + S * ({qhorner})" if c != 0 else f"S * ({qhorner})"
    if args.cos:
        qok = "Q.okCos P"
        fnfull = f'def fn : Mathri.IR.Fn1 := cosFullFn P K Q "{args.name}"'
        specfull = f'''theorem cos_spec : CosSpecFull fn.run P.p :=
  cosFullIR_spec P K Q "{args.name}" P_ok K_ok Q_ok pi_lo pi_hi hq hnum

def certified : CertifiedCosFull := ⟨fn, P.p, "{mod}.cos_spec", cos_spec⟩'''
    else:
        qok = "Q.ok P"
        fnfull = f'def fn : Mathri.IR.Fn1 := sinFullFn P K Q "{args.name}"'
        specfull = f'''theorem sin_spec : SinSpecFull fn.run P.p :=
  sinFullIR_spec P K Q "{args.name}" P_ok K_ok Q_ok pi_lo pi_hi hq hnum

def certified : CertifiedSinFull := ⟨fn, P.p, "{mod}.sin_spec", sin_spec⟩'''
    if args.full:
        rows_txt = ", ".join("(" + ", ".join(str(v) for v in r) + ")" for r in ph["rows"])
        tail = f'''def Q : PHParams where
  wM := 0x{ph["wM"]:08X}
  bmin := {ph["bmin"]}
  wCh := 0x{ph["wCh"]:08X}
  wCl := 0x{ph["wCl"]:08X}
  ch := {lean_q(ph["ch"])}
  cl := {lean_q(ph["cl"])}
  γ := {lean_q(ph["γ"])}
  CL := {lean_q(ph["CL"])}
  c0 := {lean_q(ph["c0"])}
  κ := {lean_q(ph["κ"])}
  Emin := 1
  rows := [{rows_txt}]
  δ := {lean_q(ph["δ"])}
  εred := {lean_q(ph["εred"])}
  B0 := {lean_q(ph["B0"])}

theorem Q_ok : {qok} = true := by decide +kernel

/-- The certified function. -/
{fnfull}

{specfull}
'''
    elif args.cos:
        tail = f'''/-- The certified function. -/
def fn : Mathri.IR.Fn1 := cosCWFn P K "{args.name}"

theorem cos_spec : CosSpec fn.run ((P.M : ℚ) : ℝ) P.p :=
  cosCWIR_spec P K "{args.name}" P_ok K_ok pi_lo pi_hi hq hnum

def certified : CertifiedCos := ⟨fn, P.M, P.p, "{mod}.cos_spec", cos_spec⟩
'''
    else:
        tail = f'''/-- The certified function. -/
def fn : Mathri.IR.Fn1 := sinCWFn P K "{args.name}"

theorem sin_spec : SinSpec fn.run ((P.M : ℚ) : ℝ) P.p :=
  sinCWIR_spec P K "{args.name}" P_ok K_ok pi_lo pi_hi hq hnum

def certified : CertifiedSin := ⟨fn, P.M, P.p, "{mod}.sin_spec", sin_spec⟩
'''
    flag = (" --cos" if args.cos else "") + (" --full" if args.full else "")
    rows_lean = ", ".join("(" + ", ".join(str(v) for v in r) + ")" for r in rows)
    if args.cos:
        fname, red = "cos", " around the odd multiples of π/2"
        inst = "Cos.F32.Fn" if args.full else "Cos.F32.CWFn"
        opens, kok = "Mathri.Sin Mathri.Cos", "K.okB P.B"
        pdef = f'''def P : CosCWParams where
  wIP := 0x{wIP:08X}
  wH := 0x{f32_word(0.5):08X}
  wSH := 0x{wSH:08X}
  wTWO := 0x{f32_word(2.0):08X}
  wNONE := 0x{f32_word(-1.0):08X}
  wQ1 := 0x{wQ1:08X}
  wQ2 := 0x{wQ2:08X}
  wQ3 := 0x{wQ3:08X}
  ip := {lean_q(ip)}
  q1 := {lean_q(q1)}
  q2 := {lean_q(q2)}
  q3 := {lean_q(q3)}
  m1 := {m1}
  M := {lean_q(M)}
  Kmax := {Kmax}
  Emin := {Emin}
  rows := [{rows_lean}]
  lo := Mathri.Real.piLo
  hi := Mathri.Real.piHi
  δ := {lean_q(delta)}
  ev := {lean_q(ev)}
  τ1 := {lean_q(tau1)}
  τ2 := {lean_q(tau2)}
  τ := {lean_q(tau)}
  εred := {lean_q(ered)}
  B0 := {lean_q(B0)}
  B := {lean_q(B)}
  rlo := {lean_q(rlo)}
  εk := {lean_q(ek)}
  p := {p}
'''
    else:
        fname, red, inst = "sin", "", "Sin.F32.Fn"
        opens, kok = "Mathri.Sin", "K.ok P"
        pdef = f'''def P : CWParams where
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
'''
    what = (f"every binary32 input (Cody–Waite below {args.M}, Payne–Hanek above)" if args.full
            else f"`|x| ≤ {args.M}`")
    lean = f'''/-
Generated by `tools/gen/trig/synth_sinf.py --p {p} --M {args.M} --deg {args.deg} --name {args.name}{flag}`.
Do not edit: rerun the script.

`{args.name}`: binary32 `{fname}` on {what} within 2^{p} ulp (FMA, odd degree-{args.deg}
kernel, three-constant Cody–Waite{red}).
-/
import Mathri.{inst}
import Mathri.Real.PiBounds
import FloatLib.Tactic.Interval
import FloatLib.Tactic.Interval.Constraints

namespace {mod}

open {opens} Mathri.Kernel Mathri.F32 Finset

{pdef}
def K : KParams where
  c := 0x{cwords[0]:08X}
  cs := {hexs(cwords[1:])}
  qc := {lean_q(cvals[0])}
  qcs := {qlist(cvals[1:])}
  N := {N}
  q := {qlist(q)}
  tay := {lean_q(tay)}

theorem P_ok : P.ok = true := by decide +kernel

theorem K_ok : {kok} = true := by decide +kernel

theorem pi_lo : ((P.lo : ℚ) : ℝ) < Real.pi := Mathri.Real.piLo_lt

theorem pi_hi : Real.pi < ((P.hi : ℚ) : ℝ) := Mathri.Real.lt_piHi

theorem hB2 : ((P.B : ℚ) : ℝ) ^ 2 ≤ {BBs} := by simp only [P]; norm_num

theorem hq : ∀ t : ℝ, oddResid K.qc (K.qcs.map (↑)) K.N t = K.resid t := by
  intro t
  simp [oddResid, KParams.resid, K, hornerR, Finset.sum_range_succ, Nat.factorial]
  ring

set_option maxRecDepth 10000 in
theorem num_bound : ∀ S ∈ Set.Icc (0 : ℝ) {BBs},
    kA ({lean_q(cvals[0])} : ℝ) [{deg_list}] S +
      kB ({lean_q(cvals[0])} : ℝ) [{deg_list}] S / ({lean_q(rlo)} : ℝ) +
      (|{qhorner}| + ({lean_q(tay)} : ℝ)) ≤
      ({eks} : ℝ) * Mathri.Real.sinL S := by
  simp only [kA, kB, kEs, hornerE, hornerR, u, η, Mathri.Real.sinL]
  interval

theorem hnum : ∀ S ∈ Set.Icc (0 : ℝ) (((P.B : ℚ) : ℝ) ^ 2),
    kA K.qc (K.qcs.map (↑)) S + kB K.qc (K.qcs.map (↑)) S / P.rlo + (|K.resid S| + K.tay) ≤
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

{tail}
end {mod}
'''
    out = module_path(mod)
    os.makedirs(os.path.dirname(out), exist_ok=True)
    with open(out, "w") as f:
        f.write(as_module(lean))
    log(f"wrote {os.path.relpath(out, ROOT)}")


if __name__ == "__main__":
    main()
