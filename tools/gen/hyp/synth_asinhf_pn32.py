#!/usr/bin/env python3
"""Write `Mathri/Asinh/F32/P<N>/Data.lean` for each tier `N` of the binary32 `asinhf_pN`,
`acoshf_pN` and `atanhf_pN` (`Mathri.Asinh.F32.Pn.Fn`): the words of the programs (`W`) and the
kernel's checks of them (`kerI`, `asI`, `acI`, `atI`).

All words are binary32:

* the log kernel (`Mathri.Log2.LP32Inst` in base `e`): `C = RN32(log 2)` and the minimax polynomial
  `P` of degree `d` (Remez, relative error) of `log(1 + f)/f` on `[-153/512, 103/256]`, with `φ`
  its fit against the series rounded up;
* the small arms, fitted for relative error of the whole function (Remez):
  `asinh a ≈ a·(1 + t·Qs(t))` and `atanh a ≈ a·(1 + t·Qt(t))`, `t = a² ∈ [0, T²]`;
  `acosh(1 + t) ≈ √(2t)·(1 + t·R(t))`, `t ∈ [0, T]`. An empty polynomial is the arm `a` (`√(2t)`).

The checks of the small arms (`Mathri.Asinh.AsFit`, `AcFit`, `AtFit`) are polynomials in `t`
(`u = t/2` for `acosh`) with exact rational coefficients, written out here: `sinh(a·w)/a - 1` to
degree 9 for `asinh` and `acosh` (`acosh(1 + t) = 2·arsinh √(t/2)`), and `w` less the series of
`artanh a/a` to degree 15 for `atanh`. Lean checks the identities by `ring` and the bounds by
`interval`.

With `nofma` it writes `Mathri/Asinh/F32/P<N>/NoFma/Data.lean` instead, for the FMA-free programs
(`Mathri.Asinh.F32.Pn.NoFma.Fn`), which keep the small arms of `P<N>.Data` but check the kernel
against `Mathri.Log2.LPN32Inst`, whose bound has `3·2^-21` in place of `2^-20`: `p6` needs a log
kernel of degree 7 for that (`NOFMA`, `main_nofma`). `p16` keeps its kernel
(`Mathri.Asinh.F32.P16.NoFma`).

    python tools/gen/hyp/synth_asinhf_pn32.py
    python tools/gen/hyp/synth_asinhf_pn32.py nofma
"""
import os
import struct
import sys
from fractions import Fraction as F

import mpmath as mp
import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
from leanmod import as_module

ROOT = os.path.abspath(os.path.join(__file__, '../../../..'))

mp.mp.dps = 30

FLO, FHI = F(-153, 512), F(103, 256)
NSER = 18

# N: (log degree, Qs degree, Qt degree, R degree, threshold exponent: T = 2^-e); degree -1 is no
# polynomial (the arm `a`, `√(2t)`)
TIERS = {6: (6, 1, 1, 2, 2), 16: (2, -1, -1, -1, 6)}
# the FMA-free tiers with a kernel of their own, N: (log degree, threshold exponent)
NOFMA = {6: (7, 2)}


def word32(d: float) -> int:
    return struct.unpack('<I', struct.pack('<f', d))[0]


def fval(w: int) -> float:
    return struct.unpack('<f', struct.pack('<I', w))[0]


def rnd32(x) -> float:
    return fval(word32(float(x)))


def mpf(q: F):
    return mp.mpf(q.numerator) / q.denominator


def remez(g, wt, a, b, deg, grid=600, iters=12):
    """The polynomial of degree `deg` minimizing `max |wt·(g - p)|` on `[a, b]`."""
    n = deg + 2
    xs = [a + (b - a) / 2 * (1 - mp.cos(mp.pi * i / (n - 1))) for i in range(n)]
    pts = [a + (b - a) * mp.mpf(i) / grid for i in range(grid + 1)]
    c = None
    for _ in range(iters):
        M = mp.matrix(n, n)
        r = mp.matrix(n, 1)
        for i, x in enumerate(xs):
            for k in range(deg + 1):
                M[i, k] = x ** k
            M[i, n - 1] = (-1) ** i / wt(x)
            r[i] = g(x)
        s = mp.lu_solve(M, r)
        c = [s[k] for k in range(deg + 1)]
        e = [wt(x) * (g(x) - sum(ci * x ** i for i, ci in enumerate(c))) for x in pts]
        segs, cur = [], [0]
        for i in range(1, len(pts)):
            if (e[i] >= 0) == (e[cur[0]] >= 0):
                cur.append(i)
            else:
                segs.append(cur)
                cur = [i]
        segs.append(cur)
        ext = [max(sg, key=lambda i: abs(e[i])) for sg in segs]
        while len(ext) > n:
            ext = ext[1:] if abs(e[ext[0]]) < abs(e[ext[-1]]) else ext[:-1]
        if len(ext) < n:
            break
        xs = [pts[i] for i in ext]
    return c


# ## Exact polynomials (lists of Fractions, lowest degree first)

def padd(p, q):
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)]


def pmul(p, q):
    if not p or not q:
        return []
    r = [F(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i + j] += a * b
    return r


def ppow(p, k):
    r = [F(1)]
    for _ in range(k):
        r = pmul(r, p)
    return r


def pscale(p, c):
    return [c * a for a in p]


def pshift(p, k):
    return [F(0)] * k + p


def trim(p):
    while p and p[-1] == 0:
        p = p[:-1]
    return p


def sh_poly(w):
    """`shH w t - 1` as a polynomial in `t`, `w` a polynomial in `t`."""
    r = padd(w, [F(-1)])
    for k, d in [(1, 6), (2, 120), (3, 5040), (4, 362880)]:
        r = padd(r, pshift(pscale(ppow(w, 2 * k + 1), F(1, d)), k))
    return trim(r)


def th_series():
    return [F(1, 2 * k + 1) for k in range(8)]


def peval(p, x):
    return sum(mpf(c) * x ** i for i, c in enumerate(p))


def bound_of(p, B):
    """max |p| on [0, B] by sampling, rounded up to `k/2^m`, with a margin."""
    b = mpf(B)
    m = max(abs(peval(p, b * i / 4000)) for i in range(4001))
    m = m * mp.mpf('1.15') + mp.mpf(2) ** -60
    e = int(mp.floor(mp.log(m, 2))) - 6
    return F(int(mp.ceil(m / mp.mpf(2) ** e)), 1) * F(2) ** e


# ## The fits

def fit_log(deg):
    g = lambda f: mp.log1p(f) / f if f != 0 else mp.mpf(1)
    a, b = mpf(FLO), mpf(FHI)
    cs = [rnd32(c) for c in remez(g, lambda f: 1 / g(f), a, b, deg)]
    assert all(abs(c) <= 1.5 for c in cs)
    S = lambda f: sum((-1) ** i * f ** i / (i + 1) for i in range(NSER))
    P = lambda f: sum(mp.mpf(c) * f ** i for i, c in enumerate(cs))
    pts = [a + (b - a) * mp.mpf(i) / 8000 for i in range(8001)]
    err = max(abs(P(f) / S(f) - 1) for f in pts)
    m = int(1 / (err * mp.mpf('1.1')))
    phi = F(1, m)
    return cs, phi, err


def fit_odd(kind, deg, T):
    if deg < 0:
        return []
    fn = mp.asinh if kind == 'as' else mp.atanh

    def g(t):
        a = mp.sqrt(t)
        return (fn(a) - a) / (a * t)

    def wt(t):
        a = mp.sqrt(t)
        return a * t / fn(a)
    return [rnd32(c) for c in remez(g, wt, mp.mpf(2) ** -40, mpf(T) ** 2, deg)]


def fit_ac(deg, T):
    if deg < 0:
        return []
    g = lambda t: (mp.acosh(1 + t) / mp.sqrt(2 * t) - 1) / t
    wt = lambda t: t / (mp.acosh(1 + t) / mp.sqrt(2 * t))
    return [rnd32(c) for c in remez(g, wt, mp.mpf(2) ** -40, mpf(T), deg)]


def qlit(x) -> str:
    q = F(x)
    return f'({q.numerator} / {q.denominator} : ℚ)' if q.denominator != 1 else f'({q.numerator} : ℚ)'


def qlist(cs) -> str:
    return '[' + ', '.join(qlit(c) for c in cs) + ']'


def wlist(cs) -> str:
    return '[' + ', '.join(f'0x{word32(c):08x}' for c in cs) + ']'


IV = 'interval (precision := 72) (degree := 30) (depth := 16)'


def main():
    for N, (dl, ds, dt, dr, te) in TIERS.items():
        T = F(1, 2 ** te)
        lcs, phi, lerr = fit_log(dl)
        # check the kernel against the loosest `φ` the tier allows, which spares `interval`
        # subdivisions: the log arm of `asinhf` above `T` is within `κ(1 + c/m) + c/m`,
        # `c = 2.7·2^-24`, `m = T/(1 + T)`, `κ = 1.07(φ + 2^-21) + 2^-20` (the other arms allow more)
        u = F(1, 2 ** 24)
        cm = F(27, 10) * u / (T / (1 + T))
        kmax = (F(2) ** N * u - cm) / (1 + cm)
        pmax = (kmax - F(1, 2 ** 20)) / F(107, 100) - F(1, 2 ** 21)
        pcap = F(1, int(mp.ceil(1 / (mpf(pmax) * mp.mpf('0.97')))))
        phi = max(phi, pcap)
        qs = fit_odd('as', ds, T)
        qt = fit_odd('at', dt, T)
        rc = fit_ac(dr, T)
        ch = rnd32(mp.log(2))
        # the checks of the small arms
        Qs = [F(c) for c in qs]
        Es = sh_poly(padd([F(1)], pshift(Qs, 1)))
        Bs = T * T
        es = bound_of(Es, Bs)
        # acosh: w(u) = 1 + 2u·R(2u), u = t/2 ∈ [0, T/2]
        R2 = [F(c) * F(2) ** i for i, c in enumerate(rc)]
        Ec = sh_poly(padd([F(1)], pshift(pscale(R2, F(2)), 1)))
        Bc = T / 2
        ec = bound_of(Ec, Bc)
        Qt = [F(c) for c in qt]
        Dt = trim(padd(padd([F(1)], pshift(Qt, 1)), pscale(th_series(), F(-1))))
        et = bound_of(Dt, Bs)
        # the bounds the kernel checks: half the tier's budget `2^(N-1)·2^-24` when the fit is within
        # it, which leaves the arms within `2^N·2^-24` (`Mathri.Asinh.F32.P<N>.Inst`) and spares
        # `interval` the subdivisions of a bound near the fit
        cap = F(2) ** (N - 25)
        es, ec, et = (max(e, cap) for e in (es, ec, et))
        print(f'p{N}: log degree {dl} fit 2^{float(mp.log(lerr, 2)):.2f} (phi 1/{phi.denominator}); '
              f'checked bounds asinh 2^{float(mp.log(mpf(es), 2)):.2f}, '
              f'acosh 2^{float(mp.log(mpf(ec), 2)):.2f}, atanh 2^{float(mp.log(mpf(et), 2)):.2f}')
        out = f'''/-
Generated by `tools/gen/hyp/synth_asinhf_pn32.py`; do not edit.

The data of the binary32 `asinhf_p{N}`, `acoshf_p{N}` and `atanhf_p{N}` (`Mathri.Asinh.F32.Pn.Fn`):
a log kernel of degree {dl}, the small arms below `2^-{te}`, and the kernel's checks of them.
-/
import Mathri.Asinh.F32.Pn.Fit
import FloatLib.Tactic.Interval
import FloatLib.Tactic.Interval.Constraints

namespace Mathri.Asinh.F32.P{N}.Data

open Mathri.Asinh Mathri.Log2 Mathri.F32

def W : AhWords where
  L := ⟨0x{word32(ch):08x}, {wlist(lcs)}⟩
  qs := {wlist(qs)}
  qt := {wlist(qt)}
  rc := {wlist(rc)}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem kerI : LP32Inst false W.L {qlit(ch)} {qlist(lcs)} {qlit(phi)} {N} where
  dec := by decide +kernel
  ne := by decide
  base := by
    simp only [baseL, Bool.false_eq_true, ↓reduceIte, div_one]
    have h1 := Real.log_two_gt_d9
    have h2 := Real.log_two_lt_d9
    rw [abs_le]; constructor <;> norm_num at h1 h2 ⊢ <;> linarith
  poly := by
    simp only [List.map_cons, List.map_nil, logCoefs, subCoefs, hornR, baseL, Bool.false_eq_true, ↓reduceIte]
    norm_num
    {IV}
  phi0 := by norm_num
  bound := by norm_num
  hN := by norm_num

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem asI : AsFit W.qs {qlist(qs)} {qlist(Es)} {qlit(Bs)} {qlit(es)} where
  dec := by decide +kernel
  eq t := by
    simp only [qR, List.map_cons, List.map_nil, hornR, shH]
    push_cast
    ring
  bnd := by
    simp only [qR, List.map_cons, List.map_nil, hornR]
    norm_num
    {IV}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem acI : AcFit W.rc {qlist(rc)} {qlist(Ec)} {qlit(Bc)} {qlit(ec)} where
  dec := by decide +kernel
  eq u := by
    simp only [qR, List.map_cons, List.map_nil, hornR, shH]
    push_cast
    ring
  bnd := by
    simp only [qR, List.map_cons, List.map_nil, hornR]
    norm_num
    {IV}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem atI : AtFit W.qt {qlist(qt)} {qlist(Dt)} {qlit(Bs)} {qlit(et)} where
  dec := by decide +kernel
  eq t := by
    simp only [qR, List.map_cons, List.map_nil, hornR, thS]
    push_cast
    ring
  bnd := by
    simp only [qR, List.map_cons, List.map_nil, hornR]
    norm_num
    {IV}

end Mathri.Asinh.F32.P{N}.Data
'''
        path = os.path.join(ROOT, 'Mathri', 'Asinh', 'F32', f'P{N}', 'Data.lean')
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, 'w') as f:
            f.write(as_module(out))


def main_nofma():
    """`Mathri/Asinh/F32/P<N>/NoFma/Data.lean`: a log kernel (`L`) against the obligations of
    `Mathri.Log2.LPN32Inst` (`kerI`); the program keeps the small arms of `P<N>.Data`."""
    for N, (dl, te) in NOFMA.items():
        T = F(1, 2 ** te)
        lcs, phi, lerr = fit_log(dl)
        # the loosest `φ` the log arm of `asinhf` above `T` allows: `κ(1 + c/m) + c/m`,
        # `c = 3.1·2^-24` (`asn_arg`), `m = T/(1 + T)`, `κ = 1.07(φ + 2^-21) + 3·2^-21`
        u = F(1, 2 ** 24)
        cm = F(31, 10) * u / (T / (1 + T))
        kmax = (F(2) ** N * u - cm) / (1 + cm)
        pmax = (kmax - F(3, 2 ** 21)) / F(107, 100) - F(1, 2 ** 21)
        pcap = F(1, int(mp.ceil(1 / (mpf(pmax) * mp.mpf('0.97')))))
        phi = max(phi, pcap)
        ch = rnd32(mp.log(2))
        print(f'p{N} nofma: log degree {dl} fit 2^{float(mp.log(lerr, 2)):.2f} (phi 1/{phi.denominator})')
        out = f'''/-
Generated by `tools/gen/hyp/synth_asinhf_pn32.py nofma`; do not edit.

The log kernel of the FMA-free binary32 `asinhf_p{N}`, `acoshf_p{N}` and `atanhf_p{N}`
(`Mathri.Asinh.F32.Pn.NoFma.Fn`): degree {dl}, against the obligations of `Mathri.Log2.LPN32Inst`.
-/
import Mathri.Log2.F32.NoFma.PnKernel
import FloatLib.Tactic.Interval
import FloatLib.Tactic.Interval.Constraints

namespace Mathri.Asinh.F32.P{N}.NoFma.Data

open Mathri.Log2 Mathri.F32

def L : LP32Words := ⟨0x{word32(ch):08x}, {wlist(lcs)}⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem kerB : LP32Inst false L {qlit(ch)} {qlist(lcs)} {qlit(phi)} 20 where
  dec := by decide +kernel
  ne := by decide
  base := by
    simp only [baseL, Bool.false_eq_true, ↓reduceIte, div_one]
    have h1 := Real.log_two_gt_d9
    have h2 := Real.log_two_lt_d9
    rw [abs_le]; constructor <;> norm_num at h1 h2 ⊢ <;> linarith
  poly := by
    simp only [List.map_cons, List.map_nil, logCoefs, subCoefs, hornR, baseL, Bool.false_eq_true, ↓reduceIte]
    norm_num
    {IV}
  phi0 := by norm_num
  bound := by norm_num
  hN := by norm_num

theorem kerI : LPN32Inst false L {qlit(ch)} {qlist(lcs)} {qlit(phi)} {N} 20 where
  base := kerB
  bound := by norm_num
  hN := by norm_num

end Mathri.Asinh.F32.P{N}.NoFma.Data
'''
        path = os.path.join(ROOT, 'Mathri', 'Asinh', 'F32', f'P{N}', 'NoFma', 'Data.lean')
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, 'w', encoding='utf-8') as f:
            f.write(as_module(out, private=r'kerB'))


if __name__ == '__main__':
    if sys.argv[1:] == ['nofma']:
        main_nofma()
    else:
        main()
