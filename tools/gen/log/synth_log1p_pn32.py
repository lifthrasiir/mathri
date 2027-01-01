#!/usr/bin/env python3
"""Write `Mathri/Log1p/F32/P<N>/Data.lean` for each tier `N` of the binary32 `log1pf_pN`
(`Mathri.Log1p.F32.PnFn`): the words of the program (`PE`) and the kernel's checks of them against
the obligations of `Mathri.Log1p.L1P32Inst` (`instE`).

In binary32 words, with `L = log b`:

* `C = RN32(log_b 2)`;
* `C0 … Cd`: the minimax polynomial of degree `d` (Remez, on relative error) of `log(1 + f)/(L·f)`
  on the range of `f = RN((1 + x)·2^-k - 1)`, `[-153/512 - 2^-20, 103/256 + 2^-20]`
  (`Mathri.Log1p.l1p32_red`), rounded to binary32.

`φ` is the largest `1/m` (integer `m`) that the tier's bound `N` allows: `L1P32Inst.bound`,
`1.07·(φ + 2^-21) + 3·2^-21 + 2^-22 ≤ 2^N·2^-24`, which covers the programs with and without FMA.
The script checks with `mpmath` on a fine grid that the fit is within `0.9·φ` of the partial sum
`S` of the series to degree 18, relatively (`|P - S| ≤ φ·S`); Lean checks it again with `interval`,
and the words by `decide`.

    .venv/bin/python tools/gen/log/synth_log1p_pn32.py [BASE [MODULE_PREFIX]]

`BASE` is `e` (default) or `2`; `MODULE_PREFIX` (default `Mathri.Log1p.F32`) places the output, for
another family that runs the same program (`log2p1f`: `2 Mathri.Log2p1.F32`), in
`<MODULE_PREFIX>.P<N>.Data`.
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

FLO, FHI = F(-153, 512) - F(1, 2 ** 20), F(103, 256) + F(1, 2 ** 20)
NSER = 18

# (N, degree): the tiers
TIERS = [(6, 6), (16, 2)]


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


def tier(b2: bool, N: int, deg: int):
    """The words and `φ` of a tier."""
    L = mp.log(2) if b2 else mp.mpf(1)
    g = lambda f: (mp.log1p(f) / f if f != 0 else mp.mpf(1)) / L
    a, b = mpf(FLO), mpf(FHI)
    cs = [rnd32(c) for c in remez(g, lambda f: 1 / g(f), a, b, deg)]
    assert all(abs(c) <= 1.5 for c in cs)
    cap = (F(2) ** N / 2 ** 24 - F(3, 2 ** 21) - F(1, 2 ** 22)) / F(107, 100) - F(1, 2 ** 21)
    m = int(1 / cap) + 1
    phi = F(1, m)
    assert F(107, 100) * (phi + F(1, 2 ** 21)) + F(3, 2 ** 21) + F(1, 2 ** 22) <= F(2) ** N / 2 ** 24
    S = lambda f: sum((-1) ** i * f ** i / (i + 1) for i in range(NSER)) / L
    P = lambda f: sum(mp.mpf(c) * f ** i for i, c in enumerate(cs))
    pts = [a + (b - a) * mp.mpf(i) / 8000 for i in range(8001)]
    err = max(abs(P(f) / S(f) - 1) for f in pts)
    assert err <= mpf(phi) * mp.mpf('0.9'), (b2, N, err, phi)
    ch = 1.0 if b2 else rnd32(mp.log(2))
    print(f'base {"2" if b2 else "e"} p{N}: degree {deg}, fit 2^{float(mp.log(err, 2)):.3f}, '
          f'phi 1/{m}')
    return ch, cs, phi


def qlit(x) -> str:
    q = F(x)
    return f'({q.numerator} / {q.denominator} : ℚ)' if q.denominator != 1 else f'({q.numerator} : ℚ)'


def words(name: str, ch: float, cs) -> str:
    ws = ', '.join(f'0x{word32(c):08x}' for c in cs)
    return f'''def {name} : LP32Words where
  wCH := 0x{word32(ch):08x}
  cs := [{ws}]
'''


def inst(name: str, P: str, b2: bool, N: int, ch: float, cs, phi: F) -> str:
    cl = ', '.join(qlit(c) for c in cs)
    base = ('simp only [baseL, ↓reduceIte]\n    rw [div_self (Real.log_pos (by norm_num)).ne\']\n'
            '    norm_num' if b2 else
            'simp only [baseL, Bool.false_eq_true, ↓reduceIte, div_one]\n'
            '    have h1 := Real.log_two_gt_d9\n    have h2 := Real.log_two_lt_d9\n'
            '    rw [abs_le]; constructor <;> norm_num at h1 h2 ⊢ <;> linarith')
    return f'''set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem {name} : L1P32Inst {"true" if b2 else "false"} {P} {qlit(ch)}
    [{cl}]
    ({phi.numerator} / {phi.denominator} : ℚ) {N} where
  dec := by decide +kernel
  ne := by decide
  base := by
    {base}
  poly := by
    simp only [List.map_cons, List.map_nil, logCoefs, subCoefs, hornR, baseL{"" if b2 else ", Bool.false_eq_true"}, ↓reduceIte]
    norm_num
    interval (precision := 64) (degree := 30) (depth := 16)
  phi0 := by norm_num
  bound := by norm_num
  hN := by norm_num
'''


def main():
    b2 = (sys.argv[1:2] or ['e'])[0] == '2'
    prefix = (sys.argv[2:3] or ['Mathri.Log1p.F32'])[0]
    P, I = ('P2', 'inst2') if b2 else ('PE', 'instE')
    for N, deg in TIERS:
        ch, cs, phi = tier(b2, N, deg)
        mod = f'{prefix}.P{N}.Data'
        out = f'''/-
Generated by `tools/gen/log/synth_log1p_pn32.py{"" if (not b2 and prefix == "Mathri.Log1p.F32") else f" {sys.argv[1]} {prefix}"}`; do not edit.

The data of the binary32 `pN` program of `log_{"2" if b2 else "e"}(1 + x)` at `N = {N}` (`Mathri.Log1p.F32.PnFn`): a
polynomial of degree {deg} in `f`, and the kernel's checks of it against the obligations of
`Mathri.Log1p.L1P32Inst` (`{I}`).
-/
import Mathri.Log1p.F32.PnKernel
import FloatLib.Tactic.Interval
import FloatLib.Tactic.Interval.Constraints

namespace {mod}

open Mathri.Log1p Mathri.Log2 Mathri.F32

{words(P, ch, cs)}
{inst(I, P, b2, N, ch, cs, phi)}
end {mod}
'''
        path = os.path.join(ROOT, *mod.split('.')) + '.lean'
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, 'w', encoding='utf-8', newline='\n') as f:
            f.write(as_module(out))


if __name__ == '__main__':
    main()
