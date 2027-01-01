#!/usr/bin/env python3
"""Write `Mathri/Log2/F32/P<N>/Data.lean` for each tier `N` of the binary32 `log2f_pN` and `logf_pN`
(`Mathri.Log2.F32.PnFn`): the words of the program in both bases (`P2` for `log2f`, `PE` for
`logf`) and the kernel's checks of them against the obligations of `LP32Inst` (`inst2`, `instE`).

For each base `b` (`2` and `e`, with `L = log b`), all in binary32 words:

* `C = RN32(log_b 2)`: `1` in base `2`, `RN32(log 2)` in base `e`;
* `C0 … Cd`: the minimax polynomial of degree `d` (Remez, on relative error) of `log(1 + f)/(L·f)`
  on the whole range of `f = z - 1`, `[-153/512, 103/256]`, rounded to binary32.

`φ` is the largest `1/m` (integer `m`) that the tier's bound `N` allows: `LP32Inst.bound`,
`1.07·(φ + 2^-21) + 2^-20 ≤ 2^N·2^-24`. The script checks with `mpmath` on a fine grid that the fit
is within `0.9·φ` of the partial sum `S` of the series to degree 18, relatively (`|P - S| ≤ φ·S`);
Lean checks it again with `interval`, and the words by `decide`.

    python tools/gen/log/synth_log_pn32.py

With `nofma` it writes `Mathri/Log2/F32/P<N>/NoFma/Data.lean` instead: the FMA-free programs
(`Mathri.Log2.F32.NoFma.PnFn`) on the same words, against `LPN32Inst`, whose bound has `3·2^-21`
in place of `2^-20` (`main_nofma`).

    python tools/gen/log/synth_log_pn32.py nofma
"""
import os
import struct
from fractions import Fraction as F

import mpmath as mp
import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
from leanmod import as_module

ROOT = os.path.abspath(os.path.join(__file__, '../../../..'))

mp.mp.dps = 30

# the range of `f`: `z ∈ [359/512, 359/256]` (`Mathri.Log2.lq32_red_word`)
FLO, FHI = F(-153, 512), F(103, 256)
NSER = 18

# (N, degree): the tiers
TIERS = [(6, 6), (16, 2), (19, 1)]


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


def tier(b2: bool, N: int, deg: int, slack=F(1, 2 ** 20)):
    """The words and `φ` of a tier; `slack` is the bound's term for the roundings: `2^-20` with
    FMA (`LP32Inst.bound`), `3·2^-21` without (`LPN32Inst.bound`)."""
    L = mp.log(2) if b2 else mp.mpf(1)
    g = lambda f: (mp.log1p(f) / f if f != 0 else mp.mpf(1)) / L
    a, b = mpf(FLO), mpf(FHI)
    cs = [rnd32(c) for c in remez(g, lambda f: 1 / g(f), a, b, deg)]
    assert all(abs(c) <= 1.5 for c in cs)
    # φ: the largest `1/m` the bound allows
    cap = ((F(2) ** N / 2 ** 24 - slack) / F(107, 100)) - F(1, 2 ** 21)
    m = int(1 / cap) + 1
    phi = F(1, m)
    assert F(107, 100) * (phi + F(1, 2 ** 21)) + slack <= F(2) ** N / 2 ** 24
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
theorem {name} : LP32Inst {"true" if b2 else "false"} {P} {qlit(ch)}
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


def ninst(name: str, b2: bool, N: int, ch: float, cs, phi: F, base: str, M: int) -> str:
    """An FMA-free instance (`LPN32Inst`) on the FMA instance `base` at tier `M`."""
    cl = ', '.join(qlit(c) for c in cs)
    P = 'P2' if b2 else 'PE'
    return f'''theorem {name} : LPN32Inst {"true" if b2 else "false"} F32.P{N}.Data.{P} {qlit(ch)}
    [{cl}]
    ({phi.numerator} / {phi.denominator} : ℚ) {N} {M} where
  base := {base}
  bound := by norm_num
  hN := by norm_num
'''


def main_nofma():
    """`Mathri/Log2/F32/P<N>/NoFma/Data.lean`: the FMA-free instances (`instN2`, `instNE`) on the
    words of `P<N>/Data.lean`. Where the tier's `φ` leaves room for the FMA-free bound they take the
    FMA instance; otherwise a new one at tier `20`, with the largest `φ` the FMA-free bound allows."""
    for N, deg in TIERS:
        parts, notes = [], []
        for b2, nm, fn in ((True, 'instN2', 'inst2'), (False, 'instNE', 'instE')):
            ch, cs, phi = tier(b2, N, deg)
            if F(107, 100) * (phi + F(1, 2 ** 21)) + F(3, 2 ** 21) <= F(2) ** N / 2 ** 24:
                parts.append(ninst(nm, b2, N, ch, cs, phi, f'F32.P{N}.Data.{fn}', N))
                notes.append(f'`{nm}` on `{fn}`')
            else:
                ch, cs, phin = tier(b2, N, deg, F(3, 2 ** 21))
                P = 'P2' if b2 else 'PE'
                parts.append(inst(f'{fn}N', f'F32.P{N}.Data.{P}', b2, 20, ch, cs, phin))
                parts.append(ninst(nm, b2, N, ch, cs, phin, f'{fn}N', 20))
                notes.append(f'`{nm}` with its own `φ`')
        out = f'''/-
Generated by `tools/gen/log/synth_log_pn32.py nofma`; do not edit.

The FMA-free binary32 `log2f_p{N}` and `logf_p{N}` (`Mathri.Log2.F32.NoFma.PnFn`): the words of
`Mathri.Log2.F32.P{N}.Data`, against the obligations of `Mathri.Log2.LPN32Inst`:
{', '.join(notes)}.
-/
import Mathri.Log2.F32.NoFma.PnKernel
import Mathri.Log2.F32.P{N}.Data
import FloatLib.Tactic.Interval
import FloatLib.Tactic.Interval.Constraints

namespace Mathri.Log2.F32.P{N}.NoFma.Data

open Mathri.Log2 Mathri.F32

{chr(10).join(parts)}
end Mathri.Log2.F32.P{N}.NoFma.Data
'''
        path = os.path.join(ROOT, 'Mathri', 'Log2', 'F32', f'P{N}', 'NoFma', 'Data.lean')
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, 'w', encoding='utf-8', newline='\n') as f:
            f.write(as_module(out, private=r'^(inst2N|instEN)$'))


def main():
    for N, deg in TIERS:
        ch2, cs2, phi2 = tier(True, N, deg)
        che, cse, phie = tier(False, N, deg)
        out = f'''/-
Generated by `tools/gen/log/synth_log_pn32.py`; do not edit.

The data of the binary32 `log2f_p{N}` (`P2`) and `logf_p{N}` (`PE`) (`Mathri.Log2.F32.PnFn`): a
polynomial of degree {deg} in `f = z - 1`, and the kernel's checks of it against the obligations of
`Mathri.Log2.LP32Inst` (`inst2`, `instE`).
-/
import Mathri.Log2.F32.PnKernel
import FloatLib.Tactic.Interval
import FloatLib.Tactic.Interval.Constraints

namespace Mathri.Log2.F32.P{N}.Data

open Mathri.Log2 Mathri.F32

{words('P2', ch2, cs2)}
{words('PE', che, cse)}
{inst('inst2', 'P2', True, N, ch2, cs2, phi2)}
{inst('instE', 'PE', False, N, che, cse, phie)}
end Mathri.Log2.F32.P{N}.Data
'''
        path = os.path.join(ROOT, 'Mathri', 'Log2', 'F32', f'P{N}', 'Data.lean')
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, 'w') as f:
            f.write(as_module(out))


if __name__ == '__main__':
    import sys
    if sys.argv[1:] == ['nofma']:
        main_nofma()
    else:
        main()
