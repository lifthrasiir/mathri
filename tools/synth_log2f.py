#!/usr/bin/env python3
"""Write `Mathri/Log2/F32/Inst.lean`: the binary32 `log2` (`Mathri.Log2.F32.Fn`).

* `C1 … C7`, the binary64 values nearest to `(-1)^(j+1)/(j·log 2)`, the polynomial of the correctly
  rounded function;
* `Q1 Q2 Q3`, the polynomial of the faithful one (`Mathri.Log2.F32.P0.Fn`): the least-squares fit of
  `log2 (1 + w)/w` on Chebyshev nodes of `|w| ≤ 1/256`, rounded to binary64, within `3/4·2^-27` of
  the Taylor polynomial of degree `7` over `log 2` (checked here on a grid, and by `interval` in Lean);
* for `i = 0..127`, with `[zlo, zhi)` the values of the binary64 words `OFF + i·2^45` and
  `OFF + (i+1)·2^45`: `R[i]`, the multiple of `2^-28` nearest to `2/(zlo + zhi)`; `Lh[i]`, the
  multiple of `2^-44` nearest to `λ = -log2 R[i]`; `Ll[i]`, the binary64 value nearest to
  `λ - Lh[i]`. The interval of index 76 contains `1` and has `R = 1`, `Lh = Ll = 0`.

Everything is computed exactly with rationals (`log` to 200 bits by its series in
`(r - 1)/(r + 1)`), and checked here against the obligations `Mathri.Log2.l2EntryOK` and
`Mathri.Log2.l2PolyOK` states; Lean checks them again, against its own enclosures. The hard cases
are those of `Mathri.TMD.log2fHard`, read from `Mathri/Log2/F32/CR/TMD.lean`.

    python tools/synth_log2f.py         # writes Mathri/Log2/F32/Inst.lean
"""
import math
import os
import re
import struct
from fractions import Fraction as F
from leanmod import as_module

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT = os.path.join(ROOT, 'Mathri', 'Log2', 'F32', 'Inst.lean')
TMD = os.path.join(ROOT, 'Mathri', 'Log2', 'F32', 'CR', 'TMD.lean')

OFF = 0x3fe66aaaaaaaaaab
STEP = 1 << 45
I_ONE = 76
PREC = 200


def word(d: float) -> int:
    return struct.unpack('<Q', struct.pack('<d', d))[0]


def wval(w: int) -> F:
    return F(*struct.unpack('<d', struct.pack('<Q', w))[0].as_integer_ratio())


def ln(r: F) -> F:
    """`log r` to about `2^-PREC`, by `2·atanh((r - 1)/(r + 1))`."""
    t = (r - 1) / (r + 1)
    t2 = t * t
    s, p, k = F(0), t, 0
    while True:
        term = p / (2 * k + 1)
        s += term
        if abs(term) < F(1, 2 ** (PREC + 8)):
            return 2 * s
        p = F(round(p * t2 * 2 ** (PREC + 40)), 2 ** (PREC + 40))
        k += 1


LN2 = ln(F(2))


def nearest_f64(q: F) -> float:
    return float(q)  # correctly rounded


def coefficients():
    return [nearest_f64(F((-1) ** (j + 1)) / (j * LN2)) for j in range(1, 8)]


def tables():
    R, Lh, Ll = [], [], []
    for i in range(128):
        zlo, zhi = wval(OFF + i * STEP), wval(OFF + (i + 1) * STEP)
        if i == I_ONE:
            assert zlo <= 1 <= zhi
            r, lh, ll = F(1), F(0), 0.0
        else:
            r = F(round(2 / (zlo + zhi) * 2 ** 28), 2 ** 28)
            lam = -ln(r) / LN2
            lh = F(round(lam * 2 ** 44), 2 ** 44)
            ll = nearest_f64(lam - lh)
            # the obligations of `l2EntryOK` other than the kernel's enclosure of `λ`
            assert zhi <= 1 or 1 <= zlo
            dlo, dhi = abs(zlo - 1), abs(zhi - 1)
            assert min(dlo, dhi) >= F(1, 512)
            assert max(abs(zlo * r - 1), abs(zhi * r - 1)) <= F(3, 2) * min(dlo, dhi)
            assert abs(lh + F(ll) - lam) <= F(1, 2 ** 96)
        assert F(7, 10) <= zlo and zhi <= F(141, 100)
        assert 0 < r <= F(3, 2) and (r * 2 ** 28).denominator == 1
        assert (lh * 2 ** 44).denominator == 1 and abs(lh) <= F(52, 100)
        assert abs(F(ll)) <= F(1, 2 ** 44)
        assert abs(zlo * r - 1) <= F(1, 256) and abs(zhi * r - 1) <= F(1, 256)
        R.append(float(r))
        Lh.append(float(lh))
        Ll.append(ll)
    return R, Lh, Ll


def check_poly(C):
    L0 = F(235865763225513294137944142764154484399, 2 ** 128)
    L1 = F(235865763225513294137944142764154484401, 2 ** 128)
    tot = F(0)
    for j, c in enumerate(C, 1):
        s = F((-1) ** (j + 1))
        d = max(abs(F(c) - s / (j * L0)), abs(F(c) - s / (j * L1)))
        tot += F(1, 256) ** (j - 1) * d
    assert tot <= F(1, 2 ** 55), float(tot)


QB = F(3, 4) / 2 ** 27  # `L2QInst.approx`


def solve(A, b):
    """Gaussian elimination on rationals."""
    n = len(b)
    M = [row[:] + [b[i]] for i, row in enumerate(A)]
    for c in range(n):
        p = next(r for r in range(c, n) if M[r][c] != 0)
        M[c], M[p] = M[p], M[c]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c] / M[c][c]
                M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return [M[i][n] / M[i][i] for i in range(n)]


def taylor7(w: F) -> F:
    """The Taylor polynomial of `log (1 + w)/w`, of degree `6`."""
    return sum(F((-1) ** k) * w ** k / (k + 1) for k in range(7))


def p0_coefficients():
    """The least-squares fit of `log2 (1 + w)/w` by `c1 + c2·w + c3·w²` on 64 Chebyshev nodes of
    `|w| ≤ 1/256`, rounded to binary64, and the maximum of its distance to the Taylor polynomial over
    `log 2` on a grid."""
    nodes = [F(math.cos(math.pi * (i + 0.5) / 64)) / 256 for i in range(64)]
    ys = [ln(1 + w) / (w * LN2) for w in nodes]
    A = [[sum(w ** (i + j) for w in nodes) for j in range(3)] for i in range(3)]
    b = [sum(y * w ** i for w, y in zip(nodes, ys)) for i in range(3)]
    Q = [nearest_f64(c) for c in solve(A, b)]
    q = [F(c) for c in Q]
    err = max(abs(q[0] + w * (q[1] + w * q[2]) - taylor7(w) / LN2)
              for w in (F(i - 2000, 2000 * 256) for i in range(4001)))
    assert err <= QB * F(99, 100), float(err / QB)
    assert abs(q[0]) <= F(1443, 1000) and abs(q[1]) <= F(73, 100) and abs(q[2]) <= F(49, 100)
    return Q, err


def rat(d: float) -> str:
    q = F(d)
    return f'({q.numerator} / {q.denominator} : ℚ)'


def hard_cases():
    src = open(TMD, encoding='utf-8').read()
    body = src.split('-- BEGIN log2fHard')[1].split('-- END log2fHard')[0]
    return re.findall(r'\((0x[0-9a-f]+), (0x[0-9a-f]+)\)', body)


def table(name, xs):
    ws = [f'0x{word(x):016x}#64' for x in xs]
    rows = [', '.join(ws[k:k + 4]) for k in range(0, len(ws), 4)]
    return f'  {name} := [\n    ' + ',\n    '.join(rows) + ']'


def main():
    C = coefficients()
    check_poly(C)
    Q, qerr = p0_coefficients()
    print(f'p0: Q = {", ".join(q.hex() for q in Q)}, within {float(qerr / QB):.4f}·3/4·2^-27')
    R, Lh, Ll = tables()
    hard = hard_cases()
    cs = ' '.join(rat(c) for c in C)
    qs = ' '.join(rat(c) for c in Q)
    if hard:
        hard_ok = '''set_option maxRecDepth 100000 in
theorem hard_ok : l2HardOK W ex Mathri.TMD.log2fHard = true := by
  float_decide [l2HardOK, l2F, Mathri.Exp2.e2ExF, l2KerF, l2KerG, l2PolyTail, l2PolyF, l2Tab, extF, rndF, cvt64F, f64w,
    wAdd, wOff, w1024, wOne, W, ex, Mathri.TMD.log2fHard]'''
    else:
        hard_ok = '''theorem hard_ok : l2HardOK W ex Mathri.TMD.log2fHard = true := rfl'''
    coef = '\n'.join(f'  wC{j} := 0x{word(c):016x}' for j, c in enumerate(C, 1))
    out = f'''/-
Generated by `tools/synth_log2f.py`; do not edit.

The binary32 `log2` (`Mathri.Log2.F32.Fn`): `mathri_log2f_p0`, faithful in every rounding mode with
no axiom (`Mathri.Log2.F32.P0.Fn`, `Mathri.Log2.F32.AnyMode.Spec`; its FMA-free variant in
round-to-nearest), and `mathri_log2f_cr`, correctly rounded under `Mathri.TMD.log2f_tmd`,
with its hard cases (none) as exceptions. Both share the tables, which hold `R ≈ 1/z` on 128
intervals of `z` and `Lh + Ll ≈ -log2 R`. The coefficients of `cr` are the binary64 values nearest
to `(-1)^(j+1)/(j·log 2)` (`L2Inst`); those of `p0` are a fit of degree `3`, checked by `interval`
(`L2QInst`).
-/
import Mathri.Log2.F32.Spec
import Mathri.Log2.F32.P0.NoFma
import Mathri.Log2.F32.AnyMode.Spec
import FloatLib.Tactic.Interval

namespace Mathri.Log2.F32.Inst

open Mathri.Log2 Mathri.F64

def W : L2Words where
{coef}
{table('R', R)}
{table('Lh', Lh)}
{table('Ll', Ll)}

set_option maxRecDepth 100000 in
theorem inst : L2Inst W {cs} where
  dec := by decide +kernel
  bnd := by norm_num [abs_le]
  tab := by decide +kernel
  poly := by decide +kernel

/-- The coefficient words of `p0`. -/
def q1 : Nat := 0x{word(Q[0]):016x}
def q2 : Nat := 0x{word(Q[1]):016x}
def q3 : Nat := 0x{word(Q[2]):016x}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem qinst : L2QInst q1 q2 q3 {qs} where
  dec := by decide +kernel
  bnd := by norm_num [abs_le]
  approx := by
    push_cast
    interval (precision := 128) (degree := 40) (depth := 20)

/-- The hard cases of the axiom, as words. -/
def ex : List (BitVec 32 × BitVec 32) :=
  Mathri.TMD.log2fHard.map fun p => (BitVec.ofNat 32 p.1, BitVec.ofNat 32 p.2)

theorem ex_ok : ex.all (fun p => (Mathri.TMD.log2fHard.lookup p.1.toNat).isSome) = true := by
  decide +kernel

{hard_ok}

/-- The faithful function, in every rounding mode. -/
def p0 : CertifiedLog2f where
  fn := l2qFnW W q1 q2 q3 "mathri_log2f_p0"
  p := 0
  theorem_ := "Mathri.Log2.F32.Inst.p0"
  sound := l2qFnW_faithful_rn inst.tab qinst _

/-- `p0` is faithful in every rounding mode. -/
theorem p0_any (m : Mathri.IR.Mode) : Log2Spec32 (p0.fn.runM m) 0 :=
  l2qFnW_faithful inst.tab qinst _ m

/-- The FMA-free variant of the faithful function. -/
def p0NoFma : CertifiedLog2f where
  fn := l2nFn W q1 q2 q3 "mathri_log2f_p0"
  p := 0
  theorem_ := "Mathri.Log2.F32.Inst.p0NoFma"
  sound := l2nFn_faithful inst.tab qinst _

/-- The correctly rounded function. -/
def cr : CertifiedLog2fCR where
  fn := l2Fn W ex "mathri_log2f_cr"
  theorem_ := "Mathri.Log2.F32.Inst.cr"
  sound := l2Fn_cr inst ex _ ex_ok Mathri.TMD.log2f_tmd hard_ok

end Mathri.Log2.F32.Inst
'''
    with open(OUT, 'w', encoding='utf-8', newline='\n') as f:
        f.write(as_module(out))


if __name__ == '__main__':
    main()
