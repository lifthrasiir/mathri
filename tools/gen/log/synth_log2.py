#!/usr/bin/env python3
"""Write `Mathri/Log2/F64/Data.lean`, the data of the binary64 `log2` (`Mathri.Log2.F64.Fn`), and
`Mathri/Log2/F64/Inst.lean`, its certified functions.

The fast path (`W`):

* `C1h + C1l` and `C2h + C2l`, double-doubles of `1/log 2` and `-1/(2·log 2)`; `C3 … C9`, the
  binary64 values nearest to `(-1)^(j+1)/(j·log 2)`;
* for `i = 0..127`, with `[zlo, zhi)` the values of the binary64 words `OFF + i·2^45` and
  `OFF + (i+1)·2^45`: `R[i]`, the multiple of `2^-28` nearest to `2/(zlo + zhi)`; `Lh[i]`, the
  multiple of `2^-42` nearest to `λ = -log2 R[i]`; `Ll[i]`, the binary64 value nearest to
  `λ - Lh[i]`. The interval of index 76 contains `1` and has `R = 1`, `Lh = Ll = 0`.

The accurate path (`D`, `Mathri.Log2.F64.CR.Acc`): `Rn[i] = R[i]·2^43`; `Lam[i]`, the integer nearest
to `(λ + 1)·2^256`; `C[j-1]`, the integer nearest to `2^127/(j·log 2)` for `j = 1..16`.

Everything is computed exactly with rationals (`log` to 320 bits by its series in
`(r - 1)/(r + 1)`), and checked here against the obligations the Lean modules state; Lean checks
them again, against its own enclosures.

    python tools/gen/log/synth_log2.py                 # writes Mathri/Log2/F64/{Data,Inst}.lean
    python tools/gen/log/synth_log2.py --test N [FILE] # runs the models on N random inputs (and on the
                                               # hard cases listed in FILE, CORE-MATH's log2.wc)
"""
import math
import os
import random
import struct
import sys
from fractions import Fraction as F
import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
from leanmod import as_module

ROOT = os.path.abspath(os.path.join(__file__, '../../../..'))
OUT = os.path.join(ROOT, 'Mathri', 'Log2', 'F64', 'Data.lean')
OUT_INST = os.path.join(ROOT, 'Mathri', 'Log2', 'F64', 'Inst.lean')

OFF = 0x3fe66aaaaaaaaaab
STEP = 1 << 45
I_ONE = 76
PREC = 320
NC = 16


def word(d: float) -> int:
    return struct.unpack('<Q', struct.pack('<d', d))[0]


def dval(w: int) -> float:
    return struct.unpack('<d', struct.pack('<Q', w))[0]


def wval(w: int) -> F:
    return F(*dval(w).as_integer_ratio())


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


def coefficients():
    c = [F((-1) ** (j + 1)) / (j * LN2) for j in range(1, 10)]
    c1h = float(c[0])
    c1l = float(c[0] - F(c1h))
    c2h = float(c[1])
    c2l = float(c[1] - F(c2h))
    return [c1h, c1l, c2h, c2l] + [float(x) for x in c[2:]]


def tables():
    R, Lh, Ll, Rn, Lam = [], [], [], [], []
    for i in range(128):
        zlo, zhi = wval(OFF + i * STEP), wval(OFF + (i + 1) * STEP)
        if i == I_ONE:
            assert zlo <= 1 <= zhi
            r, lh, ll, lam = F(1), F(0), 0.0, 2 ** 256
        else:
            r = F(round(2 / (zlo + zhi) * 2 ** 28), 2 ** 28)
            lm = -ln(r) / LN2
            lh = F(round(lm * 2 ** 42), 2 ** 42)
            ll = float(lm - lh)
            lam = round((lm + 1) * 2 ** 256)
            # the obligations of the table other than the kernel's enclosures
            assert zhi <= 1 or 1 <= zlo
            dlo, dhi = abs(zlo - 1), abs(zhi - 1)
            assert min(dlo, dhi) >= F(1, 512)
            wmax = max(abs(zlo * r - 1), abs(zhi * r - 1))
            assert wmax <= F(3, 2) * min(dlo, dhi)
            assert abs(lh + F(ll) - lm) <= F(1, 2 ** 96)
            assert abs(F(lam, 2 ** 256) - 1 - lm) <= F(1, 2 ** 250)
        assert F(7, 10) <= zlo and zhi <= F(141, 100)
        assert 0 < r <= F(3, 2) and (r * 2 ** 28).denominator == 1
        assert (lh * 2 ** 42).denominator == 1 and abs(lh) <= F(52, 100)
        assert abs(F(ll)) <= F(1, 2 ** 43)
        assert abs(zlo * r - 1) <= F(1, 256) and abs(zhi * r - 1) <= F(1, 256)
        R.append(float(r))
        Lh.append(float(lh))
        Ll.append(ll)
        Rn.append(int(r * 2 ** 43))
        Lam.append(lam)
    return R, Lh, Ll, Rn, Lam


def check_poly(C):
    """The fast path's polynomial: `Σ |w|^(j-1)·|cⱼ - (-1)^(j+1)/(j·L)|` over `|w| ≤ 1/256`."""
    L0 = F(235865763225513294137944142764154484399, 2 ** 128)
    L1 = F(235865763225513294137944142764154484401, 2 ** 128)
    cs = [F(C[0]) + F(C[1]), F(C[2]) + F(C[3])] + [F(c) for c in C[4:]]
    tot = F(0)
    for j, c in enumerate(cs, 1):
        s = F((-1) ** (j + 1))
        d = max(abs(c - s / (j * L0)), abs(c - s / (j * L1)))
        tot += F(1, 256) ** (j - 1) * d
    assert tot <= F(1, 2 ** 70), float(tot)
    # `p0`'s seven (`l64PolyOK7`): `C1h + C1l`, `C2h` and `C3 … C7`
    tot = F(0)
    for j, c in enumerate([cs[0], F(C[2])] + cs[2:7], 1):
        s = F((-1) ** (j + 1))
        d = max(abs(c - s / (j * L0)), abs(c - s / (j * L1)))
        tot += F(1, 256) ** (j - 1) * d
    assert tot <= F(1, 2 ** 61), float(tot)


def acc_coefficients():
    return [round(F(2 ** 127) / (j * LN2)) for j in range(1, NC + 1)]


def hor_bound(cs):
    """A bound on Horner's partial sums for `a ≤ 2^120`, and that the subtractions stay positive."""
    if len(cs) == 1:
        return cs[0]
    b = hor_bound(cs[1:])
    assert b // 256 <= cs[0]
    return cs[0] + b // 256


# ---------------------------------------------------------------------------------------------
# The models, for the self-test

def tab(T, iw):
    return T[(iw % 2 ** 32) % len(T)]


def ker(W, x, a):
    C1h, C1l, C2h, C2l, C3, C4, C5, C6, C7, C8, C9, R, Lh, Ll = W
    fma = math.fma
    ix = word(x)
    u = (ix + (2 ** 62 - OFF)) % 2 ** 64
    kk = u >> 52
    iw = u >> 45
    z = dval((ix - (kk << 52) + 0x4000000000000000) % 2 ** 64)
    r = tab(R, iw)
    zr = z * r
    zl = fma(z, r, -zr)
    wh = zr - 1.0
    s0 = (float(kk) - a) + tab(Lh, iw)
    uu = C2h * wh
    ul = fma(C2h, wh, -uu)
    p1h = C1h + uu
    p1e = (C1h - p1h) + uu
    q = C3 + wh * (C4 + wh * (C5 + wh * (C6 + wh * (C7 + wh * (C8 + wh * C9)))))
    lo = (((p1e + ul) + C1l) + (C2l * wh + C2h * zl)) + (wh * (wh + (zl + zl))) * q
    th = wh * p1h
    tl = fma(wh, p1h, -th) + ((wh + zl) * lo + zl * p1h)
    h = s0 + th
    e = (s0 - h) + th
    return h, (e + tl) + tab(Ll, iw)


def pre(x):
    if word(x) < 0x0010000000000000:
        return x * 2.0 ** 52, 1076.0, 1 << 63
    return x, 1024.0, 0


def c64bits(N, s):
    return word(float(F(N, 2 ** 224))) + (1 << 63 if s else 0)


def a64mul(a, b):
    return a * b >> 128


def hor(neg, a, cs):
    if len(cs) == 1:
        return cs[0]
    t = a64mul(a, hor(neg, a, cs[1:]))
    return cs[0] + t if neg else cs[0] - t


def acc(D, Wd):
    Rn, Lam, C = D
    ix = Wd % 2 ** 63
    u = ix + 7201068154180949
    kk = u // 2 ** 52
    zw = ix + 2 ** 62 - kk * 2 ** 52
    K = kk + 1024 - 52 * (Wd // 2 ** 63)
    j = u // 2 ** 45 % 128
    Z = (2 ** 52 + zw % 2 ** 52) * (2 if zw // 2 ** 52 % 2 == 1 else 1)
    P = Z * Rn[j]
    if P < 2 ** 96:
        a, neg = (2 ** 96 - P) * 2 ** 32, True
    else:
        a, neg = (P - 2 ** 96) * 2 ** 32, False
    assert a <= 2 ** 120
    M = 2 * (a * hor(neg, a, C))
    S1 = K * 2 ** 256 + Lam[j] + (0 if neg else M)
    S2 = 2049 * 2 ** 256 + (M if neg else 0)
    s = S1 < S2
    T = S2 - S1 if s else S1 - S2
    if T == 0:
        return 0
    if 2 ** 256 <= T:
        N = T // 2 ** 64
        assert 2 ** 162 <= N < 2 ** 225
        return c64bits(N, s) + 32 * 2 ** 52
    N = T // 2 ** 32
    assert 2 ** 162 <= N < 2 ** 225
    return c64bits(N, s)


def log2_exact(x: float) -> F:
    q = F(x)
    m, e = math.frexp(x)  # x = m·2^e, m in [1/2, 1)
    zq = F(m) * 2
    if zq > F(141, 100):
        zq /= 2
        e += 1
    return (e - 1) + ln(zq) / LN2


def run_test(W, D, n, hard_file):
    rng = random.Random(1)
    xs = []
    for _ in range(n):
        xs.append(dval(rng.getrandbits(63) % 0x7ff0000000000000))
        xs.append(dval(word(1.0) + rng.randrange(-2 ** 40, 2 ** 40)))
        xs.append(dval(rng.randrange(1, 2 ** 52)))
    if hard_file:
        for line in open(hard_file):
            line = line.split('#')[0].strip()
            if not line:
                continue
            try:
                x0 = float.fromhex(line.split()[0])
            except ValueError:
                continue
            if not (x0 > 0 and math.isfinite(x0)):
                continue
            m, _ = math.frexp(x0)
            for e in (-1073, -1022, -600, -1, 0, 1, 2, 3, 600, 1024):
                v = math.ldexp(m, e)
                if v > 0 and math.isfinite(v) and math.frexp(v)[0] == m:
                    xs.append(v)
    xp, a, flag = pre(1.0)
    assert acc(D, word(xp) | flag) == 0
    worst, nacc, bad = 0.0, 0, 0
    for x in xs:
        if not (x > 0) or x == 1.0:
            continue
        y = log2_exact(x)
        xp, a, flag = pre(x)
        h, l = ker(W, xp, a)
        p0 = h + l
        err = abs(F(h) + F(l) - y) / abs(y)
        worst = max(worst, float(err))
        assert abs(F(p0) - y) <= F(math.ulp(float(y))), x
        e = h * 2.0 ** -63
        lb = h + (l - e)
        ub = h + (l + e)
        rn = word(float(y))
        if word(lb) == word(ub):
            if word(lb) != rn:
                bad += 1
                print('fast path wrong:', x.hex())
        nacc += 1
        wa = acc(D, word(xp) | flag)
        if wa != rn:
            bad += 1
            print('accurate path wrong:', x.hex(), hex(wa), hex(rn))
    print(f'{len(xs)} inputs, fast path worst 2^{math.log2(worst):.2f}, {bad} wrong')
    return bad == 0


def rat(x: float) -> str:
    q = F(x)
    return f'({q.numerator} / {q.denominator} : ℚ)'


def lean_list(name, xs, fmt):
    rows = [', '.join(fmt(x) for x in xs[k:k + 4]) for k in range(0, len(xs), 4)]
    return f'  {name} := [\n    ' + ',\n    '.join(rows) + ']'


def main():
    C = coefficients()
    check_poly(C)
    R, Lh, Ll, Rn, Lam = tables()
    AC = acc_coefficients()
    assert hor_bound(AC) < 2 ** 128
    W = tuple(C) + (R, Lh, Ll)
    D = (Rn, Lam, AC)
    if len(sys.argv) > 1 and sys.argv[1] == '--test':
        ok = run_test(W, D, int(sys.argv[2]), sys.argv[3] if len(sys.argv) > 3 else None)
        sys.exit(0 if ok else 1)
    names = ['wC1h', 'wC1l', 'wC2h', 'wC2l'] + [f'wC{j}' for j in range(3, 10)]
    coef = '\n'.join(f'  {n} := 0x{word(c):016x}' for n, c in zip(names, C))
    f64 = lambda x: f'0x{word(x):016x}#64'
    nat = lambda x: f'0x{x:x}'
    out = f'''/-
Generated by `tools/gen/log/synth_log2.py`; do not edit.

The data of the binary64 `log2`: the fast path's coefficients and tables (`W`,
`Mathri.Log2.F64.Fn`) and the accurate path's tables and coefficients (`D`,
`Mathri.Log2.F64.CR.Acc`).
-/
import Mathri.Log2.F64.Fn
import Mathri.Log2.F64.CR.Acc

namespace Mathri.Log2.F64.Data

open Mathri.Log2

def W : L64Words where
{coef}
{lean_list('R', R, f64)}
{lean_list('Lh', Lh, f64)}
{lean_list('Ll', Ll, f64)}

def D : L64AccData where
{lean_list('Rn', Rn, nat)}
{lean_list('Lam', Lam, nat)}
{lean_list('C', AC, nat)}

end Mathri.Log2.F64.Data
'''
    with open(OUT, 'w', encoding='utf-8', newline='\n') as f:
        f.write(as_module(out))
    cs = ' '.join(rat(c) for c in C)
    c7s = ', '.join([rat(C[0]) + ' + ' + rat(C[1]), rat(C[2])] + [rat(c) for c in C[4:9]])
    inst = f'''/-
Generated by `tools/gen/log/synth_log2.py`; do not edit.

The binary64 `log2` (`Mathri.Log2.F64.Fn`): `mathri_log2_p0`, faithful with no axiom
(`Mathri.Log2.F64.P0.Fn`), and `mathri_log2_cr`, correctly rounded under the axiom
`Mathri.TMD.log2_tmd`, each with its FMA-free variant (`Mathri.Log2.F64.P0.NoFma`,
`Mathri.Log2.F64.CR.NoFma`). The kernel checks the data (`Mathri.Log2.F64.Data`) against the
obligations of the fast path (`L64Inst`), of `p0`'s polynomial (`l64PolyOK7`), of the accurate path
(`L64AccOK`) and of its word program (`L64LinOK`).
-/
import Mathri.Log2.F64.CR.LinAcc
import Mathri.Log2.F64.P0.Fn
import Mathri.Log2.F64.Data
import Mathri.Log2.F64.CR.NoFma
import Mathri.Log2.F64.P0.NoFma

namespace Mathri.Log2.F64.Inst

open Mathri.Log2 Mathri.F64 Mathri.Log2.F64.Data

set_option maxRecDepth 100000 in
theorem inst : L64Inst W {cs} where
  dec := by decide +kernel
  bnd := by norm_num [abs_le]
  tab := by decide +kernel
  poly := by decide +kernel

theorem pinst : l64PolyOK7 [{c7s}] = true := by decide +kernel

/-- The faithful function. -/
def p0 : CertifiedLog2 where
  fn := l64pFn W "mathri_log2_p0"
  p := 0
  theorem_ := "Mathri.Log2.F64.Inst.p0"
  sound := l64pFn_faithful inst pinst _

/-- The FMA-free variant of the faithful function: `p0`'s kernel with a body without FMA. -/
def p0NoFma : CertifiedLog2 where
  fn := l64nFn W "mathri_log2_p0"
  p := 0
  theorem_ := "Mathri.Log2.F64.Inst.p0NoFma"
  sound := l64nFn_faithful inst pinst _

set_option maxRecDepth 100000 in
theorem accOK : L64AccOK W D = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem linOK : L64LinOK D = true := by decide +kernel

/-- The correctly rounded function. -/
def cr : CertifiedLog2CR where
  fn := l64CRFn W (accCall D) "mathri_log2_cr"
  theorem_ := "Mathri.Log2.F64.Inst.cr"
  sound := l64CRFn_spec inst (accCall_ir D) (accCall_spec inst accOK linOK) _

/-- The FMA-free variant of the correctly rounded function: its kernel without FMA. -/
def crNoFma : CertifiedLog2CR where
  fn := l64nCRFn W (accCall D) "mathri_log2_cr"
  theorem_ := "Mathri.Log2.F64.Inst.crNoFma"
  sound := l64nCRFn_spec inst (accCall_ir D) (accCall_spec inst accOK linOK) _

end Mathri.Log2.F64.Inst
'''
    with open(OUT_INST, 'w', encoding='utf-8', newline='\n') as f:
        f.write(as_module(inst))


if __name__ == '__main__':
    main()
