#!/usr/bin/env python3
"""Write `Mathri/Pow/F64/CR/AccData.lean`: the data of the accurate path of the correctly rounded
binary64 `pow` (`Mathri.Pow.PAccData`, `Mathri/Pow/F64/CR/Acc.lean`):

* `Rn`: those of the binary64 `log2` (`Mathri.Log2.F64.Data.D.Rn`, `R[j]·2^43`);
* `C[j-1]`, the integer nearest to `2^288/(j·log 2)` for `j = 1..34`;
* `Lam[i]`, the integer nearest to `(1 - log2 R[i])·2^320` (`2^320` at the interval of `1`);
* `A0[i] = ⌊(2^(i/64) - 1)·2^256⌋` and `A1[i] = ⌊(2^(i/4096) - 1)·2^256⌋` for `i < 64`;
* `E[j-1] = ⌊ln2L3^j/j!·2^256⌋` for `j = 1..17`, within two units below `(log 2)^j/j!·2^256`.

Lean checks them (`Mathri.Pow.PAccOK`): `Lam` against FloatLib's series enclosure of `log R[i]` of
degree `DEG` and the 300-bit enclosure of `log 2` (`Mathri.Log2.ln2L3`, `ln2H3`); `C` and `E`
against that enclosure of `log 2`; `A0`, `A1` by 64-th and 4096-th powers. The script mirrors those
checks.

    .venv/bin/python tools/gen/pow/synth_pow64_acc.py            # writes Mathri/Pow/F64/CR/AccData.lean
    .venv/bin/python tools/gen/pow/synth_pow64_acc.py --check    # only checks
"""
import os
import re
import sys
from fractions import Fraction as Fr

import mpmath as mp
import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
from leanmod import as_module

ROOT = os.path.abspath(os.path.join(__file__, '../../../..'))
OUT = os.path.join(ROOT, 'Mathri', 'Pow', 'F64', 'CR', 'AccData.lean')
LOG2_DATA = os.path.join(ROOT, 'Mathri', 'Log2', 'F64', 'Data.lean')
mp.mp.prec = 1200

I_ONE = 76
FACT = [1]
for _k in range(1, 40):
    FACT.append(FACT[-1] * _k)
NC = 34
NE = 17
DEG = 120
LAM_TOL = Fr(1, 2 ** 290)
# `Mathri.Log2.ln2L3`, `ln2H3`
LN2_LO_N = 1411965743695424507508857192728570223734551239724995589061361292466257174357546532574725854
LN2_HI_N = 1411965743695424507508857192728570223734551239724995589061361292466257174357546532574725856
LN2_LO = Fr(LN2_LO_N, 2 ** 300)
LN2_HI = Fr(LN2_HI_N, 2 ** 300)


def rn_table():
    src = open(LOG2_DATA, encoding='utf-8').read()
    m = re.search(r'def D : L64AccData where\s*Rn := \[(.*?)\]', src, re.S)
    rn = [int(t, 0) for t in m.group(1).replace('\n', ' ').split(',')]
    assert len(rn) == 128
    return rn


def tables(Rn):
    L = mp.log(2)
    C = [int(mp.nint(mp.mpf(2) ** 288 / (j * L))) for j in range(1, NC + 1)]
    Lam = []
    for i in range(128):
        if i == I_ONE:
            assert Rn[i] == 2 ** 43
            Lam.append(2 ** 320)
        else:
            r = mp.mpf(Rn[i]) / mp.mpf(2) ** 43
            Lam.append(int(mp.nint((1 - mp.log(r) / L) * mp.mpf(2) ** 320)))
    A0 = [int(mp.floor((mp.mpf(2) ** (mp.mpf(i) / 64) - 1) * mp.mpf(2) ** 256)) for i in range(64)]
    A1 = [int(mp.floor((mp.mpf(2) ** (mp.mpf(i) / 4096) - 1) * mp.mpf(2) ** 256)) for i in range(64)]
    E = [int(LN2_LO ** j / FACT[j] * 2 ** 256) for j in range(1, NE + 1)]
    return C, Lam, A0, A1, E


# FloatLib's `Enclosure.logSeries r d`: `log(1 + t) - log(1 - t)`, each by `d` terms and the radius
# `|t|^(d+1)/(1 - |t|)`, `t = (r - 1)/(r + 1)`.
def log_one_sub(x: Fr, d: int):
    s = -sum(x ** (i + 1) / (i + 1) for i in range(d))
    rad = abs(x) ** (d + 1) / (1 - abs(x))
    return (s - rad, s + rad)


def log_series(r: Fr, d: int):
    t = (r - 1) / (r + 1)
    a = log_one_sub(-t, d)
    b = log_one_sub(t, d)
    return (a[0] - b[1], a[1] - b[0])


def lam_bounds(r: Fr, d: int):
    lo, hi = log_series(r, d)
    return (-max(hi / LN2_LO, hi / LN2_HI), -min(lo / LN2_LO, lo / LN2_HI))


def hor_b(cs):
    # `Mathri.Log2.horB`
    if not cs:
        return 0
    b = cs[-1]
    for c in reversed(cs[:-1]):
        b = c + b // 256
    return b


def check(Rn, C, Lam, A0, A1, E):
    for j, c in enumerate(C, 1):
        for L in (LN2_LO, LN2_HI):
            assert abs(c - Fr(2 ** 288) / (j * L)) <= 1
    for k in range(len(C) - 1):
        assert hor_b(C[k + 1:]) <= 256 * C[k]
    assert hor_b(C) < 2 ** 320
    worst = Fr(0)
    for i in range(128):
        if i == I_ONE:
            continue
        r = Fr(Rn[i], 2 ** 43)
        lo, hi = lam_bounds(r, DEG)
        e = max(abs(Fr(Lam[i], 2 ** 320) - 1 - lo), abs(Fr(Lam[i], 2 ** 320) - 1 - hi))
        assert e <= LAM_TOL, (i, float(e * 2 ** 290))
        worst = max(worst, e)
        assert Lam[i] < 2 ** 321
    for i, a in enumerate(A0):
        assert (2 ** 256 + a) ** 64 <= 2 ** i * 2 ** (256 * 64) < (2 ** 256 + a + 1) ** 64
    for i, a in enumerate(A1):
        assert (2 ** 256 + a) ** 4096 <= 2 ** i * 2 ** (256 * 4096) < (2 ** 256 + a + 1) ** 4096
    nlo, nhi = LN2_LO_N, LN2_HI_N
    for j, c in enumerate(E, 1):
        fj = FACT[j]
        assert c * fj * 2 ** (300 * j - 256) <= nlo ** j
        assert nhi ** j <= (c + 2) * fj * 2 ** (300 * j - 256)
    print(f'DEG = {DEG}: worst |Lam - enclosure| = 2^{float(mp.log(worst, 2)) if worst else "-inf"}')


def lst(L, per):
    return '[\n' + ',\n'.join('    ' + ', '.join(str(v) for v in L[k:k + per])
                              for k in range(0, len(L), per)) + ']'


def main() -> None:
    Rn = rn_table()
    C, Lam, A0, A1, E = tables(Rn)
    check(Rn, C, Lam, A0, A1, E)
    if '--check' in sys.argv:
        return
    out = f'''/-
Generated by `tools/gen/pow/synth_pow64_acc.py`; do not edit.

The data of the accurate path of the correctly rounded binary64 `pow` (`Mathri.Pow.PAccData`):
`Rn` of the binary64 `log2`, `C[j-1] ≈ 2^288/(j·log 2)` (34), `Lam[i] ≈ (1 - log2 R[i])·2^320`
(128), `A0[i] = ⌊(2^(i/64) - 1)·2^256⌋`, `A1[i] = ⌊(2^(i/4096) - 1)·2^256⌋` (64 each),
`E[j-1] = ⌊(log 2)^j/j!·2^256⌋` (17). The kernel checks them (`Mathri.Pow.PAccOK`), `Lam` against
the series enclosure of degree {DEG}.
-/
import Mathri.Pow.F64.CR.AccCheck
import Mathri.Log2.F64.Data

namespace Mathri.Pow.F64.CR.AccData

open Mathri.Pow

def C : List ℕ := {lst(C, 2)}

def Lam : List ℕ := {lst(Lam, 2)}

def A0 : List ℕ := {lst(A0, 2)}

def A1 : List ℕ := {lst(A1, 2)}

def E : List ℕ := {lst(E, 2)}

def D : PAccData where
  Rn := Mathri.Log2.F64.Data.D.Rn
  C := C
  Lam := Lam
  A0 := A0
  A1 := A1
  E := E

theorem lam0 : paLamWin D 0 64 = true := by decide +kernel

theorem lam1 : paLamWin D 64 64 = true := by decide +kernel

theorem coef : paCoefOK D = true := by decide +kernel

theorem a0 : paA0OK D = true := by decide +kernel

theorem a1 : paA1OK D = true := by decide +kernel

theorem e : paEOK D = true := by decide +kernel

theorem ok : PAccOK D := PAccOK.of_checks lam0 lam1 coef a0 a1 e

end Mathri.Pow.F64.CR.AccData
'''
    with open(OUT, 'w', encoding='utf-8', newline='\n') as f:
        f.write(as_module(out))


if __name__ == '__main__':
    main()
