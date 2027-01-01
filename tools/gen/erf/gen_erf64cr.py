#!/usr/bin/env python3
"""Write the data and the certificates of the accurate path of the binary64 `erf_cr`
(`docs/erf.md`), and check the path against MPFR-grade references (`--sim`).

* `Mathri/Erf/F64/CR/AccData.lean`: for the 94 cells `[i/16, (i + 1)/16)`, `i = 1 … 94`, the 19
  coefficients `A_k` (`k = 0 … 18`) of `P_i(v) = Σ A_k·v^k/2^126` (`v = |x| - i/16`) in two's
  complement modulo `2^128`, one table per coefficient; and the 12 coefficients `C_k ≈
  2/√π/(k!·(2k + 1))·2^127` of the small path, with the parameters of the checks;
* `Mathri/Erf/F64/CR/AccCert/Cells<k>.lean`: `Mathri.Erf.ACell64.ok` of a few cells each, by
  `decide +kernel` (`erfCellErrK` at `2^-127`);
* `Mathri/Erf/F64/CR/AccCert.lean`: all of them;
* with `--fast`, `Mathri/Erf/F64/CR/FastData.lean`: the bounds of Ziv's test of the fast path, a
  word `zE[i]` per cell of the kernel of `erf_p0` and the factor `Ks` of the small path, each the
  least 8-bit binary64 past what `Mathri.Erf.zivCellOK` and `Mathri.Erf.zivSmallOK` ask, from the
  kernel's error bounds (`ET`, `smE`, read from Lean); `Mathri/Erf/F64/CR/FastCert/Part<k>.lean`
  and `Mathri/Erf/F64/CR/FastCert.lean`: their checks, and the bounds of the small path's word
  program (`Mathri.Log2.l64HorLinOK`).

Each `P_i` is the interpolant of `erf(c + h)` (`c = (2i + 1)/32`, `|h| ≤ 1/32`) at 19 Chebyshev
nodes, rewritten in `v = h + 1/32` and rounded to multiples of `2^-126`.

    .venv/bin/python tools/gen/erf/gen_erf64cr.py            # writes the modules
    .venv/bin/python tools/gen/erf/gen_erf64cr.py --sim N    # N random inputs and the erf.wc list
    .venv/bin/python tools/gen/erf/gen_erf64cr.py --fast     # the fast path's bounds (needs Mathri.Erf.F64.Poly built)
"""
import os
import random
import struct
import sys
from math import comb

import mpmath as mp
from gmpy2 import mpq as Q

import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
from leanmod import as_module  # noqa: E402
from gen_erff import cheb_fit, padd, psmul, pexpT, pint, pabs, pbnd, mpq_val, fact  # noqa: E402

ROOT = os.path.abspath(os.path.join(__file__, '../../../..'))
mp.mp.prec = 700

DEG = 18            # P_i of degree 18 (19 coefficients)
NCELL = 94
TABLEN = 128
R = Q(1, 32)
NPREC, KRD, MT, MP = 140, 160, 20, 8   # enclosure precision, centre rounding, Taylor M, pieces
CHUNK = 1
NSMALL = 12         # the small path's series, k = 0 … 11
CELLB = Q(1, 2 ** 126)


# --- the cells -------------------------------------------------------------------------------

def fit_cell(i):
    """The coefficients `A_k` (signed integers) of `P_i(v)·2^126`."""
    cm = mp.mpf(2 * i + 1) / 32
    p = cheb_fit(lambda t: mp.erf(cm + t), mp.mpf(1) / 32, DEG)
    pv = [mp.mpf(0)] * (DEG + 1)
    for k in range(DEG + 1):
        for j in range(k + 1):
            pv[j] += p[k] * comb(k, j) * (-mp.mpf(1) / 32) ** (k - j)
    return [int(mp.nint(a * 2 ** 126)) for a in pv]


def pshift(p, t):
    out = [Q(0)] * len(p)
    for k, a in enumerate(p):
        for j in range(k + 1):
            out[j] += a * comb(k, j) * t ** (k - j)
    return out


def rdyk(q, k):
    return Q(int(mp.floor(mpq_val(q) * 2 ** k)), 2 ** k)


def encl(v, n):
    s = mp.mpf(2) ** (n + 2)
    return Q(int(mp.floor(v * s)), int(s)) - Q(1, 2 ** n), Q(int(mp.ceil(v * s)), int(s)) + Q(1, 2 ** n)


def midk(lo, hi, k):
    e = rdyk((lo + hi) / 2, k)
    return e, max(hi - e, e - lo)


def cell_errk(c, P, M, n, m, k):
    """`erfCellErrK k c (1/32) P M n m`, with enclosures assumed `2^-n` wide."""
    cm = mpq_val(c)
    E0, d1 = midk(*encl(mp.erf(cm), n), k)
    K0, d2 = midk(*encl(2 / mp.sqrt(mp.pi) * mp.exp(-cm * cm), n), k)
    u = [Q(0), -2 * c, Q(-1)]
    J = pint(pexpT(u, M))
    D = padd(P, psmul(Q(-1), padd([E0], psmul(K0, J))))
    U = pabs(u, R)
    dI = U ** M * Q(M + 1, fact(M) * M) * R
    return pbnd(D, -R, 2 * R / m, m) + d1 + d2 * pabs(J, R) + (abs(K0) + d2) * dI


def hor_bound(A):
    """Bounds `B_k ≥ |H_k|` of the signed Horner scheme on `v ≤ 1/16` (as `ACell64.horOK`)."""
    B = abs(A[-1])
    bs = [B]
    for a in reversed(A[:-1]):
        B = abs(a) + B // 16 + 1
        bs.append(B)
    return bs


def cells():
    out = []
    for i in range(1, NCELL + 1):
        A = fit_cell(i)
        c = Q(2 * i + 1, 32)
        Pv = [Q(a, 2 ** 126) * Q(1) for a in A]
        e = cell_errk(c, pshift(Pv, R), MT, NPREC, MP, KRD)
        assert e <= CELLB * Q(15, 16), (i, float(mp.log(mpq_val(e), 2)))
        assert max(hor_bound(A)) < 2 ** 127, i
        print(f'cell {i}: 2^{float(mp.log(mpq_val(e), 2)):.2f}', file=sys.stderr)
        out.append(A)
    return out


# --- the small path --------------------------------------------------------------------------

def small_coeffs():
    k0 = 2 / mp.sqrt(mp.pi)
    return [int(mp.nint(k0 / (fact(k) * (2 * k + 1)) * 2 ** 127)) for k in range(NSMALL)]


# --- the model (`Mathri.Erf.eaN`) ------------------------------------------------------------

M128 = 2 ** 128


def ea_hor(A, Zt):
    """The signed Horner scheme modulo `2^128`."""
    NZ = (M128 - Zt * 2 ** 60) % M128
    H = A[-1] % M128
    for a in reversed(A[:-1]):
        H = (a % M128 + Zt * H // 2 ** 68 + (NZ if H >= 2 ** 127 else 0)) % M128
    return H


def l64hor(a, cs):
    """`Mathri.Log2.l64Hor false a cs`: `c - a·H/2^128`."""
    H = cs[-1]
    for c in reversed(cs[:-1]):
        H = c - a * H // 2 ** 128
    return H


def ea_cell(As, w):
    ax = w % 2 ** 63
    E = ax >> 52
    M = 2 ** 52 + ax % 2 ** 52
    i = M >> (1071 - E)
    Zt = (M << (E - 1007)) % 2 ** 64
    Y = ea_hor(As[i - 1], Zt)
    Y1, Y0 = Y >> 64, Y % 2 ** 64
    p = 58 + (Y1 >= 2 ** 59) + (Y1 >= 2 ** 60) + (Y1 >= 2 ** 61)
    sh = p - 53
    n = Y1 >> sh
    rh = Y1 % 2 ** sh
    ok = (rh != 0 or Y0 > 3) and (rh != 2 ** sh - 1 or Y0 < 2 ** 64 - 3)
    return (p + 960) * 2 ** 53 + n if ok else 0


def ea_small(C, w):
    ax = w % 2 ** 63
    E = ax >> 52
    K = max(E, 1)
    M = ax % 2 ** 52 + (2 ** 52 if E else 0)
    A = M * 2 ** (K - 819) // 2 ** 128 if K >= 819 else 0
    U = A * A // 2 ** 128
    T = l64hor(U, C)
    V = M * T
    V2, V1, V0 = V >> 128, (V >> 64) % 2 ** 64, V % 2 ** 64
    j = int(V >= 2 ** 180)
    n = (V2 << (2 - j)) | (V1 >> (62 + j))
    rh = V1 % 2 ** (62 + j)
    e = 4 * M
    ok = (rh != 0 or V0 > e) and (rh != 2 ** (62 + j) - 1 or V0 < 2 ** 64 - e)
    return (K - 1 + j) * 2 ** 53 + n if ok else 0


def ea_n(As, C, w):
    """The `g54` index of the cell of `|erf x|`, or `0`, on the word `w` of `x`, `0 < |x| < 95/16`."""
    if w % 2 ** 63 < 0x3fb0000000000000:
        return ea_small(C, w)
    return ea_cell(As, w)


def g54_cell(v):
    """The `g54` index `n` with `g54 n ≤ v < g54 (n + 1)`, for `0 < v < 1`."""
    e = int(mp.floor(mp.log(v, 2)))
    if e < -1022:
        return int(mp.floor(v * mp.mpf(2) ** 1075))
    b = int(mp.floor(v * mp.mpf(2) ** (53 - e)))  # in [2^53, 2^54)
    return (e + 1023) * 2 ** 53 + b - 2 ** 53


def f2w(x):
    return struct.unpack('<Q', struct.pack('<d', x))[0]


def w2f(w):
    return struct.unpack('<d', struct.pack('<Q', w))[0]


def sim(N):
    As, C = cells(), small_coeffs()
    mp.mp.prec = 400
    rng = random.Random(1)
    xs = []
    wc = os.path.expanduser('~/Works/git/core-math/src/binary64/erf/erf.wc')
    if os.path.exists(wc):
        for line in open(wc):
            line = line.split('#')[0].strip()
            if line:
                try:
                    xs.append(abs(float.fromhex(line.split()[0])))
                except ValueError:
                    pass
    for _ in range(N):
        xs.append(rng.uniform(0, 95 / 16))
        xs.append(2.0 ** rng.uniform(-1074, -4))
    bad = fails = 0
    for k, x in enumerate(xs):
        if not 0 < x < 95 / 16:
            continue
        w = f2w(x)
        n = ea_n(As, C, w)
        ref = g54_cell(mp.erf(mp.mpf(x)))
        if n == 0:
            fails += 1
        elif n != ref:
            bad += 1
            print('BAD', x.hex(), n, ref)
        if k % 20000 == 0:
            print(f'{k}/{len(xs)} bad {bad} fails {fails}', file=sys.stderr, flush=True)
    print(f'{len(xs)} inputs, {bad} bad, {fails} fails')



def main():
    As, C = cells(), small_coeffs()
    rows = [f'  ⟨0, [], 1, 1, 1⟩,']
    for i, A in enumerate(As, 1):
        sep = ',' if i < NCELL else ''
        rows.append(f'  ⟨{i}, [{", ".join(str(a) for a in A)}], {MT}, {NPREC}, {MP}⟩{sep}')
    out = '\n'.join([
        '/-',
        'Generated by `tools/gen/erf/gen_erf64cr.py`; do not edit.',
        '',
        'The data of the accurate path of the binary64 `erf_cr` (`Mathri.Erf.eaN`): the cells',
        f'`i = 1 … {NCELL}` (row `0` unused), each with its coefficients `A_k` (`P_i(v) = Σ A_k·v^k/2^126`)',
        'and the parameters of its check (`Mathri.Erf.ACell64`), and the small path\'s coefficients',
        '`C_k ≈ 2/√π/(k!·(2k + 1))·2^127`.',
        '-/',
        'import Mathri.Erf.F64.CR.AccPoly',
        '',
        'namespace Mathri.Erf.F64.CR.AccData',
        '',
        'open Mathri.Erf',
        '',
        'set_option maxRecDepth 100000 in',
        '/-- The cells, `i = 0 … 94`. -/',
        'def cells : List ACell64 := [',
    ] + rows + [
        ']',
        '',
        '/-- The small path\'s coefficients. -/',
        f'def C : List ℕ := [{", ".join(str(c) for c in C)}]',
        '',
        '/-- The data of the path. -/',
        'def D : EA64Data := ⟨cells.map (·.A), C⟩',
        '',
        'end Mathri.Erf.F64.CR.AccData',
        '',
    ])
    open(os.path.join(ROOT, 'Mathri/Erf/F64/CR/AccData.lean'), 'w').write(as_module(out))
    d = os.path.join(ROOT, 'Mathri/Erf/F64/CR/AccCert')
    os.makedirs(d, exist_ok=True)
    nch = (NCELL + CHUNK - 1) // CHUNK
    for k in range(nch):
        a, b = 1 + k * CHUNK, min(NCELL, (k + 1) * CHUNK)
        txt = '\n'.join([
            '/-',
            'Generated by `tools/gen/erf/gen_erf64cr.py`; do not edit.',
            '',
            f'The checks of the cells {a} … {b} of the accurate path of the binary64 `erf_cr`',
            '(`Mathri.Erf.ACell64.ok`).',
            '-/',
            'import Mathri.Erf.F64.CR.AccData',
            '',
            f'namespace Mathri.Erf.F64.CR.AccCert.Cells{k}',
            '',
            'open Mathri.Erf Mathri.Erf.F64.CR.AccData',
            '',
            'set_option maxRecDepth 100000 in',
            f"theorem ok : ((List.range' {a} {b - a + 1}).all fun i =>",
            '    (cells.getD i ⟨0, [], 1, 1, 1⟩).ok) = true := by',
            '  decide +kernel',
            '',
            f'end Mathri.Erf.F64.CR.AccCert.Cells{k}',
            '',
        ])
        open(os.path.join(d, f'Cells{k}.lean'), 'w').write(as_module(txt))
    imps = '\n'.join(f'import Mathri.Erf.F64.CR.AccCert.Cells{k}' for k in range(nch))
    oks = ' ++\n      '.join(f"List.range' {1 + k * CHUNK} {min(NCELL, (k + 1) * CHUNK) - k * CHUNK}"
                              for k in range(nch))
    txt = f"""/-
Generated by `tools/gen/erf/gen_erf64cr.py`; do not edit.

The checks of the data of the accurate path of the binary64 `erf_cr`: every cell
(`Mathri.Erf.ACell64.ok`, from `AccCert/Cells<k>`) at its index, and the small path
(`Mathri.Erf.EASmallOK`).
-/
import Mathri.Erf.F64.CR.AccData
import Mathri.Erf.F64.CR.AccSmall
{imps}

namespace Mathri.Erf.F64.CR.AccCert

open Mathri.Erf Mathri.Erf.F64.CR.AccData

set_option maxRecDepth 100000 in
/-- The layout: the cell `i` at the index `i`, with {DEG + 1} coefficients past the row `0`. -/
theorem layout : cells.length = {NCELL + 1} ∧
    ((List.range {NCELL + 1}).all fun i => decide ((cells.getD i ⟨0, [], 1, 1, 1⟩).i = i) &&
      (i == 0 || (cells.getD i ⟨0, [], 1, 1, 1⟩).A.length == {DEG + 1})) = true := by
  decide +kernel

theorem cells_ok : ((List.range' 1 {NCELL}).all fun i => (cells.getD i ⟨0, [], 1, 1, 1⟩).ok) = true := by
  have e : List.range' 1 {NCELL} =
      {oks} := by decide
  rw [e]
  simp only [List.all_append, {', '.join(f'Cells{k}.ok' for k in range(nch))}, Bool.and_self]

/-- The small path's data. -/
theorem small_ok : EASmallOK C = true := by
  decide +kernel

end Mathri.Erf.F64.CR.AccCert
"""
    open(os.path.join(ROOT, 'Mathri/Erf/F64/CR/AccCert.lean'), 'w').write(as_module(txt))


FAST_EVAL = '''import Mathri.Erf.F64.Data
import Mathri.Erf.F64.Poly
open Mathri.Erf Mathri.Erf.F64.Data
#eval show IO Unit from do
  for i in List.range 94 do
    let e := cells.getD i ⟨0, [], 0, 0, 0⟩
    IO.println s!"ET {e.ET.num} {e.ET.den}"
  let q := smE smallS smallN smallP smallM
  IO.println s!"ET {q.num} {q.den}"
'''
FAST_CHUNK = 12


def up8(q):
    """The least binary64 with an 8-bit significand at least `q > 0`, as a word."""
    k = 0
    while q * Q(2) ** k < 128:
        k += 1
    t = q * Q(2) ** k if k >= 0 else q / Q(2) ** -k
    n = -((-t.numerator) // t.denominator)
    if n == 256:
        n, k = 128, k - 1
    v = Q(n) / Q(2) ** k if k >= 0 else Q(n) * Q(2) ** -k
    w = f2w(float(v))
    assert Q(w2f(w)) == v and v >= q
    return w


def fast():
    import subprocess
    import tempfile
    with tempfile.TemporaryDirectory() as d:
        f = os.path.join(d, 'ET.lean')
        open(f, 'w').write(FAST_EVAL)
        out = subprocess.run([os.path.join(ROOT, 'tools/runcap.py'), 'lake', 'env', 'lean', '-M', '6000', f],
                             cwd=ROOT, capture_output=True, text=True, check=True).stdout
    ets = [Q(int(a), int(b)) for t, a, b in (l.split() for l in out.splitlines() if l.startswith('ET '))]
    assert len(ets) == NCELL + 1
    zE = [0] * TABLEN
    for i in range(1, NCELL + 1):
        zE[i] = up8((ets[i - 1] + Q(1, 2 ** 63) + Q(1, 2 ** 1074)) / (1 - Q(1, 2 ** 52)))
    Ks = up8((ets[NCELL] + Q(1, 2 ** 59) + Q(1, 2 ** 1000)) / (1 - Q(1, 2 ** 52)) ** 2)
    rows = ',\n'.join('  ' + ', '.join(f'0x{w:016x}#64' for w in zE[j:j + 4]) for j in range(0, TABLEN, 4))
    txt = f"""/-
Generated by `tools/gen/erf/gen_erf64cr.py --fast`; do not edit.

The bounds of Ziv's test of the fast path of the binary64 `erf_cr`: `zE[i]` for the cell `i` of the
kernel of `erf_p0` (`i = 1 … {NCELL}`, `0` elsewhere), and the factor `Ks` of the small path
(`Mathri.Erf.zivCellOK`, `Mathri.Erf.zivSmallOK`).
-/
namespace Mathri.Erf.F64.CR.FastData

/-- The bound of each cell. -/
def zE : List (BitVec 64) := [
{rows}]

/-- The factor of the small path. -/
def Ks : Nat := 0x{Ks:016x}

end Mathri.Erf.F64.CR.FastData
"""
    open(os.path.join(ROOT, 'Mathri/Erf/F64/CR/FastData.lean'), 'w').write(as_module(txt, lean=True))
    d = os.path.join(ROOT, 'Mathri/Erf/F64/CR/FastCert')
    os.makedirs(d, exist_ok=True)
    nch = (NCELL + FAST_CHUNK - 1) // FAST_CHUNK
    for k in range(nch):
        a, n = 1 + k * FAST_CHUNK, min(NCELL, (k + 1) * FAST_CHUNK) - k * FAST_CHUNK
        txt = f"""/-
Generated by `tools/gen/erf/gen_erf64cr.py --fast`; do not edit.

The bounds of Ziv's test of the cells `{a} … {a + n - 1}` (`Mathri.Erf.zivCellOK`).
-/
import Mathri.Erf.F64.CR.FastData
import Mathri.Erf.F64.CR.Ziv

namespace Mathri.Erf.F64.CR.FastCert.Part{k}

open Mathri.Erf Mathri.Erf.F64.CR.FastData

theorem ok : (List.range' {a} {n}).all (zivCellOK zE) = true := by
  decide +kernel

end Mathri.Erf.F64.CR.FastCert.Part{k}
"""
        open(os.path.join(d, f'Part{k}.lean'), 'w').write(as_module(txt))
    imps = '\n'.join(f'import Mathri.Erf.F64.CR.FastCert.Part{k}' for k in range(nch))
    oks = ' ++\n      '.join(f"List.range' {1 + k * FAST_CHUNK} {min(NCELL, (k + 1) * FAST_CHUNK) - k * FAST_CHUNK}"
                              for k in range(nch))
    txt = f"""/-
Generated by `tools/gen/erf/gen_erf64cr.py --fast`; do not edit.

The checks of the bounds of Ziv's test of the fast path of the binary64 `erf_cr`: every cell
(`Mathri.Erf.zivCellOK`, from `FastCert/Part<k>`) and the small path (`Mathri.Erf.zivSmallOK`); and
the bounds of the small accurate path's word program (`Mathri.Log2.l64HorLinOK`).
-/
import Mathri.Erf.F64.CR.FastData
import Mathri.Erf.F64.CR.Ziv
import Mathri.Erf.F64.CR.AccData
import Mathri.Log2.F64.CR.LinKernel
{imps}

namespace Mathri.Erf.F64.CR.FastCert

open Mathri.Erf Mathri.Erf.F64.CR.FastData

set_option maxRecDepth 100000

theorem length : zE.length = {TABLEN} := by
  decide +kernel

theorem cells_ok : (List.range' 1 {NCELL}).all (zivCellOK zE) = true := by
  have e : List.range' 1 {NCELL} =
      {oks} := by decide
  rw [e]
  simp only [List.all_append, {', '.join(f'Part{k}.ok' for k in range(nch))}, Bool.and_self]

theorem small_ok : zivSmallOK Ks = true := by
  decide +kernel

theorem small_lin : Mathri.Log2.l64HorLinOK AccData.C = true := by
  decide +kernel

end Mathri.Erf.F64.CR.FastCert
"""
    open(os.path.join(ROOT, 'Mathri/Erf/F64/CR/FastCert.lean'), 'w').write(as_module(txt))


if __name__ == '__main__':
    if len(sys.argv) > 2 and sys.argv[1] == '--sim':
        sim(int(sys.argv[2]))
    elif len(sys.argv) > 1 and sys.argv[1] == '--fast':
        fast()
    else:
        main()
