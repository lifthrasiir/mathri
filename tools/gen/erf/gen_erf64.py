#!/usr/bin/env python3
"""Write the data and the certificates of the binary64 `erf` kernel (`docs/erf.md`):

* `Mathri/Erf/F64/Data.lean`: the small path's words `[c1h, c1l, r₁, …, r₆]`
  (`erf a/a ≈ c1 + w·R(w)`, `w = a² ≤ 1/256`) and the 94 cells `[i/16, (i + 1)/16)`, `i = 1 … 94`:
  the word of the center `(2i + 1)/32` and the words `c0h, c0l, c1h, c1l, q₂ … q₉` of
  `P_i(z) = c0 + c1·z + z²·Q(z)` (`|z| ≤ 1/32`; `c1h` with 26 significant bits), with the
  parameters of each cell's check (`Mathri.Erf.ECell64.ok`: Taylor's degree `M - 1`, the
  enclosures' precision `n`, `m` pieces);
* `Mathri/Erf/F64/Cert/Cells<k>.lean`: `ECell64.ok` of a few cells each, by `decide +kernel`;
* `Mathri/Erf/F64/Cert.lean`: all of them, the small path's `smallOK64`, and the layout.

Each polynomial is the interpolant of `erf` (of `erf √w/√w`) at the Chebyshev nodes, then split into
binary64 words. The checks are mirrored here in rational arithmetic (with enclosures of `erf c` and
`2/√π·e^(-c²)` assumed `2^-n` wide).

    .venv/bin/python tools/gen/erf/gen_erf64.py
"""
import os
import struct
import sys

import mpmath as mp
from gmpy2 import mpq as Q

import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
from leanmod import as_module  # noqa: E402
from gen_erff import (cheb_fit, padd, psmul, pexpT, pint, pabs, plip, pbnd, hornerB,  # noqa: E402
                      hornerE, encl, mid, mpq_val, fact)

ROOT = os.path.abspath(os.path.join(__file__, '../../../..'))
mp.mp.prec = 300

DEG = 9
NCELL = 94          # i = 1 … 94
TABLEN = 128
R = Q(1, 32)
NPREC = 80
CHUNK = 4
SMALL_DEG = 6       # c1 + w·R(w), R of degree 5
SMALL_N, SMALL_M = 12, 8
B = Q(1, 2 ** 54) - Q(1, 2 ** 60)
DDU, DDH = Q(1, 2 ** 52), Q(1, 2 ** 1074)


def wordf(v):
    return struct.unpack('<Q', struct.pack('<d', float(v)))[0]


def dq(w):
    return Q(struct.unpack('<d', struct.pack('<Q', w))[0])


def split26(v):
    """`v` rounded to 26 significant bits, as a word with its low 27 bits clear."""
    e = int(mp.floor(mp.log(abs(v), 2)))
    s = mp.mpf(2) ** (e - 25)
    h = mp.nint(v / s) * s
    w = wordf(h)
    assert w % 2 ** 27 == 0 and dq(w) == Q(int(h / s)) * Q(2) ** (e - 25)
    return w


def hddE(A0, A0l, A1, R_, Br, Er):
    Es = DDU * (A0 + R_ * A1) + DDH
    Ee = DDU * Es + DDH
    E1 = DDU * (Es + Ee + A0l) + DDH
    B2 = R_ * A1 / 2 ** 26
    E2_ = DDU * B2 + DDH
    E2 = DDU * (Es + Ee + A0l + E1 + (B2 + E2_)) + DDH
    Et = DDU * (R_ * Br) + DDH
    El = DDU * (Es + Ee + A0l + E1 + (B2 + E2_) + E2 + (R_ * Br + Et)) + DDH
    return Ee + E1 + E2_ + E2 + Et + R_ * Er + El


def hddL(A0, A0l, A1, R_, Br):
    Es = DDU * (A0 + R_ * A1) + DDH
    Ee = DDU * Es + DDH
    E1 = DDU * (Es + Ee + A0l) + DDH
    B2 = R_ * A1 / 2 ** 26
    E2_ = DDU * B2 + DDH
    E2 = DDU * (Es + Ee + A0l + E1 + (B2 + E2_)) + DDH
    Et = DDU * (R_ * Br) + DDH
    El = DDU * (Es + Ee + A0l + E1 + (B2 + E2_) + E2 + (R_ * Br + Et)) + DDH
    return Es + Ee + A0l + E1 + (B2 + E2_) + E2 + (R_ * Br + Et) + El


def tail(R_, A, qs):
    hE = hornerE(R_, qs)
    Bq = hornerB(R_, qs) + hE
    Et = DDU * (R_ * Bq) + DDH
    Er2 = DDU * (A + R_ * Bq + Et) + DDH
    return A + R_ * Bq + Et + Er2, R_ * hE + Et + Er2


def cell_err(c, P, M, n, m):
    cm = mpq_val(c)
    E0, d1 = mid(*encl(mp.erf(cm), n))
    K0, d2 = mid(*encl(2 / mp.sqrt(mp.pi) * mp.exp(-cm * cm), n))
    u = [Q(0), -2 * c, Q(-1)]
    J = pint(pexpT(u, M))
    D = padd(P, psmul(Q(-1), padd([E0], psmul(K0, J))))
    U = pabs(u, R)
    assert U <= 1
    dI = U ** M * Q(M + 1, fact(M) * M) * R
    return pbnd(D, -R, 2 * R / m, m) + d1 + d2 * pabs(J, R) + (abs(K0) + d2) * dI


def fit_cells():
    cells = []
    for i in range(1, 1 + NCELL):
        c = Q(2 * i + 1, 32)
        cm = mpq_val(c)
        p = cheb_fit(lambda t: mp.erf(cm + t), mp.mpf(1) / 32, DEG)
        c0h = wordf(p[0])
        c0l = wordf(p[0] - mpq_val(dq(c0h)))
        c1h = split26(p[1])
        c1l = wordf(p[1] - mpq_val(dq(c1h)))
        ws = [c0h, c0l, c1h, c1l] + [wordf(v) for v in p[2:]]
        A0, A0l, A1, A1l = (abs(dq(w)) for w in ws[:4])
        qs = [dq(w) for w in ws[4:]]
        P = [dq(c0h) + dq(c0l), dq(c1h) + dq(c1l)] + qs
        Br, Er = tail(R, A1l, qs)
        lo = encl(mp.erf(cm - mp.mpf(1) / 32), NPREC)[0]
        L = hddL(A0, A0l, A1, R, Br)
        assert A0 <= 4 and A0l <= 1 and A1 <= 4 and A1l <= 1 and Br <= 4 and all(abs(q) <= 8 for q in qs)
        assert A1 / 32 <= A0 and A1 >= Q(1, 2 ** 400) and A0 >= Q(1, 2 ** 1000)
        best = None
        for M in (12, 14, 16, 18, 20, 24):
            for m in (4, 8, 16, 32, 64):
                ET = hddE(A0, A0l, A1, R, Br, Er) + cell_err(c, P, M, NPREC, m)
                if ET <= B * lo * Q(15, 16) and ET + 5 * L + Q(1, 2 ** 1000) <= lo:
                    best = (M, m, ET)
                    break
            if best:
                break
        if not best:
            raise SystemExit(f'cell {i}: {float(ET / lo)} over 2^-54')
        M, m, ET = best
        print(f'cell {i}: M = {M}, m = {m}, 2^{float(mp.log(mpq_val(ET / lo), 2)):.2f}', file=sys.stderr)
        cells.append((wordf(cm), ws, M, NPREC, m))
    return cells


def fit_small():
    Wm = mp.mpf(1) / 256

    def g(w):
        return mp.erf(mp.sqrt(w)) / mp.sqrt(w) if w > 0 else 2 / mp.sqrt(mp.pi)
    cs = cheb_fit(lambda t: g(t + Wm / 2), Wm / 2, SMALL_DEG)
    cm = [mp.mpf(0)] * len(cs)
    for j, c in enumerate(cs):
        for k in range(j + 1):
            cm[k] += c * mp.binomial(j, k) * (-Wm / 2) ** (j - k)
    c1h = split26(cm[0])
    c1l = wordf(cm[0] - mpq_val(dq(c1h)))
    ws = [c1h, c1l] + [wordf(v) for v in cm[1:]]
    W, Rw = Q(1, 256), Q(1, 255)
    rs = [dq(w) for w in ws[2:]]
    A1, A1l = abs(dq(c1h)), abs(dq(c1l))
    S = [dq(c1h) + dq(c1l)] + rs
    T = [Q((-1) ** j, fact(j) * (2 * j + 1)) for j in range(SMALL_N)]
    K0, dk = mid(*encl(2 / mp.sqrt(mp.pi), NPREC))
    D = padd(S, psmul(-K0, T))
    es = (pbnd(D, Q(0), W / SMALL_M, SMALL_M) + dk * pabs(T, W) +
          (abs(K0) + dk) * W ** SMALL_N / (fact(SMALL_N) * (2 * SMALL_N + 1)))
    Dw = DDU * W + DDH
    Br, Er0 = tail(Rw, A1l, rs)
    Er = Er0 + plip([Q(0)] + rs, Rw) * Dw
    L = dq(c1h) + dq(c1l) - W * pabs(rs, W) - es
    E = Er + Q(3, 2 ** 52) * (A1 / 2 ** 26 + Br) + Q(1, 2 ** 600) + es
    print(f'small: 2^{float(mp.log(mpq_val(E / L), 2)):.2f}, L = {float(L):.4f}', file=sys.stderr)
    assert W + Dw <= Rw and L > 0 and E <= B * L and Br <= 4 and A1 <= 4 and A1l <= 1
    assert 4 * (2 * (A1 / 2 ** 26 + Br) + Q(1, 2 ** 600)) <= (1 - Q(1, 2 ** 26)) * A1
    return ws


def hexl(ws):
    return ', '.join(f'0x{w:016x}' for w in ws)


def main():
    small = fit_small()
    cells = fit_cells()
    out = [
        '/-',
        'Generated by `tools/gen/erf/gen_erf64.py`; do not edit.',
        '',
        'The data of the binary64 `erf` kernel (`Mathri.Erf.e64KerM`): the small path\'s words and the',
        f'cells `[i/16, (i + 1)/16)`, `i = 1 … {NCELL}`, each with its center, the words of `P_i`, and the',
        'parameters of its check (`Mathri.Erf.ECell64`).',
        '-/',
        'import Mathri.Erf.F32.Fn',
        'import Mathri.Erf.F64.Words',
        'import Mathri.Erf.F64.Poly',
        '',
        'namespace Mathri.Erf.F64.Data',
        '',
        'open Mathri.Erf',
        '',
        '/-- The small path\'s words, `[c1h, c1l, r₁, …]`, `erf a/a ≈ c1 + w·R(w)`. -/',
        f'def smallS : List ℕ := [{hexl(small)}]',
        '',
        '/-- The parameters of the small path\'s check (`Mathri.Erf.smallOK64`). -/',
        f'def smallN : ℕ := {SMALL_N}',
        f'def smallP : ℕ := {NPREC}',
        f'def smallM : ℕ := {SMALL_M}',
        '',
        '/-- The cells, `i = 1 …`. -/',
        'def cells : List ECell64 := [',
    ]
    for k, (c, ws, M, n, m) in enumerate(cells):
        sep = ',' if k + 1 < len(cells) else ''
        out.append(f'  ⟨0x{c:016x}, [{hexl(ws)}], {M}, {n}, {m}⟩{sep}')
    out += [
        ']',
        '',
        '/-- The words of the program: the centers and one table per coefficient, indexed by `i`',
        f'(entry 0 and those past {NCELL} are zeros; a table\'s length is a power of two). -/',
        'def words : E64Words :=',
        f'  ⟨smallS, 0 :: cells.map (BitVec.ofNat 64 ·.c) ++ List.replicate {TABLEN - NCELL - 1} 0,',
        f'    (List.range {DEG + 3}).map fun k =>',
        f'      0 :: cells.map (fun e => BitVec.ofNat 64 (e.ws.getD k 0)) ++',
        f'        List.replicate {TABLEN - NCELL - 1} 0⟩',
        '',
        'end Mathri.Erf.F64.Data',
        '',
    ]
    open(os.path.join(ROOT, 'Mathri/Erf/F64/Data.lean'), 'w').write(as_module('\n'.join(out)))
    os.makedirs(os.path.join(ROOT, 'Mathri/Erf/F64/Cert'), exist_ok=True)
    nch = (NCELL + CHUNK - 1) // CHUNK
    for k in range(nch):
        a, b = k * CHUNK, min(NCELL, (k + 1) * CHUNK)
        txt = '\n'.join([
            '/-',
            'Generated by `tools/gen/erf/gen_erf64.py`; do not edit.',
            '',
            f'The checks of the cells {a + 1} … {b} of the binary64 `erf` kernel (`Mathri.Erf.ECell64.ok`).',
            '-/',
            'import Mathri.Erf.F64.Data',
            '',
            f'namespace Mathri.Erf.F64.Cert.Cells{k}',
            '',
            'open Mathri.Erf Mathri.Erf.F64.Data',
            '',
            'set_option maxRecDepth 100000 in',
            f'theorem ok : ((List.range\' {a} {b - a}).all fun i => (cells.getD i ⟨0, [], 0, 0, 0⟩).ok) = true := by',
            '  decide +kernel',
            '',
            f'end Mathri.Erf.F64.Cert.Cells{k}',
            '',
        ])
        open(os.path.join(ROOT, f'Mathri/Erf/F64/Cert/Cells{k}.lean'), 'w').write(as_module(txt))
    imps = '\n'.join(f'import Mathri.Erf.F64.Cert.Cells{k}' for k in range(nch))
    oks = ' ++\n      '.join(f"List.range' {k * CHUNK} {min(NCELL, (k + 1) * CHUNK) - k * CHUNK}"
                              for k in range(nch))
    txt = f'''/-
Generated by `tools/gen/erf/gen_erf64.py`; do not edit.

The checks of the binary64 `erf` kernel's data: every cell (`Mathri.Erf.ECell64.ok`, from
`Cert/Cells<k>`), the centers `(2i + 1)/32` and 12 words of the cells, the tables, and the small
path (`Mathri.Erf.smallOK64`).
-/
import Mathri.Erf.F64.Data
{imps}

namespace Mathri.Erf.F64.Cert

open Mathri.Erf Mathri.Erf.F64.Data

theorem length : cells.length = {NCELL} := by decide +kernel

set_option maxRecDepth 100000 in
/-- The layout: the centers. -/
theorem layout : ((List.range {NCELL}).all fun i =>
    decide (dq (cells.getD i ⟨0, [], 0, 0, 0⟩).c = (2 * i + 3) / 32) &&
      decide ((cells.getD i ⟨0, [], 0, 0, 0⟩).ws.length = {DEG + 3})) = true := by
  decide +kernel

theorem cells_ok : ((List.range {NCELL}).all fun i => (cells.getD i ⟨0, [], 0, 0, 0⟩).ok) = true := by
  have e : List.range {NCELL} =
      {oks} := by decide
  rw [e]
  simp only [List.all_append, {', '.join(f'Cells{k}.ok' for k in range(nch))}, Bool.and_self]

set_option maxRecDepth 100000 in
/-- The tables of the program hold the cells' words: at `i + 1`, the cell `i`. -/
theorem tables : ((List.range {NCELL}).all fun i =>
    ((List.range {DEG + 3}).all fun k =>
      decide (erfTab (words.T.getD k []) (BitVec.ofNat 32 (i + 1)) = (cells.getD i ⟨0, [], 0, 0, 0⟩).w k)) &&
      decide (words.T.length = {DEG + 3}) &&
      decide (erfTab words.C (BitVec.ofNat 32 (i + 1)) = (cells.getD i ⟨0, [], 0, 0, 0⟩).c)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem small : smallOK64 smallS smallN smallP smallM = true := by decide +kernel

end Mathri.Erf.F64.Cert
'''
    open(os.path.join(ROOT, 'Mathri/Erf/F64/Cert.lean'), 'w').write(as_module(txt))


if __name__ == '__main__':
    main()
