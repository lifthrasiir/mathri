#!/usr/bin/env python3
"""Write the data and the certificates of the binary64 `erfc` kernel (`docs/erfc.md`):

    .venv/bin/python tools/gen_erfc64.py fit     # fit, mirror the checks, print the margins
    .venv/bin/python tools/gen_erfc64.py probe I… # a Lean file that evaluates the checks of cells I
    .venv/bin/python tools/gen_erfc64.py gen     # write Mathri/Erfc/F64/{Data,Cert,Cert/Cells*}.lean

The cells of `erfcx` on `7/16 ≤ x < 27.25` are 16 a binade, `i = (ax >> 48) - 0x3fdc`: the cell
`[lo, lo + w)`, `w = 2^(e-4)` in the binade `[2^e, 2^(e+1))`, center `c = lo + w/2`, radius `R = w/2`.
`P_i(z) = c0 + c1·z + z²·Q_i(z)` is the interpolant of `erfcx(c + z)` at 10 Chebyshev nodes:
`c0 = c0h + c0l`, `c1 = c1h + c1l` (`c1h` of 26 bits), `Q_i` of degree 7, binary64 words
(`Mathri.Erfc.XCell64`). Each cell's check splits `[-R, R]` into `S` pieces, as many as
`Mathri.Real.erfcxCellErr` needs (`2|c'|·r + r² ≤ 1` at each piece's center `c'`, radius `r`), and
states the bound `E` they prove, from a mirror of `erfcxCellErr` here (the enclosures of `erfcx c'`
and `2/√π` assumed `2^-n` and `2^-(n+64)` wide, relatively), with a margin.

The table of `2^(-j/256)`, `j < 256`, as `th + tl`: `th` of 26 bits, `tl` the rest rounded to
nearest (`Mathri.Erfc.expTabOK`).
"""
import os
import struct
import sys

import mpmath as mp
from gmpy2 import mpq as Q

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from leanmod import as_module  # noqa: E402
from gen_erff import (cheb_fit, padd, psmul, pmul, pexpT, pint, pabs, pbnd, pshift,  # noqa: E402
                      hornerB, hornerE, mpq_val, fact)
from gen_erf64 import wordf, dq, split26, hddE, hddL, tail, hexl  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
mp.mp.prec = 300

DEG = 9
NCELL = 96
TABLEN = 128
TOP0 = 0x3fdc
PIECES = 4          # m of each piece's check
TRUNC = 20          # K
CHUNK = 4
XB = Q(1, 2 ** 57)


def erfcx(x):
    return mp.erfc(x) * mp.exp(x * x)


def cell_geom(i):
    top = TOP0 + i
    e = (top >> 4) - 1023
    k = top & 15
    w = Q(2) ** e / 16
    lo = Q(2) ** e + k * w
    return lo + w / 2, w / 2


def mid_rel(v, n):
    """A mirror of an enclosure of `v` of relative width `2^-n`: (mid, radius)."""
    vq = Q(int(mp.floor(v * mp.mpf(2) ** (n + 80))), 2 ** (n + 80))
    return vq, abs(vq) / 2 ** n + Q(1, 2 ** (n + 80))


def xerr(c, r, P, M, n, m, K):
    """A mirror of `Mathri.Real.erfcxCellErr c r P M n m K`."""
    cm = mpq_val(c)
    A1, A2 = mid_rel(erfcx(cm), n)
    B1, B2 = mid_rel(2 / mp.sqrt(mp.pi), n + 64)
    u = [Q(0), -2 * c, Q(-1)]
    v = [Q(0), 2 * c, Q(1)]
    J = pint(pexpT(u, M))
    T = Q(M + 1, fact(M) * M)
    dI = pabs(u, r) ** M * T * r
    eV = pabs(v, r) ** M * T
    S = abs(A1) + A2 + (abs(B1) + B2) * (pabs(J, r) + dI)
    Ev = pexpT(v, M)
    Qp = pmul(Ev, padd([A1], psmul(-B1, J)))
    D = padd(P, psmul(Q(-1), Qp[:K]))
    return (pbnd(D, -r, 2 * r / m, m) + r ** len(Qp[:K]) * pabs(Qp[K:], r) + eV * S +
            pabs(Ev, r) * (A2 + B2 * pabs(J, r) + (abs(B1) + B2) * dI))


def nprec(cmin, cmax):
    """The enclosure index: the asymptotic expansion where every piece reaches it
    (`n ≤ 5⌊c²⌋/4 - 7`), else `erfc` times `e^(c²)`, which loses `c²·log2 e` bits."""
    na = 5 * int(cmin * cmin) // 4 - 7
    if na >= 74:
        return min(na, 90)
    return 74 + int(mp.ceil(mpq_val(cmax * cmax) / mp.log(2)))


def pieces(c, R):
    """The fewest pieces whose last center `c'` meets `2c'·r + r² ≤ 1`."""
    S = 1
    while True:
        r = R / S
        if 2 * (c + R - r) * r + r * r <= 1:
            return S
        S += 1


def taylor_m(c, R, S):
    r = R / S
    V = 2 * (c + R - r) * r + r * r
    M = 2
    while V ** M * Q(M + 1, fact(M) * M) > Q(1, 2 ** 70):
        M += 1
    return M


def fit_cell(i):
    c, R = cell_geom(i)
    cm = mpq_val(c)
    p = cheb_fit(lambda t: erfcx(cm + t), mpq_val(R), DEG)
    c0h = wordf(p[0])
    c0l = wordf(p[0] - mpq_val(dq(c0h)))
    c1h = split26(p[1])
    c1l = wordf(p[1] - mpq_val(dq(c1h)))
    ws = [c0h, c0l, c1h, c1l] + [wordf(v) for v in p[2:]]
    return c, R, ws


def check_cell(i, c, R, ws, verbose=True):
    A0, A0l, A1, A1l = (abs(dq(w)) for w in ws[:4])
    qs = [dq(w) for w in ws[4:]]
    P = [dq(ws[0]) + dq(ws[1]), dq(ws[2]) + dq(ws[3])] + qs
    Br, Er = tail(R, A1l, qs)
    L = hddL(A0, A0l, A1, R, Br)
    S = pieces(c, R)
    M = taylor_m(c, R, S)
    n = nprec(c - R, c + R)
    w = 2 * R / S
    E = Q(0)
    for j in range(S):
        d = -R + j * w + w / 2
        E = max(E, xerr(c + d, w / 2, pshift(P, d), M, n, PIECES, TRUNC))
    # the bound the certificate states: a margin, rounded up to a multiple of 2^-90
    E = Q(int(E * 2 ** 90 * Q(5, 4)) + 1, 2 ** 90)
    ET = hddE(A0, A0l, A1, R, Br, Er) + E
    tl = P[1:]
    lo = P[0] - R * pabs(tl, R) - E
    hi = P[0] + R * pabs(tl, R) + E
    ok = (A0 <= 4 and A0l <= 1 and A1 <= 4 and A1l <= 1 and Br <= 4 and all(abs(q) <= 8 for q in qs)
          and R * A1 <= A0 and A1 >= Q(1, 2 ** 400) and A0 >= Q(1, 2 ** 1000) and R <= Q(1, 2)
          and ET <= XB * lo and Q(1, 2 ** 8) + ET + 513 * L <= lo and hi + ET + L <= 1)
    if verbose:
        print(f'cell {i}: c = {float(c):.5f}, R = {R}, S = {S}, M = {M}, n = {n}, '
              f'ET/lo = 2^{float(mp.log(mpq_val(ET / lo), 2)):.2f}, ok = {ok}', file=sys.stderr)
    if not ok:
        raise SystemExit(f'cell {i} fails')
    return (S, M, n, PIECES, TRUNC, E)


def exp_table():
    H, L = [], []
    for j in range(256):
        t = mp.mpf(2) ** (-mp.mpf(j) / 256)
        h = split26(t)
        H.append(h)
        L.append(wordf(t - mpq_val(dq(h))))
    return H, L


def qlit(q):
    return f'({q.numerator} / {q.denominator} : ℚ)'


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else 'fit'
    only = [int(a) for a in sys.argv[2:]]
    cells = []
    for i in (only or range(NCELL)):
        c, R, ws = fit_cell(i)
        cells.append((c, R, ws, check_cell(i, c, R, ws)))
    if mode == 'probe':
        lines = ['import Mathri.Erfc.F64.XCell', '', 'open Mathri.Erfc', '']
        for i, (c, R, ws, (S, M, n, m, K, E)) in zip(only, cells):
            e = (f'(⟨0x{wordf(mpq_val(c)):016x}, {qlit(R)}, [{hexl(ws)}], {S}, {M}, {n}, {m}, {K}, '
                 f'{qlit(E)}⟩ : XCell64)')
            lines.append(f'#eval (({i} : ℕ), {e}.ok)')
        print('\n'.join(lines))
        return
    if mode != 'gen':
        return
    H, L = exp_table()
    out = [
        '/-',
        'Generated by `tools/gen_erfc64.py`; do not edit.',
        '',
        'The data of the binary64 `erfc` kernel (`Mathri.Erfc.c64BigM`): the cells of `erfcx`, 16 a binade',
        f'from `7/16`, `i = 0 … {NCELL - 1}`, each with its center and radius, the words of `P_i`, and the',
        'parameters of its check (`Mathri.Erfc.XCell64`); the table of `2^(-j/256)`.',
        '-/',
        'import Mathri.Erfc.F64.Words',
        'import Mathri.Erfc.F64.XCell',
        '',
        'namespace Mathri.Erfc.F64.Data',
        '',
        'open Mathri.Erfc',
        '',
        '/-- The cells. -/',
        'def cells : List XCell64 := [',
    ]
    for k, (c, R, ws, (S, M, n, m, K, E)) in enumerate(cells):
        sep = ',' if k + 1 < len(cells) else ''
        out.append(f'  ⟨0x{wordf(mpq_val(c)):016x}, {qlit(R)}, [{hexl(ws)}], {S}, {M}, {n}, {m}, {K}, '
                   f'{qlit(E)}⟩{sep}')
    out += [
        ']',
        '',
        '/-- `th` and `tl` of `2^(-j/256)`. -/',
        f'def expH : List (BitVec 64) := [{hexl(H)}]',
        f'def expL : List (BitVec 64) := [{hexl(L)}]',
        '',
        '/-- The words of the program: the centers and one table per coefficient, indexed by `i`',
        f'(entries past {NCELL - 1} are zeros; a table\'s length is a power of two), and the table of',
        '`2^(-j/256)`. -/',
        'def words : C64Words :=',
        f'  ⟨cells.map (BitVec.ofNat 64 ·.c) ++ List.replicate {TABLEN - NCELL} 0,',
        f'    (List.range {DEG + 3}).map (fun k =>',
        f'      cells.map (fun e => BitVec.ofNat 64 (e.ws.getD k 0)) ++ List.replicate {TABLEN - NCELL} 0),',
        '    expH, expL⟩',
        '',
        'end Mathri.Erfc.F64.Data',
        '',
    ]
    open(os.path.join(ROOT, 'Mathri/Erfc/F64/Data.lean'), 'w').write(as_module('\n'.join(out)))
    os.makedirs(os.path.join(ROOT, 'Mathri/Erfc/F64/Cert'), exist_ok=True)
    dflt = '⟨0, 0, [], 0, 0, 0, 0, 0, 0⟩'
    # files of about 16 pieces, a cell in one file
    files, cur, work = [], [], 0
    for k, (_, _, _, (S, *_)) in enumerate(cells):
        if cur and work + S > 16:
            files.append(cur)
            cur, work = [], 0
        cur.append(k)
        work += S
    files.append(cur)
    for f, ch in enumerate(files):
        body = []
        for i in ch:
            S = cells[i][3][0]
            for j in range(S):
                body += ['set_option maxRecDepth 100000 in',
                         f'theorem p{i}_{j} : (cells.getD {i} {dflt}).piece {j} = true := by decide +kernel', '']
            body += [f'theorem S{i} : (cells.getD {i} {dflt}).S = {S} := by decide', '',
                     f'/-- The pieces of the cell {i}. -/',
                     f'theorem cell{i} : ∀ j < (cells.getD {i} {dflt}).S, (cells.getD {i} {dflt}).piece j = true := by',
                     f'  rw [S{i}]',
                     '  intro j hj',
                     '  match j, hj with']
            body += [f'  | {j}, _ => exact p{i}_{j}' for j in range(S)]
            body += [f'  | _ + {S}, h => exact absurd h (by omega)', '']
        txt = '\n'.join([
            '/-',
            'Generated by `tools/gen_erfc64.py`; do not edit.',
            '',
            f'The pieces of the cells {ch[0]} … {ch[-1]} of the binary64 `erfc` kernel (`Mathri.Erfc.XCell64.piece`),',
            'each checked by a theorem of its own.',
            '-/',
            'import Mathri.Erfc.F64.Data',
            '',
            f'namespace Mathri.Erfc.F64.Cert.Cells{f}',
            '',
            'open Mathri.Erfc Mathri.Erfc.F64.Data',
            '',
        ] + body + [f'end Mathri.Erfc.F64.Cert.Cells{f}', ''])
        open(os.path.join(ROOT, f'Mathri/Erfc/F64/Cert/Cells{f}.lean'), 'w').write(as_module(txt))
    for old in os.listdir(os.path.join(ROOT, 'Mathri/Erfc/F64/Cert')):
        k = old[len('Cells'):-len('.lean')]
        if old.startswith('Cells') and k.isdigit() and int(k) >= len(files):
            os.remove(os.path.join(ROOT, 'Mathri/Erfc/F64/Cert', old))
    nf = len(files)
    imps = '\n'.join(f'import Mathri.Erfc.F64.Cert.Cells{f}' for f in range(nf))
    owner = {i: f for f, ch in enumerate(files) for i in ch}
    cases = '\n'.join(f'  | {i}, _ => exact Cells{owner[i]}.cell{i}' for i in range(NCELL))
    txt = f'''/-
Generated by `tools/gen_erfc64.py`; do not edit.

The checks of the binary64 `erfc` kernel's data: every cell (`Mathri.Erfc.XCell64.ok`) and its
pieces (`Mathri.Erfc.XCell64.piece`, from `Cert/Cells<k>`), the cells' centers and radii, the
tables, and the table of `2^(-j/256)` (`Mathri.Erfc.expTabOK`).
-/
import Mathri.Erfc.F64.Data
import Mathri.Erfc.F64.Table
{imps}

namespace Mathri.Erfc.F64.Cert

open Mathri.Erfc Mathri.Erfc.F64.Data
open Mathri.Erf (dq erfTab)

theorem length : cells.length = {NCELL} := by decide +kernel

set_option maxRecDepth 100000 in
/-- The layout: the center and the radius of the cell `i`, of the binade `(0x3fdc + i)/16`. -/
theorem layout : ((List.range {NCELL}).all fun i =>
    decide (dq (cells.getD i {dflt}).c = xCenter i) &&
      decide ((cells.getD i {dflt}).R = xRadius i) &&
      decide ((cells.getD i {dflt}).ws.length = {DEG + 3})) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cells_ok : ((List.range {NCELL}).all fun i => (cells.getD i {dflt}).ok) = true := by
  decide +kernel

/-- The pieces of every cell. -/
theorem pieces : ∀ i < {NCELL}, ∀ j < (cells.getD i {dflt}).S, (cells.getD i {dflt}).piece j = true := by
  intro i hi
  match i, hi with
{cases}
  | _ + {NCELL}, h => exact absurd h (by omega)

set_option maxRecDepth 100000 in
/-- The tables of the program hold the cells' words. -/
theorem tables : ((List.range {NCELL}).all fun i =>
    ((List.range {DEG + 3}).all fun k =>
      decide (erfTab (words.T.getD k []) (BitVec.ofNat 32 i) = (cells.getD i {dflt}).w k)) &&
      decide (words.T.length = {DEG + 3}) &&
      decide (erfTab words.C (BitVec.ofNat 32 i) = (cells.getD i {dflt}).c)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem exp_tab : expTabOK words.H words.L = true := by decide +kernel

end Mathri.Erfc.F64.Cert
'''
    open(os.path.join(ROOT, 'Mathri/Erfc/F64/Cert.lean'), 'w').write(as_module(txt))


if __name__ == '__main__':
    main()
