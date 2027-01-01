#!/usr/bin/env python3
"""Generate the tables and certificates of the binary64 `lgamma` (`Mathri.Lgamma.F64`):

* `Data.lean`: the 33 cells of `log Γ(1 + t)`, `|t| ≤ 1/2` (`Mathri.Lgamma.LCell`, center `k/32`,
  `z = 32t - k`), and the cells around the zeros of `log |Γ|` (`Mathri.Lgamma.ZCert`), with their
  tables indexed by `n = round(x)` and the sign of `t = x - n`;
* `Cert.lean`, `Cert/C*.lean`: the checks (`LCell.ok`, `ZCert.cok`), by `decide +kernel`;
* `Cert/Low.lean`: `log |Γ|` at the ends of the zero cells (`Mathri.Lgamma.lowOk`);
* `ZTab.lean` (`--ztab`): the zero cells' table of the program, `q₀` split in two words.

Usage: python3 tools/gen/gamma/gen_lgamma64.py   (about a minute; mpmath at 400 bits)
       python3 tools/gen/gamma/gen_lgamma64.py --ztab   (`ZTab.lean` from `Data.lean`, at once)
"""
import os
import sys

import mpmath as mp
from gmpy2 import mpq as Q

ROOT = os.path.abspath(os.path.join(__file__, '../../../..'))
import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
from leanmod import as_module  # noqa: E402
from gen_erff import cheb_fit  # noqa: E402
from gen_erf64 import wordf, dq, split26  # noqa: E402

mp.mp.prec = 400
LG = lambda x: mp.re(mp.loggamma(x))  # noqa: E731
# The threshold: outside the zero cells, |lgamma| ≥ T.
T = mp.mpf(2) ** -6
# The Taylor models: L1 cells (N, n, K, p) and zero cells (N, n, K, N', p).
LTM = (13, 70, 80, 130)
ZTM = (16, 64, 90, 24, 130)
# The zero cells' polynomial: a1·u + u²·Q(u), Q of degree ZD.
ZD = 14
NOCELL = wordf(-1.0)


def sfit(f, R, D):
    c = cheb_fit(lambda u: f(u * R), mp.mpf(1), D)
    return [c[j] / R ** j for j in range(D + 1)]


def l1cell(k):
    """The words c0h c0l c1h c1l q₀… of log Γ(1 + k/32 + z/32) on |z| ≤ 1/2."""
    c = 1 + mp.mpf(k) / 32
    f = lambda z: LG(c + z / 32)  # noqa: E731
    R = mp.mpf(1) / 2
    for D in range(6, 20):
        if k == 0:
            g = lambda z: f(z) / z if z != 0 else mp.digamma(1) / 32  # noqa: E731
            cf = [mp.mpf(0)] + sfit(g, R, D - 1)
        else:
            cf = sfit(f, R, D)
        zs = [R * (mp.mpf(i) / 32 - 1) for i in range(65)]
        e0 = max(abs(sum(cf[j] * z ** j for j in range(D + 1)) - f(z)) for z in zs)
        if e0 < mp.mpf(2) ** -72:
            break
    c0h = wordf(cf[0])
    c0l = wordf(cf[0] - mp.mpf(float(cf[0])))
    c1h = split26(cf[1])
    c1l = wordf(cf[1] - mp.mpf(float(dq(c1h))))
    return [c0h, c0l, c1h, c1l] + [wordf(x) for x in cf[2:]]


def zeros():
    zs = [mp.mpf(1), mp.mpf(2)]
    for n in range(2, 17):
        a, b = mp.mpf(-n - 1), mp.mpf(-n)
        xm = mp.findroot(mp.digamma, a + mp.mpf(1) / 2)
        for lo, hi in ((a + mp.mpf(2) ** -300, xm), (xm, b - mp.mpf(2) ** -300)):
            sl = LG(lo) > 0
            for _ in range(360):
                m = (lo + hi) / 2
                if (LG(m) > 0) == sl:
                    lo = m
                else:
                    hi = m
            zs.append((lo + hi) / 2)
    return zs


def qup(v, bits=8):
    """A dyadic rational ≥ |v| with `bits` significant bits."""
    v = abs(mp.mpf(v))
    e = int(mp.floor(mp.log(v, 2))) - bits + 1
    return Q(int(mp.ceil(v / mp.mpf(2) ** e))) * Q(2) ** e


def qdown(v, bits=8):
    v = abs(mp.mpf(v))
    e = int(mp.floor(mp.log(v, 2))) - bits + 1
    return Q(int(mp.floor(v / mp.mpf(2) ** e))) * Q(2) ** e


def zcell(r):
    """The cell of the zero `r`, or None when the binary64 neighbours of `r` stay ≥ 2T away."""
    ch = mp.mpf(float(r))
    cl = mp.mpf(float(r - ch))
    c = ch + cl
    e = int(mp.floor(mp.log(abs(ch), 2)))
    U = mp.mpf(2) ** (e - 52)
    if r < 0:
        nb = [ch + j * U for j in (-1, 0, 1)]
        if min(abs(LG(x)) for x in nb if x != mp.nint(x)) > 2 * T:
            return None
    ps = mp.digamma(r)
    rho = 5 * T / 4 / abs(ps)
    er = int(mp.floor(mp.log(rho, 2)))
    rho = mp.floor(rho / mp.mpf(2) ** (er - 7)) * mp.mpf(2) ** (er - 7)
    s = max(0, int(mp.ceil(mp.log(abs(ps), 2))))
    D = ZD
    # the evaluation (`Mathri.Tgamma.DCell.ok`) wants `|q₀| ≤ 4` and `|q_k| ≤ 8`: near a pole the
    # coefficients grow, and a larger scale shrinks them
    while True:
        S = mp.mpf(2) ** s
        cf = [mp.polygamma(k, c) / mp.factorial(k + 1) / S ** (k + 1) for k in range(D + 2)]
        if abs(cf[1]) <= 4 and all(abs(x) <= 8 for x in cf[2:]):
            break
        s += 1
    a1h = split26(cf[0])
    a1l = wordf(cf[0] - mp.mpf(float(dq(a1h))))
    ws = [a1h, a1l] + [wordf(x) for x in cf[1:]]
    K = LG(c)
    kw = wordf(K)
    q = Q(dq(wordf(cl))) / Q(2) ** (e - 52) if e >= 52 else Q(dq(wordf(cl))) * Q(2) ** (52 - e)
    fr = q - (q.numerator // q.denominator)
    dm = Q(2) ** (e - 52) * (min(fr, 1 - fr) if cl != 0 else 1)
    Rq = Q(dq(wordf(rho))) + abs(Q(dq(wordf(cl))))
    Rq = Rq * (1 + Q(1, 2 ** 20))
    m = 0 if r > 0 else int(mp.floor(-c)) + 2
    return dict(
        r=r, n=int(mp.nint(r)), neg=bool(r - mp.nint(r) < 0), ch=wordf(ch), cl=wordf(cl), R=Rq, s=s,
        m=m, ws=ws, rw=wordf(rho), kw=kw, e=e, dm=dm,
        e1b=qup(abs(ps) / 2 ** 57), kbb=(qup(K) if K != 0 else Q(0)) + Q(1, 2 ** 120),
        mb=qdown(abs(ps) * mp.mpf(0.9)), ekb=Q(1, 2 ** 120) + (qup(K / 2 ** 53) if K != 0 else 0),
        S=S)


def showq(q):
    q = Q(q)
    return f'({q.numerator} : ℚ) / {q.denominator}'


def hexl(ws):
    return ', '.join(f'0x{w:016x}' for w in ws)


def main():
    L1 = [(k, l1cell(k)) for k in range(-16, 17)]
    Z = [z for z in (zcell(r) for r in zeros()) if z is not None]
    print(f'{len(L1)} L1 cells, {len(Z)} zero cells', file=sys.stderr)
    # the L1 tables: c0h c0l c1h c1l q₀…, padded with zeros to a common degree and 64 entries
    nl = max(len(ws) for _, ws in L1)
    L1 = [(k, ws + [0] * (nl - len(ws))) for k, ws in L1]
    ltab = [[ws[j] for _, ws in L1] + [0] * 31 for j in range(nl)]
    # the zero tables, index 2·(n + 17) + [t < 0], n = -17 … 8
    idx = {}
    for i, z in enumerate(Z):
        for neg in ((False, True) if z['n'] > 0 else (z['neg'],)):
            idx[2 * (z['n'] + 17) + int(neg)] = i
    fields = ['ch', 'cl', 'rw', 'S', 'kw']
    ztab = []
    for f in fields:
        col = []
        for j in range(64):
            if j in idx:
                z = Z[idx[j]]
                col.append(wordf(z['S']) if f == 'S' else z[f])
            else:
                col.append(NOCELL if f == 'rw' else 0)
        ztab.append(col)
    nz = len(Z[0]['ws'])
    for j in range(nz):
        ztab.append([Z[idx[i]]['ws'][j] if i in idx else 0 for i in range(64)])
    lcells = ',\n'.join(f'  ⟨⟨[{hexl(ws)}], 1 / 2⟩, {k}, {LTM[0]}, {LTM[1]}, {LTM[2]}, {LTM[3]}⟩'
                        for k, ws in L1)
    zcs = ',\n'.join(
        f'  ⟨0x{z["ch"]:016x}, 0x{z["cl"]:016x}, {showq(z["R"])}, {z["s"]}, {z["m"]}, {ZTM[0]}, {ZTM[1]}, '
        f'{ZTM[2]}, {ZTM[3]}, {ZTM[4]},\n    [{hexl(z["ws"])}],\n    0x{z["rw"]:016x}, 0x{z["kw"]:016x}, {z["e"]}, '
        f'{showq(z["dm"])},\n    {showq(z["e1b"])}, {showq(z["kbb"])}, {showq(z["mb"])}, {showq(z["ekb"])}⟩'
        for z in Z)
    zidx = ', '.join(str(idx.get(j, len(Z))) for j in range(64))
    data = f'''/-
Generated by `tools/gen/gamma/gen_lgamma64.py`; do not edit.

The cells of the binary64 `lgamma`:

* `cells`: `log Γ(1 + t)` on `|t| ≤ 1/2`, the cell `k + 16` of center `k/32` (`k = -16 … 16`,
  `z = 32t - k`), and their tables `LT` (`c0h, c0l, c1h, c1l, q₀, …`);
* `zc`: the cells around the zeros of `log |Γ|` (`1`, `2`, two in each `(-n-1, -n)` for
  `n = 2 … 15`, one in `(-17, -16)`), and their tables `ZT` (`ch, cl, ρ, 2^s, kw, a1h, a1l, q₀, …`)
  at the index `2·(n + 17) + [t < 0]` of `x = n + t`, `n = -17 … 8` (`ZI`: the cell, `zc.length`
  for none; `ρ = -1` there).
-/
import Mathri.Lgamma.F64.LCell
import Mathri.Lgamma.F64.ZCert

namespace Mathri.Lgamma.F64.Data

open Mathri.Lgamma

/-- The cells of `log Γ(1 + t)`. -/
def cells : List LCell := [
{lcells}]

theorem cells_length : cells.length = 33 := rfl

/-- Their tables, one per coefficient. -/
def LT : List (List ℕ) := [
{(',' + chr(10)).join('  [' + hexl(t) + ']' for t in ltab)}]

/-- The zero cells. -/
def zc : List ZCert := [
{zcs}]

theorem zc_length : zc.length = {len(Z)} := rfl

/-- The tables of the zero cells. -/
def ZT : List (List ℕ) := [
{(',' + chr(10)).join('  [' + hexl(t) + ']' for t in ztab)}]

/-- The cell at each index. -/
def ZI : List ℕ := [{zidx}]

end Mathri.Lgamma.F64.Data
'''
    os.makedirs(os.path.join(ROOT, 'Mathri/Lgamma/F64/Cert'), exist_ok=True)
    open(os.path.join(ROOT, 'Mathri/Lgamma/F64/Data.lean'), 'w').write(as_module(data))
    certs = []
    CHL, CHZ = 3, 2
    for j in range(0, 33, CHL):
        certs.append(('cells', 'LCell.ok', j, min(CHL, 33 - j)))
    for j in range(0, len(Z), CHZ):
        certs.append(('zc', 'ZCert.cok', j, min(CHZ, len(Z) - j)))
    for i, (lst, chk, j, k) in enumerate(certs):
        cert = f'''/-
Generated by `tools/gen/gamma/gen_lgamma64.py`; do not edit.

The cells {j} … {j + k - 1} of `{lst}` of the binary64 `lgamma` pass their checks (`{chk}`).
-/
import Mathri.Lgamma.F64.Data

namespace Mathri.Lgamma.F64.Cert.C{i}

open Mathri.Lgamma Mathri.Lgamma.F64.Data

set_option maxRecDepth 100000 in
theorem ok : (({lst}.drop {j}).take {k}).all {chk} = true := by
  decide +kernel

end Mathri.Lgamma.F64.Cert.C{i}
'''
        open(os.path.join(ROOT, f'Mathri/Lgamma/F64/Cert/C{i}.lean'), 'w').write(as_module(cert))
    low = '''/-
Generated by `tools/gen/gamma/gen_lgamma64.py`; do not edit.

The zero cells of the binary64 `lgamma` in pairs: `log |Γ|` at the ends of the cells
(`Mathri.Lgamma.lowOk`).
-/
import Mathri.Lgamma.F64.Data
import Mathri.Lgamma.F64.Lower

namespace Mathri.Lgamma.F64.Cert.Low

open Mathri.Lgamma Mathri.Lgamma.F64.Data

set_option maxRecDepth 100000 in
theorem ok : lowOk zc = true := by
  decide +kernel

end Mathri.Lgamma.F64.Cert.Low
'''
    open(os.path.join(ROOT, 'Mathri/Lgamma/F64/Cert/Low.lean'), 'w').write(as_module(low))
    nl_ = sum(1 for c in certs if c[0] == 'cells')
    imports = '\n'.join(f'import Mathri.Lgamma.F64.Cert.C{i}' for i in range(len(certs)))
    lcases = '\n'.join(f'  · exact Mathri.Lgamma.F64.Cert.C{i}.ok' for i in range(nl_))
    zcases = '\n'.join(f'  · exact Mathri.Lgamma.F64.Cert.C{i}.ok' for i in range(nl_, len(certs)))
    agg = f'''/-
Generated by `tools/gen/gamma/gen_lgamma64.py`; do not edit.

Every cell of the binary64 `lgamma` passes its checks (`Mathri.Lgamma.LCell.ok`,
`Mathri.Lgamma.ZCert.cok`).
-/
import Mathri.Lgamma.F64.Data
{imports}

namespace Mathri.Lgamma.F64.Cert

open Mathri.Lgamma Mathri.Lgamma.F64.Data Mathri.Tgamma

theorem ok : ∀ g ∈ cells, g.ok = true := by
  refine List.all_eq_true.1 (all_of_chunks LCell.ok {CHL} {nl_} cells (by decide) fun j hj => ?_)
  interval_cases j
{lcases}

theorem zok : ∀ z ∈ zc, z.cok = true := by
  refine List.all_eq_true.1 (all_of_chunks ZCert.cok {CHZ} {len(certs) - nl_} zc (by decide) fun j hj => ?_)
  interval_cases j
{zcases}

end Mathri.Lgamma.F64.Cert
'''
    open(os.path.join(ROOT, 'Mathri/Lgamma/F64/Cert.lean'), 'w').write(
        as_module(agg, private_imports=r'Mathri\.Lgamma\.F64\.Cert\.C\d+'))


def ztab():
    """`ZTab.lean`: the zero cells' table for the program, from `ZT` of `Data.lean`, with `q₀` split
    into a 26-bit head (its low 27 bits clear) and the rest, both binary64 words."""
    import re
    text = open(os.path.join(ROOT, 'Mathri/Lgamma/F64/Data.lean')).read()
    body = text.split('def ZT : List (List ℕ) := [')[1].split(']]')[0] + ']'
    rows = [[int(w, 16) for w in re.findall(r'0x[0-9a-f]+', r)] for r in body.split('\n') if '0x' in r]
    assert len(rows) == 5 + 17 and all(len(r) == 64 for r in rows)
    q0 = rows[7]
    q0h = [w >> 27 << 27 for w in q0]
    q0l = [wordf(dq(a) - dq(b)) for a, b in zip(q0, q0h)]
    assert all(dq(a) == dq(b) + dq(c) for a, b, c in zip(q0, q0h, q0l))
    rows = rows[:7] + [q0h, q0l] + rows[8:]
    tab = (',' + chr(10)).join('  [' + hexl(t) + ']' for t in rows)
    out = f'''/-
Generated by `tools/gen/gamma/gen_lgamma64.py --ztab`; do not edit.

The table of the zero cells of the binary64 `lgamma` the program reads, at the index
`2·(n + 17) + [t < 0]` of `x = n + t`: `ch, cl, ρ, 2^s, kw, a1h, a1l`, then `q₀` as a head of 26
bits and the rest, then `q₁, …` (`Mathri.Lgamma.F64.Data.ZT` with `q₀` split).
-/
import Mathri.Lgamma.F64.Data

namespace Mathri.Lgamma.F64.Data

/-- The zero cells' table of the program. -/
def ZT2 : List (List ℕ) := [
{tab}]

end Mathri.Lgamma.F64.Data
'''
    open(os.path.join(ROOT, 'Mathri/Lgamma/F64/ZTab.lean'), 'w').write(as_module(out))


if __name__ == '__main__':
    if sys.argv[1:] == ['--ztab']:
        ztab()
    else:
        main()
