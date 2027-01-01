"""Binary32 cells of Horner's scheme (`Mathri/Erf/F32/PnCell.lean`, `Mathri/Erfc/F32/PnCell.lean`): the rounding
of the coefficients, and the checks' bounds of the errors in rational arithmetic. Used by
tools/gen/erf/gen_erfcf_pn.py.
"""
import os
import struct
import sys

import mpmath as mp
from gmpy2 import mpq as Q

import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
import gen_erff as G  # noqa: E402

mp.mp.prec = 400
FU, FH = Q(1, 2 ** 24), Q(1, 2 ** 150)


def f32(v):
    return struct.unpack('<f', struct.pack('<f', float(v)))[0]


def f32w(v):
    return struct.unpack('<I', struct.pack('<f', float(v)))[0]


def f32q(w):
    return Q(struct.unpack('<f', struct.pack('<I', w))[0])


def cheb(f, r, d):
    n = d + 1
    nodes = [r * mp.cos(mp.pi * (2 * k + 1) / (2 * n)) for k in range(n)]
    A = mp.matrix([[t ** j for j in range(n)] for t in nodes])
    return list(mp.lu_solve(A, mp.matrix([f(t) for t in nodes])))


def round_fit(f, r, d):
    """Chebyshev interpolation of `f` at degree `d`, each coefficient rounded to binary32 from the
    top down, the lower ones refitted after each."""
    out = [None] * (d + 1)
    cur = cheb(f, r, d)
    for k in range(d, 0, -1):
        out[k] = f32(cur[k])
        cur = cheb(lambda h, k=k, out=out: f(h) - sum(out[i] * h ** i for i in range(k, d + 1)),
                   r, k - 1) + [0] * (d + 1 - k)
    out[0] = f32(cur[0])
    return out


# ---- the mirror of the checks ---------------------------------------------------------------

def horner_e32(fm, R, cs):
    if len(cs) <= 1:
        return Q(0)
    e = horner_e32(fm, R, cs[1:])
    B = G.hornerB(R, cs[1:])
    p = R * e if fm else R * e + FU * (R * (B + e)) + FH
    return p + FU * (abs(cs[0]) + R * B + p) + FH


def cell_err_gen(cp, rs, P, M, n, m):
    cm = G.mpq_val(cp)
    E0, d1 = G.mid(*G.encl(mp.erf(cm), n))
    K0, d2 = G.mid(*G.encl(2 / mp.sqrt(mp.pi) * mp.exp(-cm * cm), n))
    u = [Q(0), -2 * cp, Q(-1)]
    J = G.pint(G.pexpT(u, M))
    D = G.padd(P, G.psmul(Q(-1), G.padd([E0], G.psmul(K0, J))))
    U = G.pabs(u, rs)
    assert U <= 1
    dI = U ** M * Q(M + 1, G.fact(M) * M) * rs
    return G.pbnd(D, -rs, 2 * rs / m, m) + d1 + d2 * G.pabs(J, rs) + (abs(K0) + d2) * dI
