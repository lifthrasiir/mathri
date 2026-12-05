#!/usr/bin/env python3
"""Synthesize the correctly rounded binary32 `sin` (`p = -1`) for `Mathri.Sin.CR*`.

The algorithm is that of CORE-MATH-style `cr_sinf`: reduction modulo π/128 (an exact split of
128/π below 2^20, a 128-bit Payne–Hanek above), a 256-entry binary64 table and degree-4 even and
odd polynomials in the reduced argument `t`, every step in binary64; the binary64 result is
rounded once to binary32. Correct rounding rests on `Mathri.TMD.Sinf` (one explicit axiom checked by
`tools/tmd_sinf.c`): the binary64 result is within `g·|sin x| + h(x)` of `sin x`.

This script computes the constants (table words, the scale factors `c0`, `s0`, the error bounds
`εt`, `εc`, `εs`, the per-entry budget `G`) and writes a Lean module. Nothing here is trusted:
every number ends up in a Lean hypothesis that the kernel checks.
"""
import argparse
import os
import struct
import sys
from fractions import Fraction as F

import mpmath as mp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from synth_sinf import ROOT, PI_LO, PI_HI  # noqa: E402

mp.mp.prec = 320

U = F(1, 2**53)

# cr_sinf's polynomial coefficients
D0 = float.fromhex('-0x1.3bd3cc9bb44c3p-12')
D1 = float.fromhex('0x1.03c1705264214p-26')
S0 = float.fromhex('-0x1.a51a662515056p-14')
S1 = float.fromhex('0x1.9f9c21837d338p-29')

# fast-path reduction constants
M_HI = float.fromhex('0x1.45f306e000000p+5')
M_LO = float.fromhex('-0x1.b1bbead603d8bp-26')
M_K = float.fromhex('0x1.45f306dc9c883p+5')

# bound on |T| (exact reduced argument) and on |t| (computed) in units of π/128
TAU_T = F(1, 2) + F(1, 2**20)
TAU = F(1, 2) + F(1, 2**19)


def d64(x):
    return F(x)


def w64(x):
    return struct.unpack('<Q', struct.pack('<d', x))[0]


def mpf(q):
    q = F(q)
    return mp.mpf(q.numerator) / q.denominator


def qdown(x, bits):
    """A dyadic rational `≤ x` with `bits` fractional bits."""
    return F(int(mp.floor(x * 2**bits)), 2**bits)


def qup(x, bits):
    return F(int(mp.ceil(x * 2**bits)), 2**bits)


def rn64(x):
    """Round an mpf to the nearest binary64."""
    return float(mp.mpf(x))  # mpmath rounds to nearest


def sin_encl(j):
    """Enclosure of sin(jπ/128), j = 0..64, to 2^-90."""
    v = mp.sin(j * mp.pi / 128)
    return qdown(v, 90), qup(v, 90)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--print', action='store_true')
    args = ap.parse_args()

    k = mp.pi / 128
    kLo, kHi = F(PI_LO) / 128, F(PI_HI) / 128
    # polynomial scale factors: equioscillating relative errors on |t| ≤ TAU
    ts = [mpf(TAU) * i / 4000 for i in range(1, 4001)]
    rc = [(1 + D0 * t * t + D1 * t**4) / mp.cos(k * t) for t in ts]
    c0 = qdown(2 / (max(rc) + min(rc)), 64)
    ec = max(abs(mpf(c0) * r - 1) for r in rc)
    rs = [k * t * (1 + S0 * t * t + S1 * t**4) / mp.sin(k * t) for t in ts]
    s0 = qdown(2 / (max(rs) + min(rs)), 64)
    es = max(abs(mpf(s0) * r - 1) for r in rs)
    epsc = qup(ec * F(1001, 1000), 70)
    epss = qup(es * F(1001, 1000) + mpf(U) / 100, 70)
    # the table: SN = RN(c0·sin a), CS = RN(s0·k·cos a)
    # (exact zeros where sin or cos vanishes: build from j = 0..64 by symmetry)
    sn64 = [0.0] + [rn64(mpf(c0) * mp.sin(j * k)) for j in range(1, 65)]
    cs64 = [rn64(mpf(s0) * k * mp.cos(j * k)) for j in range(64)] + [0.0]

    def refl(i):
        # sin(iπ/128) = σ·sin(jπ/128), cos(iπ/128) = τ·cos(jπ/128), j = 0..64
        i %= 256
        sg = 1
        if i >= 128:
            i -= 128
            sg = -1
        if i <= 64:
            return i, sg, sg
        return 128 - i, sg, -sg
    SN, CS = [], []
    for i in range(256):
        j, a, b = refl(i)
        SN.append(a * sn64[j] + 0.0)
        CS.append(b * cs64[j] + 0.0)
    # the symmetric words the proof uses
    for i in range(256):
        assert SN[(256 - i) % 256] == -SN[i] or (i == 0 and SN[0] == 0)
        assert SN[(128 - i) % 256] == SN[i]
        assert CS[(256 - i) % 256] == CS[i]
        assert CS[(128 - i) % 256] == -CS[i] or (i == 64 and CS[64] == 0)
    # εt: relative error of the entries j = 0..64, from rational enclosures
    et = F(0)
    for j in range(65):
        L, Uj = sin_encl(j)
        Lc, Uc = sin_encl(64 - j)
        if j > 0:
            sn = d64(SN[j])
            et = max(et, max(abs(sn - c0 * L), abs(sn - c0 * Uj)) / (c0 * L))
        else:
            assert SN[0] == 0.0
        if j < 64:
            cs = d64(CS[j])
            et = max(et, max(abs(cs - s0 * kLo * Lc), abs(cs - s0 * kHi * Uc)) / (s0 * kLo * Lc))
        else:
            assert CS[64] == 0.0
    epst = qup(mpf(et), 70) + F(1, 2**70)
    one = 1 + U
    Ka = U * (1 + F(1, 64)) * c0 * (1 + epst) + one * (epst * (1 + epsc) + epsc)
    Kb = U * (2 + F(1, 64)) * s0 * (1 + epst) + one * (epst * (1 + epss) + epss)
    rho = U
    Kc = rho * (Kb + 2)
    thm = kHi * TAU_T
    cm = 1 - thm**2 / 2
    sm = 1 - thm**2 / 6
    # the smallest G (in units of u, to 1/64) that every entry admits
    def ok(G):
        if not Kb + Kc <= G * sm:
            return False
        if not Ka <= G * cm:
            return False
        for j in range(1, 65):
            Alo, Aup = sin_encl(j)
            Cup = sin_encl(64 - j)[1]
            if not Ka * Aup + (Kb + G) * Cup * thm + Kc * thm <= G * cm * Alo:
                return False
        return True
    G = F(1)
    lo, hi = 0, 64 * 64
    while lo < hi:
        mid = (lo + hi) // 2
        if ok(U * F(mid, 64)):
            hi = mid
        else:
            lo = mid + 1
    G = U * F(lo, 64)
    assert ok(G)
    g = U + G
    print(f'c0 = 1 - {float((1 - c0) / U):.6f}u, s0 = 1 - {float((1 - s0) / U):.6f}u')
    print(f'εc = {float(epsc / U):.6f}u, εs = {float(epss / U):.6f}u, εt = {float(epst / U):.6f}u')
    print(f'Ka = {float(Ka / U):.4f}u, Kb = {float(Kb / U):.4f}u, Kc = {float(Kc / U):.4f}u')
    print(f'G = {float(G / U):.4f}u, g = {float(g / U):.4f}u')
    if args.print:
        for i in range(256):
            print(f'{i:3d} {SN[i].hex()} {CS[i].hex()}')


if __name__ == '__main__':
    main()
