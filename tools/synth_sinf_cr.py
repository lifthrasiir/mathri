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
    """Enclosure of sin(jπ/128), j = 0..64: 80 fractional bits, at least 2^-84 away from the value
    (room for `interval`); exact at j = 0."""
    if j == 0:
        return F(0), F(0)
    v = mp.sin(j * mp.pi / 128)
    return qdown(v - mp.mpf(2)**-84, 80), qup(v + mp.mpf(2)**-84, 80)


PI_LO96 = F(248902613312231085230521944621, 2**96)
PI_HI96 = F(248902613312231085230521944624, 2**96)
K_LO, K_HI = PI_LO96 / 128, PI_HI96 / 128
TH_M = K_HI * TAU_T
CM = 1 - TH_M**2 / 2
SM = 1 - TH_M**2 / 6


def refl(i):
    """`crRefl`: sin(iπ/128) = σ·sin(jπ/128), cos(iπ/128) = τ·cos(jπ/128), j = 0..64."""
    if i <= 64:
        return i, 1, 1
    if i <= 128:
        return 128 - i, 1, -1
    if i <= 192:
        return i - 128, -1, -1
    return 256 - i, -1, 1


def tab_ok(T):
    """`CRTab.ok`, step by step (the kernel decides the same)."""
    snQ, csQ, sLo, sHi = T['snQ'], T['csQ'], T['sLo'], T['sHi']
    c0, s0, et, ec, es, G = T['c0'], T['s0'], T['et'], T['ec'], T['es'], T['G']
    Ka = U * (1 + F(1, 64)) * c0 * (1 + et) + (1 + U) * (et * (1 + ec) + ec)
    Kb = U * (2 + F(1, 64)) * s0 * (1 + et) + (1 + U) * (et * (1 + es) + es)
    Kc = U * (Kb + 2)
    ok = [len(snQ) == 256, len(csQ) == 256, len(sLo) == 65, len(sHi) == 65, c0 > 0, s0 > 0,
          et >= 0, ec >= 0, es >= 0, G >= 0, Kb <= 1]
    for i in range(256):
        j, a, b = refl(i)
        ok.append(snQ[i] == a * snQ[j] and csQ[i] == b * csQ[j])
    ok += [snQ[0] == 0, csQ[64] == 0]

    def enc(v, lo, hi, E):
        return abs(v - lo) <= E and abs(v - hi) <= E
    for j in range(64):
        ok += [sLo[j + 1] > 0, sLo[j + 1] <= sHi[j + 1],
               enc(snQ[j + 1], c0 * sLo[j + 1], c0 * sHi[j + 1], et * c0 * sLo[j + 1]),
               enc(csQ[j], s0 * K_LO * sLo[64 - j], s0 * K_HI * sHi[64 - j],
                   et * s0 * K_LO * sLo[64 - j]),
               Ka * sHi[j + 1] + (Kb + G) * sHi[63 - j] * TH_M + Kc * TH_M <= G * CM * sLo[j + 1]]
    ok += [Ka <= G * CM, Kb + Kc <= G * SM, sHi[64] <= 1 + F(1, 2**80), CM >= 0, SM >= 0, TH_M <= 1]
    return all(ok)


def lean_q(q):
    q = F(q)
    # typed operands: an untyped `(n / d)` in a long list takes Lean ~0.1 s each to elaborate
    if q.denominator == 1:
        return f'({q.numerator} : ℚ)'
    return f'(({q.numerator} : ℚ) / ({q.denominator} : ℚ))'


def lean_qs(qs, per=1):
    return '[' + ',\n    '.join(lean_q(q) for q in qs) + ']'


PI_LO270 = F(5960033515794699457007369302470326069713197094148381572444522923916310846933979465,
             2**270)
PH_BMIN, PH_BMAX = 147, 254


def ph_rows():
    """The limbs of `phQ lo (b + 32) mod 2^128` for `PH_BMIN ≤ b ≤ PH_BMAX` (`crRowOK`)."""
    T = [[0] * 256 for _ in range(4)]
    for b in range(PH_BMIN, PH_BMAX + 1):
        q = F(2)**(b + 32 - 55) / PI_LO270
        W = (q.numerator // q.denominator) % 2**128
        for k in range(4):
            T[k][b] = (W >> (96 - 32 * k)) & 0xffffffff
    return T


def hard_list():
    """`Mathri.TMD.sinfHard`, parsed from the Lean module."""
    path = os.path.join(ROOT, 'Mathri', 'TMD', 'Sinf.lean')
    out = []
    inside = False
    for line in open(path):
        if line.startswith('-- BEGIN sinfHard'):
            inside = True
        elif line.startswith('-- END sinfHard'):
            break
        elif inside:
            a, b = line.strip().strip(',').strip('()').split(',')
            out.append((int(a, 16), int(b, 16)))
    return out


def lean_words(ws, n):
    rows = []
    for i in range(0, len(ws), 4):
        rows.append(', '.join(f'0x{w:0{n // 4}x}#{n}' for w in ws[i:i + 4]))
    return '[\n    ' + ',\n    '.join(rows) + ']'


def emit(path, T, SN, CS, ex, cmd):
    q = lean_q
    words = dict(SN=[w64(v) for v in SN], CS=[w64(v) for v in CS])
    TT = ph_rows()
    mod = 'MathriSinfCR'
    o = []
    o.append(f"""/-
Generated by `{cmd}`.
Do not edit: rerun the script.

`mathri_sinf_cr`: the correctly rounded binary32 `sin` on every input (`p = -1`), from the
explicit axiom `Mathri.TMD.sinf_tmd`.
-/
import Mathri.Sin.CRSpec
import FloatLib.Tactic.Interval
import FloatLib.Tactic.FloatDecide

namespace Mathri.Gen.{mod}

open Mathri.Sin Mathri.F64

set_option maxHeartbeats 4000000 in
def P : CRTab where
  snQ := {lean_qs(T['snQ'])}
  csQ := {lean_qs(T['csQ'])}
  sLo := {lean_qs(T['sLo'])}
  sHi := {lean_qs(T['sHi'])}
  c0 := {q(T['c0'])}
  s0 := {q(T['s0'])}
  εt := {q(T['et'])}
  εc := {q(T['ec'])}
  εs := {q(T['es'])}
  G := {q(T['G'])}

set_option maxHeartbeats 4000000 in
def W : CRWords where
  wD0 := 0x{w64(D0):016x}
  wD1 := 0x{w64(D1):016x}
  wS0 := 0x{w64(S0):016x}
  wS1 := 0x{w64(S1):016x}
  qD0 := {q(d64(D0))}
  qD1 := {q(d64(D1))}
  qS0 := {q(d64(S0))}
  qS1 := {q(d64(S1))}
  SN := {lean_words(words['SN'], 64)}
  CS := {lean_words(words['CS'], 64)}
  T0 := {lean_words(TT[0], 64)}
  T1 := {lean_words(TT[1], 64)}
  T2 := {lean_words(TT[2], 64)}
  T3 := {lean_words(TT[3], 64)}
  ex := [{', '.join(f'(0x{a:08x}#32, 0x{b:08x}#32)' for a, b in ex)}]

set_option maxRecDepth 100000 in
theorem P_ok : P.ok = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem W_ok : W.ok P Mathri.TMD.sinfHard = true := by decide +kernel
""")
    for j in range(65):
        lo, hi = T['sLo'][j], T['sHi'][j]
        o.append(f"""
set_option maxRecDepth 100000 in
theorem encl{j} : ((P.sLo.getD {j} 0 : ℚ) : ℝ) ≤ Real.sin (((({j} : ℕ)) : ℝ) * Real.pi / 128) ∧
    Real.sin (((({j} : ℕ)) : ℝ) * Real.pi / 128) ≤ ((P.sHi.getD {j} 0 : ℚ) : ℝ) := by
  show (({q(lo)} : ℚ) : ℝ) ≤ _ ∧ _ ≤ (({q(hi)} : ℚ) : ℝ)
  obtain ⟨h1, h2⟩ := Mathri.Real.pi_mem96
  push_cast
  generalize Real.pi = p at h1 h2 ⊢
  constructor <;> interval (precision := 100) (degree := 30) (depth := 4)
""")
    o.append(f"""
theorem hencl : ∀ j < 65, ((P.sLo.getD j 0 : ℚ) : ℝ) ≤ Real.sin (j * Real.pi / 128) ∧
    Real.sin (j * Real.pi / 128) ≤ ((P.sHi.getD j 0 : ℚ) : ℝ) := by
  intro j hj
  interval_cases j
  exacts [{', '.join(f'encl{j}' for j in range(65))}]

set_option maxRecDepth 100000 in
theorem hoc : ∀ S ∈ Set.Icc (0 : ℝ) ((1 / 2 + 1 / 2 ^ 19) ^ 2),
    |((P.c0 : ℚ) : ℝ) - 1 + S * (P.c0 * W.qD0 + (Real.pi / 128) ^ 2 / 2) +
      S ^ 2 * (P.c0 * W.qD1 - (Real.pi / 128) ^ 4 / 24) + S ^ 3 * ((Real.pi / 128) ^ 6 / 720)| +
        1 / 2 ^ 65 ≤ P.εc * (1 - (Real.pi / 128) ^ 2 * S / 2) := by
  show ∀ S ∈ Set.Icc (0 : ℝ) ((1 / 2 + 1 / 2 ^ 19) ^ 2),
    |((({q(T['c0'])} : ℚ) : ℝ)) - 1 + S * ((({q(T['c0'])} : ℚ) : ℝ) * (({q(d64(D0))} : ℚ) : ℝ) + (Real.pi / 128) ^ 2 / 2) +
      S ^ 2 * ((({q(T['c0'])} : ℚ) : ℝ) * (({q(d64(D1))} : ℚ) : ℝ) - (Real.pi / 128) ^ 4 / 24) + S ^ 3 * ((Real.pi / 128) ^ 6 / 720)| +
        1 / 2 ^ 65 ≤ (({q(T['ec'])} : ℚ) : ℝ) * (1 - (Real.pi / 128) ^ 2 * S / 2)
  obtain ⟨h1, h2⟩ := Mathri.Real.pi_mem96
  push_cast
  generalize Real.pi = p at h1 h2 ⊢
  interval (precision := 90) (depth := 12)

set_option maxRecDepth 100000 in
theorem hos : ∀ S ∈ Set.Icc (0 : ℝ) ((1 / 2 + 1 / 2 ^ 19) ^ 2),
    |((P.s0 : ℚ) : ℝ) - 1 + S * (P.s0 * W.qS0 + (Real.pi / 128) ^ 2 / 6) +
      S ^ 2 * (P.s0 * W.qS1 - (Real.pi / 128) ^ 4 / 120) + S ^ 3 * ((Real.pi / 128) ^ 6 / 5040)| +
        1 / 2 ^ 68 ≤ P.εs * (1 - (Real.pi / 128) ^ 2 * S / 6) := by
  show ∀ S ∈ Set.Icc (0 : ℝ) ((1 / 2 + 1 / 2 ^ 19) ^ 2),
    |((({q(T['s0'])} : ℚ) : ℝ)) - 1 + S * ((({q(T['s0'])} : ℚ) : ℝ) * (({q(d64(S0))} : ℚ) : ℝ) + (Real.pi / 128) ^ 2 / 6) +
      S ^ 2 * ((({q(T['s0'])} : ℚ) : ℝ) * (({q(d64(S1))} : ℚ) : ℝ) - (Real.pi / 128) ^ 4 / 120) + S ^ 3 * ((Real.pi / 128) ^ 6 / 5040)| +
        1 / 2 ^ 68 ≤ (({q(T['es'])} : ℚ) : ℝ) * (1 - (Real.pi / 128) ^ 2 * S / 6)
  obtain ⟨h1, h2⟩ := Mathri.Real.pi_mem96
  push_cast
  generalize Real.pi = p at h1 h2 ⊢
  interval (precision := 90) (depth := 12)

set_option maxRecDepth 100000 in
theorem hard_ok : crHardOK W Mathri.TMD.sinfHard = true := by
  float_decide [crHardOK, crSinF, crMainF, crExF, crKerF, crKF, crRedF, crPHF, crPHW, extF, rndF,
    cvt64F, W, Mathri.TMD.sinfHard]

/-- The certified function. -/
def certified : CertifiedSinCR where
  fn := crFn W "mathri_sinf_cr"
  theorem_ := "Mathri.Gen.{mod}.certified"
  sound := crFn_spec P W "mathri_sinf_cr" P_ok W_ok hencl hoc hos Mathri.TMD.sinf_tmd hard_ok

end Mathri.Gen.{mod}
""")
    with open(path, 'w') as f:
        f.write(''.join(o))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--print', action='store_true')
    ap.add_argument('--lean', help='write the generated module to this file')
    args = ap.parse_args()

    k = mp.pi / 128
    # polynomial scale factors: equioscillating relative errors on |t| ≤ TAU
    ts = [mpf(TAU) * i / 4000 for i in range(1, 4001)]
    rc = [(1 + D0 * t * t + D1 * t**4) / mp.cos(k * t) for t in ts]
    c0 = qdown(2 / (max(rc) + min(rc)), 64)
    ec = max(abs(mpf(c0) * r - 1) for r in rc)
    rs = [k * t * (1 + S0 * t * t + S1 * t**4) / mp.sin(k * t) for t in ts]
    s0 = qdown(2 / (max(rs) + min(rs)), 64)
    es = max(abs(mpf(s0) * r - 1) for r in rs)
    epsc = qup(ec * F(1001, 1000) + mpf(U) / 1000, 70)
    epss = qup(es * F(1001, 1000) + mpf(U) / 100, 70)
    # the table: SN = RN(c0·sin a), CS = RN(s0·k·cos a), built from j = 0..64 by symmetry
    sn64 = [0.0] + [rn64(mpf(c0) * mp.sin(j * k)) for j in range(1, 65)]
    cs64 = [rn64(mpf(s0) * k * mp.cos(j * k)) for j in range(64)] + [0.0]
    SN, CS = [], []
    for i in range(256):
        j, a, b = refl(i)
        SN.append(a * sn64[j] + 0.0)
        CS.append(b * cs64[j] + 0.0)
    sLo, sHi = [], []
    for j in range(65):
        L, H = sin_encl(j)
        sLo.append(L)
        sHi.append(H)
    T = dict(snQ=[d64(v) for v in SN], csQ=[d64(v) for v in CS], sLo=sLo, sHi=sHi, c0=c0, s0=s0,
             ec=epsc, es=epss)
    # εt: the smallest (to 2^-70) that the enclosures admit
    et = F(0)
    for j in range(1, 65):
        sn = T['snQ'][j]
        et = max(et, max(abs(sn - c0 * sLo[j]), abs(sn - c0 * sHi[j])) / (c0 * sLo[j]))
    for j in range(64):
        cs = T['csQ'][j]
        lo, hi = s0 * K_LO * sLo[64 - j], s0 * K_HI * sHi[64 - j]
        et = max(et, max(abs(cs - lo), abs(cs - hi)) / (s0 * K_LO * sLo[64 - j]))
    T['et'] = qup(mpf(et), 70)
    # G: the smallest multiple of u/64 that passes
    lo, hi = 0, 64 * 64
    while lo < hi:
        mid = (lo + hi) // 2
        T['G'] = U * F(mid, 64)
        if tab_ok(T):
            hi = mid
        else:
            lo = mid + 1
    T['G'] = U * F(lo, 64)
    assert tab_ok(T)
    g = U + T['G']
    print(f'c0 = 1 - {float((1 - c0) / U):.6f}u, s0 = 1 - {float((1 - s0) / U):.6f}u')
    print(f'εc = {float(epsc / U):.6f}u, εs = {float(epss / U):.6f}u, εt = {float(T["et"] / U):.6f}u')
    print(f'G = {float(T["G"] / U):.4f}u, g = {float(g / U):.4f}u')
    if args.print:
        for i in range(256):
            print(f'{i:3d} {SN[i].hex()} {CS[i].hex()}')
    if args.lean:
        hard = dict(hard_list())
        # The hard inputs that the main path rounds the wrong way, found by running the program
        # on all of `sinfHard` (both signs); the program returns these from a lookup. A wrong or
        # missing entry fails `hard_ok`, which evaluates the program on every hard input.
        ex = [(0x55cafb2a, hard[0x55cafb2a]), (0x67a9242b, hard[0x67a9242b])]
        emit(args.lean, T, SN, CS, ex, 'tools/synth_sinf_cr.py --lean ' + args.lean)

if __name__ == '__main__':
    main()
