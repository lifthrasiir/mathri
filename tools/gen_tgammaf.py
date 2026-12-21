#!/usr/bin/env python3
"""Write the data and the certificates of the binary32 `tgamma` kernel (`docs/tgamma.md`):

* `Mathri/Tgamma/F32/Data.lean`: the 17 coefficient words of `P(t) ≈ Γ(3 + t)` (degree 16,
  `|t| ≤ 1/2`, `P(0) = 2`), the literal Taylor model `glit` of `Γ(3 + h)` on `|h| ≤ 1/2`
  (`Mathri.Tgamma.g3 24 70 80 28 18`, printed by Lean), and the bound `E = 2^-57` of `|P - Γ(3 + t)|`;
* `Mathri/Tgamma/F32/Cert/G.lean`: `g3 24 70 80 28 18 = glit`, by `decide +kernel`;
* `Mathri/Tgamma/F32/Cert/E<k>.lean`, `Cert/L.lean`: the bounds of `P - glit` on 32 pieces of
  `[-1/2, 1/2]` (8 a module) and of `glit - 7/3` on 8 pieces (`Mathri.Tgamma.base_spec`);
* `Mathri/Tgamma/F32/Cert.lean`: `Mathri.Tgamma.PolyOK` and `Mathri.Tgamma.TinyOK` of the data;
* `Mathri/Tgamma/F32/CR/Exc.lean`, `CR/ExcCert/{Keys,Vals,Slots}.lean`, `CR/Gen.lean`:
  `mathri_tgammaf_cr`, with the exceptions: every input listed
  by `Mathri.TMD.tgammafCellNear` (a binary64 inside its cell, of the sign of `Γ`) and the integers
  `1 … 14` (exactly `(n - 1)!`), and their perfect hash from `tools/exhash.py`;
* `Mathri/Tgamma/F32/P0/Gen.lean`: `mathri_tgammaf_p0`.

The coefficients: `P(t) = 2 + t·Q(t)`, `Q` the interpolant of `(Γ(3 + t) - 2)/t` at the 16 Chebyshev
nodes, rounded to binary64 (relative error `2^-59.4`). Every check is first mirrored here in rational
arithmetic.

    .venv/bin/python tools/gen_tgammaf.py        # everything
    .venv/bin/python tools/gen_tgammaf.py gen    # only the two `Gen` modules
"""
import math
import os
import re
import struct
import subprocess
import sys
import tempfile

import mpmath as mp
from gmpy2 import mpq as Q

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from leanmod import as_module  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
mp.mp.prec = 200

DEG = 16
E = Q(1, 2 ** 57)
ME, MEK = 32, 8         # pieces of P - glit, pieces a module
ML = 8                  # pieces of glit - L0
LO, L0 = Q(13, 10), Q(7, 3)
G3ARGS = '24 70 80 28 18'
LG3ARGS = '24 70 80'


def wordf(v):
    return struct.unpack('<Q', struct.pack('<d', float(v)))[0]


def fit():
    """`Γ(3 + t) = 2 + t·Q(t)`, `Q` of degree 15 interpolating `(Γ(3 + t) - 2)/t` at the 16
    Chebyshev nodes of `[-1/2, 1/2]`, rounded to binary64."""
    n = DEG
    nodes = [mp.cos(mp.pi * (2 * k + 1) / (2 * n)) / 2 for k in range(n)]
    A = mp.matrix([[t ** j for j in range(n)] for t in nodes])
    q = mp.lu_solve(A, mp.matrix([(mp.gamma(3 + t) - 2) / t for t in nodes]))
    return [2.0] + [float(q[j]) for j in range(n)]


# list polynomials, lowest degree first, as Mathri.Real.ListPoly
def padd(p, q):
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)]


def psmul(a, p):
    return [a * c for c in p]


def pmul(p, q):
    if not p:
        return []
    return padd(psmul(p[0], q), [Q(0)] + pmul(p[1:], q))


def pshift(p, t):
    if not p:
        return []
    return padd([p[0]], pmul([t, Q(1)], pshift(p[1:], t)))


def pabs(p, r):
    s = Q(0)
    for c in reversed(p):
        s = abs(c) + r * s
    return s


def pieceB(p, a, w, i):
    return pabs(pshift(p, a + i * w + w / 2), w / 2)


def hornerB(r, cs):
    if len(cs) == 1:
        return abs(cs[0])
    return abs(cs[0]) + r * hornerB(r, cs[1:])


def hornerE(r, cs):
    if len(cs) == 1:
        return Q(0)
    e, B = hornerE(r, cs[1:]), hornerB(r, cs[1:])
    hU, hH = Q(1, 2 ** 52), Q(1, 2 ** 1074)
    p = r * e + hU * (r * (B + e)) + hH
    return p + hU * (abs(cs[0]) + r * B + p) + hH


def showq(q):
    return f'({q.numerator} : ℚ) / {q.denominator}'


def glit():
    """The literal of `g3 24 70 80 28 18`, printed by Lean."""
    src = f'''import Mathri.Tgamma.F32.Poly
open Mathri.Real Mathri.Tgamma
def G := g3 {G3ARGS}
def showQ (q : ℚ) : String := s!"(({{q.num}} : ℤ), {{q.den}})"
#eval IO.println ("[" ++ ", ".intercalate (G.p.map showQ) ++ "]\\n" ++ showQ G.e)
'''
    with tempfile.TemporaryDirectory() as d:
        f = os.path.join(d, 'Glit.lean')
        open(f, 'w').write(src)
        out = subprocess.run([os.path.join(ROOT, 'tools/leanw.py'), 'lake', 'env', 'lean', f],
                             cwd=ROOT, check=True, capture_output=True, text=True).stdout
    nums = re.findall(r'\(\((-?\d+) : ℤ\), (\d+)\)', out)
    qs = [Q(int(a), int(b)) for a, b in nums]
    return qs[:-1], qs[-1]


def checks(cs, gp, ge):
    assert cs[0] == 2
    dP = padd(cs, psmul(Q(-1), gp))
    for i in range(ME):
        b = pieceB(dP, Q(-1, 2), Q(1, ME), i)
        assert b <= E - ge, ('E piece', i, float(b))
    dL = padd(gp, [-L0])
    for i in range(ML):
        b = pieceB(dL, Q(-1, 2), Q(1, ML), i)
        assert b <= L0 - LO - ge, ('L piece', i, float(b))
    he, hb = hornerE(Q(1, 2), cs), hornerB(Q(1, 2), cs)
    assert he + E <= Q(141, 10) / 2 ** 53, float(he * 2 ** 53)
    assert hb + E <= 4
    assert all(abs(c) <= 8 for c in cs)
    assert ge <= Q(1, 2 ** 60)
    cA = Q(1113578053001903, 1125899906842624)
    cG = Q(5199096506725913, 9007199254740992)
    q = padd(gp, psmul(Q(-1), pmul([Q(1), -cG, cA], [Q(2), Q(3), Q(1)])))
    assert q[0] == 0
    assert pabs(q[1:], Q(1, 2 ** 18)) <= Q(1, 2 ** 35)
    def pvq(p, x):
        r = Q(0)
        for c in reversed(p):
            r = c + x * r
        return r
    def prod32(t):
        r = Q(1)
        for j in range(32):
            r *= 3 + t + j
        return r
    slo, shi = Q(657, 16384), Q(10511, 262144)
    assert 2 ** 128 <= (pvq(cs, slo) - E) * prod32(slo)
    assert (pvq(cs, shi) + E) * prod32(shi) <= 2 ** 128 - 2 ** 105
    print(f'horner {float(he * 2 ** 53):.3f}u, E pieces ok, L pieces ok, ends ok', file=sys.stderr)


HDR = 'Generated by `tools/gen_tgammaf.py`; do not edit.'


def write(path, txt):
    open(os.path.join(ROOT, path), 'w').write(as_module(txt))


def main():
    P = fit()
    cs = [Q(c) for c in P]
    gp, ge = glit()
    checks(cs, gp, ge)
    ws = ', '.join(f'0x{wordf(c):016x}' for c in P)
    write('Mathri/Tgamma/F32/Data.lean', f'''/-
{HDR}

The data of the binary32 `tgamma` kernel: the coefficients of `P(t) ≈ Γ(3 + t)` on `|t| ≤ 1/2`
(words and values), the bound `E` of `|P - Γ(3 + t)|`, and the literal Taylor model `glit` of
`Γ(3 + h)` on `|h| ≤ 1/2` (`Mathri.Tgamma.g3 {G3ARGS}`, `Mathri.Tgamma.F32.Cert.G`).
-/
module

public import Mathri.Tgamma.F32.Fn
public import Mathri.Real.TaylorModel

@[expose] public section

namespace Mathri.Tgamma.F32.Data

/-- The words of `P`, degree 0 first. -/
def words : Mathri.Tgamma.TgWords := {{ P := [{ws}] }}

/-- The values of `P`'s words. -/
def P : List ℚ := [{', '.join(showq(c) for c in cs)}]

/-- The bound of `|P(t) - Γ(3 + t)|`. -/
def E : ℚ := 1 / 2 ^ 57

/-- The Taylor model of `Γ(3 + h)` on `|h| ≤ 1/2`. -/
def glit : Mathri.Real.TMod := ⟨[{', '.join(showq(c) for c in gp)}],
  {showq(ge)}⟩

end Mathri.Tgamma.F32.Data
''')
    write('Mathri/Tgamma/F32/Cert/G.lean', f'''/-
{HDR}

The literal Taylor model of `Γ(3 + h)` is the computed one.
-/
module

public import Mathri.Tgamma.F32.Data
public import Mathri.Tgamma.F32.Poly

@[expose] public section

namespace Mathri.Tgamma.F32.Cert.G

open Mathri.Tgamma Mathri.Tgamma.F32.Data

set_option maxRecDepth 100000 in
theorem eq : g3 {G3ARGS} = glit := by decide +kernel

set_option maxRecDepth 100000 in
/-- The logarithm's model stays below `1` on `|h| ≤ 1/2` (the exponential's range). -/
theorem lgU : Mathri.Real.pabs (lg3 {LG3ARGS}).p (1 / 2) + (lg3 {LG3ARGS}).e ≤ 1 := by decide +kernel

/-- `glit` is a Taylor model of `Γ(3 + h)` on `|h| ≤ 1/2`. -/
theorem tm : GammaTM glit := eq ▸ tm_g3 {G3ARGS} (by norm_num) lgU

end Mathri.Tgamma.F32.Cert.G
''')
    nk = ME // MEK
    for k in range(nk):
        write(f'Mathri/Tgamma/F32/Cert/E{k}.lean', f'''/-
{HDR}

`|P - glit| ≤ E - glit.e` on the pieces {k * MEK} … {k * MEK + MEK - 1} of {ME} of `[-1/2, 1/2]`.
-/
module

public import Mathri.Tgamma.F32.Data
public import Mathri.Tgamma.F32.Poly

@[expose] public section

namespace Mathri.Tgamma.F32.Cert.E{k}

open Mathri.Tgamma Mathri.Tgamma.F32.Data

set_option maxRecDepth 100000 in
theorem ok : ((List.range' {k * MEK} {MEK}).all fun i =>
    decide (pieceB (dP P glit) (-1 / 2) (1 / {ME}) i ≤ E - glit.e)) = true := by
  decide +kernel

end Mathri.Tgamma.F32.Cert.E{k}
''')
    write('Mathri/Tgamma/F32/Cert/L.lean', f'''/-
{HDR}

`|glit - L0| ≤ L0 - 13/10 - glit.e` on {ML} pieces of `[-1/2, 1/2]`, `L0 = 7/3`: `Γ(3 + h) ≥ 13/10`.
-/
module

public import Mathri.Tgamma.F32.Data
public import Mathri.Tgamma.F32.Poly

@[expose] public section

namespace Mathri.Tgamma.F32.Cert.L

open Mathri.Tgamma Mathri.Tgamma.F32.Data

set_option maxRecDepth 100000 in
theorem ok : ((List.range {ML}).all fun i =>
    decide (pieceB (dL glit (7 / 3)) (-1 / 2) (1 / {ML}) i ≤ 7 / 3 - 13 / 10 - glit.e)) = true := by
  decide +kernel

end Mathri.Tgamma.F32.Cert.L
''')
    eimports = '\n'.join(f'public import Mathri.Tgamma.F32.Cert.E{k}' for k in range(nk))
    eranges = ' ++\n      '.join(f'List.range\' {k * MEK} {MEK}' for k in range(nk))
    eoks = ', '.join(f'E{k}.ok' for k in range(nk))
    write('Mathri/Tgamma/F32/Cert.lean', f'''/-
{HDR}

The checks of the binary32 `tgamma` kernel's data: `P` within `E` of `Γ(3 + t)` and
`Γ(3 + t) ≥ 13/10` on `|t| ≤ 1/2`, Horner's error (`Mathri.Tgamma.PolyOK`), and the tiny path's
expansion (`Mathri.Tgamma.TinyOK`), the ends of the top binade (`Mathri.Tgamma.EndsOK`).
-/
module

public import Mathri.Tgamma.F32.Kernel
public import Mathri.Tgamma.F32.Tiny
public import Mathri.Tgamma.F32.Bound
public import Mathri.Tgamma.F32.Cert.G
{eimports}
public import Mathri.Tgamma.F32.Cert.L

@[expose] public section

namespace Mathri.Tgamma.F32.Cert

open Mathri.Tgamma Mathri.Tgamma.F32.Data

theorem pieces_E : ((List.range {ME}).all fun i =>
    decide (pieceB (dP P glit) (-1 / 2) (1 / {ME}) i ≤ E - glit.e)) = true := by
  have e : List.range {ME} =
      {eranges} := by decide
  rw [e]
  simp only [List.all_append, {eoks}, Bool.and_self]

private theorem of_all {{p : ℕ → Prop}} [DecidablePred p] {{m : ℕ}}
    (h : ((List.range m).all fun i => decide (p i)) = true) : ∀ i < m, p i := fun i hi => by
  have := List.all_eq_true.1 h i (List.mem_range.2 hi)
  simpa using this

/-- `decodes` on two lists, by structural recursion (the kernel reduces it). -/
private def decAll : List ℕ → List ℚ → Bool
  | [], [] => true
  | w :: ws, c :: cs => Mathri.F64.decodes w c && decAll ws cs
  | _, _ => false

private theorem forall₂_of_decAll : ∀ {{ws : List ℕ}} {{cs : List ℚ}}, decAll ws cs = true →
    List.Forall₂ (fun w c => Mathri.F64.decodes w c = true) ws cs
  | [], [], _ => .nil
  | _ :: _, _ :: _, h => by
    simp only [decAll, Bool.and_eq_true] at h
    exact .cons h.1 (forall₂_of_decAll h.2)
  | [], _ :: _, h => by simp [decAll] at h
  | _ :: _, [], h => by simp [decAll] at h

set_option maxRecDepth 100000 in
theorem dec : List.Forall₂ (fun w c => Mathri.F64.decodes w c = true) words.P P :=
  forall₂_of_decAll (by decide +kernel)

set_option maxRecDepth 100000 in
theorem small : ∀ c ∈ P, |c| ≤ 8 := by decide +kernel

set_option maxRecDepth 100000 in
theorem err : Mathri.Exp10m1.hornerE (1 / 2) P + E ≤ 141 / 10 / 2 ^ 53 := by decide +kernel

set_option maxRecDepth 100000 in
theorem bnd : Mathri.Exp10m1.hornerB (1 / 2) P + E ≤ 4 := by decide +kernel

/-- **The polynomial**. -/
theorem polyOK : PolyOK words P E where
  dec := dec
  small := small
  ne := by decide
  approx h hh := by
    have := base_spec (P := P) (E := E) (Lo := 13 / 10) (L0 := 7 / 3) (mE := {ME}) (mL := {ML}) G.tm
      (by norm_num) (by norm_num) (of_all pieces_E) (of_all L.ok) hh
    exact ⟨this.1, by have := this.2; push_cast at this; exact this⟩
  err := err
  bnd := bnd

set_option maxRecDepth 100000 in
/-- **The tiny path's expansion**. -/
theorem tinyOK : TinyOK glit where
  tm h hh := by
    have := G.tm h (by push_cast; exact hh)
    simpa only using this
  e := by decide +kernel
  q0 := by decide +kernel
  qs := by decide +kernel

set_option maxRecDepth 100000 in
/-- **The ends of the top binade**: `Γ(0x1.18522p5) ≥ 2^128`, `Γ(0x1.18521cp5) ≤ 2^128 - 2^105`. -/
theorem endsOK : EndsOK P E := ⟨by decide +kernel, by decide +kernel⟩

end Mathri.Tgamma.F32.Cert
''')


def g25(n):
    return Q(n, 2 ** 150) if n < 2 ** 24 else Q(2 ** 24 + n % 2 ** 24) * Q(2) ** (n // 2 ** 24 - 151)


def qv(q):
    return mp.mpf(int(q.numerator)) / int(q.denominator)


def f32(w):
    return struct.unpack('<f', struct.pack('<I', w))[0]


INTS = [(0x3f800000, 1), (0x40000000, 2), (0x40400000, 3), (0x40800000, 4), (0x40a00000, 5),
        (0x40c00000, 6), (0x40e00000, 7), (0x41000000, 8), (0x41100000, 9), (0x41200000, 10),
        (0x41300000, 11), (0x41400000, 12), (0x41500000, 13), (0x41600000, 14)]


def exceptions():
    tmd = open(os.path.join(ROOT, 'Mathri/Tgamma/F32/CR/TMD.lean')).read()
    body = re.search(r'-- BEGIN tgammafCellNear\n(.*?)-- END', tmd, re.S).group(1)
    near = [(int(a, 16), int(b)) for a, b in re.findall(r'\((0x[0-9a-f]+), (\d+)\)', body)]
    X = []
    for w, n in near:
        g = mp.gamma(mp.mpf(f32(w)))
        a = abs(g)
        lo, hi = g25(n), g25(n + 1)
        assert qv(lo) < a < qv(hi), (hex(w), n)
        z = float(a)
        if Q(z) <= lo:
            z = math.nextafter(float(lo), math.inf)
        if Q(z) >= hi:
            z = math.nextafter(float(hi), 0)
        assert lo < Q(z) < hi and Q(z) <= Q(16777215) * Q(2) ** 104
        X.append((w, wordf(-z if g < 0 else z)))
    for w, i in INTS:
        X.append((w, wordf(float(math.factorial(i - 1)))))
    X.sort()
    keys = [w for w, _ in X]
    assert len(set(keys)) == len(keys)
    import exhash
    mul, bits = exhash.find(keys)
    return X, mul, bits, len(near)


def gen_modules():
    X, mul, bits, nn = exceptions()
    xs = ',\n  '.join(f'(0x{w:08x}, 0x{z:016x})' for w, z in X)
    # the slots' keys and values (`Mathri.CellPoly.cpKeys`, `cpVals`), written out so that the
    # kernel builds them once; each check in its own module, so that they build in parallel
    size = 1 << bits

    def slot(w):
        return ((w * mul) % 2 ** 32) >> (32 - bits)
    kl = [X[0][0]] * size
    vl = [0] * size
    for w, z in reversed(X):  # foldr: the first pair of a slot is set last
        kl[slot(w)] = w
        vl[slot(w)] = z
    keys = ', '.join(f'0x{k:08x}#32' for k in kl)
    vals = ', '.join(f'0x{v:016x}#64' for v in vl)
    write('Mathri/Tgamma/F32/CR/Exc.lean', f'''/-
{HDR}

The exceptions of `mathri_tgammaf_cr` (`Mathri.Tgamma.F32.CR.Gen`) and their perfect hash, with the
tables by slot written out, checked in `Mathri.Tgamma.F32.CR.ExcCert.*`, one module each so that
the kernel checks them in parallel.
-/
module

public import Mathri.IR.ExHash

@[expose] public section

namespace Mathri.Tgamma.F32.CR.Exc

/-- The exceptions: the word of `x` and that of the binary64 `z` whose rounding is returned. -/
def X : List (Nat × Nat) := [
  {xs}]

/-- The perfect hash of the exceptions' words (`tools/exhash.py`). -/
def H : Mathri.IR.ExHash := ⟨0x{mul:08x}#32, {bits}⟩

/-- The keys by slot (`Mathri.CellPoly.cpKeys`), written out so that the kernel builds them once. -/
def K : List (BitVec 32) := [{keys}]

/-- The words of the `z` by slot (`Mathri.CellPoly.cpVals`). -/
def V : List (BitVec 64) := [{vals}]

end Mathri.Tgamma.F32.CR.Exc
''')
    cert_hdr = '''module

public import Mathri.F32.CellPoly
public import Mathri.Tgamma.F32.CR.Exc
{extra}
@[expose] public section

namespace Mathri.Tgamma.F32.CR.ExcCert.{name}

open Mathri.Tgamma.F32.CR.Exc Mathri.CellPoly
'''
    write('Mathri/Tgamma/F32/CR/ExcCert/Keys.lean', f'''/-
{HDR}

The keys of `Mathri.Tgamma.F32.CR.Exc` by slot.
-/
''' + cert_hdr.format(extra='', name='Keys') + '''
set_option maxRecDepth 100000 in
theorem keysOK : cpKeys H X = K := by decide +kernel

end Mathri.Tgamma.F32.CR.ExcCert.Keys
''')
    write('Mathri/Tgamma/F32/CR/ExcCert/Vals.lean', f'''/-
{HDR}

The values of `Mathri.Tgamma.F32.CR.Exc` by slot.
-/
''' + cert_hdr.format(extra='', name='Vals') + '''
set_option maxRecDepth 100000 in
theorem valsOK : cpVals H X = V := by decide +kernel

end Mathri.Tgamma.F32.CR.ExcCert.Vals
''')
    write('Mathri/Tgamma/F32/CR/ExcCert/Slots.lean', f'''/-
{HDR}

The slots of `Mathri.Tgamma.F32.CR.Exc`: every key sits in its slot, and every slot's key hashes
elsewhere or is listed with the slot's value.
-/
''' + cert_hdr.format(extra='import Mathri.F32.HashCheck\n', name='Slots') + '''
set_option maxRecDepth 100000 in
/-- Every key sits in its slot. -/
theorem hashKeys : X.all (fun p => decide (K.getD (H.slot (BitVec.ofNat 32 p.1)).toNat 0 =
    BitVec.ofNat 32 p.1)) = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- Every slot, in one walk over the tables (`Mathri.allIdx`): looking each slot up from the head
of `K` and `V` is quadratic in the kernel. -/
private theorem hashWalk : Mathri.allIdx (fun i k v => decide ((H.slot k).toNat ≠ i ∨
    (cpLook X k).map (BitVec.ofNat 64) = some v)) 0 K V = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem Klen : K.length = H.size := by decide +kernel

set_option maxRecDepth 100000 in
theorem hashSlots : (List.range H.size).all (fun i =>
    decide ((H.slot (K.getD i 0)).toNat ≠ i ∨
      (cpLook X (K.getD i 0)).map (BitVec.ofNat 64) = some (V.getD i 0))) = true :=
  Mathri.range_all_of_allIdx (a := 0) (b := 0) (f := fun i k v => decide ((H.slot k).toNat ≠ i ∨
    (cpLook X k).map (BitVec.ofNat 64) = some v)) Klen hashWalk

end Mathri.Tgamma.F32.CR.ExcCert.Slots
''')
    write('Mathri/Tgamma/F32/CR/Gen.lean', f'''/-
{HDR}

`mathri_tgammaf_cr` (docs/tgamma.md): the binary32 `Γ`, correctly rounded in every rounding mode
under `Mathri.TMD.tgammaf_cell` (`Mathri.Tgamma.F32.CR.Spec`), with the words of
`Mathri.Tgamma.F32.Data` (checked in `Mathri.Tgamma.F32.Cert`). {len(X)} exceptions
(`Mathri.Tgamma.F32.CR.Exc`, checked in `….ExcCert.*`): the {nn} inputs listed by the axiom, each
with a binary64 inside its cell, and the integers `1 … 14`, exactly `(n - 1)!`. The program has no
FMA: it serves both ladders.
-/
module

public import Mathri.Tgamma.F32.Cert
public import Mathri.Tgamma.F32.CR.Spec
public import Mathri.Tgamma.F32.CR.Exc
public import Mathri.Tgamma.Promise
import Mathri.Tgamma.F32.CR.ExcCert.Keys
import Mathri.Tgamma.F32.CR.ExcCert.Vals
import Mathri.Tgamma.F32.CR.ExcCert.Slots

@[expose] public section

namespace Mathri.Tgamma.F32.CR.Gen

open Mathri.Tgamma Mathri.Tgamma.F32.Data Mathri.Tgamma.F32.CR.Exc Mathri.F64 Mathri.CellPoly
open Mathri.Tgamma.F32.CR.ExcCert
open FloatLib.Floats

set_option maxRecDepth 100000 in
/-- The check of the tables. -/
theorem hashOK : cpHashOK H X = true := by
  unfold cpHashOK
  rw [Keys.keysOK, Vals.valsOK]
  simp only [Bool.and_eq_true, Slots.hashKeys, Slots.hashSlots, and_true]
  decide +kernel

set_option maxRecDepth 100000 in
theorem cover : tgCover Mathri.TMD.tgammafCellNear X = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem excOK : tgExcOK X Mathri.TMD.tgammafCellNear = true := by decide +kernel

theorem ok : TgCROK words P E glit X Mathri.TMD.tgammafCellNear :=
  ⟨F32.Cert.polyOK, F32.Cert.tinyOK, F32.Cert.endsOK, cover, excOK⟩

/-- `mathri_tgammaf_cr`, with or without FMA. -/
def fn : Mathri.IR.Fn1 := tgCRFn words X H "mathri_tgammaf_cr"

/-- **`mathri_tgammaf_cr` is correctly rounded in every rounding mode**, under
`Mathri.TMD.tgammaf_cell`. -/
theorem spec (m : Mathri.IR.Mode) : TgammaSpec32RM m (fn.runM m) :=
  tgCRFn_spec ok Mathri.TMD.tgammaf_cell hashOK _ m

/-- `mathri_tgammaf_cr` in round-to-nearest, as the family promises (`Mathri.Tgamma.tgammaf`). -/
def cr : CertifiedTgammafCR where
  fn := fn
  theorem_ := "Mathri.Tgamma.F32.CR.Gen.cr"
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸ spec .nearest

end Mathri.Tgamma.F32.CR.Gen
''')
    print('cr:', len(X), 'exceptions, hash', hex(mul), bits, file=sys.stderr)
    write('Mathri/Tgamma/F32/P0/Gen.lean', f'''/-
{HDR}

`mathri_tgammaf_p0`: within an ulp in every rounding mode with no axiom
(`Mathri.Tgamma.F32.P0.Spec`), with the words of `Mathri.Tgamma.F32.Data` (checked in
`Mathri.Tgamma.F32.Cert`). The program has no FMA: it serves both ladders.
-/
module

public import Mathri.Tgamma.F32.Cert
public import Mathri.Tgamma.F32.P0.Spec
public import Mathri.Tgamma.Promise

@[expose] public section

namespace Mathri.Tgamma.F32.P0.Gen

open Mathri.Tgamma Mathri.Tgamma.F32.Data FloatLib.Floats

theorem ok : TgP0OK words P E glit := ⟨F32.Cert.polyOK, F32.Cert.tinyOK, F32.Cert.endsOK⟩

/-- `mathri_tgammaf_p0`, with or without FMA. -/
def fn : Mathri.IR.Fn1 := tgP0Fn words "mathri_tgammaf_p0"

/-- Within an ulp in every rounding mode. -/
theorem any (m : Mathri.IR.Mode) : TgammaSpec32 (fn.runM m) 0 := tgP0Fn_spec ok _ m

/-- The function within an ulp, in round to nearest. -/
def certified : CertifiedTgammaf where
  fn := fn
  p := 0
  theorem_ := "Mathri.Tgamma.F32.P0.Gen.certified"
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸ any .nearest

end Mathri.Tgamma.F32.P0.Gen
''')


if __name__ == '__main__':
    if sys.argv[1:] == ['gen']:
        gen_modules()
    else:
        main()
        gen_modules()
