#!/usr/bin/env python3
"""Write the modules of the binary32 tiers `asinf_p6`, `acosf_p6`, `atanf_p4` and `atanf_p13`
(`Mathri.Atan.F32.P6`, `P4`, `P13`): the branches of `asinf_p1`, `acosf_p1` and `atanf_p1`
(`Mathri.Atan.F32.P1`, `tools/gen/atrig/synth_atanf_p1.py`) with polynomials of lower degree and a bound
`2^N` (`Mathri.Atan.Pn.Tier`).

Per tier: `Data` (the coefficients, the tier and the polynomials whose nonnegativity bounds the
distance of the tier's polynomial to that of `p1`), `Cert` (the kernel's checks of those on boxes),
`Approx` (the polynomial against the function: `p1`'s error plus the distance), `Pcs…` (pieces of
the branches, checked by the kernel, as `synth_atanf_p1.py` finds them with a copy of the checker),
`Fn` (the programs, their models and the kernels on each branch) and `Inst` (the certified
functions).

The polynomials, fitted with relative weight (`arcsin z ≈ z + z³·A(z²)` on `[0, 1/2]`,
`arctan q ≈ q + q³·B(q²)` on `[0, 1]`) and rounded to binary32 one coefficient at a time:
* `P6`: `A` of degree 2 (Horner), within `2^-19.1` of `p1`'s `asA`;
* `P4`: `B` of degree 5 (Estrin), within `2^-20.4` of `p1`'s `atA`;
* `P13`: `B` of degree 2 (Horner), within `2^-11.8` of `atA`.

    tools/gen/atrig/synth_atanf_pn.py [P6 P4 P13]   # writes Mathri/Atan/F32/P{6,4,13}/*.lean
"""
import math
import os
import sys
from fractions import Fraction as F

import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
from leanmod import as_module
from synth_asin64 import zadd, zboxes, qlit
import synth_atanf_p1 as S

ROOT = os.path.abspath(os.path.join(__file__, '../../../..'))
hx = S.hx

# The polynomials of `p1` (`Mathri.Atan.F32.P1.Data.asA`, `atA`), as lists in `v` from degree 0.
AS_A = [F(1)] + S.A_
AT_A = [F(1)] + S.expand_t(S.B_, S.S0)

TIERS = {
    'P6': dict(fam='asin', N=6, cs='0x1.559cd8p-3 0x1.266818p-4 0x1.06db04p-4', shape='horner',
               margin=F(1, 64)),
    'P4': dict(fam='atan', N=4, cs='-0x1.554990p-2 0x1.979c4ep-3 -0x1.15dd1ep-3 0x1.5d672ep-4 '
               '-0x1.3916cep-5 0x1.0e53a6p-7', shape='estrin', margin=F(1, 8)),
    'P13': dict(fam='atan', N=13, cs='-0x1.4fca18p-2 0x1.483c82p-3 -0x1.828768p-5', shape='horner',
                margin=F(1, 4)),
    # the programs without FMA: `p1`'s polynomial and `P6`'s, with a product and a sum per FMA
    'P1.NoFma': dict(fam='asin', N=1, cs=None, shape='estrin', margin=F(1, 8), nofma=True),
    'P6.NoFma': dict(fam='asin', N=6, cs='0x1.559cd8p-3 0x1.266818p-4 0x1.06db04p-4', shape='horner',
                     margin=F(1, 64), nofma=True),
}
PM = F(1, 5)
ASIN_KINDS = [('PcsA', ['asinLo', 'acosLoPos', 'acosLoNeg']),
              ('PcsB', ['asinHi', 'acosHiPos', 'acosHiNeg'])]
ATAN_KINDS = [('Pcs', ['atanLo', 'atanHi'])]

# ---------------------------------------------------------------- the checker


def fma_node(T):
    """`a·b + c` in the checker: an FMA, or a product and a sum."""
    return (lambda a, b, c: ('a', S.M_(a, b), c)) if T.get('nofma') else S.F_


def horner(T, w, cs):
    r = S.K(cs[-1])
    for c in reversed(cs[:-1]):
        r = fma_node(T)(w, r, S.K(c))
    return r


def estrin(T, t, B):
    f = fma_node(T)
    t2 = S.M_(t, t)
    t4 = S.M_(t2, t2)
    return f(t4, f(t, S.K(B[5]), S.K(B[4])),
             f(t2, f(t, S.K(B[3]), S.K(B[2])), f(t, S.K(B[1]), S.K(B[0]))))


CT, DT = S.cT, S.dT


def coeffs(T):
    return S.A_ if T['cs'] is None else [hx(x) for x in T['cs'].split()]


def setup(T):
    """Point the checker of `synth_atanf_p1.py` at the tier (`Mathri.Atan.Pn.Tier.kindOK`)."""
    cs = coeffs(T)
    shape = estrin if T['shape'] == 'estrin' else horner
    poly = lambda w, cs: shape(T, w, cs)
    N = T['N']
    S.cT, S.dT = CT, DT
    if T.get('nofma'):
        S.cT = ('a', S.M_(S.V(2), S.V(0)), S.V(3))
        S.dT = lambda w, P: ('a', S.M_(S.M_(S.V(0), S.M_(S.V(2), w)), P), S.V(4))
    if T['fam'] == 'asin':
        S.EA = F(1, 2 ** 27) + T['E1']
        S.PM = PM
        S.dLo = S.dT(S.wLo, poly(S.wLo, cs))
        S.dHi = S.dT(S.V(1), poly(S.V(1), cs))
    else:
        S.ET = F(1, 2 ** 28) + T['E1']
        S.dAt = S.dT(S.wLo, poly(S.wLo, cs))

    def finOK(C, D, A):  # `Mathri.Atan.Pn.finOKN`
        Flo = C.lo + D.lo - A
        Fhi = C.hi + D.hi + A
        E = C.e + D.e + A
        e = S.lowE(4, max(S.lg(Flo) - 2, -100), Flo)
        zM = max(abs(C.lo + D.lo - (C.e + D.e)), abs(C.hi + D.hi + (C.e + D.e)))
        return (N <= 24 and S.p2(e) <= Flo and zM <= 4 and
                (E + S.rb(zM) <= S.p2(e - 23 + N) or (Fhi <= S.p2(e + 1) and E <= S.p2(e - 24 + N))))
    S.finOK = finOK
    return cs

# ---------------------------------------------------------------- the distance to `p1`


def pev(p, x):
    r = F(0)
    for c in reversed(p):
        r = c + x * r
    return r


def dist_polys(T, ref, mine, V):
    """`E1`, a little above the distance of `ref` and `mine` on `[0, V]`, and `2^RS·(E1 ∓ (ref -
    mine))` as integers with the boxes that check them."""
    n = max(len(ref), len(mine))
    f = [(ref[i] if i < len(ref) else 0) - (mine[i] if i < len(mine) else 0) for i in range(n)]
    worst = max(abs(pev(f, V * F(i, 4096))) for i in range(4097))
    E1 = F(math.ceil(worst * (1 + T['margin']) * 2 ** 40), 2 ** 40)
    T['E1'] = E1
    print(f'  distance {float(worst):.4g} < E1 = {float(E1):.4g}')
    pa = [E1 - f[0]] + [-x for x in f[1:]]
    pb = [E1 + f[0]] + f[1:]
    RS = max(x.denominator.bit_length() - 1 for x in pa + pb)
    za = [int(x * 2 ** RS) for x in pa]
    zb = [int(x * 2 ** RS) for x in pb]
    assert all(F(a, 2 ** RS) == x for a, x in zip(za, pa))
    assert all(F(b, 2 ** RS) == x for b, x in zip(zb, pb))
    tl = {F(1, 4): -2, F(1): 0}[V]
    for m in range(1, 30):
        if m - 1 + tl < 0:
            continue
        nb = 2 ** (m - 1 + tl)
        if zboxes(za, m, nb) and zboxes(zb, m, nb):
            return RS, za, zb, m, nb
    raise AssertionError('no boxes')

# ---------------------------------------------------------------- Lean text


def w32(q):
    return S.w32(q)


def ql(q):
    return f'({qlit(F(q))} : ℚ)'


def header(out, what):
    out.append('/-')
    out.append('Generated by `tools/gen/atrig/synth_atanf_pn.py`.')
    out.append('Do not edit: rerun the script.')
    out.append('')
    out.extend(what)
    out.append('-/')


def write(tier, mod, out):
    d = os.path.join(ROOT, 'Mathri', 'Atan', 'F32', *tier.split('.'))
    os.makedirs(d, exist_ok=True)
    path = os.path.join(d, mod + '.lean')
    with open(path, 'w', encoding='utf-8', newline='\n') as f:
        f.write(as_module(('\n'.join(out) + '\n').replace('\n\n\n', '\n\n'), lean=True))
    print('wrote', path)


def ae_fma(T, a, b, c):
    return f'.add (.mul {a} {b}) {c}' if T.get('nofma') else f'.fma {a} {b} {c}'


def lean_poly_nofma(T, x, n):
    c = [f'd32 w{i}' for i in range(n)]
    f = lambda a, b, d: f'({a} * {b} + {d})'
    if T['shape'] == 'estrin':
        x2 = f'({x} * {x})'
        x4 = f'({x2} * {x2})'
        return f(x4, f(x, f'd32 w5', f'd32 w4'),
                 f(x2, f(x, 'd32 w3', 'd32 w2'), f(x, 'd32 w1', 'd32 w0')))[1:-1]
    r = f'({c[-1]})'
    for i in reversed(range(n - 1)):
        r = f(x, r, f'd32 w{i}')
    return r[1:-1]


def ae_poly(T, x, n):
    """The polynomial as a program of the checker on `x` (`Mathri.Atan.P1.AE`)."""
    def f(a, b, c):
        return f'.add (.mul {a} {b}) {c}' if T.get('nofma') else f'.fma {a} {b} {c}'
    k = [f'k{i}' for i in range(n)]
    if T['shape'] == 'estrin':
        xx = f'(.mul {x} {x})'
        return f(f'(.mul {xx} {xx})', f'({f(x, k[5], k[4])})',
                 f'({f(xx, f"({f(x, k[3], k[2])})", f"({f(x, k[1], k[0])})")})')
    r = k[-1]
    for c in reversed(k[:-1]):
        r = f'({f(x, r, c)})'
    return r[1:-1]


def lean_poly(T, x, n, x2=None, x4=None):
    """The polynomial in Lean's binary32 on `x` (the models)."""
    def f(a, b, c):
        return f'{a} * {b} + {c}' if T.get('nofma') else f'ExecFloat.Binary.fma {a} {b} {c}'
    c = [f'(d32 w{i})' for i in range(n)]
    if T['shape'] == 'estrin':
        x2, x4 = x2 or f'({x}2)', x4 or f'({x}4)'
        return f(x4, f'({f(x, c[5], c[4])})',
                 f'({f(x2, f"({f(x, c[3], c[2])})", f"({f(x, c[1], c[0])})")})')
    r = c[-1]
    for i in reversed(range(n - 1)):
        r = f'({f(x, r, c[i])})'
    return r[1:-1]


def ir_poly(T, x, n, x2=None, x4=None):
    """The polynomial in MathriIR on the variable `x` (and its square and fourth power)."""
    def f(a, b, c):
        return f'.add (.mul ({a}) {b}) {c}' if T.get('nofma') else f'.fma ({a}) {b} {c}'
    c = [f'(.f32 w{i})' for i in range(n)]
    if T['shape'] == 'estrin':
        return f(x4, f'({f(x, c[5], c[4])})',
                 f'({f(x2, f"({f(x, c[3], c[2])})", f"({f(x, c[1], c[0])})")})')
    r = c[-1]
    for i in reversed(range(n - 1)):
        r = f'({f(x, r, c[i])})'
    return r[1:-1]


def gen_data(tier, T, cs, cert):
    fam = T['fam']
    n = len(cs)
    RS, za, zb, m, nb = cert
    out = []
    w = out.append
    header(out, [
        f'The constants of the binary32 `{"asinf_p6` and `acosf_p6" if fam == "asin" else "atanf_p" + str(T["N"])}`',
        f'(`Mathri.Atan.F32.{tier}.Fn`): the coefficients of the polynomial `P` of',
        f'`{"arcsin z ≈ z + z³·P(z²)" if fam == "asin" else "arctan q ≈ q + q³·P(q²)"}` as words and constants of the checker, the tier',
        '(`Mathri.Atan.Pn.Tier`), and the polynomials `2^RS·(E1 ∓ (R - (1 + v·P)))`, `R` the',
        f'polynomial of `p1` (`Mathri.Atan.F32.P1.Data.{"asA" if fam == "asin" else "atA"}`), whose nonnegativity the kernel checks in',
        f'`Mathri.Atan.F32.{tier}.Cert`.',
    ])
    w('import Mathri.Atan.F32.Pn.Tier')
    w('import Mathri.Atan.F32.P1.Data')
    w('')
    w(f'namespace Mathri.Atan.F32.{tier}.Data')
    w('')
    w('open Mathri.Atan Mathri.Atan.P1 Mathri.Atan.Pn')
    w('open Mathri.Sinh (hb)')
    w('')
    for i, a in enumerate(cs):
        w(f'/-- `{float(a).hex()}`. -/')
        w(f'def w{i} : Nat := 0x{w32(a):08x}')
        w(f'def q{i} : ℚ := {qlit(a)}')
        w(f'def g{i} : ℤ := {S.gexp(a)}')
        w(f'def k{i} : AE := .cst w{i} q{i} g{i}')
    w('')
    w('/-- `P`, as the program of the checker. -/')
    w(f'def poly (x : AE) : AE := {ae_poly(T, "x", n)}')
    w('')
    w('def qs : List ℚ := [' + ', '.join(f'q{i}' for i in range(n)) + ']')
    w('')
    w('theorem poly_ev (ρ : ℕ → ℝ) (x : AE) : (poly x).evR ρ = hb qs (x.evR ρ) := by')
    w('  simp only [poly, qs, AE.evR, hb, ' + ', '.join(f'k{i}' for i in range(n)) + ']')
    w('  ring')
    w('')
    w(f'/-- The distance to `p1`\'s polynomial: `{float(T["E1"]):.6g}`. -/')
    w(f'def E1 : ℚ := {qlit(T["E1"])}')
    w('')
    w('/-- The tier. -/')
    w('def T : Tier where')
    if fam == 'asin':
        w('  pA := poly')
        w('  qA := qs')
        w('  pA_ev := poly_ev')
        w('  pT := fun _ => .cst 0 0 0')
        w('  qT := []')
        w('  pT_ev := fun _ _ => by simp [AE.evR, hb]')
        w(f'  eA := 1 / 2 ^ 27 + E1')
        w('  eT := 0')
        w(f'  pM := {qlit(PM)}')
    else:
        w('  pA := fun _ => .cst 0 0 0')
        w('  qA := []')
        w('  pA_ev := fun _ _ => by simp [AE.evR, hb]')
        w('  pT := poly')
        w('  qT := qs')
        w('  pT_ev := poly_ev')
        w('  eA := 0')
        w(f'  eT := 1 / 2 ^ 28 + E1')
        w('  pM := 0')
    w(f'  N := {T["N"]}')
    if T.get('nofma'):
        w('  cN := .add (.mul (.var 2) (.var 0)) (.var 3)')
        w('  cN_ev := fun _ => rfl')
        w('  dN := fun w P => .add (.mul (.mul (.var 0) (.mul (.var 2) w)) P) (.var 4)')
        w('  dN_ev := fun _ _ _ => rfl')
    w('')
    w(f'/-- `2^{RS}·(E1 - (R - (1 + v·P)))` and `2^{RS}·(E1 + (R - (1 + v·P)))`. -/')
    w('def dA : List ℤ := [' + ', '.join(str(z) for z in za) + ']')
    w('def dB : List ℤ := [' + ', '.join(str(z) for z in zb) + ']')
    w('')
    w(f'end Mathri.Atan.F32.{tier}.Data')
    write(tier, 'Data', out)

    out = []
    w = out.append
    header(out, [f'The kernel checks of the polynomials of `Mathri.Atan.F32.{tier}.Data` on boxes',
                 f'(`Mathri.Atan.zboxes`) of `[0, {"1/4" if fam == "asin" else "1"}]`.'])
    w(f'import Mathri.Atan.F32.{tier}.Data')
    w('import Mathri.Atan.F64.P0.SqPos')
    w('')
    w(f'namespace Mathri.Atan.F32.{tier}.Cert')
    w('')
    w(f'open Mathri.Atan Mathri.Atan.F32.{tier}.Data')
    w('')
    w(f'theorem dA_ok : zboxes (zscale {m} dA) {nb} = true := by decide +kernel')
    w(f'theorem dB_ok : zboxes (zscale {m} dB) {nb} = true := by decide +kernel')
    w('')
    w(f'end Mathri.Atan.F32.{tier}.Cert')
    write(tier, 'Cert', out)

    # Approx (not generated data, but its numbers are the tier's)
    V = '1 / 4' if fam == 'asin' else '1'
    ref = 'asA' if fam == 'asin' else 'atA'
    out = []
    w = out.append
    header(out, [f'The polynomial of `Mathri.Atan.F32.{tier}.Data` against the function: within `E1` of',
                 f'`p1`\'s (`Mathri.Atan.F32.P1.Data.{ref}`) on `[0, {V}]`, from the boxes of `Cert`',
                 f'(`dist`), so within `{"2^-27" if fam == "asin" else "2^-28"} + E1` relatively (`approx`).'])
    w(f'import Mathri.Atan.F32.{tier}.Cert')
    w('import Mathri.Atan.F32.Pn.Spec')
    w('')
    w(f'namespace Mathri.Atan.F32.{tier}.Approx')
    w('')
    w(f'open Mathri.Atan Mathri.Atan.Pn Mathri.Atan.F32.{tier}.Data Mathri.Atan.F32.{tier}.Cert')
    w('open Mathri.Atan.F32.P1.Data (asA atA)')
    w('open Mathri.Sinh (hb hbAbs hb_abs_le)')
    w('')
    w(f'theorem dist {{v : ℝ}} (h0 : 0 ≤ v) (h1 : v ≤ {V}) :')
    w(f'    |hb {ref} v - hb (1 :: qs) v| ≤ (E1 : ℝ) := by')
    w(f'  refine abs_le_of_zboxes (f := fun v => hb {ref} v - hb (1 :: qs) v) (s := 2 ^ {RS})')
    w(f'    (by positivity) (by norm_num) dA_ok dB_ok ?_ ?_ h0')
    w('    (h1.trans (by norm_num))')
    for dd in ('dA', 'dB'):
        w(f'  · intro v; simp only [{dd}, zev, hb, {ref}, qs, E1, ' +
          ', '.join(f'q{i}' for i in range(n)) + ']; push_cast; ring')
    w('')
    if fam == 'asin':
        w('theorem approx : AsApprox T := by')
        w('  refine ⟨fun z h0 h1 => as_approx_ref (fun v a b => dist a b) h0 h1, fun v h0 h1 => ?_⟩')
        w('  refine (hb_abs_le qs (b := 1 / 4) h0 (by norm_num; exact h1)).trans ?_')
        w('  have : hbAbs qs (1 / 4) ≤ 1 / 5 := by')
        w('    simp only [hbAbs, qs, ' + ', '.join(f'q{i}' for i in range(n)) + ']; norm_num')
        w('  show ((hbAbs qs (1 / 4) : ℚ) : ℝ) ≤ ((1 / 5 : ℚ) : ℝ)')
        w('  exact_mod_cast this')
    else:
        w('theorem approx : AtApprox T :=')
        w('  fun _ h0 h1 => at_approx_ref (fun _ a b => dist a b) h0 h1')
    w('')
    w(f'end Mathri.Atan.F32.{tier}.Approx')
    write(tier, 'Approx', out)


def gen_pcs(tier, T):
    groups = ASIN_KINDS if T['fam'] == 'asin' else ATAN_KINDS
    for mod, kinds in groups:
        out = []
        w = out.append
        header(out, [f'Pieces of the inputs of branches of `Mathri.Atan.F32.{tier}.Fn`, each checked by the',
                     'kernel (`Mathri.Atan.Pn.Tier.kindOK`), and their cover of the branch',
                     '(`Mathri.Atan.Pn.Tier.allOK`).'])
        w(f'import Mathri.Atan.F32.{tier}.Data')
        w('')
        w(f'namespace Mathri.Atan.F32.{tier}.{mod}')
        w('')
        w(f'open Mathri.Atan.P1 Mathri.Atan.F32.{tier}.Data')
        w('')
        for kind in kinds:
            ps = S.pieces(kind)
            print(f'  {kind}: {len(ps)} pieces')
            w(f'def {kind} : List Piece := [')
            w(',\n'.join(f'  ⟨{ql(a)}, {ql(b)}, {ql(c)}, {ql(d)}⟩' for a, b, c, d in ps) + ']')
            w('')
            w('set_option maxRecDepth 100000 in')
            w(f'theorem {kind}_ok : T.allOK .{kind} {kind} = true := by decide +kernel')
            w('')
        w(f'end Mathri.Atan.F32.{tier}.{mod}')
        write(tier, mod, out)


def gen_fn(tier, T, n):
    N = T['N']
    nf = T.get('nofma')
    out = []
    w = out.append
    if T['fam'] == 'asin':
        header(out, [
            f'The binary32 `asinf_p{N}` and `acosf_p{N}` as MathriIR programs, all in binary32 ' +
            ('without FMA,' if nf else 'with FMA,'),
            'their Lean models, and their kernels on each branch as the sums of the tier',
            f'(`Mathri.Atan.Pn.Tier.loSum`, `hiSum` of `Mathri.Atan.F32.{tier}.Data.T`).',
            '',
            'The programs of `Mathri.Atan.F32.P1.Fn` (`Mathri.Atan.P1.asinfIR`, `acosfIR` around the',
            f'kernel) with `P` of degree {n - 1} (Horner\'s scheme):',
            '',
            '    w = lo ? a·a : (1 - a)·0.5,   u = lo ? a : sqrt(w)',
            '    r = (k·u + C) + (u·(k·w)·P(w) + D)' if nf else
            '    r = fma(k, u, C) + fma(u·(k·w), P(w), D)',
        ])
        w('import Mathri.Atan.F32.Pn.Core')
        w('import Mathri.Atan.F32.Pn.Shell')
        w(f'import Mathri.Atan.F32.{tier}.Data')
        w('import Mathri.Atan.F32.P1.Fn')
        w('')
        w(f'namespace Mathri.Atan.{tier}')
        w('')
        w(f'open Mathri.IR Mathri.Atan Mathri.Atan.P1 Mathri.Atan.Pn Mathri.Atan.F32.P1.Data FloatLib.Floats')
        w(f'open Mathri.Atan.F32.{tier}.Data (' + ' '.join(f'w{i}' for i in range(n)) + ' T)')
        w('')
        w('/-! ## The models -/')
        w('')
        w('/-- The kernel of `asinf` and `acosf` on `a`, with `k`, `C`, `D`. -/')
        w('noncomputable def sqKerF (a k C D : Binary32) (lo : Bool) : Binary32 :=')
        w('  let w := if lo then a * a else (d32 wOne32 - a) * d32 wHalf32')
        w('  let u := if lo then a else ExecFloat.Binary.sqrt w')
        est = T['shape'] == 'estrin'
        if est:
            w('  let t2 := w * w')
            w('  let t4 := t2 * t2')
        w(f'  let P := {lean_poly(T, "w", n, "t2", "t4")}')
        w('  (k * u + C) + (u * (k * w) * P + D)' if nf else
          '  ExecFloat.Binary.fma k u C + ExecFloat.Binary.fma (u * (k * w)) P D')
        w('')
        w('noncomputable def asinK (ax : BitVec 32) : Binary32 :=')
        w('  sqKerF (aOf ax) (if loOf ax then d32 wOne32 else d32 wMTwo32)')
        w('    (if loOf ax then d32 wZero32 else d32 wCK) (if loOf ax then d32 wZero32 else d32 wDK) (loOf ax)')
        w('')
        w('noncomputable def acosK (ax ux : BitVec 32) : Binary32 :=')
        w('  sqKerF (aOf ax)')
        w('    (if loOf ax then (if negOf ux then d32 wOne32 else d32 wMOne32)')
        w('      else (if negOf ux then d32 wMTwo32 else d32 wTwo32))')
        w('    (if loOf ax then d32 wPI2h else (if negOf ux then d32 wPIh else d32 wZero32))')
        w('    (if loOf ax then d32 wPI2l else (if negOf ux then d32 wPIl else d32 wZero32)) (loOf ax)')
        w('')
        w('/-! ## The programs -/')
        w('')
        w('/-- The tail of `asinf` and `acosf`, on `[D, C, k, lo, a, …]`. -/')
        w('def sqTailIR {Γ : List Ty} : Exp (.f32 :: .f32 :: .f32 :: .bool :: .f32 :: Γ) .f32 :=')
        w('  -- wa: [wa, D, C, k, lo, a, …]')
        w('  .note (.rem "u = a and w = a^2 if a = |x| < 1/2, else w = (1 - a)/2 and u = sqrt(w).") <|')
        w('  .let_ "wa" (.mul (v# 4) (v# 4))')
        w('  -- wb: [wb, wa, D, C, k, lo, a, …]')
        w('  (.let_ "wb" (.mul (.sub (.f32 wOne32) (v# 5)) (.f32 wHalf32))')
        w('  -- w: [w, wb, wa, D, C, k, lo, a, …]')
        w('  (.let_ "w" (.ite (v# 5) (v# 1) (v# 0))')
        w('  -- s: [s, w, wb, wa, D, C, k, lo, a, …]')
        w('  (.let_ "s" (.sqrt (v# 0))')
        w('  -- u: [u, s, w, wb, wa, D, C, k, lo, a, …]')
        w('  (.let_ "u" (.ite (v# 7) (v# 8) (v# 0))')
        # `t4`, `t2` of Estrin's scheme come between `P` and `u`: the indices past them move by 2
        o = 2 if est else 0
        t = 'w4, w2, ' if est else ''
        if est:
            w('  -- w2: [w2, u, s, w, wb, wa, D, C, k, lo, a, …]')
            w('  (.let_ "w2" (.mul (v# 2) (v# 2))')
            w('  -- w4: [w4, w2, u, s, w, wb, wa, D, C, k, lo, a, …]')
            w('  (.let_ "w4" (.mul (v# 0) (v# 0))')
        w(f'  -- P: [P, {t}u, s, w, wb, wa, D, C, k, lo, a, …]')
        w('  (.note (.rem "arcsin(u) = u + u^3*P(u^2), with u^2 = w.") <|')
        w(f'  .let_ "P" ({ir_poly(T, f"v# {2 + o}", n, "v# 1", "v# 0")})')
        w(f'  -- rl: [rl, P, {t}u, s, w, wb, wa, D, C, k, lo, a, …]')
        kwu = f'.mul (.mul (v# {1 + o}) (.mul (v# {8 + o}) (v# {3 + o}))) (v# 0)'
        w('  (.note (.rem "\\nThe result is C + D + k*u + k*u^3*P: rh = k*u + C leads, rl is the rest.") <|')
        w(f'  .let_ "rl" (.add ({kwu}) (v# {6 + o}))' if nf else
          f'  .let_ "rl" (.fma (.mul (v# {1 + o}) (.mul (v# {8 + o}) (v# {3 + o}))) (v# 0) (v# {6 + o}))')
        w('  -- rh: [rh, rl, …]')
        w(f'  (.let_ "rh" (.add (.mul (v# {9 + o}) (v# {2 + o})) (v# {8 + o}))' if nf else
          f'  (.let_ "rh" (.fma (v# {9 + o}) (v# {2 + o}) (v# {8 + o}))')
        w('  (.add (v# 0) (v# 1))' + ')' * (7 + o))
        w('')
        w('/-- The kernel of `asinf` on `[ax, ux, x]`. -/')
        w('def asinKIR : Exp [.u32, .u32, .f32] .f32 :=')
        w('  .note (.rem "asin(a) = a + a^3*P(a^2) below 1/2, else pi/2 - 2*asin(sqrt((1 - a)/2)).") <|')
        w('  .let_ "a" (.ofBits (v# 0))')
        w('  (.let_ "lo" (.ult (v# 1) (.word 0x3f000000#32))')
        w('  (.note (.rem "asin(a) = C + D + k*asin(u), C + D = 0 or pi/2 in two words.") <|')
        w('  .let_ "k" (.ite (v# 0) (.f32 wOne32) (.f32 wMTwo32))')
        w('  (.let_ "C" (.ite (v# 1) (.f32 wZero32) (.f32 wCK))')
        w('  (.let_ "D" (.ite (v# 2) (.f32 wZero32) (.f32 wDK)) sqTailIR))))')
        w('')
        w('/-- The kernel of `acosf` on `[ax, ux, x]`. -/')
        w('def acosKIR : Exp [.u32, .u32, .f32] .f32 :=')
        w('  -- a, lo, ng: [ng, lo, a, ax, ux, x]')
        w('  .note (.rem "acos(x) = C + D + k*asin(u): k, C, D depend on |x| < 1/2 and on the sign of x.") <|')
        w('  .let_ "a" (.ofBits (v# 0))')
        w('  (.let_ "lo" (.ult (v# 1) (.word 0x3f000000#32))')
        w('  (.let_ "ng" (.ult (.word 0x7fffffff#32) (v# 3))')
        w('  -- the arms, then selects on two variables: [dh, ch, kh, kl, ng, lo, a, …]')
        w('  (.note (.rem "The choice by sign in both ranges (l: |x| < 1/2, h: above), then the choice of the range.") <|')
        w('  .let_ "kl" (.ite (v# 0) (.f32 wOne32) (.f32 wMOne32))')
        w('  (.let_ "kh" (.ite (v# 1) (.f32 wMTwo32) (.f32 wTwo32))')
        w('  (.let_ "ch" (.ite (v# 2) (.f32 wPIh) (.f32 wZero32))')
        w('  (.let_ "dh" (.ite (v# 3) (.f32 wPIl) (.f32 wZero32))')
        w('  -- k, C, D: [D, C, k, dh, ch, kh, kl, ng, lo, a, …]')
        w('  (.let_ "k" (.ite (v# 5) (v# 3) (v# 2))')
        w('  (.let_ "C" (.ite (v# 6) (.f32 wPI2h) (v# 2))')
        w('  (.let_ "D" (.ite (v# 7) (.f32 wPI2l) (v# 2))')
        w('  -- [D, C, k, lo, a, …] for the tail')
        w('  (.let_ "a" (v# 9)')
        w('  (.let_ "lo" (v# 9)')
        w('  (.let_ "k" (v# 4)')
        w('  (.let_ "C" (v# 4)')
        w('  (.let_ "D" (v# 4)')
        w('    sqTailIR))))))))))))))')
        w('')
        w('def asinfFn (name : String) : Fn1 := ⟨name, P1.asinfIR asinKIR⟩')
        w('def acosfFn (name : String) : Fn1 := ⟨name, P1.acosfIR acosKIR⟩')
        w('')
        w('/-! ## The programs are the models -/')
        w('')
        w('theorem asinfFn_run (name : String) (x : Binary32) : (asinfFn name).run x = asinfGK asinK x := by')
        w('  unfold asinfFn Fn1.run Exp.eval P1.asinfIR asinKIR sqTailIR asinfGK asinK sqKerF')
        w('  simp only [Exp.evalP, Env.get, decide_eq_true_eq]')
        w('  rfl')
        w('')
        w('theorem acosfFn_run (name : String) (x : Binary32) : (acosfFn name).run x = acosfGK acosK x := by')
        w('  unfold acosfFn Fn1.run Exp.eval P1.acosfIR acosKIR sqTailIR acosfGK acosK sqKerF')
        w('  simp only [Exp.evalP, Env.get, decide_eq_true_eq]')
        w('  rfl')
        w('')
        w('/-! ## The kernels on each branch -/')
        w('')
        w('theorem asin_lo (ax : BitVec 32) (h : loOf ax = true) : asinK ax = T.loSum .asinLo (aOf ax) := by')
        w('  simp only [asinK, h]; rfl')
        w('theorem asin_hi (ax : BitVec 32) (h : loOf ax = false) :')
        w('    asinK ax = T.hiSum .asinHi (aOf ax) := by')
        w('  simp only [asinK, h]; rfl')
        for nm, lo, ng, kind, s in (('acos_lp', 'true', 'false', 'acosLoPos', 'loSum'),
                                    ('acos_ln', 'true', 'true', 'acosLoNeg', 'loSum'),
                                    ('acos_hp', 'false', 'false', 'acosHiPos', 'hiSum'),
                                    ('acos_hn', 'false', 'true', 'acosHiNeg', 'hiSum')):
            w(f'theorem {nm} (ax ux : BitVec 32) (h : loOf ax = {lo}) (h\' : negOf ux = {ng}) :')
            w(f'    acosK ax ux = T.{s} .{kind} (aOf ax) := by')
            w('  simp only [acosK, h, h\']; rfl')
        w('')
        w('/-- `acosf(1) = 0`, evaluated. -/')
        w('theorem acos_one (ux : BitVec 32) (h : negOf ux = false) :')
        w('    acosK 0x3f800000#32 ux = d32 wZero32 := by')
        w('  have e : acosK 0x3f800000#32 ux =')
        w('      sqKerF (aOf 0x3f800000#32) (d32 wTwo32) (d32 wZero32) (d32 wZero32) false := by')
        w('    unfold acosK; rw [h]; rfl')
        w('  have : ExecFloat.Binary.toNatBits (sqKerF (aOf 0x3f800000#32) (d32 wTwo32) (d32 wZero32)')
        w('      (d32 wZero32) false) = wZero32 := by decide +kernel')
        w('  rw [e, ← ExecFloat.Binary.ofNatBits_toNatBits (sqKerF _ _ _ _ _), this]')
    else:
        header(out, [
            f'The binary32 `atanf_p{N}` as a MathriIR program, all in binary32 with FMA, its Lean model,',
            'and its kernel on each branch as the sums of the tier (`Mathri.Atan.Pn.Tier.loSum` of',
            f'`Mathri.Atan.F32.{tier}.Data.T`).',
            '',
            'The program of `Mathri.Atan.F32.P1.Fn` (`Mathri.Atan.P1.atanfIR` around the kernel) with',
            f'`P` of degree {n - 1} in `s = q·q` ({"Estrin" if T["shape"] == "estrin" else "Horner"}\'s scheme):',
            '',
            '    q = hi ? 1/a : a,  s = q·q',
            '    r = fma(k, q, C) + fma(q·(k·s), P(s), D),   (k, C, D) = hi ? (-1, π/2) : (1, 0)',
        ])
        w('import Mathri.Atan.F32.Pn.Core')
        w('import Mathri.Atan.F32.Pn.Shell')
        w(f'import Mathri.Atan.F32.{tier}.Data')
        w('import Mathri.Atan.F32.P1.Fn')
        w('')
        w(f'namespace Mathri.Atan.{tier}')
        w('')
        w(f'open Mathri.IR Mathri.Atan Mathri.Atan.P1 Mathri.Atan.Pn Mathri.Atan.F32.P1.Data FloatLib.Floats')
        w(f'open Mathri.Atan.F32.{tier}.Data (' + ' '.join(f'w{i}' for i in range(n)) + ' T)')
        w('')
        w('/-! ## The model -/')
        w('')
        w('/-- The kernel of `atanf` on `a`. -/')
        w('noncomputable def atKerF (a k C D : Binary32) (hi : Bool) : Binary32 :=')
        w('  let q := if hi then d32 wOne32 / a else a')
        w('  let s := q * q')
        if T['shape'] == 'estrin':
            w('  let s2 := s * s')
            w('  let s4 := s2 * s2')
        w(f'  let P := {lean_poly(T, "s", n)}')
        w('  ExecFloat.Binary.fma k q C + ExecFloat.Binary.fma (q * (k * s)) P D')
        w('')
        w('noncomputable def atanK (ax : BitVec 32) : Binary32 :=')
        w('  atKerF (aOf ax) (if hiOf ax then d32 wMOne32 else d32 wOne32)')
        w('    (if hiOf ax then d32 wPI2h else d32 wZero32) (if hiOf ax then d32 wPI2l else d32 wZero32)')
        w('    (hiOf ax)')
        w('')
        w('/-! ## The program -/')
        w('')
        w('/-- The kernel of `atanf` on `[ax, ux, x]`. -/')
        w('def atanKIR : Exp [.u32, .u32, .f32] .f32 :=')
        w('  -- a: [a, ax, ux, x]')
        w('  .note (.rem "arctan(a) for a = |x| <= 1; above 1 it is pi/2 - arctan(1/a).") <|')
        w('  .let_ "a" (.ofBits (v# 0))')
        w('  -- hi: [hi, a, …]')
        w('  (.let_ "hi" (.ult (.word 0x3f800000#32) (v# 1))')
        w('  -- r: [r, hi, a, …]')
        w('  (.let_ "r" (.div (.f32 wOne32) (v# 1))')
        w('  -- q: [q, r, hi, a, …]')
        w('  (.let_ "q" (.ite (v# 1) (v# 0) (v# 2))')
        w('  -- k, C, D: [D, C, k, q, r, hi, a, …]')
        w('  (.note (.rem "arctan(a) = C + D + k*arctan(q), C + D = 0 or pi/2 in two words.") <|')
        w('  .let_ "k" (.ite (v# 2) (.f32 wMOne32) (.f32 wOne32))')
        w('  (.let_ "C" (.ite (v# 3) (.f32 wPI2h) (.f32 wZero32))')
        w('  (.let_ "D" (.ite (v# 4) (.f32 wPI2l) (.f32 wZero32))')
        w('  -- s: [s, D, C, k, q, …]')
        w('  (.note (.rem "arctan(q) = q + q^3*P(q^2).") <|')
        w('  .let_ "s" (.mul (v# 3) (v# 3))')
        if T['shape'] == 'estrin':
            w('  -- s2, s4: [s4, s2, s, D, C, k, q, …]')
            w('  (.let_ "s2" (.mul (v# 0) (v# 0))')
            w('  (.let_ "s4" (.mul (v# 0) (v# 0))')
            w('  -- P: [P, s4, s2, s, D, C, k, q, …]')
            w(f'  (.let_ "P" ({ir_poly(T, "v# 2", n, "v# 1", "v# 0")})')
            w('  -- rl: [rl, P, s4, s2, s, D, C, k, q, …]')
            w('  (.note (.rem "The result is C + D + k*q + k*q^3*P: rh = k*q + C leads, rl is the rest.") <|')
            w('  .let_ "rl" (.fma (.mul (v# 7) (.mul (v# 6) (v# 3))) (v# 0) (v# 4))')
            w('  -- rh: [rh, rl, …]')
            w('  (.let_ "rh" (.fma (v# 7) (v# 8) (v# 6))')
            w('  (.add (v# 0) (v# 1))))))))))))))')
        else:
            w('  -- P: [P, s, D, C, k, q, …]')
            w(f'  (.let_ "P" ({ir_poly(T, "v# 0", n)})')
            w('  -- rl: [rl, P, s, D, C, k, q, …]')
            w('  (.note (.rem "The result is C + D + k*q + k*q^3*P: rh = k*q + C leads, rl is the rest.") <|')
            w('  .let_ "rl" (.fma (.mul (v# 5) (.mul (v# 4) (v# 1))) (v# 0) (v# 2))')
            w('  -- rh: [rh, rl, …]')
            w('  (.let_ "rh" (.fma (v# 5) (v# 6) (v# 4))')
            w('  (.add (v# 0) (v# 1))))))))))))')
        w('')
        w('def atanfFn (name : String) : Fn1 := ⟨name, P1.atanfIR atanKIR⟩')
        w('')
        w('/-! ## The program is the model -/')
        w('')
        w('theorem atanfFn_run (name : String) (x : Binary32) : (atanfFn name).run x = atanfGK atanK x := by')
        w('  unfold atanfFn Fn1.run Exp.eval P1.atanfIR atanKIR atanfGK atanK atKerF')
        w('  simp only [Exp.evalP, Env.get, decide_eq_true_eq]')
        w('  rfl')
        w('')
        w('/-! ## The kernel on each branch -/')
        w('')
        w('theorem atan_lo (ax : BitVec 32) (h : hiOf ax = false) : atanK ax = T.loSum .atanLo (aOf ax) := by')
        w('  simp only [atanK, h]; rfl')
        w('theorem atan_hi (ax : BitVec 32) (h : hiOf ax = true) :')
        w('    atanK ax = T.loSum .atanHi (d32 wOne32 / aOf ax) := by')
        w('  simp only [atanK, h]; rfl')
    w('')
    w(f'end Mathri.Atan.{tier}')
    write(tier, 'Fn', out)


def gen_inst(tier, T):
    N = T['N']
    nf = T.get('nofma')
    out = []
    w = out.append
    if T['fam'] == 'asin':
        name = f'`mathri_asinf_p{N}` and `mathri_acosf_p{N}`'
        header(out, [
            f'{name}{" without FMA" if nf else ""}: binary32 `asin` and `acos` within `2^{N}` ulp on every',
            f'input, in binary32 arithmetic{"" if nf else " with FMA"} (`Mathri.Atan.F32.{tier}.Fn`), with no axiom. Outside',
        ] + (['round-to-nearest they run `cr` without FMA (`Mathri.Atan.F32.CrAlt`).'] if nf else [
            'round-to-nearest they run `mathri_asinf_p0_any` and `mathri_acosf_p0_any`, faithful in every',
            f'mode (`…_p{N}_any`).',
        ]))
        w(f'import Mathri.Atan.F32.{tier}.Fn')
        w(f'import Mathri.Atan.F32.{tier}.Approx')
        w(f'import Mathri.Atan.F32.{tier}.PcsA')
        w(f'import Mathri.Atan.F32.{tier}.PcsB')
        if not nf:
            w('import Mathri.Atan.F32.P1.Alt')
            w('import Mathri.Atan.F32.Inst')
        w('')
        w(f'namespace Mathri.Atan.F32.{tier}.Inst')
        w('')
        w(f'open Mathri.Atan Mathri.Atan.Pn Mathri.Atan.{tier} Mathri.Atan.F32.{tier}')
        w('')
        w(f'theorem asinf_spec : AsinSpec32 (asinfGK {tier}.asinK) {N} :=')
        w('  asinfGK_spec (N := Data.T.N) (by decide) fun _ hx h1 h12 =>')
        w(f'    asinK_spec Approx.approx {tier}.asin_lo {tier}.asin_hi PcsA.asinLo_ok PcsB.asinHi_ok hx h1 h12')
        w('')
        w(f'theorem acosf_spec : AcosSpec32 (acosfGK {tier}.acosK) {N} :=')
        w('  acosfGK_spec (N := Data.T.N) (by decide) fun _ hx h1 =>')
        w(f'    acosK_spec Approx.approx {tier}.acos_one {tier}.acos_lp {tier}.acos_ln {tier}.acos_hp {tier}.acos_hn PcsA.acosLoPos_ok')
        w('      PcsA.acosLoNeg_ok PcsB.acosHiPos_ok PcsB.acosHiNeg_ok hx h1')
        w('')
        for f, ty in (('asin', 'Asinf'), ('acos', 'Acosf')):
            w(f'def {f}f_p{N} : Certified{ty} where')
            w(f'  fn := {tier}.{f}fFn "mathri_{f}f_p{N}"')
            w(f'  p := {N}')
            w(f'  theorem_ := "Mathri.Atan.F32.{tier}.Inst.{f}f_p{N}"')
            w('  sound := by')
            w(f'    rw [show ({tier}.{f}fFn _).run = {f}fGK {tier}.{f}K from funext ({tier}.{f}fFn_run _)]')
            w(f'    exact {f}f_spec')
            w('')
        if not nf:
            w(f'/-- `asinf_p{N}`, with `mathri_asinf_p0_any` outside round-to-nearest, keeps its promise in every')
            w('mode. -/')
            w(f'theorem asinf_p{N}_any (m : Mathri.IR.Mode) :')
            w(f'    AsinSpec32 (asinf_p{N}.fn.runAlt Atan.F32.Inst.asinf_p0w.fn m) {N} :=')
            w(f'  asinf_alt asinf_p{N} Atan.F32.Inst.asinf_p0w Atan.F32.Inst.asinf_p0w_any (by decide) m')
            w('')
            w(f'theorem acosf_p{N}_any (m : Mathri.IR.Mode) :')
            w(f'    AcosSpec32 (acosf_p{N}.fn.runAlt Atan.F32.Inst.acosf_p0w.fn m) {N} :=')
            w(f'  acosf_alt acosf_p{N} Atan.F32.Inst.acosf_p0w Atan.F32.Inst.acosf_p0w_any (by decide) m')
    else:
        header(out, [
            f'`mathri_atanf_p{N}`: binary32 `atan` within `2^{N}` ulp on every input, in binary32 arithmetic',
            f'with FMA (`Mathri.Atan.F32.{tier}.Fn`), with no axiom. Outside round-to-nearest it runs',
            f'`mathri_atanf_p0`, faithful in every mode (`atanf_p{N}_any`).',
        ])
        w(f'import Mathri.Atan.F32.{tier}.Fn')
        w(f'import Mathri.Atan.F32.{tier}.Approx')
        w(f'import Mathri.Atan.F32.{tier}.Pcs')
        w('import Mathri.Atan.F32.P1.Alt')
        w('import Mathri.Atan.F32.P0.Inst')
        w('')
        w(f'namespace Mathri.Atan.F32.{tier}.Inst')
        w('')
        w(f'open Mathri.Atan Mathri.Atan.Pn Mathri.Atan.{tier} Mathri.Atan.F32.{tier}')
        w('')
        w(f'theorem atanf_spec : AtanSpec32 (atanfGK {tier}.atanK) {N} :=')
        w('  atanfGK_spec (N := Data.T.N) (by decide) fun _ hx h12 =>')
        w(f'    atanK_spec Approx.approx {tier}.atan_lo {tier}.atan_hi Pcs.atanLo_ok Pcs.atanHi_ok hx h12')
        w('')
        w(f'def atanf_p{N} : CertifiedAtanf where')
        w(f'  fn := {tier}.atanfFn "mathri_atanf_p{N}"')
        w(f'  p := {N}')
        w(f'  theorem_ := "Mathri.Atan.F32.{tier}.Inst.atanf_p{N}"')
        w('  sound := by')
        w(f'    rw [show ({tier}.atanfFn _).run = atanfGK {tier}.atanK from funext ({tier}.atanfFn_run _)]')
        w('    exact atanf_spec')
        w('')
        w(f'/-- `atanf_p{N}`, with `mathri_atanf_p0` outside round-to-nearest, keeps its promise in every')
        w('mode. -/')
        w(f'theorem atanf_p{N}_any (m : Mathri.IR.Mode) :')
        w(f'    AtanSpec32 (atanf_p{N}.fn.runAlt Atan.F32.P0.Inst.atanf_p0.fn m) {N} :=')
        w(f'  atanf_alt atanf_p{N} Atan.F32.P0.Inst.atanf_p0 Atan.F32.P0.Inst.atanf_p0_any (by decide) m')
    w('')
    w(f'end Mathri.Atan.F32.{tier}.Inst')
    write(tier, 'Inst', out)


def main(names):
    for tier in names:
        T = TIERS[tier]
        print(tier)
        cs = coeffs(T)
        mine = [F(1)] + cs
        if T['fam'] == 'asin':
            cert = dist_polys(T, AS_A, mine, F(1, 4))
        else:
            cert = dist_polys(T, AT_A, mine, F(1))
        setup(T)
        gen_data(tier, T, cs, cert)
        gen_pcs(tier, T)
        gen_fn(tier, T, len(cs))
        gen_inst(tier, T)


if __name__ == '__main__':
    main(sys.argv[1:] or list(TIERS))
