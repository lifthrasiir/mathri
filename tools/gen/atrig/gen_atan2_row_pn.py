#!/usr/bin/env python3
"""The scalar `_pN` programs of `atan2` and `atan2pi`, binary32 and binary64, on the rows of
`mathri_atan2f_cr` (docs/atan2f.md, "Rows"; `Mathri.Atan2.Row.rowFn32`, `rowFn64`).

    .venv/bin/python tools/gen/atrig/gen_atan2_row_pn.py [--check]     (needs mpmath, scipy)

writes one module for each program (`PROGS`): the coefficients of its polynomial, their checks and the
certificate; one with the polynomial alone for the interval versions (`POLYS`); and one for each program
without FMA (`NOFMA`), on the tables and the polynomial of one with FMA. The polynomial of `κ·arctan h/h` in `s = h²` minimizes the bound that Lean checks: weight 1 for
`|h| ≤ 1/32`, where `h` can be the whole result (the row of the centre 0), and 0.137 above it, where it
is at most that part of it (`Mathri.Atan2.Row.RowArg.cases`). Nothing here is trusted: Lean's kernel
checks it all.
"""
import os
import struct
import sys
from fractions import Fraction as F

import mpmath as mp
from scipy.optimize import linprog

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
ROOT = os.path.abspath(os.path.join(__file__, '../../../..'))
mp.mp.prec = 200
P = 100   # the unit 2^-P of the coefficients
U = 90    # the unit 2^-U of the errors

A2, API = 'Mathri.Atan2', 'Mathri.Atanpi'
# module, bits, function, step, degree, the slow path (module, declaration, cold name)
PROGS = [
    (A2 + '.F32.P0.Row', 32, 'atan2f', 0, 1, (A2 + '.F32.P0.NoFma', 'NoFma.atan2f_p0', 'atan2f_p0_slow')),
    (API + '.F32.P0.Atan2Row', 32, 'atan2pif', 0, 1, (API + '.F32.P0.Atan2Gen', 'Atan2Gen.p0', 'atan2pif_p0_slow')),
    (A2 + '.F64.P3.Row', 64, 'atan2', 3, 4, (A2 + '.F64.P3.Inst', 'P3.Inst.atan2_p3', 'atan2_p3_slow')),
    (A2 + '.F64.P6.Row', 64, 'atan2', 6, 3, (A2 + '.F64.P3.Inst', 'P3.Inst.atan2_p3', 'atan2_p3_slow')),
    (API + '.F64.P4.Atan2Row', 64, 'atan2pi', 4, 4, (API + '.F64.P4.Atan2Gen', 'P4.Atan2Gen.p4', 'atan2pi_p4_slow')),
    (API + '.F64.P6.Atan2Row', 64, 'atan2pi', 6, 3, (API + '.F64.P4.Atan2Gen', 'P4.Atan2Gen.p4', 'atan2pi_p4_slow')),
]
# modules with the polynomial alone, for the interval versions
POLYS = [(A2 + '.F32.IN.RowPoly', False, 3), (API + '.F32.IN.Atan2RowPoly', True, 3)]
# the binary32 programs in binary32 arithmetic: module, function, the slow path (module, declaration, cold name)
SINGLE = [
    (A2 + '.F32.P12.Row', 'atan2f', (A2 + '.F32.P0.Row', 'Mathri.Atan2.F32.P0.Row.atan2f_p0', 0, 'atan2f_p12_slow')),
    (API + '.F32.P12.Atan2Row', 'atan2pif', (API + '.F32.P0.Atan2Row', 'Mathri.Atanpi.F32.P0.Atan2Row.atan2pif_p0', 0,
                                             'atan2pif_p12_slow')),
]
# the programs without FMA: module, the module of the tables or the polynomial, bits (0: binary32 arithmetic),
# function, step, degree, the slow path (module, declaration, its step)
NOFMA = [
    (A2 + '.F32.P0.NoFma.Row', A2 + '.F32.P0.Row', 32, 'atan2f', 0, 1, (A2 + '.F32.P0.NoFma', 'atan2f_p0', 0)),
    (A2 + '.F32.P12.NoFma.Row', A2 + '.F32.P12.Row', 0, 'atan2f', 12, 0, (A2 + '.F32.P0.NoFma.Row', 'atan2f_p0', 0)),
    (API + '.F32.P0.NoFma.Atan2Row', API + '.F32.P0.Atan2Row', 32, 'atan2pif', 0, 1, (API + '.F32.P0.Atan2Gen', 'p0', 0)),
    (API + '.F32.P12.NoFma.Atan2Row', API + '.F32.P12.Atan2Row', 0, 'atan2pif', 12, 0,
     (API + '.F32.P0.NoFma.Atan2Row', 'atan2pif_p0', 0)),
    (A2 + '.F64.P4.NoFma.Row', A2 + '.F64.P3.Row', 64, 'atan2', 4, 4, (A2 + '.F64.P0.Inst', 'atan2_p0NoFma', 0)),
    (A2 + '.F64.P6.NoFma.Row', A2 + '.F64.P6.Row', 64, 'atan2', 6, 3, (A2 + '.F64.P0.Inst', 'atan2_p0NoFma', 0)),
    (API + '.F64.P4.NoFma.Atan2Row', API + '.F64.P4.Atan2Row', 64, 'atan2pi', 4, 4,
     (API + '.F64.P0.Atan2Gen', 'p0NoFma', 0)),
    (API + '.F64.P6.NoFma.Atan2Row', API + '.F64.P6.Atan2Row', 64, 'atan2pi', 6, 3,
     (API + '.F64.P0.Atan2Gen', 'p0NoFma', 0)),
]
CERT = {'atan2f': 'CertifiedAtan2f', 'atan2pif': 'CertifiedAtan2pif', 'atan2': 'CertifiedAtan2',
        'atan2pi': 'CertifiedAtan2pi'}


def word(d):
    return struct.unpack('<Q', struct.pack('<d', d))[0]


def cheb(d, m):
    """The Chebyshev coefficients of `Σ d_i·s^i` on `s = m/2^21·(1 + x)`, `|x| <= 1`."""
    q = [F(0)]
    h = F(m, 2**21)
    for x in reversed(d):
        r = [F(0)] * (len(q) + 1)
        for i, v in enumerate(q):
            r[i] += h * v
            r[i + 1] += h * v
        r[0] += x
        q = r
    ch = [F(0)] * len(q)
    t = [F(1)]
    for v in q:
        for i, w in enumerate(t):
            ch[i] += v * w
        u = [F(0)] * (len(t) + 1)
        for i, w in enumerate(t):
            u[i + 1] += w if i == 0 else w / 2
            if i:
                u[i - 1] += w / 2
        t = u
    return ch


SER = [F((-1)**i, 2 * i + 1) for i in range(8)]   # the terms of the series that `polyG` takes


def fit(d, kap):
    """The polynomial of degree d with the least bound: a linear program for the sums of the magnitudes
    of the Chebyshev coefficients of its error on the two ranges, weighted 1 and 0.137."""
    s1 = F(1571 * 2, 2**21)
    size = abs(SER[d + 1]) * s1**(d + 1)
    n = d + 1
    A, b = [], []
    # variables: the d + 1 changes of the coefficients (in units of size/s1^i), 8 + 8 magnitudes, t
    nv = n + 16 + 1
    for r, m in enumerate((1025, 1571)):
        base = cheb([F(0)] * n + [-x for x in SER[n:]], m)
        cols = [cheb([F(0)] * i + [size / s1**i] + [F(0)] * (7 - i), m) for i in range(n)]
        for k in range(8):
            for sg in (1, -1):
                row = [0.0] * nv
                for i in range(n):
                    row[i] = sg * float(cols[i][k] / size)
                row[n + 8 * r + k] = -1.0
                A.append(row)
                b.append(-sg * float(base[k] / size))
        row = [0.0] * nv
        for k in range(8):
            row[n + 8 * r + k] = (1.0, 0.137)[r]
        row[-1] = -1.0
        A.append(row)
        b.append(0.0)
    res = linprog([0.0] * (nv - 1) + [1.0], A_ub=A, b_ub=b, bounds=[(None, None)] * nv, method='highs')
    assert res.status == 0, res.message
    c = [SER[i] + F(res.x[i]) * size / s1**i for i in range(n)]
    return [float(kap * mp.mpf(x.numerator) / x.denominator) for x in c]


def bound(a, k, m):
    """What `polyG` checks for the coefficients `a/2^P`, in units of 2^-U."""
    d = [F(x) for x in a] + [F(0)] * (8 - len(a))
    return sum(map(abs, cheb([x - k * y for x, y in zip(d, SER)], m))) * 2**U / 2**P


def nice(x, digits=3):
    """x rounded up to a few digits."""
    n = int(x) + 1
    k = max(len(str(n)) - digits, 0)
    return (n // 10**k + 1) * 10**k


def word32(d):
    return struct.unpack('<I', struct.pack('<f', d))[0]


def put(mod, text):
    out = os.path.join(ROOT, mod.replace('.', '/') + '.lean')
    if '--check' in sys.argv:
        assert open(out).read() == text, out
    else:
        os.makedirs(os.path.dirname(out), exist_ok=True)
        open(out, 'w').write(text)


def table32(ds):
    ws = [word32(x) for x in ds]
    return ',\n'.join('  ' + ', '.join(f'0x{w:08x}#32' if w else '0#32' for w in ws[k:k + 6])
                      for k in range(0, len(ws), 6))


def single(mod, func, slow):
    """A program of `Mathri.Atan2.Row.rowFnF32`: the rows of `gen_atan2f_row.py` rounded to binary32."""
    from gen_atan2f_row import octs, rows as rows64
    smod, sdecl, sp, cold = slow
    pi = 'pi' in func
    kap = 1 / mp.pi if pi else mp.mpf(1)
    T = rows64(kap)
    T += [0.0] * (1024 - len(T))
    k = word32(float(kap * (1 - mp.mpf(1) / 6144)))
    q = F(struct.unpack('<f', struct.pack('<I', k))[0])
    rows = 'Mathri.Atanpi.F32.CR.Atan2Row' if pi else 'Mathri.Atan2.F32.CR.Row'
    name = f'{func}_p12'
    kappa = '1 / Real.pi' if pi else '1'
    fam = 'atan2pif' if pi else 'atan2f'
    kchk = (f'''  have h1 := {rows}.kl_le
  have h2 := {rows}.le_kh
  unfold {rows}.kl at h1
  unfold {rows}.kh at h2
  push_cast at h1 h2
  rw [abs_le]; constructor <;> linarith only [h1, h2]''' if pi else '  norm_num')
    extra = '' if pi else f'''
/-- `{name}`, with `mathri_atan2f_p0_rows` outside round-to-nearest, keeps its promise in every
mode. -/
theorem {name}_any (m : Mathri.IR.Mode) :
    Atan2Spec32 ({name}.fn.runAlt Mathri.Atan2.F32.P0.RowAny.certified.fn m) 12 :=
  atan2f_alt {name} Mathri.Atan2.F32.P0.RowAny.certified Mathri.Atan2.F32.P0.RowAny.any (by decide) m
'''
    eq = 'rw [one_div_mul_eq_div] at h2' if pi else 'rw [one_mul] at h2'
    put(mod, f'''/-
Generated by `tools/gen/atrig/gen_atan2_row_pn.py`; do not edit.

`mathri_{name}` with FMA, in scalar code (docs/{func}.md): the rows of `mathri_{fam}_cr` in binary32
arithmetic, with one coefficient (`Mathri.Atan2.Row.rowFnF32`); `{smod}`, called as a cold
function, outside their range. Within `2^12` ulp, with no axiom.
-/
module

public import {rows}.Rows
public import {smod}{'' if pi else chr(10) + 'public import Mathri.Atan2.F32.P0.RowAny'}
public import Mathri.Atan2.Row.EndF32
import Mathri.Atan2.F32.CR.Row.Spec
import Mathri.Promise

@[expose] public section

namespace {mod}

open Mathri.IR Mathri.Atan2 Mathri.Atan2.Row{' Mathri.Atanpi' if pi else ''} FloatLib.Floats

/-- The rows `c, κ·arctan c`. -/
def T : List (BitVec 32) := [
{table32(T)}]

/-- The rows `C, g` of the signs. -/
def O : List (BitVec 32) := [
{table32(octs(float(kap * mp.pi / 2)))}]

set_option maxRecDepth 100000 in
theorem tabs : tab32OK {rows}.Data.K T O = true := by decide +kernel

theorem coef : F32.Fin32 (w32 0x{k:08x}) ∧
    |F32.val (w32 0x{k:08x}) - {kappa} * (1 - 1 / 6144)| ≤ {kappa} / 2 ^ 20 := by
  have h := F32.of_decodes (w := 0x{k:08x}) (q := {q.numerator} / {q.denominator}) (by decide +kernel)
  refine ⟨h.1, ?_⟩
  show |F32.val (ExecFloat.Binary.ofNatBits 0x{k:08x} : Binary32) - _| ≤ _
  rw [h.2]
  push_cast
{kchk}


/-- `mathri_{name}`. -/
def {name} : {CERT[func]} where
  fn := rowFnF32 {rows}.Data.K T O 0x{k:08x} {sdecl}.fn "{cold}" "mathri_{name}"
  p := 12
  theorem_ := "{mod}.{name}"
  sound := by
    have h := rowFnF32_close {rows}.tab (by decide +kernel) (by decide +kernel) tabs
      (by decide +kernel) (by decide +kernel) coef.1 coef.2 {sdecl}.fn "{cold}" "mathri_{name}"
    obtain ⟨s1, s2⟩ := {sdecl}.sound
    refine ⟨fun y x hy hx hy0 hx0 => ?_, ends_of_slow (fun y x => (h y x).imp id
      fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) s2⟩
    rcases h y x with h | ⟨-, -, -, -, h1, h2⟩
    · rw [h]; exact F32.close_mono (s1 y x hy hx hy0 hx0) (by decide : ({sp} : ℤ) ≤ 12)
    · {eq}; exact ⟨h1, h2⟩
{extra}
end {mod}
''')


def nofma(mod, base, bits, func, step, deg, slow, c):
    """A program without FMA: the kernel of one with it, `Mathri.Atan2.Row.ma false`."""
    smod, sdecl, sp = slow
    sfull = f'{smod}.{sdecl}'
    pi = 'pi' in func
    rows = 'Mathri.Atanpi.F32.CR.Atan2Row' if pi else 'Mathri.Atan2.F32.CR.Row'
    name = f'{func}_p{step}'
    fam = 'atan2pif' if pi else 'atan2f'
    eq = 'rw [one_div_mul_eq_div] at h2' if pi else 'rw [one_mul] at h2'
    acc = 'Faithful' if step == 0 else f'Within `2^{step}` ulp'
    dec = '(by decide +kernel)'
    if bits == 0:
        k = word32(float((1 / mp.pi if pi else mp.mpf(1)) * (1 - mp.mpf(1) / 6144)))
        what, end = 'in binary32\narithmetic, with one coefficient', 'EndF32'
        fn = f'rowFnF32 {rows}.Data.K {base}.T {base}.O 0x{k:08x} {sfull}.fn'
        thm = (f'rowFnF32_close {rows}.tab {dec} {dec} {base}.tabs\n      {dec} {dec} {base}.coef.1 {base}.coef.2 {sfull}.fn')
    else:
        args = ' '.join(f'0x{word(x):016x}' for x in c)
        what, end = f'with a\npolynomial of degree {deg} in `h²` and no rounding test', f'End{bits}'
        slowarg = 'rest' if bits == 64 else f'{sfull}.fn'
        fn = f'rowFn{bits} {rows}.Data.K (rp{deg}IR {args} false)\n    {slowarg}'
        thm = (f'rowFn{bits}_close {rows}.tab {dec} {dec} {dec}\n      (rp{deg}_ok {args} false)\n      '
               f'({base}.poly false)' + (f' {step}' if bits == 64 else '') + ' (by norm_num) (by norm_num) (by norm_num)\n'
               '      (by norm_num)' + (' false' if bits == 64 else '') + ' (by norm_num) (by norm_num)\n      '
               + ('rest_ok' if bits == 64 else f'{sfull}.fn'))
    cold = '' if bits == 64 else f' "{name}_slow_nf"'
    rest = ''
    if bits == 64:
        k = 'wHalf64 wOne64' if pi else 'Mathri.Atan.wPI2h Mathri.Atan.wPIh'
        tn, ok = (('(a2pTinyIR false)', '(a2pTinyIR_ok false) (a2pTailIR_ok _ false _)') if pi else
                  ('a2DivIR', '(a2DivIR_ok _) (a2TailP0_ok _ false _)'))
        rest = f"""/-- The far quotients: those of `{sfull}`. -/
def rest : Exp Flat .f64 := farIR {k} {tn} {sfull}.fn.body "{name}_rest_nf"

private theorem rest_ok (y x : Binary64) : rest.eval (flatEnv y x) = {sfull}.fn.run y x :=
  farIR_atan2{'pi' if pi else ''} {ok} _ _ y x

"""
    if step == sp:
        weak, use = f'{sfull}.sound', 's1 y x hy hx hy0 hx0'
    elif bits == 64:
        w = 'atan2piPromise_weaken' if pi else 'atan2Promise_weaken'
        weak, use = (f'{w} (f := {sfull}.fn) (a := .p {sp}) (b := .p {step}) {sfull}.sound (by decide)',
                     's1 y x hy hx hy0 hx0')
    else:
        weak, use = f'{sfull}.sound', f'F32.close_mono (s1 y x hy hx hy0 hx0) (by decide : ({sp} : ℤ) ≤ {step})'
    any_ = '' if func != 'atan2f' else f"""
/-- `{name}`, with `mathri_atan2f_p0_any` outside round-to-nearest, keeps its promise in every
mode. -/
theorem {name}_any (m : Mathri.IR.Mode) :
    Atan2Spec32 ({name}.fn.runAlt Mathri.Atan2.F32.P0.Gen.noFma.fn m) {step} :=
  atan2f_alt {name} Mathri.Atan2.F32.P0.Gen.noFma Mathri.Atan2.F32.P0.Gen.noFma_any (by decide) m
"""
    mono = 'import Mathri.Promise\n' if bits < 64 and step > sp else ''
    far = f"public import Mathri.{'Atanpi.F64.Atan2Far' if pi else 'Atan2.F64.Far'}\n" if bits == 64 else ''
    put(mod, f"""/-
Generated by `tools/gen/atrig/gen_atan2_row_pn.py`; do not edit.

`mathri_{name}` without FMA (docs/{func}.md): the rows of `mathri_{fam}_cr` {what}
(`{base}`); `{sfull}`, {'inlined, for the far quotients' if bits == 64 else 'called as a cold function, outside their range'}.
{acc}, with no axiom.
-/
module

public import {base}
public import {smod}
{far}import Mathri.Atan2.F32.CR.Row.Spec
{mono}
@[expose] public section

namespace {mod}

open Mathri.IR Mathri.Atan2 Mathri.Atan2.Row Mathri.F64{' Mathri.Atanpi' if pi else ''} FloatLib.Floats

{rest}/-- `mathri_{name}` without FMA. -/
def {name} : {CERT[func]} where
  fn := {fn}{cold} "mathri_{name}"{' false'}
  p := {step}
  theorem_ := "{mod}.{name}"
  sound := by
    have h := fun y x => {thm}{cold} "mathri_{name}" y x{'' if bits == 64 else ' false'}
    obtain ⟨s1, s2⟩ := {weak}
    refine ⟨fun y x hy hx hy0 hx0 => ?_, ends_of_slow{'64' if bits == 64 else ''} (fun y x => (h y x).imp id
      fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) s2⟩
    rcases h y x with h | ⟨-, -, -, -, h1, h2⟩
    · rw [h]; exact {use}
    · {eq}; {'rw [zpow_zero, one_mul]; ' if step == 0 else ''}exact ⟨h1, h2⟩
{any_}
end {mod}
""")


def main():
    for p in SINGLE:
        single(*p)
    fits = {}
    progs = PROGS + [(m, 32, 'atan2pif' if pi else 'atan2f', None, d, ('', '', '')) for m, pi, d in POLYS]
    for mod, bits, func, step, deg, (smod, sdecl, cold) in progs:
        pi = 'pi' in func
        kap = 1 / mp.pi if pi else mp.mpf(1)
        if (pi, deg) not in fits:
            fits[pi, deg] = fit(deg, kap)
        c = fits[pi, deg]
        a = [F(x) * 2**P for x in c]
        assert all(x.denominator == 1 for x in a)
        a = [x.numerator for x in a]
        ks = [f'0x{word(x):016x}' for x in c]
        kP = int(mp.nint(kap * 2**P))
        e0, e1 = nice(bound(a, kP, 1025)), nice(bound(a, kP, 1571))
        K0 = F(319, 1000) if pi else F(1001, 1000)
        r = (K0 + F(2, 1000)) if deg == 1 else 2 * K0 + F(5, 1000)   # rp1_err, rp3_err, rp4_err
        kl = F(318309, 1000000) if pi else F(1)
        # E0, E1 relative to kappa, in units of 2^-53
        rel = [(r + (F(e) / 2**U + F(1, 2**60)) * 2**53) / kl for e in (e0, e1)]
        E = [F(int(x * 100) + 1, 100) for x in rel]
        lim = F(64) if step is None else F(2**28) if bits == 32 else F(2**step)
        assert F(1002, 1000) * E[0] + F(21, 10) <= lim and F(137, 1000) * E[1] + F(68, 10) <= lim, (func, step)
        print(f'{mod}: degree {deg}, kernel within '
              f'{float(max(F(1002, 1000) * E[0] + F(21, 10), F(137, 1000) * E[1] + F(68, 10))):.4g} * 2^-53')
        ns, leaf = mod.rsplit('.', 1)
        rows = 'Mathri.Atanpi.F32.CR.Atan2Row' if pi else 'Mathri.Atan2.F32.CR.Row'
        name = f'{func}_p{step}'
        kappa = '1 / Real.pi' if pi else '1'
        num = lambda x: str(x.numerator) if x.denominator == 1 else f'{x.numerator} / {x.denominator}'
        args = ' '.join(ks)
        cs = ', '.join(f'a{i}' for i in range(deg + 1))
        klkh = f'{rows}.kl {rows}.kh' if pi else '1 1'
        bnds = '\n'.join(f'      (by unfold a{i}; norm_num)' + (' (by norm_num)' if i == 0 else '')
                         for i in range(deg + 1))
        klle = (f'(κ := 1 / Real.pi) (kl := {rows}.kl) (kh := {rows}.kh)\n'
                f'    (r := {num(r)} / 2 ^ 53) {rows}.kl_le {rows}.le_kh' if pi else
                f'(r := {num(r)} / 2 ^ 53) (by norm_num) (by norm_num)')
        klnum = f'(by unfold {rows}.kl; norm_num)' if pi else '(by norm_num)'
        spec = ('' if not pi else f'\nprivate theorem atan2pi_eq (y x : ℝ) : 1 / Real.pi * Mathri.Real.atan2R y x = '
                'atan2piR y x := by\n  unfold atan2piR; rw [one_div_mul_eq_div]\n')
        fam = 'Atanpi' if pi else 'Atan2'
        ulp0 = 'rw [zpow_zero, one_mul]; ' if bits == 32 else ''
        eq = 'rw [atan2pi_eq] at h2' if pi else 'rw [one_mul] at h2'
        slow_ends = 'ends_of_slow' if bits == 32 else 'ends_of_slow64'
        fnname = f'rowFn{bits}'
        stp = f' {step}' if bits == 64 else ''
        acc = 'Faithful' if step == 0 else f'Within `2^{step}` ulp' if step else ''
        extra = ''
        if func == 'atan2f':
            extra = f'''
/-- `{name}`, with `mathri_atan2f_p0_rows` outside round-to-nearest, keeps its promise in every
mode. -/
theorem {name}_any (m : Mathri.IR.Mode) :
    Atan2Spec32 ({name}.fn.runAlt Mathri.Atan2.F32.P0.RowAny.certified.fn m) {step} :=
  atan2f_alt {name} Mathri.Atan2.F32.P0.RowAny.certified Mathri.Atan2.F32.P0.RowAny.any (by decide) m
'''
        dec = ' '.join(['(by decide +kernel)'] * (deg + 1))
        full = sdecl if not sdecl.startswith('P') else 'Mathri.' + fam + '.F64.' + sdecl
        slowarg = 'rest' if bits == 64 else f'{full}.fn "{cold}"'
        text = f'''/-
Generated by `tools/gen/atrig/gen_atan2_row_pn.py`; do not edit.

`mathri_{name}` with FMA, in scalar code (docs/{func}.md): the rows of `mathri_{'atan2pif' if pi else 'atan2f'}_cr`
with a polynomial of degree {deg} in `h²` and no rounding test (`Mathri.Atan2.Row.{fnname}`);
`{smod}`, {'inlined, for the far quotients' if bits == 64 else 'called as a cold function, outside their range'}. {acc}, with no axiom.
-/
module

public import {rows}.Rows
public import {smod}{chr(10) + 'public import Mathri.Atan2.F32.P0.RowAny' if func == 'atan2f' else ''}
public import Mathri.Atan2.Row.End{bits}
import Mathri.Atan2.F32.CR.Row.Spec

@[expose] public section

namespace {mod}

open Mathri.IR Mathri.Atan2 Mathri.Atan2.Row Mathri.F64{' Mathri.Atanpi' if pi else ''} FloatLib.Floats

/-- The coefficients, over `2^{P}`. -/
''' + ''.join(f'def a{i} : ℤ := {x}\n' for i, x in enumerate(a)) + f'''
private theorem c0 : polyG 1025 {P} {e0} {klkh}
    {kP} [{cs}] = true := by
  decide +kernel

private theorem c1 : polyG 1571 {P} {e1} {klkh}
    {kP} [{cs}] = true := by
  decide +kernel

/-- The polynomial, near `κ·arctan h/h`. -/
theorem poly (fm : Bool := true) : PolyP ({kappa}) (fun h => rp{deg} {args} (h * h) fm)
    ({num(E[0])} / 2 ^ 53) ({num(E[1])} / 2 ^ 53) :=
  polyP_of {klle}
    c0 c1 le_rfl
    (fun _ fh hh => (rp{deg}_err (K0 := {num(K0)}) {dec}
{bnds}
      fh hh).imp_right fun h => h.imp_right fun h => h.trans (by norm_num))
    (by norm_num) (by norm_num) {klnum} {klnum}
{spec}
/-- `mathri_{name}`. -/
def {name} : {CERT[func]} where
  fn := {fnname} {rows}.Data.K (rp{deg}IR {args})
    {slowarg} "mathri_{name}"
  p := {step}
  theorem_ := "{mod}.{name}"
  sound := by
    have h := {fnname}_close {rows}.tab (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (rp{deg}_ok {args}) poly{stp} (by norm_num) (by norm_num)
      (by norm_num) (by norm_num){' true' if bits == 64 else ''} (by norm_num) (by norm_num)
      {'rest_ok' if bits == 64 else slowarg} "mathri_{name}"
    obtain ⟨s1, s2⟩ := SLOW
    refine ⟨fun y x hy hx hy0 hx0 => ?_, {slow_ends} (fun y x => (h y x).imp id
      fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) s2⟩
    rcases h y x with h | ⟨-, -, -, -, h1, h2⟩
    · rw [h]; exact s1 y x hy hx hy0 hx0
    · {eq}; {ulp0}exact ⟨h1, h2⟩
{extra}
end {mod}
'''
        if bits == 64:
            c = 'wHalf64 wOne64' if pi else 'Mathri.Atan.wPI2h Mathri.Atan.wPIh'
            tn, tl = ('a2pTinyPn', 'a2pTailPn') if pi else ('a2Div', 'a2TailPn')
            text = text.replace(f'/-- `mathri_{name}`. -/\n', f'''/-- The far quotients: those of `{smod}`. -/
def rest : Exp Flat .f64 := farIR {c} {tn}IR {full}.fn.body "{name}_rest"

private theorem rest_ok (y x : Binary64) : rest.eval (flatEnv y x) = {full}.fn.run y x :=
  farIR_atan2{'pi' if pi else ''} ({tn}IR_ok _) ({tl}{'IR' if pi else ''}_ok Mathri.Atan.F64.P3.AtanPoly.peB_eval _) _ _ y x

/-- `mathri_{name}`. -/
''')
            text = text.replace('public import Mathri.Atan2.Row.End64\n', 'public import Mathri.Atan2.Row.End64\n'
                                f"public import Mathri.{'Atanpi.F64.Atan2Far' if pi else 'Atan2.F64.Far'}\n")
        if step is None:
            head = text[text.index('open Mathri.IR'):text.index('/-- `mathri_')].rstrip()
            head = head[:head.index('\nprivate theorem atan2pi_eq')].rstrip() if pi else head
            text = f'''/-
Generated by `tools/gen/atrig/gen_atan2_row_pn.py`; do not edit.

The polynomial of the kernel of `mathri_{func}_in` (`Mathri.Atan2.Row.rowInFn32`): degree {deg} in `h²`.
-/
module

public import {rows}.Rows
public import Mathri.Atan2.Row.PolyFn

@[expose] public section

namespace {mod}

{head}

def pe {{Γ : List Ty}} : Exp (.f64 :: Γ) .f64 := rp{deg}IR {args}

def pf : Binary64 → Binary64 := rp{deg} {args}

theorem pe_ok : PolyFnOK pe pf := rp{deg}_ok {args}

end {mod}
'''
        full = sdecl if not sdecl.startswith('P') else 'Mathri.' + fam + '.F64.' + sdecl
        if step is None:
            slow = ''
        elif step == 6:
            weak = 'atan2Promise_weaken' if not pi else 'atan2piPromise_weaken'
            slow = f'{weak} (f := {full}.fn) (a := .p {3 if not pi else 4}) (b := .p 6) {full}.sound (by decide)'
        else:
            slow = f'{full}.sound'
        text = text.replace('SLOW', slow)
        put(mod, text)
    for p in NOFMA:
        nofma(*p, fits.get(('pi' in p[3], p[5])))


if __name__ == '__main__':
    main()
