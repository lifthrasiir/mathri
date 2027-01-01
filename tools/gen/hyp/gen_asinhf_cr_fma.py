#!/usr/bin/env python3
"""Write `Mathri/Asinh/F32/CR/CellPoly/FmaInst.lean`: the instances of the one-polynomial
`mathri_asinhf_cr`, `mathri_acoshf_cr` and `mathri_atanhf_cr` with FMA in the logarithm
(`Mathri.Asinh.cpLogFM`; docs/asinhf.md, "CellPoly").

The words (coefficients and tables) are those of `Mathri.Asinh.F32.CR.CellPoly.Inst` (read from the
same C, `tools/cellpoly/generated/<f>.c`, by `gen_asinhf_cr.parse`), and so are their checks
(`<f>_poly`, `<f>_words`, reused). What changes is the kernel's result at the inputs the axiom
lists (`Mathri.TMD.<f>CellNear`): this script evaluates the kernel with FMA in the six modes
(`Mathri.CellPoly.modeIx`) by an exact emulation of the model (`cpKerAsF`, `cpKerAcF`,
`cpKerAtF`). A listed input whose six results all lie strictly inside its listed cell is evaluated
(`cpEvalRun`, checked by the kernel with `float_decide`); any other is an exception, returning the
middle of its cell, with a new perfect hash (`tools/gen/common/exhash.py`).

    python3 tools/gen/hyp/gen_asinhf_cr_fma.py     # writes Mathri/Asinh/F32/CR/CellPoly/FmaInst.lean
"""
import math
import os
import re
import struct
from fractions import Fraction as F

import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
from leanmod import as_module
from exhash import find as exhash
import gen_asinhf_cr as G

ROOT = G.ROOT
OUT = os.path.join(ROOT, 'Mathri', 'Asinh', 'F32', 'CR', 'CellPoly', 'FmaInst.lean')
TMD = os.path.join(ROOT, 'Mathri', 'Asinh', 'F32', 'CR', 'CellPoly', 'TMD.lean')

FUNCS = [
    # (C name, kernel, Fn constructor, kind)
    ('asinhf', 'cpKerAsF', 'cpAsinhFFn', 'Asinh'),
    ('acoshf', 'cpKerAcF', 'cpAcoshFFn', 'Acosh'),
    ('atanhf', 'cpKerAtF', 'cpAtanhFFn', 'Atanh'),
]

MODES = ['RN', 'RA', 'RD', 'RU', 'RZ', 'AW']  # `Mathri.CellPoly.modeIx`


def word(q: F) -> int:
    d = float(q)
    assert F(d) == q, q
    return struct.unpack('<Q', struct.pack('<d', d))[0]


def f64(w: int) -> F:
    return F(struct.unpack('<d', struct.pack('<Q', w))[0])


def f32(w: int) -> F:
    return F(struct.unpack('<f', struct.pack('<I', w))[0])


def rint(n: F, s: int, m: str) -> int:
    """`n ≥ 0` (scaled magnitude) to an integer in the mode `m`, `s` the sign of the value."""
    lo = n.numerator // n.denominator
    fr = n - lo
    if fr == 0:
        return lo
    if m == 'RN':
        return lo + 1 if fr > F(1, 2) or (fr == F(1, 2) and lo % 2 == 1) else lo
    if m == 'RA':
        return lo + 1 if fr >= F(1, 2) else lo
    if m == 'RZ':
        return lo
    if m == 'AW':
        return lo + 1
    if m == 'RD':
        return lo if s > 0 else lo + 1
    if m == 'RU':
        return lo + 1 if s > 0 else lo
    raise ValueError(m)


def expo(a: F) -> int:
    e = a.numerator.bit_length() - a.denominator.bit_length()
    if F(2) ** e > a:
        e -= 1
    assert F(2) ** e <= a < F(2) ** (e + 1)
    return e


def rnd(q: F, m: str) -> F:
    """`q` rounded to binary64 in the mode `m` (normal range: the kernel stays in it)."""
    if q == 0:
        return q
    s = -1 if q < 0 else 1
    a = abs(q)
    e = expo(a)
    assert -1022 <= e <= 1023, q
    u = F(2) ** (e - 52)
    return s * rint(a / u, s, m) * u


def rsqrt(q: F, m: str) -> F:
    """`√q` rounded to binary64 in the mode `m`, `q > 0`."""
    e = expo(q) // 2 - 1          # 2^e ≤ √q
    while F(2) ** (2 * (e + 1)) <= q:
        e += 1
    u = F(2) ** (e - 52)
    t = q / (u * u)               # (√q/u)², √q/u in [2^52, 2^53)
    n = math.isqrt(t.numerator // t.denominator)
    if F(n * n) == t:
        return n * u
    # n < √t < n + 1: away from n by `rint` on a value strictly between, the half compared exactly
    half = F(2 * n + 1, 2)
    if half * half == t:
        fr = half
    elif half * half < t:
        fr = n + F(3, 4)
    else:
        fr = n + F(1, 4)
    return rint(fr, 1, m) * u


MASK_T = 0xffffe00000000000


def log_f(W, u: F, m: str, fma_: bool = True) -> F:
    """`cpLogFM m W u` (`cpLogM` with `fma_` false)."""
    add = lambda a, b: rnd(a + b, m)
    sub = lambda a, b: rnd(a - b, m)
    mul = lambda a, b: rnd(a * b, m)
    fma = lambda a, b, c: rnd(a * b + c, m)
    v = add(F(1), u)
    vb = word(v)
    T = f64(vb & MASK_T)
    sc = f64(((2046 - (vb >> 52)) % 2 ** 64) << 52 & (2 ** 64 - 1))
    j = (vb >> 45) & 127
    r = mul(mul(sub(u, sub(T, F(1))), sc), W['it'][j])
    kd = sub(F(vb >> 52), F(1023))
    c = W['coeffs']
    r2 = mul(r, r)
    r4 = mul(r2, r2)
    if not fma_:
        q = mul(r2, add(add(add(c[0], mul(r, c[1])), mul(r2, add(c[2], mul(r, c[3])))),
                        mul(r4, add(c[4], mul(r, c[5])))))
        return add(add(mul(kd, W['l2h']), W['lh'][j]), add(add(mul(kd, W['l2l']), W['ll'][j]), add(r, q)))
    s = fma(r2, fma(r4, fma(r, c[5], c[4]), fma(r2, fma(r, c[3], c[2]), fma(r, c[1], c[0]))), r)
    return add(fma(kd, W['l2h'], W['lh'][j]), add(fma(kd, W['l2l'], W['ll'][j]), s))


def kernel(kind: str, W, ax: int, m: str, fma_: bool = True) -> F:
    add = lambda a, b: rnd(a + b, m)
    sub = lambda a, b: rnd(a - b, m)
    mul = lambda a, b: rnd(a * b, m)
    div = lambda a, b: rnd(a / b, m)
    a = f32(ax)
    if kind == 'asinhf':
        u = add(a, div(mul(a, a), add(F(1), rsqrt(add(F(1), mul(a, a)), m))))
        return log_f(W, u, m, fma_)
    if kind == 'acoshf':
        t = sub(a, F(1))
        u = add(t, rsqrt(mul(t, add(t, F(2))), m))
        return log_f(W, u, m, fma_)
    u = div(add(a, a), sub(F(1), a))
    return mul(log_f(W, u, m, fma_), F(1, 2))


def g25(n: int) -> F:
    if n < 2 ** 24:
        return n * F(2) ** -150
    return (2 ** 24 + n % 2 ** 24) * F(2) ** (n // 2 ** 24 - 151)


MAXR = F(16777215) * F(2) ** 104


def in_cell(n: int, y: F) -> bool:
    return 0 < y and g25(n) < y < g25(n + 1) and y <= MAXR


def near_list(name: str) -> list:
    t = open(TMD, encoding='utf-8').read()
    a = t.index(f'-- BEGIN {name}')
    b = t.index(f'-- END {name}')
    return [(int(w, 16), int(n)) for w, n in re.findall(r'\((0x[0-9a-f]+), (\d+)\)', t[a:b])]


def check_emulation(kind: str, W, d) -> None:
    """The emulation without FMA (`cpLogM`) reproduces the words of the C header at its evaluated
    inputs in the six modes: a check of `rnd`, `rsqrt` and the bit fields."""
    for e in d['ev']:
        ys = [word(kernel(kind, W, e[0], m, False)) for m in MODES]
        assert ys == e[1:], (kind, hex(e[0]), [hex(y) for y in ys], [hex(y) for y in e[1:]])


def main():
    out = ['/-\nGenerated by tools/gen/hyp/gen_asinhf_cr_fma.py: do not edit; rerun the script.',
           '',
           'The instances of the one-polynomial `mathri_asinhf_cr`, `mathri_acoshf_cr` and',
           '`mathri_atanhf_cr` with FMA in the logarithm (`Mathri.Asinh.cpLogFM`; docs/asinhf.md,',
           '"CellPoly"): the words of `Mathri.Asinh.F32.CR.CellPoly.Inst` and their checks, the exceptions',
           'and perfect hashes of the kernel with FMA, the checks of the exceptions and of the listed inputs',
           'that are no exception against the axioms `Mathri.TMD.<f>_cell`, and the theorems: `<f>_spec`,',
           'the rounding in every mode, and `<f>_cr`, the family\'s promise `.cr`.',
           '-/',
           'import Mathri.Asinh.F32.CR.CellPoly.Inst',
           'import Mathri.Asinh.F32.CR.CellPoly.FmaAsinhSpec',
           'import Mathri.Asinh.F32.CR.CellPoly.FmaAcoshSpec',
           'import Mathri.Asinh.F32.CR.CellPoly.FmaAtanhSpec',
           '',
           'namespace Mathri.Asinh.F32.CR.CellPoly.FmaInst',
           '',
           'open Mathri.Asinh Mathri.F64 Mathri.CellPoly',
           '']
    for cname, ker, mk, fam in FUNCS:
        d = G.parse(os.path.join(G.GEN, cname + '.c'))
        W = dict(coeffs=[F(x) for x in d['coeffs']], it=[F(x) for x in d['it']],
                 lh=[F(x) for x in d['lh']], ll=[F(x) for x in d['ll']], l2h=F(d['l2h']),
                 l2l=F(d['l2l']))
        check_emulation(cname, W, d)
        near = near_list(cname + 'CellNear')
        exc, ev = [], []
        for w, n in near:
            ys = [kernel(cname, W, w, m) for m in MODES]
            if all(in_cell(n, y) for y in ys):
                ev.append((w, [word(y) for y in ys]))
            else:
                z = (g25(n) + g25(n + 1)) / 2
                exc.append((w, word(z)))
        print(f'{cname}: {len(near)} listed, {len(exc)} exceptions (without FMA: {len(d["exc"])}), '
              f'{len(ev)} evaluated')
        pre = cname
        args = ' '.join(G.rat(F(x)) for x in d['coeffs'])
        out += [f'/-! ## `mathri_{cname}_cr` with FMA -/', '',
                f'/-- The exceptions of `mathri_{cname}_cr` with FMA: the word of `|x|` and that of the '
                'binary64 `z`. -/',
                f'def {pre}E : List (ℕ × ℕ) := [']
        out.append(',\n'.join('  (0x%08x, 0x%016x)' % p for p in exc) + ']')
        if exc:
            # the hash without FMA if it still separates the keys (the same tables in the C)
            mul, bits = d['hash']
            keys = [w for w, _ in exc]
            if len({((k * mul) & 0xFFFFFFFF) >> (32 - bits) for k in keys}) != len(keys):
                mul, bits = exhash(keys)
        else:
            mul, bits = 1, 1
        near_n = cname + 'CellNear'
        out += ['', '/-- The perfect hash of the exceptions. -/',
                'def %sH : Mathri.IR.ExHash := ⟨0x%08x#32, %d⟩' % (pre, mul, bits), '',
                'set_option maxRecDepth 100000 in',
                'theorem %s_hashOK : %sE ≠ [] → cpHashOK %sH %sE = true := %s' % (
                    pre, pre, pre, pre, 'fun _ => by decide +kernel' if exc else 'fun h => absurd rfl h'), '',
                'set_option maxRecDepth 100000 in',
                'theorem %s_excOK : cpExcOKS %sE Mathri.TMD.%s = true := by decide +kernel' % (pre, pre, near_n), '',
                '/-- The listed inputs that are no exception, with the words of the kernel\'s result in the',
                'six modes (`modeIx`). -/',
                'def %sEv : List (ℕ × List ℕ) := [' % pre]
        out.append(',\n'.join('  (0x%08x, [%s])' % (w, ', '.join('0x%016x' % y for y in ys))
                              for w, ys in ev) + ']')
        out += ['', 'set_option maxRecDepth 100000 in',
                'theorem %s_evalOK : cpEvalOK Mathri.TMD.%s %sEv = true := by decide +kernel' % (pre, near_n, pre), '',
                'set_option maxRecDepth 100000 in',
                'theorem %s_evalRun (m : Mathri.IR.Mode) : cpEvalRun m (%s m Inst.%sW) %sEv = true := by' % (pre, ker, pre, pre),
                '  cases m <;> float_decide [cpEvalRun, modeIx, %s, cpLogFM, cpRedM, cpSFM, cpTab, cpArgAsM,' % ker,
                '    cpArgAcM, cpArgAtM, cpAbs, extM, cvt64M, f64w, wOne64, wTwo64, wHalf64, w1023, wMaskT, Inst.%sW,' % pre,
                '    %sEv]' % pre, '',
                '/-- `mathri_%s_cr` with FMA. -/' % cname,
                'def %sFn : Mathri.IR.Fn1 := %s Inst.%sW %sE %sH "mathri_%s_cr"' % (pre, mk, pre, pre, pre, cname), '',
                'set_option maxRecDepth 100000 in',
                'theorem %s_cover : cpCover Mathri.TMD.%s (%sEv.map Prod.fst ++ %sE.map Prod.fst) = true := by'
                % (pre, near_n, pre, pre),
                '  decide +kernel', '',
                'theorem %s_ok : CPOK %s Inst.%sW %s %sE Mathri.TMD.%s %sEv where' % (pre, ker, pre, args, pre, near_n, pre),
                '  words := Inst.%s_words' % pre,
                '  poly := Inst.%s_poly' % pre,
                '  excOK := %s_excOK' % pre,
                '  evalOK := %s_evalOK' % pre,
                '  cover := %s_cover' % pre,
                '  run := %s_evalRun' % pre, '',
                '/-- **`mathri_%s_cr` with FMA rounds `%s` in every rounding mode**, under '
                '`Mathri.TMD.%s_cell`. -/' % (cname, fam.lower(), pre),
                'theorem %s_spec (m : Mathri.IR.Mode) : %sSpec32RM m (%sFn.runM m) :=' % (pre, fam, pre),
                '  %s_spec %s_ok Mathri.TMD.%s_cell %s_hashOK _ m' % (mk, pre, pre, pre), '',
                '/-- `mathri_%s_cr` with FMA in round-to-nearest, as the family promises. -/' % cname,
                'def %s_cr : Certified%sfCR where' % (pre, fam),
                '  fn := %sFn' % pre,
                '  theorem_ := "Mathri.Asinh.F32.CR.CellPoly.FmaInst.%s_cr"' % pre,
                '  sound := (funext %sFn.runM_nearest : %sFn.runM .nearest = %sFn.run) ▸' % (pre, pre, pre),
                '    %sSpec32CR_of_RM (%s_spec .nearest)' % (fam.lower(), pre), '']
    out.append('end Mathri.Asinh.F32.CR.CellPoly.FmaInst')
    text = '\n'.join(out) + '\n'
    with open(OUT, 'w') as f:
        f.write(as_module(text, lean=True))
    print('wrote', OUT)


if __name__ == '__main__':
    main()
