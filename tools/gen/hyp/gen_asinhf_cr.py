#!/usr/bin/env python3
"""Write `Mathri/Asinh/F32/CR/CellPoly/Inst.lean`: the instances of the one-polynomial
`mathri_asinhf_cr`, `mathri_acoshf_cr` and `mathri_atanhf_cr` (docs/asinhf.md, "CellPoly"), from the
C that tools/cellpoly writes (`tools/cellpoly/generated/<f>.c`).

It reads from each C:

* the coefficients `c2 … c7` of `q = r²·((c2 + r·c3 + r²·(c4 + r·c5)) + r⁴·(c6 + r·c7))` (Estrin's scheme), the tables `IT`, `LH`, `LL` and the
  parts `L2H`, `L2L` of `log 2` (`Mathri.Asinh.CPWords`);
* the exceptions (`EK`, `EZ`, keyed on the word of `|x|`) and their perfect hash
  (`Mathri.IR.ExHash`: the multiplier and the bits of the C);
* the listed inputs of its header that are no exception, with the words of the kernel's result in
  the six modes (in the order of `Mathri.CellPoly.modeIx`).

Nothing read here is trusted: the kernel checks every word (`cpHashOK`, `cpExcOKS` and `cpEvalOK`
against the axiom's list, `cpEvalRun` by evaluation in each mode).

    python3 tools/gen/hyp/gen_asinhf_cr.py     # writes Mathri/Asinh/F32/CR/CellPoly/Inst.lean
"""
import os
import re
import struct
from fractions import Fraction as F
import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
from leanmod import as_module

ROOT = os.path.abspath(os.path.join(__file__, '../../../..'))
GEN = os.path.join(ROOT, 'tools', 'cellpoly', 'generated')
OUT = os.path.join(ROOT, 'Mathri', 'Asinh', 'F32', 'CR', 'CellPoly', 'Inst.lean')

FUNCS = [
    # (C name, Lean prefix, kernel, Fn constructor, axiom list, family name (`Asinh` …))
    ('asinhf', 'asinhf', 'cpKerAs', 'cpAsinhFn', 'asinhfCellNear', 'Asinh'),
    ('acoshf', 'acoshf', 'cpKerAc', 'cpAcoshFn', 'acoshfCellNear', 'Acosh'),
    ('atanhf', 'atanhf', 'cpKerAt', 'cpAtanhFn', 'atanhfCellNear', 'Atanh'),
]

HEX = r'-?0x[0-9a-f.]+p[+-]?\d+'


def word(d: float) -> int:
    return struct.unpack('<Q', struct.pack('<d', d))[0]


def table(c: str, name: str) -> list:
    m = re.search(r'_%s\[\d+\] = \{([^}]*)\}' % name, c)
    return [float.fromhex(t) for t in re.findall(HEX, m.group(1))]


def parse(path: str) -> dict:
    c = open(path).read()
    m = re.search(r'double pa = (%s) \+ r \* (%s), pb = (%s) \+ r \* (%s), '
                  r'pc = (%s) \+ r \* (%s);' % ((HEX,) * 6), c)
    coeffs = [float.fromhex(m.group(i)) for i in range(1, 7)]  # c2 … c7 (Estrin's scheme)
    assert len(coeffs) == 6, path
    l2h = float.fromhex(re.search(r'kd \* (%s) \+ mathri_cellpoly_\w+_LH' % HEX, c).group(1))
    l2l = float.fromhex(re.search(r'\(kd \* (%s) \+ mathri_cellpoly_\w+_LL' % HEX, c).group(1))
    d = dict(coeffs=coeffs, it=table(c, 'IT'), lh=table(c, 'LH'), ll=table(c, 'LL'), l2h=l2h, l2l=l2l)
    m = re.search(r'slot = \(w\*(0x[0-9a-f]+)\) >> (\d+)', c)
    if m:
        mul, bits = int(m.group(1), 16), 32 - int(m.group(2))
        ek = [int(t, 16) for t in re.findall(r'0x[0-9a-f]{8}\b', re.search(r'_EK\[\d+\] = \{([^}]*)\}', c).group(1))]
        ez = [float.fromhex(t) if 'p' in t else 0.0
              for t in re.findall(r'-?0x[0-9a-f.]+(?:p[+-]?\d+)?', re.search(r'_EZ\[\d+\] = \{([^}]*)\}', c).group(1))]
        assert len(ek) == len(ez) == 1 << bits, path
        d['exc'] = sorted((k, word(z)) for k, z in zip(ek, ez) if k != 0)
        d['hash'] = (mul, bits)
    else:
        d['exc'], d['hash'] = [], (1, 1)
    hdr = re.search(r'inside the listed cell.*?\n(.*?) \*/', c, re.S).group(1)
    d['ev'] = [[int(t, 16) for t in l.split()[1:]] for l in hdr.splitlines() if l.strip().startswith('*   0x')]
    return d


def rat(q: F) -> str:
    return '(%d / %d : ℚ)' % (q.numerator, q.denominator)


def poly_proof(pre: str, c: list) -> list:
    """`CPPolyOK` for the coefficients `c` (c2 … c7): `P(r) - (T(r) - r) = r·H(r)` (`ring`), and
    `|H(r)| ≤ 2^-52` by `interval`, `T` the Taylor polynomial of degree 14 of `log(1 + r)`."""
    q = [F(x) for x in c]
    a = {k: q[k - 1] - F((-1) ** k, k + 1) for k in range(1, 7)}
    a.update({k: -F((-1) ** k, k + 1) for k in range(7, 14)})
    h = None
    for k in range(13, 0, -1):
        t = '(%d / %d : ℝ)' % (a[k].numerator, a[k].denominator)
        h = 'r * %s' % t if h is None else 'r * (%s + %s)' % (t, h)
    args = ' '.join(rat(x) for x in q)
    reals = ' '.join('((%s : ℚ) : ℝ)' % rat(x)[1:-5] for x in q)
    return ['set_option maxHeartbeats 4000000 in',
            'theorem %s_poly : CPPolyOK %s := by' % (pre, args),
            '  intro r hr',
            '  have e : cpPolyR %s r - (cpLogT r - r) = r * (%s) := by' % (reals, h),
            '    simp only [cpPolyR, cpLogT, Finset.sum_range_succ, Finset.sum_range_zero]',
            '    push_cast',
            '    ring',
            '  have hH : |%s| ≤ 1 / 2 ^ 52 := by' % h,
            '    interval (depth := 10) (precision := 128)',
            '  rw [e, abs_mul]',
            '  calc |r| * _ ≤ |r| * (1 / 2 ^ 52) := mul_le_mul_of_nonneg_left hH (abs_nonneg r)',
            '    _ = |r| / 2 ^ 52 := by ring',
            '']


def words(ws: list) -> str:
    rows = [', '.join('0x%016x#64' % word(w) for w in ws[i:i + 4]) for i in range(0, len(ws), 4)]
    return '[\n    ' + ',\n    '.join(rows) + ']'


def main():
    out = ['/-\nGenerated by tools/gen/hyp/gen_asinhf_cr.py from tools/cellpoly/generated/{asinhf,acoshf,atanhf}.c:',
           'do not edit; rerun the script.',
           '',
           'The instances of the one-polynomial `mathri_asinhf_cr`, `mathri_acoshf_cr` and',
           '`mathri_atanhf_cr` (docs/asinhf.md, "CellPoly"): their words, exceptions and perfect hashes,',
           'the checks of the tables, of the exceptions and of the listed inputs that are no exception,',
           'against the axioms `Mathri.TMD.<f>_cell`, and the theorems: `<f>_spec`, the rounding in every',
           'mode (`Mathri.Asinh.AsinhSpec32RM` and the like), and `<f>_cr`, the family\'s promise `.cr`.',
           '-/',
           'import Mathri.Asinh.F32.CR.CellPoly.Fn',
           'import Mathri.Asinh.F32.CR.CellPoly.Check',
           'import Mathri.Asinh.F32.CR.CellPoly.TMD',
           'import Mathri.Asinh.F32.CR.CellPoly.Poly',
           'import Mathri.Asinh.F32.CR.CellPoly.AsinhSpec',
           'import Mathri.Asinh.F32.CR.CellPoly.AcoshSpec',
           'import Mathri.Asinh.F32.CR.CellPoly.AtanhSpec',
           'import Mathri.Asinh.F32.CR.CellPoly.Nearest',
           'import FloatLib.Tactic.Interval',
           '',
           'namespace Mathri.Asinh.F32.CR.CellPoly.Inst',
           '',
           'open Mathri.Asinh Mathri.F64 Mathri.CellPoly',
           '']
    only = os.environ.get('ONLY')  # e.g. 'acoshf,atanhf', for a test (the module lacks the others)
    for cname, pre, ker, mk, near, fam in FUNCS:
        if only and cname not in only.split(','):
            continue
        d = parse(os.path.join(GEN, cname + '.c'))
        c = d['coeffs']
        out += ['/-! ## `mathri_%s_cr` -/' % cname, '',
                '/-- The words of `mathri_%s_cr`. -/' % cname,
                'def %sW : CPWords where' % pre]
        for k in range(6):
            out.append('  wC%d := 0x%016x' % (k + 2, word(c[k])))
        out += ['  IT := ' + words(d['it']), '  LH := ' + words(d['lh']), '  LL := ' + words(d['ll']),
                '  wL2H := 0x%016x' % word(d['l2h']), '  wL2L := 0x%016x' % word(d['l2l']), '']
        out += poly_proof(pre, c)
        out += ['/-- The exceptions of `mathri_%s_cr`: the word of `|x|` and that of the binary64 `z`. -/' % cname,
                'def %sE : List (ℕ × ℕ) := [' % pre]
        out.append(',\n'.join('  (0x%08x, 0x%016x)' % p for p in d['exc']) + ']')
        mul, bits = d['hash']
        out += ['', '/-- The perfect hash of the exceptions. -/',
                'def %sH : Mathri.IR.ExHash := ⟨0x%08x#32, %d⟩' % (pre, mul, bits), '',
                'set_option maxRecDepth 100000 in',
                'theorem %s_hashOK : %sE ≠ [] → cpHashOK %sH %sE = true := %s' % (
                    pre, pre, pre, pre, 'fun _ => by decide +kernel' if d['exc'] else 'fun h => absurd rfl h'), '',
                'set_option maxRecDepth 100000 in',
                'theorem %s_excOK : cpExcOKS %sE Mathri.TMD.%s = true := by decide +kernel' % (pre, pre, near), '',
                '/-- The listed inputs that are no exception, with the words of the kernel\'s result in the',
                'six modes (`modeIx`). -/',
                'def %sEv : List (ℕ × List ℕ) := [' % pre]
        out.append(',\n'.join('  (0x%08x, [%s])' % (e[0], ', '.join('0x%016x' % y for y in e[1:]))
                              for e in d['ev']) + ']')
        out += ['', 'set_option maxRecDepth 100000 in',
                'theorem %s_evalOK : cpEvalOK Mathri.TMD.%s %sEv = true := by decide +kernel' % (pre, near, pre), '',
                'set_option maxRecDepth 100000 in',
                'theorem %s_evalRun (m : Mathri.IR.Mode) : cpEvalRun m (%s m %sW) %sEv = true := by' % (pre, ker, pre, pre),
                '  cases m <;> float_decide [cpEvalRun, modeIx, %s, cpLogM, cpRedM, cpPolyM, cpTab, cpArgAsM,' % ker,
                '    cpArgAcM, cpArgAtM, cpAbs, extM, cvt64M, f64w, wOne64, wTwo64, wHalf64, w1023, wMaskT, %sW,' % pre,
                '    %sEv]' % pre, '',
                '/-- `mathri_%s_cr`. -/' % cname,
                'def %sFn : Mathri.IR.Fn1 := %s %sW %sE %sH "mathri_%s_cr"' % (pre, mk, pre, pre, pre, cname), '']
        args = ' '.join(rat(F(x)) for x in c)
        out += ['set_option maxRecDepth 100000 in',
                'theorem %s_words : cpWordsOK %sW %s = true := by decide +kernel' % (pre, pre, args), '',
                'set_option maxRecDepth 100000 in',
                'theorem %s_cover : cpCover Mathri.TMD.%s (%sEv.map Prod.fst ++ %sE.map Prod.fst) = true := by'
                % (pre, near, pre, pre),
                '  decide +kernel', '',
                'theorem %s_ok : CPOK %s %sW %s %sE Mathri.TMD.%s %sEv where' % (pre, ker, pre, args, pre, near, pre),
                '  words := %s_words' % pre,
                '  poly := %s_poly' % pre,
                '  excOK := %s_excOK' % pre,
                '  evalOK := %s_evalOK' % pre,
                '  cover := %s_cover' % pre,
                '  run := %s_evalRun' % pre, '',
                '/-- **`mathri_%s_cr` rounds `%s` in every rounding mode**, under `Mathri.TMD.%s_cell`. -/'
                % (cname, fam.lower(), pre),
                'theorem %s_spec (m : Mathri.IR.Mode) : %sSpec32RM m (%sFn.runM m) :=' % (pre, fam, pre),
                '  %s_spec %s_ok Mathri.TMD.%s_cell %s_hashOK _ m' % (mk, pre, pre, pre), '',
                '/-- `mathri_%s_cr` in round-to-nearest, as the family promises. -/' % cname,
                'def %s_cr : Certified%sfCR where' % (pre, fam),
                '  fn := %sFn' % pre,
                '  theorem_ := "Mathri.Asinh.F32.CR.CellPoly.Inst.%s_cr"' % pre,
                '  sound := (funext %sFn.runM_nearest : %sFn.runM .nearest = %sFn.run) ▸' % (pre, pre, pre),
                '    %sSpec32CR_of_RM (%s_spec .nearest)' % (fam.lower(), pre), '']
    out.append('end Mathri.Asinh.F32.CR.CellPoly.Inst')
    text = '\n'.join(out) + '\n'
    with open(OUT, 'w') as f:
        f.write(as_module(text, lean=True, private_imports=r'FloatLib\.Tactic\.Interval'))
    print('wrote', OUT)


if __name__ == '__main__':
    main()
