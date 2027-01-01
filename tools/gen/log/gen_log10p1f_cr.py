#!/usr/bin/env python3
"""Write the binary32 `log10p1` instances (docs/log10p1f.md):

* the list `log10p1fCellNear` of `Mathri/Log10p1/F32/CR/TMD.lean`, between its markers, from the
  output of `tools/tmd/tmd_log10p1f_cell.c 3 50` (NEAR, a file);
* `Mathri/Log10p1/F32/CR/Gen.lean`, `mathri_log10p1f_cr`: each listed input is evaluated (the
  kernel's binary64 result in the six modes, from `#eval` of `Mathri.Log10p1.l1KerIR` in Lean, lies
  strictly inside the listed cell in each) or an exception (the midpoint of the cell, which lies in
  it), with a perfect hash of the exceptions;
* `Mathri/Log10p1/F32/P0/Gen.lean`, `mathri_log10p1f_p0`.

Both programs run the logarithm of the CellPoly `atanhf` (its words `atanhfW`, checked by
`atanhf_words` and `atanhf_poly`). Nothing computed here is trusted: the kernel checks the hash,
the exceptions and the evaluated inputs against the axiom's list, and evaluates the kernel in each
mode (`cpEvalRun`, `float_decide`).

    cc -O2 -o tmd_log10p1f_cell tools/tmd/tmd_log10p1f_cell.c -lmpfr -lgmp -lpthread
    ./tmd_log10p1f_cell 3 50 > near.txt
    lake build Mathri.Log10p1.F32.Fn Mathri.Asinh.F32.CR.CellPoly.Inst
    python3 tools/gen/log/gen_log10p1f_cr.py near.txt
"""
import os
import random
import re
import struct
import subprocess
import sys
import tempfile
from fractions import Fraction as F
import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
from leanmod import as_module

ROOT = os.path.abspath(os.path.join(__file__, '../../../..'))
TMD = os.path.join(ROOT, 'Mathri', 'Log10p1', 'F32', 'CR', 'TMD.lean')
OUT_CR = os.path.join(ROOT, 'Mathri', 'Log10p1', 'F32', 'CR', 'Gen.lean')
OUT_P0 = os.path.join(ROOT, 'Mathri', 'Log10p1', 'F32', 'P0', 'Gen.lean')

# `atanhf_words` / `atanhf_poly` (Mathri.Asinh.F32.CR.CellPoly.Inst)
COEFFS = ('(-4503599627370497 / 9007199254740992 : ℚ) (3002399752296889 / 9007199254740992 : ℚ) '
          '(-2251800405170425 / 9007199254740992 : ℚ) (900808209089761 / 4503599627370496 : ℚ) '
          '(-6094942795006467 / 36028797018963968 : ℚ) (2319044301820717 / 9007199254740992 : ℚ)')
NMODES = 6  # Mathri.CellPoly.modeIx: nearest, nearestAway, down, up, towardZero, away
MAXR = F(16777215 * 2 ** 104)


def g25(n: int) -> F:
    if n < 2 ** 24:
        return F(n, 2 ** 150)
    e = n // 2 ** 24 - 151
    m = 2 ** 24 + n % 2 ** 24
    return F(m) * (F(2) ** e)


def dval(w: int) -> F:
    d = struct.unpack('<d', struct.pack('<Q', w))[0]
    return F(d)


def dword(q: F) -> int:
    d = float(q)
    assert F(d) == q, q
    return struct.unpack('<Q', struct.pack('<d', d))[0]


def read_near(path: str):
    txt = open(path).read()
    m = re.search(r'-- BEGIN log10p1fCellNear\n(.*?)-- END log10p1fCellNear\n', txt, re.S)
    body = m.group(0)
    near = [(int(a, 16), int(b)) for a, b in re.findall(r'\((0x[0-9a-f]+), (\d+)\)', m.group(1))]
    return body, near


def kernel_words(ws):
    """The kernel's word at each input word, in the six modes, from Lean."""
    src = ['import Mathri.IR.Mode', 'import Mathri.Log10p1.F32.Fn',
           'import Mathri.Asinh.F32.CR.CellPoly.Inst',
           'open Mathri.IR Mathri.Log10p1 FloatLib.Floats', '',
           'def ker (m : Mode) (w : Nat) : Nat :=',
           '  ExecFloat.Binary.toNatBits ((l1KerIR (Γ := []) '
           'Mathri.Asinh.F32.CR.CellPoly.Inst.atanhfW).evalM m',
           '    (fun w => ExecFloat.Binary.ofNatBits w)',
           '    (.cons (BitVec.ofNat 32 w) (.cons (sgnW (BitVec.ofNat 32 w)) .nil)))', '',
           'def ms : List Mode := [.nearest, .nearestAway, .down, .up, .towardZero, .away]',
           'def ws : List Nat := [%s]' % ', '.join('0x%08x' % w for w in ws), '',
           '#eval show IO Unit from do',
           '  for w in ws do',
           '    IO.println (String.intercalate " " ((w :: ms.map (fun m => ker m w)).map toString))']
    with tempfile.TemporaryDirectory() as d:
        p = os.path.join(d, 'Ker.lean')
        open(p, 'w').write('\n'.join(src) + '\n')
        out = subprocess.run([os.path.join(ROOT, 'tools', 'runcap.py'), 'lake', 'env', 'lean', '-M', '8000', p],
                             cwd=ROOT, capture_output=True, text=True)
    res = {}
    for line in out.stdout.splitlines():
        t = line.split()
        if len(t) == NMODES + 1 and t[0].isdigit():
            res[int(t[0])] = [int(x) for x in t[1:]]
    assert len(res) == len(ws), (out.stdout[-2000:], out.stderr[-2000:])
    return res


def in_cell(n: int, z: F) -> bool:
    return g25(n) < z < g25(n + 1) and z <= MAXR


def find_hash(keys):
    """A multiplier and a number of bits under which the keys fall into distinct slots."""
    if not keys:
        return 1, 1
    rng = random.Random(1)
    bits = max(1, (len(keys) - 1).bit_length())
    while True:
        for _ in range(200000):
            mul = rng.getrandbits(32) | 1
            slots = {((k * mul) & 0xffffffff) >> (32 - bits) for k in keys}
            if len(slots) == len(keys):
                return mul, bits
        bits += 1


def fmt_list(items, per):
    lines = []
    for i in range(0, len(items), per):
        lines.append('  ' + ', '.join(items[i:i + per]))
    return ',\n'.join(lines)


def write_tmd(body: str):
    s = open(TMD).read()
    s2 = re.sub(r'-- BEGIN log10p1fCellNear\n.*?-- END log10p1fCellNear\n', lambda _: body, s,
                flags=re.S)
    open(TMD, 'w').write(s2)


def write_cr(near, kw):
    ev, exc = [], []
    for w, n in near:
        ys = kw[w]
        if all(in_cell(n, dval(y)) for y in ys):
            ev.append((w, ys))
        else:
            exc.append((w, dword((g25(n) + g25(n + 1)) / 2)))
    mul, bits = find_hash([w for w, _ in exc])
    hdr = ['/-',
           'Generated by tools/gen/log/gen_log10p1f_cr.py: do not edit; rerun the script.',
           '',
           'The instance of the CellPoly `mathri_log10p1f_cr` (docs/log10p1f.md): the logarithm of the',
           'CellPoly `atanhf` (`atanhfW`), the exceptions and their perfect hash, the checks of the',
           'exceptions and of the listed inputs that are no exception against the axiom',
           '`Mathri.TMD.log10p1f_cell`, and the theorems: `log10p1f_spec`, the rounding in every mode',
           '(`Mathri.Log10p1.Log10p1Spec32RM`), and `log10p1f_cr`, the family\'s promise `.cr`.',
           '',
           '%d listed inputs: %d evaluated in the six modes, %d exceptions.' % (
               len(near), len(ev), len(exc)),
           '-/']
    body = ['namespace Mathri.Log10p1.F32.CR.Gen', '',
            'open Mathri.Asinh Mathri.F64 Mathri.CellPoly Mathri.Log10p1',
            'open Mathri.Asinh.F32.CR.CellPoly.Inst (atanhfW atanhf_words atanhf_poly)', '',
            '/-- The exceptions: the word of `x` and a binary64 in the cell of `|log10(1 + x)|`. -/',
            'def log10p1fE : List (ℕ × ℕ) := [']
    body += [fmt_list(['(0x%08x, 0x%016x)' % p for p in exc], 2), ']', '',
             '/-- The perfect hash of the exceptions. -/',
             'def log10p1fH : Mathri.IR.ExHash := ⟨0x%08x#32, %d⟩' % (mul, bits), '',
             'theorem log10p1f_hashOK : log10p1fE ≠ [] → cpHashOK log10p1fH log10p1fE = true := ' +
             ('fun _ => by decide +kernel' if exc else 'fun h => absurd rfl h'), '',
             'theorem log10p1f_excOK : cpExcOKS log10p1fE Mathri.TMD.log10p1fCellNear = true := by',
             '  decide +kernel', '',
             '/-- The listed inputs that are no exception, with the kernel\'s result in the six modes. -/',
             'def log10p1fEv : List (ℕ × List ℕ) := [']
    body += [',\n'.join('  (0x%08x, [%s])' % (w, ', '.join('0x%016x' % y for y in ys)) for w, ys in ev),
             ']', '',
             'theorem log10p1f_evalOK : cpEvalOK Mathri.TMD.log10p1fCellNear log10p1fEv = true := by',
             '  decide +kernel', '',
             'set_option maxRecDepth 100000 in',
             'theorem log10p1f_evalRun (m : Mathri.IR.Mode) :',
             '    cpEvalRun m (l1Ker m atanhfW) log10p1fEv = true := by',
             '  cases m <;> float_decide [cpEvalRun, modeIx, l1Ker, l1KerM, sgnW, cpLogM, cpRedM, cpPolyM,',
             '    cpTab, extM, cvt64M, f64w, wOne64, w1023, wMaskT, wC1, wC2, wC3, wC4, wTiny, atanhfW,',
             '    log10p1fEv]', '',
             'theorem log10p1f_cover : cpCover Mathri.TMD.log10p1fCellNear',
             '    (log10p1fEv.map Prod.fst ++ log10p1fE.map Prod.fst) = true := by',
             '  decide +kernel', '',
             'theorem log10p1f_ok : CPOK l1Ker atanhfW %s' % COEFFS,
             '    log10p1fE Mathri.TMD.log10p1fCellNear log10p1fEv where',
             '  words := atanhf_words',
             '  poly := atanhf_poly',
             '  excOK := log10p1f_excOK',
             '  evalOK := log10p1f_evalOK',
             '  cover := log10p1f_cover',
             '  run := log10p1f_evalRun', '',
             '/-- `mathri_log10p1f_cr`. -/',
             'def log10p1fFn : Mathri.IR.Fn1 :=',
             '  l1CrFn atanhfW log10p1fE log10p1fH "mathri_log10p1f_cr"', '',
             '/-- **`mathri_log10p1f_cr` rounds `log10(1 + x)` in every rounding mode**, under',
             '`Mathri.TMD.log10p1f_cell`. -/',
             'theorem log10p1f_spec (m : Mathri.IR.Mode) : Log10p1Spec32RM m (log10p1fFn.runM m) :=',
             '  l1CrFn_spec log10p1f_ok Mathri.TMD.log10p1f_cell log10p1f_hashOK _ m', '',
             '/-- `mathri_log10p1f_cr` in round-to-nearest, as the family promises. -/',
             'def log10p1f_cr : CertifiedLog10p1fCR where',
             '  fn := log10p1fFn',
             '  theorem_ := "Mathri.Log10p1.F32.CR.Gen.log10p1f_cr"',
             '  sound := (funext log10p1fFn.runM_nearest : log10p1fFn.runM .nearest = log10p1fFn.run) ▸',
             '    log10p1Spec32CR_of_RM (log10p1f_spec .nearest)', '',
             'end Mathri.Log10p1.F32.CR.Gen']
    imports = ['Mathri.Log10p1.F32.CR.Spec', 'Mathri.Log10p1.F32.CR.Nearest', 'Mathri.Log10p1.Promise',
               'Mathri.Asinh.F32.CR.CellPoly.Inst', 'Mathri.Asinh.F32.CR.CellPoly.Check']
    text = as_module('\n'.join(hdr) + '\n' + '\n'.join(['import ' + i for i in imports]) + '\n\n' +
                     '\n'.join(body) + '\n')
    open(OUT_CR, 'w').write(text)
    return len(ev), len(exc)


def write_p0():
    hdr = ['/-',
           'Generated by tools/gen/log/gen_log10p1f_cr.py: do not edit; rerun the script.',
           '',
           '`mathri_log10p1f_p0` (docs/log10p1f.md): the kernel of `mathri_log10p1f_cr` with the logarithm',
           'of the CellPoly `atanhf`, no exceptions and no exact cases, and the last rounding',
           '`Mathri.F32.rndBIR`: faithful in every rounding mode (`log10p1f_p0_any`).',
           '-/']
    body = ['namespace Mathri.Log10p1.F32.P0.Gen', '',
            'open Mathri.Asinh Mathri.Log10p1',
            'open Mathri.Asinh.F32.CR.CellPoly.Inst (atanhfW atanhf_words atanhf_poly)', '',
            '/-- `mathri_log10p1f_p0`. -/',
            'def log10p1fFn : Mathri.IR.Fn1 := l1P0Fn atanhfW "mathri_log10p1f_p0"', '',
            '/-- **`mathri_log10p1f_p0` is faithful in every rounding mode.** -/',
            'theorem log10p1f_p0_any (m : Mathri.IR.Mode) : Log10p1Spec32 (log10p1fFn.runM m) 0 :=',
            '  l1P0Fn_spec atanhf_words atanhf_poly _ m', '',
            '/-- `mathri_log10p1f_p0` in round-to-nearest. -/',
            'def log10p1f_p0 : CertifiedLog10p1f where',
            '  fn := log10p1fFn',
            '  p := 0',
            '  theorem_ := "Mathri.Log10p1.F32.P0.Gen.log10p1f_p0"',
            '  sound := (funext log10p1fFn.runM_nearest : log10p1fFn.runM .nearest = log10p1fFn.run) ▸',
            '    log10p1f_p0_any .nearest', '',
            'end Mathri.Log10p1.F32.P0.Gen']
    imports = ['Mathri.Log10p1.F32.P0.Spec', 'Mathri.Log10p1.Promise', 'Mathri.Asinh.F32.CR.CellPoly.Inst']
    text = as_module('\n'.join(hdr) + '\n' + '\n'.join(['import ' + i for i in imports]) + '\n\n' +
                     '\n'.join(body) + '\n')
    open(OUT_P0, 'w').write(text)


def main():
    body, near = read_near(sys.argv[1])
    write_tmd(body)
    kw = kernel_words([w for w, _ in near])
    nev, nexc = write_cr(near, kw)
    write_p0()
    print('listed %d: evaluated %d, exceptions %d' % (len(near), nev, nexc))


if __name__ == '__main__':
    main()
