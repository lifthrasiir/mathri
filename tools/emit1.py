#!/usr/bin/env python3
"""Print single certified functions as C, without the Registry: for trying a program out before the
whole of mathri-emit (11 minutes, every family built) can run.

Usage: tools/emit1.py [-o OUT.c] [--prefix mathri_new_] [--lanes 2,4,8] MODULE[,MODULE...] DECL [DECL...]

Each MODULE is built and imported; each DECL is a certified function (a structure with a field `fn`) or an
`IR.Fn…` itself. `mathri_<name>` is printed as `<prefix><name>` (default `mathri_new_`; the library's
programs are `mathri_impl_<name>` with -DMATHRI_IMPLS=1), and with --lanes the SPMD versions too, as
`<prefix><name>_x<L>`. Without FMA pass a decl of an FMA-free program: nothing here chooses.
--any drops the rounding-mode guard, as mathri-emit does for the programs proved in every mode.
Compile the output with the flags of c/Makefile and -Ic.
"""
import argparse
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
RUNCAP = [sys.executable, str(ROOT / 'tools' / 'runcap.py')]
KINDS = {'Fn1': 'fn1', 'Fn1D': 'fn1d', 'Fn2': 'fn2', 'Fn2D': 'fn2d', 'Fn2N': 'fn2n', 'Fn2ND': 'fn2nd',
         'Fn1I': 'fn1i', 'Fn2I': 'fn2i', 'Fn2NI': 'fn2ni', 'Fn2NDI': 'fn2ndi', 'Fn2DI': 'fn2di',
         'Fn1DI': 'fn1di'}


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('-o', '--out')
    ap.add_argument('--prefix', default='mathri_new_')
    ap.add_argument('--lanes', default='')
    ap.add_argument('--any', action='store_true')
    ap.add_argument('module')
    ap.add_argument('decl', nargs='+')
    a = ap.parse_args()
    mods = a.module.split(',')
    lanes = [int(x) for x in a.lanes.split(',') if x]
    r = subprocess.run(RUNCAP + ['lake', 'build', *mods, 'Mathri.Emit.CVec'], cwd=ROOT,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if r.returncode:
        sys.exit(r.stdout)
    src = ['import Mathri.Emit.CVec', *(f'import {m}' for m in mods), 'open Mathri.IR Mathri.Emit', '',
           'class P (F : Type) where',
           '  s : String → F → Funs → Except String (Printed × Funs)',
           '  v : String → Nat → F → Funs → Except String (Printed × Funs)']
    for k, f in KINDS.items():
        src += [f'instance : P {k} := ⟨fun n f fs => {f} {{ f with name := n }} fs, '
                f'fun n L f fs => Vec.{f} L {{ f with name := n }} fs⟩']
    src += ['class N (F : Type) where nm : F → String'] + [f'instance : N {k} := ⟨(·.name)⟩' for k in KINDS]
    src += ['def go {F : Type} [P F] [N F] (f : F) (fs : Funs) : IO Funs := do',
            f'  let n := "{a.prefix}" ++ ((N.nm f).drop 7).toString',
            '  let mut fs := fs',
            '  match P.s n f fs with',
            '  | .error e => throw (IO.userError e)',
            '  | .ok (p, g) => IO.println (p.helpers ++ p.defn); fs := g',
            f'  for L in ({lanes} : List Nat) do',
            '    match P.v n L f fs with',
            '    | .error e => throw (IO.userError e)',
            '    | .ok (p, g) => IO.println (p.helpers ++ p.defn); fs := g',
            '  return fs',
            '#eval show IO Unit from do', '  let mut fs : Funs := #[]']
    for d in a.decl:
        src += [f'  fs ← go ({d}) fs' if d.startswith('(') else f'  fs ← go (show _ from {d}.fn) fs']
    with tempfile.NamedTemporaryFile('w', suffix='.lean', delete=False) as t:
        t.write('\n'.join(src) + '\n')
    r = subprocess.run(RUNCAP + ['lake', 'env', 'lean', '-M', '8000', t.name], cwd=ROOT,
                       stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    Path(t.name).unlink()
    if r.returncode or ': error' in r.stdout[:400]:
        sys.exit(r.stdout[-4000:] + r.stderr)
    # internal.h declares the library's tables, shared functions and structures under the same names
    body = r.stdout.replace('mathri_tab_', a.prefix + 'tab_')
    shared = set(re.findall(r'\b(mathri_\w+)\(', (ROOT / 'c' / 'internal.h').read_text()))
    for h in (ROOT / 'c' / 'inline').glob('*.h'):
        shared |= set(re.findall(r'\b(mathri_\w+)\(', h.read_text()))
    for n in set(re.findall(r'^static .*?\b(mathri_\w+)\(', body, re.M)) & shared:
        body = re.sub(rf'\b{n}(_r)?\b', lambda m: a.prefix + m.group(0)[7:], body)
    if a.any:
        body = re.sub(r'^\s*MATHRI_RM_\w+\(.*\);?\n', '', body, flags=re.M)
    lib = set(re.findall(r'\bstruct (mathri_\w+)', (ROOT / 'c' / 'internal.h').read_text()))
    for n in set(re.findall(r'\bstruct (mathri_\w+)', body)) & lib:
        body = re.sub(rf'\b{n}\b', a.prefix + n[7:], body)
    text = '#include "internal.h"\n\n' + body
    if a.out:
        Path(a.out).write_text(text)
    else:
        print(text)


if __name__ == '__main__':
    main()
