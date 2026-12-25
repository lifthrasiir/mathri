#!/usr/bin/env python3
"""Print the C of a few registration modules only, without building every certified program.

    tools/leanw.py python3 tools/mini_emit.py DIR FUNC...

FUNC names modules `Mathri.Registry.Special.<FUNC>` (each defines `Mathri.Registry.<func>Entries : Entries`, FUNC
with its first letter in lower case). They are built, and `MathriEmit.lean` runs on them alone, in
the interpreter: every check of the printer applies, but that of `abi/exports.txt`. DIR gets a whole
library (the hand-written files are copied from `c/`): never `c/` itself.
"""
import re
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def main():
    if len(sys.argv) < 3:
        sys.exit(__doc__)
    out, funcs = Path(sys.argv[1]).resolve(), sys.argv[2:]
    if out == ROOT / 'c':
        sys.exit('mini_emit: DIR must not be c/')
    subprocess.run(['lake', 'build', 'Mathri.Emit.C', 'Mathri.Emit.CVec', 'Mathri.Registry.Base',
                    'Mathri.Promise.Alt64', 'Mathri.Promise.AltDir64',
                    *(f'Mathri.Registry.Special.{f}' for f in funcs)], cwd=ROOT, check=True)
    reg = (ROOT / 'Mathri/Registry.lean').read_text(encoding='utf-8')
    fields = re.findall(r'^  (\w+) : List \w+ := \[\]$',
                        (ROOT / 'Mathri/Registry/Base.lean').read_text(encoding='utf-8'), re.M)
    # every list of `Mathri.Registry`, with the entries of `funcs` alone
    defs = []
    for n, t in re.findall(r'^def (\w+) : List (\S+) :=', reg, re.M):
        if n in ('sinfDomain', 'cosfDomain'):
            continue
        defs.append(f'def {n} : List {t} := ' + (f'special.flatMap (·.{n})' if n in fields else '[]'))
    ents = ', '.join(f'{f[0].lower()}{f[1:]}Entries' for f in funcs)
    s = (ROOT / 'MathriEmit.lean').read_text(encoding='utf-8')
    s = s.replace('import Mathri.Registry\n', 'import Mathri.Registry.Base\n'
                  'import Mathri.Promise.Alt64\nimport Mathri.Promise.AltDir64\n' + ''.join(
        f'import Mathri.Registry.Special.{f}\n' for f in funcs), 1)
    s = s.replace('open Mathri Mathri.Emit\n', 'namespace Mathri.Registry\n'
                  f'def special : List Entries := [{ents}]\n' + '\n'.join(defs) +
                  '\nend Mathri.Registry\n\nopen Mathri Mathri.Emit\n', 1)
    # the work versions on a domain are of `sinf` and `cosf`
    s = re.sub(r'/-- [^/]*?-/\ndef prog(Sin|Cos)M .*?\n\n', '', s, flags=re.S)
    s = re.sub(r'^  progs := progs \+\+ \(Registry\.sinfDomain.*\n', '', s, flags=re.M)
    # the overflow test of `compoundn`, a program of its own
    s = re.sub(r'let withOver \(c : Code\) : Code := .*?(?=\n  return )', 'let withOver (c : Code) : Code := c',
               s, flags=re.S)
    s = s.replace('"abi/exports.txt"', '"abi/none"')
    for d in ('impl', 'shared', 'inline', 'table'):
        (out / d).mkdir(parents=True, exist_ok=True)
    for f in ('prelude.h', 'tables.h', 'shared/fail.c'):
        shutil.copy(ROOT / 'c' / f, out / f)
    f = ROOT / 'build' / 'MiniEmit.lean'
    f.parent.mkdir(exist_ok=True)
    f.write_text(s, encoding='utf-8')
    subprocess.run(['lake', 'env', 'lean', '--run', str(f), str(out)], cwd=ROOT, check=True)


main()
