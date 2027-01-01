#!/usr/bin/env python3
"""Print the C of a few registration modules only, without building every special function.

    tools/runcap.py python3 tools/mini_emit.py DIR FUNC...

FUNC names modules `Mathri.Registry.Special.<FUNC>` (each defines `Mathri.Registry.<func>Entries : Entries`, FUNC
with its first letter in lower case). They are built, and `MathriEmitSpecial.lean` runs on them alone, with every
check of the printer but that of the public names in `abi/`. DIR gets the library (a copy of the C of `c/`)
and beside it, in `special/` and `mathri_special.h`, these functions alone: never `c/` itself.
"""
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
    mods = [f'Mathri.Registry.Special.{f}' for f in funcs]
    subprocess.run(['lake', 'build', 'Mathri.Emit.Library', 'Mathri.Registry.Tables', *mods], cwd=ROOT, check=True)
    s = (ROOT / 'MathriEmitSpecial.lean').read_text(encoding='utf-8')
    ents = ', '.join(f'Registry.{f[0].lower()}{f[1:]}Entries' for f in funcs)
    for a, b in (('import Mathri.Registry.Special\n', ''.join(f'import {m}\n' for m in mods)),
                 ('  reg := Registry.special\n', f'  reg := .join [{ents}]\n  abi := false\n')):
        if s.count(a) != 1:
            sys.exit(f'mini_emit: not once in MathriEmitSpecial.lean: {a}')
        s = s.replace(a, b)
    out.mkdir(parents=True, exist_ok=True)
    for p in (ROOT / 'c').rglob('*.[ch]'):
        r = p.relative_to(ROOT / 'c')
        if r.parts[0] in ('build', 'complex', 'special') or r.name in ('mathri_special.h', 'mathri_complex.h',
                                                                       'complex_internal.h'):
            continue
        q = out / r
        # the same files keep their time, for tools/check_ext.py
        if not q.exists() or q.read_bytes() != p.read_bytes():
            q.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy(p, q)
    # its own for every DIR: several may run at once
    f = ROOT / 'build' / f'MiniEmit-{out.name}.lean'
    f.parent.mkdir(exist_ok=True)
    f.write_text(s, encoding='utf-8')
    subprocess.run(['lake', 'env', 'lean', '--run', str(f), str(out)], cwd=ROOT, check=True)


main()
