"""Values of Lean expressions, for generators that write them out as literals (which a `decide +kernel` then proves, once for all uses)."""
import hashlib
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]


def values(exprs, modules, opens, cache):
    """What Lean prints for each of `exprs`, a line each. The `modules` have to be built. The answer is kept in the directory `cache` as long as the
    expressions and the sources of the `modules` stay the same: name every module of this repository whose definitions matter, not only the last."""
    src = ''.join(f'import {m}\n' for m in modules) + ''.join(f'open {n}\n' for n in opens)
    src += 'def main : IO Unit := do\n' + ''.join(f'  IO.println ((repr ({e})).pretty 1000000000)\n' for e in exprs) + '#eval main\n'
    h = hashlib.sha256(src.encode())
    for m in modules:
        h.update((ROOT / (m.replace('.', '/') + '.lean')).read_bytes())
    f = ROOT / cache / f'val-{h.hexdigest()[:16]}.txt'
    if not f.exists():
        f.parent.mkdir(parents=True, exist_ok=True)
        g = f.with_suffix('.lean')
        g.write_text(src, encoding='utf-8')
        out = subprocess.run([sys.executable, str(ROOT / 'tools/runcap.py'), 'lake', 'env', 'lean', str(g)], cwd=ROOT, check=True, stdout=subprocess.PIPE,
                             text=True, encoding='utf-8').stdout
        g.unlink()
        r = [l for l in out.splitlines() if not l.startswith('runcap:')]
        assert len(r) == len(exprs), out[:1000]
        f.write_text('\n'.join(r) + '\n', encoding='utf-8')
    return f.read_text(encoding='utf-8').splitlines()


def matrix_def(name, value, doc=''):
    """`def name : List (List ℤ) × ℕ` from what Lean printed. A row is a definition of its own: the time to elaborate a list of integers grows with
    the square of its length, nested lists included."""
    rows, e = value[3:].rsplit(']], ', 1)
    rows = rows.split('], [')
    s = ''.join(f'def {name}r{i} : List ℤ := [{r}]\n' for i, r in enumerate(rows))
    return s + (f'\n/-- {doc} -/\n' if doc else '\n') + f'def {name} : List (List ℤ) × ℕ := ([' + ', '.join(f'{name}r{i}' for i in range(len(rows))) + f'], {e}\n'
