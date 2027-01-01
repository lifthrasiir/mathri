#!/usr/bin/env python3
"""Check that mathri-emit can print the programs of some families together: it prints every program, with FMA
and without, through one table of functions, and stops at "two functions named 'asin_rest'" when two cold
functions (or shared ones) have one name and different bodies.

Usage: tools/check_names.py [--no-in] FAMILY [FAMILY...]        e.g. asin acos asinf

Takes the families' entries of Mathri/Registry.lean, with the interval versions, and what they use, builds only
the modules those name, and prints the scalar programs and all SPMD versions. List the families together that
share helpers. An entry that does not elaborate is an error too. The C is not kept (tools/emit1.py gives it).

It also lists the tables that have no name in Mathri/Registry/Tables.lean, and the entries there from the modules
of the families' directories that none of these programs uses (another family may).
"""
import argparse
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
RUNCAP = [sys.executable, str(ROOT / 'tools' / 'runcap.py')]
DECL = re.compile(r'^(?:private |noncomputable |@\[[^\]]*\] )*(?:def|abbrev|structure|theorem) ([\w.\']+)', re.M)
TOKEN = re.compile(r"(?<![\w.])[A-Za-z_][\w']*(?:\.[A-Za-z_0-9][\w']*)*")
KINDS = {'f32': 'fn1', 'f64': 'fn1d', 'f32x2': 'fn2', 'f64x2': 'fn2d', 'f32n': 'fn2n', 'f64n': 'fn2nd', 'f32x3': 'fn3', 'f64x3': 'fn3d'}
IN_KINDS = {k: f + 'i' for k, f in KINDS.items() if k != 'f64x3'}


def blocks(text):
    """The declarations of the Registry by name, each up to the next one or a comment before it."""
    text = re.sub(r'/-.*?-/', '', text, flags=re.S)
    text = re.sub(r'--.*', '', text)
    ms = list(DECL.finditer(text))
    return {m[1]: text[m.start():n.start() if n else len(text)].rstrip()
            for m, n in zip(ms, ms[1:] + [None])}


def table_entries():
    """The part of Mathri/Registry/Tables.lean before its lists, and their entries: the name and the Lean text."""
    text = (ROOT / 'Mathri/Registry/Tables.lean').read_text()
    text = re.sub(r'/-.*?-/', '', text, flags=re.S)
    text = re.sub(r'--.*', '', text)
    pre = text[text.index('open Mathri.IR'):re.search(r'^def \w+Tables', text, re.M).start()]
    es = re.findall(r'\b(tab(?:From)? "(\w+)"(?:(?!\+\+|\n\n|\btab(?:From)? ").)*)', text[text.index('Tables :'):], re.S)
    return pre, [(n, e.strip()) for e, n in es]


def printer(name, kind, table):
    """The scalar and the SPMD printer of a `kind`, as functions of the table so far."""
    s = [f'open Mathri.Emit in\ndef {name} : {{Fn : Type}} → {kind} Fn → Fn → Funs → Except String Funs']
    s += [f'  | _, .{k}, f => fun fs => (Mathri.Emit.{f} f fs names).map (·.2)' for k, f in table.items()]
    s += [f'open Mathri.Emit in\ndef {name}V : {{Fn : Type}} →',
          f'    {kind} Fn → Fn → Nat → Funs → Except String Funs']
    s += [f'  | _, .{k}, f => fun L fs => (Mathri.Emit.Vec.{f} L f fs names).map (·.2)' for k, f in table.items()]
    return '\n'.join(s)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--no-in', action='store_true', help='leave out the interval versions')
    ap.add_argument('family', nargs='+')
    a = ap.parse_args()
    text = (ROOT / 'Mathri/Registry.lean').read_text()
    decls = blocks(text)
    for f in a.family:
        if ': Fam' not in decls.get(f, '').split(':=')[0].split('where')[0]:
            sys.exit(f'{f}: no family of Mathri/Registry.lean')
    ins = [] if a.no_in else re.findall(r'⟨\w+\.\w+In,.*?⟩(?=,\n|\])', decls['inFams'], re.S)
    ins = [i for i in ins if re.match(r'⟨\w+\.(\w+)In,', i)[1] in a.family]
    # the declarations used, in the order of the Registry
    use, todo = set(), [*a.family]
    todo += [t for i in ins for t in TOKEN.findall(i) if t in decls]
    while todo:
        d = todo.pop()
        if d not in use:
            use.add(d)
            todo += [t for t in TOKEN.findall(decls[d]) if t in decls]
    body = '\n\n'.join(t for d, t in decls.items() if d in use)
    # the modules: those the names are of, and the families' promises
    mods = re.findall(r'^public import (Mathri\.\S+)', text, re.M)
    toks = {t for t in TOKEN.findall(body + ' ' + ' '.join(ins)) if '.' in t}
    want = {m for m in mods if re.match(r'Mathri\.(\w+\.)?Promise(\.|$)', m)
            and (m.startswith('Mathri.Promise') or any(t.startswith(m.split('.')[1] + '.') for t in toks))}
    for t in toks:
        hit = [m for m in mods if ('Mathri.' + t).startswith(m + '.')]
        if t.startswith('NoFma.'):
            hit = ['Mathri.Registry.NoFma']
        elif not hit and t.count('.') > 1:  # not named after its module: all of its family
            hit = [m for m in mods if m.startswith('Mathri.' + t.split('.')[0] + '.')]
        want |= set(hit)
    # the tables: those of the families' directories, and of the other modules taken
    heads = {t.split('.')[0] for f in a.family for t in TOKEN.findall(decls[f]) if '.F32.' in t or '.F64.' in t}
    tmods = re.findall(r'^public import (Mathri\.\S+)', (ROOT / 'Mathri/Registry/Tables.lean').read_text(), re.M)
    want |= {m for m in tmods if m.split('.')[1] in heads}
    pre, entries = table_entries()
    dirs = {m.split('.')[1] for m in tmods}
    entries = [(n, e, any(t.split('.')[1] in heads for t in ts)) for n, e in entries
               for ts in [[t for t in TOKEN.findall(e) if t.startswith('Mathri.')]]
               if ts and all(t.split('.')[1] in heads or t.split('.')[1] not in dirs
                             or any(t.startswith(m + '.') for m in want) for t in ts)]
    want = [m for m in mods + tmods if m in want]
    want = list(dict.fromkeys(want))
    print(f'{len(want)} modules', file=sys.stderr)
    r = subprocess.run(RUNCAP + ['lake', 'build', *want, 'Mathri.Emit.CVec', 'Mathri.Registry.Base'], cwd=ROOT,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if r.returncode:
        sys.exit(r.stdout[-6000:])
    src = '\n'.join(f'import {m}' for m in ['Mathri.Emit.CVec', 'Mathri.Registry.Base', *want]) + f'''

namespace Mathri.Registry

open Mathri

section
{pre}
/-- The named tables, and whether they are the families' own. -/
def named : List (List (String × List Nat) × Bool) := [{(','+chr(10)+'  ').join(f'({e}, {str(own).lower()})' for _, e, own in entries)}]
end

def namesE : Except String Mathri.Emit.TabNames := Mathri.Emit.TabNames.ofList (named.flatMap (·.1))
def names : Mathri.Emit.TabNames := match namesE with | .ok T => T | .error _ => {{}}

{body}

{printer('one', 'Kind', KINDS)}
{printer('oneIn', 'InKind', IN_KINDS)}

open Mathri.Emit in
/-- Add a program and its SPMD versions to the table `fs`, or say why not. -/
def add (what : String) (s : Funs → Except String Funs) (v : Nat → Funs → Except String Funs) (is64 : Bool)
    (st : Funs × Nat) : IO (Funs × Nat) := do
  let mut (fs, bad) := st
  for L in 0 :: (if is64 then Vec.lanes64 else Vec.lanes32) do
    match (if L == 0 then s fs else v L fs) with
    | .ok g => fs := g
    | .error e => IO.println s!"BAD {{what}}{{if L == 0 then "" else s!"_x{{L}}"}}: {{e}}"; bad := bad + 1
  return (fs, bad)

#eval show IO Unit from do
  let mut st : Mathri.Emit.Funs × Nat := (#[], 0)
  let mut n := 0
  if let .error e := namesE then
    IO.println s!"BAD tables: {{e}}"
    st := (st.1, 1)
  for φ in ([{', '.join(a.family)}] : List Fam) do
    for fma in [true, false] do
      for r in φ.runs fma do
        let k := φ.F.progs
        st ← add s!"{{k.name r.impl.fn}} ({{if fma then "FMA" else "no FMA"}})" (one k r.impl.fn)
          (oneV k (r.spmd.getD r.impl).fn) k.is64 st
        n := n + 1
  for φ in ([{', '.join(ins)}] : List InFam) do
    let k := φ.F.progs
    for (f, w) in (φ.impl.fn, "") :: (φ.impl.nf.map fun v => (v.fn, " (no FMA)")).toList do
      st ← add (k.name f ++ w) (oneIn k f) (oneInV k f) k.is64 st
      n := n + 1
  let tabs := st.1.toList.filter fun f => f.hint.isNone && f.name.startsWith "tab_"
  let base (s : String) : String := if s.endsWith "_w32" then (s.dropEnd 4).toString else s
  let known := (named.flatMap (·.1)).map fun t => "tab_" ++ t.1
  for f in tabs do
    unless known.contains (base f.name) do
      IO.println s!"no name: {{f.proto}} {{(f.body.take 90).toString.replace "\n" " "}}, used by {{
        match (st.1.toList.filter (·.refs.contains f.name)).map (·.name) with
          | [] => "a program itself" | l => ", ".intercalate l}}"
  for (t, own) in named do
    for (nm, _) in t do
      if own && !tabs.any (base ·.name == "tab_" ++ nm) then IO.println s!"unused: {{nm}}"
  IO.println s!"{{n}} programs, {{st.1.size}} functions and tables, {{st.2}} errors"

end Mathri.Registry
'''
    with tempfile.NamedTemporaryFile('w', suffix='.lean', delete=False) as t:
        t.write(src)
    r = subprocess.run(RUNCAP + ['lake', 'env', 'lean', '-M', '12000', t.name], cwd=ROOT,
                       stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    Path(t.name).unlink()
    print(r.stdout[-8000:], end='')
    if r.returncode or not re.search(r' 0 errors$', r.stdout, re.M):
        sys.exit('check_names: failed\n' + r.stderr[-2000:])


if __name__ == '__main__':
    main()
