#!/usr/bin/env python3
# Replace each bare `linarith` in FILE with a minimal `linarith only [...]`, found by the
# `linarith_min` tactic of tools/LinMin.lean (Mathlib's `linarith?` fails in this toolchain).
# A call that needs a shadowed or inaccessible hypothesis (a `this` hidden by a later `this`) stays
# bare; one call running on several goals (`<;>`) gets the union of their lists.
# The probe lifts `maxHeartbeats`: the greedy minimization reruns linarith once per hypothesis.
# Usage: tools/lin_only.py FILE   (from the repo root; runs Lean under tools/runcap.py)
import re, subprocess, sys, os
p = sys.argv[1]
src = open(p, encoding='utf-8').read()
pat = re.compile(r'(?<![\w?.])linarith(?![\w?!])(?!\s+only)(?![ \t]*\[)')
occ = [m.start() for m in pat.finditer(src)]
k = iter(range(len(occ)))
probe = re.sub(r'maxHeartbeats \d+', 'maxHeartbeats 0', pat.sub(lambda m: f'linarith_min {next(k)}', src))
# the probe is not a `module`, so the inserted `elab` needs no `meta` (it still imports modules)
lines = [l.removeprefix('public ') if l.startswith('public import ') else l
         for l in probe.split('\n') if l not in ('module', '@[expose] public section')]
idx = max(i for i, l in enumerate(lines) if l.startswith('import '))
lines.insert(idx + 1, open(os.path.join(os.path.dirname(sys.argv[0]), 'LinMin.lean'), encoding='utf-8').read())
tmp = os.path.join(os.path.dirname(p), 'LinOnlyProbe.lean')
open(tmp, 'w', encoding='utf-8').write('\n'.join(lines))
out = subprocess.run([sys.executable, os.path.join(os.path.dirname(sys.argv[0]), 'runcap.py'), 'lake', 'env', 'lean', tmp], capture_output=True, text=True).stdout
os.remove(tmp)
# one occurrence can run on several goals (`<;>`): take the union, and give up on any FAIL
names, bad = {}, set()
for m in re.finditer(r'LINONLY (\d+) (FAIL|\[[^\]]*\])', out):
    i = int(m.group(1))
    if m.group(2) == 'FAIL': bad.add(i); continue
    for n in m.group(2)[1:-1].split(','):
        n = n.strip()
        if n and n not in names.setdefault(i, []): names[i].append(n)
sugg = {i: '[' + ', '.join(v) + ']' for i, v in names.items() if i not in bad}
res, last = [], 0
for i, start in enumerate(occ):
    res.append(src[last:start])
    res.append(f'linarith only {sugg[i]}' if i in sugg else 'linarith')
    last = start + len('linarith')
res.append(src[last:])
open(p, 'w', encoding='utf-8').write(''.join(res))
print(f'{len(occ)} linarith, {len(sugg)} replaced', file=sys.stderr)
for l in out.splitlines():
    if ': error' in l: print(l, file=sys.stderr)
