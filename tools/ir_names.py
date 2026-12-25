#!/usr/bin/env python3
"""Names in MathriIR programs: bring files to the syntax with names, and compare files up to names.

`migrate FILE…` rewrites, in place,

    .let_ e body    ->  .let_ "name" e body        .table ws i  ->  .table "" ws i
    .unpack e body  ->  .unpack (names := [...]) e body
    .tab ws i, tabLimbs ws …  ->  .tab "" ws i, tabLimbs "" ws …
    let x ← g       ->  let x ⇐ g                  (in a word program, `Gen`)

and leaves what has a name already, so it can run again (on another branch, say). The name of a
binding is, in this order: from a comment on the context (`-- x: [x, y, …]`, `-- [x, y, …]`); that of
the `let` of a Lean model in the same file which computes the same from the same (`models`); `""`.

`check OLD NEW` (files, or `REV:PATH`) fails if the files differ in more than names, comments and
remarks (`.note (.rem "…") e`, `Gen.noted "…" g`): an edit of names alone needs no proof.

`stats [FILE…]` counts the bindings without a name.
"""
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
GREEK = dict(zip('αβγδεζηθκλμνξπρστφχψωΔΣΛΦΨΩΘΓ',
                 'alpha beta gamma delta eps zeta eta theta kappa lam mu nu xi pi rho sigma tau phi chi psi '
                 'omega Delta Sigma Lam Phi Psi Omega Theta Gamma'.split()))
GREEK.update(zip('₀₁₂₃₄₅₆₇₈₉⁰¹²³⁴⁵⁶⁷⁸⁹₊₋⁺⁻', '01234567890123456789pmpm'))
IDENT = re.compile(r"[^\W\d][\w'′!?₀-₉⁰¹²³⁴-⁹]*")


def cname(s):
    s = s.replace("'", 'p').replace('′', 'p')
    s = ''.join(GREEK.get(c, c) for c in s)
    s = re.sub(r'[^A-Za-z0-9_]', '', s).strip('_')
    return s if re.match(r'[A-Za-z]', s) else ''


def mask(t):
    """The text with comments and the insides of strings blanked, and the comments (start, end, text)."""
    out, com, i, n = list(t), [], 0, len(t)

    def blank(a, b):
        for k in range(a, b):
            if out[k] != '\n':
                out[k] = ' '
    while i < n:
        if t.startswith('--', i):
            j = t.find('\n', i)
            j = n if j < 0 else j
            com.append((i, j, t[i + 2:j].strip()))
            blank(i, j)
            i = j
        elif t.startswith('/-', i):
            d, j = 1, i + 2
            while d and j < n:
                if t.startswith('/-', j):
                    d, j = d + 1, j + 2
                elif t.startswith('-/', j):
                    d, j = d - 1, j + 2
                else:
                    j += 1
            blank(i, j)
            i = j
        elif t[i] == '"':
            j = i + 1
            while j < n and t[j] != '"':
                j += 2 if t[j] == '\\' else 1
            blank(i + 1, j)
            i = j + 1
        else:
            i += 1
    return ''.join(out), com


def brackets(m):
    """close[i] for each opening bracket, and for each position the innermost open bracket."""
    close, stack, inner = {}, [], [-1] * (len(m) + 1)
    for i, c in enumerate(m):
        inner[i] = stack[-1] if stack else -1
        if c in '([{⟨':
            stack.append(i)
        elif c in ')]}⟩' and stack:
            close[stack.pop()] = i
    return close, inner


def skip(m, i):
    while i < len(m) and m[i].isspace():
        i += 1
    return i


def arg_end(m, close, i):
    """The end of the argument that starts at `i`."""
    if m[i] in '([{⟨':
        return close.get(i, i) + 1
    if m[i] == '"':
        return m.index('"', i + 1) + 1
    while i < len(m) and not m[i].isspace() and m[i] not in ')]}⟩,':
        i = close.get(i, i) + 1 if m[i] in '([{⟨' else i + 1
    return i


class Bind:
    def __init__(self, kind, pos, end, arg, body):
        self.kind, self.pos, self.end = kind, pos, end  # the token `.let_`
        self.arg, self.body = arg, body  # spans
        self.names, self.had, self.src = None, False, ''


def decl_spans(m):
    """The declarations: (start, end) from one line that starts at column 0 to the next."""
    st = [x.start() for x in re.finditer(r'^\S', m, re.M)] + [len(m)]
    return list(zip(st, st[1:]))


def binds(m, close, inner):
    spans, k, res = decl_spans(m), 0, []
    for x in re.finditer(r'(?<![\w.])(?:Exp)?\.(let_|unpack)\b(?!\s*(?:=>|:=|\]|,))', m):
        while spans[k][1] <= x.start():
            k += 1
        o = inner[x.start()]
        stop = close.get(o, spans[k][1]) if o >= 0 else spans[k][1]
        arm = re.compile(r'\n  +\|\s').search(m, x.end(), stop) if o < 0 else None
        stop = arm.start() if arm else stop
        i, had = skip(m, x.end()), False
        while m.startswith('(ts :=', i) or m.startswith('(names :=', i) or m.startswith('(Γ', i):
            had |= m.startswith('(names', i)
            i = skip(m, close[i] + 1)
        if x[1] == 'let_' and m[i] == '"':
            had, i = True, skip(m, m.index('"', i + 1) + 1)
        if i >= stop:
            continue
        e = arg_end(m, close, i)
        b = Bind(x[1], x.start(), x.end(), (i, e), (e, stop))
        b.had = had
        res.append(b)
    return res


def contexts(m, bs, com, shift):
    """Names from the comments on the context. With `shift`, a comment on a line of its own right before
    a binding shows the context after that binding; else, after the binding before the comment."""
    done = []
    for (p, q, text) in com:
        own = not m[m.rfind('\n', 0, p) + 1:p].strip()
        nxt = next((b for b in bs if b.pos > p), None)
        near = nxt if nxt and not m[q:nxt.pos].strip(' \n(') else None
        g = re.match(r"(?:([^\s:\[\]]+)\s*:\s*)?\[([^\]]*)\]", text)
        if not g:
            h = re.match(r"([^\W\d][\w']*):?$", text)
            if h:  # `-- x`: the binding on this line, or the one below
                cand = [b for b in bs if b.arg[1] <= p < b.body[1]]
                x = near if own and near else cand[-1] if cand else None
                if x and x.names is None and x.kind == 'let_':
                    x.names, x.src = [h[1]], 'comment'
            continue
        L = [re.sub(r'\s*\(\d+\)$', '', x.strip()) for x in g[2].split(',')]
        env = [b for b in bs if b.body[0] <= p < b.body[1]]
        inarg = [b for b in bs if b.arg[0] <= p < b.arg[1]]
        if g[1] and g[1] != L[0]:
            if near and near.kind == 'let_' and near.names is None:
                near.names, near.src = [g[1]], 'comment'
        elif own and near and shift:
            env.append(near)
        elif inarg and not own:
            env.append(inarg[-1])
        env.sort(key=lambda b: b.pos)
        i = 0
        for j in range(len(env) - 1, -1, -1):
            b = env[j]
            if i >= len(L) or not IDENT.fullmatch(L[i]):
                break
            if b.kind == 'let_':
                if b.names is None:
                    b.names, b.src = [L[i]], 'comment'
                elif cname(b.names[0]) != cname(L[i]):
                    break
                i += 1
            else:
                if b.names is None:
                    outer = env[j - 1].names if j else None
                    prev = [c for e, c in done if e == ([id(x) for x in env[:j]])]
                    mark = outer[-1] if outer else (prev[-1][0] if prev else None)
                    if mark is None or mark not in L[i + 1:]:
                        break
                    k = L.index(mark, i + 1)
                    if not all(IDENT.fullmatch(x) for x in L[i:k]):
                        break
                    b.names, b.src = L[i:k][::-1], 'comment'
                i += len(b.names)
        done.append(([id(x) for x in env], L))


def by_comments(m, bs, com):
    """`contexts` in each definition, with the convention that agrees better with the models."""
    mods = {}
    for _, ls in model_lets(m):
        for names, sig in ls:
            if len(names) == 1:
                mods.setdefault(cname(names[0]), []).append(sig)
    for a, b in decl_spans(m):
        mine, cs = [x for x in bs if a <= x.pos < b], [c for c in com if a <= c[0] < b]
        if not mine or not cs:
            continue
        res = []
        for shift in (False, True):
            for x in mine:
                x.names, x.src = None, ''
            contexts(m, mine, cs, shift)
            sc = 0.0
            for x in mine:
                if x.names and x.kind == 'let_' and cname(x.names[0]) in mods:
                    A = sum(map(list, sig_ir(m[x.arg[0]:x.arg[1]])), [])
                    best = max(sim(A, sum(map(list, g), [])) for g in mods[cname(x.names[0])])
                    sc += best - 0.5
            res.append((sc, shift, [(x.names, x.src) for x in mine]))
        own = [c for c in cs if re.match(r'(\S+:\s*)?\[', c[2])]
        after = own and not any(x.pos > own[-1][0] for x in mine)
        res.sort(key=lambda r: (r[0], r[1] != bool(after), sum(n is not None for n, _ in r[2])))
        for x, (n, src) in zip(mine, res[-1][2]):
            x.names, x.src = n, src


def sim(A, B):
    c = sum(min(A.count(z), B.count(z)) for z in set(A))
    return 2 * c / (len(A) + len(B)) if A or B else 0


OPS = {'add64': '+', 'add': '+', 'iadd': '+', 'sub64': '-', 'sub': '-', 'isub': '-', 'mul64': '*', 'mul': '*',
       'imul': '*', 'div64': '/', 'div': '/', 'and': '&', 'or': '|', 'xor': '^', 'shr': '>', 'shl': '<',
       'fma64': 'fma', 'fma': 'fma', 'ite': 'if', 'bits64': 'bits', 'bits': 'bits', 'ofBits64': 'of',
       'ofBits': 'of', 'neg64': 'neg', 'neg': 'neg', 'abs': 'abs', 'table': 'getD', 'cvt64': 'cvt',
       'lt64': 'lt', 'lt': 'lt', 'ult': 'lt', 'eq': 'eq'}
MOPS = [('>>>', '>'), ('<<<', '<'), ('&&&', '&'), ('|||', '|'), ('^^^', '^')]
WORDS = {'fma64': 'fma', 'fma64M': 'fma', 'fma32': 'fma', 'fma': 'fma', 'bits64': 'bits', 'toNatBits': 'bits',
         'd64': 'of', 'ofNatBits': 'of', 'neg': 'neg', 'getD': 'getD', 'if': 'if', 'mul64M': '*', 'add64M': '+',
         'sub64M': '-', 'mul': '*', 'add': '+', 'sub': '-', 'div64M': '/'}
SKIP = {'true', 'false', 'then', 'else', 'let', 'BitVec', 'toNat', 'word', 'f64', 'f32', 'zero', 'succ',
        'var', 'tcons', 'tnil', 'zext', 'trunc', 'shr', 'fm', 'nf', 'v', 'decide', 'fun', 'setWidth'}


def stem(w):
    return re.sub(r'(?:IR|64|F|N)$', '', re.sub(r'IR$', '', w))


def debruijn(s):
    for g in re.finditer(r'v# (\d+)', s):
        yield int(g[1])
    for g in re.finditer(r'\.var((?:\s*\(?\.succ)*)\s*\(?\.zero', s):
        yield g[1].count('succ')


def model_lets(m):
    """The definitions that are no programs, with their `let`s: (names, signature)."""
    for a, b in decl_spans(m):
        h = re.match(r'(?:(?:private|protected|noncomputable|abbrev|@\[[^\]]*\])\s+)*def\s+(\S+)', m[a:b])
        if not h or '.let_' in m[a:b]:
            continue
        ls = []
        for x in re.finditer(r'\blet\s+(\(?[^:=\n]*?\)?)\s*(?::[^=\n]*)?:=\s*', m[a:b]):
            rest = m[a + x.end():b]
            e = re.search(r'\n\s*let\b|\n(?=\S)|;', rest)
            rhs = rest[:e.start()] if e else rest.split('\n')[0]
            ls.append((re.findall(IDENT, x[1]), sig_model(rhs)))
        if ls:
            yield h[1], ls


def models(m, bs):
    """Align the unnamed bindings of a definition with the `let`s of a model: greedily in order, each
    with the most similar right-hand side (same operations, constants and earlier names)."""
    decls = decl_spans(m)
    mods = [x for x in model_lets(m) if len(x[1]) >= 2]
    for a, b in decls:
        mine = [x for x in bs if a <= x.pos < b]
        todo = [x for x in mine if x.names is None and not x.had]
        if not todo or not re.search(r'\bdef\b', m[a:b][:200]):
            continue
        best = None
        for nm, ls in mods:
            al, tot, last = {}, 0.0, -1
            for x in mine:
                env = [y for y in mine if y.body[0] <= x.pos < y.body[1]]
                refs, ok = set(), True
                for i in debruijn(m[x.arg[0]:x.arg[1]]):
                    for y in reversed(env):
                        w = 1 if y.kind == 'let_' else len(al.get(id(y)) or y.names or [1, 1])
                        if i < w:
                            nms = al.get(id(y)) or y.names
                            if nms and len(nms) == w:
                                refs.add(nms[w - 1 - i])
                            break
                        i -= w
                so, si = sig_ir(m[x.arg[0]:x.arg[1]])
                top, tj = 0.55, None
                for j in range(last + 1, min(last + 7, len(ls))):
                    names, (mo, mi) = ls[j]
                    if (len(names) > 1) != (x.kind == 'unpack'):
                        continue
                    A = so + sorted(si) + sorted(refs) * 2
                    B = mo + sorted(mi)
                    known = {n for k in range(j) for n in ls[k][0]}
                    B += [n for n in sorted(mi) if n in known]
                    s = sim(A, B)
                    if s > top:
                        top, tj = s, j
                if tj is not None:
                    al[id(x)], last, tot = ls[tj][0], tj, tot + top
            if al and (best is None or tot > best[0]):
                best = (tot, al)
        if best and len(best[1]) >= max(2, len(mine) // 3):
            for x in todo:
                if id(x) in best[1]:
                    x.names, x.src = best[1][id(x)], 'model'


def sig_ir(s):
    ops, ids = [], set()
    for w in re.findall(r"\.?[^\W\d][\w'.]*", s):
        if w.startswith('.') and w[1:] in OPS:
            ops.append(OPS[w[1:]])
        elif w.lstrip('.') not in SKIP and not w.startswith('.'):
            ids.add(stem(w))
        elif w.startswith('.') and w[1:] in ('f64', 'f32'):
            ops.append('of')
    return ops, ids


def sig_model(s):
    ops = []
    for a, b in MOPS:
        ops += [b] * s.count(a)
        s = s.replace(a, ' ')
    s = re.sub(r'(?<=[\s(])-(?=[\w(])', ' neg ', s)
    ops += re.findall(r'(?<=\s)[-+*/](?=\s)', s)
    ids = set()
    for w in re.findall(r"[^\W\d][\w'.]*", s):
        if w in WORDS:
            ops.append(WORDS[w])
        elif w not in SKIP:
            ids.add(stem(w))
    return ops, ids


LIN = re.compile(r'^(\s*let\s+[^\W\d][\w\']*\s+)←(?=\s)', re.M)


def lin(t, m):
    """`⇐` in the do blocks of `Gen`; `.tab` and `tabLimbs`."""
    ed = []
    for a, b in decl_spans(m):
        if re.search(r':\s*(?:Lin\.)?Gen\b', m[a:b]) and re.search(r'\bdef\b', m[a:b][:300]):
            for x in LIN.finditer(m, a, b):
                ed.append((x.end() - 1, x.end(), '⇐'))
            for x in re.finditer(r'(?<![\w.])\.tab\b(?=\s+[^"\s])', m[a:b]):
                ed.append((a + x.end(), a + x.end(), ' ""'))
        for x in re.finditer(r'(?<![\w.])tabLimbs\b(?=\s+[^"\s])', m[a:b]):
            ed.append((a + x.end(), a + x.end(), ' ""'))
    return ed


def migrate(t):
    m, com = mask(t)
    close, inner = brackets(m)
    bs = binds(m, close, inner)
    by_comments(m, bs, com)
    models(m, bs)
    ed = lin(t, m)
    for b in bs:
        if b.had:
            continue
        nms = [cname(x) for x in b.names or []]
        if b.kind == 'let_':
            pat = m[b.arg[0]:b.arg[1]] == '_' and re.match(r'\s+_', m[b.arg[1]:])
            ed.append((b.end, b.end, ' _' if pat else f' "{nms[0] if nms else ""}"'))
        elif nms and all(nms):
            ed.append((b.end, b.end, ' (names := [' + ', '.join(f'"{x}"' for x in nms) + '])'))
    for x in re.finditer(r'(?<![\w.])(?:Exp)?\.table\b(?=\s+[^"\s=:])', m):
        ed.append((x.end(), x.end(), ' ""'))
    for a, b, s in sorted(ed, reverse=True):
        t = t[:a] + s + t[b:]
    return t, bs


def strip_names(t):
    """The text without names, comments and remarks, and without the spaces and brackets they change."""
    t = re.sub(r'\.let_\s+"[^"]*"', '.let_', t)
    t = re.sub(r'\.(table|tab)\s+(?:"[^"]*"|\(\s*"[^"]*"\s*\))', r'.\1', t)
    t = re.sub(r'\btabLimbs\s+"[^"]*"', 'tabLimbs', t)
    t = re.sub(r'\((?:names|params)\s*:=\s*\[[^\]]*\]\)', '', t)
    t = re.sub(r'\.note\s+\(\.rem\s+"(?:[^"\\]|\\[\s\S])*"\)|(?:\b(?:Mathri\.IR\.)?Gen)?\.noted\s+"(?:[^"\\]|\\[\s\S])*"|\bnoted\s+"(?:[^"\\]|\\[\s\S])*"', '', t)
    m, com = mask(t)
    for a, b, _ in reversed(com):
        t = t[:a] + t[b:]
    t = t.replace('⇐', '←')
    return re.sub(r'[\s()]|<\||\$', '', t)


def load(s):
    if ':' in s:
        return subprocess.run(['git', 'show', s], cwd=ROOT, capture_output=True, text=True, check=True).stdout
    return Path(s).read_text(encoding='utf-8')


def main():
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    cmd, args = sys.argv[1], sys.argv[2:]
    if cmd == 'migrate':
        for f in args:
            old = load(f)
            new, _ = migrate(old)
            if new != old:
                assert strip_names(new).replace('__', '_') == strip_names(old).replace('__', '_') or '_' in new, f
                Path(f).write_text(new, encoding='utf-8')
    elif cmd == 'check':
        a, b = strip_names(load(args[0])), strip_names(load(args[1]))
        if a != b:
            i = next((k for k in range(min(len(a), len(b))) if a[k] != b[k]), min(len(a), len(b)))
            sys.exit(f'{args[1]}: more than names changed:\n  {a[max(0, i - 60):i + 60]}\n  {b[max(0, i - 60):i + 60]}')
        print(f'{args[1]}: only names, comments and remarks differ')
    elif cmd == 'stats':
        tot = bad = 0
        for f in args or [str(p) for p in (ROOT / 'Mathri').rglob('*.lean')]:
            t = load(f)
            n, k = len(re.findall(r'\.let_\s+"', t)), len(re.findall(r'\.let_\s+""', t))
            tot, bad = tot + n, bad + k
            if k:
                print(f'{k:5} of {n:5}  {f}')
        print(f'{bad} of {tot} bindings without a name')
    else:
        sys.exit(__doc__)


if __name__ == '__main__':
    main()
