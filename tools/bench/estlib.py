"""What tools/bench/m4est.py and tools/bench/zen5est.py share: building programs of the library, their inputs and their drivers."""
import csv, functools, math, re, struct, subprocess, sys
from dataclasses import dataclass
from multiprocessing import Pool
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
TIMINGS = ROOT / 'docs' / 'timings'
HALF_PI = math.pi / 2


@dataclass
class Tree:
    """The C library in the directory `c`, and a compiler with which it is built into `out`."""
    c: Path
    out: Path
    cc: list
    flags: list
    ar: list

    def compile(self, job):
        src, obj = job
        p = subprocess.run([*self.cc, *self.flags, '-I', str(self.c), '-c', str(src), '-o', str(obj)], capture_output=True, text=True)
        return p.returncode and f'{src}:\n{p.stderr[:2000]}'

    def library(self, fams):
        """An archive of the programs of these families and what they use, those of c/special too."""
        C, OUT = self.c, self.out
        dirs = [d for d in (C, C / 'special') if d.is_dir()]
        # only what the programs name, directly or through others: a tree has hundreds of tables
        at = {'mathri_' + ('tab_' if t == 'table' else '') + s.stem: s
              for d in dirs for t in ('shared', 'table', 'inline') for s in (d / t).glob('*.[ch]')}
        todo = [s for f in fams for d in dirs for s in (d / 'impl').glob(f + '_*.c')]
        src, seen = [], set(todo)
        while todo:
            q = todo.pop()
            if q.suffix == '.c': src.append(q)
            for n in set(re.findall(r'\bmathri_\w+', q.read_text(encoding='utf-8'))):
                r = at.get(n) or at.get(re.sub(r'_x\d+$', '', n))
                if r and r not in seen: seen.add(r); todo.append(r)
        newest = max(p.stat().st_mtime for d in dirs for g in ('*.h', 'inline/*.h') for p in d.glob(g))
        OUT.mkdir(parents=True, exist_ok=True)
        objs = {s: OUT / ('_'.join(s.relative_to(C).with_suffix('.o').parts)) for s in src}
        todo = [(s, o) for s, o in objs.items()
                if not o.exists() or o.stat().st_mtime < max(newest, s.stat().st_mtime)]
        if todo: print(f'compiling {len(todo)} files', file=sys.stderr)
        with Pool() as p:
            for e in p.imap_unordered(self.compile, todo):
                if e: sys.exit(e)
        lib = OUT / ('_'.join(fams)[:80] + '.a')
        lib.unlink(missing_ok=True)
        # the names in a file: on Windows they are too long for a command line
        rsp = lib.with_suffix('.rsp'); rsp.write_text('\n'.join(f'"{o.as_posix()}"' for o in objs.values()))
        subprocess.run([*self.ar, 'rcs', str(lib), f'@{rsp}'], check=True)
        return lib


def family(name):
    """('hypot', 'cr') of hypot_cr_scalar: the function of a program, and its accuracy."""
    m = re.fullmatch(r'(.+?)_(cr|in|p[en]?\d+[ak]?)(_.*)?', name)
    return (m[1], m[2]) if m else tuple(name.rsplit('_', 1))


@dataclass
class Program:
    """One program: `exp_in:4` is mathri_impl_exp_in_x4."""
    spec: str
    prefix: str = 'mathri_impl_'

    def __post_init__(self):
        self.name, _, lanes = self.spec.partition(':'); self.lanes = L = int(lanes or 1); self.family, self.kind = family(self.name)
        self.f32 = self.family.endswith('f') and self.family not in ('erf', 'rerf', 'npdf'); self.bits = w = 32 if self.f32 else 64
        x = f'x{L}' if L > 1 else ''
        self.function = self.prefix + self.name + ('_' + x if x else '')
        self.type = f'mathri_f{w}{x}' if x else 'float' if self.f32 else 'double'
        self.pair = self.kind == 'in' or self.family.startswith('sincos')       # it returns a struct
        self.result = f'mathri_f{w}{x}_' + ('in' if self.kind == 'in' else 'sincos') if self.pair else self.type

    def loops(self, args, dep, before=''):
        """C source of T_, independent calls, and L_, each of which waits for the previous one: dep is added to the first
        argument.  Pointers to the arguments and to the results, and the number of calls."""
        V, R, fn = self.type, self.result, self.function
        params = ','.join(f'const {V}*a{i}' for i in range(args)); rest = ''.join(f',a{i}[i]' for i in range(1, args))
        return f'''{R} {fn}({','.join([V] * args)});
__attribute__((noinline)) void T_({params},{R}*o,long n){{for(long i=0;i<n;i++)o[i]={fn}(a0[i]{rest});}}
__attribute__((noinline)) void L_({params},{R}*o,long n){{{R} y={{0}};{before}
for(long i=0;i<n;i++)y={fn}(a0[i]+{dep}{rest});*({R}*)o=y;}}
int main(int c,char**v){{void*volatile p[]={{(void*)T_,(void*)L_}};return p[c]!=0;}}
'''


# ---------------------------------------------------------------- inputs

@dataclass
class Range:
    """The values of an argument between lo and hi, with either sign if `either`; without lo or hi themselves if open."""
    lo: float
    hi: float
    open_lo: bool = False
    open_hi: bool = False
    either: bool = False


def _number(s):
    s = s.strip().replace('−', '-'); sign = -1 if s[0] == '-' else 1; s = s.lstrip('-')
    up = str.maketrans('⁰¹²³⁴⁵⁶⁷⁸⁹', '0123456789')
    m = re.fullmatch(r'2([⁰¹²³⁴⁵⁶⁷⁸⁹]+)', s)
    return sign * (2.0 ** int(m[1].translate(up)) if m else {'∞': math.inf, 'π/2': HALF_PI, '1+π/2': 1 + HALF_PI, '1/e': 1 / math.e}.get(s) or float(s))


@functools.cache
def domains():
    """{(family, 'typical' or 'log-uniform'): the text of docs/timings/domains.tsv}."""
    with open(TIMINGS / 'domains.tsv', encoding='utf-8') as f: return {(r[0], r[1]): r[2] for r in csv.reader(f, delimiter='\t') if len(r) == 3}


def parse_domain(text):
    """The Ranges of the arguments, and the condition after them.  None: with integers, or complex."""
    m = re.fullmatch(r'(.*?)(?:, (x > 0 or .*|\|y\| ≤ \|x\|))?', text); out = []
    if '∈' in m[1] or '{' in m[1]: return None
    for part in m[1].split(' × '):
        n = {'²': 2, '³': 3}.get(part[-1], 1)
        t = re.fullmatch(r'(±?)([\[(])([^,]+), ([^,]+)([\])])', part.rstrip('²³'))
        if not t or t[1] and '2⁶³' in part or t[1] and '2³¹' in part: return None
        out += [Range(_number(t[3]), _number(t[4]), t[2] == '(', t[5] == ')', bool(t[1]))] * n
    return out, m[2] or ''


def _codes(f32): return ('f', 'i') if f32 else ('d', 'q')


def _ordinal(v, f32):
    c, i = _codes(f32); m = struct.unpack('<' + i, struct.pack('<' + c, abs(v)))[0]
    return -m if v < 0 else m


def draw(rng, r, f32, log=False):
    """A value of a Range, never 0: uniform, or with log uniform among its floating-point numbers, as tests/bench_table.c."""
    c, i = _codes(f32); fit = lambda v: struct.unpack('<' + c, struct.pack('<' + c, v))[0]
    if log:
        a, b = _ordinal(r.lo, f32) + r.open_lo, _ordinal(r.hi, f32) - r.open_hi
        k = 0
        while k == 0: k = rng.randint(a, b)
        v = math.copysign(struct.unpack('<' + c, struct.pack('<' + i, abs(k)))[0], k)
    else:
        v = 0
        while v == 0 or not r.lo <= v <= r.hi or r.open_lo and v == r.lo or r.open_hi and v == r.hi: v = fit(rng.uniform(r.lo, r.hi))
    return -v if r.either and rng.getrandbits(1) else v


def inputs(rng, domain, f32, n, log=False):
    """n values of every argument, for the domain that parse_domain() returned."""
    ranges, condition = domain; rows = []
    for _ in range(n):
        v = [draw(rng, r, f32, log) for r in ranges]
        if condition.startswith('x > 0') and v[1] != math.floor(v[1]): v[0] = abs(v[0])
        if condition.startswith('|y|') and abs(v[1]) > abs(v[0]): v[0], v[1] = v[1], v[0]
        rows.append(v)
    return [list(c) for c in zip(*rows)]
