"""Shared by tools/check_c.py and tools/check_c64.py: running the compiler and the tests, emitting the
certified C, and the cache of passed tests."""
import hashlib
import os
import re
import shlex
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
EXE = '.exe' if sys.platform == 'win32' else ''


def say(*args, end='\n'):
    print(*args, end=end, flush=True)


def fail(msg):
    print(msg, file=sys.stderr, flush=True)
    sys.exit(1)


def flat(args):
    out = []
    for a in args:
        if isinstance(a, (list, tuple)):
            out.extend(flat(a))
        elif a is not None and a != '':
            out.append(str(a))
    return out


def run(*args, stdin=None, stdout=None, capture=False):
    """Run a command (nested lists flattened, empty and None arguments dropped); exit with its status
    if it fails. With `capture`, return its standard output."""
    cmd = flat(args)
    sys.stdout.flush()
    with open(stdin, 'rb') if stdin else open(os.devnull, 'rb') as fin:
        p = subprocess.run(cmd, stdin=fin, stdout=subprocess.PIPE if capture else stdout,
                           text=capture or None)
    if p.returncode != 0:
        fail(f'{shlex.join(cmd)}: exit {p.returncode}')
    return p.stdout if capture else None


def mpfr_prefix():
    if os.environ.get('MPFR_PREFIX'):
        return os.environ['MPFR_PREFIX']
    try:
        return subprocess.run(['brew', '--prefix'], capture_output=True, text=True,
                              check=True).stdout.strip()
    except (OSError, subprocess.CalledProcessError):
        return '/usr/local'


def sha(data):
    return hashlib.sha256(data).hexdigest()


def file_hash(path):
    return sha(Path(path).read_bytes())


class Check:
    """The settings of a run: the output directory, the compiler and its flags."""

    def __init__(self, default_out):
        os.chdir(ROOT)
        self.nofma = os.environ.get('NOFMA', '0') == '1'
        self.out = Path(sys.argv[1] if len(sys.argv) > 1 else
                        default_out + ('-nofma' if self.nofma else ''))
        self.cc = shlex.split(os.environ.get('CC') or 'cc')
        # The tests call the programs under their own names (mathri_impl_*), and enumerate them.
        self.cflags = ['-std=c99', '-O2', '-ffp-contract=off', '-Wall', '-Wextra', '-Werror',
                       '-DMATHRI_IMPLS=1']
        if self.nofma:
            self.cflags.append('-DMATHRI_NO_FMA')
        self.ncpu = os.cpu_count() or 1
        self.mpfr = mpfr_prefix()
        self.check_all = os.environ.get('CHECK_ALL', '0') == '1'

    @staticmethod
    def impl(name):
        """The C name of a program of the manifest: mathri_sinf_p3 -> mathri_impl_sinf_p3."""
        assert name.startswith('mathri_')
        return 'mathri_impl_' + name[len('mathri_'):]

    def o(self, name):
        """A file in the output directory."""
        return self.out / name

    def exe(self, name):
        # absolute: Windows' CreateProcess does not find a program by a relative path
        return (self.out / (name + EXE)).resolve()

    def compile(self, *args):
        run(self.cc, self.cflags, *args)

    def link(self, exe, *args):
        """Compile and link a test program EXE into the output directory."""
        run(self.cc, self.cflags, *args, '-o', self.exe(exe))

    def run_exe(self, exe, *args, stdin=None, stdout=None):
        """Run a test program of the output directory (standard input empty unless `stdin`)."""
        run(self.exe(exe), *args, stdin=stdin, stdout=stdout)

    @property
    def mpfr_inc(self):
        return f'-I{self.mpfr}/include'

    @property
    def mpfr_lib(self):
        return [f'-L{self.mpfr}/lib', '-lmpfr', '-lgmp']

    def emit(self):
        """Emit the certified C into the output directory, unless it is newer than every .olean it
        comes from and the emitter: the emitter takes minutes. FORCE_EMIT=1 emits anyway."""
        run('lake', 'build')
        c = self.o('mathri.c')
        if (os.environ.get('FORCE_EMIT', '0') == '1' or not c.exists()
                or not self.o('parts/_prelude.c').exists() or self._newer_than(c.stat().st_mtime)):
            run('lake', 'env', 'lean', '--run', 'MathriEmit.lean', self.out)
        else:
            say('mathri.c: up to date')

    @staticmethod
    def _newer_than(t):
        if Path('MathriEmit.lean').stat().st_mtime > t:
            return True
        for top in ('.lake/build/lib/lean', '.lake/packages/floatlib/.lake/build/lib/lean'):
            for d, _, files in os.walk(top):
                for f in files:
                    if f.endswith('.olean') and os.stat(os.path.join(d, f)).st_mtime > t:
                        return True
        return False

    def objects(self, *pairs):
        """objects((NAME, FLAG), ...): compile mathri.c to NAME.o with FLAG (None for none), in
        parallel."""
        procs = []
        for name, flag in pairs:
            cmd = flat([self.cc, self.cflags, flag, '-c', self.o('mathri.c'), '-o', self.o(f'{name}.o')])
            procs.append((cmd, subprocess.Popen(cmd)))
        for cmd, p in procs:
            if p.wait() != 0:
                fail(f'{shlex.join(cmd)}: exit {p.returncode}')

    def undefined(self, obj):
        """The symbols an object needs from outside."""
        return set(run(os.environ.get('NM') or 'nm', '-u', obj, capture=True).split()) - {'U'}

    def check_object(self):
        """The object needs no symbol from outside but those of `mathri_fail` (the report of a program
        that cannot round, from the C library), and without FMA it holds no FMA instruction."""
        # `mathri_fail` alone, cut from the prelude of mathri.c, compiled as the reference
        src = self.o('mathri.c').read_text(encoding='utf-8')
        m = re.search(r'^/\* Failure \(IR `fail`\).*?^}\n', src, re.S | re.M)
        if not m:
            fail('mathri.c: no mathri_fail in the prelude')
        self.o('fail_ref.c').write_text(
            m.group(0) + 'void mathri_fail_ref(void) { mathri_fail("f", 1, 1.0); }\n',
            encoding='utf-8')
        self.compile('-c', self.o('fail_ref.c'), '-o', self.o('fail_ref.o'))
        allowed = self.undefined(self.o('fail_ref.o'))
        extra = self.undefined(self.o('mathri.o')) - allowed
        if extra:
            fail('nm -u: symbols from outside: ' + ' '.join(sorted(extra)))
        say('nm -u: only those of mathri_fail')
        if self.nofma:
            dis = run(os.environ.get('OBJDUMP') or 'objdump', '-d', self.o('mathri.o'), capture=True)
            if re.search(r'\s(v?fn?m(add|sub)|fml[as])', dis, re.I):
                fail('an FMA instruction in the object built without FMA')
            say('no FMA instruction')

    def check_exports(self):
        """Every public name against the program it runs, bit for bit (tests/exports.c)."""
        self.link('exports', f'-I{self.out}', 'tests/exports.c', self.o('mathri.o'))
        self.run_exe('exports', '2000')

    def macros(self):
        return run(self.cc, self.cflags, '-E', '-dM', self.o('mathri.c'), capture=True)

    # The cache of passed tests: cache/NAME.STAGE holds the key the stage passed with. A function's
    # key covers its whole C (parts/NAME.c), the shared C, the given test sources and scripts, the
    # compiler and the flags; CHECK_ALL=1 ignores the cache.

    def common(self, *files):
        """The part of the keys shared by every function."""
        version = run(self.cc, '--version', capture=True)
        data = b''.join(Path(f).read_bytes() for f in (self.o('parts/_prelude.c'), *files))
        return sha(data + f'{shlex.join(self.cc + self.cflags)}\n{version}'.encode())

    def key(self, common, name, line):
        return sha(f'{common} {line}\n'.encode() + self.o(f'parts/{name}.c').read_bytes())

    def cached(self, name, stage, key):
        f = self.o(f'cache/{name}.{stage}')
        return not self.check_all and f.exists() and f.read_text(encoding='utf-8').strip() == key

    def passed(self, name, stage, key):
        self.o('cache').mkdir(parents=True, exist_ok=True)
        self.o(f'cache/{name}.{stage}').write_text(key + '\n', encoding='utf-8')

    def words(self, name):
        """The 32-bit constants of the function's C (words and float literals), one a line; the
        SPMD samples take each of them, plus and minus 1."""
        text = self.o(f'parts/{name}.c').read_text(encoding='utf-8')
        # 32-bit integers in hex or decimal (the printer drops leading zeros and suffixes), and
        # binary32 literals with or without a fraction
        pat = (r'\b0x[0-9a-fA-F]{1,8}\b(?![.pP])|(?<![\w.])[0-9]{1,10}(?![\w.])'
               r'|\b0x[0-9a-fA-F](?:\.[0-9a-fA-F]+)?p[-+]?[0-9]+f\b')
        ws = {w for w in re.findall(pat, text) if 'p' in w or int(w, 0) < 2 ** 32}
        return ''.join(w + '\n' for w in sorted(ws))

    def manifest(self, name, fields):
        """The manifest's lines, split into `fields` fields (the last one takes the rest, if any)."""
        rows = []
        for line in self.o(name).read_text(encoding='utf-8').splitlines():
            if line.strip():
                parts = line.split(None, fields - 1)
                rows.append(parts + [''] * (fields - len(parts)))
        return rows

    def differential(self, txt_c, txt_lean, lean_args):
        """Compare the C's results (already in txt_c) with FloatLib's semantics, bit for bit."""
        with open(self.o(txt_lean), 'wb') as f:
            run('lake', 'env', 'lean', '--run', lean_args, stdout=f)
        # CRLF from a C runtime that writes text mode (Windows) is the same line
        a, b = (self.o(t).read_bytes().replace(b'\r\n', b'\n') for t in (txt_c, txt_lean))
        if a != b:
            la, lb = a.split(b'\n'), b.split(b'\n')
            i = next((i for i, (x, y) in enumerate(zip(la, lb)) if x != y), min(len(la), len(lb)))
            fail(f'{self.o(txt_c)} {self.o(txt_lean)} differ: line {i + 1}')
        n = a.count(b'\n')
        say(f'differential test: {n} results identical')


# The MPFR test of each family of two arguments: the first matching prefix.
RANDOM2 = [('mathri_hypotf_', 'random_hypotf.c'), ('mathri_hypot_', 'random_hypot.c'),
           ('mathri_atan2f_', 'random_atan2f.c'), ('mathri_atan2_', 'random_atan2.c')]
LAYERS = [('mathri', None), ('mathri_ref', '-DMATHRI_VEC_REFERENCE'),
          ('mathri_nb', '-DMATHRI_VEC_NO_BUILTINS'), ('mathri_fb', '-DMATHRI_VEC_FALLBACK')]


def check2(c, bits, lanes, scripts):
    """The functions of two arguments of one format (manifest2.txt, bits 32 or 64): against MPFR on
    random and hard pairs, the SPMD versions against the scalar function on pairs (tests/vec2.c),
    the rounding-mode guard, and the differential test (tests/DiffEval2.lean)."""
    npairs = os.environ.get('NPAIRS') or '1000000'
    f64 = ['-DMATHRI_TEST_F64'] if bits == 64 else []
    common_c = c.common(*scripts, 'tests/vec2.c', 'tests/rmode.c')
    common_d = c.common(*scripts, 'tests/diff2.c', 'tests/DiffEval2.lean')
    rows = [r for r in c.manifest('manifest2.txt', 4)
            if r[1] == str(bits) and not (c.nofma and r[3] == 'fma')]
    diffs = []
    for name, b, p, req in rows:
        line = f'{name} {b} {p} {req}'
        if not c.cached(name, 'diff', c.key(common_d, name, line)):
            diffs.append(name)
        harness = next(h for pre, h in RANDOM2 if name.startswith(pre))
        k = c.key(common_c, name, f'{line} {npairs} {file_hash("tests/" + harness)}')
        if c.cached(name, 'c', k):
            say(f'{name}: passed before')
            continue

        # Against MPFR: bit for bit (p = cr), else within 2^p ulp.
        say(f'{name}: ', end='')
        c.link(f'random_{name}', f'-DFN={c.impl(name)}', f'-DP={-1 if p == "cr" else p}', c.mpfr_inc,
               f'tests/{harness}', c.o('mathri.o'), c.mpfr_lib, '-lm')
        c.run_exe(f'random_{name}', npairs)

        # SPMD: every version against the scalar function, with every layer.
        for o, _ in LAYERS:
            for L in lanes:
                c.link(f'vec2_{name}', '-D_POSIX_C_SOURCE=200809L', f'-DFN={c.impl(name)}',
                       f'-DLANES={L}', f64, f'-I{c.out}', 'tests/vec2.c', c.o(f'{o}.o'))
                say(f'{o}: ', end='')
                c.run_exe(f'vec2_{name}', npairs)

        # Rounding modes, as for one argument.
        c.link(f'rmode_{name}', '-frounding-math', '-DMATHRI_TEST_ARGS2', f64, f'-DFN={c.impl(name)}',
               f'-I{c.out}', 'tests/rmode.c', c.o('mathri.o'))
        c.run_exe(f'rmode_{name}', 1048576 if bits == 32 else 262144)
        c.passed(name, 'c', k)

    if not diffs:
        say(f'differential test (two binary{bits} arguments): passed before')
        return
    n = 20000 if bits == 32 else 2000
    txt = f'diff2_{bits}'
    with open(c.o(f'{txt}_c.txt'), 'wb') as f:
        for name in diffs:
            c.link(f'diff2_{name}', f'-DFN={c.impl(name)}', f64, f'-I{c.out}', 'tests/diff2.c',
                   c.o('mathri.o'))
            c.run_exe(f'diff2_{name}', n, stdout=f)
    c.differential(f'{txt}_c.txt', f'{txt}_lean.txt',
                   ['tests/DiffEval2.lean', n, 'nofma' if c.nofma else 'all', diffs])
    for name, b, p, req in rows:
        if name in diffs:
            c.passed(name, 'diff', c.key(common_d, name, f'{name} {b} {p} {req}'))
