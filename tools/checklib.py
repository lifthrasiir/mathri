"""Shared by tools/check_c.py and tools/check_c64.py: running the compiler and the tests, emitting the
certified C, and the cache of passed tests."""
import concurrent.futures
import hashlib
import os
import platform
import re
import shlex
import subprocess
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from buildpar import BACKSTOP as BUILDPAR_BACKSTOP  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
EXE = '.exe' if sys.platform == 'win32' else ''
LIB = '.lib' if sys.platform == 'win32' else '.a'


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


def run(*args, stdin=None, stdout=None, capture=False, env=None):
    """Run a command (nested lists flattened, empty and None arguments dropped); exit with its status
    if it fails. With `capture`, return its standard output. `env`: its environment, if not ours."""
    cmd = flat(args)
    sys.stdout.flush()
    with open(stdin, 'rb') if stdin else open(os.devnull, 'rb') as fin:
        p = subprocess.run(cmd, stdin=fin, stdout=subprocess.PIPE if capture else stdout,
                           text=capture or None, env=env)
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


def is_nan_word(t):
    """Whether a hex word of 8 (binary32) or 16 (binary64) digits is a NaN."""
    try:
        v = int(t, 16)
    except ValueError:
        return False
    if len(t) == 8:
        return (v >> 23) & 0xff == 0xff and v & 0x7fffff != 0
    if len(t) == 16:
        return (v >> 52) & 0x7ff == 0x7ff and v & 0xfffffffffffff != 0
    return False


def same_but_nan(x, y):
    """Whether two result lines differ only in words that are NaNs on both sides."""
    tx, ty = x.split(), y.split()
    return len(tx) == len(ty) and all(
        u == v or (is_nan_word(u.decode()) and is_nan_word(v.decode())) for u, v in zip(tx, ty))


def sha(data):
    return hashlib.sha256(data).hexdigest()


def file_hash(path):
    return sha(Path(path).read_bytes())


class Check:
    """The settings of a run: the C (c/, emitted unless LEAN=0), the output directory, the compiler
    and its flags."""

    def __init__(self, default_out):
        os.chdir(ROOT)
        self.nofma = os.environ.get('NOFMA', '0') == '1'
        self.lean = os.environ.get('LEAN', '1') != '0'
        self.src = Path(os.environ.get('MATHRI_C') or 'c')
        self.out = Path(sys.argv[1] if len(sys.argv) > 1 else
                        default_out + ('-nofma' if self.nofma else ''))
        self.out.mkdir(parents=True, exist_ok=True)
        self.libs = {}
        self.cc = shlex.split(os.environ.get('CC') or 'cc')
        # The tests call the programs under their own names (mathri_impl_*), and enumerate them.
        # -Wno-psabi: GCC's note on the calling convention of wide vectors (c/internal.h).
        self.cflags = ['-std=c99', '-O2', '-ffp-contract=off', '-Wall', '-Wextra', '-Werror',
                       '-Wno-psabi', '-DMATHRI_IMPLS=1']
        if self.nofma:
            self.cflags.append('-DMATHRI_NO_FMA')
        else:
            self.target_fma()
        # NTHREADS, or the CPUs the process may run on (its affinity: taskset, start /affinity).
        self.ncpu = (int(os.environ.get('NTHREADS') or 0)
                     or getattr(os, 'process_cpu_count', os.cpu_count)() or 1)
        self.mpfr = mpfr_prefix()
        self.check_all = os.environ.get('CHECK_ALL', '0') == '1'

    def target_fma(self):
        """Without NOFMA, test the FMA build. Baseline x86-64 has no FMA, and there the C would
        silently build without it: add -march=native, and stop if even that has none."""
        def defined():
            return run(self.cc, self.cflags, '-dM', '-E', '-x', 'c', '-', capture=True).split()
        d = defined()
        if '__FMA__' in d or not ('__x86_64__' in d or '__i386__' in d):
            return
        self.cflags.append('-march=native')
        say('x86 target without FMA: adding -march=native')
        if '__FMA__' not in defined():
            fail('this x86 CPU has no FMA: test the FMA-free build with NOFMA=1')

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
        """Compile and link a test program EXE into the output directory. On Windows a program just
        run can stay open for a moment (the scanner), and ld then fails with status 5 rewriting it:
        it is removed first, waiting for it if need be."""
        out = Path(self.exe(exe))
        for _ in range(50 if sys.platform == 'win32' else 0):
            try:
                out.unlink(missing_ok=True)
                break
            except PermissionError:
                time.sleep(0.1)
        run(self.cc, self.cflags, *args, '-o', out)

    def run_exe(self, exe, *args, stdin=None, stdout=None):
        """Run a test program of the output directory (standard input empty unless `stdin`)."""
        run(self.exe(exe), *args, stdin=stdin, stdout=stdout)

    def run_flags(self, exe, n, p):
        """Run a test of the exception flags (tests/flags32.c, tests/flags_sample.c), which prints
        a count per kind of deviation and exits 1 on any. Only `_cr` promises Annex F's flags (see
        the README), so the deviations of another accuracy (p) are a warning; a crash still fails."""
        cmd = flat([self.exe(exe), n])
        sys.stdout.flush()
        with open(os.devnull, 'rb') as fin:
            r = subprocess.run(cmd, stdin=fin)
        if r.returncode == 1 and p != 'cr':
            say(f'warning: {exe}: the flags above deviate from Annex F, which _p{p} does not promise')
        elif r.returncode != 0:
            fail(f'{shlex.join(cmd)}: exit {r.returncode}')

    @property
    def mpfr_inc(self):
        return f'-I{self.mpfr}/include'

    @property
    def mpfr_lib(self):
        return [f'-L{self.mpfr}/lib', '-lmpfr', '-lgmp']

    @staticmethod
    def lean_exe(name):
        """A native program of the lakefile (`mathri-emit`, `diff-eval`, ...)."""
        return (Path('.lake/build/bin') / (name + EXE)).resolve()

    @property
    def inc(self):
        """The flag that finds mathri.h."""
        return f'-I{self.src}'

    def emit(self):
        """Emit the certified C into c/, unless it is newer than the emitter, which Lake relinks
        whenever a module it imports changes. FORCE_EMIT=1 emits anyway; LEAN=0 takes c/ as it is
        (and skips the differential tests)."""
        if not self.lean:
            say('c/: as it is (LEAN=0)')
            return
        # The modules by tools/buildpar.py: under a watchdog (tools/leanw.py), within its cap, its
        # own backstop left out; on NTHREADS threads if set. Then the programs, Lake on as many.
        build, env = [sys.executable, ROOT / 'tools' / 'buildpar.py'], dict(os.environ)
        if cap := os.environ.get('LEANW_CAP_GB'):
            build += ['--budget', f'{float(cap) / BUILDPAR_BACKSTOP:.1f}']
            env['BUILDPAR_UNDER_LEANW'] = '1'
        if n := os.environ.get('NTHREADS'):
            build += ['--jobs', n]
            env['LEAN_NUM_THREADS'] = n
        run(*build, env=env)
        # One at a time: each imports every certified program (tools/leancaps.txt), and together
        # they reached 19 GB.
        for exe in ('mathri-emit', 'diff-eval', 'diff-eval64', 'diff-eval2'):
            run('lake', 'build', exe, env=env)
        h = self.src / 'internal.h'
        if (os.environ.get('FORCE_EMIT', '0') == '1' or not h.exists()
                or self.lean_exe('mathri-emit').stat().st_mtime > h.stat().st_mtime):
            run(self.lean_exe('mathri-emit'), self.src)
        else:
            say('c/: up to date')
        try:
            changed = subprocess.run(['git', 'status', '--porcelain', '--', str(self.src)],
                                     capture_output=True, text=True).stdout
        except OSError:
            changed = ''
        if changed.strip():
            say('c/: differs from the commit (git status c/)')

    def sources(self):
        """The C files to compile."""
        s = self.src
        return [s / 'impls.c',
                *(f for d in ('impl', 'shared', 'table') for f in sorted((s / d).glob('*.c')))]

    def objects(self, *pairs):
        """objects((NAME, FLAG), ...): compile the C to the objects of NAME with FLAG (None for
        none), every file in parallel, and archive them (self.lib(NAME)). An object is kept when it
        is newer than its source and every header, and was compiled with the same command."""
        srcs = self.sources()
        s = self.src
        headers = [s / 'mathri.h', s / 'internal.h', s / 'tables.h', s / 'prelude.h',
                   *(s / 'inline').glob('*.h')]
        newest = max(h.stat().st_mtime for h in headers)
        version = run(self.cc, '--version', capture=True)
        jobs, stamps, archives = [], [], []
        for name, flag in pairs:
            d = self.o(f'obj/{name}')
            d.mkdir(parents=True, exist_ok=True)
            # -fstack-usage: each object's frame sizes beside it (.su), for check_object
            extra = self.fallback_flags() if flag == '-DMATHRI_VEC_FALLBACK' else []
            cmd = flat([self.cc, self.cflags, flag, extra, '-fstack-usage'])
            stamp, sig = d / 'command.txt', shlex.join(cmd) + '\n' + version
            same = stamp.exists() and stamp.read_text(encoding='utf-8') == sig
            objs = []
            for src in srcs:
                obj = d / f'{src.parent.name}_{src.stem}.o'
                objs.append(obj)
                fresh = obj.exists() and obj.stat().st_mtime > max(src.stat().st_mtime, newest)
                if not (same and fresh):
                    jobs.append(cmd + ['-c', str(src), '-o', str(obj)])
            stale = len(jobs)
            for obj in d.glob('*.o'):
                if obj not in objs:
                    obj.unlink()
                    obj.with_suffix('.su').unlink(missing_ok=True)
                    stale += 1
            lib = self.o(f'obj/{name}{LIB}')
            if stale or not lib.exists() or not same:
                archives.append((lib, objs))
            self.libs[name] = lib
            stamps.append((stamp, sig))
        say(f'compiling {len(jobs)} file(s)')
        sys.stdout.flush()
        with concurrent.futures.ThreadPoolExecutor(self.ncpu) as ex:
            for cmd, p in zip(jobs, ex.map(subprocess.run, jobs)):
                if p.returncode != 0:
                    fail(f'{shlex.join(cmd)}: exit {p.returncode}')
        ar = os.environ.get('AR') or ('llvm-ar' if sys.platform == 'win32' else 'ar')
        for lib, objs in archives:
            # Built under a name of this process's own and renamed: check_c and check_c64 share
            # the directory and may run at once, and a half-written archive would be kept (its
            # objects are fresh).
            tmp = lib.with_name(f'{lib.stem}.{os.getpid()}{LIB}')
            tmp.unlink(missing_ok=True)
            # In chunks: on one command line the object paths pass Windows' 32K limit (Apple's ar reads no @file).
            for i in range(0, len(objs), 256):
                run(ar, 'rcs' if i + 256 >= len(objs) else 'rc', tmp, *objs[i:i + 256])
            os.replace(tmp, lib)
        for stamp, sig in stamps:
            stamp.write_text(sig, encoding='utf-8')

    def lib(self, name='mathri'):
        """The archive of the objects compiled by objects() under NAME."""
        return self.libs[name]

    @staticmethod
    def symbols(text):
        """The symbol names of nm's output (its lines that name a file left out)."""
        return {line.split()[-1] for line in text.splitlines()
                if line.strip() and not line.endswith(':')}

    def undefined(self, obj):
        """The symbols an object needs from outside."""
        return set(run(os.environ.get('NM') or 'nm', '-u', obj, capture=True).split()) - {'U'}

    def outside(self, lib):
        """The symbols the archive LIB needs from outside but those of `mathri_fail` (the report of
        a program that cannot round, from the C library) and the stack protector, which some Linux
        distributions' compilers insert by default; it fails on a symbol defined twice."""
        # `mathri_fail` alone, shared/fail.c, compiled as the reference
        self.compile('-c', self.src / 'shared' / 'fail.c', '-o', self.o('fail_ref.o'))
        allowed = self.undefined(self.o('fail_ref.o')) | {'__stack_chk_fail'}
        nm = os.environ.get('NM') or 'nm'
        undef = self.symbols(run(nm, '-u', lib, capture=True))
        defined = [line.split()[-1] for line in
                   run(nm, '-g', '--defined-only', lib, capture=True).splitlines()
                   if line.strip() and not line.endswith(':')]
        # MinGW's `.refptr.X`, the address of X for code that may find it in a DLL, sits in a
        # link-once section of every object that reads X: the linker keeps one
        dup = {d for d in defined if defined.count(d) > 1 and not d.startswith('.refptr.')}
        if dup:  # the archive links one of them silently
            fail('symbols defined twice: ' + ' '.join(sorted(dup)))
        return undef - set(defined) - allowed

    def check_object(self):
        """The objects need no symbol from outside but those of `mathri_fail`, no function has a
        stack frame past a page (`check_frames`), and without FMA they hold no FMA instruction."""
        undef = self.outside(self.lib())
        if undef:
            fail('symbols from outside: ' + ' '.join(sorted(undef)))
        say('nm -u: only those of mathri_fail')
        self.check_frames()
        if self.nofma:
            dis = run(os.environ.get('OBJDUMP') or 'objdump', '-d', self.lib(), capture=True)
            if re.search(r'\s(v?fn?m(add|sub)|fml[as])', dis, re.I):
                fail('an FMA instruction in the objects built without FMA')
            say('no FMA instruction')

    def check_frames(self, name='mathri', page=4096):
        """No function of the objects of NAME has a stack frame larger than a page: past it, the
        compiler probes the stack with a call (`___chkstk_darwin` on Darwin, `__chkstk` on Windows),
        a symbol from outside. The sizes are those the compiler reports (-fstack-usage, objects());
        a long chain of SPMD tests whose values stay live is the usual cause. Compilers for Linux
        call nothing there, and spill more or less than those of the other targets: it is reported,
        not a failure (check_object would find a call)."""
        frames = []
        for su in sorted(self.lib(name).with_suffix('').glob('*.su')):
            for line in su.read_text(encoding='utf-8').splitlines():
                # `file:line[:col]:function<TAB>bytes<TAB>qualifiers`
                parts = line.split('\t')
                if len(parts) >= 2 and parts[1].strip().isdigit():
                    frames.append((int(parts[1]), parts[0].rsplit(':', 1)[-1]))
        if not frames:
            fail(f'{name}: no stack usage (.su) beside the objects')
        big = sorted((f for f in frames if f[0] > page), reverse=True)
        if big:
            (say if sys.platform == 'linux' else fail)(
                f'stack frames past {page} bytes: ' + ', '.join(f'{f} ({n})' for n, f in big))
        n, f = max(frames)
        say(f'largest stack frame: {n} bytes ({f})')

    def check_exports(self):
        """Every public name against the program it runs, bit for bit (tests/exports.c)."""
        # Named after the script: check_c and check_c64 share the output directory and may run at once.
        exe = 'exports_' + Path(sys.argv[0]).stem
        self.link(exe, self.inc, 'tests/exports.c', self.lib())
        self.run_exe(exe, '2000')

    def check_default_link(self):
        """The library as c/Makefile builds it, without MATHRI_IMPLS, links every public name of
        abi/exports.txt: a program that takes the address of each pulls in every object and what
        it calls (a program another runs outside round-to-nearest, MATHRI_RM_ALT, among them).
        Wide vector versions are left out where mathri.h does not declare them: their lane guards
        (MATHRI_VEC256, MATHRI_VEC512) need AVX or AVX-512 on x86. Every other name must be
        declared."""
        names = [line.split()[0] for line in
                 (ROOT / 'abi' / 'exports.txt').read_text(encoding='utf-8').splitlines()
                 if line.strip() and not line.startswith('#')]
        flags = self.cflags
        self.cflags = [f for f in flags if f != '-DMATHRI_IMPLS=1']
        try:
            declared = set(re.findall(r'\b(mathri_\w+)\s*\(', run(
                self.cc, self.cflags, '-E', '-P', '-x', 'c', self.src / 'mathri.h', capture=True)))
            bad = [n for n in names if n not in declared and not re.search(r'_x(4|8|16)$', n)]
            if bad:
                fail('mathri.h does not declare ' + ' '.join(bad))
            left = len(names)
            names = [n for n in names if n in declared]
            left -= len(names)
            self.objects(('default', None))
            # named here: the linker's own report can be lost (MinGW under MSYS)
            undef = self.outside(self.lib('default'))
            if undef:
                fail('the default build needs symbols from outside: ' + ' '.join(sorted(undef)))
            # declared as arrays, not by their prototypes: only the link is tested; the table is
            # external, so that the compiler keeps every address in it
            src = self.o('default_link.c')
            src.write_text(''.join(f'extern char {n}[];\n' for n in names) +
                           'void *const mathri_default_link[] = {\n' +
                           ''.join(f'  {n},\n' for n in names) +
                           '};\nint main(void) { return 0; }\n', encoding='utf-8')
            exe = 'default_link_' + Path(sys.argv[0]).stem
            self.link(exe, src, self.lib('default'))
            self.run_exe(exe)
        finally:
            self.cflags = flags
        say(f'default build (no MATHRI_IMPLS): {len(names)} public names link' +
            (f' ({left} wide vector versions not declared for this target)' if left else ''))

    def own_scalar(self, name):
        """Whether the scalar function of the program `name` runs another program than its SPMD
        versions (Mathri.Registry.Rung.spmd): impls.c gives them other theorems."""
        thms = {}
        rows = re.findall(r'\{"(\w+)", "\w+", \d+, [^,]*, [^,]*, (\d+), \d+, (\w+), "([^"]*)"',
                          (Path(self.src) / 'impls.c').read_text(encoding='utf-8'))
        for n, lanes, flags, thm in rows:
            nofma = 'NOFMA' in flags
            # the row of this build: the FMA-free one where the two differ
            if n == name and (nofma == self.nofma or not nofma and int(lanes) not in thms):
                thms[int(lanes)] = thm
        return len(set(thms.values())) > 1

    def spmd_fn(self, name, p, bits, args=1):
        """-DFN for the tests of the SPMD versions of `name` against a scalar function: the scalar
        function itself, or, where it runs another program and is not correctly rounded (their
        results differ), the narrowest SPMD version (tests/spmd_ref.h)."""
        if p in ('cr', 'in') or not self.own_scalar(name):
            return [f'-DFN={self.impl(name)}']
        return ['-DFN=mathri_spmd_ref', f'-DSPMD_OF={self.impl(name)}', '-DSPMD_F64' * (bits == 64),
                '-DSPMD_ARGS2' * (args == 2), '-include', 'tests/spmd_ref.h']

    def rmode_fns(self, name, p, bits, args=1):
        """The -DFN flags of each run of tests/rmode.c: the scalar function with its SPMD versions,
        or each alone where they run different programs (spmd_fn)."""
        fn = self.spmd_fn(name, p, bits, args)
        return [fn] if len(fn) == 1 else [[f'-DFN={self.impl(name)}', '-DMATHRI_TEST_SCALAR'], fn]

    def fallback_flags(self):
        """GCC 12 and 13, tuned for an Intel CPU with AVX-512, vectorize the per-lane loops of
        MATHRI_VEC_FALLBACK to wrong code (log2p1_p5_x8, exp2m1_p10_x8, …: lanes with the value of
        an arm they did not take). Right with GCC 14, clang, -O1 and without the loop vectorizer."""
        m = dict(re.findall(r'^#define (__GNUC__|__clang__|__AVX512F__) (\d+)$', run(
            self.cc, self.cflags, '-dM', '-E', '-x', 'c', '-', capture=True), re.M))
        old = '__clang__' not in m and '__AVX512F__' in m and int(m.get('__GNUC__', 99)) < 14
        return ['-fno-tree-loop-vectorize'] if old else []

    def macros(self):
        return run(self.cc, self.cflags, '-E', '-dM', '-x', 'c', self.src / 'internal.h',
                   capture=True)

    # The cache of passed tests: cache/NAME.STAGE holds the key the stage passed with. A function's
    # key covers its whole C (files()), the shared C, the given test sources and scripts, the
    # compiler and the flags; CHECK_ALL=1 ignores the cache.

    def files(self, name):
        """The files of a program's C: impl/NAME.c (NAME without mathri_), and the headers, shared
        functions and tables it needs, directly or not."""
        s = self.src
        if not hasattr(self, '_own'):
            self._own = {f.stem: f for f in (s / 'shared').glob('*.c')}
            self._own.update({'tab_' + f.stem: f for f in (s / 'table').glob('*.c')})
        todo, seen = [s / 'impl' / (name[len('mathri_'):] + '.c')], []
        while todo:
            f = todo.pop()
            if f in seen:
                continue
            seen.append(f)
            text = f.read_text(encoding='utf-8')
            todo += [s / h for h in re.findall(r'#include "\.\./(inline/\w+\.h)"', text)]
            todo += [self._own[n] for n in re.findall(r'\bmathri_(\w+)', text) if n in self._own]
        return seen

    def common(self, *files):
        """The part of the keys shared by every function."""
        version = run(self.cc, '--version', capture=True)
        data = b''.join(Path(f).read_bytes() for f in (self.src / 'mathri.h', self.src / 'internal.h',
                                                        self.src / 'tables.h', self.src / 'prelude.h',
                                                        *files))
        return sha(data + f'{shlex.join(self.cc + self.cflags)}\n{version}'.encode())

    def key(self, common, name, line):
        return sha(f'{common} {line}\n'.encode() + b''.join(f.read_bytes() for f in self.files(name)))

    def cached(self, name, stage, key):
        f = self.o(f'cache/{name}.{stage}')
        return not self.check_all and f.exists() and f.read_text(encoding='utf-8').strip() == key

    def passed(self, name, stage, key):
        self.o('cache').mkdir(parents=True, exist_ok=True)
        self.o(f'cache/{name}.{stage}').write_text(key + '\n', encoding='utf-8')

    def words(self, name):
        """The 32-bit constants of the function's C (words and float literals), one a line; the
        SPMD samples take each of them, plus and minus 1."""
        text = ''.join(f.read_text(encoding='utf-8') for f in self.files(name))
        # 32-bit integers in hex or decimal (the printer drops leading zeros and suffixes), and
        # binary32 literals with or without a fraction
        pat = (r'\b0x[0-9a-fA-F]{1,8}\b(?![.pP])|(?<![\w.])[0-9]{1,10}(?![\w.])'
               r'|\b0x[0-9a-fA-F](?:\.[0-9a-fA-F]+)?p[-+]?[0-9]+f\b')
        ws = {w for w in re.findall(pat, text) if 'p' in w or int(w, 0) < 2 ** 32}
        return ''.join(w + '\n' for w in sorted(ws))

    def manifest(self, name, fields):
        """The manifest's lines, split into `fields` fields (the last one takes the rest, if any)."""
        rows = []
        for line in (self.src / name).read_text(encoding='utf-8').splitlines():
            if line.strip():
                parts = line.split(None, fields - 1)
                rows.append(parts + [''] * (fields - len(parts)))
        return rows

    def differential(self, txt_c, txt_lean, lean_args):
        """Compare the C's results (already in txt_c) with FloatLib's semantics, bit for bit; False
        when skipped (LEAN=0)."""
        if not self.lean:
            say('differential test: skipped (LEAN=0)')
            return False
        with open(self.o(txt_lean), 'wb') as f:
            run(self.lean_exe(lean_args[0]), lean_args[1:], stdout=f)
        # CRLF from a C runtime that writes text mode (Windows) is the same line
        a, b = (self.o(t).read_bytes().replace(b'\r\n', b'\n') for t in (txt_c, txt_lean))
        nans = 0
        if a != b:
            # Each line names its program and input, so the order does not matter: the C lists a
            # family's programs in the order of its FMA ladder, Lean in that of the target's ladder
            # (an FMA-free `rungAt` may run them in another order).
            la, lb = sorted(a.split(b'\n')), sorted(b.split(b'\n'))
            # Off AArch64 the hardware's default NaN differs from FloatLib's (x86: sign set), so
            # there two NaNs are the same result; on AArch64 the payloads must match too.
            loose = not re.match(r'(arm64|aarch64)', platform.machine().lower())
            if len(la) != len(lb):
                fail(f'{self.o(txt_c)} {self.o(txt_lean)} differ: {len(la)} lines against {len(lb)}')
            for x, y in zip(la, lb):
                if x == y:
                    continue
                if loose and same_but_nan(x, y):
                    nans += 1
                    continue
                fail(f'{self.o(txt_c)} {self.o(txt_lean)} differ: {x!r} against {y!r} (sorted)')
        n = a.count(b'\n')
        say(f'differential test: {n} results identical' +
            (f' ({nans} with NaNs of different bits, as the hardware makes them)' if nans else ''))
        return True


# The MPFR test of each family of two arguments: the first matching prefix.
RANDOM2 = [('mathri_hypotf_in', 'random_hypotf_in.c'), ('mathri_hypotf_', 'random_hypotf.c'),
           ('mathri_hypot_in', 'random_hypot_in.c'), ('mathri_hypot_', 'random_hypot.c'),
           ('mathri_atan2f_', 'random_atan2f.c'), ('mathri_atan2_', 'random_atan2.c'),
           ('mathri_atan2pif_', 'random_atan2pif.c'),
           ('mathri_atan2pi_', 'random_atan2pi.c'),
           ('mathri_powf_', 'random_powf.c'), ('mathri_powrf_', 'random_powf.c'),
           ('mathri_pownf_', 'random_pownf.c'), ('mathri_pown_', 'random_pown64.c'),
           ('mathri_pow_', 'random_pow64.c'),
           ('mathri_powr_', 'random_pow64.c'),
           ('mathri_rootnf_', 'random_rootn.c'), ('mathri_rootn_', 'random_rootn64.c'),
           ('mathri_compoundnf_', 'random_compoundn.c'), ('mathri_compoundn_', 'random_compoundn64.c')]
LAYERS = [('mathri', None), ('mathri_ref', '-DMATHRI_VEC_REFERENCE'),
          ('mathri_nb', '-DMATHRI_VEC_NO_BUILTINS'), ('mathri_fb', '-DMATHRI_VEC_FALLBACK')]

# The poles of the functions (tests/flags32.c, tests/flags_sample.c: POLE), and those whose zero
# result from a nonzero first argument is an underflow (ZERO_UF).
POLES = {'log': 1, 'log2': 1, 'log10': 1, 'atanh': 2, 'tanpi': 3, 'pow': 4, 'pown': 4, 'powr': 4, 'rootn': 4,
         'log1p': 5, 'log2p1': 5, 'log10p1': 5, 'compoundn': 6, 'tgamma': 1, 'lgamma': 7, 'rsqrt': 1}
ZERO_UF = ('exp', 'exp2', 'exp10', 'log10p1', 'atan2', 'atan2pi', 'pow', 'pown', 'powr')


def any_mode(ctext, impl, nofma):
    """Whether the program `impl` of the C file `ctext` is printed without the rounding-mode guard in
    this build (mathri-emit's comment): with FMA, a program of `Mathri.Registry.anyModes32` (or
    `anyModes32Of2`, `altModes32`); without, the same when it has no FMA-free variant or when the
    variant is in `anyModes32NoFma` (otherwise the FMA-free program keeps its guard)."""
    if f'{impl}: ' not in ctext:
        return False
    main = 'In every rounding mode, without the rounding-mode guard' in ctext
    if not nofma:
        return main
    return ('Without hardware FMA, in every rounding mode, without the rounding-mode guard' in ctext
            or (main and 'the FMA-free program keeps it' not in ctext))


def family(name):
    """A function's family, either format: mathri_log2_p0 and mathri_log2f_cr -> log2."""
    return name.removeprefix('mathri_').split('_')[0].removesuffix('f')


def flag_defs(name):
    """The definitions tests/flags_sample.c takes for a function."""
    f = family(name)
    return ([f'-DPOLE={POLES.get(f, 0)}'] + ['-DZERO_UF'] * (f in ZERO_UF) +
            ['-DHYPOT'] * (f == 'hypot') + ['-DEXP2'] * (f == 'exp2') +
            ['-DPOW'] * (f in ('pow', 'pown', 'powr')) + ['-DROOTN'] * (f == 'rootn') +
            ['-DCOMPOUND'] * (f == 'compoundn'))


def rows2(c, bits):
    """check2's rows (manifest2.txt and manifestn.txt) of one format; with ONLY=REGEX, those whose
    name matches REGEX from the start."""
    only = os.environ.get('ONLY')
    return [r for r in c.manifest('manifest2.txt', 4) + c.manifest('manifestn.txt', 4)
            if r[1] == str(bits) and r[3] != ('fma' if c.nofma else 'nofma')
            and not (only and not re.match(only, r[0]))]


def check2(c, bits, lanes, scripts):
    """The functions of two arguments of one format (manifest2.txt, bits 32 or 64): against MPFR on
    random and hard pairs, the SPMD versions against the scalar function on pairs (tests/vec2.c),
    the rounding-mode guard, the exception flags (tests/flags_sample.c), and the differential test
    (tests/DiffEval2.lean); with ONLY=REGEX, only the rows of rows2(). An interval version
    (p = in) gets its own harness (lo = RD, hi = RU against MPFR) and -DMATHRI_TEST_IN elsewhere; a
    function of a float or double and a long long (manifestn.txt, pown) -DMATHRI_TEST_INT. A function
    correctly rounded in every mode (MATHRI_RM_DIR2, Mathri.Dir32Of2) gets -DMATHRI_TEST_DIR in its
    harness (each directed mode against MPFR) and in tests/rmode.c (the SPMD versions as the scalar
    function in each mode); one proved in every mode without the guard (Mathri.AnyMode32Of2)
    -DMATHRI_TEST_ANY in its harness (each directed mode within 2^p ulp) and in tests/rmode.c. A
    correctly rounded pown or pownf runs tests/pown_window.c too: its overflow flag in the directed
    modes where |x^n| is between the largest finite value and the next power of two (rootnf's
    harness checks its own overflow window); a correctly rounded compoundnf tests/compoundn_window.c,
    the same around (1 + x)^n = 2^128 for |x| < 2^-29."""
    npairs = os.environ.get('NPAIRS') or '1000000'
    f64 = ['-DMATHRI_TEST_F64'] if bits == 64 else []
    common_c = c.common(*scripts, 'tests/spmd_ref.h', 'tests/vec2.c', 'tests/rmode.c', 'tests/flags_sample.c',
                        'tests/pown_window.c')
    common_d = c.common(*scripts, 'tests/diff2.c', 'tests/DiffEval2.lean')
    rows = rows2(c, bits)
    if not rows:
        return
    intargs = {r[0] for r in c.manifest('manifestn.txt', 4)}
    diffs = []
    for name, b, p, req in rows:
        line = f'{name} {b} {p} {req}'
        vfn = c.spmd_fn(name, p, bits, 2)
        own = len(vfn) > 1
        if not c.cached(name, 'diff', c.key(common_d, name, line)):
            diffs.append(name)
        harness = next(h for pre, h in RANDOM2 if name.startswith(pre))
        ctext = (Path(c.src) / 'impl' / f'{name[len("mathri_"):]}.c').read_text(encoding='utf-8')
        # MATHRI_RM_DIR2, MATHRI_RM_DIRN2 and, of an integer argument, MATHRI_RM_DIRI2, MATHRI_RM_DIRNI2
        # (DIRA… when the interval version runs in the caller's mode)
        dirm = p == 'cr' and re.search(r'MATHRI_RM_DIRA?N?I?2\(', ctext) is not None
        # a program proved in every rounding mode, printed without the guard (Mathri.AnyMode32Of2)
        anym = any_mode(ctext, c.impl(name), c.nofma)
        window = 'tests/compoundn_window.c' if dirm and bits == 32 and family(name) == 'compoundn' else None
        k = c.key(common_c, name,
                  f'{line} {npairs} {file_hash("tests/" + harness)}{" dir" if anym else ""}'
                  f'{file_hash(window) if window else ""}')
        if c.cached(name, 'c', k):
            say(f'{name}: passed before')
            continue

        # Against MPFR: bit for bit (p = cr), else within 2^p ulp; an interval version, both ends.
        say(f'{name}: ', end='')
        ival = ['-DMATHRI_TEST_IN'] if p == 'in' else []
        ival += ['-DMATHRI_TEST_INT'] * (name in intargs)
        dflags = (['-DMATHRI_TEST_DIR', '-frounding-math'] if dirm else
                  ['-DMATHRI_TEST_ANY', '-frounding-math'] if anym else [])
        c.link(f'random_{name}', f'-DFN={c.impl(name)}', f'-DP={-1 if p in ("cr", "in") else p}',
               ['-DPOWR'] * (family(name) == 'powr'), ival, dflags, c.mpfr_inc,
               f'tests/{harness}', c.lib(), c.mpfr_lib, '-lm')
        c.run_exe(f'random_{name}', npairs)
        if own:  # the SPMD versions' program, within the same bound
            say(f'{name} (SPMD): ', end='')
            c.link(f'random_{name}', vfn, f'-DP={p}', dflags, c.inc, c.mpfr_inc, f'tests/{harness}', c.lib(),
                   c.mpfr_lib, '-lm')
            c.run_exe(f'random_{name}', npairs)

        # SPMD: every version against the scalar function, with every layer.
        for o, _ in LAYERS:
            for L in lanes:
                c.link(f'vec2_{name}', '-D_POSIX_C_SOURCE=200809L', vfn,
                       f'-DLANES={L}', f64, ival, c.inc, 'tests/vec2.c', c.lib(o))
                say(f'{o}: ', end='')
                c.run_exe(f'vec2_{name}', npairs)

        # Rounding modes, as for one argument.
        for fn in c.rmode_fns(name, p, bits, 2):
            c.link(f'rmode_{name}', '-frounding-math', '-DMATHRI_TEST_ARGS2', f64, ival,
                   ['-DMATHRI_TEST_DIR'] if dirm else [],
                   ['-DMATHRI_TEST_DIR', '-DMATHRI_TEST_ANY'] if anym else [],
                   fn, c.inc, 'tests/rmode.c', c.lib(), '-lm')
            c.run_exe(f'rmode_{name}', 65536)
        # pown and pownf in the directed modes around the overflow threshold, where overflow
        # depends on whether |x^n| reaches 2^1024 (2^128): Mathri.Emit.Library.dirOverflow's test.
        if dirm and family(name) == 'pown':
            c.link(f'window_{name}', '-frounding-math', f64, f'-DFN={c.impl(name)}', c.inc,
                   c.mpfr_inc, 'tests/pown_window.c', c.lib(), c.mpfr_lib, '-lm')
            c.run_exe(f'window_{name}')
        if window:
            c.link(f'window_{name}', '-frounding-math', f'-DFN={c.impl(name)}', c.inc, c.mpfr_inc,
                   window, c.lib(), c.mpfr_lib, '-lm')
            c.run_exe(f'window_{name}')
        # Exception flags (C's Annex F, all but inexact), on sampled pairs; not of an interval
        # version, which is no C function.
        if p != 'in':
            c.link(f'flags2_{name}', '-DARGS2', *(['-DINTARG'] if name in intargs else []),
                   *(['-DF64'] if bits == 64 else []),
                   *flag_defs(name), f'-DFN={c.impl(name)}', c.inc, 'tests/flags_sample.c',
                   c.lib(), '-lm')
            say('flags: ', end='')
            c.run_flags(f'flags2_{name}', 1000000, p)
        c.passed(name, 'c', k)

    if not diffs:
        say(f'differential test (two binary{bits} arguments): passed before')
        return
    n = 20000 if bits == 32 else 2000
    txt = f'diff2_{bits}'
    with open(c.o(f'{txt}_c.txt'), 'wb') as f:
        for name in diffs:
            c.link(f'diff2_{name}', f'-DFN={c.impl(name)}', f64,
                   ['-DMATHRI_TEST_IN'] * any(r[0] == name and r[2] == 'in' for r in rows),
                   ['-DMATHRI_TEST_INT'] * (name in intargs), c.inc,
                   'tests/diff2.c', c.lib())
            c.run_exe(f'diff2_{name}', n, stdout=f)
    if not c.differential(f'{txt}_c.txt', f'{txt}_lean.txt',
                          ['diff-eval2', n, 'nofma' if c.nofma else 'all', diffs]):
        return
    for name, b, p, req in rows:
        if name in diffs:
            c.passed(name, 'diff', c.key(common_d, name, f'{name} {b} {p} {req}'))
