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
from collections import namedtuple
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from buildpar import BACKSTOP as BUILDPAR_BACKSTOP  # noqa: E402

# A program for Check.onepass: its accuracy, the rounding modes it is tested in (bits 1 RN, 2 RD, 4 RU,
# 8 RZ), the lanes of the SPMD versions to test besides (those that run a program of their own); and a
# function: its name (sin, powf), the test, its definitions and objects, the file of hard cases, more for
# the key, the format, the arguments.
Program = namedtuple('Program', 'name p modes spmd')
Onepass = namedtuple('Onepass', 'tab test defs objs hard extra bits args rows')

# A job of tests/driver.c for Check.drive: the build of the library (LAYERS), the test, the program, its
# options, and whether a failure is only a warning.
Job = namedtuple('Job', 'layer test name opts lax', defaults=(False,))

ROOT = Path(__file__).resolve().parent.parent
EXE = '.exe' if sys.platform == 'win32' else ''
LIB = '.lib' if sys.platform == 'win32' else '.a'


def say(*args, end='\n'):
    print(*args, end=end, flush=True)


def fail(msg):
    print(msg, file=sys.stderr, flush=True)
    sys.exit(1)


def remove(path):
    """Remove a file. On Windows a program just run can stay open for a moment (the scanner): wait for it if
    need be."""
    for _ in range(50 if sys.platform == 'win32' else 0):
        try:
            Path(path).unlink(missing_ok=True)
            return
        except PermissionError:
            time.sleep(0.1)
    Path(path).unlink(missing_ok=True)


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


def same_but_nan(x, y, payload=False):
    """Whether two result lines differ only in words that are NaNs on both sides; with payload, in
    nothing of these but the sign."""
    tx, ty = x.split(), y.split()

    def same(u, v):
        return u == v or (is_nan_word(u) and is_nan_word(v) and
                          (not payload or len(u) == len(v) and (int(u, 16) ^ int(v, 16)) << 1 == 1 << 4 * len(u)))
    return len(tx) == len(ty) and all(same(u.decode(), v.decode()) for u, v in zip(tx, ty))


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
        # The seconds a part of a job of tests/driver.c (at most a 16th of a program's test) may run.
        self.timeout = int(os.environ.get('TEST_TIMEOUT') or 120)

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
        """Compile and link a test program EXE into the output directory. It is removed first: on Windows
        ld fails with status 5 rewriting a program still open."""
        out = Path(self.exe(exe))
        remove(out)
        run(self.cc, self.cflags, *args, '-o', out)

    def run_exe(self, exe, *args, stdin=None, stdout=None):
        """Run a test program of the output directory (standard input empty unless `stdin`)."""
        run(self.exe(exe), *args, stdin=stdin, stdout=stdout)

    def run_all(self, tasks):
        """Compile, link and run test programs on every core, a thread each: tasks of (label, name of the
        program, arguments of the compiler, of the program, file of its standard input or None,
        whether exit status 1 is only a warning). The outputs come in the order of the tasks; the first
        failure stops the script. A program that passed is deleted."""
        def one(task):
            _, exe, link, args, stdin, _ = task
            self.link(exe, link)
            with open(stdin or os.devnull, 'rb') as fin:
                r = subprocess.run(flat([self.exe(exe), *args]), stdin=fin, stdout=subprocess.PIPE,
                                   stderr=subprocess.STDOUT, text=True)
            if r.returncode == 0:
                remove(self.exe(exe))
            return r.returncode, r.stdout
        with concurrent.futures.ThreadPoolExecutor(self.ncpu) as pool:
            for (label, exe, _, _, _, lax), r in [(t, pool.submit(one, t)) for t in tasks]:
                status, text = r.result()
                say(f'{label}: {text}', end='')
                if status == 1 and lax:
                    say(f'warning: {exe}: the flags above deviate from Annex F, which only _cr promises')
                elif status:
                    pool.shutdown(wait=False, cancel_futures=True)
                    fail(f'{label}: exit {status}')

    def drive(self, jobs, diff=None):
        """Run jobs of tests/driver.c, one program for each build of the library, on every core. `diff`:
        the file for the lines of the `diff` jobs. Returns the names of the programs that failed a test.
        A job that crashes or hangs ends the driver: it has failed, and the driver starts again with the
        jobs that are left, up to 5 times for a build. A driver whose jobs all passed is deleted (20 MB)."""
        failed = {}
        for layer in dict.fromkeys(j.layer for j in jobs):
            todo = {i: j for i, j in enumerate(jobs) if j.layer == layer}
            # named after the script: check_c and check_c64 share the directory
            exe = f'driver_{layer}_{Path(sys.argv[0]).stem}'
            self.link(exe, '-D_POSIX_C_SOURCE=200809L', '-frounding-math', self.inc, '-Itests',
                      'tests/driver.c', self.lib(layer), '-lm', '-lpthread')
            say(f'{layer}: {len(todo)} job(s)')
            deaths, alone, before = 0, [], sum(map(len, failed.values()))
            while todo:
                # after a death that names no job, those that were running, one by one
                batch = [alone.pop()] if alone else list(todo)
                ended, started, lost = self.drive_once(exe, {i: todo[i] for i in batch}, diff)
                for i, status in ended.items():
                    j = todo.pop(i)
                    if status and j.lax:
                        say(f'warning: {j.name}: the flags above deviate from Annex F, which only _cr promises')
                    elif status:
                        failed.setdefault(j.name, []).append(f'{j.test} ({layer})')
                if lost is None:
                    if len(ended) != len(batch):
                        fail(f'{exe}: exit 0 with {len(batch) - len(ended)} job(s) left')
                    continue
                deaths += 1
                who, why = lost
                running = [who] if who is not None else [i for i in started if i not in ended]
                if not running:
                    fail(f'{exe}: {why}')
                if len(running) > 1:
                    say(f'{exe}: {why} in one of: ' + ', '.join(f'{todo[i].name} ({todo[i].test})' for i in running))
                    alone = running
                    continue
                j = todo.pop(running[0])
                say(f'{j.name}: {j.test} ({layer}): {why}')
                failed.setdefault(j.name, []).append(f'{j.test} ({layer}): {why}')
                alone = [i for i in alone if i in todo]
                if deaths >= 5 and todo:
                    say(f'{layer}: {len(todo)} job(s) not run after {deaths} crashes or hangs')
                    for j in todo.values():
                        failed.setdefault(j.name, []).append(f'{j.test} ({layer}): not run')
                    break
            if sum(map(len, failed.values())) == before:
                remove(self.exe(exe))
                remove(self.o(f'{exe}.jobs'))
        for name, why in failed.items():
            say(f'FAILED {name}: {"; ".join(why)}')
        return set(failed)

    def drive_once(self, exe, jobs, diff):
        """One run of the driver: the status of each job that ended, the jobs that started, and None or
        (the job it died of or None, how)."""
        path = self.o(f'{exe}.jobs')
        path.write_text(''.join('\t'.join([str(i), j.test, j.name] + [
            f'{k}={int(v) if isinstance(v, bool) else v}' for k, v in j.opts.items()]) + '\n'
            for i, j in jobs.items()), encoding='utf-8')
        cmd = flat([self.exe(exe), path, self.ncpu, self.timeout, diff])
        ended, started, lost, text = {}, [], None, []
        with subprocess.Popen(cmd, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, encoding='utf-8') as p:
            for line in p.stdout:
                m = re.match(r'@(start|done|crash|hang) (\d+)(?: (\d+))?$', line)
                if not m:
                    text.append(line)
                    continue
                i = int(m[2])
                if m[1] == 'start':
                    started.append(i)
                elif m[1] == 'done':
                    ended[i] = int(m[3])
                elif m[1] == 'crash':
                    lost = i, f'crashed, signal {m[3]}'
                else:
                    lost = i, f'hangs: a part of it ran for more than {self.timeout} s (TEST_TIMEOUT)'
                if text and m[1] == 'done':
                    say(f'{jobs[i].layer}: ' + ''.join(text), end='')
                text = []
        if p.returncode == 2:
            fail(f'{shlex.join(cmd)}: exit 2')
        if p.returncode and lost is None:
            lost = None, f'died, exit {p.returncode}'
        return ended, started, lost

    def spmd_opts(self, name, p):
        """The options of the tests of the SPMD versions of `name`: `splat` where the scalar function runs
        another program and is not correctly rounded (their results differ), so that the reference is the
        narrowest SPMD version."""
        return {'splat': 1} if self.splat(name, p) else {}

    def splat(self, name, p):
        return p not in ('cr', 'in') and self.own_scalar(name)

    def own_lanes(self, name, p, bits, apart_):
        """The lanes of the SPMD versions that the random test runs besides the scalar function: the narrowest
        where they run a program of their own, and the first that runs another one still (apart)."""
        return tuple(sorted({n for n in (128 // bits if self.splat(name, p) else 0, apart_) if n}))

    def modes_jobs(self, name, p, opts):
        """The jobs `modes` of a program: the scalar function with its SPMD versions, or each alone where
        they run different programs."""
        if not self.splat(name, p):
            return [Job('mathri', 'modes', name, opts)]
        return [Job('mathri', 'modes', name, {**opts, 'alone': 1}), Job('mathri', 'modes', name, {**opts, 'splat': 1})]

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
        # The modules by tools/buildpar.py: under a watchdog (tools/runcap.py), within its cap, its
        # own backstop left out; on NTHREADS threads if set. Then the programs, Lake on as many.
        build, env = [sys.executable, ROOT / 'tools' / 'buildpar.py'], dict(os.environ)
        if cap := os.environ.get('RUNCAP_CAP_GB'):
            build += ['--budget', f'{float(cap) / BUILDPAR_BACKSTOP:.1f}']
            env['BUILDPAR_UNDER_RUNCAP'] = '1'
        if n := os.environ.get('NTHREADS'):
            build += ['--jobs', n]
            env['LEAN_NUM_THREADS'] = n
        run(*build, env=env)
        # One at a time: each imports every certified program (tools/runcaps.txt), and together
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
        s = self.src
        headers = [s / 'mathri.h', s / 'internal.h', s / 'tables.h', s / 'prelude.h',
                   *(s / 'inline').glob('*.h')]
        newest = max(h.stat().st_mtime for h in headers)
        version = run(self.cc, '--version', capture=True)
        jobs, stamps, archives = [], [], []

        def group(name, flags, srcs, newest):
            """The objects of one directory."""
            d = self.o(f'obj/{name}')
            d.mkdir(parents=True, exist_ok=True)
            # -fstack-usage: each object's frame sizes beside it (.su), for check_object
            cmd = flat([self.cc, flags, '-fstack-usage'])
            stamp, sig = d / 'command.txt', shlex.join(cmd) + '\n' + version
            same = stamp.exists() and stamp.read_text(encoding='utf-8') == sig
            objs = []
            for src in srcs:
                obj = d / f'{src.parent.name}_{src.stem}.o'
                objs.append(obj)
                fresh = obj.exists() and obj.stat().st_mtime > max(src.stat().st_mtime, newest)
                if not (same and fresh):
                    jobs.append(cmd + ['-c', str(src), '-o', str(obj)])
            for obj in d.glob('*.o'):
                if obj not in objs:
                    obj.unlink()
                    obj.with_suffix('.su').unlink(missing_ok=True)
            stamps.append((stamp, sig))
            return objs

        srcs = self.sources()
        # The tables see tables.h only, none of the macros of a build: one set of objects for all.
        tables = group('table', [f for f in self.cflags if f != '-DMATHRI_IMPLS=1'],
                       [f for f in srcs if f.parent.name == 'table'], (s / 'tables.h').stat().st_mtime)
        for name, flag in pairs:
            extra = self.fallback_flags() if flag == '-DMATHRI_VEC_FALLBACK' else []
            objs = group(name, [self.cflags, flag, extra], [f for f in srcs if f.parent.name != 'table'], newest)
            self.libs[name] = self.o(f'obj/{name}{LIB}')
            archives.append((self.libs[name], objs + tables))
        say(f'compiling {len(jobs)} file(s)')
        sys.stdout.flush()
        with concurrent.futures.ThreadPoolExecutor(self.ncpu) as ex:
            for cmd, p in zip(jobs, ex.map(subprocess.run, jobs)):
                if p.returncode != 0:
                    fail(f'{shlex.join(cmd)}: exit {p.returncode}')
        ar = os.environ.get('AR') or ('llvm-ar' if sys.platform == 'win32' else 'ar')
        for lib, objs in archives:
            # An archive is kept when it is newer than its objects, and of the same ones.
            members, names = lib.with_suffix('.txt'), ''.join(f'{o.parent.name}/{o.name}\n' for o in objs)
            if (lib.exists() and members.exists() and members.read_text(encoding='utf-8') == names
                    and lib.stat().st_mtime > max(o.stat().st_mtime for o in objs)):
                continue
            # Built under a name of this process's own and renamed: check_c and check_c64 share
            # the directory and may run at once, and a half-written archive would be kept (its
            # objects are fresh).
            tmp = lib.with_name(f'{lib.stem}.{os.getpid()}{LIB}')
            tmp.unlink(missing_ok=True)
            # In chunks: on one command line the object paths pass Windows' 32K limit (Apple's ar reads no @file).
            for i in range(0, len(objs), 256):
                run(ar, 'rcs' if i + 256 >= len(objs) else 'rc', tmp, *objs[i:i + 256])
            os.replace(tmp, lib)
            members.write_text(names, encoding='utf-8')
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
        if not hasattr(self, '_thms'):
            self._thms = {}
            rows = re.findall(r'\{"(\w+)", "\w+", \d+, [^,]*, [^,]*, (\d+), \d+, (\w+), "([^"]*)"',
                              (Path(self.src) / 'impls.c').read_text(encoding='utf-8'))
            for n, lanes, flags, thm in rows:
                nofma, thms = 'NOFMA' in flags, self._thms.setdefault(n, {})
                # the row of this build: the FMA-free one where the two differ
                if nofma == self.nofma or not nofma and int(lanes) not in thms:
                    thms[int(lanes)] = thm
        return len(set(self._thms.get(name, {}).values())) > 1

    def onepass(self, tabs, n):
        """The random tests against MPFR (tests/onepass_run.h), one program for each function, which
        computes the reference once for all of its programs. tabs: tuples Onepass. The test programs are
        compiled on every core, then run one after another, each on every core. Each program of the
        library that passes is remembered by itself (stage `mpfr`)."""
        common = self.common('tests/onepass.h', 'tests/onepass_run.h', 'tests/pool.h')
        todo = []
        for t in tabs:
            words = shlex.join(str(w) for w in flat([t.defs, t.objs]))
            keys = {r.name: self.key(common, r.name, f'{t.test} {file_hash("tests/" + t.test)} {words} {n} '
                                     f'{file_hash(t.hard) if t.hard else ""} {t.extra} {r}') for r in t.rows}
            left = [r for r in t.rows if not self.cached(r.name, 'mpfr', keys[r.name])]
            for r in t.rows:
                if r not in left:
                    say(f'{r.name}: passed against MPFR before')
            if left:
                todo.append((t, left, keys))

        # the programs whose second argument is an int64_t
        ints = {row[0] for row in self.manifest('manifestn.txt', 4)}

        def build(job):
            t, left, _ = job
            lines, wrappers = [], ['#include <mathri.h>']
            for r in left:
                kind = {'cr': 'CR', 'in': 'IN'}.get(r.p, 'PN')
                p = 0 if kind != 'PN' else r.p
                lines.append(f'  {kind}({r.name}, {self.impl(r.name)}, {p}, {r.modes})')
                for L in r.spmd:  # the first lane of the version of L lanes
                    f64 = t.bits == 64
                    T, V = ('double', f'mathri_f64x{L}') if f64 else ('float', f'mathri_f32x{L}')
                    if r.name in ints:
                        params, args = 'T_ x, int64_t n', ((V, 'x'), (f'mathri_i64x{L}', 'n'))
                    else:
                        params, args = ('T_ x, T_ y', ((V, 'x'), (V, 'y'))) if t.args == 2 else ('T_ x', ((V, 'x'),))
                    call = ', '.join('(%s){%s}' % (W, ', '.join([a] * L)) for W, a in args)
                    wrappers.append(f'static {T} {r.name}_x{L}_fn({params.replace("T_", T)}) '
                                    f'{{ return {self.impl(r.name)}_x{L}({call})[0]; }}')
                    lines.append(f'  {kind}({r.name}_x{L}, {r.name}_x{L}_fn, {p}, {r.modes})')
            h = self.o(f'onepass_{t.tab}.h')
            h.write_text('\n'.join(wrappers) + '\n#define PROGRAMS(PN, CR, IN) \\\n' + ' \\\n'.join(lines) + '\n',
                         encoding='utf-8')
            self.link(f'onepass_{t.tab}', '-D_POSIX_C_SOURCE=200809L', self.inc, '-include', h.resolve(), t.defs,
                      '-Itests', self.mpfr_inc, f'tests/{t.test}', t.objs, self.lib(), self.mpfr_lib,
                      '-lm', '-lpthread')

        failed = []
        with concurrent.futures.ThreadPoolExecutor(self.ncpu) as pool:
            built = [pool.submit(build, job) for job in todo]
            for (t, left, keys), b in zip(todo, built):
                b.result()
                say(f'{t.tab}: {len(left)} program(s) against MPFR')
                start = time.monotonic()
                cmd = flat([self.exe(f'onepass_{t.tab}'), n, self.ncpu, t.hard or []])
                passed = set()
                with subprocess.Popen(cmd, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                                      encoding='utf-8') as run_:
                    for line in run_.stdout:
                        if m := re.match(r'passed (\w+)', line):
                            passed.add(m[1])
                        else:
                            say(line, end='')
                say(f'{t.tab}: {time.monotonic() - start:.0f} s')
                for r in left:
                    if r.name in passed and all(f'{r.name}_x{L}' in passed for L in r.spmd):
                        self.passed(r.name, 'mpfr', keys[r.name])
                    else:
                        failed.append(r.name)
                if run_.returncode not in (0, 1):
                    fail(f'{shlex.join(cmd)}: exit {run_.returncode}')
        if failed:
            fail(f'against MPFR: {" ".join(failed)}')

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
        when skipped (LEAN=0). The two files (hundreds of MB) stay only if they differ."""
        if not self.lean:
            remove(self.o(txt_c))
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
            # there two NaNs are the same result; on AArch64 the payloads must match too, but not
            # the signs: FloatLib's x - y is x + (-y), which flips the sign of a NaN y, and the
            # hardware's keeps it (IEEE 754 gives the sign of a NaN no meaning).
            loose = not re.match(r'(arm64|aarch64)', platform.machine().lower())
            if len(la) != len(lb):
                fail(f'{self.o(txt_c)} {self.o(txt_lean)} differ: {len(la)} lines against {len(lb)}')
            for x, y in zip(la, lb):
                if x == y:
                    continue
                if same_but_nan(x, y, payload=not loose):
                    nans += 1
                    continue
                fail(f'{self.o(txt_c)} {self.o(txt_lean)} differ: {x!r} against {y!r} (sorted)')
        for t in (txt_c, txt_lean):
            remove(self.o(t))
        n = a.count(b'\n')
        say(f'differential test: {n} results identical' +
            (f' ({nans} with NaNs of different bits, as the hardware makes them)' if nans else ''))
        return True


# The MPFR test of each family of two arguments: the first matching prefix.
# The random test of each function of two arguments (Check.onepass), with its definitions.
RANDOM2 = {'hypot': ('random_hypot.c',), 'hypotf': ('random_hypotf.c',),
           'atan2': ('random_atan2.c',), 'atan2f': ('random_atan2f.c',),
           'atan2pi': ('random_atan2pi.c',), 'atan2pif': ('random_atan2pif.c',),
           'pow': ('random_pow64.c',), 'powf': ('random_powf.c',),
           'powr': ('random_pow64.c', '-DPOWR'), 'powrf': ('random_powf.c', '-DPOWR'),
           'pown': ('random_pown64.c',), 'pownf': ('random_pownf.c',),
           'rootn': ('random_rootn.c',), 'rootnf': ('random_rootn.c', '-DF32'),
           'compoundn': ('random_compoundn.c',), 'compoundnf': ('random_compoundn.c', '-DF32')}
# The test program of the jobs of Check.drive.
DRIVER = ('tests/driver.c', 'tests/driver.h', 'tests/pool.h')
LAYERS = [('mathri', None), ('mathri_ref', '-DMATHRI_VEC_REFERENCE'),
          ('mathri_nb', '-DMATHRI_VEC_NO_BUILTINS'), ('mathri_fb', '-DMATHRI_VEC_FALLBACK')]

# The poles of the functions (tests/exhaustive32.c, tests/driver.h: is_pole), and those whose zero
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


def of_build(ctext, nofma):
    """The lines of a printed C file that a build with FMA, or one without, compiles: `#if MATHRI_FMA` and
    `#if !MATHRI_FMA` with their `#else`. Lines under other conditions stay."""
    out, stack = [], []
    for line in ctext.splitlines():
        t = line.strip()
        if re.match(r'#\s*if', t):
            m = re.fullmatch(r'#\s*if (!?)MATHRI_FMA', t)
            stack.append(None if m is None else (m[1] == '!') == nofma)
        elif re.match(r'#\s*else', t) and stack[-1] is not None:
            stack[-1] = not stack[-1]
        elif re.match(r'#\s*endif', t):
            stack.pop()
        elif False not in stack:
            out.append(line)
    return '\n'.join(out)


# MATHRI_M4 of c/mathri.h on this machine
M4 = sys.platform == 'darwin' and platform.machine() == 'arm64'


def own_guard(ctext, impl, nofma):
    """Whether, in this build and on this machine, the version `impl` changes the rounding mode: it has the plain
    guard (MATHRI_RM_ENTRY), or that of a program that another processor runs in the caller's mode."""
    m = re.search(rf'MATHRI_RM_ENTRY(_SWITCH|_M4|)\({impl},', of_build(ctext, nofma))
    return m is not None and m[1] != ('_SWITCH' if not M4 else '_M4')


def alt_mode(ctext, nofma, impl):
    """Whether the scalar function `impl` runs here, outside round-to-nearest, a program proved in the caller's
    mode on all or some of the inputs (MATHRI_RM_ALT, MATHRI_RM_ALT64, MATHRI_RM_WINDOW64_END,
    MATHRI_RM_ENTRY_M4): it then keeps its promise there with other results."""
    alt = rf'MATHRI_RM_(ALT(64)?\(|WINDOW64_END\({impl}\)|ENTRY_(SWITCH|M4)\({impl},)'
    return (re.search(alt, of_build(ctext, nofma)) is not None
            and not own_guard(ctext, impl, nofma))


def switch_lanes(ctext, impl, nofma):
    """The least lanes of the versions that change the rounding mode (own_guard) while the scalar function runs
    a program proved in the caller's mode; 0 if none does."""
    lanes = sorted({int(m) for m in re.findall(rf'MATHRI_RM_ENTRY\w*\({impl}_x(\d+),', of_build(ctext, nofma))})
    return next((n for n in lanes if own_guard(ctext, f'{impl}_x{n}', nofma)), 0)


def apart(ctext, impl, nofma):
    """The least lanes of the versions that run in the caller's mode, outside round-to-nearest, another program
    than the scalar function `impl` (Mathri.Registry.altModes64On beside altModes64), with results of their
    own; 0 if none does. mathri-emit's comment lists the versions that run the override.
    The scalar may be in either group. The other group starts a new set of MPFR and splat checks.
    So do all SPMD versions where the comment says that the program is another one there (Mathri.TrySplit)."""
    m = re.search(r'without a change of mode where it is faster \(([^)]*)\)', ctext)
    if re.search(('Without hardware FMA, in the directed rounding modes' if nofma else
                  r'In the directed rounding modes \(with hardware FMA\)') + r': \w+ \(another program in the SPMD', ctext):
        return 2 if f'double {impl}(' in ctext else 4
    if nofma or m is None:
        return 0
    on = m[1]
    if 'on the Apple M4: ' in on:
        on = on.removeprefix('on the Apple M4: ').split('; ')[0] if M4 else on.partition('on other processors: ')[2]
    body = of_build(ctext, nofma)
    return next((n for n in (2, 4, 8, 16) if ('scalar' in on) != (f'_x{n}' in on.split(', '))
                 and f' {impl}_x{n}(' in body and not own_guard(ctext, f'{impl}_x{n}', nofma)), 0)


def try_mode(ctext, nofma, impl):
    """Whether the scalar function `impl` first tries here, outside round-to-nearest, a program proved in the
    caller's mode (MATHRI_RM_TRY, MATHRI_RM_TRYN, Mathri.TryMode): it then keeps its promise there with other results."""
    body = of_build(ctext, nofma)
    return ('MATHRI_RM_TRY(' in body or 'MATHRI_RM_TRYN(' in body) and not own_guard(ctext, impl, nofma)


def family(name):
    """A function's family, either format: mathri_log2_p0 and mathri_log2f_cr -> log2."""
    return name.removeprefix('mathri_').split('_')[0].removesuffix('f')


def flag_opts(name):
    """The options of the test `flags` of tests/driver.c for a function."""
    f = family(name)
    tiny = {'pown': 'pow', 'powr': 'pow'}.get(f, f)
    return {'pole': POLES.get(f, 0), 'zero_uf': f in ZERO_UF,
            **({'tiny': tiny} if tiny in ('hypot', 'exp2', 'pow', 'rootn', 'compoundn') else {})}


def modes_opts(dirm, anym, switch, apart_):
    """The options of the test `modes`: a function correctly rounded in every mode, one proved in every mode
    without the guard, the lanes from which its versions change the mode (switch_lanes) or run
    another program (apart)."""
    return {'dir': dirm or anym, 'any': anym, **({'switch': switch} if anym and switch else {}),
            **({'apart': apart_} if anym and apart_ else {})}


def rows2(c, bits):
    """check2's rows (manifest2.txt and manifestn.txt) of one format; with ONLY=REGEX, those whose
    name matches REGEX from the start."""
    only = os.environ.get('ONLY')
    return [r for r in c.manifest('manifest2.txt', 4) + c.manifest('manifestn.txt', 4)
            if r[1] == str(bits) and r[3] != ('fma' if c.nofma else 'nofma')
            and not (only and not re.match(only, r[0]))]


def check2(c, bits, scripts):
    """The functions of two arguments of one format (manifest2.txt, bits 32 or 64): against MPFR on
    random and hard pairs (Check.onepass), the SPMD versions against the scalar function on pairs, the
    rounding-mode guard, the exception flags (tests/driver.c), and the differential test
    (tests/DiffEval2.lean); with ONLY=REGEX, only the rows of rows2(). A function correctly rounded in every mode
    (MATHRI_RM_DIR2, Mathri.Dir32Of2), one proved in every mode without the guard
    (Mathri.AnyMode32Of2) and one that runs another program there (MATHRI_RM_TRY, Mathri.TryMode) are
    tested against MPFR in each directed mode, and in the test `modes` the SPMD versions as the scalar
    function in each mode. A correctly rounded pown or pownf runs tests/pown_window.c too: its
    overflow flag in the directed modes where |x^n| is between the largest finite value and the next
    power of two (rootnf's test checks its own overflow window); a correctly rounded compoundnf
    tests/compoundn_window.c, the same around (1 + x)^n = 2^128 for |x| < 2^-29."""
    npairs = os.environ.get('NPAIRS') or '1000000'
    f64 = ['-DMATHRI_TEST_F64'] if bits == 64 else []
    common_c = c.common(*scripts, *DRIVER, 'tests/pown_window.c')
    common_d = c.common(*scripts, *DRIVER, 'tests/DiffEval2.lean')
    rows = rows2(c, bits)
    if not rows:
        return
    diffs, todo, tabs = [], [], {}
    for name, b, p, req in rows:
        line = f'{name} {b} {p} {req}'
        if not c.cached(name, 'diff', c.key(common_d, name, line)):
            diffs.append(name)
        ctext = (Path(c.src) / 'impl' / f'{name[len("mathri_"):]}.c').read_text(encoding='utf-8')
        # MATHRI_RM_DIR2, MATHRI_RM_DIRN2 and, of an integer argument, MATHRI_RM_DIRI2, MATHRI_RM_DIRNI2
        # (DIRA… when the interval version runs in the caller's mode)
        dirm = p == 'cr' and re.search(r'MATHRI_RM_DIR[AE]?N?I?2\(', ctext) is not None
        # a program proved in every rounding mode, printed without the guard (Mathri.AnyMode32Of2)
        anym = (any_mode(ctext, c.impl(name), c.nofma) or
                p not in ('cr', 'in') and (try_mode(ctext, c.nofma, c.impl(name)) or
                                           alt_mode(ctext, c.nofma, c.impl(name))))
        # (with `splat` the SPMD versions are tested by themselves already)
        ap = apart(ctext, c.impl(name), c.nofma) if anym and not c.splat(name, p) else 0
        window = 'tests/compoundn_window.c' if dirm and bits == 32 and family(name) == 'compoundn' else None
        modes = 15 if dirm or anym or p == 'in' else 1
        tab = name.split('_')[1]
        tabs.setdefault(tab, []).append(Program(name, p, modes, c.own_lanes(name, p, bits, ap)))
        k = c.key(common_c, name, f'{line} {npairs}{" any" if anym else ""}{file_hash(window) if window else ""}')
        if c.cached(name, 'c', k):
            say(f'{name}: passed before')
        else:
            todo.append((name, p, k, dirm, anym, window, switch_lanes(ctext, c.impl(name), c.nofma), ap))
    c.onepass([Onepass(tab, RANDOM2[tab][0], list(RANDOM2[tab][1:]), [], None, '', bits, 2, progs)
               for tab, progs in tabs.items()], npairs)

    tasks, jobs = [], []
    for name, p, k, dirm, anym, window, switch, ap in todo:
        jobs += [Job(o, 'spmd', name, {'n': npairs, **c.spmd_opts(name, p)}) for o, _ in LAYERS]
        jobs += c.modes_jobs(name, p, {'n': 65536, **modes_opts(dirm, anym, switch, ap)})
        # Exception flags (C's Annex F, all but inexact), on sampled pairs; not of an interval
        # version, which is no C function. Only _cr promises them.
        if p != 'in':
            jobs.append(Job('mathri', 'flags', name, {'n': 1000000, **flag_opts(name)}, p != 'cr'))
        # pown and pownf in the directed modes around the overflow threshold, where overflow
        # depends on whether |x^n| reaches 2^1024 (2^128): Mathri.Emit.Library.dirOverflow's test.
        if dirm and family(name) == 'pown':
            window = 'tests/pown_window.c'
        if window:
            tasks.append((f'{name}, overflow window', f'window_{name}',
                          ['-frounding-math', f64, f'-DFN={c.impl(name)}', c.inc, c.mpfr_inc, window, c.lib(),
                           c.mpfr_lib, '-lm'], [], None, False))
    failed = c.drive(jobs)
    c.run_all(tasks)
    for name, _, k, *_ in todo:
        if name not in failed:
            c.passed(name, 'c', k)
    if failed:
        fail(f'failed: {" ".join(sorted(failed))}')

    if not diffs:
        say(f'differential test (two binary{bits} arguments): passed before')
        return
    n = 20000 if bits == 32 else 2000
    txt = f'diff2_{bits}'
    if c.drive([Job('mathri', 'diff', name, {'n': n}) for name in diffs], c.o(f'{txt}_c.txt')):
        fail('the C side of the differential test failed')
    if not c.differential(f'{txt}_c.txt', f'{txt}_lean.txt',
                          ['diff-eval2', n, 'nofma' if c.nofma else 'all', diffs]):
        return
    for name, b, p, req in rows:
        if name in diffs:
            c.passed(name, 'diff', c.key(common_d, name, f'{name} {b} {p} {req}'))
