#!/usr/bin/env python3
"""Build the Mathri modules in parallel within a memory budget.

A whole `lake build` runs every ready module at once, and their own memory adds up past the cap of
tools/runcap. Here a module is started as soon as its Mathri imports are built, those on the longest
remaining path first (a smaller one before one that does not fit, for 30 s at most), while

    in use now + sum over running modules of (estimate - private memory so far) + its estimate
        <= budget,

where `in use` is measured on the whole process tree as tools/runcap.py does (tools/memtree.py: the
private memory of every process plus the shared, memory-mapped .olean pages once, as the largest share
of a `lean` running now, and 3.6 GB at least), and an estimate is a module's peak private memory. A
module's private memory is that of its `lean` process, its time that of the same process: not since its
Lake's start, which includes the trace checks and the wait for the rest of the batch. Every second the
total is measured; above the budget the newest module is killed, its estimate raised, and it is queued
again (on Windows, the newest Lake with all its modules). A single module above 12 GB (or its own cap in
tools/runcaps.txt) is a runaway proof: it is killed and counts as failed. Each module's peak private
memory and time are kept in .lake/buildcost.json for the next run; an unknown module is taken to need
what the other parts of its certificate do, else 2 GB if its source has a `decide`, `interval` or the
like, else 0.6 GB. No more modules run at once than there are processors (on Windows 1.4 times as many:
some still wait for their Lake). A final plain `lake build` catches whatever the test of `outdated`
below missed. The whole run is under tools/runcap.py, with 15% above the budget as its cap: modules that
start together can pass the budget for a second before the newest is stopped, and the backstop must not
end the run for that.

A Lake checks the traces of everything below its modules first, 5 s of processor time or more however
little there is to build. So there is one, `lake build` of the roots, and it starts each module when its
imports are built; the `lean` it runs is a script that waits until the scheduler lets it go (class Gate:
`LAKE_OVERRIDE_LEAN`, with a copy of the toolchain, all links but that script, in .lake/buildpar). A
module over the budget is killed and waits again, which Lake does not notice.

On Windows, Lean reads the imported .olean files into each process's private memory instead of
sharing one mapping (Mathlib alone commits about 6 GB per process), so nothing is counted as shared
there, and an unmeasured module's estimate includes its imports.

Windows has no such script: there, and elsewhere with --batch, modules are started in batches, `lake
build M1 M2 …` (no two Lakes write the same files; Lake locks only its configuration), and the scheduler
waits until half of --batch N of them (else BUILDPAR_BATCH, else 4) fit at once, or every module that is
ready does, or as many as are still running, or one of those that fit takes 20 s or more. A batch holds
nothing back: a module counts as built, and those above it as ready, once its own trace is written,
while the rest of its batch still runs. Which `lean` builds which module is read from its command line.

The budget is --budget GB, else BUILDPAR_BUDGET (GB), else the larger of 80% of the memory available
at the start and 8 GB.

--root M builds M and its Mathri imports instead of the default target `Mathri`: e.g. `MathriTMD`, the
optional proofs of axioms that are too costly for the default build. Given several times, it builds every
root named, so a large set of certificates can be split across machines.

--jobs N (else BUILDPAR_JOBS) builds at most N modules at once, each `lean` on one thread, and runs
Lake's own work on N threads: about N threads in all, for a machine that must stay responsive. The
`lean` threads are set through Lake's configuration (`lake -R -K leanThreads=1`, lakefile.lean), which
Lake keeps for later runs: the run sets it at the start and elaborates the configuration again without
it at the end. A run killed in between leaves it set; the next run without --jobs resets it (so do not
start one beside a run with --jobs).

Usage: tools/buildpar.py [--budget GB] [--jobs N] [--batch N] [--root M]... [--dry-run]
"""
import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import signal
import struct
import threading
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import runcap  # noqa: E402
import memtree  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
COSTS = ROOT / '.lake' / 'buildcost.json'
OLEAN = ROOT / '.lake' / 'build' / 'lib' / 'lean'
RUNCAP = ROOT / 'tools' / 'runcap.py'
GB = 1 << 30
# An unmeasured module: heavy, so it does not overcommit. Its imports' .olean pages are its own on
# Windows, shared elsewhere (see `shared` in `schedule`).
WIN = sys.platform == 'win32'
DEFAULT = {'mem': 4.0 if WIN else 2.0, 'time': 10.0}
# One without any of these is ordinary proofs: of 2477 measured, half take 0.4 GB and all but 1% at most 0.55 GB.
HEAVY = re.compile(r'decide \+kernel|by decide|float_decide|\binterval\b|maxRecDepth|maxHeartbeats')
LIGHT = {'mem': 4.0 if WIN else 0.6, 'time': 5.0}
MARGIN = 0.5  # GB kept free below the budget
SHARED = 0.0 if WIN else 3.6  # GB: the .olean pages, counted once, at least (a new `lean` has yet to read its own)
LONG = 20.0  # s: a module that does not wait for a batch
LAKE = 0.3  # GB: a Lake process of its own, one for each batch
MIN_BUDGET = 8.0  # GB: the default budget is at least this
RUNAWAY = 18.0 if WIN else 12.0  # GB: a module above it (or its line in tools/runcaps.txt) has failed
CROWD = 1.4  # in batches: modules for each processor, some of them still waiting for their Lake
WAITING = 256  # threads of the one Lake (`Gate`): how many modules at most wait for their turn
PATIENCE = 30.0  # s: how long smaller modules may start before one that does not fit yet
BACKSTOP = 1.15  # the backstop's cap, relative to the budget


def src(mod):
    return ROOT / (mod.replace('.', '/') + '.lean')


def imports(mod):
    return re.findall(r'^(?:(?:public|meta|private)\s+)*import\s+(Mathri\S*)', src(mod).read_text(encoding='utf-8'), re.M)


def public_imports(mod):
    """Every module, Mathri or not, that `mod` imports with `public import`."""
    return set(re.findall(r'^(?:meta\s+)?public\s+(?:meta\s+)?import\s+(\S+)',
                          src(mod).read_text(encoding='utf-8'), re.M))


def graph(roots=('Mathri',)):
    deps, todo = {}, list(roots)
    while todo:
        m = todo.pop()
        if m in deps:
            continue
        deps[m] = imports(m)
        todo.extend(deps[m])
    return deps


def topo(deps):
    order, seen = [], set()

    def visit(m):
        if m in seen:
            return
        seen.add(m)
        for d in deps[m]:
            visit(d)
        order.append(m)
    for m in sorted(deps):
        visit(m)
    return order


_M, _MASK = 0xc6a4a7935bd1e995, (1 << 64) - 1


def _murmur(b, seed=11):
    """Lean's hash of a string (MurmurHash64A, seed 11, as `lean_string_hash`)."""
    n = len(b)
    h = (seed ^ (n * _M)) & _MASK
    for (k,) in struct.iter_unpack('<Q', b[:n & ~7]):
        k = (k * _M) & _MASK
        k ^= k >> 47
        h = ((h ^ ((k * _M) & _MASK)) * _M) & _MASK
    if n & 7:
        h = ((h ^ int.from_bytes(b[n & ~7:], 'little')) * _M) & _MASK
    h = ((h ^ (h >> 47)) * _M) & _MASK
    return h ^ (h >> 47)


def _mix(h, k):
    """Lean's `mixHash`."""
    k = (k * _M) & _MASK
    k = (k ^ (k >> 47)) ^ _M
    return ((h ^ k) * _M) & _MASK


_NIL = 1723  # Lake's `Hash.nil`; `Hash.ofHashable a` is `mix nil (hash a)`


def _hex(h):
    return f'{h:016x}'


def _leaves(node, out):
    """The (caption, hash) leaves of a trace's tree of inputs, in order."""
    if isinstance(node, list):
        if len(node) == 2 and isinstance(node[0], str) and isinstance(node[1], str):
            out.append((node[0], node[1]))
        else:
            for n in node:
                _leaves(n, out)
    return out


def _trace(m):
    """The (caption, hash) leaves of a module's .trace, in order."""
    path = (OLEAN / m.replace('.', '/')).with_suffix('.trace')
    return _leaves(json.loads(path.read_text(encoding='utf-8'))['inputs'], [])


def _transitive(m, public):
    """Lake's hash of a module's transitive imports, as its importers record it: its imports' own
    such hashes and artifact hashes, mixed in order, as its .trace records them. `public` for a
    `module` (`transitive imports (public)`, `:importArts`, of its `public import`s only), else the
    legacy captions (of every import). It is current when the module is up to date."""
    keys = ((' transitive imports (public)', ':importArts') if public
            else (' transitive imports (legacy)', ':importAllArts'))
    shown = public_imports(m) if public else None
    h, seen = _NIL, set()  # a module imported twice counts once
    for k, v in _trace(m):
        for key in keys:
            if k.endswith(key) and k not in seen and (shown is None or k[:-len(key)] in shown):
                seen.add(k)
                h = _mix(h, int(v, 16))
    return _hex(h)


def _hash_file(m, ext):
    return int((OLEAN / (m.replace('.', '/') + ext + '.hash')).read_text(encoding='utf-8').strip(), 16)


def up_to_date(m, deps):
    """Whether Lake would replay the module: its .trace records the hash of its current source and,
    for each Mathri import, of its current .olean and of its transitive imports (so a change deep
    below that leaves the imports' .olean files as they were still counts). The test is Lake's (as
    of Lean 4.36: a `module` records its imports' public .olean; a file that is not one, all of
    their artifacts, which is tested exactly only when the import is not a `module` either, and
    otherwise counts as outdated), so a checkout that only touches sources costs nothing; if
    Lake's hashing changes, every module looks outdated and the build is merely slower. It reads
    the imports' traces, so it holds only once they are up to date (`outdated` goes in order)."""
    base = OLEAN / m.replace('.', '/')
    try:
        rec = dict(_trace(m))
        text = src(m).read_bytes().replace(b'\r\n', b'\n')
        if not any(k.endswith('.lean') and v == _hex(_mix(_NIL, _murmur(text))) for k, v in rec.items()):
            return False
        module = rec.get('isModule: true') is not None
        for d in deps[m]:
            olean = _hash_file(d, '.olean')
            if module:
                # a `module` sees only the public .olean of its imports
                if rec.get(f'{d}:importArts') != _hex(_mix(_NIL, olean)):
                    return False
                if rec.get(f'{d} transitive imports (public)') != _transitive(d, True):
                    return False
            else:
                if rec.get(f'{d}:importAllArts') != _hex(_mix(_NIL, olean)):
                    return False  # also when `d` is a `module`: Lake mixes in all its artifacts
                if rec.get(f'{d} transitive imports (legacy)') != _transitive(d, False):
                    return False
        return base.with_suffix('.olean').exists()
    except (OSError, ValueError, KeyError, TypeError):
        return False


def outdated(deps, order):
    """Modules that Lake would build: not up to date, or importing one that will be built."""
    out = set()
    for m in order:
        if any(d in out for d in deps[m]) or not up_to_date(m, deps):
            out.add(m)
    return out


def load_costs():
    try:
        costs = json.loads(COSTS.read_text(encoding='utf-8'))
        costs.pop('_shared', None)  # an older version kept the largest ever seen
        return costs
    except (OSError, ValueError):
        return {}


def save_costs(costs):
    COSTS.write_text(json.dumps(costs, indent=1, sort_keys=True), encoding='utf-8')


def cost(costs, m):
    return {**DEFAULT, **costs.get(m, {})}


def guesses(costs, mods):
    """`costs` with an estimate for each unmeasured module of `mods`: the largest of its family, else by its source."""
    like = {}
    for m, c in costs.items():
        x = like.setdefault(family(m), dict(c))
        x.update({k: max(x.get(k, 0), v) for k, v in c.items()})
    return {**costs, **{m: like.get(family(m)) or (DEFAULT if HEAVY.search(src(m).read_text(encoding='utf-8')) else LIGHT)
                        for m in mods if m not in costs}}


def family(m):
    """The modules that differ only in their number: the parts of one certificate."""
    return m.rstrip('0123456789')


def built(m, deps):
    """Whether a Lake that is still running has finished the module: its trace, which Lake writes after
    the outputs, is current, and so is the hash of its .olean, which Lake removes before it builds."""
    return (OLEAN / (m.replace('.', '/') + '.olean.hash')).exists() and up_to_date(m, deps)


def _path(s):
    """Text to look for paths in: Windows writes one path in several ways."""
    return s.replace('\\', '/').lower() if WIN else s


def commands(pids):
    """{pid: command line}."""
    if WIN:  # quotes dropped, so that ` PATH ` matches as below
        q = ' or '.join(f'ProcessId={p}' for p in pids)
        out = subprocess.run(['powershell', '-NoProfile', '-Command', '[Console]::OutputEncoding=[Text.Encoding]::UTF8;'
                              f'Get-CimInstance Win32_Process -Filter "{q}" | % {{ "$($_.ProcessId) $($_.CommandLine)" }}'],
                             capture_output=True, text=True, encoding='utf-8', errors='replace').stdout
        return {int(f[0]): f[1].replace('"', '') for line in out.splitlines()
                if len(f := line.split(None, 1)) == 2 and f[0].isdigit()}
    out = subprocess.run(['ps', '-ww', '-o', 'pid=,command=', '-p', ','.join(map(str, pids))],
                         capture_output=True, text=True).stdout
    return {int(f[0]): f[1] for line in out.splitlines() if len(f := line.split(None, 1)) == 2}


class Job:
    """`lake build M1 M2 …`, its output gathered in a thread. `left` are its modules not yet built,
    `peak` their peak private memory, `time` how long their `lean` has run, `lean` the module that each `lean`
    process below it builds."""

    def __init__(self, mods):
        self.left, self.t0, self.out, self.runaway = list(mods), time.time(), [], ''
        self.peak, self.lean, self.live = dict.fromkeys(mods, 0), {}, set()
        self.time, self.seen = dict.fromkeys(mods, 0.0), {}  # `seen`: when each `lean` was first seen
        group = ({'creationflags': subprocess.CREATE_NEW_PROCESS_GROUP} if os.name == 'nt' else
                 {'start_new_session': True})
        self.p = subprocess.Popen(['lake', 'build', *mods], cwd=ROOT, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, text=True, encoding='utf-8',
                                  errors='replace', **group)
        self.reader = threading.Thread(target=lambda: self.out.extend(self.p.stdout), daemon=True)
        self.reader.start()

    def sample(self, procs, kids):
        """Update `peak` and `live`, the modules with a `lean` now; the (rss, private) of each `lean`."""
        pids = [p for p in memtree.tree(self.p.pid, kids) if procs.get(p, (0, ''))[1] == 'lean']
        for p in pids:
            self.seen.setdefault(p, time.time())
        new = [p for p in pids if p not in self.lean]
        if len(self.peak) == 1:
            self.lean.update(dict.fromkeys(new, next(iter(self.peak))))
        elif new:
            for p, c in commands(new).items():
                c = _path(c)
                m = next((m for m in self.peak if _path(f' {src(m)} ') in c), None)
                if m:  # else not `lean` itself yet: look again in a second
                    self.lean[p] = m
        us = {p: u for p in pids if (u := memtree.usage(p)) is not None}
        self.live = {self.lean[p] for p in pids if p in self.lean}
        for p, (_, fp) in us.items():
            if p in self.lean:
                self.peak[self.lean[p]] = max(self.peak[self.lean[p]], fp)
                self.time[self.lean[p]] = time.time() - self.seen[p]
        return list(us.values())

    def failures(self):
        """After its end, those of `left` that failed: the ones Lake lists, or all if it lists none."""
        if self.p.returncode == 0:
            return set()
        listed = set(re.findall(r'^- (\S+)', ''.join(self.out), re.M))
        return {m for m in self.left if m in listed} or set(self.left)

    def ended(self):
        return self.p.poll() is not None

    def kill(self, again=False):
        if os.name == 'nt':
            memtree.kill_tree(self.p.pid, grace=0)
        else:
            try:
                os.killpg(self.p.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            except PermissionError:  # macOS, when the group is down to zombies
                memtree.kill_tree(self.p.pid, grace=0)
        self.p.wait()


GATE = r"""#!/bin/sh
# The `lean` of the one Lake that tools/buildpar.py runs: it waits for its turn (class Gate there).
unset LEAN_SYSROOT LAKE_OVERRIDE_LEAN LEAN_NUM_THREADS @THREADS@
for a; do case $a in *.lean) break;; esac; done  # with --jobs, options stand before the file
f='@DIR@'/$(echo "$a" | tr / .)
[ -e "$f.todo" ] || exec '@LEAN@' "$@"
mkfifo "$f.fifo"
while :; do
  echo $$ > "$f.tmp"; mv "$f.tmp" "$f.here"
  read -r go < "$f.fifo"
  # Lake keeps what is written to stderr: not the shell's word that `lean` was killed
  { '@LEAN@' "$@" 2>&3; rc=$?; } 3>&2 2>/dev/null
  [ -e "$f.again" ] || break
  rm "$f.again"
done
echo $rc > "$f.tmp"; mv "$f.tmp" "$f.rc"
exit $rc
"""


class Gate:
    """One `lake build` of everything (not on Windows). A Lake takes 5 s of processor time before it starts a
    `lean`, so one for each few modules took a quarter of a full build. Lake starts each module as soon as its
    imports are built; its `lean` is the script GATE, which writes `.here` and waits for `release`."""

    def __init__(self, roots, todo):
        self.dir = ROOT / '.lake' / 'buildpar' / str(os.getpid())
        for d in self.dir.parent.glob('*'):  # what runs that were killed have left
            if d == self.dir or int(d.name) not in memtree.processes():
                shutil.rmtree(d, ignore_errors=True)
        home = Path(subprocess.run(['lake', 'env', 'printenv', 'LEAN_SYSROOT'], cwd=ROOT, check=True,
                                   capture_output=True, text=True).stdout.strip())
        # a toolchain that differs from the real one in `bin/lean` only
        bin = self.dir / 'root' / 'bin'
        bin.mkdir(parents=True)
        for f in [*home.iterdir(), *(home / 'bin').iterdir()]:
            if f != home / 'bin' and f != home / 'bin' / 'lean':
                (self.dir / 'root' / f.relative_to(home)).symlink_to(f)
        threads = os.environ.get('LEAN_NUM_THREADS')
        text = GATE.replace('@DIR@', str(self.dir)).replace('@LEAN@', str(home / 'bin' / 'lean'))
        (bin / 'lean').write_text(text.replace('@THREADS@', f'; export LEAN_NUM_THREADS={threads}' if threads else ''))
        (bin / 'lean').chmod(0o755)
        for m in todo:
            self.file(m, 'todo').touch()
        self.p = subprocess.Popen(
            ['lake', 'build', *roots], cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
            encoding='utf-8', errors='replace', start_new_session=True,
            env={**os.environ, 'LAKE_OVERRIDE_LEAN': 'true', 'LEAN_SYSROOT': str(self.dir / 'root'),
                 'LEAN_NUM_THREADS': str(WAITING)})  # Lake's own: each module that waits holds one
        self.reader = threading.Thread(target=self.read, daemon=True)
        self.reader.start()

    def file(self, m, ext):
        return self.dir / f'{str(src(m)).replace("/", ".")}.{ext}'

    def read(self):
        for line in self.p.stdout:
            if not line.startswith('✔'):
                print(line, end='', flush=True)

    def here(self, m):
        return self.file(m, 'here').exists()

    def past(self, m, todo, deps):
        """The modules of `todo` below `m`, whose `lean` is here. Lake is done with them, also with one that
        `up_to_date` takes for outdated and whose `lean` never comes."""
        out, stack = set(), [m] if self.here(m) else []
        while stack:
            new = [d for d in deps[stack.pop()] if d in todo and d not in out]
            out.update(new)
            stack += new
        return out

    @staticmethod
    def release(fifo):
        """Let the `lean` that waits at `fifo` run; whether it was there (it may not have come to its `read` yet)."""
        try:
            fd = os.open(fifo, os.O_WRONLY | os.O_NONBLOCK)
        except OSError:
            return False
        os.write(fd, b'go\n')
        os.close(fd)
        return True

    def wait(self):
        """For Lake's end. What still waits is a module that Lake, but not `up_to_date`, found outdated."""
        while self.p.poll() is None:
            for f in self.dir.glob('*.here'):
                if not f.with_suffix('.rc').exists():
                    self.release(f.with_suffix('.fifo'))
            time.sleep(1)
        self.reader.join()

    def close(self):
        if self.p.poll() is None:
            try:
                os.killpg(self.p.pid, signal.SIGKILL)
            except (ProcessLookupError, PermissionError):  # macOS: the second when only zombies are left
                memtree.kill_tree(self.p.pid, grace=0)
        self.p.wait()
        shutil.rmtree(self.dir, ignore_errors=True)


class Turn:
    """A module whose `lean` the gate has let run, with what `schedule` uses of a `Job`."""

    def __init__(self, gate, m, deps):
        self.gate, self.m, self.deps, self.left, self.t0, self.out, self.runaway = gate, m, deps, [m], time.time(), [], ''
        self.peak, self.time, self.live, self.lean, self.t1 = {m: 0}, {m: 0.0}, set(), None, None
        self.pid, self.open = int(gate.file(m, 'here').read_text()), False

    def sample(self, procs, kids):
        if not self.open:
            self.open = self.gate.release(self.gate.file(self.m, 'fifo'))
            return []
        self.lean = next((p for p in kids.get(self.pid, ()) if procs.get(p, (0, ''))[1] == 'lean'), None)
        self.live = {self.m} if self.lean else set()
        u = memtree.usage(self.lean) if self.lean else None
        if u is None:
            return []
        self.t1 = self.t1 or time.time()
        self.peak[self.m] = max(self.peak[self.m], u[1])
        self.time[self.m] = time.time() - self.t1
        return [u]

    def rc(self):
        try:
            return int(self.gate.file(self.m, 'rc').read_text())
        except OSError:
            return None

    def ended(self):
        """Whether it failed, or Lake has written its trace as well (which `built` may not find current: the source,
        or that of an import, has changed since)."""
        rc = self.rc()
        if rc == 0:
            try:
                t = (OLEAN / (self.m.replace('.', '/') + '.trace')).stat().st_mtime_ns
                return t > self.gate.file(self.m, 'here').stat().st_mtime_ns or self.gate.p.poll() is not None
            except OSError:
                pass
        return bool(rc) or self.gate.p.poll() is not None

    def failures(self):
        return set() if self.rc() == 0 else {self.m}

    def kill(self, again=False):
        if again:
            self.gate.file(self.m, 'here').unlink(missing_ok=True)
            self.gate.file(self.m, 'again').touch()
        for p in memtree.children(memtree.processes()).get(self.pid, ()):
            try:
                os.kill(p, signal.SIGKILL)
            except ProcessLookupError:
                pass


def schedule(deps, order, todo, costs, budget, jobs, batch, dry, gate=None):
    users = {m: [] for m in deps}
    for u in deps:
        for m in set(deps[u]):
            users[m].append(u)
    known, costs = costs, guesses(costs, deps)  # what is saved, and what the schedule goes by
    prio = {}  # time along the longest path from the module to the end
    for m in reversed(order):
        prio[m] = cost(costs, m)['time'] + max((prio[u] for u in users[m]), default=0)
    done = set(deps) - todo
    now = {}  # {family: the memory of its modules measured in this run}
    stuck = {}  # when a module was first passed over for want of memory
    running = []  # the Lakes
    failed = set()
    total = len(todo)

    def tag():  # the progress: modules built of those to build
        return f'buildpar ({total - len(todo)}/{total}):'

    def finish(m, j=None):
        done.add(m)
        todo.discard(m)
        if j:
            j.left.remove(m)
            print(f'{tag()} built {m}{measured(m, j)}', flush=True)

    def measured(m, j):
        if not j.peak[m]:  # just Lake finding the module up to date
            return ' (no lean ran)'
        # its time: up to half a second before it was first seen, and after it was last
        c = costs[m] = known[m] = {'time': round(j.time[m] + 1, 1), 'mem': round(j.peak[m] / GB, 2)}
        now.setdefault(family(m), {})[m] = c['mem']
        save_costs(known)
        return f' ({c["time"]}s, {j.peak[m] / GB:.1f} GB)'

    def mem(m):
        """The estimate. A check that has changed changes the memory of every certificate it runs on:
        once two modules that differ from `m` only in their number are measured, `m` is not taken to
        need more than half as much again."""
        like, c = now.get(family(m), {}), cost(costs, m)['mem']
        return min(c, 1.5 * max(like.values())) if len(like) > 1 and m not in like else c

    def fail(m):  # keep going: drop the module and everything above it
        failed.add(m)
        stack = [m]
        while stack:
            x = stack.pop()
            todo.discard(x)
            stack += [u for u in users[x] if u in todo]

    while todo or running:
        if dry:  # nothing runs: a batch finishes at the next step
            for m in [m for ms in running for m in ms]:
                finish(m)
            running = []
        shared = SHARED  # or the largest of the `lean`s running now
        procs = {} if dry else memtree.processes()
        kids = memtree.children(procs)
        for j in list(running):
            for rss, fp in j.sample(procs, kids):
                if not WIN:
                    shared = max(shared, (rss - fp) / GB)
            over = [m for m in j.left if j.peak[m] / GB > (runcap.table_cap([m]) or RUNAWAY)]
            ended = j.ended()
            if over and not ended:
                j.kill()
                m = over[0]
                j.runaway = (f'buildpar: killed {m} (memory {j.peak[m] / GB:.1f} GB > '
                             f'{runcap.table_cap([m]) or RUNAWAY:g} GB)\n')
            # finished modules
            for m in [m for m in j.left if j.peak[m] and m not in j.live and built(m, deps)]:
                finish(m, j)
            if not (ended or j.runaway):
                continue
            running.remove(j)
            if not gate:
                j.reader.join()
            bad = {over[0]} if j.runaway else j.failures()
            for m in list(j.left):
                if m in bad:
                    print(f'{tag()} FAILED {m} ({time.time() - j.t0:.1f}s, {j.peak[m] / GB:.1f} GB)',
                          flush=True)
                    fail(m)
                elif not j.runaway:  # after a runaway the rest of its batch is still to do
                    finish(m, j)
            text = ''.join(j.out) + j.runaway
            if bad or re.search(r'warning|error', text):
                sys.stdout.write(text)
        # over the budget: kill the newest Lake and queue its modules again
        used, private = (0, 0) if dry else (x / GB for x in memtree.measure(memtree.tree(os.getpid(), kids))[:2])
        if used > budget and sum(len(j.left) for j in running) > 1:
            j = max(running, key=lambda j: j.t0)
            j.kill(again=True)
            running.remove(j)
            m = max(j.left, key=lambda m: j.peak[m])
            c = dict(cost(costs, m))
            c['mem'] = round(max(c['mem'], j.peak[m] / GB) * 1.5, 2)
            costs[m] = known[m] = c
            save_costs(known)
            print(f'{tag()} {used:.1f} GB in use; stopped {" ".join(j.left)}, to retry later', flush=True)
        # start ready modules that fit
        busy = {m for j in running for m in j.left}
        est = private + shared + sum(max(mem(m) - j.peak[m] / GB, 0)
                                      for j in running for m in j.left)

        def waiting():
            return sorted((m for m in todo if m not in busy and all(d in done for d in deps[m])),
                          key=lambda m: -prio[m])
        ready = waiting()
        # a module whose imports came out of their builds with the same public .olean (a `module`
        # importing a changed proof) is up to date after all: skip it without starting Lake
        while not dry and ready and (fresh := [m for m in ready if not (gate and gate.here(m)) and up_to_date(m, deps)]):
            for m in fresh:
                finish(m)
                print(f'{tag()} up to date {m}', flush=True)
            ready = waiting()
        if gate:
            passed = todo if gate.p.poll() == 0 else {d for m in todo - busy - set(ready) for d in gate.past(m, todo, deps)}
            for m in passed - busy:
                finish(m)
                print(f'{tag()} passed by Lake {m}', flush=True)
                ready = waiting()
        if gate:
            if gate.p.poll() is not None and not running and ready:  # Lake gave up on them
                for m in ready:
                    print(f'{tag()} FAILED {m} (not built by Lake)', flush=True)
                    fail(m)
            ready = [m for m in ready if gate.here(m)]
        group = []
        for m in ready:
            c = mem(m) + (0 if gate or len(group) % batch else LAKE)
            n = len(busy) + len(group)
            if n and n >= jobs:
                break
            if n and est + c > budget:  # a smaller one may fit, but not for so long that this one never does
                if time.time() - stuck.setdefault(m, time.time()) > PATIENCE:
                    break
                continue
            group.append(m)
            est += c
        # wait until half a batch fits, or all that is ready, or as many as still run (a small budget);
        # not with a long module, for which a Lake's start is little
        if group and (len(group) >= min((batch + 1) // 2, len(ready), len(busy))
                      or any(cost(costs, m)['time'] >= LONG for m in group)):
            for k in range(0, len(group), batch):
                ms = group[k:k + batch]
                print(f'{tag()} start {" ".join(ms)} (est. {est:.1f} GB in all)', flush=True)
                running.append(ms if dry else Turn(gate, *ms, deps) if gate else Job(ms))
        if not dry:
            time.sleep(1)
    if gate:
        gate.wait()
    if failed:
        print('buildpar: FAILED', ' '.join(sorted(failed)), flush=True)
    return 1 if failed else 0


def reconfigure(*opts):
    """Elaborate Lake's configuration again, with the options OPTS (`-K key=value`)."""
    subprocess.run(['lake', '-R', *opts, 'env', 'true'], cwd=ROOT, check=True)


def limit_left():
    """Whether a run with --jobs that was killed left its limit in Lake's configuration."""
    return any(re.search(r'"leanThreads"', f.read_text(encoding='utf-8'))
               for f in (ROOT / '.lake' / 'config').glob('*/lakefile.olean.trace'))


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--budget', type=float, metavar='GB',
                    default=float(os.environ.get('BUILDPAR_BUDGET') or 0) or None)
    ap.add_argument('--jobs', type=int, metavar='N',
                    default=int(os.environ.get('BUILDPAR_JOBS') or 0) or None)
    ap.add_argument('--batch', type=int, metavar='N', default=int(os.environ.get('BUILDPAR_BATCH') or 0))
    ap.add_argument('--root', action='append', metavar='M')
    ap.add_argument('--dry-run', action='store_true')
    args = ap.parse_args()
    for f in (sys.stdout, sys.stderr):  # Lake's output may not fit the console's code page
        f.reconfigure(errors='backslashreplace')
    if args.budget is None:
        avail = memtree.available() / GB
        args.budget = round(max(0.8 * avail, MIN_BUDGET), 1)
        print(f'buildpar: {avail:.1f} GB available, budget {args.budget:g} GB', flush=True)
    if not args.dry_run and not os.environ.get('BUILDPAR_UNDER_RUNCAP'):  # the backstop
        env = {**os.environ, 'BUILDPAR_UNDER_RUNCAP': '1', 'RUNCAP_MAX_GB': str(round(args.budget * BACKSTOP, 1)),
               'RUNCAP_TIMEOUT': os.environ.get('RUNCAP_TIMEOUT', '3600')}
        argv = [sys.executable, str(RUNCAP), sys.executable, __file__, *sys.argv[1:],
                '--budget', str(args.budget)]
        sys.exit(subprocess.run(argv, env=env).returncode)

    args.root = args.root or ['Mathri']
    deps = graph(args.root)
    order = topo(deps)
    todo = outdated(deps, order)
    costs = load_costs()
    if args.root == ['Mathri']:  # forget the modules that are gone
        costs = {m: c for m, c in costs.items() if src(m).exists()}
    print(f'buildpar: {len(todo)} of {len(deps)} modules to build', flush=True)
    t0 = time.time()
    limited = args.jobs and not args.dry_run
    if limited:
        print(f'buildpar: at most {args.jobs} modules at once, one thread each', flush=True)
        os.environ['LEAN_NUM_THREADS'] = str(args.jobs)  # Lake's own threads
        reconfigure('-K', 'leanThreads=1')
    elif not args.dry_run and limit_left():
        print('buildpar: a killed run left one thread per module set; resetting', flush=True)
        reconfigure()
    one = not WIN and not args.batch and bool(todo)  # one Lake for all
    gate = Gate(args.root, todo) if one and not args.dry_run else None
    try:
        rc = schedule(deps, order, todo, costs, args.budget - MARGIN,
                      args.jobs or int((1 if one else CROWD) * os.cpu_count()),
                      1 if one else args.batch or 4, args.dry_run, gate)
        if rc == 0 and not args.dry_run:
            target = [] if args.root == ['Mathri'] else args.root
            rc = subprocess.run(['lake', 'build', *target], cwd=ROOT).returncode
    finally:
        if gate:
            gate.close()
        if limited:
            reconfigure()
    print(f'buildpar: done in {time.time() - t0:.0f}s, exit {rc}', flush=True)
    sys.exit(rc)


if __name__ == '__main__':
    main()
