#!/usr/bin/env python3
"""Build the Mathri modules in parallel within a memory budget.

A whole `lake build` runs every ready module at once, and their own memory adds up past the cap of
tools/leanw. Here each module is its own `lake build M`, started as soon as its Mathri imports are
built (so no two Lakes write the same files; Lake locks only its configuration), those on the
longest remaining path first, while

    in use now + sum over running modules of (estimate - private memory so far) + its estimate
        <= budget,

where `in use` is measured on the whole process tree as tools/leanw.py does (tools/memtree.py: the
private memory of every process plus the shared, memory-mapped .olean pages once), and an estimate
is a module's peak private memory plus its Lake's. A module's private memory is that of the `lean`
process below its `lake build`. Every second the total is measured; above the budget
the newest module is killed, its estimate raised, and it is queued again. A single module above 12 GB
(or its own cap in tools/leancaps.txt) is a runaway proof: it is killed and counts as failed. Each module's peak private
memory and time are kept in .lake/buildcost.json for the next run; unknown modules are assumed
heavy. A final plain `lake build` catches whatever the test of `outdated` below missed. The whole run is
under tools/leanw.py, with 15% above the budget as its cap: modules that start together can pass the
budget for a second before the newest is stopped, and the backstop must not end the run for that.

On Windows, Lean reads the imported .olean files into each process's private memory instead of
sharing one mapping (Mathlib alone commits about 6 GB per process), so nothing is counted as shared
there, and an unmeasured module's estimate includes its imports.

The budget is --budget GB, else BUILDPAR_BUDGET (GB), else the larger of 80% of the memory available
at the start and 8 GB.

--root M builds M and its Mathri imports instead of the default target `Mathri`: e.g. `MathriTMD`, the
optional proofs of axioms that are too costly for the default build. Given several times, it builds every
root named, so a large set of certificates can be split across machines.

--jobs N (else BUILDPAR_JOBS) builds at most N modules at once, each `lean` on one thread, and runs
Lake's own work on N threads: about N threads in all, for a machine that must stay responsive. The
`lean` threads are set through Lake's configuration (`lake -R -K leanThreads=1`, lakefile.lean), which
Lake keeps for later runs: the run sets it at the start and elaborates the configuration again without
it at the end. A run killed in between leaves it set until the next `lake -R` (or edit of
lakefile.lean).

Usage: tools/buildpar.py [--budget GB] [--jobs N] [--root M]... [--dry-run]
"""
import argparse
import json
import os
import re
import subprocess
import sys
import signal
import struct
import threading
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import leanw  # noqa: E402
import memtree  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
COSTS = ROOT / '.lake' / 'buildcost.json'
OLEAN = ROOT / '.lake' / 'build' / 'lib' / 'lean'
LEANW = ROOT / 'tools' / 'leanw.py'
GB = 1 << 30
# An unmeasured module: heavy, so it does not overcommit. Its imports' .olean pages are its own on
# Windows, shared elsewhere (see `shared` in `schedule`).
WIN = sys.platform == 'win32'
DEFAULT = {'mem': 8.0 if WIN else 2.0, 'time': 10.0}
MARGIN = 0.5  # GB kept free below the budget
LAKE = 0.3  # GB: a Lake process of its own, and a lean process's start
MIN_BUDGET = 8.0  # GB: the default budget is at least this
RUNAWAY = 18.0 if WIN else 12.0  # GB: a module above it (or its line in tools/leancaps.txt) has failed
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
    h = _NIL
    for k, v in _trace(m):
        for key in keys:
            if k.endswith(key) and (shown is None or k[:-len(key)] in shown):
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
        return json.loads(COSTS.read_text(encoding='utf-8'))
    except (OSError, ValueError):
        return {}


def save_costs(costs):
    COSTS.write_text(json.dumps(costs, indent=1, sort_keys=True), encoding='utf-8')


def cost(costs, m):
    return {**DEFAULT, **costs.get(m, {})}


def lean_usage(running, procs, kids):
    """{module: [(rss, private)]} of the `lean` processes below each running `lake build`."""
    return {m: [u for p in memtree.tree(j.p.pid, kids)
                if procs.get(p, (0, ''))[1] == 'lean' and (u := memtree.usage(p)) is not None]
            for m, j in running.items()}


class Job:
    """`lake build M`, its output gathered in a thread."""

    def __init__(self, mod):
        self.mod, self.t0, self.peak, self.out, self.runaway = mod, time.time(), 0, [], ''
        group = ({'creationflags': subprocess.CREATE_NEW_PROCESS_GROUP} if os.name == 'nt' else
                 {'start_new_session': True})
        self.p = subprocess.Popen(['lake', 'build', mod], cwd=ROOT, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, text=True, encoding='utf-8',
                                  errors='replace', **group)
        self.reader = threading.Thread(target=lambda: self.out.extend(self.p.stdout), daemon=True)
        self.reader.start()

    def kill(self):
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


def schedule(deps, order, todo, costs, budget, jobs, dry):
    users = {m: [u for u in deps if m in deps[u]] for m in deps}
    prio = {}  # time along the longest path from the module to the end
    for m in reversed(order):
        prio[m] = cost(costs, m)['time'] + max((prio[u] for u in users[m]), default=0)
    done = set(deps) - todo
    running = {}
    failed = set()
    total = len(todo)

    def tag(extra=0):  # the progress: modules built of those to build
        return f'buildpar ({total - len(todo) + extra}/{total}):'

    while todo or running:
        shared = 0.0 if WIN else costs.get('_shared', 3.6)  # the .olean pages, counted once
        procs = {} if dry else memtree.processes()
        kids = memtree.children(procs)
        for m, us in ({} if dry else lean_usage(running, procs, kids)).items():
            j = running[m]
            j.peak = max([j.peak] + [fp for _, fp in us])
            cap = leanw.table_cap([m]) or RUNAWAY
            if j.peak / GB > cap and j.p.poll() is None:
                j.kill()
                j.runaway = f'buildpar: killed {m} (memory {j.peak / GB:.1f} GB > {cap:g} GB)\n'
            for rss, fp in ([] if WIN else us):
                if (rss - fp) / GB > shared:  # the largest seen
                    shared = costs['_shared'] = round((rss - fp) / GB, 2)
        # finished modules
        for m, j in list(running.items()):
            if dry or j.p.poll() is not None:
                del running[m]
                if dry:
                    rc = 0
                else:
                    j.reader.join()
                    rc = j.p.returncode
                    c = cost(costs, m)
                    if j.peak and not j.runaway:  # a lean ran: not just Lake finding the module up to date
                        c = costs[m] = {**c, 'time': round(time.time() - j.t0, 1),
                                        'mem': round(j.peak / GB, 2)}
                        save_costs(costs)
                    text = ''.join(j.out) + j.runaway
                    note = f' ({c["time"]}s, {j.peak / GB:.1f} GB)' if j.peak else ' (no lean ran)'
                    print(f'{tag(rc == 0)} {"built" if rc == 0 else "FAILED"} {m}{note}', flush=True)
                    if rc != 0 or re.search(r'warning|error', text):
                        sys.stdout.write(text)
                if rc != 0:  # keep going: drop the module and everything above it
                    failed.add(m)
                    stack = [m]
                    while stack:
                        x = stack.pop()
                        todo.discard(x)
                        stack += [u for u in users[x] if u in todo]
                    continue
                done.add(m)
                todo.discard(m)
        # over the budget: kill the newest module and queue it again
        used = 0 if dry else memtree.measure(memtree.tree(os.getpid(), kids))[0] / GB
        if used > budget and len(running) > 1:
            m, j = max(running.items(), key=lambda kv: kv[1].t0)
            j.kill()
            del running[m]
            c = costs.setdefault(m, dict(DEFAULT))
            c['mem'] = round(max(c['mem'], j.peak / GB) * 1.5, 2)
            save_costs(costs)
            print(f'{tag()} {used:.1f} GB in use; stopped {m}, to retry later', flush=True)
        # start ready modules that fit
        est = max(used, shared) + sum(max(cost(costs, m)['mem'] + LAKE - j.peak / GB, 0)
                                      for m, j in running.items())
        ready = sorted((m for m in todo if m not in running and all(d in done for d in deps[m])),
                       key=lambda m: -prio[m])
        # a module whose imports came out of their builds with the same public .olean (a `module`
        # importing a changed proof) is up to date after all: skip it without starting Lake
        while not dry and ready and (fresh := [m for m in ready if up_to_date(m, deps)]):
            for m in fresh:
                print(f'{tag(1)} up to date {m}', flush=True)
                done.add(m)
                todo.discard(m)
            ready = sorted((m for m in todo if m not in running and all(d in done for d in deps[m])),
                           key=lambda m: -prio[m])
        for m in ready:
            c = cost(costs, m)['mem'] + LAKE
            if running and (est + c > budget or jobs and len(running) >= jobs):
                break
            print(f'{tag()} start {m} (est. {est + c:.1f} GB)', flush=True)
            running[m] = None if dry else Job(m)
            est += c
            if dry:  # nothing runs: finish it at the next step
                running[m] = type('J', (), {'t0': 0, 'peak': 0})()
        if not dry:
            time.sleep(1)
    if failed:
        print('buildpar: FAILED', ' '.join(sorted(failed)), flush=True)
    return 1 if failed else 0


def reconfigure(*opts):
    """Elaborate Lake's configuration again, with the options OPTS (`-K key=value`)."""
    subprocess.run(['lake', '-R', *opts, 'env', 'true'], cwd=ROOT, check=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--budget', type=float, metavar='GB',
                    default=float(os.environ.get('BUILDPAR_BUDGET') or 0) or None)
    ap.add_argument('--jobs', type=int, metavar='N',
                    default=int(os.environ.get('BUILDPAR_JOBS') or 0) or None)
    ap.add_argument('--root', action='append', metavar='M')
    ap.add_argument('--dry-run', action='store_true')
    args = ap.parse_args()
    for f in (sys.stdout, sys.stderr):  # Lake's output may not fit the console's code page
        f.reconfigure(errors='backslashreplace')
    if args.budget is None:
        avail = memtree.available() / GB
        args.budget = round(max(0.8 * avail, MIN_BUDGET), 1)
        print(f'buildpar: {avail:.1f} GB available, budget {args.budget:g} GB', flush=True)
    if not args.dry_run and not os.environ.get('BUILDPAR_UNDER_LEANW'):  # the backstop
        env = {**os.environ, 'BUILDPAR_UNDER_LEANW': '1', 'LEANW_MAX_GB': str(round(args.budget * BACKSTOP, 1)),
               'LEANW_TIMEOUT': os.environ.get('LEANW_TIMEOUT', '3600')}
        argv = [sys.executable, str(LEANW), sys.executable, __file__, *sys.argv[1:],
                '--budget', str(args.budget)]
        sys.exit(subprocess.run(argv, env=env).returncode)

    args.root = args.root or ['Mathri']
    deps = graph(args.root)
    order = topo(deps)
    todo = outdated(deps, order)
    costs = load_costs()
    print(f'buildpar: {len(todo)} of {len(deps)} modules to build', flush=True)
    t0 = time.time()
    limited = args.jobs and not args.dry_run
    if limited:
        print(f'buildpar: at most {args.jobs} modules at once, one thread each', flush=True)
        os.environ['LEAN_NUM_THREADS'] = str(args.jobs)  # Lake's own threads
        reconfigure('-K', 'leanThreads=1')
    try:
        rc = schedule(deps, order, todo, costs, args.budget - MARGIN, args.jobs, args.dry_run)
        if rc == 0 and not args.dry_run:
            target = [] if args.root == ['Mathri'] else args.root
            rc = subprocess.run(['lake', 'build', *target], cwd=ROOT).returncode
    finally:
        if limited:
            reconfigure()
    print(f'buildpar: done in {time.time() - t0:.0f}s, exit {rc}', flush=True)
    sys.exit(rc)


if __name__ == '__main__':
    main()
