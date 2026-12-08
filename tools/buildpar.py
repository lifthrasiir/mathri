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
the newest module is killed, its estimate raised, and it is queued again. Each module's peak private
memory and time are kept in .lake/buildcost.json for the next run; unknown modules are assumed
heavy. A final plain `lake build` catches whatever the mtime test below missed. The whole run is
under tools/leanw.py, with the budget as its cap.

Usage: tools/buildpar.py [--budget GB] [--dry-run]
"""
import argparse
import json
import os
import re
import subprocess
import sys
import signal
import threading
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import memtree  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
COSTS = ROOT / '.lake' / 'buildcost.json'
OLEAN = ROOT / '.lake' / 'build' / 'lib' / 'lean'
LEANW = ROOT / 'tools' / 'leanw.py'
GB = 1 << 30
DEFAULT = {'mem': 2.0, 'time': 10.0}  # an unmeasured module: heavy, so it does not overcommit
MARGIN = 0.5  # GB kept free below the budget
LAKE = 0.3  # GB: a Lake process of its own, and a lean process's start


def src(mod):
    return ROOT / (mod.replace('.', '/') + '.lean')


def imports(mod):
    return re.findall(r'^import\s+(Mathri\S*)', src(mod).read_text(), re.M)


def graph():
    deps, todo = {}, ['Mathri']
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


def outdated(deps, order):
    """Modules whose .olean is missing or older than their source or an import's .olean."""
    stamp, out = {}, set()
    for m in order:
        o = OLEAN / (m.replace('.', '/') + '.olean')
        t = o.stat().st_mtime if o.exists() else None
        if t is None or t < src(m).stat().st_mtime or any(d in out or stamp[d] > t for d in deps[m]):
            out.add(m)
            t = float('inf')
        stamp[m] = t
    return out


def load_costs():
    try:
        return json.loads(COSTS.read_text())
    except (OSError, ValueError):
        return {}


def save_costs(costs):
    COSTS.write_text(json.dumps(costs, indent=1, sort_keys=True))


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
        self.mod, self.t0, self.peak, self.out = mod, time.time(), 0, []
        group = ({'creationflags': subprocess.CREATE_NEW_PROCESS_GROUP} if os.name == 'nt' else
                 {'start_new_session': True})
        self.p = subprocess.Popen(['lake', 'build', mod], cwd=ROOT, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, text=True, **group)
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
        self.p.wait()


def schedule(deps, order, todo, costs, budget, dry):
    users = {m: [u for u in deps if m in deps[u]] for m in deps}
    prio = {}  # time along the longest path from the module to the end
    for m in reversed(order):
        prio[m] = cost(costs, m)['time'] + max((prio[u] for u in users[m]), default=0)
    done = set(deps) - todo
    running = {}
    while todo or running:
        shared = costs.get('_shared', 3.6)
        procs = {} if dry else memtree.processes()
        kids = memtree.children(procs)
        for m, us in ({} if dry else lean_usage(running, procs, kids)).items():
            running[m].peak = max([running[m].peak] + [fp for _, fp in us])
            for rss, fp in us:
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
                    if j.peak:  # a lean ran: not just Lake finding the module up to date
                        c = costs[m] = {**c, 'time': round(time.time() - j.t0, 1),
                                        'mem': round(j.peak / GB, 2)}
                        save_costs(costs)
                    text = ''.join(j.out)
                    note = f' ({c["time"]}s, {j.peak / GB:.1f} GB)' if j.peak else ' (no lean ran)'
                    print(f'buildpar: {"built" if rc == 0 else "FAILED"} {m}{note}', flush=True)
                    if rc != 0 or re.search(r'warning|error', text):
                        sys.stdout.write(text)
                if rc != 0:
                    for k in running.values():
                        k.kill()
                    return rc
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
            print(f'buildpar: {used:.1f} GB in use; stopped {m}, to retry later', flush=True)
        # start ready modules that fit
        est = max(used, shared) + sum(max(cost(costs, m)['mem'] + LAKE - j.peak / GB, 0)
                                      for m, j in running.items())
        ready = sorted((m for m in todo if m not in running and all(d in done for d in deps[m])),
                       key=lambda m: -prio[m])
        for m in ready:
            c = cost(costs, m)['mem'] + LAKE
            if running and est + c > budget:
                break
            print(f'buildpar: start {m} (est. {est + c:.1f} GB)', flush=True)
            running[m] = None if dry else Job(m)
            est += c
            if dry:  # nothing runs: finish it at the next step
                running[m] = type('J', (), {'t0': 0, 'peak': 0})()
        if not dry:
            time.sleep(1)
    return 0


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--budget', type=float, metavar='GB',
                    default=float(os.environ.get('LEANW_MAX_GB', 8)))
    ap.add_argument('--dry-run', action='store_true')
    args = ap.parse_args()
    if not args.dry_run and not os.environ.get('BUILDPAR_UNDER_LEANW'):  # the backstop
        env = {**os.environ, 'BUILDPAR_UNDER_LEANW': '1', 'LEANW_MAX_GB': str(args.budget),
               'LEANW_TIMEOUT': os.environ.get('LEANW_TIMEOUT', '3600')}
        argv = [sys.executable, str(LEANW), sys.executable, __file__, *sys.argv[1:],
                '--budget', str(args.budget)]
        sys.exit(subprocess.run(argv, env=env).returncode)

    deps = graph()
    order = topo(deps)
    todo = outdated(deps, order)
    costs = load_costs()
    print(f'buildpar: {len(todo)} of {len(deps)} modules to build', flush=True)
    t0 = time.time()
    rc = schedule(deps, order, todo, costs, args.budget - MARGIN, args.dry_run)
    if rc == 0 and not args.dry_run:
        rc = subprocess.run(['lake', 'build'], cwd=ROOT).returncode
    print(f'buildpar: done in {time.time() - t0:.0f}s, exit {rc}', flush=True)
    sys.exit(rc)


if __name__ == '__main__':
    main()
