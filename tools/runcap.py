#!/usr/bin/env python3
"""Run a command (typically `lake env lean ...` or `lake build ...`) under a watchdog.

Every RUNCAP_INTERVAL seconds (default 1) the physical memory of the whole process tree is measured
(tools/memtree.py: each process's own memory, plus the shared, memory-mapped .olean pages once);
above RUNCAP_MAX_GB (default 8) or past RUNCAP_TIMEOUT seconds (default 1500) the tree is killed and
the exit status is 137. Prints a status line to stderr every RUNCAP_REPORT seconds (default 60) and
the peak at the end. The command sees the cap in RUNCAP_CAP_GB (tools/checklib.py fits
tools/buildpar.py's budget under it).

A command that needs more names its target, module or script in tools/runcaps.txt (RUNCAP_CAPS
names another table): a line `NAME GB`, NAME a glob. An argument matches when it is NAME or ends in
`.NAME`, both read with `/` as `.` and without `.lean`: `MathriEmit.lean`, `F:/r/MathriEmit.lean`
and `MathriEmit` all match `MathriEmit`. The cap is RUNCAP_MAX_GB if set, else the largest of the
lines matched, else the default.

    tools/runcap.py lake env lean -M 8000 Foo.lean
"""
import os
import subprocess
import sys
import time
from fnmatch import fnmatchcase
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import memtree  # noqa: E402

GB = 1 << 30
CAPS = Path(__file__).resolve().parent / 'runcaps.txt'
DEFAULT_GB = 8


def dotted(name):
    name = name.replace('\\', '/')
    return (name[:-5] if name.endswith('.lean') else name).replace('/', '.')


def table_cap(args):
    """The largest cap of the table's lines that an argument matches, or None."""
    try:
        lines = Path(os.environ.get('RUNCAP_CAPS') or CAPS).read_text(encoding='utf-8').splitlines()
    except FileNotFoundError:
        return None
    names, caps = [dotted(a) for a in args], []
    for line in lines:
        if line := line.split('#', 1)[0].strip():
            pat, gb = line.split()
            pat = dotted(pat)
            if any(fnmatchcase(a, pat) or fnmatchcase(a, '*.' + pat) for a in names):
                caps.append(float(gb))
    return max(caps, default=None)


def setting(name, default):
    return float(os.environ.get(name) or default)


def say(msg):
    print(f'runcap: {msg}', file=sys.stderr, flush=True)


def main():
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    interval, report = setting('RUNCAP_INTERVAL', 1), setting('RUNCAP_REPORT', 60)
    timeout = setting('RUNCAP_TIMEOUT', 1500)
    maxgb = (float(os.environ['RUNCAP_MAX_GB']) if os.environ.get('RUNCAP_MAX_GB') else
             table_cap(sys.argv[1:]) or DEFAULT_GB)
    start = last = time.monotonic()
    try:
        p = subprocess.Popen(sys.argv[1:], env={**os.environ, 'RUNCAP_CAP_GB': str(maxgb)})
    except OSError as e:
        say(f'{sys.argv[1]}: {e.strerror}')
        sys.exit(127)
    peak = ppeak = 0.0
    try:
        while True:
            try:
                p.wait(timeout=interval)
                break
            except subprocess.TimeoutExpired:
                pass
            total, private = memtree.measure(memtree.tree(p.pid))
            gb, pgb = total / GB, private / GB
            peak, ppeak = max(peak, gb), max(ppeak, pgb)
            now = time.monotonic()
            if now - last >= report:
                say(f'{now - start:.0f}s {gb:.1f} GB')
                last = now
            why = (f'memory {gb:.1f} GB > {maxgb:g} GB' if gb > maxgb else
                   f'time > {timeout:g} s' if now - start > timeout else None)
            if why:
                memtree.kill_tree(p.pid)
                p.wait()
                say(f'killed ({why})')
                sys.exit(137)
    except KeyboardInterrupt:
        memtree.kill_tree(p.pid)
        p.wait()
        say('interrupted')
        sys.exit(130)
    rc = p.returncode if p.returncode >= 0 else 128 - p.returncode  # killed by a signal
    say(f'done in {time.monotonic() - start:.0f}s, peak {peak:.1f} GB '
        f'({ppeak:.1f} GB private, sampled), exit {rc}')
    sys.exit(rc)


if __name__ == '__main__':
    main()
