#!/usr/bin/env python3
"""Run a command (typically `lake env lean ...` or `lake build ...`) under a watchdog.

Every LEANW_INTERVAL seconds (default 1) the physical memory of the whole process tree is measured
(tools/memtree.py: each process's own memory, plus the shared, memory-mapped .olean pages once);
above LEANW_MAX_GB (default 8) or past LEANW_TIMEOUT seconds (default 1500) the tree is killed and
the exit status is 137. Prints a status line to stderr every LEANW_REPORT seconds (default 60) and
the peak at the end. The command sees the cap in LEANW_CAP_GB (tools/checklib.py fits
tools/buildpar.py's budget under it).

    tools/leanw.py lake env lean -M 8000 Foo.lean
"""
import os
import subprocess
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import memtree  # noqa: E402

GB = 1 << 30


def setting(name, default):
    return float(os.environ.get(name) or default)


def say(msg):
    print(f'leanw: {msg}', file=sys.stderr, flush=True)


def main():
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    interval, report = setting('LEANW_INTERVAL', 1), setting('LEANW_REPORT', 60)
    maxgb, timeout = setting('LEANW_MAX_GB', 8), setting('LEANW_TIMEOUT', 1500)
    start = last = time.monotonic()
    try:
        p = subprocess.Popen(sys.argv[1:], env={**os.environ, 'LEANW_CAP_GB': str(maxgb)})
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
