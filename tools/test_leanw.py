#!/usr/bin/env python3
"""Tests of tools/leanw.py's caps: the table tools/leancaps.txt (here a temporary one, through
LEANW_CAPS) sets the cap of the commands that name a target or module it lists, LEANW_MAX_GB
overrides it, and the default stays 8 GB.

    python tools/test_leanw.py
"""
import os
import subprocess
import sys
import tempfile
from pathlib import Path

LEANW = Path(__file__).resolve().parent / 'leanw.py'
# A child that holds about 400 MB for 3 s; its first argument only names a target.
HOG = 'import sys, time; b = bytearray(400 << 20); b[::4096] = b"x" * len(b[::4096]); time.sleep(3)'


def run(caps, *names, **env):
    with tempfile.TemporaryDirectory() as d:
        table = Path(d) / 'caps.txt'
        table.write_text(caps, encoding='utf-8')
        env = {**{k: v for k, v in os.environ.items() if k != 'LEANW_MAX_GB'},
               'LEANW_CAPS': str(table), 'LEANW_REPORT': '1000', **env}
        return subprocess.run([sys.executable, LEANW, sys.executable, '-c', HOG, *names], env=env,
                              capture_output=True, text=True).returncode


CAPS = """\
# a comment
hog-target 0.1
Tests.Hog.* 0.1
"""


def main():
    cases = [
        ('a target the table lists: its cap', run(CAPS, 'hog-target'), 137),
        ('a module by its file path, matched by a pattern', run(CAPS, 'Tests/Hog/A.lean'), 137),
        ('a module by its absolute path', run(CAPS, str(Path('F:/x/Tests/Hog/A.lean'))), 137),
        ('nothing listed: the default, 8 GB', run(CAPS, 'other-target'), 0),
        ('LEANW_MAX_GB overrides the table', run(CAPS, 'hog-target', LEANW_MAX_GB='8'), 0),
    ]
    bad = [(what, got, want) for what, got, want in cases if got != want]
    for what, got, want in cases:
        print(f'{"ok  " if got == want else "FAIL"} {what}: exit {got}, expected {want}')
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
