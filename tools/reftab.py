#!/usr/bin/env python3
"""Make the reference tables of the binary32 functions (tests/reftab.h) that are missing or stale.

Usage: tools/reftab.py [FUNC ...]   (default: every function of tests/reftab.h)

The tables go to $MATHRI_REFTAB (default build/reftab), FUNC.rt each: one pass of MPFR over the
function's domain (tools/gen_reftab.c, on every CPU), a few minutes per function.  A table is stale
when its header names another format or approximation version than tests/reftab.h.  The exhaustive
tests of tools/check_c.py read them and fail without them.  CC and MPFR_PREFIX as for check_c.py.
"""
import os
import re
import shlex
import struct
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from checklib import EXE, ROOT, mpfr_prefix, run, say  # noqa: E402

HEADER = ROOT / 'tests' / 'reftab.h'


def versions():
    src = HEADER.read_text(encoding='utf-8')
    ver = int(re.search(r'#define REFTAB_VERSION (\d+)', src).group(1))
    approx = int(re.search(r'#define REFTAB_APPROX_VERSION (\d+)', src).group(1))
    funcs = re.findall(r'^\s*\{"(\w+)", REFTAB_', src, re.M)
    return ver, approx, funcs


def table_dir():
    return Path(os.environ.get('MATHRI_REFTAB') or ROOT / 'build' / 'reftab').resolve()


def header(path):
    """(version, approximation version, function, hash) of a table, or None."""
    try:
        with open(path, 'rb') as f:
            h = f.read(112)
    except OSError:
        return None
    if len(h) < 112 or h[:8] != b'MATHRIRT':
        return None
    ver, approx = struct.unpack_from('<II', h, 8)
    func = h[16:32].split(b'\0')[0].decode()
    (hsh,) = struct.unpack_from('<Q', h, 80)
    return ver, approx, func, hsh


def fresh(path, func):
    ver, approx, _ = versions()
    h = header(path)
    return h is not None and h[:3] == (ver, approx, func)


def main():
    ver, approx, funcs = versions()
    want = sys.argv[1:] or funcs
    bad = [f for f in want if f not in funcs]
    if bad:
        sys.exit(f'no table of {", ".join(bad)} in tests/reftab.h')
    d = table_dir()
    d.mkdir(parents=True, exist_ok=True)
    todo = [f for f in want if not fresh(d / f'{f}.rt', f)]
    if not todo:
        say('every table is there')
        return
    os.chdir(ROOT)
    gen = d / ('gen_reftab' + EXE)
    mpfr = mpfr_prefix()
    run(shlex.split(os.environ.get('CC') or 'cc'), '-std=c99', '-O2', '-ffp-contract=off', '-Wall',
        '-Wextra', '-Werror', '-Itests', f'-I{mpfr}/include', 'tools/gen_reftab.c', f'-L{mpfr}/lib',
        '-lmpfr', '-lgmp', '-lpthread', '-o', gen)
    for f in todo:
        say(f'{f}: ', end='')
        tmp = d / f'{f}.rt.part'
        run(gen, f, tmp, os.cpu_count() or 1)
        os.replace(tmp, d / f'{f}.rt')


if __name__ == '__main__':
    main()
