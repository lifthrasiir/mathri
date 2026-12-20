#!/usr/bin/env python3
"""Fetch or make the reference tables of the binary32 functions (tests/reftab.h) that are missing
or stale.

Usage: tools/reftab.py [--generate] [FUNC ...]   (default: every function of tests/reftab.h)
       tools/reftab.py --pack DIR                (the release files of every table, into DIR)

The tables go to $MATHRI_REFTAB (default build/reftab), FUNC.rt.xz each, and stay compressed: the
tests (tests/reftab.h, tests/xzdec.h) decode them in memory (an old FUNC.rt beside is read too).
A missing table is downloaded from the release `reftab-v<format>.<approximation>` of the
repository (FUNC.rt.xz, a few minutes for all) and checked against the SHA-256 listed below, which
is of the decompressed table.  With --generate, or when this version has no release, it is made
here: one pass of MPFR over the function's domain (tools/gen_reftab.c, on every CPU), about 5
minutes per function on 16 cores, then compressed (xz -6, or Python's lzma without xz); a table
made here must have the listed SHA-256 too, as MPFR and the approximation give the same bits
everywhere.  A table is stale when its header (the first bytes once decompressed) names another
format or approximation version than tests/reftab.h.  The
exhaustive tests of tools/check_c.py read them and fail without them.  CC and MPFR_PREFIX as for
check_c.py.

A new format or approximation version needs a new release: --pack writes the .xz files and prints
the hashes to list here; upload them with `gh release create reftab-vF.A DIR/*.xz`.
"""
import hashlib
import lzma
import os
import re
import shlex
import shutil
import struct
import sys
import urllib.request
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from checklib import EXE, ROOT, fail, mpfr_prefix, run, say  # noqa: E402

HEADER = ROOT / 'tests' / 'reftab.h'
URL = 'https://github.com/lifthrasiir/mathri/releases/download/{tag}/{name}'

# The SHA-256 of each table (uncompressed), by release.
SHA256 = {
    'reftab-v4.2': {
        'sinf': 'aaf375436d71eb1cc4cd64d72d7b2e480469f5e50611f2d7dcb16eec6fbb60c9',
        'cosf': 'fcb01a179bdbf79dc3b34a99aa100881b554c15a37c0313beffc47c6aea40340',
        'tanf': '714cd6eec4581ea24868881ea67f2e82cf45b5ae5b00e42eb53d44bd66bde8fd',
        'expf': 'ddfe7c07e58a6face4a653244d17cfbb0b45153f5403c63b9d5123e22cfdf9ea',
        'exp2f': '97c49a6abc9fac8e9f73798435258a767c8a3fb5b0f6e14c0da909a7de03c563',
        'logf': '6d624a2d68b8a9d243456b23b5172dedb00caf3f05968df9f6877daf80a80bd2',
        'log2f': 'f9090ed93e9933afd969499c743de34314776d9fa2b9be242291a093f3c6d10b',
        'atanf': '136c1207fb65c22aa1b40885790f90080a4bf1fb549da00195eb5aa8a160fa48',
        'asinf': '33ee61c0b075a83373fb7bb30dc91c3a45d9579d3342e73586850571d45dddb8',
        'acosf': '3549c6ef6ec637b0f9caf4534bc276ef1558b3aa9155a26596b74add22ae62ee',
        'sinhf': '1742d6ff588b6c3cf57f25fc93e778729219c24e976ae4f914913e97c8a7dbb1',
        'coshf': '6d3d4ba0475ed9729a04a4705b9dd20f0e48ef8e9eaeaf5a9d4352b90fe19378',
        'tanhf': 'fa4c13009b72302120f20b82899c8355974a6b57f74ec11e9dea90048b1e5fb0',
        'asinhf': '68d413d2687c7a9b9aba7e981f334e02d5818a1471a910c5885bace66f6c8ffb',
        'acoshf': '94cabf88dce144c9cdd82737aa529cf553643ae1eb83239be84ad143e8dc35f1',
        'atanhf': '484d93b6d5297b2d7048a1d18e94a6b6f786481f0547eacd3bfaae84d6661c1f',
        'sinpif': 'd46447af8b09fcd9ea8acc7003674398d80e065b22d7cdc23370145b10f14741',
        'cospif': 'f649b0ef947b44b4dec281913cc82cac7e4399ef09c64be50cee73fdc4da79be',
        'tanpif': '91099eb476f290110647bb8b73bb2bd5585d692b7d6227c3ec5461af2877e3a6',
        'exp10f': '5d2d7cd712be09729f23ea0e973d1f0fbfd896dc090f49af96da508f53ae454d',
        'exp2m1f': '0706da2c72411568ae0d15ac14b521421f2e35bd5dc20dafbff2624edb6c876d',
        'expm1f': '5550230b2bc95a255b20db3c703f2952a5970c87abbf88bf9a9b7ccbd82ff59f',
        'exp10m1f': '1019b9517658624dd7a66a86180bda427695da4b94e6eb1654d2fc2595ed3b3b',
        'log10f': '4e762ef9181031160bd0e5a28646a3fcda7c15b8f6ac34e72d75988c1306ad41',
        'log1pf': '01708be75177ee8ed16873117caae19ce90978a315675b28a20181c5a086b07e',
        'log2p1f': '067c2b2e411ede196deb01e66cc468a051c9d3b2d5ab7daef25231af141de319',
        'log10p1f': '7bad5ab337cd1a7ec6f5d6bc1acee691e37f37b6b56cd82391f78d15a8e24dc6',
        'atanpif': '2539e2ab9f73fa1231638452d6ab98fea6bff5cb22fe491d8b288cd81dd97056',
        'asinpif': 'c104599e03d52de39052051ec017461454e8087860d7afa8ff540bed2d685d17',
        'acospif': '2765400c305cc6c9ad6b4151c4ec4dee603127827495bf626017349ccdfc45ab',
        'erff': 'a270f4b6af84e6bb412348e6bf3e5db7f328faf9cf5b8b37734fbc85c18748c3',
        'cbrtf': 'ddf3cff291b93d4c8c2eb168047f5dc08a07299a811c684d7f47cce549a43ba5',
        'erfcf': '5c08475d8291fc61473f6e2ca6c842936c207815f6bfa37830d76376fc1a546e',
        'rsqrtf': 'd908e5af20e7755434c182efe0a9b155fb109b3919d1fb0bc3aa2f80f3a678dd',
        'tgammaf': '0dd50e6fd2d4c386e778da19314a17bba39ed67cf841bb4d1e4978c3431953ff',
        'lgammaf': 'c6b4aa9a0a24cea45e6442cdaba05ab761ecd359ea9447f4e48f592fc6cf6c74',
    },
}


def versions():
    src = HEADER.read_text(encoding='utf-8')
    ver = int(re.search(r'#define REFTAB_VERSION (\d+)', src).group(1))
    approx = int(re.search(r'#define REFTAB_APPROX_VERSION (\d+)', src).group(1))
    funcs = re.findall(r'^\s*\{"(\w+)", REFTAB_', src, re.M)
    return ver, approx, funcs


def release_tag():
    ver, approx, _ = versions()
    return f'reftab-v{ver}.{approx}'


def table_dir():
    return Path(os.environ.get('MATHRI_REFTAB') or ROOT / 'build' / 'reftab').resolve()


def header(path):
    """(version, approximation version, function, hash) of a table (.rt or .rt.xz), or None."""
    try:
        with (lzma.open if str(path).endswith('.xz') else open)(path, 'rb') as f:
            h = f.read(112)
    except (OSError, EOFError, lzma.LZMAError):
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


def find(d, func):
    """The fresh table of func in d (FUNC.rt.xz, else FUNC.rt), or None."""
    for name in (f'{func}.rt.xz', f'{func}.rt'):
        if fresh(d / name, func):
            return d / name
    return None


def sha256(path):
    """The SHA-256 of a table, decompressed."""
    h = hashlib.sha256()
    with (lzma.open if str(path).endswith('.xz') else open)(path, 'rb') as f:
        while chunk := f.read(1 << 24):
            h.update(chunk)
    return h.hexdigest()


def compress(src, dst, level='-6'):
    """src (a raw table) to the .xz file dst; dst appears whole or not at all."""
    part = Path(str(dst) + '.part')
    if shutil.which('xz'):
        with open(part, 'wb') as o:
            run('xz', level, '-T0', '-c', src, stdout=o)
    else:
        with open(src, 'rb') as i, lzma.open(part, 'wb', format=lzma.FORMAT_XZ,
                                             check=lzma.CHECK_CRC64, preset=6) as o:
            shutil.copyfileobj(i, o, 1 << 24)
    os.replace(part, dst)


def fetch(tag, func, dest):
    """Download FUNC.rt.xz of the release TAG into dest, as it is; False if it is not there.
    Returns the SHA-256 of the decompressed table."""
    url = URL.format(tag=tag, name=f'{func}.rt.xz')
    req = urllib.request.Request(url, headers={'User-Agent': 'mathri-reftab'})
    try:
        resp = urllib.request.urlopen(req, timeout=60)
    except OSError as e:
        say(f'{func}: cannot download {url} ({e})')
        return False
    dec = lzma.LZMADecompressor()
    h = hashlib.sha256()
    with resp, open(dest, 'wb') as out:
        while chunk := resp.read(1 << 20):
            out.write(chunk)
            h.update(dec.decompress(chunk))
    if not dec.eof:
        fail(f'{func}: {url} is truncated')
    return h.hexdigest()


def generator(d):
    gen = d / ('gen_reftab' + EXE)
    mpfr = mpfr_prefix()
    run(shlex.split(os.environ.get('CC') or 'cc'), '-std=c99', '-O2', '-ffp-contract=off', '-Wall',
        '-Wextra', '-Werror', '-Itests', f'-I{mpfr}/include', 'tools/gen_reftab.c', f'-L{mpfr}/lib',
        '-lmpfr', '-lgmp', '-lm', '-lpthread', '-o', gen)
    return gen


def pack(out):
    _, _, funcs = versions()
    d = table_dir()
    out = Path(out)
    out.mkdir(parents=True, exist_ok=True)
    for f in funcs:
        src = find(d, f)
        if not src:
            fail(f'{d / f}.rt.xz: missing or stale; make it first')
        say(f'    \'{f}\': \'{sha256(src)}\',')
        if not (out / f'{f}.rt.xz').exists():
            if src.suffix == '.xz':
                shutil.copyfile(src, out / f'{f}.rt.xz')
            else:
                compress(src, out / f'{f}.rt.xz', '-9')


def main():
    os.chdir(ROOT)
    args = sys.argv[1:]
    if args[:1] == ['--pack']:
        pack(args[1])
        return
    generate = args[:1] == ['--generate']
    if generate:
        args = args[1:]
    _, _, funcs = versions()
    want = args or funcs
    bad = [f for f in want if f not in funcs]
    if bad:
        sys.exit(f'no table of {", ".join(bad)} in tests/reftab.h')
    d = table_dir()
    d.mkdir(parents=True, exist_ok=True)
    todo = [f for f in want if not find(d, f)]
    if not todo:
        say('every table is there')
        return
    tag = release_tag()
    sums = SHA256.get(tag, {})
    gen = None
    for f in todo:
        dest = d / f'{f}.rt.xz'
        tmp = d / f'{f}.rt.xz.part'
        how = 'downloaded'
        got = None if generate or f not in sums else fetch(tag, f, tmp)
        if not got:
            gen = gen or generator(d)
            raw = d / f'{f}.rt.part'
            say(f'{f}: ', end='')
            run(gen, f, raw, os.cpu_count() or 1)
            how = 'made'
            got = sha256(raw)
            compress(raw, tmp)
            raw.unlink()
        if f in sums and got != sums[f]:
            fail(f'{f}: the table {how} here has SHA-256 {got}, not {sums[f]} ({tmp})')
        os.replace(tmp, dest)
        say(f'{f}: {how}' + (', SHA-256 as listed' if f in sums else ''))


if __name__ == '__main__':
    main()
