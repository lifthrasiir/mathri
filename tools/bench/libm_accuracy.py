#!/usr/bin/env python3
"""The measured errors of the libraries' functions, on the inputs of tests/bench_table.c.

    tools/bench/libm_accuracy.py BENCH_ACCURACY [-j N] [-o FILE] [--arch ARCH] [FUNCTION…]

BENCH_ACCURACY is tests/bench_accuracy.c, built with the libraries, or a command that runs it in a VM. The
rows replace those of the same machine, library and function in FILE (docs/timings/accuracy.tsv). Every result is compared with the exact
value, not with its rounding, enclosed by python-flint (Arb) at whatever precision that takes: a correctly
rounded function has errors up to 0.5 ulp in round-to-nearest, and up to 1 in the directed modes, never 0. A
measured error is only a lower bound of the largest one, and says nothing about what a library promises.

Columns: arch, library, function, name, domain, mode, part (`re`, `im` of a complex result, `sin`, `cos` of sincos and sincospi, else `-`),
inputs (compared), max_ulp (the largest error, in ulps of the exact value's binade), misrounded (how many
results are not the correctly rounded one), wrong (how many are a NaN, or an infinity or a finite number of
the other kind or sign than the exact value; not in max_ulp), at (the input of max_ulp).
Needs python-flint and numpy (.venv)."""
import argparse, math, os, subprocess, sys
from concurrent.futures import ProcessPoolExecutor, as_completed
import numpy as np
from flint import acb, arb, ctx, fmpq

MODES = ['RN', 'RD', 'RU', 'RZ']
DOMAINS = ['typical', 'log-uniform']
N = 1 << 18
one = arb(1)

def ln(n): return arb(n).log()
def ndtri(p):    # Φ^-1
    return -((2 * p).erfcinv() * arb(2).sqrt())
def xpow(x, y):
    if x > 0: return (y * x.log()).exp()
    n = int(y.unique_fmpz())    # x < 0: y is an integer
    r = (y * (-x).log()).exp()
    return -r if n & 1 else r
def deg(f, x):    # f(πx/180), f one of arb's functions of πx at a rational or a real
    if x.is_integer(): return getattr(arb, f + '_fmpq')(fmpq(x.unique_fmpz() % 360, 180))
    return getattr(x / 180, f)()
def fresnel(x, s):    # S or C; Arb's stay wide for x from 2^34 to 2^63, whatever the precision
    if abs(x) < 2 ** 20: return x.fresnel_s() if s else x.fresnel_c()
    a = abs(x); u = arb.pi() * a * a; f = g = arb(0); t = one    # t = ±1·3·…·(2k-1) / u^k
    for k in range(16):
        if k & 1: g += t if k % 4 == 1 else -t
        else: f += t if k % 4 == 0 else -t
        t *= (2 * k + 1) / u
    err = arb(0, t.upper()); f = (f + err) / (arb.pi() * a); g = (g + err) / (arb.pi() * a)    # below the first term left out
    c, d = (a * a / 2).cos_pi(), (a * a / 2).sin_pi()
    r = arb(0.5) - f * c - g * d if s else arb(0.5) + f * d - g * c
    return r if x > 0 else -r
def gammainc(a, x, q):    # Q(a, x) or P(a, x); far from the mean one of them is below 2^-10000
    u = x / a
    if abs(x - a) > max(a, 1) / 2 and max(a, x) > 2 ** 20 or a > 1000 and a * (u - 1 - u.log()) > 8000:    # Chernoff's bound
        return tiny if q == (x > a) else one - tiny
    return x.gamma_upper(a, regularized=1) if q else x.gamma_lower(a, regularized=1)
def betainc(a, b, x):    # by Chernoff's bound, far from the mean, below 2^-10000 or as near 1
    n = float(a) + float(b); m = float(a) / n; l = float(b) / n; u = float(x)
    if n > 2 ** 15 and m > 0 and l > 0 and float(a) * math.log(m / u) + float(b) * (math.log(l) - math.log1p(-u)) > 8000:
        return tiny if u < m else one - tiny
    if ctx.prec > 1440: raise ValueError    # seldom helps
    return x.beta_lower(a, b, regularized=1)
def zeta(s, q):
    if s <= 256: return s.zeta(q)
    e = s * q.log()
    if abs(e) > 10000: return arb(2) ** (-10000 if e > 0 else 10000)
    if q >= 32: return tiny
    n = 200; t = ((1 - s) * (q + n).log()).exp()    # the terms left out: at most their integral and the first
    return sum((-s * (q + k).log()).exp() for k in range(n)) + arb(0, (t / (s - 1) + t / (q + n)).upper())
def rzeta(s):
    if s > 12000: return one + tiny
    if s > -4096: return s.zeta()
    h = (s / 2).sin_pi()    # beyond 2^10000 but at the zeros
    return h if h.is_zero() else arb(2 ** 10000 if h > 0 else -2 ** 10000)
def powm1(x, y):
    if x > 0: return (y * x.log()).expm1()
    t = y * (-x).log()
    return -t.exp() - 1 if int(y.unique_fmpz()) & 1 else t.expm1()
tiny = arb(2) ** -10000
def tri(x): return acb(x).polygamma(1).real
def ellk(k): return arb.pi() / (2 * one.agm((1 - k * k).sqrt()))

REAL = {
    'acos': lambda x: x.acos(), 'asin': lambda x: x.asin(), 'atan': lambda x: x.atan(),
    'acosh': lambda x: x.acosh(), 'asinh': lambda x: x.asinh(), 'atanh': lambda x: x.atanh(),
    'acospi': lambda x: x.acos() / arb.pi(), 'asinpi': lambda x: x.asin() / arb.pi(), 'atanpi': lambda x: x.atan() / arb.pi(),
    'atan2': lambda y, x: arb.atan2(y, x), 'atan2pi': lambda y, x: arb.atan2(y, x) / arb.pi(),
    'cbrt': lambda x: x.root(3) if x > 0 else -(-x).root(3), 'rsqrt': lambda x: x.rsqrt(),
    'sin': lambda x: x.sin(), 'cos': lambda x: x.cos(), 'tan': lambda x: x.tan(),
    'sinpi': lambda x: x.sin_pi(), 'cospi': lambda x: x.cos_pi(), 'tanpi': lambda x: x.tan_pi(),
    'sinh': lambda x: x.sinh(), 'cosh': lambda x: x.cosh(), 'tanh': lambda x: x.tanh(),
    'exp': lambda x: x.exp(), 'exp2': lambda x: (x * ln(2)).exp(), 'exp10': lambda x: (x * ln(10)).exp(),
    'expm1': lambda x: x.expm1(), 'exp2m1': lambda x: (x * ln(2)).expm1(), 'exp10m1': lambda x: (x * ln(10)).expm1(),
    'log': lambda x: x.log(), 'log2': lambda x: x.log() / ln(2), 'log10': lambda x: x.log() / ln(10),
    'log1p': lambda x: x.log1p(), 'log2p1': lambda x: x.log1p() / ln(2), 'log10p1': lambda x: x.log1p() / ln(10),
    'erf': lambda x: x.erf(), 'erfc': lambda x: x.erfc(), 'tgamma': lambda x: x.gamma(), 'rgamma': lambda x: x.rgamma(),
    'lgamma': lambda x: x.lgamma() if x > 0 else abs(x.gamma()).log(),
    'hypot': lambda x, y: (x * x + y * y).sqrt(), 'pow': xpow, 'pown': xpow,
    'beta': lambda x, y: (x.lgamma() + y.lgamma() - (x + y).lgamma()).exp(),
    'comp_ellint_1': ellk, 'comp_ellint_2': lambda k: acb(k * k).elliptic_e().real,
    'dawson': lambda x: (-x * x).exp() * x.erfi() * arb.pi().sqrt() / 2, 'dilog': lambda x: acb(x).polylog(2).real,
    'erfcx': lambda x: (x * x).exp() * x.erfc(), 'expint': lambda x: x.ei(),
    'expint_e1': lambda x: -(-x).ei(), 'exprel': lambda x: x.expm1() / x,
    'i0': lambda x: x.bessel_i(0), 'i1': lambda x: x.bessel_i(1),
    'lambertw0': lambda x: x.lambertw(), 'lambertwm1': lambda x: x.lambertw(-1),
    'log1pexp': lambda x: x.exp().log1p(), 'log1pmx': lambda x: x.log1p() - x,
    'logcosh': lambda x: (2 * (x / 2).sinh() ** 2).log1p(),
    'ndtr': lambda x: (-x / arb(2).sqrt()).erfc() / 2 if x > -1000 else arb(2) ** -10000, 'ndtri': ndtri,
    'npdf': lambda x: (-x * x / 2).exp() / (2 * arb.pi()).sqrt(),
    'sind': lambda x: deg('sin_pi', x), 'cosd': lambda x: deg('cos_pi', x), 'tand': lambda x: deg('sin_pi', x) / deg('cos_pi', x),
    'cot': lambda x: x.cot(), 'cosm1': lambda x: -2 * (x / 2).sin() ** 2,
    'expx2': lambda x: (x * x).exp(), 'expmx2': lambda x: (-x * x).exp(),
    'fresnel_s': lambda x: fresnel(x, True), 'fresnel_c': lambda x: fresnel(x, False),
    'csc': lambda x: x.csc(), 'sec': lambda x: x.sec(), 'sinc': lambda x: x.sinc(),
    'erfinv': lambda x: x.erfinv(), 'erfcinv': lambda x: x.erfcinv(),
    'logistic': lambda x: 1 / (1 + (-x).exp()) if x > 0 else x.exp() / (1 + x.exp()),
    'logit': lambda x: x.log() - (-x).log1p(), 'sqrt1pm1': lambda x: x / (1 + (1 + x).sqrt()),
    'shi': lambda x: x.shi(), 'sincpi': lambda x: x.sinc_pi(), 'trigamma': tri,
}
REAL.update({
    'lbeta': lambda x, y: x.lgamma() + y.lgamma() - (x + y).lgamma(), 'cathetus': lambda x, y: ((x - y) * (x + y)).sqrt(),
    'hypot3': lambda x, y, z: (x * x + y * y + z * z).sqrt(), 'powm1': powm1,
    'gamma_p': lambda a, x: gammainc(a, x, False), 'gamma_q': lambda a, x: gammainc(a, x, True), 'betainc_reg': betainc,
    'digamma': lambda x: x.digamma(), 'riemann_zeta': rzeta, 'zeta': zeta,
    'ellint_1': lambda k, f: acb.elliptic_f(f, k * k).real, 'ellint_2': lambda k, f: acb.elliptic_e_inc(f, k * k).real,
    'ellint_3': lambda k, n, f: acb.elliptic_pi_inc(n, f, k * k).real, 'comp_ellint_3': lambda k, n: acb.elliptic_pi(n, k * k).real,
    'chi': lambda x: x.chi(), 'ci': lambda x: x.ci(), 'si': lambda x: x.si(),
    'cotpi': lambda x: x.cot_pi(), 'rcbrt': lambda x: 1 / REAL['cbrt'](x), 'rerf': lambda x: 1 / x.erf(), 'sinmx': lambda x: x.sin() - x,
    'j0': lambda x: x.bessel_j(0), 'j1': lambda x: x.bessel_j(1), 'y0': lambda x: x.bessel_y(0), 'y1': lambda x: x.bessel_y(1),
    'jincpi': lambda x: 2 * (arb.pi() * x).bessel_j(1) / (arb.pi() * x),
    'i2': lambda x: x.bessel_i(2), 'i0e': lambda x: abs(x).bessel_i(0, scaled=True),
    'i1e': lambda x: abs(x).bessel_i(1, scaled=True) * (1 if x > 0 else -1),
    'k0': lambda x: x.bessel_k(0), 'k1': lambda x: x.bessel_k(1), 'k2': lambda x: x.bessel_k(2),
    'k0e': lambda x: x.bessel_k(0, scaled=True), 'k1e': lambda x: x.bessel_k(1, scaled=True),
    'sincos': lambda x: x.sin_cos(), 'sincospi': lambda x: x.sin_cos_pi(),
})
def cpow(z, w): return (w * z.log()).exp()
COMPLEX = {'c' + f: (lambda f: lambda z: getattr(z, f)())(f) for f in
           'exp log sqrt sin cos tan sinh cosh tanh asin acos atan asinh acosh atanh'.split()}
COMPLEX.update({'clog10': lambda z: z.log() / ln(10), 'cpow': cpow, 'ctgamma': lambda z: z.gamma()})

# Arguments (the first) beyond which the value is a representable number less (-1) or more (1) a term too small to resolve.
SAT = {f: (lambda x: abs(x) > 10, -1) for f in ('tanh', 'erf', 'erfc')}
SAT.update({f: (lambda x: x < -100, -1) for f in ('expm1', 'exp2m1', 'exp10m1')})
SAT.update(ndtr=(lambda x: x > 14, -1), log1pexp=(lambda x: x > 100, 1), logistic=(lambda x: x > 100, -1),
    rerf=(lambda x: abs(x) > 10, 1), riemann_zeta=(lambda x: x > 100, 1), j0=(lambda x: abs(x) < 1e-5, -1),
    jincpi=(lambda x: abs(x) < 1e-5, -1), i0=(lambda x: abs(x) < 1e-5, 1), i0e=(lambda x: abs(x) < 1e-20, -1),
    gamma_p=(lambda a: True, -1), gamma_q=(lambda a: True, -1), betainc_reg=(lambda a: True, -1),
    powm1=lambda x, y: 1 if x < 0 and y % 2 else -1)    # x^y next to 0; a function of all arguments

def scaled(v, prec_bits, emin, last, side):
    """v / 2^q = hi + frac, q the exponent of the ulp of v: (q, hi, frac), or None if the precision does not
    tell. A value that stays next to a representable number, or to the middle of two, at the `last` precision
    is taken to be equal to it, unless its `side` is known."""
    if v.is_zero(): return emin, 0, 0.0
    if not v.is_finite() or v.rel_accuracy_bits() < 100: return None
    m, e = v.mid().man_exp(); m, e = int(m), int(e)
    q = max(abs(m).bit_length() + e - prec_bits, emin)
    s = q - e
    if abs(m).bit_length() + e < emin - 100: return (q, 0, TINY) if m > 0 else (q, -1, 1.0)
    if s < 2: m <<= 2 - s; e -= 2 - s; s = 2
    if v.is_exact(): rad = 0
    else:
        a, b = v.rad().man_exp(); a, b = int(a), int(b)
        rad = a << (b - e) if b >= e else (a >> (e - b)) + 1
    hi = m >> s; r = m - (hi << s); full = 1 << s; half = full >> 1
    if rad:
        near = min(r, full - r) <= rad
        if near and side:
            if r > half: hi += 1
            if side < 0 and abs(hi) == 1 << (prec_bits - 1) and q > emin: q -= 1; hi *= 2    # the binade below
            return (q, hi - 1, 1.0) if (side < 0) == (m > 0) else (q, hi, TINY)
        if (near or abs(r - half) <= rad) and not last: return None
        if near: return q, hi + (r > half), 0.0
        if abs(r - half) <= rad: return q, hi, 0.5
    if r == 0: return q, hi, 0.0
    fr = r / full
    if r != half and fr == 0.5: fr = 0.5 + 2.0 ** -53 if r > half else 0.5 - 2.0 ** -54
    return q, hi, fr or TINY
TINY = 5e-324

def exact(f, args, cplx, prec_bits, emin, sat, last):
    """The value of f at args (doubles) as `scaled` gives it, one for each part."""
    side = sat(*args) if callable(sat) else sat[1] if sat and sat[0](args[0]) else 0
    for p in (160, 480, 1440, 2880, 5760, 11520):
        ctx.prec = p
        a = [arb(x) for x in args]
        if cplx == 1: a = [acb(a[i], a[i + 1]) for i in range(0, len(a), 2)]
        try: v = f(*a)
        except (ValueError, ZeroDivisionError): continue
        out = [scaled(u, prec_bits, emin, p >= last, side) for u in ((v.real, v.imag) if cplx == 1 else v if cplx else (v,))]
        if None not in out: return out
    return None

CHUNKS = 16
def run(exe, func, bits, nparts, ints, cplx, dom, chunk):
    """The rows of one function on one of the CHUNKS parts of the inputs, with the error and its input as (error, input)."""
    n = N // CHUNKS
    names = [l.split('\t') for l in subprocess.run([exe, func, str(dom), 'l'], capture_output=True, text=True, check=True).stdout.splitlines()]
    if not names: return []
    raw = subprocess.run([exe, func, str(dom), f'{chunk}/{CHUNKS}'], capture_output=True, check=True).stdout
    T = np.float32 if bits == 32 else np.float64; w = bits // 8; off = 0
    def take(t, size):
        nonlocal off
        off += n * size
        return np.frombuffer(raw, t, n, off - n * size)
    xs = [take(T, w) for _ in range(nparts)]
    if ints: xs.append(take(np.int64, 8))
    p, emin, emax = (24, -149, 128) if bits == 32 else (53, -1074, 1024)
    base = func[:-1] if bits == 32 and (func[:-1] in REAL or func[:-1] in COMPLEX) else func
    f = (COMPLEX if cplx == 1 else REAL)[base]
    parts = 2 if cplx else 1
    sat = SAT.get(base); last = 5760 if base == 'hypot' else 1440 if bits == 32 else 2880
    cols = [x.tolist() for x in xs]
    Q = np.zeros((parts, n), np.int64); H = np.zeros((parts, n)); F = np.zeros((parts, n)); ok = np.ones(n, bool); big = np.zeros((parts, n), np.int8)
    for i, a in enumerate(zip(*cols)):
        r = exact(f, a, cplx, p, emin, sat, last)
        if r is None: ok[i] = False; continue
        for k, (q, hi, fr) in enumerate(r):
            if q > emax - p: big[k, i] = 1 if hi >= 0 else -1; q = 0; hi = 0; fr = 0.
            Q[k, i] = q; H[k, i] = hi; F[k, i] = fr
    rows = []
    for lib, name, modes in names:
        for m, mode in enumerate(MODES[:int(modes)]):
            for k in range(parts):
                y = take(T, w).astype(np.float64)
                with np.errstate(all='ignore'):
                    top = np.nextafter(T(np.inf), T(0)).astype(np.float64)
                    # an infinity counts as 2^emax: the exact value can be next to it
                    inf = np.isinf(y); fin = ok & (big[k] == 0)
                    y1 = np.where(inf, np.copysign(1., y), y)
                    u = np.ldexp(y1, np.where(inf, emax - Q[k], -Q[k]))
                    err = np.abs((u - H[k]) - F[k])
                    exp = np.where(F[k] == 0, H[k], [H[k] + (F[k] > .5) + ((F[k] == .5) & (H[k] % 2 == 1)),
                          H[k], H[k] + 1, np.where(H[k] < 0, H[k] + 1, H[k])][m])
                near = np.ldexp(np.abs(H[k]), Q[k] - emax) > .5    # the last binade
                wrong = fin & (np.isnan(y) | (inf & ~(near & (np.sign(y) == np.sign(H[k])))))
                o = ok & (big[k] != 0)
                right = np.where(big[k] > 0, top if mode in ('RD', 'RZ') else np.inf, -top if mode in ('RU', 'RZ') else -np.inf)
                wrong |= o & ~((np.abs(y) >= top) & (np.sign(y) == big[k]))
                good = fin & ~wrong
                mis = int(wrong.sum() + (good & (u != exp)).sum() + (o & ~wrong & (y != right)).sum())
                e = np.where(good, err, -1.); i = int(e.argmax()); mx = float(e[i])
                rows.append(((lib, func, name, DOMAINS[dom], mode, ((), ('re', 'im'), ('sin', 'cos'))[cplx][k] if cplx else '-'),
                             int(ok.sum()), mx, mis, int(wrong.sum()), [c[i] for c in cols]))
    return rows


def merge(chunks):
    """The rows of accuracy.tsv, without the machine, of the results of `run` on all parts of the inputs."""
    out = []
    for rs in zip(*chunks):
        _, _, mx, _, _, at = max(rs, key=lambda r: r[2])
        n, mis, wrong = (sum(r[k] for r in rs) for k in (1, 3, 4))
        out.append([*rs[0][0], str(n), '-' if mx < 0 else f'{mx:.3f}' if mx < 1000 else f'{mx:.3g}', str(mis), str(wrong),
                    '-' if mx < 0 else ' '.join(str(c) if isinstance(c, int) else c.hex() for c in at)])
    return out

COLUMNS = 'arch library function name domain mode part inputs max_ulp misrounded wrong at'.split()
PREFIX = {'core-math': 'cr_', 'llvm-libc': 'llvm_', 'musl': 'musl_', 'cephes': 'cephes_', 'metallic': 'metallic_',
          'pxfm': 'pxfm_'}    # not in libm.tsv's names either

def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument('exe'); ap.add_argument('function', nargs='*'); ap.add_argument('-j', type=int)
    ap.add_argument('--arch', default='apple-m4')
    ap.add_argument('-o', default=os.path.abspath(os.path.join(__file__, '../../..')) + '/docs/timings/accuracy.tsv')
    o = ap.parse_args()
    fs = [l.split('\t') for l in subprocess.run([o.exe], capture_output=True, text=True, check=True).stdout.splitlines()]
    rows = []; n = 0; failed = False
    with ProcessPoolExecutor(o.j) as ex:
        todo = {ex.submit(run, o.exe, f, *map(int, r), d, c): (f, d, c) for f, *r in fs if not o.function or f in o.function
                for d in (0, 1) for c in range(CHUNKS)}
        parts = {(f, d): {} for f, d, _ in todo.values()}
        for t in as_completed(todo):
            n += 1; *k, c = todo[t]; k = tuple(k)
            try: parts[k][c] = t.result()
            except Exception as e: failed = True; print(f'FAILED {k}: {type(e).__name__}: {e}', flush=True); continue
            print(f'{n}/{len(todo)} {k[0]} {DOMAINS[k[1]]} ({len(parts[k])}/{CHUNKS})', flush=True)
            if len(parts[k]) == CHUNKS:
                rows += [[o.arch, r[0], r[1], r[2].removeprefix(PREFIX.get(r[0], '')), *r[3:]] for r in merge([parts[k][c] for c in range(CHUNKS)])]
    new = {tuple(r[:3]) for r in rows}
    if os.path.exists(o.o):
        with open(o.o) as g: rows += [r for r in (l.rstrip('\n').split('\t') for l in g.readlines()[1:]) if tuple(r[:3]) not in new]
    rows.sort(key=lambda r: (r[0], r[2], r[1], DOMAINS.index(r[4]), MODES.index(r[5]), r[6] in ('im', 'cos')))
    with open(o.o, 'w') as g:
        for r in [COLUMNS] + rows: g.write('\t'.join(r) + '\n')
    sys.exit(failed)

if __name__ == '__main__': main()
