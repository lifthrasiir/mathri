"""The numbers of the kernel `LK` of the binary32 logarithms (docs/logf.md): for a base `b` with
`lam = 1/log b` and any normal binary64 `v > 0` of word `iv`,

    E = iv >> 52,  j = (iv >> 44) & 255,  z = the mantissa of v in [1, 2)
    w = fma(z, P[j], -lam),  r = fma(E, lam·ln 2, L[j]) + fma(w·w, q0 + w·q1, w)

`R[j]` is a short reciprocal of the centre of the cell `[1 + j/256, 1 + (j+1)/256]`, `P[j]` is
`lam·R[j]` and `L[j]` is `-lam·log R[j] - 1023·lam·ln 2 - EPS`, so that `r <= log_b v <= r + 2·EPS`.

Used by `tools/gen/log/gen_log32_lk.py` (the Lean tables) and `tests/proto/gen_log32.py` (the C prototypes).
"""
import mpmath as mp

mp.mp.prec = 300
RBITS = 28              # R[j] is a multiple of 2^-RBITS
W = mp.mpf(1) / 509     # |z·R[j] - 1| <= W
EPS = mp.mpf(2) ** -39  # the bias; the bracket is 2·EPS wide
# `h`: half a natural logarithm, for atanhf
BASES = {'e': mp.mpf(1), '2': 1 / mp.log(2), '10': 1 / mp.log(10), 'h': mp.mpf(1) / 2}


def rn(x, bits=53):
    """x rounded to `bits` significant bits, nearest-even."""
    x = mp.mpf(x)
    if x == 0:
        return x
    m, e = mp.frexp(x)
    return mp.ldexp(mp.nint(mp.ldexp(m, bits)), int(e) - bits)


def recips():
    out = []
    for j in range(256):
        lo, hi = 1 + mp.mpf(j) / 256, 1 + mp.mpf(j + 1) / 256
        r = mp.nint(2 / (lo + hi) * 2 ** RBITS) / 2 ** RBITS
        assert max(abs(lo * r - 1), abs(hi * r - 1)) <= W
        out.append(r)
    return out


def kernel(base):
    lam = BASES[base]
    R = recips()
    P = [rn(lam * r) for r in R]
    L = [rn(-lam * mp.log(r) - 1023 * lam * mp.log(2) - EPS) for r in R]
    # (sqrt 2 - 1)·W^2/2 and 0.8685·W^2/5: `cA`, `cB` of Mathri/Log/F32/CR/LK/Real.lean
    c2 = -mp.mpf(1) / 2 - mp.mpf(799) / 10 ** 9
    c3 = mp.mpf(1) / 3 + mp.mpf(670) / 10 ** 9
    return dict(lam=rn(lam), K=rn(lam * mp.log(2)), R=R, P=P, L=L, q0=rn(c2 / lam), q1=rn(c3 / lam ** 2))


def hexf(x):
    return float(x).hex()
