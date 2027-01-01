"""The kernel's arithmetic of `Mathri.LaneGeo.checkR` (Mathri/F32/LaneRot.lean) and of
`Mathri.F32.trigOK` (Mathri/F32/TrigEnc.lean), in Python, for the certificate generators of rotations
(tools/gen/atrig/gen_asinf_cert.py): they run every check here first and write only what the kernel will
accept.

A lane is `alpha·C[j] + beta·S[j]`, `C[j] = 2^P·cos(j·d)`, `S[j] = 2^P·sin(j·d)`, and a block step
rotates `(alpha, beta)` by `D = 2^L·d`: `alpha' = alpha·c + beta·s`, `beta' = beta·c - alpha·s`."""
from math import factorial

from lanehyp import Rows
from lanescale import L, N, P, cl, fl, grid
from lanehyp import sep


def trig_terms(K, n):
    """`Mathri.F32.trigSums`: the parts of the Taylor sums of `e^(i·n·2^-48)` to `K` terms, times
    `K!·2^(48K)`, by `m % 4`, and the remainder bound."""
    parts = [0, 0, 0, 0]
    fK = factorial(K)
    for m in range(K):
        parts[m % 4] += n ** m * (1 << (48 * (K - m))) * (fK // factorial(m))
    return parts, 2 * n ** K, fK << (48 * K)


TK = 48


def trig_enc(n, kp=0, kn=0, p=P):
    """Enclosures of `2^p·cos(n·2^-48)·2^kn/2^kp` and of `sin`, as `trigOK` checks them."""
    (c0, c1, c2, c3), R, D = trig_terms(TK, n)
    num = 1 << (p + kn)
    den = D << kp
    clo = max((num * (c0 - c2 - R)) // den, 0)
    chi = -((-num * (c0 - c2 + R)) // den)
    slo = max((num * (c1 - c3 - R)) // den, 0)
    shi = -((-num * (c1 - c3 + R)) // den)
    return clo, chi, slo, shi


def trig_ok(n, kp, kn, clo, chi, slo, shi, p=P):
    (c0, c1, c2, c3), R, D = trig_terms(TK, n)
    num = 1 << (p + kn)
    den = D << kp
    return (n * 2 <= (TK + 1) << 48 and clo * den + num * (c2 + R) <= num * c0 and num * (c0 + R) <= chi * den + num * c2
            and slo * den + num * (c3 + R) <= num * c1 and num * (c1 + R) <= shi * den + num * c3)


def rot(x, c):
    """`rotStep`: the enclosures `(Clo, Chi, Slo, Shi)` rotated by `c = (clo, chi, slo, shi)`."""
    Clo, Chi, Slo, Shi = x
    return (fl(Clo, c[0]) - cl(Shi, c[3]), cl(Chi, c[1]) - fl(Slo, c[2]),
            fl(Slo, c[0]) + fl(Clo, c[2]), cl(Shi, c[1]) + cl(Chi, c[3]))


def rgeo(cs, j):
    x = (1 << P, 1 << P, 0, 0)
    for c in cs:
        if j % 2 == 1:
            x = rot(x, c)
        j //= 2
    return x


def _row_ge(rw, n, a, b, G):
    """`rowGe`: every lane of `a` is at least that of `b`, both below `2^G`."""
    x = a + rw.ones(n) * (1 << G) - b
    on = rw.ones(n)
    y = (x + on * ((1 << (G + 3)) - (1 << G))) >> (G + 3)
    return (y & (on * ((1 << (rw.W - (G + 3))) - 1))) == on


def rows(rw, cs):
    """`rotRows`: the four base rows."""
    W = rw.W
    Clo = Chi = 1 << P
    Slo = Shi = 0
    n = 1
    for c in cs:
        m = rw.ones(n) * ((1 << (W - P)) - 1)
        on = rw.ones(n) * ((1 << P) - 1)
        f = lambda r, k: ((r * k) >> P) & m
        g = lambda r, k: ((r * k + on) >> P) & m
        a, b = f(Clo, c[0]), g(Shi, c[3])
        a2, b2 = g(Chi, c[1]), f(Slo, c[2])
        assert all(x < 1 << (P + 2) for x in c), "constant"
        for r in (Clo, Chi, Slo, Shi):
            assert ((r >> (P + 2)) & (rw.ones(n) * ((1 << (W - P - 2)) - 1))) == 0, "row"
        assert _row_ge(rw, n, a, b, P + 5) and _row_ge(rw, n, a2, b2, P + 5), "borrow"
        nC = a - b
        nCh = a2 - b2
        nS = f(Slo, c[0]) + f(Clo, c[2])
        nSh = g(Shi, c[1]) + g(Chi, c[3])
        Clo, Chi = Clo + (nC << (W * n)), Chi + (nCh << (W * n))
        Slo, Shi = Slo + (nS << (W * n)), Shi + (nSh << (W * n))
        n *= 2
    for r in (Clo, Chi, Slo, Shi):
        assert ((r >> (P + 2)) & (rw.ones(n) * ((1 << (W - P - 2)) - 1))) == 0, "row"
    return Clo, Chi, Slo, Shi


def step(st, c):
    """`stepR`."""
    aLo, aHi, bLo, bHi, E = st
    n = (fl(aLo, c[0]) + fl(bLo, c[2]), cl(aHi, c[1]) + cl(bHi, c[3]),
         max(fl(bLo, c[0]) - cl(aHi, c[3]), 0), max(cl(bHi, c[1]) - fl(aLo, c[2]), 0), E)
    if n[1] >= 1 << (P + 1):
        return (n[0] // 2, (n[1] + 1) // 2, n[2] // 2, (n[3] + 1) // 2, E + 1)
    return n


def simulate(d, W, Q, K, M, pt=True):
    """Run `checkR` over every block of a region; return the flagged lanes (block, lane)."""
    rw = Rows(W)
    cL, cH, sL, sH = rows(rw, d["cs"])
    st = d["st0"]
    bad = []
    for b in range(d["nb"]):
        aLo, aHi, bLo, bHi, E = st
        assert max(aLo, aHi, bLo, bHi) < 1 << Q, ("scalars", b, [x.bit_length() for x in st[:4]])
        lo = rw.rfl(cL, aLo) + rw.rfl(sL, bLo)
        hi = rw.rcl(cH, aHi) + rw.rcl(sH, bHi)
        mg = rw.rcl(hi, K, M)
        assert rw.small(lo, P + 2) and rw.small(hi, P + 2), ("lanes", b)
        assert rw.all_ge(lo, P - 1), ("low lanes", b)
        dds = [1] + ([] if rw.all_ge(lo, P) else [0]) + ([] if rw.small(hi, P + 1) else [2])
        for dd in dds:
            s = grid(E, dd)
            assert rw.small(mg, s - 1), ("margin", b)
            bad += [(b, l) for l in rw.lanes(rw.flags(s, lo, hi, mg, pt))]
        st = step(st, d["R"])
    return sorted(set(bad))


def lane(d, J):
    st = d["st0"]
    for _ in range(J >> L):
        st = step(st, d["R"])
    Clo, Chi, Slo, Shi = rgeo(d["cs"], J & (N - 1))
    return fl(Clo, st[0]) + fl(Slo, st[2]), cl(Chi, st[1]) + cl(Shi, st[3]), st[4]


def lane_ok(d, J, K, M, pt=True):
    lo, hi, E = lane(d, J)
    mg = cl(hi, K, M)
    return (lo >= 1 << (P - 1) and hi < 1 << (P + 2) and (lo >= 1 << (P + 1) or sep(pt, grid(E, 1), lo, hi, mg))
            and (lo >= 1 << P or sep(pt, grid(E, 0), lo, hi, mg))
            and (hi < 1 << (P + 1) or sep(pt, grid(E, 2), lo, hi, mg)))
