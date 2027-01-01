"""The kernel's arithmetic of `Mathri.LaneGeo` and `Mathri.LaneGeo.LaneScale`, in Python, for the
certificate generators (tools/gen/exp/gen_expf_cert.py, tools/gen/log/gen_logf_cert.py): they run every check here
first and write only what the kernel will accept."""
from decimal import Decimal, getcontext

getcontext().prec = 200
P, W = 96, 197         # fraction bits (lanes below 2^(P+2)), lane width
L = 16                 # 2^L lanes per row
N = 1 << L
LN2 = Decimal(2).ln()


def fl(a, c):
    return (a * c) >> P


def cl(a, c, p=P):
    return (a * c + (1 << p) - 1) >> p


def ones(n):
    return ((1 << (W * n)) - 1) // ((1 << W) - 1)


ON = ones(N)


def mask(b):
    return ON * ((1 << b) - 1)


def geo(op, x, cs, j):
    for c in cs:
        if j % 2 == 1:
            x = op(x, c)
        j //= 2
    return x


def rows(cs, ds):
    lo = hi = 1 << P
    n = 1
    for c, d in zip(cs, ds):
        lo = lo + ((((lo * c) >> P) & ones(n) * ((1 << (W - P)) - 1)) << (W * n))
        hi = hi + ((((hi * d + ones(n) * ((1 << P) - 1)) >> P) & ones(n) * ((1 << (W - P)) - 1)) << (W * n))
        n *= 2
    return lo, hi


def small(row, b):
    return ((row >> b) & mask(W - b)) == 0


def grid(E, dd):
    """`Mathri.LaneGeo.gridS`."""
    return P - 24 + max(dd, 25 - E)


def sep_consts(pt, s):
    """`sepC₁`, `sepC₂`: the midpoints (`pt = False`) or the points of the grid `2^s`."""
    return ((1 << s) - 1, 1 << s) if pt else ((1 << (s - 1)) - 1, 1 << (s - 1))


def flags(s, lo, hi, mg, pt=False):
    c1, c2 = sep_consts(pt, s)
    a = ((lo + ON * c1 - mg) >> s) & mask(W - s)
    b = ((hi + mg + ON * c2) >> s) & mask(W - s)
    return a ^ b


def lanes_nz(x):
    out = []
    while x:
        lb = (x & -x).bit_length() - 1
        out.append(lb // W)
        x &= ~(((1 << W) - 1) << (W * (lb // W)))
    return out


def step(st, rLo, rHi):
    lo, hi, E = fl(st[0], rLo), cl(st[1], rHi), st[2]
    if hi >= 1 << (P + 1):
        return lo // 2, (hi + 1) // 2, E + 1
    return lo, hi, E


def enc(q, sh=0):
    """Outward bounds of 2^P e^q 2^sh."""
    v = q.exp() * Decimal(2) ** (P + sh)
    f = int(v.to_integral_value(rounding="ROUND_FLOOR"))
    return max(f - 1, 0), f + 2


def constants(h, q0):
    """The bounds on rho^(2^i) and rho^(2^L), rho = e^h, and on A = e^q0 / 2^t in [1, 2), with
    E0 = t + 150."""
    import math
    cs = [enc(h * (1 << i)) for i in range(L)]
    R = enc(h * N)
    t = math.floor(float(q0 / LN2))
    for t in (t - 1, t, t + 1):
        A = enc(q0, -t)
        if A[0] >= 1 << P and A[1] < 1 << (P + 1):
            break
    else:
        # e^q0 next to a power of two (exactly one, for 2^n): its bounds straddle it, which the
        # scalars allow, from 2^(P-1) up
        t = math.floor(float(q0 / LN2) + 0.5)
        A = enc(q0, -t)
        if not (A[0] >= 1 << (P - 1) and A[1] < 1 << (P + 1)):
            raise ValueError(q0)
    E0 = t + 150
    assert E0 >= 0
    return cs, R, A, E0


def simulate(d, K, M, pt=False):
    """Run `checkS` over every block of a region; return the flagged lanes (block, lane)."""
    cLo, cHi = [c[0] for c in d["cs"]], [c[1] for c in d["cs"]]
    bl, bh = rows(cLo, cHi)
    st = (d["A"][0], d["A"][1], d["E0"])
    rLo, rHi = d["R"]
    bad = []
    for b in range(d["nb"]):
        aLo, aHi, E = st
        assert aLo < 1 << (P + 2) and aHi < 1 << (P + 2) and aLo >= 1 << (P - 1)
        lo = ((bl * aLo) >> P) & mask(W - P)
        hi = ((bh * aHi + ON * ((1 << P) - 1)) >> P) & mask(W - P)
        mg = ((hi * K + ON * ((1 << M) - 1)) >> M) & mask(W - M)
        assert small(lo, P + 2) and small(hi, P + 2)
        dds = [1] + ([0] if aLo < 1 << P else []) + ([] if small(hi, P + 1) else [2])
        for dd in dds:
            s = grid(E, dd)
            assert small(mg, s - 1)
            bad += [(b, l) for l in lanes_nz(flags(s, lo, hi, mg, pt))]
        st = step(st, rLo, rHi)
    return sorted(set(bad))


def lane(d, J):
    """The scalars of lane J: (lo, hi, E), as `laneLo`, `laneHi` and `chainS` compute them."""
    cLo, cHi = [c[0] for c in d["cs"]], [c[1] for c in d["cs"]]
    st = (d["A"][0], d["A"][1], d["E0"])
    for _ in range(J >> L):
        st = step(st, *d["R"])
    j = J & (N - 1)
    return fl(geo(fl, 1 << P, cLo, j), st[0]), cl(geo(cl, 1 << P, cHi, j), st[1]), st[2]


def lst(xs):
    return "[" + ", ".join(str(x) for x in xs) + "]"


def ename(e):
    return f"M{-e}" if e < 0 else str(e)
