"""The kernel's arithmetic of `Mathri.LaneGeo.checkH` (Mathri/F32/LaneHyp.lean), in Python, for the
certificate generators of two geometric sequences (tools/gen/hyp/gen_sinhf_cert.py): they run every check
here first and write only what the kernel will accept."""
from lanescale import L, N, P, cl, fl, geo, grid, lanes_nz, sep_consts


class Rows:
    """Packed rows of `N` lanes of `W` bits."""

    def __init__(self, W):
        self.W = W
        self.on = ((1 << (W * N)) - 1) // ((1 << W) - 1)

    def ones(self, n):
        return ((1 << (self.W * n)) - 1) // ((1 << self.W) - 1)

    def mask(self, b):
        return self.on * ((1 << b) - 1)

    def base(self, cs, ds):
        """`geoRows`: the base rows of `cs` (rounded down) and `ds` (rounded up)."""
        W = self.W
        lo = hi = 1 << P
        n = 1
        for c, d in zip(cs, ds):
            m = self.ones(n) * ((1 << (W - P)) - 1)
            lo = lo + ((((lo * c) >> P) & m) << (W * n))
            hi = hi + ((((hi * d + self.ones(n) * ((1 << P) - 1)) >> P) & m) << (W * n))
            n *= 2
        return lo, hi

    def rfl(self, row, c, p=P):
        return ((row * c) >> p) & self.mask(self.W - p)

    def rcl(self, row, c, p=P):
        return ((row * c + self.on * ((1 << p) - 1)) >> p) & self.mask(self.W - p)

    def small(self, row, b):
        return ((row >> b) & self.mask(self.W - b)) == 0

    def all_ge(self, row, b):
        x = (row + self.on * ((1 << (b + 3)) - (1 << b))) >> (b + 3)
        return (x & self.mask(self.W - (b + 3))) == self.on

    def flags(self, s, lo, hi, mg, pt=False):
        c1, c2 = sep_consts(pt, s)
        a = ((lo + self.on * c1 - mg) >> s) & self.mask(self.W - s)
        b = ((hi + mg + self.on * c2) >> s) & self.mask(self.W - s)
        return a ^ b

    def lanes(self, x):
        return lanes_nz(x) if self.W == 197 else _lanes_nz(x, self.W)


def _lanes_nz(x, W):
    out = []
    while x:
        lb = (x & -x).bit_length() - 1
        out.append(lb // W)
        x &= ~(((1 << W) - 1) << (W * (lb // W)))
    return out


def dhi(sg, st):
    return st[1] + st[3] if sg else st[1] - st[2]


def step(st, sg, R, S):
    """`stepH`."""
    n = (fl(st[0], R[0]), cl(st[1], R[1]), fl(st[2], S[0]), cl(st[3], S[1]), st[4])
    if dhi(sg, n) >= 1 << (P + 1):
        return (n[0] // 2, (n[1] + 1) // 2, n[2] // 2, (n[3] + 1) // 2, n[4] + 1)
    return n


def simulate(d, W, Q, K, M, sg, pt=False):
    """Run `checkH` over every block of a region; return the flagged lanes (block, lane)."""
    rw = Rows(W)
    cL, cH = rw.base([c[0] for c in d["cs"]], [c[1] for c in d["cs"]])
    dL, dH = rw.base([c[0] for c in d["ds"]], [c[1] for c in d["ds"]])
    st = d["st0"]
    bad = []
    for b in range(d["nb"]):
        aLo, aHi, bLo, bHi, E = st
        assert max(aLo, aHi, bLo, bHi) < 1 << Q, ("scalars", b)
        if sg:
            lo = rw.rfl(cL, aLo) + rw.rfl(dL, bLo)
            hi = rw.rcl(cH, aHi) + rw.rcl(dH, bHi)
        else:
            assert bHi <= aLo and bLo <= aHi, ("order", b)
            lo = rw.rfl(cL, aLo) - rw.rcl(dH, bHi)
            hi = rw.rcl(cH, aHi) - rw.rfl(dL, bLo)
        mg = rw.rcl(hi, K, M)
        assert rw.small(lo, P + 2) and rw.small(hi, P + 2), ("lanes", b)
        assert rw.all_ge(lo, P - 1), ("low lanes", b)
        dds = [1] + ([] if rw.all_ge(lo, P) else [0]) + ([] if rw.small(hi, P + 1) else [2])
        for dd in dds:
            s = grid(E, dd)
            assert rw.small(mg, s - 1), ("margin", b)
            bad += [(b, l) for l in rw.lanes(rw.flags(s, lo, hi, mg, pt))]
        st = step(st, sg, d["R"], d["S"])
    return sorted(set(bad))


def lane(d, J, sg):
    """The scalars of lane J: (lo, hi, E), as `lnLo`, `lnHi` and `chainH` compute them."""
    st = d["st0"]
    for _ in range(J >> L):
        st = step(st, sg, d["R"], d["S"])
    j = J & (N - 1)
    c_lo = geo(fl, 1 << P, [c[0] for c in d["cs"]], j)
    c_hi = geo(cl, 1 << P, [c[1] for c in d["cs"]], j)
    d_lo = geo(fl, 1 << P, [c[0] for c in d["ds"]], j)
    d_hi = geo(cl, 1 << P, [c[1] for c in d["ds"]], j)
    if sg:
        return fl(c_lo, st[0]) + fl(d_lo, st[2]), cl(c_hi, st[1]) + cl(d_hi, st[3]), st[4]
    return max(fl(c_lo, st[0]) - cl(d_hi, st[3]), 0), max(cl(c_hi, st[1]) - fl(d_lo, st[2]), 0), st[4]


def sep(pt, s, lo, hi, mg):
    """`SepG`."""
    if pt:
        return mg < 1 << (s - 1) and (lo + (1 << s) - 1 - mg) >> s == (hi + mg + (1 << s)) >> s
    return mg < 1 << (s - 1) and (lo + (1 << (s - 1)) - 1 - mg) >> s == (hi + mg + (1 << (s - 1))) >> s


def lane_ok(d, J, sg, K, M, pt=False):
    """`laneH`: lane J checked alone with the margin `⌈hi·K / 2^M⌉`."""
    lo, hi, E = lane(d, J, sg)
    mg = cl(hi, K, M)
    return (lo >= 1 << (P - 1) and hi < 1 << (P + 2) and (lo >= 1 << (P + 1) or sep(pt, grid(E, 1), lo, hi, mg))
            and (lo >= 1 << P or sep(pt, grid(E, 0), lo, hi, mg))
            and (hi < 1 << (P + 1) or sep(pt, grid(E, 2), lo, hi, mg)))
