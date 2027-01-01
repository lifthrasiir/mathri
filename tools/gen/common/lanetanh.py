"""The kernel's arithmetic of `Mathri.LaneGeo.checkT` (Mathri/F32/LaneTanh.lean), in Python, for the
certificate generators of the lanes of tanh (tools/gen/hyp/gen_tanhf_cert.py): they run every check here
first and write only what the kernel will accept."""
from math import comb

from lanescale import grid, sep_consts


def fl(P, a, c):
    return (a * c) >> P


def cl(P, a, c):
    return (a * c + (1 << P) - 1) >> P


class Cfg:
    def __init__(self, W, P, Q, K, M, D, E, pt):
        self.W, self.P, self.Q, self.K, self.M, self.D, self.E, self.pt = W, P, Q, K, M, D, E, pt

    def lean(self):
        return f"⟨{self.W}, {self.P}, {self.Q}, {self.K}, {self.M}, {self.D}, {self.E}, {'true' if self.pt else 'false'}⟩"


class Rows:
    def __init__(self, W):
        self.W = W

    def ones(self, n):
        return ((1 << (self.W * n)) - 1) // ((1 << self.W) - 1)

    def mask(self, n, b):
        return self.ones(n) * ((1 << b) - 1)

    def rfl(self, P, n, row, c):
        return ((row * c) >> P) & self.mask(n, self.W - P)

    def rcl(self, P, n, row, c):
        return ((row * c + self.ones(n) * ((1 << P) - 1)) >> P) & self.mask(n, self.W - P)

    def small(self, n, row, b):
        return ((row >> b) & self.mask(n, self.W - b)) == 0

    def all_ge(self, n, row, b):
        x = (row + self.ones(n) * ((1 << (b + 3)) - (1 << b))) >> (b + 3)
        return (x & self.mask(n, self.W - (b + 3))) == self.ones(n)

    def lane(self, k, row):
        return (row >> (self.W * k)) & ((1 << self.W) - 1)

    def nz(self, x):
        out = []
        W = self.W
        while x:
            lb = (x & -x).bit_length() - 1
            out.append(lb // W)
            x &= ~(((1 << W) - 1) << (W * (lb // W)))
        return out


def it(op, P, c, m, x):
    for _ in range(m):
        x = op(P, x, c)
    return x


def pcoef(op, P, r, n, k):
    return it(op, P, max(r - (1 << P), 0), n - k, it(op, P, r, k, comb(n, k) << P))


def up_row(rw, P, m, op, rop, rs, r, n):
    acc = rw.ones(m) * pcoef(op, P, r, n, 0)
    for k in range(n):
        acc += rop(P, m, rs[k], pcoef(op, P, r, n, k + 1))
    return acc


def pow_rows(C, cs):
    """`tRows`: the rows of X^1 … X^D."""
    rw = Rows(C.W)
    P, B, D = C.P, C.P + 1, C.D
    los, his = [0] * D, [0] * D
    m = 1
    for rl, rh in cs:
        assert rl >= 1 << P
        ul = [up_row(rw, P, m, fl, rw.rfl, los, rl, i + 1) for i in range(D)]
        uh = [up_row(rw, P, m, cl, rw.rcl, his, rh, i + 1) for i in range(D)]
        assert all(rw.small(m, u, B) for u in ul + uh), "rows"
        assert all(pcoef(cl, P, rh, i + 1, k) < 1 << C.Q for i in range(D) for k in range(i + 2)), "coefs"
        los = [a + (u << (C.W * m)) for a, u in zip(los, ul)]
        his = [a + (u << (C.W * m)) for a, u in zip(his, uh)]
        m *= 2
    return los, his


def tview(P, D, sh, eLo, eHi, dHi):
    pLo = (1 << (2 * P)) // ((1 << P) + eHi)
    pHi = ((1 << (2 * P)) + ((1 << P) + eLo) - 1) // ((1 << P) + eLo)
    qLo = max((1 << P) - pHi, 0)
    qHi = max((1 << P) - pLo, 0)
    tLo = max((1 << P) - 2 * pHi, 0) << sh
    tHi = max((1 << P) - 2 * pLo, 0) << sh
    aLo = [it(fl, P, qLo, n + 1, (2 * pLo) << sh) for n in range(D)]
    aHi = [it(cl, P, qHi, n + 1, (2 * pHi) << sh) for n in range(D)]
    eps = it(cl, P, dHi, D + 1, it(cl, P, qHi, D + 1, (2 * pHi) << sh))
    return tLo, tHi, aLo, aHi, eps


def par_sum(rw, D, par, rop, P, m, rs, a):
    return sum(rop(P, m, rs[i], a[i]) for i in range(D) if i % 2 == par)


def block(C, rw, m, los, his, v):
    """(lo, hi, viewOK) of a block."""
    tLo, tHi, aLo, aHi, eps = v
    P, D = C.P, C.D
    nh = par_sum(rw, D, 1, rw.rcl, P, m, his, aHi)
    nl = par_sum(rw, D, 1, rw.rfl, P, m, los, aLo)
    ok = ((1 << (P - 2)) + eps <= tLo and tLo <= tHi and tHi + eps < 1 << C.Q and all(a < 1 << C.Q for a in aLo + aHi)
          and rw.small(m, nh, P - 2) and rw.small(m, nl, P - 2))
    lo = rw.ones(m) * max(tLo - eps, 0) + par_sum(rw, D, 0, rw.rfl, P, m, los, aLo) - nh
    hi = rw.ones(m) * (tHi + eps) + par_sum(rw, D, 0, rw.rcl, P, m, his, aHi) - nl
    return lo, hi, ok


def view_of(C, r, e):
    return tview(C.P, C.D, 150 - C.E, e[0], e[1], r[1] - (1 << C.P))


def step(P, r, e):
    return fl(P, e[0], r[0]), cl(P, e[1], r[1])


def flags(C, rw, m, s, lo, hi, mg):
    c1, c2 = sep_consts(C.pt, s)
    a = ((lo + rw.ones(m) * c1 - mg) >> s) & rw.mask(m, C.W - s)
    b = ((hi + mg + rw.ones(m) * c2) >> s) & rw.mask(m, C.W - s)
    return a ^ b


def simulate(C, cs, e0, r, nb, rows=None):
    """Run `checkT` over every block of a region; return the flagged lanes (block, lane)."""
    rw = Rows(C.W)
    los, his = rows or pow_rows(C, cs)
    m = 1 << len(cs)
    P = C.P
    e = e0
    bad = []
    for b in range(nb):
        lo, hi, ok = block(C, rw, m, los, his, view_of(C, r, e))
        assert ok, ("view", b)
        assert rw.small(m, lo, P + 2) and rw.small(m, hi, P + 2), ("lanes", b)
        assert rw.all_ge(m, lo, P - 1), ("low lanes", b)
        mg = rw.rcl(C.M, m, hi, C.K)
        dds = [1] + ([] if rw.all_ge(m, lo, P) else [0]) + ([] if rw.small(m, hi, P + 1) else [2])
        for dd in dds:
            s = grid(C.E, dd)
            assert rw.small(m, mg, s - 1), ("margin", b)
            bad += [(b, l) for l in rw.nz(flags(C, rw, m, s, lo, hi, mg))]
        e = step(P, r, e)
    return sorted(set(bad))


def lane(C, cs, e0, r, J, rows=None):
    """The scalars (lo, hi) of lane J."""
    rw = Rows(C.W)
    los, his = rows or pow_rows(C, cs)
    L = len(cs)
    e = e0
    for _ in range(J >> L):
        e = step(C.P, r, e)
    lo, hi, ok = block(C, rw, 1 << L, los, his, view_of(C, r, e))
    assert ok
    j = J & ((1 << L) - 1)
    return rw.lane(j, lo), rw.lane(j, hi)


def sep(pt, s, lo, hi, mg):
    """`SepG`."""
    if pt:
        return mg < 1 << (s - 1) and (lo + (1 << s) - 1 - mg) >> s == (hi + mg + (1 << s)) >> s
    return mg < 1 << (s - 1) and (lo + (1 << (s - 1)) - 1 - mg) >> s == (hi + mg + (1 << (s - 1))) >> s


def lane_ok(C, cs, e0, r, J, K, M, rows=None):
    """`laneT`: lane J checked alone with the margin `⌈hi·K / 2^M⌉`."""
    P, E = C.P, C.E
    lo, hi = lane(C, cs, e0, r, J, rows)
    mg = cl(M, hi, K)
    return (lo >= 1 << (P - 1) and hi < 1 << (P + 2)
            and (lo >= 1 << (P + 1) or sep(C.pt, grid(E, 1), lo, hi, mg))
            and (lo >= 1 << P or sep(C.pt, grid(E, 0), lo, hi, mg))
            and (hi < 1 << (P + 1) or sep(C.pt, grid(E, 2), lo, hi, mg)))
