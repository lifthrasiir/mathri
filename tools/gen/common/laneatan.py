"""The kernel's arithmetic of `Mathri.LaneGeo.checkA` (Mathri/F32/LaneAtan.lean), in Python, for the
certificate generator of the lanes of arctan (tools/gen/atrig/gen_atanf_cert.py): it runs every check here
first and writes only what the kernel will accept."""
from math import comb

from lanescale import grid
from lanetanh import Rows, block, cl, flags, sep


def gpow(x, y, n):
    a, b = 1, 0
    for _ in range(n):
        a, b = a * x - b * y, a * y + b * x
    return a, b


def j_rows(W, D, L):
    """`jRows W D L 1 (replicate D 0)`: the rows of j^1 … j^D over 2^L lanes."""
    rw = Rows(W)
    rs = [0] * D
    m = 1
    for _ in range(L):
        ups = []
        for n in range(1, D + 1):
            u = rw.ones(m) * m ** n
            for k in range(n):
                u += rw.rfl(0, m, rs[k], comb(n, k + 1) * m ** (n - (k + 1)))
            ups.append(u)
        rs = [a + (u << (W * m)) for a, u in zip(rs, ups)]
        m *= 2
    return rs


def a_rows(W, P, L, D):
    """`aRows`: 2^P (j/2^L)^n, n = 1 … D, each twice."""
    rw = Rows(W)
    out = []
    for i, r in enumerate(j_rows(W, D, L)):
        x = rw.rfl(0, 1 << L, r, 1 << (P - L * (i + 1)))
        out += [x, x]
    return out


def cdiv(a, b):
    return (a + b - 1) // b


def aview(D, S, Cn, A, Un, tLo, tHi):
    H = (D + 1) // 2
    dn = A * A + Cn * Cn
    aLo, aHi = [], []
    for n in range(1, D + 1):
        num = (-1) ** (n + 1) * gpow(Cn, A, n)[1] * (Un ** n << S)
        den = n * dn ** n
        pos, neg = max(num, 0), max(-num, 0)
        aLo += [pos // den, neg // den]
        aHi += [cdiv(pos, den), cdiv(neg, den)]
    eps = cdiv((Un ** (2 * H)) << (S + 1), dn ** H)
    return tLo, tHi, aLo, aHi, eps


def sum_par(K, par, l):
    return sum(l[i] for i in range(K) if i % 2 == par)


def step(K, v):
    tLo, tHi, aLo, aHi, eps = v
    lo = max(tLo + sum_par(K, 0, aLo) - (sum_par(K, 1, aHi) + eps), 0)
    hi = max(tHi + sum_par(K, 0, aHi) + eps - sum_par(K, 1, aLo), 0)
    return lo, hi


class G:
    def __init__(self, L, Dn, A, Cn0, Un):
        self.L, self.Dn, self.A, self.Cn0, self.Un = L, Dn, A, Cn0, Un

    def lean(self):
        return f"⟨{self.L}, {self.Dn}, {self.A}, {self.Cn0}, {self.Un}⟩"


def view_at(C, g, b, t):
    return aview(g.Dn, C.P + 150 - C.E, g.Cn0 + b * g.Un, g.A, g.Un, t[0], t[1])


def conv_ok(g, b):
    c = g.Cn0 + b * g.Un
    return 4 * g.Un * g.Un <= g.A * g.A + c * c


def simulate(C, g, t0, nb, rows=None):
    """Run every block of a region from `t0`; return the flagged lanes (block, lane), the enclosure
    at each block's start, and the end."""
    rw = Rows(C.W)
    rows = rows or a_rows(C.W, C.P, g.L, g.Dn)
    m = 1 << g.L
    P = C.P
    t = t0
    assert conv_ok(g, 0), "conv"
    bad, ts = [], []
    for b in range(nb):
        ts.append(t)
        v = view_at(C, g, b, t)
        lo, hi, ok = block(C, rw, m, rows, rows, v)
        assert ok, ("view", b)
        assert rw.small(m, lo, P + 2) and rw.small(m, hi, P + 2), ("lanes", b)
        assert rw.all_ge(m, lo, P - 1), ("low lanes", b)
        mg = rw.rcl(C.M, m, hi, C.K)
        dds = [1] + ([] if rw.all_ge(m, lo, P) else [0]) + ([] if rw.small(m, hi, P + 1) else [2])
        for dd in dds:
            s = grid(C.E, dd)
            assert rw.small(m, mg, s - 1), ("margin", b)
            bad += [(b, l) for l in rw.nz(flags(C, rw, m, s, lo, hi, mg))]
        t = step(C.D, v)
    return sorted(set(bad)), ts, t


def lane(C, g, b, t, j, rows=None):
    rw = Rows(C.W)
    rows = rows or a_rows(C.W, C.P, g.L, g.Dn)
    lo, hi, ok = block(C, rw, 1 << g.L, rows, rows, view_at(C, g, b, t))
    assert ok
    return rw.lane(j, lo), rw.lane(j, hi)


def lane_ok(C, g, b, t, j, K, M, rows=None):
    """`laneA`: lane j of block b checked alone with the margin `⌈hi·K / 2^M⌉`."""
    P, E = C.P, C.E
    lo, hi = lane(C, g, b, t, j, rows)
    mg = cl(M, hi, K)
    return (lo >= 1 << (P - 1) and hi < 1 << (P + 2)
            and (lo >= 1 << (P + 1) or sep(C.pt, grid(E, 1), lo, hi, mg))
            and (lo >= 1 << P or sep(C.pt, grid(E, 0), lo, hi, mg))
            and (hi < 1 << (P + 1) or sep(C.pt, grid(E, 2), lo, hi, mg)))
