"""The kernel's arithmetic of `Mathri.LaneGeo.checkTn` (Mathri/F32/LaneTan.lean), in Python, for the
certificate generator of the lanes of tan (tools/gen/trig/gen_tanpif_cert.py): it runs every check here first
and writes only what the kernel will accept."""
from math import factorial

from laneatan import a_rows, cdiv, step
from lanescale import grid
from lanetanh import Rows, block, cl, flags, sep


def q_add(l, m):
    n = max(len(l), len(m))
    return [(l[i] if i < len(l) else 0) + (m[i] if i < len(m) else 0) for i in range(n)]


def q_der(l):
    """`qDer`: (a + X p)' = p + X p'."""
    if len(l) <= 1:
        return []
    return q_add(l[1:], [0] + q_der(l[1:]))


def q_mul(l):
    return q_add(l, [0, 0] + l)


TANQ = [[0, 1]]
for _ in range(40):
    TANQ.append(q_mul(q_der(TANQ[-1])))


def horner(l, t, B):
    """`hornerN`: sum of l[i] t^i B^(len - 1 - i)."""
    res = 0
    d = len(l) - 1
    for i in range(d, -1, -1):
        res = l[i] * B ** (d - i) + t * res
    return res


def tnview(S, G, Dn, ul, uh, tLo, tHi, lin):
    """`tnview`: the scalars of a block from the enclosure (tLo, tHi) of 2^S f(c), U in [ul, uh]/2^G."""
    aLo, aHi = [], []
    if lin:
        for n in range(1, Dn + 1):
            aLo += [(ul << S) >> G if n == 1 else 0, 0]
            aHi += [cdiv(uh << S, 1 << G) if n == 1 else 0, 0]
        return tLo, tHi, aLo, aHi, 0
    for n in range(1, Dn + 1):
        den = factorial(n) << (n * (S + G))
        aLo += [horner(TANQ[n], tLo, 1 << S) * ul ** n // den, 0]
        aHi += [cdiv(horner(TANQ[n], tHi, 1 << S) * uh ** n, den), 0]
    td = (1 << (S + G)) - 2 * tHi * uh
    tn = (tHi << G) + ((2 * uh) << S)
    eps = cdiv((horner(TANQ[Dn + 1], tn, td) * uh ** (Dn + 1)) << S,
               (td ** (Dn + 2) * factorial(Dn + 1)) << (G * (Dn + 1)))
    return tLo, tHi, aLo, aHi, eps


class G:
    """`TnCfg`: blocks of 2^L lanes, Dn powers, U = 2^L d in [ul, uh]/2^G, the function divided by
    2^e0, and the identity (lin) or tan."""

    def __init__(self, L, Dn, ul, uh, Gx, e0, lin):
        self.L, self.Dn, self.ul, self.uh, self.G, self.e0, self.lin = L, Dn, ul, uh, Gx, e0, lin

    def lean(self):
        return (f"⟨{self.L}, {self.Dn}, {self.ul}, {self.uh}, {self.G}, {self.e0}, "
                f"{'true' if self.lin else 'false'}⟩")


def scale(C, g):
    return C.P + 150 - C.E - g.e0


def view_at(C, g, t):
    return tnview(scale(C, g), g.G, g.Dn, g.ul, g.uh, t[0], t[1], g.lin)


def tn_ok(C, g, t):
    return g.lin or (g.uh <= 1 << g.G and 2 * t[1] * g.uh < 1 << (scale(C, g) + g.G))


def simulate(C, g, t0, nb, rows=None):
    """Run every block of a region from `t0`; return the flagged lanes (block, lane), the enclosure
    at each block's start, and the end."""
    rw = Rows(C.W)
    rows = rows or a_rows(C.W, C.P, g.L, g.Dn)
    m = 1 << g.L
    P = C.P
    t = t0
    bad, ts = [], []
    for b in range(nb):
        ts.append(t)
        assert tn_ok(C, g, t), ("tnOK", b)
        v = view_at(C, g, t)
        lo, hi, ok = block(C, rw, m, rows, rows, v)
        assert ok, ("view", b, v[0], v[4])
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


def lane(C, g, t, j, rows=None):
    rw = Rows(C.W)
    rows = rows or a_rows(C.W, C.P, g.L, g.Dn)
    lo, hi, ok = block(C, rw, 1 << g.L, rows, rows, view_at(C, g, t))
    assert ok
    return rw.lane(j, lo), rw.lane(j, hi)


def lane_ok(C, g, t, j, K, M, rows=None):
    """`laneTn`: lane j of a block (from `t`) checked alone with the margin `⌈hi·K / 2^M⌉`."""
    P, E = C.P, C.E
    lo, hi = lane(C, g, t, j, rows)
    mg = cl(M, hi, K)
    return (lo >= 1 << (P - 1) and hi < 1 << (P + 2)
            and (lo >= 1 << (P + 1) or sep(C.pt, grid(E, 1), lo, hi, mg))
            and (lo >= 1 << P or sep(C.pt, grid(E, 0), lo, hi, mg))
            and (hi < 1 << (P + 1) or sep(C.pt, grid(E, 2), lo, hi, mg)))
