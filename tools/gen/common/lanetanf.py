"""The kernel's arithmetic of the binary32 tan TMD proof (Mathri/Tan/F32/CR/TMDLanes.lean), in Python, for
its certificate generator (tools/gen/trig/gen_tanf_cert.py). Every function mirrors the Lean definition of
the same name (tfX -> tf_x) bit for bit: the certificate passes the kernel only if they agree.

Lane J of the binade E is x = (2^23 + J)·d, d = 2^(E-150). A tile is the lanes J_b + a·m1 + b·m2,
a < A, b < B = 2^LB, of a shape (m1, m2): with δ_i ≡ ±m_i·d (mod π) small and nonnegative,
tan x = ±tan(y + U·w), y = ±x_b, w = (a·δ1 + b·δ2)/U ∈ [0, 1], U = 2^-gU. The rows of a shape hold
2^P·w^n (n = 1 … Dn), built once; a tile is the series of tan at y (`Mathri.LaneGeo.tnview`) on
them, checked as `blockT` does.
"""
from math import comb

import lanesin as S
from laneatan import cdiv, j_rows, step
from lanetan import G, tn_ok, view_at
from lanetanh import Cfg, Rows, flags

W, P, Q, M = 150, 64, 72, 60
P1 = 200                    # bits of the enclosures of cos, sin at single points
GX = 160                    # bits of the enclosures of δ
KA = W - P - 2              # extra bits of the scalars of the rows over a
NK = 25                     # bits of the offsets K = 2^23 + J of a point



class _Rows(Rows):
    """`Rows` with `ones` cached: the simulation repeats it on rows of the same size."""

    def __init__(self, w):
        super().__init__(w)
        self._ones = {}

    def ones(self, n):
        o = self._ones.get(n)
        if o is None:
            o = self._ones[n] = super().ones(n)
        return o


RW = _Rows(W)


def grid(E, dd):
    """`Mathri.LaneGeo.gridS tfP`."""
    return P - 24 + max(dd, 25 - E)


# --- single points ----------------------------------------------------------------------------------

def tf_chain(E):
    """`tfChain`: the enclosures at 2^i·d, i < 25, at P1 bits: 2^(E-150+i) for i ≤ 23 from the chain
    of doublings, and 2^(E-126) as the double of 2^(E-127)."""
    ch = [S.trig2(E - 150 + i, P1) for i in range(24)]
    return ch + [S.rot(ch[23], ch[23], P1)]


def sq_one(p=P1):
    return (1 << p, 1 << p, 0, 0)


def tf_at(ch, K):
    """`tfAt`: the enclosures at K·d, K < 2^25."""
    return S.rgeo(sq_one(), ch, K, P1)


def conj(q):
    """`SQ.neg`: the enclosures at -t."""
    return (q[0], q[1], -q[3], -q[2])


def abs_enc(lo, hi):
    if lo > 0:
        return lo, hi, True
    if hi < 0:
        return -hi, -lo, False
    return None


def tf_tan_raw(q):
    """`tfTanRaw`: the sign of tan and the enclosure of |tan| at 2^(P+64)."""
    c, s = abs_enc(q[0], q[1]), abs_enc(q[2], q[3])
    if c is None or s is None:
        return None
    return c[2] == s[2], ((s[0] << (P + 64)) // c[1], cdiv(s[1] << (P + 64), c[0]))


def tf_start(q):
    """`tfStart`: tan ≥ 0 at q, and its enclosure normalized into [2^(P-1), 2^(P+1)) in the output
    binade Eo: (Eo, t)."""
    r = tf_tan_raw(q)
    if r is None or not r[0] or r[1][0] < 1 << (P - 1):
        return None
    t = r[1]
    k = t[0].bit_length() - P
    return 86 + k, (t[0] >> k, cdiv(t[1], 1 << k))


def tf_tan_at(u):
    """`tfTanAt`: the enclosure of 2^(P+64)·tan(u/2^GX), u ≤ 2^GX/64, one step of the series at 0."""
    Dn = 14
    C = tf_c(0, 86, Dn)
    g = G(0, Dn, u, u, GX, 0, False)
    return step(C.D, view_at(C, g, (0, 0)))


def tf_delta(ch, m, dl, dh):
    """`tfDelta`: δ ≡ m·d (mod π), m ≠ 0 signed, lies in (dl, dh)/2^GX, 0 < dl, dh ≤ 2^GX/64."""
    if abs(m) >= 1 << 25:
        return False
    q = tf_at(ch, abs(m))
    if m < 0:
        q = conj(q)
    r = tf_tan_raw(q)
    if r is None or not r[0]:
        return False
    t = r[1]
    return (1 <= dl <= dh <= (1 << GX) // 64
            and tf_tan_at(dl)[1] < t[0] and t[1] < tf_tan_at(dh)[0])


# --- the margin ---------------------------------------------------------------------------------------

def tf_k(E, Eo):
    """`tfK`: the relative margin K/2^M of a lane in output binade Eo of the binade E."""
    lh = E - 206 if E <= 146 else -90
    ex = 63 + lh + max(151 - Eo, Eo - 148)
    return 4096 + (1 if ex < 0 else 1 << ex)


def tf_kc(cell, E, Eo):
    """`tfKc`: the margin of the TMD axiom, or 2^-47 = 8192/2^60 for the cell axiom."""
    return 8192 if cell else tf_k(E, Eo)


def tf_gs(cell, E, dd):
    """`tfGs`: the midpoints of the grid `2^grid(E, dd)`, or its halves' points (the 25-bit grid)."""
    return grid(E, dd) - 1 if cell else grid(E, dd)


def tf_c(E, Eo, Dn, cell=False):
    """`tfCc` (`tfC` without `cell`)."""
    return Cfg(W, P, Q, tf_kc(cell, E, Eo), M, 2 * Dn, min(Eo, 150), False)


# --- the rows of a shape -------------------------------------------------------------------------------

class Shape:
    """`TfShape`: offsets m1, m2 of v1, v2, orientation neg, A lanes along v1, 2^LB along v2,
    U = 2^-gU, δ_i in (dil, dih)/2^GX, Dn powers."""

    def __init__(self, m1, m2, neg, A, LB, gU, d1l, d1h, d2l, d2h, Dn):
        self.m1, self.m2, self.neg, self.A, self.LB, self.gU = m1, m2, neg, A, LB, gU
        self.d1l, self.d1h, self.d2l, self.d2h, self.Dn = d1l, d1h, d2l, d2h, Dn

    @property
    def m(self):
        return self.A << self.LB

    def lean(self):
        b = 'true' if self.neg else 'false'
        return (f"⟨{self.m1}, {self.m2}, {b}, {self.A}, {self.LB}, {self.gU}, {self.d1l}, {self.d1h}, "
                f"{self.d2l}, {self.d2h}, {self.Dn}⟩")

    def key(self):
        return (self.m1, self.m2, self.neg, self.A, self.LB, self.gU, self.d1l, self.d1h, self.d2l,
                self.d2h, self.Dn)


def ceil_log2(n):
    return (n - 1).bit_length()


def tf_rows_a(s):
    """`tfRowsA`: 2^P·(a·α)^n over a < A, α = δ1·2^gU, (lo, hi)."""
    A, Dn = s.A, s.Dn
    jr = j_rows(W, Dn, ceil_log2(A))
    mk = (1 << (W * A)) - 1
    sh = GX - s.gU
    los, his = [], []
    for i in range(Dn):
        n = i + 1
        r = jr[i] & mk
        cl_ = (s.d1l ** n << (P + KA)) >> (n * sh)
        ch_ = cdiv(s.d1h ** n << (P + KA), 1 << (n * sh))
        los.append(RW.rfl(KA, A, r, cl_))
        his.append(RW.rcl(KA, A, r, ch_))
    return los, his


def tf_coef(dl, n, i, e, up):
    """`tfCoef`: 2^P·C(n,i)·c^(n-i) for c = dl/2^e, rounded down or up."""
    num = comb(n, i) * dl ** (n - i) << P
    den = 1 << (e * (n - i))
    return cdiv(num, den) if up else num // den


def tf_up(m, rs, dl, e, n, up):
    """`tfUp`: the upper half of the row of w^n, w ↦ w + c, the sum of the terms rounded once."""
    acc = sum(rs[i - 1] * tf_coef(dl, n, i, e, up) for i in range(1, n + 1))
    if up:
        acc += RW.ones(m) * ((1 << P) - 1)
    return RW.ones(m) * tf_coef(dl, n, 0, e, up) + ((acc >> P) & RW.mask(m, W - P))


def tf_coef_ok(s, e):
    """`tfCoefOK`: the coefficients of a doubling stay below 2^(P+15)."""
    return all(tf_coef(s.d2h, i + 1, k, e, True) < 1 << (P + 15)
               for i in range(s.Dn) for k in range(i + 2))


def tf_rows(s):
    """`tfRows`: the rows of w^n over the m lanes of a shape, (los, his), or None if a bound fails."""
    los, his = tf_rows_a(s)
    m = s.A
    ok = all(RW.small(m, r, P + 1) for r in los + his)
    for k in range(s.LB):
        e = GX - s.gU - k
        ul = [tf_up(m, los, s.d2l, e, i + 1, False) for i in range(s.Dn)]
        uh = [tf_up(m, his, s.d2h, e, i + 1, True) for i in range(s.Dn)]
        ok = ok and tf_coef_ok(s, e) and all(RW.small(m, u, P + 1) for u in ul + uh)
        los = [a + (u << (W * m)) for a, u in zip(los, ul)]
        his = [a + (u << (W * m)) for a, u in zip(his, uh)]
        m *= 2
    return (los, his) if ok else None


def dup(xs):
    return [y for x in xs for y in (x, x)]


def rows_bw(s, rows):
    """The least bw with every lane of a row from above under its row from below plus 2^bw."""
    m = s.m
    bw = 0
    for l, h in zip(*rows):
        d = h - l
        while not RW.small(m, d, bw):
            bw += 1
    return bw


def tf_lo(m, Dn, los, v):
    """`tfLo`."""
    tLo, tHi, aLo, aHi, eps = v
    acc = sum(los[i] * aLo[2 * i] for i in range(Dn))
    return ((acc >> P) & RW.mask(m, W - P)) + RW.ones(m) * (tLo - eps)


def tf_cw(Dn, bw, v):
    """`tfCw`."""
    tLo, tHi, aLo, aHi, eps = v
    return ((tHi + eps) - (tLo - eps) + 1 +
            sum(cdiv((aHi[2 * i] << bw) + (aHi[2 * i] - aLo[2 * i] << (P + 1)), 1 << P) for i in range(Dn)))


def tf_shape_ok(s):
    """`tfShapeOK` (but the bounds of δ): the room the rows need, and w ≤ 1 over the tile."""
    hA = ((s.A - 1) * s.d1h + ((1 << s.LB) - 1) * s.d2h) << s.gU
    sh = GX - s.gU
    return (1 <= s.A and 1 <= s.Dn <= 16 and s.gU + s.LB <= GX and s.m1 != 0 and s.m2 != 0
            and (1 << s.Dn) * (1 << ceil_log2(s.A)) ** s.Dn * 32 <= 1 << W
            and all((s.A - 1) ** n * cdiv(s.d1h ** n << (P + KA), 1 << (n * sh)) < 1 << (W - 1)
                    for n in range(1, s.Dn + 1))
            and hA <= 1 << GX)


# --- tiles -----------------------------------------------------------------------------------------------

def tf_g(s, Eo):
    u = 1 << (GX - s.gU)
    return G(0, s.Dn, u, u, GX, max(Eo - 150, 0), False)


def tf_step_q(ch, d):
    """`tfStepQ`: the enclosures at Δ·d."""
    q = tf_at(ch, abs(d))
    return conj(q) if d < 0 else q


def tf_tile(E, s, rows, q, K, ks, collect=False, cell=False):
    """`tfTile`: the tile of shape s at J_b = K - 2^23, from the enclosures q at K·d, passes, every
    lane but those listed (`ks`) separated (`cell`: from the 25-bit grid). With `collect`, the
    flagged lanes instead (None if a structural check fails)."""
    if not (0 <= K < 1 << 25):
        return None if collect else False
    st = tf_start(conj(q) if s.neg else q)
    if st is None or st[0] > 214 or tf_kc(cell, E, st[0]) > 1 << 33:
        return None if collect else False
    Eo, t = st
    C, g = tf_c(E, Eo, s.Dn, cell), tf_g(s, Eo)
    if not tn_ok(C, g, t):
        return None if collect else False
    v = view_at(C, g, t)
    tLo, tHi, aLo, aHi, eps = v
    m = s.m
    los, bw = rows
    if not (eps <= tLo <= tHi < 1 << Q and
            all(aLo[2 * i] <= aHi[2 * i] < 1 << Q for i in range(s.Dn))):
        return None if collect else False
    cw = tf_cw(s.Dn, bw, v)
    if cw >= 1 << (P + 2):
        return None if collect else False
    lo = tf_lo(m, s.Dn, los, v)
    hi = lo + RW.ones(m) * cw
    if not (RW.small(m, hi, P + 2) and RW.all_ge(m, lo, P - 1)):
        return None if collect else False
    mg = RW.ones(m) * cdiv(C.K << (P + 2), 1 << M)
    dds = [1] + ([] if RW.all_ge(m, lo, P) else [0]) + ([] if RW.small(m, hi, P + 1) else [2])
    bad = set()
    Cs = Cfg(C.W, C.P, C.Q, C.K, C.M, C.D, C.E, cell)
    for dd in dds:
        sg = tf_gs(cell, C.E, dd)
        if not RW.small(m, mg, sg - 1):
            return None if collect else False
        bad |= set(RW.nz(flags(Cs, RW, m, sg, lo, hi, mg)))
    return sorted(bad) if collect else bad <= set(ks)


def tf_off(s, j):
    """The offset of lane j = a + b·A of a tile: a·m1 + b·m2."""
    return (j % s.A) * s.m1 + (j // s.A) * s.m2


# --- lanes alone -----------------------------------------------------------------------------------------

def tf_h(E, J):
    return ((1 << 23) + J, 230 - E) if E <= 146 else (1, 90)


def sep(s, lo, hi, mg):
    return mg < 1 << (s - 1) and (lo + (1 << (s - 1)) - 1 - mg) >> s == (hi + mg + (1 << (s - 1))) >> s


def tf_lone(E, J, q):
    """`tfLone`: lane J checked alone from the enclosure q of x."""
    c, r = abs_enc(q[0], q[1]), tf_tan_raw(q)
    if c is None or r is None:
        return False
    t = r[1]
    if t[0] < 1 << (P - 1):
        return False
    k = t[0].bit_length() - P
    Eo = 86 + k
    lo, hi = t[0] >> k, cdiv(t[1], 1 << k)
    hn, hd = tf_h(E, J)
    c1 = c[0]
    mg = cdiv(hi, 1 << 48) + cdiv(2 * hn * ((1 << (P + 64 - k)) + hi) << P1, c1 << hd)
    return (lo >= 1 << (P - 1) and hi < 1 << (P + 2) and k <= P + 64 and (mg << 30) < lo
            and (lo >= 1 << P or sep(grid(Eo, 0), lo, hi, mg))
            and (lo >= 1 << (P + 1) or hi < 1 << P or sep(grid(Eo, 1), lo, hi, mg))
            and (hi < 1 << (P + 1) or sep(grid(Eo, 2), lo, hi, mg)))


def tf_lone_at(E, ch, J):
    return tf_lone(E, J, tf_at(ch, (1 << 23) + J))


def sep_cell(s, lo, hi, mg):
    """`SepCell`: no multiple of 2^s within [lo - mg, hi + mg]."""
    return mg < 1 << s and (lo + (1 << s) - 1 - mg) >> s == (hi + mg + (1 << s)) >> s


def tf_lone_cell(q):
    """`tfLoneCell`: the lane of the enclosure q checked alone against the 25-bit grid, with the
    margin 2^-47·|tan x|."""
    r = tf_tan_raw(q)
    if r is None:
        return False
    t = r[1]
    if t[0] < 1 << (P - 1):
        return False
    k = t[0].bit_length() - P
    Eo = 86 + k
    lo, hi = t[0] >> k, cdiv(t[1], 1 << k)
    mg = cdiv(hi, 1 << 47)
    return (lo >= 1 << (P - 1) and hi < 1 << (P + 2) and k <= P + 64
            and (lo >= 1 << P or sep_cell(tf_gs(True, Eo, 0), lo, hi, mg))
            and (lo >= 1 << (P + 1) or hi < 1 << P or sep_cell(tf_gs(True, Eo, 1), lo, hi, mg))
            and (hi < 1 << (P + 1) or sep_cell(tf_gs(True, Eo, 2), lo, hi, mg)))


def tf_lone_cell_at(ch, J):
    return tf_lone_cell(tf_at(ch, (1 << 23) + J))



def tf_hard(ch, J, y):
    """`tfHard`: the enclosure of 2^(P+64)·|tan x| at lane J lies within half an ulp of the value of
    the word y, whose sign is that of tan x."""
    r = tf_tan_raw(tf_at(ch, (1 << 23) + J))
    if r is None:
        return False
    pos, (lo, hi) = r
    Ey, M = (y >> 23) & 255, y & ((1 << 23) - 1)
    if not (y < 1 << 32 and 24 <= Ey < 255 and pos == (y >> 31 == 0)):
        return False
    u = 1 << (P + 64 + Ey - 151)
    if M == 0:      # `hardIn`: below 2^23·2u the ulp halves
        return ((1 << 25) - 1) * u < 2 * lo and hi < ((1 << 24) + 1) * u
    n = (1 << 23) + M
    return (2 * n - 1) * u < lo and hi < (2 * n + 1) * u


# --- the cover --------------------------------------------------------------------------------------------

BIAS = 1 << 26


def ones_w(w, n):
    return ((1 << (w * n)) - 1) // ((1 << w) - 1)


def tf_z(s):
    """`tfZ`: the bits a·|m1| + b·|m2| of the offsets of a tile, from its lowest."""
    return ones_w(abs(s.m1), s.A) * ones_w(abs(s.m2), 1 << s.LB)


def tf_zbase(s):
    return min(0, (s.A - 1) * s.m1) + min(0, ((1 << s.LB) - 1) * s.m2)
