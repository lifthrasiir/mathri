"""The lanes of the binary32 sin and cos TMD proof, as `Mathri.LaneGeo.checkSin`
(Mathri/F32/LaneSin.lean) computes them, for tools/gen/trig/gen_sinf_cert.py.

A region is one binade of x: x_J = (2^23 + J)·2^(e-23), J < 2^23, in 2^(23-L) blocks of 2^L lanes,
d = 2^(e-23). Lane j of block b holds u = v + 16, v = a·cos(j d) + b·sin(j d), (a, b) the block
scalars (sin, cos of the block start for sin; cos, -sin for cos), all scaled by 2^P. The base rows
hold cos(j d) + 2 and sin(j d) + 2, so that every row is unsigned. The enclosures of cos and sin at
2^m come from one chain of doublings at QB bits (`chainOK`, `pow2C`).

Every value v is checked against the grid of its own binade: the lanes are sorted into bands
2^t_i <= |v| < 2^t_(i-1) by comparisons on the rows, and the lanes of band i are checked against
every multiple of 2^(t_i - 25) (which holds the midpoints of each binade from t_i - 1 up), with a
margin that bounds b(x) over the band. Every function here mirrors the Lean definition named in its
docstring bit for bit: the certificate passes the kernel only if the lanes agree.
"""
from math import factorial

P = 96
L = 16
N = 1 << L
W = 2 * P + 8
QB = 400                      # bits of the double-angle chain
K0 = 16 << P                  # the offset of the lanes


def ones(n, w=W):
    return ((1 << (w * n)) - 1) // ((1 << w) - 1)


ON = ones(N)


def mask(b):
    return ON * ((1 << b) - 1)


def fl(a, c, p=P):
    return (a * c) >> p


def cl(a, c, p=P):
    return -((-a * c) >> p)


# --- cos and sin of 2^m, m >= -35, by the double angle -------------------------------------------

def taylor(n, K=48):
    """Enclosures of 2^QB·cos(n·2^-48), sin, as trigOK checks them (n small)."""
    parts = [0, 0, 0, 0]
    fK = factorial(K)
    for m in range(K):
        parts[m % 4] += n ** m * (1 << (48 * (K - m))) * (fK // factorial(m))
    R, D = 2 * n ** K, fK << (48 * K)
    c0, c1, c2, c3 = parts
    num = 1 << QB
    return ((num * (c0 - c2 - R)) // D, -((-num * (c0 - c2 + R)) // D),
            (num * (c1 - c3 - R)) // D, -((-num * (c1 - c3 + R)) // D))


def imul(a, b, p):
    """`mulLo`, `mulHi`: the product of two signed intervals, scaled down by 2^p, outward."""
    ps = [a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1]]
    return min(ps) >> p, -((-max(ps)) >> p)


def rot(x, c, p):
    """`rotS`: the enclosures (cos, sin) of t + u from those of t (x) and u (c), 2^p scaled."""
    cc, ss = imul((x[0], x[1]), (c[0], c[1]), p), imul((x[2], x[3]), (c[2], c[3]), p)
    sc, cs_ = imul((x[2], x[3]), (c[0], c[1]), p), imul((x[0], x[1]), (c[2], c[3]), p)
    return (cc[0] - ss[1], cc[1] - ss[0], sc[0] + cs_[0], sc[1] + cs_[1])


def trunc(q, p):
    """`SQ.trunc QB p`."""
    sh = QB - p
    return (q[0] >> sh, -((-q[1]) >> sh), q[2] >> sh, -((-q[3]) >> sh))


M0 = -35
START = taylor(1 << (48 + M0))
CHAIN = []                    # `chain`: the doublings of START, at 2^-34 .. 2^127
_x = START
for _ in range(127 - M0):
    _x = rot(_x, _x, QB)
    CHAIN.append(_x)


def trig2(m, p=P):
    """`pow2C p chain m`: signed enclosures of 2^p·cos(2^m), 2^p·sin(2^m)."""
    return trunc(START if m == M0 else CHAIN[m - M0 - 1], p)


# --- packed rows ------------------------------------------------------------------------------------

def rmul(row, k, up, n=N):
    """Each lane of a nonnegative row times a nonnegative scalar k, / 2^P, rounded down or up."""
    m = ones(n) * ((1 << (W - P)) - 1)
    if up:
        return ((row * k + ones(n) * ((1 << P) - 1)) >> P) & m
    return ((row * k) >> P) & m


def small(row, b, n=N):
    return ((row >> b) & (ones(n) * ((1 << (W - b)) - 1))) == 0


def ge_bits(row, c, G, n=N):
    """Bit 0 of each lane: lane >= c, for lanes below 2^G and c <= 2^G."""
    return ((row + ones(n) * ((1 << G) - c)) >> G) & ones(n)


def row_ge(a, b, G, n):
    """Every lane of a is at least that of b, both below 2^G."""
    return ge_bits(a + ones(n) * (1 << G) - b, 1 << G, G + 1, n) == ones(n)


def lin(rows, ks, const, n=N):
    """Enclosures of sum_i rows_i·k_i + const, rows nonnegative enclosures (lo, hi), k_i and const
    signed enclosures: (lo, hi) rows, and the parts (pos, neg) each is the difference of."""
    plo, nlo, phi, nhi = const[0], 0, const[1], 0
    plo_r = nlo_r = phi_r = nhi_r = 0
    for (rl, rh), (kl, kh) in zip(rows, ks):
        if kl >= 0:
            plo_r += rmul(rl, kl, False, n)
        else:
            nlo_r += rmul(rh, -kl, True, n)
        if kh >= 0:
            phi_r += rmul(rh, kh, True, n)
        else:
            nhi_r += rmul(rl, -kh, False, n)
    on = ones(n)
    a_lo, a_hi = plo_r + on * max(plo, 0), phi_r + on * max(phi, 0)
    b_lo, b_hi = nlo_r + on * max(-plo, 0), nhi_r + on * max(-phi, 0)
    return (a_lo, b_lo), (a_hi, b_hi)


def base_rows(cs):
    """Rows of 2^P·(cos(j d) + 2), 2^P·(sin(j d) + 2), j < 2^len(cs), from the enclosures of
    cos, sin of 2^i·d."""
    Cl = Ch = 3 << P
    Sl = Sh = 2 << P
    n = 1
    two = 2 << P
    for c in cs:
        cL, cH, sL, sH = c
        # C' + 2 = Cr c - Sr s + (2 - 2c + 2s); S' + 2 = Sr c + Cr s + (2 - 2c - 2s)
        kC = (two - 2 * cH + 2 * sL, two - 2 * cL + 2 * sH)
        kS = (two - 2 * cH - 2 * sH, two - 2 * cL - 2 * sL)
        (al, bl), (ah, bh) = lin([(Cl, Ch), (Sl, Sh)], [(cL, cH), (-sH, -sL)], kC, n)
        assert row_ge(al, bl, P + 7, n) and row_ge(ah, bh, P + 7, n), "borrow C"
        nCl, nCh = al - bl, ah - bh
        (al, bl), (ah, bh) = lin([(Sl, Sh), (Cl, Ch)], [(cL, cH), (sL, sH)], kS, n)
        assert row_ge(al, bl, P + 7, n) and row_ge(ah, bh, P + 7, n), "borrow S"
        nSl, nSh = al - bl, ah - bh
        Cl, Ch = Cl + (nCl << (W * n)), Ch + (nCh << (W * n))
        Sl, Sh = Sl + (nSl << (W * n)), Sh + (nSh << (W * n))
        n *= 2
    for r in (Cl, Ch, Sl, Sh):
        assert small(r, P + 2, n), "row"
    return Cl, Ch, Sl, Sh


def rgeo(x, ds, j, p=P):
    """`rgeoS`: x rotated by the d_i of the set bits i of j."""
    for c in ds:
        if j % 2 == 1:
            x = rot(x, c, p)
        j //= 2
    return x


def lane_at(cs, ds, x0, j, p=P):
    """`laneAt`."""
    L_ = len(cs)
    return rgeo(rgeo(x0, ds, j >> L_, p), cs, j & ((1 << L_) - 1), p)


def val(q, fn):
    """`SinCfg.val`."""
    return (q[0], q[1]) if fn == "cos" else (q[2], q[3])


def sep_one(H, q, lo, hi):
    """`sepOne`."""
    mg = 25 * hi // (1 << 54) + 1 + H   # `hiMg`
    s = q - 23
    if not (q >= 26 and (1 << q) + mg <= lo):
        return False
    if hi + mg < 1 << (q + 1) and mg < 1 << (s - 1) and \
            (lo + (1 << (s - 1)) - 1 - mg) >> s == (hi + mg + (1 << (s - 1))) >> s:
        return True
    # `sepTop`: rounds to 2^(q+1)
    return ((1 << 25) - 1) * (1 << s) + 2 * mg < 2 * lo and hi + mg < ((1 << 24) + 1) * (1 << s)


def lane_q(cs, ds, x0, j, fn, H):
    """The binade q with which `laneSin` passes lane j, or None."""
    lo, hi = val(lane_at(cs, ds, x0, j), fn)
    if lo <= 0:
        if hi >= 0:
            return None
        lo, hi = -hi, -lo
    q = lo.bit_length() - 1
    return q if sep_one(H, q, lo, hi) else None


def hard_ok(fn, E, J, y, p=400):
    """`hardSin` at p bits: lane J of the binade E rounds to the word y."""
    cs = [trig2(E - 150 + i, p) for i in range(L)]
    ds = [trig2(E - 134 + i, p) for i in range(23 - L)]
    lo, hi = val(lane_at(cs, ds, trig2(E - 127, p), J, p), fn)
    Ey, M = (y >> 23) & 255, y & ((1 << 23) - 1)
    if not (y < 1 << 32 and 3 <= Ey < 255 and p + Ey >= 152):
        return False
    u = 1 << (p + Ey - 151)
    if y >> 31:
        lo, hi = -hi, -lo
    if M == 0:      # `hardIn`: below 2^23·2u the ulp halves
        return ((1 << 25) - 1) * u < 2 * lo and hi < ((1 << 24) + 1) * u
    N = (1 << 23) + M
    return (2 * N - 1) * u < lo and hi < (2 * N + 1) * u


def fn_scalars(q, fn):
    """The scalars (a, b) of v = a·cos(j d) + b·sin(j d), from the enclosures q of the block start."""
    if fn == "sin":
        return (q[2], q[3], q[0], q[1])
    return (q[0], q[1], -q[3], -q[2])


def lanes(rows, st):
    """The lanes u = v + 16 of a block: (lo, hi)."""
    Cl, Ch, Sl, Sh = rows
    aL, aH, bL, bH = st
    two = 2 << P
    c0 = (K0 - 2 * aH - 2 * bH, K0 - 2 * aL - 2 * bL)
    (pl, nl), (ph, nh) = lin([(Cl, Ch), (Sl, Sh)], [(aL, aH), (bL, bH)], c0)
    # c0 >= 12, the negative parts below 4·(|a| + |b|) <= 8 + eps
    return pl - nl, ph - nh


def nz_lanes(x, w=W):
    out = []
    while x:
        lb = (x & -x).bit_length() - 1
        out.append(lb // w)
        x &= ~(((1 << w) - 1) << (w * (lb // w)))
    return out


def band_bits(lo, hi, q, q1, G=P + 7):
    """`bandB`: bit 0 of the lanes with 2^q <= |v| < 2^q1."""
    m1 = ON
    return ((ge_bits(lo, K0 + (1 << q), G) & (m1 ^ ge_bits(hi, K0 + (1 << q1), G)))
            | ((m1 ^ ge_bits(hi, K0 + 1 - (1 << q), G)) & ge_bits(lo, K0 + 1 - (1 << q1), G)))


def band_mg(H, q1):
    """`bandMg`."""
    return 25 * (1 << q1) // (1 << 54) + 1 + H


def flags_pt(s, lo, hi, mg):
    """`flagsC` with the points of the grid 2^s: lanes whose [lo - mg, hi + mg] holds a multiple."""
    a = ((lo + ON * ((1 << s) - 1) - ON * mg) >> s) & mask(W - s)
    b = ((hi + ON * mg + ON * (1 << s)) >> s) & mask(W - s)
    return a ^ b


def block_flags(lo, hi, qs0, H):
    """`bandsOK`: the lanes flagged by the bands qs (decreasing exponents of 2^P·|v|), and the lanes no
    band covers, as whole lanes."""
    full = (1 << W) - 1
    flags = 0
    cov = 0
    q1, qs = qs0[0], qs0[1:]
    assert q1 <= P + 1
    for q in qs:
        assert q < q1 and q >= 26
        bb = band_bits(lo, hi, q, q1)
        s = q - 25
        mg = band_mg(H, q1)
        assert mg < 1 << (s - 1)
        flags |= flags_pt(s, lo, hi, mg) & (bb * full)
        cov |= bb
        q1 = q
    return flags | ((ON ^ cov) * full)


def h_bound(e):
    """`H`: 2^P·h over the binade, h = x·2^-80 below 2^20, 2^-90 from 2^20."""
    return (1 << (P + e + 1 - 80)) if e + 1 <= 20 else (1 << (P - 90))


def region(e, fn="sin"):
    d = e - 23
    cs = [trig2(d + i) for i in range(L)]
    ds = [trig2(d + L + i) for i in range(23 - L)]
    return dict(e=e, fn=fn, cs=cs, ds=ds, x0=trig2(e), nb=1 << (23 - L))


def bands(lo, hi, delta):
    """The top q' and bands of `delta` binades, from the largest |v| of the block down to the
    smallest."""
    us = _unpack(lo)
    vs = [abs(x - K0) for x in us] + [abs(x - K0) for x in _unpack(hi)]
    qmax = min(max(vs).bit_length(), P + 1)
    qmin = max(min(vs).bit_length() - 1, 26)
    qs = list(range(qmax - 1, qmin - 1, -delta))
    if qs[-1] > qmin:
        qs.append(max(qs[-1] - delta, qmin))
    return [qmax] + qs


def simulate(d, delta=4, verbose=False):
    import time
    t0 = time.time()
    rows = base_rows(d["cs"])
    bad = []
    npass = 0
    for b in range(d["nb"]):
        st = fn_scalars(rgeo(d["x0"], d["ds"], b), d["fn"])
        lo, hi = lanes(rows, st)
        assert small(lo, P + 5) and small(hi, P + 5)
        qs = bands(lo, hi, delta)
        npass += len(qs) - 1
        f = block_flags(lo, hi, qs, h_bound(d["e"]))
        bad += [(b, j) for j in nz_lanes(f)]
    if verbose:
        print(f"e={d['e']} {d['fn']}: {len(bad)} flagged, {npass / d['nb']:.2f} passes/block, {time.time() - t0:.1f}s")
    return bad


def _unpack(row, n=N):
    B = W // 8
    bs = row.to_bytes(B * n, "little")
    return [int.from_bytes(bs[i * B:(i + 1) * B], "little") for i in range(n)]


if __name__ == "__main__":
    import sys
    delta = int(sys.argv[1])
    for e in [int(a) for a in sys.argv[2:]]:
        for fn in ("sin", "cos"):
            simulate(region(e, fn), delta, verbose=True)
