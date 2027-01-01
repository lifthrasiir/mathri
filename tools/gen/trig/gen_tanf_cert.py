#!/usr/bin/env python3
"""Writes the certificates of the binary32 tan TMD proof (`Mathri.TMD.tanf_tmd_proved`).

Lane J of the binade E (115 ≤ E ≤ 254) is x = (2^23 + J)·d, d = 2^(E-150). Its phase on the side
σ = ±1 is ψ = σ·x mod π; a lane with ψ < π/2 on side + has tan x ≥ 0, on side - tan x ≤ 0. The
points (J, n) with ψ = σ·((2^23 + J)·d - n·π) form a lattice of covolume π. Each side is cut into
bands of ψ; a band takes one shape, a basis v_i = (m_i, k_i) of the lattice with δ_i = σ·(m_i·d -
k_i·π) > 0 reduced for the band, and the tiles {base + a·v1 + b·v2, a < A, b < 2^LB} that meet it.
The kernel checks each tile as one block (`Mathri.LaneGeo.tfTile`, mirrored by tools/gen/common/lanetanf.py),
the lanes no tile holds one by one, and that the tiles and those lanes cover the binade (a bitmap).

With --cell it writes instead the certificates of the cell axiom of the binary32 tan CellPoly
program (`Mathri.TMD.tanf_cell_proved`): the same tiles and lanes alone, checked against the 25-bit
grid with the margin 2^-47·|tan x|, the inputs the axiom lists (`tanfCellNear`) in place of the hard
cases, into Mathri/Tan/F32/CR/CellPoly/TMDCert/E{E}.lean, one module per binade, the listed inputs
computed alone into TMDCert/Near{k}.lean, and the index TMDCert.lean.

Results are cached in .lake/gen_tanf_cert/ (--cell: .lake/gen_tanf_cell_cert/). GEN_TANF_OUT
replaces the root the modules are written under (to compare a regeneration with the tree).

Usage: python tools/gen/trig/gen_tanf_cert.py [--cell] [E ...]
"""
import json
import math
import os
import re
import sys
import time
from fractions import Fraction
from multiprocessing import Pool

import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
import lanesin as S  # noqa: E402
import lanetanf as T  # noqa: E402
from lanetan import TANQ  # noqa: E402
from leanmod import as_module

# The lemmas and data these modules use only themselves (see `as_module`).
PRIVATE = r't_c\d+_\d+|tiles_ok|lone_ok|cover|hard_ok|r_[0-9a-f]{8}|c\d+_\d+|s\d+|cs|sts|lone'

ROOT = os.path.abspath(os.path.join(__file__, '../../../..'))
OUT = os.environ.get("GEN_TANF_OUT", ROOT)
CELL = "--cell" in sys.argv[1:]
CACHE = os.path.join(ROOT, ".lake", "gen_tanf_cell_cert" if CELL else "gen_tanf_cert")
NJOBS = int(os.environ.get("NJOBS", "14"))
N = 1 << 23

F = 640                     # bits of the fixed point of the planning


def _atan_inv(x, prec):
    s = t = (1 << prec) // x
    x2, n, sg = x * x, 1, -1
    while t:
        t //= x2
        n += 2
        s += sg * (t // n)
        sg = -sg
    return s


PI_F = (4 * (4 * _atan_inv(5, F + 32) - _atan_inv(239, F + 32))) >> 32
PI = math.pi

# cost model of the kernel (seconds): per tile, and per lane and row operation
C_TILE = 8e-3
C_LANE_OP = 4e-8
CHUNK = 15_000_000           # lane-row operations per kernel check (its memory)
C_TILE_OPS = 30_000          # the lane-row operations a tile's fixed cost is worth
NSTEP = 3                    # steps between tiles per shape


def d_f(E):
    return 1 << (E - 150 + F)


def psi_f(E, J, sg):
    """ψ·2^F of lane J on side sg, and its n."""
    x = (N + J) * d_f(E)
    if sg > 0:
        n = x // PI_F
        return x - n * PI_F, n
    n = -((-x) // PI_F)
    return n * PI_F - x, n


def delta_f(E, v, sg):
    m, k = v
    return sg * (m * d_f(E) - k * PI_F)


# --- the series -------------------------------------------------------------------------------------

def q_eval(n, t):
    return sum(c * t ** i for i, c in enumerate(TANQ[n]))


def need_dn(T_lo, T_hi, U, bits=56):
    """The fewest powers with the remainder of the series below T_lo·2^-bits."""
    Th, Uf = Fraction(T_hi), Fraction(U)
    if 2 * Th * Uf >= 1:
        return None
    Tb = (Th + 2 * Uf) / (1 - 2 * Th * Uf)
    for D in range(1, 17):
        r = q_eval(D + 1, Tb) / math.factorial(D + 1) * Uf ** (D + 1)
        if r <= Fraction(T_lo) / 2 ** bits:
            return D
    return None


# --- shapes ----------------------------------------------------------------------------------------------

def gauss(E, sg, gU, Jmax):
    """A reduced basis of the lattice under (m/Jmax)^2 + (δ/U)^2, U = 2^-gU."""
    dF = d_f(E)

    def vec(v):
        return (v[0] << (F - gU), (v[0] * dF - v[1] * PI_F) * Jmax)

    def q(v):
        a, b = vec(v)
        return a * a + b * b

    def dot(v, w):
        a, b = vec(v)
        c, d = vec(w)
        return a * c + b * d

    a, b = (1, 0), (0, 1)
    if q(a) > q(b):
        a, b = b, a
    while True:
        qa = q(a)
        n = (2 * dot(a, b) + qa) // (2 * qa)
        b = (b[0] - n * a[0], b[1] - n * a[1])
        if q(b) >= qa:
            return a, b
        a, b = b, a


def orient(E, sg, v):
    return v if delta_f(E, v, sg) > 0 else (-v[0], -v[1])


def a_max(Dn):
    """The most lanes along v1 for Dn powers: the rows over a are exact to about 2^-KA·A^Dn."""
    A = 1 << T.KA
    while A > 1 and ((1 << T.ceil_log2(A)) - 1) ** Dn >= 1 << min(T.KA + 4, T.W - 1):
        A = (1 << T.ceil_log2(A)) >> 1 if A & (A - 1) else A >> 1
    return A


def best_dims(E, sg, gU, v1, v2, Dn, Jcap, Amax=1 << 12, LBmax=15, mmax=1 << 15):
    """(A, LB) with the most lanes, (A-1)·δ1 + (B-1)·δ2 ≤ U·(1 - 2^-20), J-extent ≤ Jcap."""
    d1, d2 = delta_f(E, v1, sg), delta_f(E, v2, sg)
    if d1 <= 0 or d2 <= 0:
        return None
    Uf = (1 << (F - gU)) - (1 << (F - gU - 20))
    best = None
    for LB in range(0, LBmax + 1):
        B = 1 << LB
        rem = Uf - (B - 1) * d2
        if rem < 0:
            break
        A = min(rem // d1 + 1, Amax, mmax >> LB)
        A = min(A, a_max(Dn))
        if A < 1:
            continue
        m1, m2 = v1[0], v2[0]
        ext = abs(m1) * (A - 1) + abs(m2) * (B - 1) if m1 * m2 < 0 else abs(m1 * (A - 1) + m2 * (B - 1))
        while ext > Jcap and A > 1:
            A -= 1
            ext = abs(m1) * (A - 1) + abs(m2) * (B - 1) if m1 * m2 < 0 else abs(m1 * (A - 1) + m2 * (B - 1))
        if ext > Jcap:
            continue
        if best is None or A * B > best[0] * (1 << best[1]):
            best = (A, LB)
    return best


def choose_shape(E, sg, gU, Dn, band_lanes):
    """The basis and dimensions with the fewest estimated tiles."""
    best = None
    for jf in (1, 2, 4, 8, 16, 64, 256):
        Jmax = N // jf
        a, b = gauss(E, sg, gU, Jmax)
        cands = [a, b, (a[0] + b[0], a[1] + b[1]), (a[0] - b[0], a[1] - b[1])]
        for i in range(len(cands)):
            for j in range(len(cands)):
                v1, v2 = orient(E, sg, cands[i]), orient(E, sg, cands[j])
                if v1[0] * v2[1] - v2[0] * v1[1] not in (1, -1):
                    continue
                if max(abs(v1[0]), abs(v2[0])) >= 1 << 25:
                    continue
                for Jcap in (N, N // 2, N // 4):
                    dims = best_dims(E, sg, gU, v1, v2, Dn, Jcap)
                    if dims is None:
                        continue
                    A, LB = dims
                    lanes = A << LB
                    # tiles: the band over the lanes of a tile, plus the edges
                    ext = Jcap
                    est = band_lanes / lanes * (1 + 0.5 * lanes / max(band_lanes, 1)) + 1
                    if best is None or est < best[0]:
                        best = (est, v1, v2, A, LB)
    return best


# --- bands -------------------------------------------------------------------------------------------------

def bands_of(E):
    """The bands (ψa, ψb, gU, Dn) of a side, by the cost model; ψ below the first and above the last
    are left to lanes alone."""
    out = []
    psi_lo = 2.0 ** -24 * 8 if E > 127 else max(2.0 ** (E - 127), 2.0 ** -24 * 8)
    # near zero: U ≤ ψa/2
    edges = []
    p = psi_lo
    while p < math.pi / 4:
        edges.append(p)
        p *= 2
    eps = math.pi / 4
    while eps > 2.0 ** -22:
        edges.append(math.pi / 2 - eps)
        eps /= 2
    edges = sorted(set(e for e in edges if e < math.pi / 2))
    for a, b in zip(edges, edges[1:]):
        lanes = N * (b - a) / PI
        best = None
        for g in range(2, 10):
            gU = 1
            while True:
                U = 2.0 ** -gU
                top = b + U
                if top < math.pi / 2 and U <= a / 2 and math.tan(top) * U <= 2.0 ** -g:
                    break
                gU += 1
                if gU > 60:
                    break
            if gU > 60:
                continue
            U = 2.0 ** -gU
            Dn = need_dn(math.tan(max(a - U, a / 2)), math.tan(b + U), U)
            if Dn is None:
                continue
            per_tile = N * U / PI * 0.3      # a rough fill of a tile
            tiles = max(lanes / max(per_tile, 1), 1)
            cost = tiles * C_TILE + lanes * 1.4 * (2 * Dn + 35) * C_LANE_OP
            if best is None or cost < best[0]:
                best = (cost, gU, Dn)
        if best is None:
            continue
        out.append((a, b, best[1], best[2]))
    return out


# --- tiles of a band -----------------------------------------------------------------------------------------

def band_tiles(E, sg, a, b, v1, v2, A, LB):
    """The tiles (s, t) of the band [a, b) of ψ: lattice coordinates of their bases."""
    B = 1 << LB
    psi0, _ = psi_f(E, 0, sg)
    d1, d2 = delta_f(E, v1, sg), delta_f(E, v2, sg)
    m1, m2 = v1[0], v2[0]
    aF, bF = int(a * 2 ** F), int(b * 2 ** F)
    # corners: J in {0, N}, ψ in {a, b}: s·m1 + t·m2 = J, s·d1 + t·d2 = ψ - ψ0
    det = Fraction(m1 * d2 - m2 * d1)
    ts = []
    for J in (0, N):
        for ps in (aF, bF):
            r = ps - psi0
            ts.append(Fraction(m1 * r - d1 * J) / det)
    t0, t1 = math.floor(min(ts)), math.ceil(max(ts))

    def srange(t):
        # J: 0 ≤ s m1 + t m2 < N ; ψ: aF ≤ ψ0 + s d1 + t d2 < bF
        j0, j1 = Fraction(-t * m2, m1), Fraction(N - t * m2, m1)
        p0, p1 = Fraction(aF - psi0 - t * d2, d1), Fraction(bF - psi0 - t * d2, d1)
        return max(min(j0, j1), p0), min(max(j0, j1), p1)

    tiles = []
    for Tb in range(t0 // B - 1, t1 // B + 2):
        ta, tb = Tb * B, Tb * B + B - 1
        pts = [ta, tb]
        # crossings of the lower and upper bounds inside [ta, tb]
        lo_s, hi_s = None, None
        for t in pts:
            l, h = srange(t)
            lo_s = l if lo_s is None else min(lo_s, l)
            hi_s = h if hi_s is None else max(hi_s, h)
        for t in range(ta, tb + 1, max(1, B // 4)):
            l, h = srange(t)
            lo_s, hi_s = min(lo_s, l), max(hi_s, h)
        if lo_s > hi_s:
            continue
        for Sb in range(math.floor(lo_s) // A, math.floor(hi_s) // A + 1):
            tiles.append((Sb * A, Tb * B))
    return tiles


def tile_lanes(s, Jb):
    """The lanes J of a tile at J_b in range, as a list."""
    out = []
    for b in range(1 << s.LB):
        for a in range(s.A):
            J = Jb + a * s.m1 + b * s.m2
            if 0 <= J < N:
                out.append(J)
    return out


# --- a binade --------------------------------------------------------------------------------------------------

def delta_bounds(E, ch, sg, v):
    """(dl, dh), dl < 2^GX·δ < dh, as `tfDelta` checks them."""
    c = delta_f(E, v, sg) >> (F - T.GX)
    for slack in (1 << 8, 1 << 30, 1 << 60):
        dl, dh = c - slack, c + slack + 1
        if T.tf_delta(ch, sg * v[0], dl, dh):
            return dl, dh
    raise ValueError(f"no bounds for δ (E = {E}, v = {v})")


def strip_dims(U, d, Dn, room):
    """(A, LB) of a strip of A·2^LB lanes, (A·2^LB - 1)·d ≤ U·(1 - 2^-20), at most `room` lanes."""
    A = max(1, min(a_max(Dn), 1 << 12, int(U * (1 - 2.0 ** -20) / d) + 1, room))
    LB = 0
    while LB < 15 and (A << (LB + 1)) <= room and (A << (LB + 1)) - 1 <= U * (1 - 2.0 ** -20) / d \
            and A << (LB + 1) <= 1 << 15:
        LB += 1
    return A, LB


def plan_1d(E, verbose=False):
    """The plan of a binade below 2: x < π, ψ = x below π/2 and π - x above, tiles of consecutive
    lanes (m1 = ±1, m2 = ±A)."""
    ch = T.tf_chain(E)
    d = 2.0 ** (E - 150)
    half = PI / 2
    Jh = min(N, max(0, math.ceil(half / d) - N))        # the first lane above π/2
    groups = {}
    J = 0
    while J < N:
        sg = 1 if J < Jh else -1
        room = (Jh if sg > 0 else N) - J
        x0 = (N + J) * d
        best = None
        for gU in range(1, 64):
            U = 2.0 ** -gU
            if U > 1 / 64:
                continue
            if sg > 0:
                pa, pb = x0, x0 + U
            else:
                xe = (N + J + room - 1) * d          # the strip's lanes stay above π/2
                pa, pb = PI - min(xe, x0 + U), PI - x0
            if pb + U >= half or pa <= 0:
                continue
            Dn = need_dn(math.tan(pa), math.tan(pb + U), U)
            if Dn is None:
                continue
            A, LB = strip_dims(U, d, Dn, room)
            L = A << LB
            cost = (C_TILE + L * (2 * Dn + 35) * C_LANE_OP) / L
            if best is None or cost < best[0]:
                best = (cost, gU, Dn, A, LB)
        if best is None:
            J += 1                                  # left to the lanes alone
            continue
        _, gU, Dn, A, LB = best
        L = A << LB
        Jb = J if sg > 0 else J + L - 1
        groups.setdefault((sg, gU, Dn, A, LB), []).append(Jb)
        J += L
    out = []
    for (sg, gU, Dn, A, LB), bases in groups.items():
        m1 = 1 if sg > 0 else -1
        d1l, d1h = delta_bounds(E, ch, sg, (m1, 0))
        d2l, d2h = delta_bounds(E, ch, sg, (m1 * A, 0))
        s = T.Shape(m1, m1 * A, sg < 0, A, LB, gU, d1l, d1h, d2l, d2h, Dn)
        assert T.tf_shape_ok(s), s.key()
        if verbose:
            print(f"  side {sg:+d} gU={gU} Dn={Dn} A={A} B={1 << LB} tiles={len(bases)}")
        out.append((s, bases))
    return out


def plan(E, verbose=False):
    """The shapes and tile bases of a binade: [(Shape, [J_b])]."""
    if E <= 127:
        return plan_1d(E, verbose)
    ch = T.tf_chain(E)
    out = []
    for sg in (1, -1):
        for (a, b, gU, Dn) in bands_of(E):
            lanes = N * (b - a) / PI
            best = choose_shape(E, sg, gU, Dn, lanes)
            if best is None:
                if verbose:
                    print(f"  no shape for band {a:.3e}..{b:.3e}")
                continue
            _, v1, v2, A, LB = best
            d1l, d1h = delta_bounds(E, ch, sg, v1)
            d2l, d2h = delta_bounds(E, ch, sg, v2)
            s = T.Shape(v1[0], v2[0], sg < 0, A, LB, gU, d1l, d1h, d2l, d2h, Dn)
            assert T.tf_shape_ok(s), s.key()
            bases = []
            for (st, tt) in band_tiles(E, sg, a, b, v1, v2, A, LB):
                Jb = st * v1[0] + tt * v2[0]
                if not (-(1 << 23) <= Jb < 3 << 23):
                    continue
                pos = Jb + T.tf_zbase(s)
                lo_j, hi_j = pos, pos + abs(v1[0]) * (A - 1) + abs(v2[0]) * ((1 << LB) - 1)
                if hi_j < 0 or lo_j >= N:
                    continue
                bases.append(Jb)
            if verbose:
                print(f"  side {sg:+d} [{a:.3e},{b:.3e}) gU={gU} Dn={Dn} v1={v1} v2={v2} A={A} B={1 << LB} "
                      f"tiles={len(bases)} lanes/tile={A << LB}")
            out.append((s, bases))
    return out


def tile_steps(bases):
    """The steps of a shape: the most frequent differences of consecutive tiles."""
    from collections import Counter
    c = Counter(b - a for a, b in zip(bases, bases[1:]) if 0 < abs(b - a) < 1 << 25)
    return [d for d, _ in c.most_common(NSTEP)]


def simulate(E, pl, verbose=False):
    """Run every tile as the kernel will: [(Shape, [chunk])], a chunk a list of tiles
    (J_b, i, ks), i the step from the previous tile (0: afresh), the shape's steps in `s.steps`;
    the lanes alone, and the time."""
    ch = T.tf_chain(E)
    res = []
    cover = 0
    t0 = time.time()
    trow = ttile = 0.0
    for s, bases in pl:
        ta = time.time()
        rows = T.tf_rows(s)
        trow += time.time() - ta
        assert rows is not None, ("rows", s.key())
        s.bw = T.rows_bw(s, rows)
        rows = (rows[0], s.bw)
        s.steps = tile_steps(bases)
        stq = [T.tf_step_q(ch, d) for d in s.steps]
        z = T.tf_z(s)
        zb = T.tf_zbase(s)
        chunks, cur, cost = [], [], 0
        c = s.m * (s.Dn + 12) + C_TILE_OPS
        ta = time.time()
        q, K0 = None, None
        for Jb in bases:
            K = N + Jb
            if cur and cost + c > CHUNK:
                chunks.append(cur)
                cur, cost = [], 0
            i = 0
            if cur and K - K0 in s.steps:
                i = s.steps.index(K - K0) + 1
                q = S.rot(q, stq[i - 1], T.P1)
            else:
                q = T.tf_at(ch, K)
            ks = T.tf_tile(E, s, rows, q, K, [], collect=True, cell=CELL)
            if ks is None:
                if verbose:
                    print("  tile fails", s.key()[:6], Jb)
                continue
            cur.append((Jb, i, ks))
            cost += c
            K0 = K
            cover |= z << (Jb + zb + T.BIAS)
        if cur:
            chunks.append(cur)
        ttile += time.time() - ta
        res.append((s, chunks))
    full = (1 << N) - 1
    miss = ~(cover >> T.BIAS) & full
    by = miss.to_bytes(N // 8, "little")
    lone = [8 * i + k for i, v in enumerate(by) if v for k in range(8) if v >> k & 1]
    if verbose:
        print(f"  rows {trow:.1f}s, tiles {ttile:.1f}s, lone {len(lone)}")
    return res, lone, time.time() - t0


# --- the certificate -----------------------------------------------------------------------------------

def hard_words():
    """The hard cases of the axiom, as {word: result}."""
    import re
    path = os.path.join(ROOT, "Mathri", "Tan", "F32", "CR", "TMD.lean")
    text = open(path, encoding="utf-8").read()
    body = text[text.index("\n-- BEGIN tanfHard"):text.index("\n-- END tanfHard")]
    return {int(a, 16): int(b, 16) for a, b in re.findall(r"\((0x[0-9a-f]+), (0x[0-9a-f]+)\)", body)}


def near_words():
    """The inputs the cell axiom lists, as {word: cell}."""
    path = os.path.join(ROOT, "Mathri", "Tan", "F32", "CR", "CellPoly", "TMD.lean")
    text = open(path, encoding="utf-8").read()
    body = text[text.index("\n-- BEGIN tanfCellNear"):text.index("\n-- END tanfCellNear")]
    return {int(a, 16): int(b) for a, b in re.findall(r"\((0x[0-9a-f]+), (\d+)\)", body)}


def hard_of(E):
    """The listed lanes of the binade: the hard cases, or (--cell) the inputs the cell axiom lists."""
    ws = near_words() if CELL else hard_words()
    return sorted(w & (N - 1) for w in ws if w >> 23 == E)


def lone_at(E, ch, J):
    return T.tf_lone_cell_at(ch, J) if CELL else T.tf_lone_at(E, ch, J)


def check_exc(E, res, lone):
    """The lanes the tiles list and the lanes alone pass `tfExc`/`tfLone` or are hard."""
    ch = T.tf_chain(E)
    hard = set(hard_of(E))
    bad = []
    for s, chunks in res:
        for Jb, _, ks in (t for ch_ in chunks for t in ch_):
            for j in ks:
                J = Jb + T.tf_off(s, j)
                if 0 <= J < N and J not in hard and not lone_at(E, ch, J):
                    bad.append(J)
    lone_ok = [J for J in lone if J not in hard]
    for J in lone_ok:
        if not lone_at(E, ch, J):
            bad.append(J)
    return bad, lone_ok


def lean_tiles(tiles):
    return "[" + ", ".join(f"({N + Jb}, {i}, [{', '.join(map(str, ks))}])" for Jb, i, ks in tiles) + "]"


MOD = "Mathri.Tan.F32.CR.CellPoly.TMDCert" if CELL else "Mathri.Tan.F32.CR.Cert"
CERT_DIR = ("Mathri", "Tan", "F32", "CR", "CellPoly", "TMDCert") if CELL else ("Mathri", "Tan", "F32", "CR", "Cert")


def emit_region(E, res, lone):
    """Mathri/Tan/F32/CR/Cert/E{E}.lean: the chunks of tiles, the lanes alone and the cover."""
    hard = hard_of(E)
    ns = f"{MOD}.E{E}"
    ntile = sum(len(c) for _, cks in res for c in cks)
    lines = [
        "/-",
        f"Generated by tools/gen/trig/gen_tanf_cert.py: the binade `E = {E}` of the binary32 `tan` "
        + ("cell" if CELL else "TMD") + " proof, the",
        f"lanes `x = (2^23 + J)·2^({E}-150)`: {ntile} tiles of {len(res)} shapes, {len(lone)} lanes alone.",
        "-/",
        "import Mathri.Tan.F32.CR.TMDRegions",
    ] + (["import Mathri.Tan.F32.CR.CellPoly.TMD"] if CELL else []) + [
        "",
        "open Mathri.LaneGeo Mathri.F32",
        "",
        "set_option maxRecDepth 100000",
        "",
        f"namespace {ns}",
        "",
        "/-- The enclosures at `2^i·d`. -/",
        f"def cs : List SQ := tfChain SinChainData.chain {E}",
        "",
        "/-- The inputs of the binade the cell axiom lists. -/" if CELL else "/-- The hard cases of the binade. -/",
        f"def hard : List ℕ := [{', '.join(map(str, hard))}]",
        "",
    ]
    names = []
    for i, (sh, cks) in enumerate(res):
        lines += [f"def s{i} : TfShape := {sh.lean()}", ""]
        steps = "[" + ", ".join(map(str, sh.steps)) + "]"
        for k, cur in enumerate(cks):
            names.append(f"c{i}_{k}")
            lines += [f"def c{i}_{k} : TfChunk := ⟨s{i}, {sh.bw}, {steps},", f"  {lean_tiles(cur)}⟩", ""]
    lines += ["/-- The chunks of tiles. -/",
              "def sts : List TfChunk := [" + ", ".join(names) + "]", "",
              "/-- The lanes alone (listed inputs included). -/" if CELL else "/-- The lanes alone (hard cases included). -/",
              f"def lone : List ℕ := [{', '.join(map(str, sorted(set(lone) | set(hard))))}]", ""]
    for nm in names:
        if CELL:
            lines.append(f"theorem t_{nm} : tfChunkOK {E} cs hard {nm} true = true := by decide +kernel")
        else:
            lines.append(f"theorem t_{nm} : tfChunkOK {E} cs hard {nm} = true := by decide +kernel")
    if CELL:
        lines += ["",
                  f"theorem tiles_ok : sts.all (fun c => tfChunkOK {E} cs hard c true) = true := by",
                  "  simp only [sts, List.all_cons, List.all_nil, Bool.and_true, " +
                  ", ".join(f"t_{nm}" for nm in names) + "]",
                  "",
                  "theorem lone_ok : lone.all (fun J => hard.contains J || tfLoneCell (tfAt cs (2 ^ 23 + J))) = true "
                  ":= by decide +kernel",
                  "",
                  "theorem cover : tfCoverOK sts lone = true := by decide +kernel",
                  "",
                  f"theorem hard_ok : hard.all (hardAt Mathri.TMD.tanfCellNear {E}) = true := by decide +kernel",
                  "",
                  "/-- **The binade**: every lane but the listed inputs lies with its margin inside a cell. -/",
                  f"theorem cell : ∀ J < 2 ^ 23, hardAt Mathri.TMD.tanfCellNear {E} J = false →",
                  f"    TfCellV |Real.tan (xOf {E} J)| :=",
                  "  tf_binade_cell (by norm_num) (by norm_num) tiles_ok lone_ok cover hard_ok",
                  "",
                  f"end {ns}", ""]
        return write_module(f"E{E}", lines)
    lines += ["",
              "theorem tiles_ok : sts.all (tfChunkOK " + str(E) + " cs hard) = true := by",
              "  simp only [sts, List.all_cons, List.all_nil, Bool.and_true, " +
              ", ".join(f"t_{nm}" for nm in names) + "]",
              "",
              f"theorem lone_ok : lone.all (fun J => hard.contains J || tfLone {E} J (tfAt cs (2 ^ 23 + J))) = true "
              ":= by decide +kernel",
              "",
              "theorem cover : tfCoverOK sts lone = true := by decide +kernel",
              "",
              f"theorem hard_ok : hard.all (hardAt Mathri.TMD.tanfHard {E}) = true := by decide +kernel",
              "",
              "/-- **The binade**: every lane but the axiom's hard cases is decided. -/",
              f"theorem good : ∀ J < 2 ^ 23, hardAt Mathri.TMD.tanfHard {E} J = false → TfGood (xOf {E} J) :=",
              "  tf_binade (by norm_num) (by norm_num) tiles_ok lone_ok cover hard_ok",
              "",
              f"end {ns}", ""]
    write_module(f"E{E}", lines)


def write_module(name, lines):
    """Writes the region `name` (`E{E}`) under the certificate directory."""
    path = os.path.join(OUT, *CERT_DIR, f"{name}.lean")
    os.makedirs(os.path.dirname(path), exist_ok=True)
    open(path, "w", encoding="utf-8", newline="\n").write(as_module("\n".join(lines), private=PRIVATE))


def emit_hard():
    """Mathri/Tan/F32/CR/Cert/Hard.lean: each hard case of the axiom, its lane alone at 200 bits."""
    hw = hard_words()
    lines = [
        "/-",
        "Generated by tools/gen/trig/gen_tanf_cert.py: the hard cases of the binary32 `tan` TMD proof, each lane",
        "computed alone (`tfHard`) within less than half an ulp of the value of its word.",
        "-/",
        "import Mathri.Tan.F32.CR.TMDRegions",
        "",
        "open Mathri.LaneGeo Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange",
        "",
        "set_option maxRecDepth 100000",
        "",
        f"namespace {MOD}.Hard",
        "",
    ]
    chs = {}
    for w, y in sorted(hw.items()):
        E, J = w >> 23, w & (N - 1)
        if E not in chs:
            chs[E] = T.tf_chain(E)
        if not T.tf_hard(chs[E], J, y):
            raise RuntimeError(f"hard case {w:#x} fails tfHard")
        lines += [
            f"/-- `tan` of `{w:#010x}` rounds to `{y:#010x}`. -/",
            f"theorem r_{w:08x} : Model.roundAt fmt (Real.tan (val (ExecFloat.Binary.ofNatBits {w:#010x} : "
            "Binary32))) =",
            f"    val (ExecFloat.Binary.ofNatBits {y:#010x} : Binary32) :=",
            f"  tf_hard_of (E := {E}) (J := {J}) (by norm_num) (by norm_num) (by norm_num) (by norm_num)",
            "    (by decide +kernel)",
            ""]
    names = [f"r_{w:08x}" for w in sorted(hw)]
    rows = ["  " + ", ".join(names[i:i + 4]) for i in range(0, len(names), 4)]
    lines += [
        "/-- **The hard cases.** -/",
        "theorem hard : ∀ p ∈ Mathri.TMD.tanfHard, Model.roundAt fmt (Real.tan (val (ExecFloat.Binary.ofNatBits p.1 :",
        "    Binary32))) = val (ExecFloat.Binary.ofNatBits p.2 : Binary32) := by",
        "  simp only [Mathri.TMD.tanfHard, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,",
        "    implies_true, and_true]",
        "  exact ⟨",
        ",\n".join(rows) + "⟩",
        "",
        f"end {MOD}.Hard", ""]
    path = os.path.join(OUT, "Mathri", "Tan", "F32", "CR", "Cert", "Hard.lean")
    open(path, "w", encoding="utf-8", newline="\n").write(as_module("\n".join(lines), private=PRIVATE))


def emit_index():
    """Mathri/Tan/F32/CR/Cert.lean: every binade and the hard cases."""
    es = list(range(115, 255))
    goods = [f"E{E}.good" for E in es]
    rows = ["  " + ", ".join(goods[i:i + 6]) for i in range(0, len(goods), 6)]
    lines = ["/-",
             "Generated by tools/gen/trig/gen_tanf_cert.py: every binade of the binary32 `tan` TMD proof, and its hard cases.",
             "-/"]
    lines += ["import Mathri.F32.SinCover", "import Mathri.Tan.F32.CR.TMD", "import Mathri.Tan.F32.CR.TMDGood"]
    lines += [f"import {MOD}.E{E}" for E in es]
    lines += [f"import {MOD}.Hard", "",
              "open Mathri.LaneGeo Mathri.F32", "",
              f"namespace {MOD}", "",
              "/-- **Every binade.** -/",
              "theorem regions : ∀ E, 115 ≤ E → E ≤ 254 → ∀ J < 2 ^ 23,",
              "    hardAt Mathri.TMD.tanfHard E J = false → TfGood (xOf E J) := by",
              "  intro E h1 h2",
              "  interval_cases E",
              "  exacts [",
              ",\n".join(rows) + "]",
              "",
              f"end {MOD}", ""]
    path = os.path.join(OUT, "Mathri", "Tan", "F32", "CR", "Cert.lean")
    open(path, "w", encoding="utf-8", newline="\n").write(
        as_module("\n".join(lines), private=PRIVATE, private_imports=rf"{re.escape(MOD)}\..*"))


NEAR_PART = 100              # listed inputs per module


def tf_near(q, n):
    """`tfNearOK`: the enclosure of 2^(P+64)·|tan x| lies strictly inside the cell n."""
    r = T.tf_tan_raw(q)
    if r is None:
        return False
    t, e, a = r[1], n >> 24, (1 << 24) + (n & ((1 << 24) - 1))
    return n >= 1 << 24 and e >= 23 and a << (e - 23) < t[0] and t[1] < (a + 1) << (e - 23)


def near_type(w, n):
    v = f"|Real.tan (val (ExecFloat.Binary.ofNatBits {w:#010x} : Binary32))|"
    return f"g25 {n} < {v} ∧\n    {v} < g25 ({n} + 1)"


def emit_near_cell():
    """Mathri/Tan/F32/CR/CellPoly/TMDCert/Near{k}.lean: each listed input, its lane alone at 200
    bits strictly inside its cell. Returns the module count."""
    nw = sorted(near_words().items())
    chs = {}
    parts = [nw[i:i + NEAR_PART] for i in range(0, len(nw), NEAR_PART)]
    for k, part in enumerate(parts):
        lines = [
            "/-",
            "Generated by tools/gen/trig/gen_tanf_cert.py: inputs the binary32 `tan` cell axiom lists, each lane",
            "computed alone (`tfNearOK`) strictly inside its cell.",
            "-/",
            "import Mathri.Tan.F32.CR.CellPoly.TMDRegions",
            "",
            "open Mathri.LaneGeo Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange",
            "",
            f"namespace {MOD}.Near{k}",
            "",
        ]
        for w, n in part:
            E, J = w >> 23, w & (N - 1)
            if not 115 <= E <= 254:
                raise RuntimeError(f"listed input {w:#x} outside the binades")
            if E not in chs:
                chs[E] = T.tf_chain(E)
            if not tf_near(T.tf_at(chs[E], N + J), n):
                raise RuntimeError(f"listed input {w:#x} fails tfNearOK")
            lines += [
                f"theorem n_{w:08x} : {near_type(w, n)} :=",
                f"  tf_near_of (E := {E}) (J := {J}) (by norm_num) (by norm_num) (by norm_num) (by norm_num)",
                "    (by decide +kernel)",
                ""]
        lines += [f"end {MOD}.Near{k}", ""]
        write_module(f"Near{k}", lines)
    return len(parts)


def emit_index_cell(nparts):
    """Mathri/Tan/F32/CR/CellPoly/TMDCert.lean: every binade and listed input of the cell proof."""
    es = list(range(115, 255))
    cells = [f"E{E}.cell" for E in es]
    rows = ["  " + ", ".join(cells[i:i + 6]) for i in range(0, len(cells), 6)]
    nw = sorted(near_words().items())
    names = [f"Near{i // NEAR_PART}.n_{w:08x}" for i, (w, _) in enumerate(nw)]
    nrows = ["  " + ", ".join(names[i:i + 4]) for i in range(0, len(names), 4)]
    lines = ["/-",
             "Generated by tools/gen/trig/gen_tanf_cert.py: every binade and listed input of the binary32 `tan`",
             "cell proof.",
             "-/"]
    lines += ["import Mathri.F32.SinCover", "import Mathri.Tan.F32.CR.CellPoly.TMD",
              "import Mathri.Tan.F32.CR.TMDGood"]
    lines += [f"import {MOD}.E{E}" for E in es]
    lines += [f"import {MOD}.Near{k}" for k in range(nparts)]
    lines += ["",
              "open Mathri.LaneGeo Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange", "",
              f"namespace {MOD}", "",
              "/-- **Every binade.** -/",
              "theorem regions : ∀ E, 115 ≤ E → E ≤ 254 → ∀ J < 2 ^ 23,",
              "    hardAt Mathri.TMD.tanfCellNear E J = false → TfCellV |Real.tan (xOf E J)| := by",
              "  intro E h1 h2",
              "  interval_cases E",
              "  exacts [",
              ",\n".join(rows) + "]",
              "",
              "set_option maxRecDepth 100000 in",
              "/-- **The listed inputs.** -/",
              "theorem near : ∀ p ∈ Mathri.TMD.tanfCellNear,",
              "    g25 p.2 < |Real.tan (val (ExecFloat.Binary.ofNatBits p.1 : Binary32))| ∧",
              "    |Real.tan (val (ExecFloat.Binary.ofNatBits p.1 : Binary32))| < g25 (p.2 + 1) := by",
              "  simp only [Mathri.TMD.tanfCellNear, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,",
              "    implies_true, and_true]",
              "  exact ⟨",
              ",\n".join(nrows) + "⟩",
              "",
              f"end {MOD}", ""]
    path = os.path.join(OUT, *CERT_DIR[:-1], "TMDCert.lean")
    open(path, "w", encoding="utf-8", newline="\n").write(
        as_module("\n".join(lines), private=PRIVATE, private_imports=rf"{re.escape(MOD)}\..*"))


def emit_proof_cell():
    """Mathri/Tan/F32/CR/CellPoly/TMDProof.lean: the statement of the cell axiom, proved."""
    lines = [
        "/-",
        "Generated by tools/gen/trig/gen_tanf_cert.py --cell: the statement of the axiom `Mathri.TMD.tanf_cell`,",
        "proved in the kernel (`tanf_cell_proved`): a finite binary32 `x ≥ 2^-12` is a lane of the binade",
        f"of its exponent field (`{MOD}.regions`), or a listed input",
        f"(`{MOD}.near`), assembled by `Mathri.F32.tanf_cell_of_regions`.",
        "",
        "The default build keeps the axiom: the certificates take hours of kernel time. The optional target",
        "`MathriTMD` builds this module and checks it against the axiom.",
        "-/",
        f"import {MOD}",
        "import Mathri.Tan.F32.CR.CellPoly.TMDRegions",
        "import Mathri.Tan.F32.CR.CellPoly.TMD",
        "",
        "namespace Mathri.TMD",
        "",
        "open Mathri.F32",
        "",
        "/-- **The statement of the axiom `tanf_cell`, proved**, with no axiom beyond Lean's. -/",
        "theorem tanf_cell_proved : TanfCell tanfCellNear :=",
        f"  tanf_cell_of_regions {MOD}.regions {MOD}.near",
        "",
        "end Mathri.TMD", ""]
    path = os.path.join(OUT, *CERT_DIR[:-1], "TMDProof.lean")
    open(path, "w", encoding="utf-8", newline="\n").write(
        as_module("\n".join(lines), private_imports=rf"{re.escape(MOD)}|.*TMDRegions"))


# --- the driver ------------------------------------------------------------------------------------------

def src_hash():
    """The hash of the sources a simulation depends on: a change invalidates the cache."""
    import hashlib
    h = hashlib.sha256()
    here = os.path.dirname(os.path.abspath(__file__))
    for f in ("gen_tanf_cert.py", "lanetanf.py", "lanetan.py", "lanetanh.py", "laneatan.py", "lanesin.py"):
        h.update(open(os.path.join(here, "../common" if f.startswith("lane") else "", f), "rb").read())
    return h.hexdigest()[:16]


def region_job(args):
    """Plan and simulate the binade E (cached): (E, res, lone, seconds)."""
    import pickle
    E, key = args
    path = os.path.join(CACHE, f"E{E}.pkl")
    if os.path.exists(path):
        d = pickle.load(open(path, "rb"))
        if d["key"] == key:
            return E, d["res"], d["lone"], d["secs"]
    t0 = time.time()
    res, lone, _ = simulate(E, plan(E))
    bad, _ = check_exc(E, res, lone)
    if bad:
        raise RuntimeError(f"E = {E}: lanes failing alone: {bad[:10]}" + (
            " (list them in tanfCellNear)" if CELL else ""))
    secs = time.time() - t0
    pickle.dump(dict(key=key, res=res, lone=lone, secs=secs), open(path, "wb"))
    return E, res, lone, secs


def main():
    es = [int(a) for a in sys.argv[1:] if a != "--cell"] or list(range(115, 255))
    os.makedirs(CACHE, exist_ok=True)
    key = src_hash()
    with Pool(min(NJOBS, len(es))) as pool:
        for E, res, lone, secs in pool.imap_unordered(region_job, [(E, key) for E in es]):
            emit_region(E, res, lone)
            ntile = sum(len(c) for _, cks in res for c in cks)
            print(f"E={E}: {ntile} tiles, {len(lone)} alone, {secs:.0f}s", file=sys.stderr, flush=True)
    if CELL:
        emit_index_cell(emit_near_cell())
        emit_proof_cell()
        return
    emit_hard()
    emit_index()


if __name__ == "__main__":
    main()
