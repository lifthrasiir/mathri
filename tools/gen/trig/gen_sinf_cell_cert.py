#!/usr/bin/env python3
"""Write the kernel certificates of the CellPoly axioms `sinf_cell` and `cosf_cell`
(Mathri.Sin.F32.CR.CellPoly.Cert, Mathri.Cos.F32.CR.CellPoly.Cert).

The binades are those of the TMD certificates (tools/gen/trig/gen_sinf_cert.py, the lanes of
`Mathri.LaneGeo.checkSin` mirrored by tools/gen/common/lanesin.py), with the configuration `cellCfg`
(Mathri/F32/SinCell.lean): the margin is 64·2^-54·|F| = 2^-48·|F| (`M = 64`) and there is no `h`
(`H = 0`). Each band is checked against every multiple of 2^(q-25), which holds every point of the
25-bit grid of its lanes. A lane the rows flag is checked alone against the multiples of 2^(q-24)
(`laneCell`) or is listed in the axiom's near list (`nearSin`, at 400 bits, strictly inside its
listed cell).

The simulations are cached in .lake/gen_sinf_cell_cert.

Usage: python tools/gen/trig/gen_sinf_cell_cert.py [sin|cos] [E ...]
"""
import json
import os
import re
import sys
import time

import sys; from pathlib import Path; sys.path.append(str(Path(__file__).resolve().parents[2])); import toolpath  # finds the modules of tools/
import lanesin as S
from leanmod import as_module

PRIVATE = r'c\d+|xs_ok|xs|qs'

M = 64                  # the margin numerator of `cellCfg`
H = 0                   # no `h`
DELTA = 8               # binades per band
PART = 4                # blocks per kernel check
NEAR_PART = 50          # listed inputs per module
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../..")
CACHE_DIR = os.path.join(ROOT, ".lake", "gen_sinf_cell_cert")
FAMILY = {"sin": "Sin", "cos": "Cos"}
NEAR = {"sin": "sinfCellNear", "cos": "cosfCellNear"}
AXIOM = {"sin": "SinfCell", "cos": "CosfCell"}
ES = range(115, 255)


def band_mg(H_, q1):
    """`bandMg` with `M = 64`."""
    return M * (1 << q1) // (1 << 54) + 1 + H_


S.band_mg = band_mg


def near_list(fn):
    """The listed inputs of the axiom, as {word: cell}."""
    path = os.path.join(ROOT, "Mathri", FAMILY[fn], "F32", "CR", "CellPoly", "TMD.lean")
    text = open(path, encoding="utf-8").read()
    body = text[text.index(f"\n-- BEGIN {NEAR[fn]}"):text.index(f"\n-- END {NEAR[fn]}")]
    return {int(a, 16): int(b) for a, b in re.findall(r"\((0x[0-9a-f]+), (\d+)\)", body)}


def sep_cell_one(P, q, lo, hi):
    """`sepCellOne`."""
    mg = M * hi // (1 << 54) + 1 + H     # `hiMg`
    if not ((1 << q) <= lo and q >= 24 and P <= q + 126):
        return False
    s = q - 24
    return mg < 1 << s and (lo + (1 << s) - 1 - mg) >> s == (hi + mg + (1 << s)) >> s


def lane_q(cs, ds, x0, j, fn):
    """The binade q with which `laneCell` passes lane j, or None."""
    lo, hi = S.val(S.lane_at(cs, ds, x0, j), fn)
    if lo <= 0:
        if hi >= 0:
            return None
        lo, hi = -hi, -lo
    q = lo.bit_length() - 1
    return q if sep_cell_one(S.P, q, lo, hi) else None


def g25q(p, n):
    """`g25Q`."""
    if n < 1 << 24:
        return n << (p - 150)
    return ((1 << 24) + n % (1 << 24)) << (p + n // (1 << 24) - 151)


def near_ok(fn, E, J, n, p=400):
    """`nearSin` at p bits: lane J of the binade E lies strictly inside the cell n."""
    cs = [S.trig2(E - 150 + i, p) for i in range(S.L)]
    ds = [S.trig2(E - 134 + i, p) for i in range(23 - S.L)]
    lo, hi = S.val(S.lane_at(cs, ds, S.trig2(E - 127, p), J, p), fn)
    if lo <= 0:
        lo, hi = -hi, -lo
    return g25q(p, n) < lo and hi < g25q(p, n + 1)


def region_job(key):
    """Simulate the binade E of fn; cache the bands of each block and the flagged lanes."""
    fn, E = key
    path = os.path.join(CACHE_DIR, f"{fn}{E}.json")
    if os.path.exists(path):
        return key, json.load(open(path))
    tm = time.time()
    d = S.region(E - 127, fn)
    rows = S.base_rows(d["cs"])
    qss, bad = [], []
    for b in range(d["nb"]):
        st = S.fn_scalars(S.rgeo(d["x0"], d["ds"], b), fn)
        lo, hi = S.lanes(rows, st)
        qs = S.bands(lo, hi, DELTA)
        f = S.block_flags(lo, hi, qs, H)
        bad += [(b, j) for j in S.nz_lanes(f)]
        qss.append(qs)
    res = dict(qss=qss, bad=bad, secs=time.time() - tm)
    json.dump(res, open(path, "w"))
    return key, res


def exceptions(fn, E, bad, near):
    """Each flagged lane (b, j) as (b, j, q): checked alone in binade q, or listed (q = 0)."""
    d = S.region(E - 127, fn)
    out = []
    for b, j in bad:
        J = (b << S.L) + j
        q = lane_q(d["cs"], d["ds"], d["x0"], J, fn)
        if q is None:
            if E * (1 << 23) + J not in near:
                raise ValueError(f"{fn} E={E} J={J}: flagged, fails alone, and is not listed")
            q = 0
        out.append((b, j, q))
    return out


def lst(items, per=8):
    items = list(items)
    if not items:
        return "[]"
    lines = [", ".join(items[i:i + per]) for i in range(0, len(items), per)]
    return "[\n  " + ",\n  ".join(lines) + "]"


def base(fn):
    return f"Mathri.{FAMILY[fn]}.F32.CR.CellPoly"


def path_of(mod):
    return os.path.join(ROOT, *mod.split(".")) + ".lean"


def write(mod, text, **kw):
    p = path_of(mod)
    os.makedirs(os.path.dirname(p), exist_ok=True)
    open(p, "w", encoding="utf-8", newline="\n").write(as_module(text, private=PRIVATE, **kw))


def emit_region(fn, E, d, xs):
    cos = "true" if fn == "cos" else "false"
    ns = f"{base(fn)}.Cert.E{E}"
    qss = d["qss"]
    chunks = [qss[i:i + PART] for i in range(0, len(qss), PART)]
    assert len(chunks) == 32 and all(len(c) == PART for c in chunks)
    data = f"(cellCfg {cos} {E}) (csAt 96 SinChainData.chain {E}) (dsAt 96 SinChainData.chain {E}) " \
           f"(x0At 96 SinChainData.chain {E})"
    out = [f"""/-
Generated by tools/gen/trig/gen_sinf_cell_cert.py: the binade `E = {E}` of the binary32 `{fn}` CellPoly
axiom, the lanes `x = (2^23 + J)·2^({E}-150)`: {len(xs)} lanes checked alone or listed.
-/
import Mathri.F32.SinCell
import Mathri.F32.SinChainData
import {base(fn)}.TMD

open Mathri.LaneGeo Mathri.F32

set_option maxRecDepth 100000

namespace {ns}
"""]
    out.append("/-- The bands of each block, in chunks. -/\ndef qs : List (List (List ℕ)) := "
               + lst((str(c) for c in chunks), 1) + "\n")
    out.append("/-- The lanes checked alone (block, lane, binade) or listed (binade 0). -/\n"
               "def xs : List (ℕ × ℕ × ℕ) := " + lst(f"({b}, {j}, {q})" for b, j, q in xs) + "\n")
    for i in range(32):
        out.append(f"theorem c{i} : checkSin {data} (excKeys xs) (4 * {i}) (qs.getD {i} []) = true := "
                   "by decide +kernel")
    out.append(f"\ntheorem xs_ok : excCellOK {data} (hardAt Mathri.TMD.{NEAR[fn]} {E}) xs = true := "
               "by decide +kernel\n")
    arms = "\n".join(f"    | {i}, _ => c{i}" for i in range(32))
    out.append(f"""/-- **The binade.** -/
theorem good : RegionCell {cos} Mathri.TMD.{NEAR[fn]} {E} :=
  regionCell_of (by norm_num) (by norm_num) SinChainData.chain_ok SinChainData.chain_len
    (fun i hi => match i, hi with
{arms}
    | n + 32, h => absurd h (by omega))
    (by decide) xs_ok

end {ns}
""")
    write(ns, "\n".join(out))


def near_mods(near):
    ws = sorted(near)
    return [ws[i:i + NEAR_PART] for i in range(0, len(ws), NEAR_PART)]


def emit_near(fn, near):
    cos = "true" if fn == "cos" else "false"
    F = "Real.cos" if fn == "cos" else "Real.sin"
    parts = near_mods(near)
    for k, ws in enumerate(parts):
        ns = f"{base(fn)}.Cert.Near{k}"
        out = [f"""/-
Generated by tools/gen/trig/gen_sinf_cell_cert.py: listed inputs {k * NEAR_PART}–{k * NEAR_PART + len(ws) - 1} of the
binary32 `{fn}` CellPoly axiom, each lane computed alone at 400 bits strictly inside its listed cell.
-/
import Mathri.F32.SinCell
import Mathri.F32.SinChainData
import Mathri.F32.Cell

open Mathri.LaneGeo Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 100000

namespace {ns}
"""]
        for w in ws:
            n = near[w]
            E, J = w >> 23, w & ((1 << 23) - 1)
            assert 115 <= E <= 254 and near_ok(fn, E, J, n), (fn, hex(w))
            out.append(f"""/-- `{fn}` of `0x{w:08x}` lies in the cell {n}. -/
theorem n_{w:08x} : g25 {n} < |{F} (val (ExecFloat.Binary.ofNatBits 0x{w:08x} : Binary32))| ∧
    |{F} (val (ExecFloat.Binary.ofNatBits 0x{w:08x} : Binary32))| < g25 ({n} + 1) :=
  near_of (cos := {cos}) SinChainData.chain_ok SinChainData.chain_len (E := {E}) (J := {J}) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
""")
        write(ns, "\n".join(out) + f"\nend {ns}\n",
              private_imports=r"Mathri\.F32\.(SinCell|SinChainData)")


def emit_index(fn, near):
    cos = "true" if fn == "cos" else "false"
    F = "Real.cos" if fn == "cos" else "Real.sin"
    parts = near_mods(near)
    imports = "\n".join(f"import {base(fn)}.Cert.E{E}" for E in ES)
    nimports = "\n".join(f"import {base(fn)}.Cert.Near{k}" for k in range(len(parts)))
    goods = lst((f"E{E}.good" for E in ES), 6)
    names = [f"Near{k}.n_{w:08x}" for k, ws in enumerate(parts) for w in ws]
    out = f"""/-
Generated by tools/gen/trig/gen_sinf_cell_cert.py: every binade of the binary32 `{fn}` CellPoly axiom, and its
listed inputs.
-/
import Mathri.F32.SinCell
import {base(fn)}.TMD
{imports}
{nimports}

open Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

namespace {base(fn)}.Cert

/-- **Every binade.** -/
theorem regions : ∀ E, 115 ≤ E → E ≤ 254 → RegionCell {cos} Mathri.TMD.{NEAR[fn]} E := by
  intro E h1 h2
  interval_cases E
  exacts {goods}

set_option maxRecDepth 10000 in
/-- **The listed inputs.** -/
theorem near : ∀ p ∈ Mathri.TMD.{NEAR[fn]},
    g25 p.2 < |{F} (val (ExecFloat.Binary.ofNatBits p.1 : Binary32))| ∧
      |{F} (val (ExecFloat.Binary.ofNatBits p.1 : Binary32))| < g25 (p.2 + 1) := by
  simp only [Mathri.TMD.{NEAR[fn]}, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  exact {lst(names, 4).replace("[", "⟨", 1)[:-1] + "⟩"}

end {base(fn)}.Cert
"""
    write(f"{base(fn)}.Cert", out, private_imports=rf"{re.escape(base(fn))}\.Cert\..*")


def emit_proof(fn):
    f = "sinf" if fn == "sin" else "cosf"
    cos = "true" if fn == "cos" else "false"
    F = "Real.cos" if fn == "cos" else "Real.sin"
    out = f"""/-
Generated by tools/gen/trig/gen_sinf_cell_cert.py: the statement of the axiom `Mathri.TMD.{f}_cell`, proved
in the kernel (`{f}_cell_proved`): a finite binary32 `x ≥ 2^-12` is a lane of the binade of its
exponent field (`{base(fn)}.Cert.regions`), or a listed input (`{base(fn)}.Cert.near`),
assembled by `Mathri.F32.cell_of_regions`.

The default build keeps the axiom: the certificates take hours of kernel time. The optional target
`MathriTMD` builds this module and checks it against the axiom.
-/
import {base(fn)}.Cert
import Mathri.F32.SinCell
import {base(fn)}.TMD

namespace Mathri.TMD

open Mathri.F32

/-- **The statement of the axiom `{f}_cell`, proved**, with no axiom beyond Lean's. -/
theorem {f}_cell_proved : {AXIOM[fn]} {NEAR[fn]} :=
  cell_of_regions (cos := {cos}) (f := {F}) (fun _ => rfl) {base(fn)}.Cert.regions
    {base(fn)}.Cert.near

end Mathri.TMD
"""
    write(f"{base(fn)}.TMDProof", out,
          private_imports=rf"{re.escape(base(fn))}\.Cert|Mathri\.F32\.SinCell")


def main():
    args = sys.argv[1:]
    fns = [a for a in args if a in FAMILY] or ["sin", "cos"]
    es = [int(a) for a in args if a not in FAMILY] or list(ES)
    os.makedirs(CACHE_DIR, exist_ok=True)
    keys = [(fn, E) for fn in fns for E in es]
    from multiprocessing import Pool
    jobs = int(os.environ.get("NJOBS", "8"))
    sims = {}
    with Pool(jobs) as pool:
        for key, d in pool.imap_unordered(region_job, keys):
            sims[key] = d
            print(f"{key[0]} E={key[1]}: {len(d['bad'])} flagged, {d['secs']:.0f}s", file=sys.stderr, flush=True)
    for fn in fns:
        near = near_list(fn)
        for E in es:
            emit_region(fn, E, sims[(fn, E)], exceptions(fn, E, sims[(fn, E)]["bad"], near))
        if es == list(ES):
            emit_near(fn, near)
            emit_index(fn, near)
            emit_proof(fn)


if __name__ == "__main__":
    main()
