/-
Signed rotations on packed rows, checked by Lean's kernel: the lanes of `sin` and `cos` at
`μ + j·d` for any `μ` and `d`, each against the grid of its own binade.

* The enclosures of `cos` and `sin` are signed (`SQ`, integers), rotated by interval products
  (`rotS`). Those of `2^m` come from one Taylor sum by doubling (`pow2C`), so no reduction by `π`
  is needed.
* The base rows hold `2^P·(cos(j·d) + 2)` and `2^P·(sin(j·d) + 2)` (`sinRows`), and the lanes of a
  block `2^P·(v + 16)`, `v = a·cos(j·d) + b·sin(j·d)` (`sinLo`, `sinHi`), so that every row is unsigned:
  a term `row·k` with `k < 0` is subtracted, and a check asks that no difference borrows.
* A block's scalars `(a, b)` come from the enclosures at its start, `μ_b = μ + b·2^L·d`, rotated
  from those at `μ` by the set bits of `b` (`rgeoS`): a chain of steps would widen them by up to
  `√2` per step.
* Bands (`bandsOK`): the lanes with `2^q ≤ 2^P·|v| < 2^q'` are checked against every multiple of
  `2^(q-25)`, which holds the midpoints of each binade from `2^(q-P-1)` up, with a margin that
  bounds the axiom's `b` on the band, `M·2^-54·|v| + h` (`M = 25` for the TMD axioms). A lane in no
  band is excepted.
-/
module

public import Mathri.F32.LaneRot

@[expose] public section

namespace Mathri.LaneGeo

open FloatLib.Numerics.Packed

/-! ## Signed enclosures -/

/-- Signed enclosures `[cLo, cHi]` of `2^P·cos t` and `[sLo, sHi]` of `2^P·sin t`. -/
structure SQ where
  cLo : Int
  cHi : Int
  sLo : Int
  sHi : Int
  deriving DecidableEq

/-- `⌊x / 2^P⌋`. -/
def ifl (P : Nat) (x : Int) : Int := x / (pow2 P : Int)

/-- `⌈x / 2^P⌉`. -/
def icl (P : Nat) (x : Int) : Int := -((-x) / (pow2 P : Int))

/-- The lower bound of `[a, b]·[c, d] / 2^P`. -/
def mulLo (P : Nat) (a b c d : Int) : Int := ifl P (min (min (a * c) (a * d)) (min (b * c) (b * d)))

/-- The upper bound of `[a, b]·[c, d] / 2^P`. -/
def mulHi (P : Nat) (a b c d : Int) : Int := icl P (max (max (a * c) (a * d)) (max (b * c) (b * d)))

/-- `t = 0`. -/
def SQ.one (P : Nat) : SQ := ⟨pow2 P, pow2 P, 0, 0⟩

/-- The enclosures of `t + u` from those of `t` (`x`) and `u` (`c`). -/
def rotS (P : Nat) (x c : SQ) : SQ :=
  ⟨mulLo P x.cLo x.cHi c.cLo c.cHi - mulHi P x.sLo x.sHi c.sLo c.sHi,
    mulHi P x.cLo x.cHi c.cLo c.cHi - mulLo P x.sLo x.sHi c.sLo c.sHi,
    mulLo P x.sLo x.sHi c.cLo c.cHi + mulLo P x.cLo x.cHi c.sLo c.sHi,
    mulHi P x.sLo x.sHi c.cLo c.cHi + mulHi P x.cLo x.cHi c.sLo c.sHi⟩

/-- `x` rotated by the `c_i` of the set bits `i` of `j`. -/
def rgeoS (P : Nat) : SQ → List SQ → Nat → SQ
  | x, [], _ => x
  | x, c :: cs, j => rgeoS P (if j % 2 = 1 then rotS P x c else x) cs (j / 2)

/-- The enclosures rounded outward from `Q` to `P` fraction bits. -/
def SQ.trunc (Q P : Nat) (x : SQ) : SQ :=
  ⟨ifl (Q - P) x.cLo, icl (Q - P) x.cHi, ifl (Q - P) x.sLo, icl (Q - P) x.sHi⟩

/-- Every enclosure is below `2^B` in magnitude. -/
def SQ.bnd (B : Nat) (c : SQ) : Bool :=
  Nat.blt c.cLo.natAbs (pow2 B) && Nat.blt c.cHi.natAbs (pow2 B) &&
    Nat.blt c.sLo.natAbs (pow2 B) && Nat.blt c.sHi.natAbs (pow2 B)

/-! ## Signed terms on rows

A pair `(p, m)` of rows stands for `p - m`. -/

/-- The lower bound of `row·k / 2^P`, from enclosures `[rl, rh]` of the nonnegative `row`. -/
def tLo (W P n rl rh : Nat) (k : Int) : Nat × Nat :=
  if 0 ≤ k then (rowFl W P n rl k.toNat, 0) else (0, rowCl W P n rh k.natAbs)

/-- The upper bound of `row·k / 2^P`. -/
def tHi (W P n rl rh : Nat) (k : Int) : Nat × Nat :=
  if 0 ≤ k then (rowCl W P n rh k.toNat, 0) else (0, rowFl W P n rl k.natAbs)

/-- The constant `k` in every lane. -/
def tC (W n : Nat) (k : Int) : Nat × Nat := (ones W n * k.toNat, ones W n * (-k).toNat)

/-- The sum of two pairs. -/
def pp (a b : Nat × Nat) : Nat × Nat := (a.1 + b.1, a.2 + b.2)

/-- `x·k₁ + y·k₂ + k₀` from below, `x`, `y` given by their enclosures. -/
def linLo (W P n xl xh yl yh : Nat) (k₁ k₂ k₀ : Int) : Nat × Nat :=
  pp (tLo W P n xl xh k₁) (pp (tLo W P n yl yh k₂) (tC W n k₀))

/-- `x·k₁ + y·k₂ + k₀` from above. -/
def linHi (W P n xl xh yl yh : Nat) (k₁ k₂ k₀ : Int) : Nat × Nat :=
  pp (tHi W P n xl xh k₁) (pp (tHi W P n yl yh k₂) (tC W n k₀))

/-! ## Base rows -/

/-- The base rows `2^P·(cos(j·d) + 2)`, `2^P·(sin(j·d) + 2)` by doubling, from the enclosures at
`2^i·d`: lane `k + n` is lane `k` rotated by `n·d`,

    cos' + 2 = (cos + 2)·c - (sin + 2)·s + (2 - 2c + 2s),
    sin' + 2 = (sin + 2)·c + (cos + 2)·s + (2 - 2c - 2s),

with the checks that every row and constant is small and that no difference borrows. -/
def sinRows (W P B : Nat) : List SQ → Nat → RQ → Bool → RQ × Bool
  | c :: cs, n, r, ok =>
    let two : Int := 2 * pow2 P
    let cl := linLo W P n r.cLo r.cHi r.sLo r.sHi c.cLo (-c.sHi) (two - 2 * c.cHi + 2 * c.sLo)
    let ch := linHi W P n r.cLo r.cHi r.sLo r.sHi c.cHi (-c.sLo) (two - 2 * c.cLo + 2 * c.sHi)
    let sl := linLo W P n r.sLo r.sHi r.cLo r.cHi c.cLo c.sLo (two - 2 * c.cHi - 2 * c.sHi)
    let sh := linHi W P n r.sLo r.sHi r.cLo r.cHi c.cHi c.sHi (two - 2 * c.cLo - 2 * c.sLo)
    sinRows W P B cs (2 * n)
      ⟨r.cLo + ((cl.1 - cl.2) <<< (W * n)), r.cHi + ((ch.1 - ch.2) <<< (W * n)),
        r.sLo + ((sl.1 - sl.2) <<< (W * n)), r.sHi + ((sh.1 - sh.2) <<< (W * n))⟩
      (ok && smallQ W B n r && c.bnd (P + 1) && rowGe W (P + 7) n cl.1 cl.2 &&
        rowGe W (P + 7) n ch.1 ch.2 && rowGe W (P + 7) n sl.1 sl.2 && rowGe W (P + 7) n sh.1 sh.2)
  | [], n, r, ok => (r, ok && smallQ W B n r)

/-- The base rows of `j = 0`: `2^P·3` and `2^P·2`. -/
def RQ.base (P : Nat) : RQ := ⟨3 * pow2 P, 3 * pow2 P, 2 * pow2 P, 2 * pow2 P⟩

/-! ## Bands -/

/-- Bit 0 of each lane: the lane of `row` is at least `c`, for lanes below `2^G` and `c ≤ 2^G`. -/
def geB (W G n row c : Nat) : Nat := ((row + ones W n * (pow2 G - c)) >>> G) &&& mask W n 1

/-- Bit 0 of each lane: `2^q ≤ |v| < 2^q'`, by the enclosures `[lo, hi]` of `K0 + v`. -/
def bandB (W G n K0 lo hi q q' : Nat) : Nat :=
  (geB W G n lo (K0 + pow2 q) &&& (mask W n 1 ^^^ geB W G n hi (K0 + pow2 q'))) |||
    ((mask W n 1 ^^^ geB W G n hi (K0 + 1 - pow2 q)) &&& geB W G n lo (K0 + 1 - pow2 q'))

/-- The whole lanes of the set bits `0` of `bb`. -/
def wide (W bb : Nat) : Nat := bb * (pow2 W - 1)

/-- The margin of a band below `2^q'`: `2^P·(M·2^-54·2^(q'-P)) + H`, `H` bounding `2^P·h`. -/
def bandMg (M H q' : Nat) : Nat := M * pow2 q' / pow2 54 + 1 + H

/-- The bands `q :: qs` (decreasing) below `2^q'`, each checked against every multiple of
`2^(q-25)`; `cov` collects the lanes of the bands so far, and every other lane must be listed. -/
def bandsOK (W G K0 M H n lo hi : Nat) (ks : List Nat) : Nat → Nat → List Nat → Bool
  | _, cov, [] => Nat.beq (wide W (mask W n 1 ^^^ cov) &&& allow W n ks) 0
  | q', cov, q :: qs =>
    let bb := bandB W G n K0 lo hi q q'
    let s := q - 25
    let mg := bandMg M H q'
    Nat.blt q q' && Nat.ble 26 q && Nat.blt mg (pow2 (s - 1)) &&
      Nat.beq (flagsC W s n lo hi (ones W n * mg) (pow2 s - 1) (pow2 s) &&& allow W n ks &&&
        wide W bb) 0 &&
      bandsOK W G K0 M H n lo hi ks q (cov ||| bb) qs

/-! ## Blocks -/

/-- The parameters of a check: lane width `W`, fraction bits `P`, the bound `H` on `2^P·h`, which
function (`cos` or `sin`), and the numerator `M` of the relative margin `M·2^-54`. -/
structure SinCfg where
  W : Nat
  P : Nat
  H : Nat
  cos : Bool
  M : Nat := 25

/-- The scalars `(a, b)` of `v = a·cos(j·d) + b·sin(j·d)`, from the enclosures at the block's
start: `(sin μ, cos μ)` for `sin`, `(cos μ, -sin μ)` for `cos`. -/
def SinCfg.ab (C : SinCfg) (x : SQ) : SQ :=
  if C.cos then ⟨x.cLo, x.cHi, -x.sHi, -x.sLo⟩ else ⟨x.sLo, x.sHi, x.cLo, x.cHi⟩

/-- The offset `K0 = 16·2^P` of the lanes. -/
def SinCfg.K0 (C : SinCfg) : Nat := 16 * pow2 C.P

/-- The lanes `2^P·(v + 16)` of a block, from below (a difference of rows). -/
def sinLo (C : SinCfg) (n : Nat) (r : RQ) (ab : SQ) : Nat × Nat :=
  linLo C.W C.P n r.cLo r.cHi r.sLo r.sHi ab.cLo ab.sLo ((C.K0 : Int) - 2 * ab.cHi - 2 * ab.sHi)

/-- The lanes from above. -/
def sinHi (C : SinCfg) (n : Nat) (r : RQ) (ab : SQ) : Nat × Nat :=
  linHi C.W C.P n r.cLo r.cHi r.sLo r.sHi ab.cHi ab.sHi ((C.K0 : Int) - 2 * ab.cLo - 2 * ab.sLo)

/-- The check of one block, from the enclosures `x` at its start and its bands `q' :: qs`: the
lanes `2^P·|v| < 2^q'` in bands `q :: qs`. -/
def blockSin (C : SinCfg) (n : Nat) (r : RQ) (qs ks : List Nat) (x : SQ) : Bool :=
  let ab := C.ab x
  let l := sinLo C n r ab
  let h := sinHi C n r ab
  let lo := l.1 - l.2
  let hi := h.1 - h.2
  ab.bnd (C.P + 1) && rowGe C.W (C.P + 7) n l.1 l.2 && rowGe C.W (C.P + 7) n h.1 h.2 &&
    Nat.ble (qs.headD 0) (C.P + 1) && bandsOK C.W (C.P + 7) C.K0 C.M C.H n lo hi ks (qs.headD 0) 0 qs.tail

/-- Blocks `b, b + 1, …`, one per list of bands, the start of block `b` rotated from `x0` by the
enclosures `ds` at `2^i·2^L·d`. -/
def blocksSin (C : SinCfg) (n : Nat) (r : RQ) (x0 : SQ) (ds : List SQ) (exc : List (Nat × Nat)) :
    Nat → List (List Nat) → Bool
  | _, [] => true
  | b, qs :: qss => blockSin C n r qs (excAt exc b) (rgeoS C.P x0 ds b) &&
      blocksSin C n r x0 ds exc (b + 1) qss

/-- The check of blocks `b0, b0 + 1, …` (one per list of bands `qss`): `cs` holds the enclosures
at `2^i·d`, `i < L`, and `ds` those at `2^i·2^L·d`. -/
def checkSin (C : SinCfg) (cs ds : List SQ) (x0 : SQ) (exc : List (Nat × Nat)) (b0 : Nat)
    (qss : List (List Nat)) : Bool :=
  let rr := sinRows C.W C.P (C.P + 2) cs 1 (RQ.base C.P) true
  rr.2 && Nat.ble (2 * C.P + 8) C.W && Nat.ble 30 C.P && x0.bnd (C.P + 1) &&
    ds.all (SQ.bnd (C.P + 1)) &&
    blocksSin C (pow2 cs.length) rr.1 x0 ds exc b0 qss

/-! ## One lane -/

/-- The enclosures at lane `j` (`μ + j·d`), from those at `μ` (`x0`), `2^i·d` (`cs`) and
`2^i·2^L·d` (`ds`). -/
def laneAt (P : Nat) (cs ds : List SQ) (x0 : SQ) (j : Nat) : SQ :=
  rgeoS P (rgeoS P x0 ds (j / 2 ^ cs.length)) cs (j % 2 ^ cs.length)

/-- The enclosure `[lo, hi]` of `2^P·f`, `f` the function (`sin` or `cos`) of `x`. -/
def SinCfg.val (C : SinCfg) (x : SQ) : Int × Int := if C.cos then (x.cLo, x.cHi) else (x.sLo, x.sHi)

/-- The margin of one lane, `2^P·|v| ≤ hi`: it holds `2^P·(M·2^-54·|v| + h)`. -/
def hiMg (M H hi : Nat) : Nat := M * hi / pow2 54 + 1 + H

/-- `[lo - mg, hi + mg]` lies within a quarter ulp below `2^(q+1)` and half an ulp above it, so all
of it rounds to `2^(q+1)`: `|v|` just below a power of two. -/
def sepTop (q lo hi mg : Nat) : Bool :=
  Nat.blt ((pow2 25 - 1) * pow2 (q - 23) + 2 * mg) (2 * lo) &&
    Nat.blt (hi + mg) ((pow2 24 + 1) * pow2 (q - 23))

/-- `2^q ≤ |v| < 2^(q+1)` and every real within the margin rounds alike: the enclosure `[lo, hi]`
of `2^P·|v|`, widened by the margin of the lane (`hiMg`), avoids the midpoints of the binade, or
rounds to `2^(q+1)` (`sepTop`). -/
def sepOne (M H q lo hi : Nat) : Bool :=
  let mg := hiMg M H hi
  Nat.ble 26 q && Nat.ble (pow2 q + mg) lo &&
    (Nat.blt (hi + mg) (pow2 (q + 1)) && decide (Sep (q - 23) lo hi mg) || sepTop q lo hi mg)

/-- Lane `j` checked alone, in binade `q`. -/
def laneSin (C : SinCfg) (cs ds : List SQ) (x0 : SQ) (j q : Nat) : Bool :=
  let v := C.val (laneAt C.P cs ds x0 j)
  if 0 < v.1 then sepOne C.M C.H q v.1.toNat v.2.toNat
  else Nat.blt 0 (-v.2).toNat && sepOne C.M C.H q (-v.2).toNat (-v.1).toNat

end Mathri.LaneGeo
