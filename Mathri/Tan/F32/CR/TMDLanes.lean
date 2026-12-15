/-
The tiles of the binary32 `tan` TMD proof, checked by Lean's kernel.

Lane `J` of the binade `E` is `x = (2^23 + J)·d`, `d = 2^(E-150)`. A shape is two lane offsets
`m1`, `m2` with `δ_i ≡ ±m_i·d (mod π)` small and positive: `δ_i = arctan(tan(±m_i·d))`, bounded
by `dl < 2^GX·δ_i < dh` from an enclosure of `tan(±m_i·d)` (`tfDelta`), so no `π` is needed. Its
tile at `J_b` is the lanes `J_b + a·m1 + b·m2`, `a < A`, `b < 2^LB`, lane `a + b·A` of a block:
there `tan x = ±tan(y + U·w)`, `y = ±x_b`, `w = (a·δ1 + b·δ2)/U ∈ [0, 1]`, `U = 2^-gU`.

* `tfRows`: the rows of `2^P·w^n`, `n = 1 … Dn`, built once per shape: `w = a·α` over `a < A` from
  the exact rows of `a^n` (`jRows`), then doubled along `b` by the binomial theorem
  (`(w + c)^n = Σ C(n,i)·c^(n-i)·w^i`, `c = 2^k·β`), each row enclosed from below and above.
* `tfTile`: the series of `tan` at `y` (`tnAt`, from the enclosure of `cos`, `sin` at `y` of
  `tfAt`) on those rows, checked as one block (`blockT`) in the output binade of `tan y`.
* `tfLone`: a lane checked alone, from the enclosures of `cos x` and `sin x`.
* `tfCover`: the tiles, the lanes alone and the hard cases cover the binade: a bitmap of the
  lanes, each tile's the product of two runs of ones (`tfZ`).

With `cell = true` (the proof of `Mathri.TMD.tanf_cell`) the tiles and the lanes alone check
against every multiple of half the grid spacing, the points of the 25-bit grid (`tfGs`), with the
margin `2^-47·|tan x|` (`tfKc`, `tfLoneCell`); with `cell = false`, the default, as above.
-/
module

public import Mathri.F32.LaneTan
public import Mathri.F32.LaneSin
public import Mathri.F32.SinEnc
public import Mathri.F32.LaneCell
import Mathri.F32.Ops

@[expose] public section

namespace Mathri.LaneGeo

open FloatLib.Numerics.Packed

/-! ## Constants -/

def tfW : Nat := 150
def tfP : Nat := 64
def tfQ : Nat := 72
def tfM : Nat := 60
/-- The bits of the enclosures of `cos` and `sin` at single points. -/
def tfP1 : Nat := 200
/-- The bits of the enclosures of `δ`. -/
def tfGX : Nat := 160
/-- The extra bits of the scalars of the rows over `a`. -/
def tfKA : Nat := 84

/-! ## Single points -/

/-- The enclosures at `-t`. -/
def SQ.neg (q : SQ) : SQ := ⟨q.cLo, q.cHi, -q.sHi, -q.sLo⟩

/-- The enclosures at `2^i·d`, `i < 25`, `d = 2^(E-150)`, from the chain of doublings `ch`: the
last, `2^(E-126)`, as the double of `2^(E-127)`. -/
def tfChain (ch : List SQ) (E : Nat) : List SQ :=
  powList tfP1 ch ((E : Int) - 150) 24 ++
    [rotS tfP1 (pow2C tfP1 ch ((E : Int) - 127)) (pow2C tfP1 ch ((E : Int) - 127))]

/-- The enclosures at `K·d`, `K < 2^25`. -/
def tfAt (cs : List SQ) (K : Nat) : SQ := rgeoS tfP1 (SQ.one tfP1) cs K

/-- `|v|` of an enclosure `[lo, hi]` of `v` of known sign: `(lo', hi', sign)`. -/
def absEnc (lo hi : Int) : Option (Nat × Nat × Bool) :=
  if 0 < lo then some (lo.toNat, hi.toNat, true)
  else if hi < 0 then some ((-hi).toNat, (-lo).toNat, false) else none

/-- The sign of `tan` and the enclosure of `|tan|` at scale `2^(P + 64)`, from `q`. -/
def tfTanRaw (q : SQ) : Option (Bool × (Nat × Nat)) :=
  match absEnc q.cLo q.cHi, absEnc q.sLo q.sHi with
  | some (c1, c2, cp), some (s1, s2, sp) =>
    some (cp == sp, (s1 * 2 ^ (tfP + 64) / c2, (s2 * 2 ^ (tfP + 64) + c1 - 1) / c1))
  | _, _ => none

/-- `tan ≥ 0` at `q`, and its enclosure normalized into `[2^(P-1), 2^(P+1))` in the output
binade `Eo`, at scale `2^(P + 150 - Eo)`: `(Eo, t)`. -/
def tfStart (q : SQ) : Option (Nat × (Nat × Nat)) :=
  match tfTanRaw q with
  | some (pos, t) =>
    if pos && Nat.ble (2 ^ (tfP - 1)) t.1 then
      let k := Nat.log2 t.1 + 1 - tfP
      some (86 + k, (t.1 / 2 ^ k, (t.2 + 2 ^ k - 1) / 2 ^ k))
    else none
  | none => none

/-! ## The margin and the series -/

/-- The relative margin `tfK/2^60` of a lane in output binade `Eo` of the binade `E`: at least
`2^-48 + 2·h·(1 + T)²/T` over `2^(Eo-151) ≤ T < 2^(Eo-148)`, `h ≤ 2^(E-206)` below `2^20` and
`2^-90` from `2^20` on, through `(1 + T)²/T ≤ 4·max(T, 1/T)`. -/
def tfK (E Eo : Nat) : Nat :=
  let lh : Int := if E ≤ 146 then (E : Int) - 206 else -90
  let ex : Int := 63 + lh + max (151 - (Eo : Int)) ((Eo : Int) - 148)
  4096 + (if ex < 0 then 1 else 2 ^ ex.toNat)

/-- The margin of a lane: `tfK` for the TMD axiom, `2^-47 = 8192/2^60` for the cell axiom. -/
def tfKc (cell : Bool) (E Eo : Nat) : Nat := if cell then 8192 else tfK E Eo

/-- The grid a lane avoids, in lane units: the midpoints of the binary32 grid `2^(gridS tfP E dd)`
or, for the cell axiom, the points of the grid `2^(gridS tfP E dd - 1)`, the 25-bit grid. -/
def tfGs (cell : Bool) (E dd : Nat) : Nat := if cell then gridS tfP E dd - 1 else gridS tfP E dd

/-- `tfC` with the margin `tfKc`. -/
def tfCc (cell : Bool) (E Eo Dn : Nat) : TCfg :=
  ⟨tfW, tfP, tfQ, tfKc cell E Eo, tfM, 2 * Dn, min Eo 150, false⟩

/-- The lanes of a block in output binade `Eo`, `Dn` powers: `2^(P + 150 - Eo)·tan`, as
`tan/2^e0` in binade `min Eo 150`, `e0 = Eo - 150`. -/
def tfC (E Eo Dn : Nat) : TCfg := ⟨tfW, tfP, tfQ, tfK E Eo, tfM, 2 * Dn, min Eo 150, false⟩

/-- The series over `U = 2^-gU`, in output binade `Eo`. -/
def tfG (Dn gU Eo : Nat) : TnCfg := ⟨0, Dn, 2 ^ (tfGX - gU), 2 ^ (tfGX - gU), tfGX, Eo - 150, false⟩

/-- `tanQ n` for `n ≤ 17` (`tfQs_eq`). -/
def tfQs : List (List Nat) :=
  [[0, 1],
  [1, 0, 1],
  [0, 2, 0, 2],
  [2, 0, 8, 0, 6],
  [0, 16, 0, 40, 0, 24],
  [16, 0, 136, 0, 240, 0, 120],
  [0, 272, 0, 1232, 0, 1680, 0, 720],
  [272, 0, 3968, 0, 12096, 0, 13440, 0, 5040],
  [0, 7936, 0, 56320, 0, 129024, 0, 120960, 0, 40320],
  [7936, 0, 176896, 0, 814080, 0, 1491840, 0, 1209600, 0, 362880],
  [0, 353792, 0, 3610112, 0, 12207360, 0, 18627840, 0, 13305600, 0, 3628800],
  [353792, 0, 11184128, 0, 71867136, 0, 191431680, 0, 250145280, 0, 159667200, 0, 39916800],
  [0, 22368256, 0, 309836800, 0, 1436058624, 0, 3149752320, 0, 3597834240, 0, 2075673600, 0, 479001600],
  [22368256, 0, 951878656, 0, 8109803520, 0, 29228559360, 0, 54428774400, 0, 55212917760, 0, 29059430400, 0, 6227020800],
  [0, 1903757312, 0, 34342971392, 0, 207810570240, 0, 610801551360, 0, 987559372800, 0, 900842342400, 0, 435891456000, 0, 87178291200],
  [1903757312, 0, 104932671488, 0, 1142081765376, 0, 5314663710720, 0, 13163645214720, 0, 18797300121600, 0, 15575854694400, 0, 6974263296000, 0, 1307674368000],
  [0, 209865342976, 0, 4778192404480, 0, 36456309325824, 0, 137197143982080, 0, 293282162933760, 0, 374883257548800, 0, 284549942476800, 0, 118562476032000, 0, 20922789888000],
  [209865342976, 0, 14544442556416, 0, 196616123842560, 0, 1142661554503680, 0, 3599919474278400, 0, 6763255299440640, 0, 7822865085235200, 0, 5477586392678400, 0, 2134124568576000, 0, 355687428096000]]

/-- `tnview` of `tan` (not `lin`), `tanQ` from the table `tfQs`. -/
def tfView (S G Dn ul uh tLo tHi : Nat) : TView :=
  let zs := List.replicate Dn 0
  let den := fun n => n.factorial * 2 ^ (n * (S + G))
  let td := 2 ^ (S + G) - 2 * tHi * uh
  let tn := tHi * 2 ^ G + 2 * uh * 2 ^ S
  ⟨tLo, tHi,
    inter ((List.range Dn).map fun i => hornerN (tfQs.getD (i + 1) []) tLo (2 ^ S) * ul ^ (i + 1) /
      den (i + 1)) zs,
    inter ((List.range Dn).map fun i =>
      cdiv (hornerN (tfQs.getD (i + 1) []) tHi (2 ^ S) * uh ^ (i + 1)) (den (i + 1))) zs,
    cdiv (hornerN (tfQs.getD (Dn + 1) []) tn td * uh ^ (Dn + 1) * 2 ^ S)
      (td ^ (Dn + 2) * (Dn + 1).factorial * 2 ^ (G * (Dn + 1)))⟩

/-- `tnAt` through `tfView`. -/
def tfAtV (C : TCfg) (G : TnCfg) (t : Nat × Nat) : TView :=
  tfView (tnS C G) G.G G.Dn G.ul G.uh t.1 t.2

/-- The enclosure of `2^(P+64)·tan(u/2^GX)`: one step of the series at `0`. -/
def tfTanAt (u : Nat) : Nat × Nat :=
  stepA (2 * 14) (tfAtV (tfC 0 86 14) ⟨0, 14, u, u, tfGX, 0, false⟩ (0, 0))

/-- The enclosures at `Δ·d`, `|Δ| < 2^25`. -/
def tfStepQ (cs : List SQ) (Δ : Int) : SQ :=
  if Δ < 0 then (tfAt cs Δ.natAbs).neg else tfAt cs Δ.natAbs

/-- `dl < 2^GX·δ < dh` for `δ = arctan(tan(m·d))`, `m ≠ 0` signed: `tan` at `dl/2^GX` lies below
`tan(m·d)` and at `dh/2^GX` above it. -/
def tfDelta (cs : List SQ) (m : Int) (dl dh : Nat) : Bool :=
  Nat.blt m.natAbs (2 ^ 25) &&
  match tfTanRaw (tfStepQ cs m) with
  | some (pos, t) =>
    pos && Nat.ble 1 dl && Nat.ble dl dh && Nat.ble dh (2 ^ tfGX / 64) &&
      Nat.blt (tfTanAt dl).2 t.1 && Nat.blt t.2 (tfTanAt dh).1
  | none => false

/-! ## Shapes -/

/-- A shape: the lane offsets `m1`, `m2` of `v1`, `v2`, its orientation (`neg`: `δ_i ≡ -m_i·d`,
`tan x = -tan(y + U·w)`), `A` lanes along `v1`, `2^LB` along `v2`, `U = 2^-gU`, the bounds of
`2^GX·δ_i`, and `Dn` powers. -/
structure TfShape where
  m1 : Int
  m2 : Int
  neg : Bool
  A : Nat
  LB : Nat
  gU : Nat
  d1l : Nat
  d1h : Nat
  d2l : Nat
  d2h : Nat
  Dn : Nat
  deriving Inhabited

/-- The lanes of a tile. -/
def TfShape.m (s : TfShape) : Nat := s.A * 2 ^ s.LB

/-- `δ_i ≡ σ·m_i·d`. -/
def TfShape.sg (s : TfShape) (m : Int) : Int := if s.neg then -m else m

/-- `⌈log2 A⌉`. -/
def clog2 (A : Nat) : Nat := if A ≤ 1 then 0 else Nat.log2 (A - 1) + 1

/-- The room the rows need, `w ≤ 1` over a tile, and the bounds of `δ_i`. -/
def tfShapeOK (cs : List SQ) (s : TfShape) : Bool :=
  Nat.ble 1 s.A && Nat.ble 1 s.Dn && Nat.ble s.Dn 16 && Nat.ble (s.gU + s.LB) tfGX &&
    Nat.ble (2 ^ s.Dn * (2 ^ clog2 s.A) ^ s.Dn * 2 ^ 5) (2 ^ tfW) &&
    (List.range s.Dn).all (fun i => Nat.blt ((s.A - 1) ^ (i + 1) *
      cdiv (s.d1h ^ (i + 1) * 2 ^ (tfP + tfKA)) (2 ^ ((i + 1) * (tfGX - s.gU)))) (2 ^ (tfW - 1))) &&
    Nat.ble (((s.A - 1) * s.d1h + (2 ^ s.LB - 1) * s.d2h) * 2 ^ s.gU) (2 ^ tfGX) &&
    tfDelta cs (s.sg s.m1) s.d1l s.d1h && tfDelta cs (s.sg s.m2) s.d2l s.d2h

/-- The rows of `2^P·(a·α)^n` over `a < A`, `α = δ1·2^gU`, from below and above. -/
def tfRowsA (s : TfShape) : List Nat × List Nat :=
  let jr := jRows tfW s.Dn (clog2 s.A) 1 (List.replicate s.Dn 0)
  let sh := tfGX - s.gU
  ((List.range s.Dn).map fun i => rowFl tfW tfKA s.A (jr.getD i 0 % 2 ^ (tfW * s.A))
      (s.d1l ^ (i + 1) * 2 ^ (tfP + tfKA) / 2 ^ ((i + 1) * sh)),
    (List.range s.Dn).map fun i => rowCl tfW tfKA s.A (jr.getD i 0 % 2 ^ (tfW * s.A))
      (cdiv (s.d1h ^ (i + 1) * 2 ^ (tfP + tfKA)) (2 ^ ((i + 1) * sh))))

/-- `2^P·C(n,i)·c^(n-i)`, `c = dl/2^e`, rounded down or up. -/
def tfCoef (dl n i e : Nat) (up : Bool) : Nat :=
  if up then cdiv (n.choose i * dl ^ (n - i) * 2 ^ tfP) (2 ^ (e * (n - i)))
  else n.choose i * dl ^ (n - i) * 2 ^ tfP / 2 ^ (e * (n - i))

/-- The upper half of the row of `w^n` from the rows `rs` of `w^1, w^2, …` over `m` lanes:
`w ↦ w + c`, `c = dl/2^e`: the sum of the terms, rounded down or up once. -/
def tfUp (m : Nat) (rs : List Nat) (dl e n : Nat) (up : Bool) : Nat :=
  ones tfW m * tfCoef dl n 0 e up +
    (((rsum (fun i => rs.getD i 0 * tfCoef dl n (i + 1) e up) n +
      (if up then ones tfW m * (2 ^ tfP - 1) else 0)) >>> tfP) &&& mask tfW m (tfW - tfP))

/-- The coefficients of a doubling fit: below `2^(P+15)`. -/
def tfCoefOK (s : TfShape) (e : Nat) : Bool :=
  (List.range s.Dn).all fun i => (List.range (i + 2)).all fun k =>
    Nat.blt (tfCoef s.d2h (i + 1) k e true) (2 ^ (tfP + 15))

/-- `f` doublings along `b` from level `lv`, over `m` lanes, with the check that every lane is
below `2^(P+1)`. -/
def tfDbl (s : TfShape) : Nat → Nat → Nat → List Nat → List Nat → Bool → List Nat × List Nat × Bool
  | 0, _, _, los, his, ok => (los, his, ok)
  | f + 1, lv, m, los, his, ok =>
    let ul := (List.range s.Dn).map fun i => tfUp m los s.d2l (tfGX - s.gU - lv) (i + 1) false
    let uh := (List.range s.Dn).map fun i => tfUp m his s.d2h (tfGX - s.gU - lv) (i + 1) true
    tfDbl s f (lv + 1) (2 * m) (List.zipWith (fun a u => a + (u <<< (tfW * m))) los ul)
      (List.zipWith (fun a u => a + (u <<< (tfW * m))) his uh)
      (ok && tfCoefOK s (tfGX - s.gU - lv) && ul.all (small tfW (tfP + 1) m) &&
        uh.all (small tfW (tfP + 1) m))

/-- The rows of `2^P·w^n` over the lanes of a shape, from below and above, and their bound. -/
def tfRows (s : TfShape) : List Nat × List Nat × Bool :=
  tfDbl s s.LB 0 s.A (tfRowsA s).1 (tfRowsA s).2
    ((tfRowsA s).1.all (small tfW (tfP + 1) s.A) && (tfRowsA s).2.all (small tfW (tfP + 1) s.A))

/-- The rows from below of a shape, if every row from above exceeds them by less than `2^bw`. -/
def tfRowsLo (s : TfShape) (bw : Nat) : Option (List Nat) :=
  if (tfRows s).2.2 && (List.zipWith (fun l h => small tfW bw s.m (h - l)) (tfRows s).1 (tfRows s).2.1).all id
  then some (tfRows s).1 else none

/-! ## The block of a tile -/

/-- The lower lanes of a block: `⌊Σ_n los_n·aLo_n / 2^P⌋ + tLo - eps`, the scalars at the even
places of the view (`tnview`). -/
def tfLo (m Dn : Nat) (los : List Nat) (v : TView) : Nat :=
  ((rsum (fun i => los.getD i 0 * v.aLo.getD (2 * i) 0) Dn >>> tfP) &&& mask tfW m (tfW - tfP)) +
    ones tfW m * (v.tLo - v.eps)

/-- The width of every lane's enclosure, from the bound `2^bw` of the rows' widths. -/
def tfCw (Dn bw : Nat) (v : TView) : Nat :=
  (v.tHi + v.eps) - (v.tLo - v.eps) + 1 +
    rsum (fun i => cdiv (2 ^ bw * v.aHi.getD (2 * i) 0 +
      2 ^ (tfP + 1) * (v.aHi.getD (2 * i) 0 - v.aLo.getD (2 * i) 0)) (2 ^ tfP)) Dn

/-- **A block** of `m` lanes, lanes `[lo, lo + tfCw]` with the margin `⌈2^(P+2)·K/2^M⌉`, against
the grid `tfGs cell`. -/
def tfBlock (C : TCfg) (m Dn bw : Nat) (los : List Nat) (ks : List Nat) (v : TView)
    (cell : Bool := false) : Bool :=
  let lo := tfLo m Dn los v
  let hi := lo + ones tfW m * tfCw Dn bw v
  let mg := ones tfW m * cdiv (2 ^ (tfP + 2) * C.K) (2 ^ C.M)
  Nat.ble v.eps v.tLo && Nat.ble v.tLo v.tHi && Nat.blt v.tHi (2 ^ tfQ) &&
    Nat.blt (tfCw Dn bw v) (2 ^ (tfP + 2)) && (List.range Dn).all (fun i => Nat.ble (v.aLo.getD (2 * i) 0) (v.aHi.getD (2 * i) 0) &&
      Nat.blt (v.aHi.getD (2 * i) 0) (2 ^ tfQ)) &&
    small tfW (tfP + 2) m hi && allGe tfW (tfP - 1) m lo &&
    sepRow tfW cell (tfGs cell C.E 1) m lo hi mg ks &&
    (allGe tfW tfP m lo || sepRow tfW cell (tfGs cell C.E 0) m lo hi mg ks) &&
    (small tfW (tfP + 1) m hi || sepRow tfW cell (tfGs cell C.E 2) m lo hi mg ks)

/-! ## Tiles -/

/-- **A tile** of shape `s` at `J_b = K - 2^23`, from the enclosures `q` at `x_b = K·d` and the
rows from below: every lane but those listed (`ks`) is separated from the midpoints of its output
binade (`cell`: from the 25-bit grid). -/
def tfTile (E : Nat) (s : TfShape) (los : List Nat) (bw : Nat) (q : SQ) (K : Nat) (ks : List Nat)
    (cell : Bool := false) : Bool :=
  Nat.blt K (2 ^ 25) &&
  match tfStart (if s.neg then q.neg else q) with
  | some (Eo, t) =>
    Nat.ble Eo 214 && Nat.ble (tfKc cell E Eo) (2 ^ 33) && cfgOK (tfCc cell E Eo s.Dn) &&
      tnOK (tfCc cell E Eo s.Dn) (tfG s.Dn s.gU Eo) t &&
      tfBlock (tfCc cell E Eo s.Dn) s.m s.Dn bw los ks
        (tfAtV (tfCc cell E Eo s.Dn) (tfG s.Dn s.gU Eo) t) cell
  | none => false

/-- The offset of lane `j = a + b·A` of a tile. -/
def tfOff (s : TfShape) (j : Nat) : Int := ((j % s.A : Nat) : Int) * s.m1 + ((j / s.A : Nat) : Int) * s.m2

/-! ## Lanes alone -/

/-- The axiom's `h` at lane `J` of the binade `E`, as `hn/2^hd`. -/
def tfH (E J : Nat) : Nat × Nat := if E ≤ 146 then (2 ^ 23 + J, 230 - E) else (1, 90)

/-- **A lane checked alone**, from the enclosure `q` of `x`: `|tan x|` in its output binade, with the
margin `2^-48·T + 2·h·(1 + T)/|cos x|` in lane units, against the grid of each binade the enclosure
meets. -/
def tfLone (E J : Nat) (q : SQ) : Bool :=
  match absEnc q.cLo q.cHi, tfTanRaw q with
  | some (c1, _, _), some (_, t) =>
    Nat.ble (2 ^ (tfP - 1)) t.1 &&
    let k := Nat.log2 t.1 + 1 - tfP
    let Eo := 86 + k
    let lo := t.1 / 2 ^ k
    let hi := (t.2 + 2 ^ k - 1) / 2 ^ k
    let h := tfH E J
    -- at scale 2^(P + 64 - k): T ≤ hi/2^(P+64-k), 1/|cos| ≤ 2^P1/c1 (q at 2^P1)
    let mg := (hi + 2 ^ 48 - 1) / 2 ^ 48 +
      (2 * h.1 * (2 ^ (tfP + 64 - k) + hi) * 2 ^ tfP1 + c1 * 2 ^ h.2 - 1) / (c1 * 2 ^ h.2)
    Nat.ble (2 ^ (tfP - 1)) lo && Nat.blt hi (2 ^ (tfP + 2)) &&
      Nat.ble k (tfP + 64) && Nat.blt (mg * 2 ^ 30) lo &&
      (Nat.ble (2 ^ tfP) lo || decide (Sep (gridS tfP Eo 0) lo hi mg)) &&
      (Nat.ble (2 ^ (tfP + 1)) lo || Nat.blt hi (2 ^ tfP) || decide (Sep (gridS tfP Eo 1) lo hi mg)) &&
      (Nat.blt hi (2 ^ (tfP + 1)) || decide (Sep (gridS tfP Eo 2) lo hi mg))
  | _, _ => false

/-- **A lane checked alone against the 25-bit grid**, from the enclosure `q` of `x`: `|tan x|` in
its output binade, with the margin `2^-47·T` in lane units, against the points of the grid
`tfGs true` of each binade the enclosure meets. -/
def tfLoneCell (q : SQ) : Bool :=
  match tfTanRaw q with
  | some (_, t) =>
    Nat.ble (2 ^ (tfP - 1)) t.1 &&
    let k := Nat.log2 t.1 + 1 - tfP
    let Eo := 86 + k
    let lo := t.1 / 2 ^ k
    let hi := (t.2 + 2 ^ k - 1) / 2 ^ k
    let mg := (hi + 2 ^ 47 - 1) / 2 ^ 47
    Nat.ble (2 ^ (tfP - 1)) lo && Nat.blt hi (2 ^ (tfP + 2)) && Nat.ble k (tfP + 64) &&
      (Nat.ble (2 ^ tfP) lo || decide (SepCell (tfGs true Eo 0) lo hi mg)) &&
      (Nat.ble (2 ^ (tfP + 1)) lo || Nat.blt hi (2 ^ tfP) ||
        decide (SepCell (tfGs true Eo 1) lo hi mg)) &&
      (Nat.blt hi (2 ^ (tfP + 1)) || decide (SepCell (tfGs true Eo 2) lo hi mg))
  | none => false

/-- Lane `J` of a tile at `J_b`, listed: outside the binade, a hard case (`cell`: a listed input),
or checked alone. -/
def tfExc (E : Nat) (cs : List SQ) (hard : List Nat) (J : Int) (cell : Bool := false) : Bool :=
  decide (J < 0) || decide (2 ^ 23 ≤ J) || hard.contains J.toNat ||
    if cell then tfLoneCell (tfAt cs (2 ^ 23 + J.toNat))
    else tfLone E J.toNat (tfAt cs (2 ^ 23 + J.toNat))

/-- The tiles `(K, i, ks)` of a shape in turn, from the previous tile's `K0` and enclosures `q0`:
the enclosures at `K·d` afresh (`i = 0`), or `q0` rotated by step `i - 1` of `st`
(`K = K0 + Δ`). -/
def tfRun (E : Nat) (cs : List SQ) (hard : List Nat) (s : TfShape) (los : List Nat) (bw : Nat)
    (st : List (Int × SQ)) (cell : Bool) : Nat → SQ → List (Nat × Nat × List Nat) → Bool
  | _, _, [] => true
  | K0, q0, (K, i, ks) :: r =>
    let q := if i = 0 then tfAt cs K else rotS tfP1 q0 (st.getD (i - 1) (0, SQ.one tfP1)).2
    (i == 0 || decide ((K : Int) = K0 + (st.getD (i - 1) (0, SQ.one tfP1)).1)) &&
      tfTile E s los bw q K ks cell &&
      ks.all (fun j => Nat.blt j s.m && tfExc E cs hard ((K : Int) - 2 ^ 23 + tfOff s j) cell) &&
      tfRun E cs hard s los bw st cell K q r

/-- **The tiles of a shape**: the shape, its rows, its steps, and each tile `(K, i, ks)`,
`K = 2^23 + J_b`, with the lanes it lists. -/
def tfTiles (E : Nat) (cs : List SQ) (hard : List Nat) (s : TfShape) (bw : Nat) (steps : List Int)
    (ts : List (Nat × Nat × List Nat)) (cell : Bool := false) : Bool :=
  tfShapeOK cs s && steps.all (fun Δ => Nat.blt Δ.natAbs (2 ^ 25)) &&
  match tfRowsLo s bw with
  | some los =>
    tfRun E cs hard s los bw (steps.map fun Δ => (Δ, tfStepQ cs Δ)) cell 0 (SQ.one tfP1) ts
  | none => false

/-- A chunk of the tiles of a shape, checked at once: the shape, the bound `2^bw` of the widths of
its rows, its steps, and its tiles `(K, i, ks)`. -/
structure TfChunk where
  s : TfShape
  bw : Nat
  steps : List Int
  ts : List (Nat × Nat × List Nat)

/-- The tiles of a chunk pass (`cell`: against the 25-bit grid). -/
def tfChunkOK (E : Nat) (cs : List SQ) (hard : List Nat) (c : TfChunk) (cell : Bool := false) :
    Bool :=
  tfTiles E cs hard c.s c.bw c.steps c.ts cell

/-! ## The cover -/

/-- `n` ones spaced `w` apart: `Σ_{i<n} 2^(w·i)`. -/
def onesW (w n : Nat) : Nat := if n ≤ 1 then n else (2 ^ (w * n) - 1) / (2 ^ w - 1)

/-- The bits `a·|m1| + b·|m2|` of the lanes of a tile, from its lowest. -/
def tfZ (s : TfShape) : Nat := onesW s.m1.natAbs s.A * onesW s.m2.natAbs (2 ^ s.LB)

/-- The lowest offset of a tile. -/
def tfZBase (s : TfShape) : Int :=
  min 0 (((s.A - 1 : Nat) : Int) * s.m1) + min 0 (((2 ^ s.LB - 1 : Nat) : Int) * s.m2)

/-- The offsets of a tile are distinct. -/
def tfZOK (s : TfShape) : Bool :=
  Nat.gcd s.m1.natAbs s.m2.natAbs == 1 && (Nat.ble s.A s.m2.natAbs || Nat.ble (2 ^ s.LB) s.m1.natAbs)

/-- `Z` with its bit `0` at `pos`, the bits that would fall below `0` dropped. -/
def tfPlace (Z : Nat) (pos : Int) : Nat :=
  if 0 ≤ pos then Z <<< pos.toNat else Z >>> (-pos).toNat

/-- The bitmap of the tiles of a shape: the tile at `K` puts lane `K - 2^23 + off` at its bit. -/
def tfCoverS (s : TfShape) (ts : List (Nat × Nat × List Nat)) : Nat :=
  ts.foldl (fun acc p => acc ||| tfPlace (tfZ s) ((p.1 : Int) - 2 ^ 23 + tfZBase s)) 0

/-- The bitmap of the tiles, the lanes alone and the hard cases. -/
def tfCover (sts : List TfChunk) (lone : List Nat) : Nat :=
  sts.foldl (fun acc c => acc ||| tfCoverS c.s c.ts) 0 ||| lone.foldl (fun acc J => acc ||| 2 ^ J) 0

/-- **The cover**: every lane of the binade has its bit, and the bitmap means what it says. -/
def tfCoverOK (sts : List TfChunk) (lone : List Nat) : Bool :=
  sts.all (fun c => tfZOK c.s) && tfCover sts lone % 2 ^ (2 ^ 23) == 2 ^ (2 ^ 23) - 1

end Mathri.LaneGeo
