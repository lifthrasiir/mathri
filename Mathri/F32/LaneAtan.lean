/-
The lanes of `arctan` on packed rows, checked by Lean's kernel.

Along `x = c + j·h` (lane `j` of a block that starts at `c`), `arctan` is its Taylor series in
`u = j·h` (`Mathri.Real.arctan_taylor`):

  `arctan(c + u) = arctan c + Σ_{n=1}^{D} α_n·(j/2^L)^n + r`,  `|r| ≤ 2·ρ^(2H)`, `H = ⌊(D+1)/2⌋`,

with `α_n = atanCoef(c, n)·U^n`, `U = 2^L·h` and `ρ² = U²/(1 + c²) ≤ 1/4`. With `c = Cn/A` and
`U = Un/A`, `α_n = (-1)^(n+1)·Im((Cn + i·A)^n)·Un^n / (n·(A² + Cn²)^n)`: a rational the kernel
computes exactly per block (`aview`), rounded down and up.

* `jRows`: the rows of `j^n`, exact, by doubling (`(j + m)^n = Σ_k C(n,k)·m^(n-k)·j^k`); `aRows`
  scales them to `2^P·(j/2^L)^n` and lists each twice, once for the positive part of `α_n` and
  once for its negative part, so that `Mathri.LaneGeo.blockT` adds the first and subtracts the
  second.
* `stepA`: the enclosure of `arctan` at the next block, the same series at `j = 2^L`.
* `checkA`: the blocks of one part of a region, from an enclosure of `arctan` at its first block,
  ending inside the enclosure at the next part's (or the region's end).

The soundness proofs are in `Mathri.F32.AtanReal`.
-/
module

public import Mathri.F32.LaneTanh

@[expose] public section

namespace Mathri.LaneGeo

open FloatLib.Numerics.Packed

/-! ## Kernel programs -/

/-- `(x + i·y)^n`, exactly. -/
def gpow (x y : Int) : Nat → Int × Int
  | 0 => (1, 0)
  | n + 1 => ((gpow x y n).1 * x - (gpow x y n).2 * y, (gpow x y n).1 * y + (gpow x y n).2 * x)

/-- The upper half of the row of `j^n` (`1 ≤ n`), from the rows `rs` of `j^1, j^2, …` over `m`
lanes. -/
def jUp (W m : Nat) (rs : List Nat) (n : Nat) : Nat :=
  ones W m * m ^ n + rsum (fun k => rowFl W 0 m (rs.getD k 0) (n.choose (k + 1) * m ^ (n - (k + 1)))) n

/-- The rows of `j^1 … j^D`, from `m` lanes, doubled `L` times. -/
def jRows (W D : Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, rs => rs
  | L + 1, m, rs => jRows W D L (2 * m)
      (List.zipWith (fun a u => a + (u <<< (W * m))) rs ((List.range D).map fun i => jUp W m rs (i + 1)))

/-- Each element twice. -/
def dup : List Nat → List Nat
  | [] => []
  | a :: l => a :: a :: dup l

/-- The elements of two lists in turn. -/
def inter : List Nat → List Nat → List Nat
  | a :: l, b :: m => a :: b :: inter l m
  | _, _ => []

/-- The rows of a block of `2^L` lanes: `2^P·(j/2^L)^n`, `n = 1 … D`, each twice. -/
def aRows (W P L D : Nat) : List Nat :=
  dup ((List.range D).map fun i =>
    rowFl W 0 (2 ^ L) ((jRows W D L 1 (List.replicate D 0)).getD i 0) (2 ^ (P - L * (i + 1))))

/-- The numerator of `2^S·α_n`. -/
def aNum (S Cn A Un n : Nat) : Int := (-1) ^ (n + 1) * (gpow Cn A n).2 * ((Un ^ n * 2 ^ S : Nat) : Int)

/-- The denominator of `2^S·α_n`. -/
def aDen (Cn A n : Nat) : Nat := n * (A * A + Cn * Cn) ^ n

/-- `⌈a / b⌉`. -/
def cdiv (a b : Nat) : Nat := (a + b - 1) / b

/-- A block's scalars, times `2^S`: `tLo, tHi` of `arctan c`, the positive and negative parts of
`α_n` (at `2n - 2` and `2n - 1`), and the bound on the remainder. -/
def aview (D S Cn A Un tLo tHi : Nat) : TView :=
  let pos n := (aNum S Cn A Un n).toNat
  let neg n := (-aNum S Cn A Un n).toNat
  let H := (D + 1) / 2
  let dn := A * A + Cn * Cn
  ⟨tLo, tHi,
    inter ((List.range D).map fun i => pos (i + 1) / aDen Cn A (i + 1))
      ((List.range D).map fun i => neg (i + 1) / aDen Cn A (i + 1)),
    inter ((List.range D).map fun i => cdiv (pos (i + 1)) (aDen Cn A (i + 1)))
      ((List.range D).map fun i => cdiv (neg (i + 1)) (aDen Cn A (i + 1))),
    cdiv (2 ^ (S + 1) * Un ^ (2 * H)) (dn ^ H)⟩

/-- The terms of parity `par` of a list of `K` scalars. -/
def sumPar (K par : Nat) (l : List Nat) : Nat := rsum (fun i => if i % 2 = par then l.getD i 0 else 0) K

/-- The enclosure of `2^S·arctan` at the next block: the series at `j = 2^L`. -/
def stepA (K : Nat) (v : TView) : Nat × Nat :=
  (v.tLo + sumPar K 0 v.aLo - (sumPar K 1 v.aHi + v.eps), v.tHi + sumPar K 0 v.aHi + v.eps - sumPar K 1 v.aLo)

/-- The parameters of a region of `arctan` over `x = (Cn0 + J·Un/2^L)/A`: blocks of `2^L` lanes,
`Dn` powers, the lanes' scale `2^S`, `S = P + 150 - E`. -/
structure ACfg where
  L : Nat
  Dn : Nat
  A : Nat
  Cn0 : Nat
  Un : Nat

/-- The view of block `b` from the enclosure `t` of `2^S·arctan` at its start. -/
def aviewAt (C : TCfg) (G : ACfg) (b : Nat) (t : Nat × Nat) : TView :=
  aview G.Dn (C.P + (150 - C.E)) (G.Cn0 + b * G.Un) G.A G.Un t.1 t.2


/-- `k` blocks from block `b`, from `t`; the enclosure after them must lie in `tEnd`. -/
def blocksA (C : TCfg) (G : ACfg) (rows : List Nat) (exc : List (Nat × Nat)) (tEnd : Nat × Nat) :
    Nat → Nat → Nat × Nat → Bool
  | 0, _, t => Nat.ble tEnd.1 t.1 && Nat.ble t.2 tEnd.2
  | k + 1, b, t => blockT C (2 ^ G.L) rows rows (excAt exc b) (aviewAt C G b t) &&
      blocksA C G rows exc tEnd k (b + 1) (stepA C.D (aviewAt C G b t))

/-- `b` steps of the enclosure from block `b0`. -/
def chainA (C : TCfg) (G : ACfg) : Nat → Nat → Nat × Nat → Nat × Nat
  | 0, _, t => t
  | b + 1, b0, t => chainA C G b (b0 + 1) (stepA C.D (aviewAt C G b0 t))

/-- The room the lanes need, and the series converges fast enough from the first block on:
`4·U² ≤ 1 + c²`. -/
def acfgOK (C : TCfg) (G : ACfg) : Bool :=
  cfgOK C && C.D == 2 * G.Dn && Nat.ble (G.L * G.Dn) C.P && Nat.ble 1 G.Dn && Nat.ble G.Dn 16 &&
    Nat.ble G.L 20 && Nat.ble 1 G.A && Nat.ble (4 * G.Un * G.Un) (G.A * G.A + G.Cn0 * G.Cn0)

/-- The check of blocks `b0 … b0 + nb - 1`, from `t0` at block `b0`, ending inside `tEnd`. -/
def checkA (C : TCfg) (G : ACfg) (exc : List (Nat × Nat)) (b0 nb : Nat) (t0 tEnd : Nat × Nat) : Bool :=
  acfgOK C G && blocksA C G (aRows C.W C.P G.L G.Dn) exc tEnd nb b0 t0

/-- Lane `j` of block `b` (from `t` at the block) checked alone, with the margin `⌈hi·K / 2^M⌉`. -/
def laneA (C : TCfg) (G : ACfg) (K M : Nat) (b : Nat) (t : Nat × Nat) (j : Nat) : Bool :=
  let rows := aRows C.W C.P G.L G.Dn
  let v := aviewAt C G b t
  let bl := blockLo C (2 ^ G.L) rows rows v
  let bh := blockHi C (2 ^ G.L) rows rows v
  let lo := lane C.W j bl
  let hi := lane C.W j bh
  let mg := cl M hi K
  viewOK C (2 ^ G.L) rows rows v && small C.W (C.P + 2) (2 ^ G.L) bl &&
    small C.W (C.P + 2) (2 ^ G.L) bh &&
    Nat.ble (pow2 (C.P - 1)) lo && Nat.blt hi (pow2 (C.P + 2)) &&
    (Nat.ble (pow2 (C.P + 1)) lo || decide (SepG C.pt (gridS C.P C.E 1) lo hi mg)) &&
    (Nat.ble (pow2 C.P) lo || decide (SepG C.pt (gridS C.P C.E 0) lo hi mg)) &&
    (Nat.blt hi (pow2 (C.P + 1)) || decide (SepG C.pt (gridS C.P C.E 2) lo hi mg))

/-- Lane `j` of block `b` checked with no margin against the grid of binade `dd`, which holds it,
rounding to `N`: the proof of a hard case. -/
def hardA (C : TCfg) (G : ACfg) (b : Nat) (t : Nat × Nat) (j dd N : Nat) : Bool :=
  let rows := aRows C.W C.P G.L G.Dn
  let v := aviewAt C G b t
  let bl := blockLo C (2 ^ G.L) rows rows v
  let bh := blockHi C (2 ^ G.L) rows rows v
  let lo := lane C.W j bl
  let hi := lane C.W j bh
  viewOK C (2 ^ G.L) rows rows v && small C.W (C.P + 2) (2 ^ G.L) bl &&
    small C.W (C.P + 2) (2 ^ G.L) bh &&
    Nat.ble 1 dd && Nat.ble dd 2 && Nat.ble (pow2 (C.P + dd - 1)) lo &&
    Nat.blt hi (pow2 (C.P + dd)) && decide (Sep (gridS C.P C.E dd) lo hi 0) &&
    sepN (gridS C.P C.E dd) hi 0 == N

/-! ## Regions -/

/-- A check of `arctan` over `nb` blocks, cut into `parts` (first block, number of blocks,
enclosure at the first block) that follow each other, the last ending inside `tEnd`. The excepted
lanes are hard cases (`hard`, each lane `J`), or each checked alone with the margin
`⌈hi·Kx / 2^Mx⌉`. -/
structure RegionA where
  C : TCfg
  G : ACfg
  parts : List (Nat × Nat × (Nat × Nat))
  tEnd : Nat × Nat
  exc : List (Nat × Nat)
  Kx : Nat
  Mx : Nat
  hard : List Nat
  nb : Nat

/-- The enclosure that part `i` must end inside. -/
def RegionA.target (R : RegionA) (i : Nat) : Nat × Nat :=
  if i + 1 < R.parts.length then (R.parts.getD (i + 1) (0, 0, (0, 0))).2.2 else R.tEnd

/-- The parts follow each other from block 0 to `nb`. -/
def RegionA.covers (R : RegionA) : Bool :=
  R.parts.length != 0 && (R.parts.getD 0 (0, 0, (0, 0))).1 == 0 &&
    (List.range R.parts.length).all (fun i =>
      let p := R.parts.getD i (0, 0, (0, 0))
      if i + 1 < R.parts.length then (R.parts.getD (i + 1) (0, 0, (0, 0))).1 == p.1 + p.2.1
      else p.1 + p.2.1 == R.nb)

/-- The part that holds block `b`, with the enclosure at `b`. -/
def RegionA.tAt (R : RegionA) (b : Nat) : Nat × Nat :=
  match R.parts.find? (fun p => Nat.ble p.1 b && Nat.blt b (p.1 + p.2.1)) with
  | some p => chainA R.C R.G (b - p.1) p.1 p.2.2
  | none => (0, 0)

/-- The excepted lanes: hard cases, or each checked alone. -/
def RegionA.excOK (R : RegionA) : Bool :=
  R.exc.all fun p => R.hard.contains (p.1 * 2 ^ R.G.L + p.2) ||
    laneA R.C R.G R.Kx R.Mx p.1 (R.tAt p.1) p.2

/-- A hard case of a region: lane `J` in binade `dd` rounds to `N`. -/
def RegionA.hardOK (R : RegionA) (J dd N : Nat) : Bool :=
  hardA R.C R.G (J / 2 ^ R.G.L) (R.tAt (J / 2 ^ R.G.L)) (J % 2 ^ R.G.L) dd N

/-- A region whose parts and excepted lanes all pass. -/
structure RegionA.OK (R : RegionA) : Prop where
  cover : R.covers = true
  parts : ∀ i < R.parts.length, checkA R.C R.G R.exc (R.parts.getD i (0, 0, (0, 0))).1
    (R.parts.getD i (0, 0, (0, 0))).2.1 (R.parts.getD i (0, 0, (0, 0))).2.2 (R.target i) = true
  exc : R.excOK = true

end Mathri.LaneGeo
