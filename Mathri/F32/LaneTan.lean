/-
The lanes of `tan`, and of the identity, on packed rows, checked by Lean's kernel.

Along `x = c + j·d` (lane `j` of a block that starts at `c`, `U = 2^L·d`), `tan` is its Taylor
series in `u = j·d` (`Mathri.Real.tan_taylor`), whose coefficients are the polynomials `Q_n` of
`Mathri.Real.tanQ`, with natural coefficients:

  `tan(c + u) = tan c + Σ_{n=1}^{D} Q_n(tan c)/n!·U^n·(j/2^L)^n + r`,
  `0 ≤ r ≤ Q_(D+1)(Tb)/(D+1)!·U^(D+1)`,

where `Tb = (T + 2U)/(1 - 2TU)` bounds `tan(c + U)` from `tan c ≤ T` (`Mathri.Real.tan_add_le`).
Every term grows with `tan c` and `U`, so the scalars of a block follow from an enclosure of
`tan c` and one of `U` (`tnview`): `Q_n` at the ends, by Horner's rule on naturals (`hornerN`).
For the identity (`lin`), the block's lanes are `c + U·(j/2^L)`, exactly.

The lanes hold `2^S·f(x)`, `f = tan` or the identity divided by `2^e0`, `S = P + 150 - E - e0`.
The rows are those of `Mathri.LaneGeo.checkA` (`aRows`), the blocks those of `blockT`, and the
enclosure at the next block is the series at `j = 2^L` (`stepA`).

The soundness proofs are in `Mathri.F32.TanReal`.
-/
module

public import Mathri.F32.LaneAtan
public import Mathri.Real.TanTaylor
import Mathri.F32.Ops

@[expose] public section

namespace Mathri.LaneGeo

open FloatLib.Numerics.Packed Mathri.Real

/-! ## Kernel programs -/

/-- `Σ l_i·t^i·B^(len - 1 - i)`: the polynomial `l` at `t/B`, times `B^(len - 1)`. -/
def hornerN : List Nat → Nat → Nat → Nat
  | [], _, _ => 0
  | a :: l, t, B => a * B ^ l.length + t * hornerN l t B

/-- The parameters of a region of `f` over `x = c0 + (b·2^L + j)·d`: blocks of `2^L` lanes, `Dn`
powers, `U = 2^L·d ∈ [ul, uh]/2^G`, the function divided by `2^e0`, the identity (`lin`) or `tan`. -/
structure TnCfg where
  L : Nat
  Dn : Nat
  ul : Nat
  uh : Nat
  G : Nat
  e0 : Nat
  lin : Bool

/-- The lanes' scale: they hold `2^S·f(x)`. -/
def tnS (C : TCfg) (G : TnCfg) : Nat := C.P + (150 - C.E) - G.e0

/-- A block's scalars, times `2^S`, from the enclosure `[tLo, tHi]` of `2^S·f(c)`: the
coefficients of `(j/2^L)^n` at `2n - 2` (their negative parts, at `2n - 1`, are `0`), and the bound
on the remainder. -/
def tnview (S G Dn ul uh tLo tHi : Nat) (lin : Bool) : TView :=
  let zs := List.replicate Dn 0
  if lin then
    ⟨tLo, tHi, inter ((List.range Dn).map fun i => if i = 0 then ul * 2 ^ S / 2 ^ G else 0) zs,
      inter ((List.range Dn).map fun i => if i = 0 then cdiv (uh * 2 ^ S) (2 ^ G) else 0) zs, 0⟩
  else
    let den := fun n => n.factorial * 2 ^ (n * (S + G))
    let td := 2 ^ (S + G) - 2 * tHi * uh
    let tn := tHi * 2 ^ G + 2 * uh * 2 ^ S
    ⟨tLo, tHi,
      inter ((List.range Dn).map fun i => hornerN (tanQ (i + 1)) tLo (2 ^ S) * ul ^ (i + 1) / den (i + 1)) zs,
      inter ((List.range Dn).map fun i =>
        cdiv (hornerN (tanQ (i + 1)) tHi (2 ^ S) * uh ^ (i + 1)) (den (i + 1))) zs,
      cdiv (hornerN (tanQ (Dn + 1)) tn td * uh ^ (Dn + 1) * 2 ^ S)
        (td ^ (Dn + 2) * (Dn + 1).factorial * 2 ^ (G * (Dn + 1)))⟩

/-- The view of a block from the enclosure `t` at its start. -/
def tnAt (C : TCfg) (G : TnCfg) (t : Nat × Nat) : TView :=
  tnview (tnS C G) G.G G.Dn G.ul G.uh t.1 t.2 G.lin

/-- The series of `tan` holds over the block: `U ≤ 1` and `2TU < 1`. -/
def tnOK (C : TCfg) (G : TnCfg) (t : Nat × Nat) : Bool :=
  G.lin || (Nat.ble G.uh (2 ^ G.G) && Nat.blt (2 * t.2 * G.uh) (2 ^ (tnS C G + G.G)))

/-- `k` blocks from block `b`, from `t`; the enclosure after them must lie in `tEnd`. -/
def blocksTn (C : TCfg) (G : TnCfg) (rows : List Nat) (exc : List (Nat × Nat)) (tEnd : Nat × Nat) :
    Nat → Nat → Nat × Nat → Bool
  | 0, _, t => Nat.ble tEnd.1 t.1 && Nat.ble t.2 tEnd.2
  | k + 1, b, t => tnOK C G t && blockT C (2 ^ G.L) rows rows (excAt exc b) (tnAt C G t) &&
      blocksTn C G rows exc tEnd k (b + 1) (stepA C.D (tnAt C G t))

/-- `b` steps of the enclosure. -/
def chainTn (C : TCfg) (G : TnCfg) : Nat → Nat × Nat → Nat × Nat
  | 0, t => t
  | b + 1, t => chainTn C G b (stepA C.D (tnAt C G t))

/-- The room the lanes need. -/
def tncfgOK (C : TCfg) (G : TnCfg) : Bool :=
  cfgOK C && C.D == 2 * G.Dn && Nat.ble (G.L * G.Dn) C.P && Nat.ble 1 G.Dn && Nat.ble G.Dn 16 &&
    Nat.ble G.L 20 && Nat.ble G.e0 (C.P + (150 - C.E))

/-- The check of blocks `b0 … b0 + nb - 1`, from `t0` at block `b0`, ending inside `tEnd`. -/
def checkTn (C : TCfg) (G : TnCfg) (exc : List (Nat × Nat)) (b0 nb : Nat) (t0 tEnd : Nat × Nat) :
    Bool :=
  tncfgOK C G && blocksTn C G (aRows C.W C.P G.L G.Dn) exc tEnd nb b0 t0

/-- The lanes `(lo, hi)` of a block from `t`. -/
def lanesTn (C : TCfg) (G : TnCfg) (t : Nat × Nat) : Nat × Nat :=
  let rows := aRows C.W C.P G.L G.Dn
  (blockLo C (2 ^ G.L) rows rows (tnAt C G t), blockHi C (2 ^ G.L) rows rows (tnAt C G t))

/-- The block from `t` holds: its series, its view, and its lanes are small. -/
def blockTnOK (C : TCfg) (G : TnCfg) (t : Nat × Nat) : Bool :=
  let rows := aRows C.W C.P G.L G.Dn
  tncfgOK C G && tnOK C G t && viewOK C (2 ^ G.L) rows rows (tnAt C G t) &&
    small C.W (C.P + 2) (2 ^ G.L) (lanesTn C G t).1 && small C.W (C.P + 2) (2 ^ G.L) (lanesTn C G t).2

/-- Lane `j` of the block from `t` checked alone, with the margin `⌈hi·K / 2^M⌉`. -/
def laneTn (C : TCfg) (G : TnCfg) (K M : Nat) (t : Nat × Nat) (j : Nat) : Bool :=
  let lo := lane C.W j (lanesTn C G t).1
  let hi := lane C.W j (lanesTn C G t).2
  let mg := cl M hi K
  blockTnOK C G t && Nat.ble (pow2 (C.P - 1)) lo && Nat.blt hi (pow2 (C.P + 2)) &&
    (Nat.ble (pow2 (C.P + 1)) lo || decide (SepG C.pt (gridS C.P C.E 1) lo hi mg)) &&
    (Nat.ble (pow2 C.P) lo || decide (SepG C.pt (gridS C.P C.E 0) lo hi mg)) &&
    (Nat.blt hi (pow2 (C.P + 1)) || decide (SepG C.pt (gridS C.P C.E 2) lo hi mg))

/-- Lane `j` of the block from `t` checked with no margin against the grid of binade `dd`, which
holds it, rounding to `N`: the proof of a hard case. -/
def hardTn (C : TCfg) (G : TnCfg) (t : Nat × Nat) (j dd N : Nat) : Bool :=
  let lo := lane C.W j (lanesTn C G t).1
  let hi := lane C.W j (lanesTn C G t).2
  blockTnOK C G t && Nat.ble 1 dd && Nat.ble dd 2 && Nat.ble (pow2 (C.P + dd - 1)) lo &&
    Nat.blt hi (pow2 (C.P + dd)) && decide (Sep (gridS C.P C.E dd) lo hi 0) &&
    sepN (gridS C.P C.E dd) hi 0 == N

/-! ## Regions -/

/-- A check of `f` over `nb` blocks, cut into `parts` (first block, number of blocks, enclosure at
the first block) that follow each other, the last ending inside `tEnd`. The excepted lanes are hard
cases (`hard`, each lane `J`), or each checked alone with the margin `⌈hi·Kx / 2^Mx⌉`. -/
structure RegionTn where
  C : TCfg
  G : TnCfg
  parts : List (Nat × Nat × (Nat × Nat))
  tEnd : Nat × Nat
  exc : List (Nat × Nat)
  Kx : Nat
  Mx : Nat
  hard : List Nat
  nb : Nat

/-- The enclosure that part `i` must end inside. -/
def RegionTn.target (R : RegionTn) (i : Nat) : Nat × Nat :=
  if i + 1 < R.parts.length then (R.parts.getD (i + 1) (0, 0, (0, 0))).2.2 else R.tEnd

/-- The parts follow each other from block 0 to `nb`. -/
def RegionTn.covers (R : RegionTn) : Bool :=
  R.parts.length != 0 && (R.parts.getD 0 (0, 0, (0, 0))).1 == 0 &&
    (List.range R.parts.length).all (fun i =>
      let p := R.parts.getD i (0, 0, (0, 0))
      if i + 1 < R.parts.length then (R.parts.getD (i + 1) (0, 0, (0, 0))).1 == p.1 + p.2.1
      else p.1 + p.2.1 == R.nb)

/-- The enclosure at block `b`, from the part that holds it. -/
def RegionTn.tAt (R : RegionTn) (b : Nat) : Nat × Nat :=
  match R.parts.find? (fun p => Nat.ble p.1 b && Nat.blt b (p.1 + p.2.1)) with
  | some p => chainTn R.C R.G (b - p.1) p.2.2
  | none => (0, 0)

/-- The excepted lanes: hard cases, or each checked alone. -/
def RegionTn.excOK (R : RegionTn) : Bool :=
  R.exc.all fun p => R.hard.contains (p.1 * 2 ^ R.G.L + p.2) ||
    laneTn R.C R.G R.Kx R.Mx (R.tAt p.1) p.2

/-- A hard case of a region: lane `J` in binade `dd` rounds to `N`. -/
def RegionTn.hardOK (R : RegionTn) (J dd N : Nat) : Bool :=
  hardTn R.C R.G (R.tAt (J / 2 ^ R.G.L)) (J % 2 ^ R.G.L) dd N

/-- A region whose parts and excepted lanes all pass. -/
structure RegionTn.OK (R : RegionTn) : Prop where
  cover : R.covers = true
  parts : ∀ i < R.parts.length, checkTn R.C R.G R.exc (R.parts.getD i (0, 0, (0, 0))).1
    (R.parts.getD i (0, 0, (0, 0))).2.1 (R.parts.getD i (0, 0, (0, 0))).2.2 (R.target i) = true
  exc : R.excOK = true

end Mathri.LaneGeo
