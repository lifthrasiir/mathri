/-
The lanes of `tanh` on packed rows, checked by Lean's kernel.

`tanh z` along `z = c + j·h` (lane `j` of a block that starts at `c`) is no sum of geometric
sequences. But with `E = e^(2c)`, `p = 1/(1 + E)`, `q = 1 - p` and `X = e^(2jh) - 1 ≥ 0`, it is
`1 - 2p/(1 + q·X)`, a series in the powers of `X`:

  `tanh(c + jh) = (1 - 2p) + Σ_{n=1}^{D} (-1)^(n+1)·2p·q^n·X^n + r`,  `|r| ≤ 2p·q^(D+1)·X^(D+1)`.

* `powRows`: the rows of `X^n`, `n = 1 … D`, by doubling. Lane `j + m` holds
  `(X_j·ρ + ρ - 1)^n = Σ_k C(n,k)·ρ^k·(ρ - 1)^(n-k)·X_j^k` with `ρ = e^(2mh)`: a sum of
  nonnegative terms, rounded down (`fl`) for the lower rows and up (`cl`) for the upper.
* `tview`: a block's scalars from an enclosure of its `E`: `1 - 2p`, the coefficients `2p·q^n` and
  the bound on `r`, all times `2^(150 - E)` for the lanes' exponent `E` of `TCfg`.
* `checkT`: each block's lanes against the grid, as `Mathri.LaneGeo.checkH` does. The scalar `E` of
  block `b` is `e^(2·z0)·(e^(2·2^L·h))^b`, carried from block to block.

The soundness proofs are in `Mathri.F32.TanhReal`.
-/
module

public import Mathri.F32.LaneHyp

@[expose] public section

namespace Mathri.LaneGeo

open FloatLib.Numerics.Packed

/-! ## Kernel programs -/

/-- `m` applications of `op · c`. -/
def iter (op : Nat → Nat → Nat) (c : Nat) : Nat → Nat → Nat
  | 0, x => x
  | m + 1, x => iter op c m (op x c)

/-- `2^P·C(n,k)·ρ^k·(ρ - 1)^(n-k)`, from `r` of `2^P·ρ`, rounded by `op`. -/
def pcoef (op : Nat → Nat → Nat) (P r n k : Nat) : Nat :=
  iter op (r - pow2 P) (n - k) (iter op r k (n.choose k * pow2 P))

/-- `f 0 + f 1 + … + f (K - 1)`. -/
def rsum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | K + 1 => rsum f K + f K

/-- The upper half of the row of `X^n` (`1 ≤ n`), from the rows `rs` of `X^1, X^2, …` over `m`
lanes: `ρ` is enclosed by `r`, the rounding is `op` on scalars and `rop` on rows. -/
def upRow (W P m : Nat) (op : Nat → Nat → Nat) (rop : Nat → Nat → Nat) (rs : List Nat)
    (r n : Nat) : Nat :=
  ones W m * pcoef op P r n 0 + rsum (fun k => rop (rs.getD k 0) (pcoef op P r n (k + 1))) n

/-- The rows of `X^1 … X^D` by doubling, from `m` lanes: `cs` holds the enclosures of
`2^P·ρ^(2^i)`. Every coefficient lies below `2^Q`, every lane below `2^B`. -/
def powRows (W P B Q D : Nat) : List (Nat × Nat) → Nat → List Nat → List Nat → Bool →
    List Nat × List Nat × Bool
  | (rl, rh) :: cs, m, los, his, ok =>
    let ul := (List.range D).map fun i => upRow W P m (fl P) (rowFl W P m) los rl (i + 1)
    let uh := (List.range D).map fun i => upRow W P m (cl P) (rowCl W P m) his rh (i + 1)
    powRows W P B Q D cs (2 * m) (List.zipWith (fun a u => a + (u <<< (W * m))) los ul)
      (List.zipWith (fun a u => a + (u <<< (W * m))) his uh)
      (ok && Nat.ble (pow2 P) rl && ul.all (small W B m) && uh.all (small W B m) &&
        (List.range D).all fun i => (List.range (i + 2)).all fun k =>
          Nat.blt (pcoef (cl P) P rh (i + 1) k) (pow2 Q))
  | [], _, los, his, ok => (los, his, ok)

/-- The scalars of a block: `tLo, tHi` of `1 - 2p`, `aLo, aHi` of `2p·q^n` (`n = 1 … D`) and `eps`
of the remainder, all times `2^P·2^sh`. -/
structure TView where
  tLo : Nat
  tHi : Nat
  aLo : List Nat
  aHi : List Nat
  eps : Nat

/-- A block's scalars, from `eLo, eHi` of `2^P·E` and `dHi` of `2^P` times a bound on `X`. -/
def tview (P D sh eLo eHi dHi : Nat) : TView :=
  let pLo := pow2 (2 * P) / (pow2 P + eHi)
  let pHi := (pow2 (2 * P) + (pow2 P + eLo) - 1) / (pow2 P + eLo)
  let qLo := pow2 P - pHi
  let qHi := pow2 P - pLo
  ⟨(pow2 P - 2 * pHi) * pow2 sh, (pow2 P - 2 * pLo) * pow2 sh,
    (List.range D).map fun n => iter (fl P) qLo (n + 1) (2 * pLo * pow2 sh),
    (List.range D).map fun n => iter (cl P) qHi (n + 1) (2 * pHi * pow2 sh),
    iter (cl P) dHi (D + 1) (iter (cl P) qHi (D + 1) (2 * pHi * pow2 sh))⟩

/-- The parameters of a check of `tanh`: lane width `W`, fraction bits `P` (lanes below
`2^(P+2)`), scalars below `2^Q`, the margin `⌈hi·K / 2^M⌉`, `D` powers of `X`, the lanes'
exponent `E` (they hold `2^P·tanh z / 2^(E-150)`), and the points of the grid (`pt`) or its
midpoints. -/
structure TCfg where
  W : Nat
  P : Nat
  Q : Nat
  K : Nat
  M : Nat
  D : Nat
  E : Nat
  pt : Bool

/-- `Σ` of the terms of even index `i` (`par = 0`, the odd powers `i + 1`) or odd index (`par = 1`),
each row `rs[i]` times `cf[i]` rounded by `rop`. -/
def parSum (D par : Nat) (rop : Nat → Nat → Nat) (rs cf : List Nat) : Nat :=
  rsum (fun i => if i % 2 = par then rop (rs.getD i 0) (cf.getD i 0) else 0) D

/-- The lower lanes of a block of `m` lanes. -/
def blockLo (C : TCfg) (m : Nat) (los his : List Nat) (v : TView) : Nat :=
  (ones C.W m * (v.tLo - v.eps) + parSum C.D 0 (rowFl C.W C.P m) los v.aLo) -
    parSum C.D 1 (rowCl C.W C.P m) his v.aHi

/-- The upper lanes of a block of `m` lanes. -/
def blockHi (C : TCfg) (m : Nat) (los his : List Nat) (v : TView) : Nat :=
  (ones C.W m * (v.tHi + v.eps) + parSum C.D 0 (rowCl C.W C.P m) his v.aHi) -
    parSum C.D 1 (rowFl C.W C.P m) los v.aLo

/-- The scalars of a block fit, and what is subtracted from its lanes stays below their
constant. -/
def viewOK (C : TCfg) (m : Nat) (los his : List Nat) (v : TView) : Bool :=
  Nat.ble (pow2 (C.P - 2) + v.eps) v.tLo && Nat.ble v.tLo v.tHi && Nat.blt (v.tHi + v.eps) (pow2 C.Q) &&
    v.aLo.all (Nat.blt · (pow2 C.Q)) && v.aHi.all (Nat.blt · (pow2 C.Q)) &&
    small C.W (C.P - 2) m (parSum C.D 1 (rowCl C.W C.P m) his v.aHi) &&
    small C.W (C.P - 2) m (parSum C.D 1 (rowFl C.W C.P m) los v.aLo)

/-- The check of one block of `m` lanes with scalars `v`. -/
def blockT (C : TCfg) (m : Nat) (los his : List Nat) (ks : List Nat) (v : TView) : Bool :=
  let lo := blockLo C m los his v
  let hi := blockHi C m los his v
  let mg := rowCl C.W C.M m hi C.K
  viewOK C m los his v && small C.W (C.P + 2) m lo && small C.W (C.P + 2) m hi &&
    allGe C.W (C.P - 1) m lo && sepRow C.W C.pt (gridS C.P C.E 1) m lo hi mg ks &&
    (allGe C.W C.P m lo || sepRow C.W C.pt (gridS C.P C.E 0) m lo hi mg ks) &&
    (small C.W (C.P + 1) m hi || sepRow C.W C.pt (gridS C.P C.E 2) m lo hi mg ks)

/-- The view of a block from the enclosure `(eLo, eHi)` of its `E`, with `r` of `e^(2·2^L·h)`. -/
def tviewOf (C : TCfg) (rHi : Nat) (e : Nat × Nat) : TView :=
  tview C.P C.D (150 - C.E) e.1 e.2 (rHi - pow2 C.P)

/-- One block's step of the enclosure of `E`: times `r`. -/
def stepT (P : Nat) (r : Nat × Nat) (e : Nat × Nat) : Nat × Nat := (fl P e.1 r.1, cl P e.2 r.2)

/-- `b` steps. -/
def chainT (P : Nat) (r : Nat × Nat) : Nat → Nat × Nat → Nat × Nat
  | 0, e => e
  | b + 1, e => chainT P r b (stepT P r e)

/-- Blocks `b, b + 1, …` (`k` of them), from the enclosure `e` of block `b`'s `E`. -/
def blocksT (C : TCfg) (m : Nat) (los his : List Nat) (r : Nat × Nat) (exc : List (Nat × Nat)) :
    Nat → Nat → Nat × Nat → Bool
  | 0, _, _ => true
  | k + 1, b, e => blockT C m los his (excAt exc b) (tviewOf C r.2 e) &&
      blocksT C m los his r exc k (b + 1) (stepT C.P r e)

/-- The rows of the powers of `X` of a region with level constants `cs`. -/
def tRows (C : TCfg) (cs : List (Nat × Nat)) : List Nat × List Nat × Bool :=
  powRows C.W C.P (C.P + 1) C.Q C.D cs 1 (List.replicate C.D 0) (List.replicate C.D 0) true

/-- The room the lanes need. -/
def cfgOK (C : TCfg) : Bool :=
  Nat.ble 26 C.P && Nat.ble (C.P + 1 + C.Q + 9) C.W && Nat.ble (2 * (C.P + 2) + 1) C.W &&
    Nat.ble C.P C.Q && Nat.ble C.M (C.P + 2) && Nat.blt C.K (pow2 (C.P + 2)) && Nat.ble C.E 150 &&
    Nat.ble 1 C.D && Nat.ble C.D 200

/-- The check of blocks `b0 … b0 + nb - 1`, from the enclosure `e0` of block 0's `E`. -/
def checkT (C : TCfg) (cs : List (Nat × Nat)) (e0 r : Nat × Nat) (exc : List (Nat × Nat))
    (b0 nb : Nat) : Bool :=
  let rows := tRows C cs
  rows.2.2 && cfgOK C && Nat.ble (pow2 C.P) r.1 &&
    blocksT C (pow2 cs.length) rows.1 rows.2.1 r exc nb b0 (chainT C.P r b0 e0)

instance (pt : Bool) (s lo hi mg : Nat) : Decidable (SepG pt s lo hi mg) := by
  cases pt <;> unfold SepG <;> infer_instance

/-- Lane `j` checked alone, with the margin `⌈hi·K / 2^M⌉`, from the rows `rows`. -/
def laneT (C : TCfg) (K M L : Nat) (rows : List Nat × List Nat × Bool) (e0 r : Nat × Nat)
    (j : Nat) : Bool :=
  let v := tviewOf C r.2 (chainT C.P r (j / 2 ^ L) e0)
  let bl := blockLo C (2 ^ L) rows.1 rows.2.1 v
  let bh := blockHi C (2 ^ L) rows.1 rows.2.1 v
  let lo := lane C.W (j % 2 ^ L) bl
  let hi := lane C.W (j % 2 ^ L) bh
  let mg := cl M hi K
  viewOK C (2 ^ L) rows.1 rows.2.1 v && small C.W (C.P + 2) (2 ^ L) bl &&
    small C.W (C.P + 2) (2 ^ L) bh &&
    Nat.ble (pow2 (C.P - 1)) lo && Nat.blt hi (pow2 (C.P + 2)) &&
    (Nat.ble (pow2 (C.P + 1)) lo || decide (SepG C.pt (gridS C.P C.E 1) lo hi mg)) &&
    (Nat.ble (pow2 C.P) lo || decide (SepG C.pt (gridS C.P C.E 0) lo hi mg)) &&
    (Nat.blt hi (pow2 (C.P + 1)) || decide (SepG C.pt (gridS C.P C.E 2) lo hi mg))

/-- Lane `j` checked with no margin against the grid of binade `dd`, which holds it, rounding to
`N`: the proof of a hard case. -/
def hardT (C : TCfg) (L : Nat) (rows : List Nat × List Nat × Bool) (e0 r : Nat × Nat)
    (j dd N : Nat) : Bool :=
  let v := tviewOf C r.2 (chainT C.P r (j / 2 ^ L) e0)
  let bl := blockLo C (2 ^ L) rows.1 rows.2.1 v
  let bh := blockHi C (2 ^ L) rows.1 rows.2.1 v
  let lo := lane C.W (j % 2 ^ L) bl
  let hi := lane C.W (j % 2 ^ L) bh
  viewOK C (2 ^ L) rows.1 rows.2.1 v && small C.W (C.P + 2) (2 ^ L) bl &&
    small C.W (C.P + 2) (2 ^ L) bh &&
    Nat.ble 1 dd && Nat.ble dd 2 && Nat.ble (pow2 (C.P + dd - 1)) lo &&
    Nat.blt hi (pow2 (C.P + dd)) && decide (Sep (gridS C.P C.E dd) lo hi 0) &&
    sepN (gridS C.P C.E dd) hi 0 == N

/-- Lane `j` of a check of points (`pt`), near one point: within the margin, the only point of the
grid of binade `dd` is `N·2^s`, `N < 2^24`, with `2^23 ≤ N` when the binade is normal. -/
def nearT (C : TCfg) (L : Nat) (rows : List Nat × List Nat × Bool) (e0 r : Nat × Nat)
    (j dd N : Nat) : Bool :=
  let v := tviewOf C r.2 (chainT C.P r (j / 2 ^ L) e0)
  let bl := blockLo C (2 ^ L) rows.1 rows.2.1 v
  let bh := blockHi C (2 ^ L) rows.1 rows.2.1 v
  let lo := lane C.W (j % 2 ^ L) bl
  let hi := lane C.W (j % 2 ^ L) bh
  let mg := cl C.M hi C.K
  let s := gridS C.P C.E dd
  viewOK C (2 ^ L) rows.1 rows.2.1 v && small C.W (C.P + 2) (2 ^ L) bl &&
    small C.W (C.P + 2) (2 ^ L) bh &&
    Nat.ble dd 2 && Nat.ble (pow2 (C.P + dd - 1) + mg) lo &&
    Nat.blt (hi + mg) (pow2 (C.P + dd)) &&
    (Nat.blt (C.E + dd) 25 || Nat.ble (pow2 23) N) && Nat.blt N (pow2 24) &&
    Nat.blt ((N - 1) * pow2 s + mg) lo && Nat.blt (hi + mg) ((N + 1) * pow2 s)

/-! ## Regions -/

/-- A check of `tanh` over `nb` blocks of `2^L` lanes (`L = cs.length`), cut into `parts` (first
block, number of blocks) that the kernel checks apart. The excepted lanes are hard cases (`hard`,
each lane `J`), or each checked alone with the margin `⌈hi·Kx / 2^Mx⌉`. -/
structure RegionT where
  C : TCfg
  cs : List (Nat × Nat)
  e0 : Nat × Nat
  r : Nat × Nat
  exc : List (Nat × Nat)
  Kx : Nat
  Mx : Nat
  hard : List Nat
  nb : Nat
  parts : List (Nat × Nat)

/-- Every block is in a part. -/
def RegionT.covers (R : RegionT) : Bool :=
  (List.range R.nb).all fun b => R.parts.any fun p => Nat.ble p.1 b && Nat.blt b (p.1 + p.2)

/-- The excepted lanes: hard cases, or each checked alone. -/
def RegionT.excOK (R : RegionT) : Bool :=
  let rows := tRows R.C R.cs
  rows.2.2 && R.exc.all fun p => R.hard.contains (p.1 * 2 ^ R.cs.length + p.2) ||
    laneT R.C R.Kx R.Mx R.cs.length rows R.e0 R.r (p.1 * 2 ^ R.cs.length + p.2)

/-- A hard case of a region: lane `j` in binade `dd` rounds to `N`. -/
def RegionT.hardOK (R : RegionT) (j dd N : Nat) : Bool :=
  let rows := tRows R.C R.cs
  rows.2.2 && hardT R.C R.cs.length rows R.e0 R.r j dd N

/-- An excepted lane of a region of points, near the one point `N·2^s` (`nearT`). -/
def RegionT.nearOK (R : RegionT) (j dd N : Nat) : Bool :=
  let rows := tRows R.C R.cs
  rows.2.2 && nearT R.C R.cs.length rows R.e0 R.r j dd N

/-- A region whose parts and excepted lanes all pass. -/
structure RegionT.OK (R : RegionT) : Prop where
  cover : R.covers = true
  parts : ∀ p ∈ R.parts, checkT R.C R.cs R.e0 R.r R.exc p.1 p.2 = true
  exc : R.excOK = true

end Mathri.LaneGeo
