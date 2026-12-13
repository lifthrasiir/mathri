/-
Two geometric sequences on packed rows, `A·ρ^n ± B·τ^n`, checked by Lean's kernel: the lanes of
`sinh` and `cosh` (`τ = 1/ρ`).

As in `Mathri.LaneGeo.checkS`, each block scales base rows by block scalars carried from block to
block, and halves them when the upper scalar of its first lane reaches `2·2^P`, so that the lanes
of block `b` hold `2^P·V·2^(150-E_b)` in `[1/2, 4)`. Here a block has two pairs of scalars,
`(aLo, aHi)` of `A·ρ^n` and `(bLo, bHi)` of `B·τ^n`, and its lanes are their sum (`sg`) or their
difference. The scalars may exceed `2^(P+2)`, up to `2^Q`, when the difference cancels.

* `checkH_sound`: a passing check, lane by lane, as `LaneOK` of the lane scalars `lnLo`, `lnHi`.
* `laneH_sound`: one lane checked alone (`laneH`), with a margin of its own: the excepted lanes.
  Alone, a lane is checked only against the grids of the binades it meets.
* `hardH`: a hard case, one lane checked with no margin, rounding to a given word.
* `nearH`: in a check of points (`pt`), an excepted lane with exactly one binary32 number within
  its margin.

The real enclosures are in `Mathri.F32.HypReal`.
-/
module

public import Mathri.F32.LaneScale

@[expose] public section

namespace Mathri.LaneGeo

open FloatLib.Numerics.Packed

/-! ## Kernel programs -/

/-- The scalars of a block: `(aLo, aHi)` of `A·ρ^n`, `(bLo, bHi)` of `B·τ^n`, block exponent `E`. -/
structure HSt where
  aLo : Nat
  aHi : Nat
  bLo : Nat
  bHi : Nat
  E : Nat

/-- The upper scalar of the first lane of a block: `A + B` (`sg`) or `A - B`. -/
def HSt.dHi (sg : Bool) (st : HSt) : Nat := if sg then st.aHi + st.bHi else st.aHi - st.bLo

/-- One block's step of the scalars: times `r` and `s`, all halved when `dHi` reaches `2·2^P`. -/
def stepH (P : Nat) (sg : Bool) (rLo rHi sLo sHi : Nat) (st : HSt) : HSt :=
  let n : HSt := ⟨fl P st.aLo rLo, cl P st.aHi rHi, fl P st.bLo sLo, cl P st.bHi sHi, st.E⟩
  if pow2 (P + 1) ≤ n.dHi sg then ⟨n.aLo / 2, (n.aHi + 1) / 2, n.bLo / 2, (n.bHi + 1) / 2, st.E + 1⟩
  else n

/-- `b` steps of the scalars. -/
def chainH (P : Nat) (sg : Bool) (rLo rHi sLo sHi : Nat) : Nat → HSt → HSt
  | 0, st => st
  | b + 1, st => chainH P sg rLo rHi sLo sHi b (stepH P sg rLo rHi sLo sHi st)

/-- The lower scalar of a lane from the scalars `st` and the base scalars `c` (of `ρ`, rounded
down) and `dl`, `dh` (of `τ`, rounded down and up). -/
def hLo (P : Nat) (sg : Bool) (c dl dh : Nat) (st : HSt) : Nat :=
  if sg then fl P c st.aLo + fl P dl st.bLo else fl P c st.aLo - cl P dh st.bHi

/-- The upper scalar of a lane, from `c` of `ρ` rounded up. -/
def hHi (P : Nat) (sg : Bool) (c dl dh : Nat) (st : HSt) : Nat :=
  if sg then cl P c st.aHi + cl P dh st.bHi else cl P c st.aHi - fl P dl st.bLo

/-- The lower scalar of lane `k` of a block. -/
def lnLo (P : Nat) (sg : Bool) (cLo dLo dHi : List Nat) (st : HSt) (k : Nat) : Nat :=
  hLo P sg (geo (fl P) (pow2 P) cLo k) (geo (fl P) (pow2 P) dLo k) (geo (cl P) (pow2 P) dHi k) st

/-- The upper scalar of lane `k` of a block. -/
def lnHi (P : Nat) (sg : Bool) (cHi dLo dHi : List Nat) (st : HSt) (k : Nat) : Nat :=
  hHi P sg (geo (cl P) (pow2 P) cHi k) (geo (fl P) (pow2 P) dLo k) (geo (cl P) (pow2 P) dHi k) st

/-- `hLo` on every lane of the base rows `cL`, `dL`, `dH`. -/
def rowLoH (W P n : Nat) (sg : Bool) (cL dL dH : Nat) (st : HSt) : Nat :=
  if sg then rowFl W P n cL st.aLo + rowFl W P n dL st.bLo
  else rowFl W P n cL st.aLo - rowCl W P n dH st.bHi

/-- `hHi` on every lane of the base rows `cH`, `dL`, `dH`. -/
def rowHiH (W P n : Nat) (sg : Bool) (cH dL dH : Nat) (st : HSt) : Nat :=
  if sg then rowCl W P n cH st.aHi + rowCl W P n dH st.bHi
  else rowCl W P n cH st.aHi - rowFl W P n dL st.bLo

/-- Every lane of the `n`-lane row, each below `2^(B+3)`, is at least `2^B`. -/
def allGe (W B n row : Nat) : Bool :=
  (((row + ones W n * (pow2 (B + 3) - pow2 B)) >>> (B + 3)) &&& mask W n (W - (B + 3))) == ones W n

/-- The parameters of a check of two sequences: lane width `W`, fraction bits `P` (lanes below
`2^(P+2)`), scalars below `2^Q`, the margin `⌈hi·K / 2^M⌉`, the sum (`sg`) or the difference, and
the points of the grid (`pt`) or its midpoints. -/
structure HCfg where
  W : Nat
  P : Nat
  Q : Nat
  K : Nat
  M : Nat
  sg : Bool
  pt : Bool

/-- The check of one block with scalars `st`. -/
def blockH (C : HCfg) (n cL cH dL dH : Nat) (ks : List Nat) (st : HSt) : Bool :=
  let lo := rowLoH C.W C.P n C.sg cL dL dH st
  let hi := rowHiH C.W C.P n C.sg cH dL dH st
  let mg := rowCl C.W C.M n hi C.K
  Nat.blt st.aLo (pow2 C.Q) && Nat.blt st.aHi (pow2 C.Q) && Nat.blt st.bLo (pow2 C.Q) &&
    Nat.blt st.bHi (pow2 C.Q) && (C.sg || (Nat.ble st.bHi st.aLo && Nat.ble st.bLo st.aHi)) &&
    small C.W (C.P + 2) n lo && small C.W (C.P + 2) n hi && allGe C.W (C.P - 1) n lo &&
    sepRow C.W C.pt (gridS C.P st.E 1) n lo hi mg ks &&
    (allGe C.W C.P n lo || sepRow C.W C.pt (gridS C.P st.E 0) n lo hi mg ks) &&
    (small C.W (C.P + 1) n hi || sepRow C.W C.pt (gridS C.P st.E 2) n lo hi mg ks)

/-- Blocks `b, b + 1, …` (`k` of them), from the scalars `st` of block `b`. -/
def blocksH (C : HCfg) (n cL cH dL dH rLo rHi sLo sHi : Nat) (exc : List (Nat × Nat)) :
    Nat → Nat → HSt → Bool
  | 0, _, _ => true
  | k + 1, b, st => blockH C n cL cH dL dH (excAt exc b) st &&
      blocksH C n cL cH dL dH rLo rHi sLo sHi exc k (b + 1) (stepH C.P C.sg rLo rHi sLo sHi st)

/-- The check of blocks `b0 … b0 + nb - 1`, from the scalars `st0` of block 0: `cLo`, `cHi` hold
`2^P·ρ^(2^i)`, `dLo`, `dHi` hold `2^P·τ^(2^i)`, and `r`, `s` the steps `ρ^(2^L)`, `τ^(2^L)`. -/
def checkH (C : HCfg) (cLo cHi dLo dHi : List Nat) (st0 : HSt) (rLo rHi sLo sHi : Nat)
    (exc : List (Nat × Nat)) (b0 nb : Nat) : Bool :=
  let rc := geoRows C.W C.P (C.P + 2) cLo cHi 1 (pow2 C.P) (pow2 C.P) true
  let rd := geoRows C.W C.P (C.P + 2) dLo dHi 1 (pow2 C.P) (pow2 C.P) true
  rc.2.2 && rd.2.2 && Nat.beq cLo.length cHi.length && Nat.beq cLo.length dLo.length &&
    Nat.beq cLo.length dHi.length && Nat.ble (C.P + C.Q + 4) C.W &&
    Nat.ble (2 * (C.P + 2) + 1) C.W && Nat.ble 26 C.P && Nat.ble C.M (C.P + 2) &&
    Nat.blt C.K (pow2 (C.P + 2)) &&
    cLo.all (Nat.ble (pow2 C.P)) && cHi.all (Nat.ble (pow2 C.P)) &&
    dLo.all (fun d => Nat.ble d (pow2 C.P)) && dHi.all (fun d => Nat.ble d (pow2 C.P)) &&
    blocksH C (pow2 cLo.length) rc.1 rc.2.1 rd.1 rd.2.1 rLo rHi sLo sHi exc nb b0
      (chainH C.P C.sg rLo rHi sLo sHi b0 st0)

instance (s lo hi mg : Nat) : Decidable (SepPt s lo hi mg) := by unfold SepPt; infer_instance

instance (pt : Bool) (s lo hi mg : Nat) : Decidable (SepG pt s lo hi mg) := by
  cases pt <;> unfold SepG <;> infer_instance

/-- Lane `j` checked alone, with the margin `⌈hi·K / 2^M⌉`. -/
def laneH (C : HCfg) (K M : Nat) (cLo cHi dLo dHi : List Nat) (st0 : HSt) (rLo rHi sLo sHi : Nat)
    (j : Nat) : Bool :=
  let st := chainH C.P C.sg rLo rHi sLo sHi (j / 2 ^ cLo.length) st0
  let lo := lnLo C.P C.sg cLo dLo dHi st (j % 2 ^ cLo.length)
  let hi := lnHi C.P C.sg cHi dLo dHi st (j % 2 ^ cLo.length)
  let mg := cl M hi K
  Nat.ble (pow2 (C.P - 1)) lo && Nat.blt hi (pow2 (C.P + 2)) &&
    (Nat.ble (pow2 (C.P + 1)) lo || decide (SepG C.pt (gridS C.P st.E 1) lo hi mg)) &&
    (Nat.ble (pow2 C.P) lo || decide (SepG C.pt (gridS C.P st.E 0) lo hi mg)) &&
    (Nat.blt hi (pow2 (C.P + 1)) || decide (SepG C.pt (gridS C.P st.E 2) lo hi mg))

/-- Lane `j` checked with no margin against the grid of binade `dd`, which holds it, rounding to
`N`, with block exponent `E`: the proof of a hard case. -/
def hardH (C : HCfg) (cLo cHi dLo dHi : List Nat) (st0 : HSt) (rLo rHi sLo sHi : Nat)
    (j dd N E : Nat) : Bool :=
  let st := chainH C.P C.sg rLo rHi sLo sHi (j / 2 ^ cLo.length) st0
  let lo := lnLo C.P C.sg cLo dLo dHi st (j % 2 ^ cLo.length)
  let hi := lnHi C.P C.sg cHi dLo dHi st (j % 2 ^ cLo.length)
  Nat.beq st.E E && Nat.ble 1 dd && Nat.ble dd 2 && Nat.ble (pow2 (C.P + dd - 1)) lo &&
    Nat.blt hi (pow2 (C.P + dd)) && decide (Sep (gridS C.P E dd) lo hi 0) &&
    sepN (gridS C.P E dd) hi 0 == N

/-- Lane `j` of a check of points (`pt`), near one point: within the margin `⌈hi·K / 2^M⌉`, the only
point of the grid of binade `dd` (block exponent `E`) is `N·2^s`, `N < 2^24`, with `2^23 ≤ N` when
the binade is normal (`25 ≤ E + dd`). Its binary32 word is `nearWord E dd N`. -/
def nearH (C : HCfg) (cLo cHi dLo dHi : List Nat) (st0 : HSt) (rLo rHi sLo sHi : Nat)
    (j dd N E : Nat) : Bool :=
  let st := chainH C.P C.sg rLo rHi sLo sHi (j / 2 ^ cLo.length) st0
  let lo := lnLo C.P C.sg cLo dLo dHi st (j % 2 ^ cLo.length)
  let hi := lnHi C.P C.sg cHi dLo dHi st (j % 2 ^ cLo.length)
  let mg := cl C.M hi C.K
  let s := gridS C.P E dd
  Nat.beq st.E E && Nat.ble dd 2 && Nat.ble (pow2 (C.P + dd - 1) + mg) lo &&
    Nat.blt (hi + mg) (pow2 (C.P + dd)) &&
    (Nat.blt (E + dd) 25 || Nat.ble (pow2 23) N) && Nat.blt N (pow2 24) &&
    Nat.blt ((N - 1) * pow2 s + mg) lo && Nat.blt (hi + mg) ((N + 1) * pow2 s)

/-! ## Regions -/

/-- A check of two sequences over `nb` blocks of `2^L` lanes (`L = cLo.length`), cut into `parts`
(first block, number of blocks) that the kernel checks apart. The excepted lanes are hard cases
(`hard`, each lane `J`), or each checked alone with the margin `⌈hi·Kx / 2^Mx⌉`. -/
structure RegionH where
  C : HCfg
  cLo : List Nat
  cHi : List Nat
  dLo : List Nat
  dHi : List Nat
  st0 : HSt
  rLo : Nat
  rHi : Nat
  sLo : Nat
  sHi : Nat
  exc : List (Nat × Nat)
  Kx : Nat
  Mx : Nat
  hard : List Nat
  nb : Nat
  parts : List (Nat × Nat)

/-- Every block is in a part. -/
def RegionH.covers (R : RegionH) : Bool :=
  (List.range R.nb).all fun b => R.parts.any fun p => Nat.ble p.1 b && Nat.blt b (p.1 + p.2)

/-- The excepted lanes: hard cases, or each checked alone. -/
def RegionH.excOK (R : RegionH) : Bool :=
  R.exc.all fun p => R.hard.contains (p.1 * 2 ^ R.cLo.length + p.2) ||
    laneH R.C R.Kx R.Mx R.cLo R.cHi R.dLo R.dHi R.st0 R.rLo R.rHi R.sLo R.sHi
      (p.1 * 2 ^ R.cLo.length + p.2)

/-- An excepted lane of a region of points, near the one point `N·2^s` (`nearH`). -/
def RegionH.nearOK (R : RegionH) (j dd N E : Nat) : Bool :=
  nearH R.C R.cLo R.cHi R.dLo R.dHi R.st0 R.rLo R.rHi R.sLo R.sHi j dd N E

/-- A hard case of a region: lane `j`, in binade `dd` of block exponent `E`, rounds to `N`. -/
def RegionH.hardOK (R : RegionH) (j dd N E : Nat) : Bool :=
  hardH R.C R.cLo R.cHi R.dLo R.dHi R.st0 R.rLo R.rHi R.sLo R.sHi j dd N E

/-- A region whose parts and excepted lanes all pass. -/
structure RegionH.OK (R : RegionH) : Prop where
  cover : R.covers = true
  parts : ∀ p ∈ R.parts,
    checkH R.C R.cLo R.cHi R.dLo R.dHi R.st0 R.rLo R.rHi R.sLo R.sHi R.exc p.1 p.2 = true
  exc : R.excOK = true

/-! ## Soundness -/

section Sound

variable {W : Nat}

theorem chainH_succ (P : Nat) (sg : Bool) (rLo rHi sLo sHi b : Nat) (st : HSt) :
    chainH P sg rLo rHi sLo sHi (b + 1) st = chainH P sg rLo rHi sLo sHi b (stepH P sg rLo rHi sLo sHi st) :=
  rfl

private theorem chainH_add (P : Nat) (sg : Bool) (rLo rHi sLo sHi : Nat) :
    ∀ b i st, chainH P sg rLo rHi sLo sHi i (chainH P sg rLo rHi sLo sHi b st) =
      chainH P sg rLo rHi sLo sHi (b + i) st
  | 0, i, st => by simp [chainH]
  | b + 1, i, st => by
    rw [show b + 1 + i = b + i + 1 by omega]; exact chainH_add P sg rLo rHi sLo sHi b i _

theorem row_add (hW : 1 ≤ W) {n u v : Nat} {f g : Nat → Nat} (hu : Row W n f u) (hv : Row W n g v)
    (h : ∀ k < n, f k + g k < 2 ^ W) : Row W n (fun k => f k + g k) (u + v) := by
  have hadd : ∀ j, lane W j u + lane W j v < 2 ^ W := by
    intro j
    rw [lane_row' hu, lane_row' hv]
    split
    · exact h j ‹_›
    · simp
  refine ⟨?_, fun k hk => by rw [lane_add hadd, hu.2 k hk, hv.2 k hk]⟩
  have hle : u + v ≤ mask W n W := le_of_lane_le hW fun j => by
    rw [lane_add hadd, lane_mask hW le_rfl, lane_row' hu, lane_row' hv]
    split
    · have := h j ‹_›; omega
    · simp
  exact lt_of_le_of_lt hle (mask_lt le_rfl)

theorem row_sub (hW : 1 ≤ W) {n u v : Nat} {f g : Nat → Nat} (hu : Row W n f u) (hv : Row W n g v)
    (h : ∀ k < n, g k ≤ f k) : Row W n (fun k => f k - g k) (u - v) := by
  have hle : ∀ j, lane W j v ≤ lane W j u := by
    intro j
    rw [lane_row' hu, lane_row' hv]
    split
    · exact h j ‹_›
    · exact le_rfl
  exact ⟨lt_of_le_of_lt (Nat.sub_le _ _) hu.1,
    fun k hk => by rw [lane_sub hW hle, hu.2 k hk, hv.2 k hk]⟩

theorem allGe_sound (hW : 1 ≤ W) {B n u : Nat} {f : Nat → Nat} (hBW : B + 4 ≤ W)
    (hu : Row W n f u) (hf : ∀ k < n, f k < 2 ^ (B + 3)) (h : allGe W B n u = true) :
    ∀ k < n, 2 ^ B ≤ f k := by
  intro k hk
  have h0 : ((u + ones W n * (pow2 (B + 3) - pow2 B)) >>> (B + 3)) &&& mask W n (W - (B + 3)) =
      ones W n := by simpa [allGe] using h
  have h8 : 2 ^ (B + 3) = 2 ^ B * 8 := by rw [Nat.pow_add]
  have h16 : 2 ^ B * 16 ≤ 2 ^ W := by
    rw [show 16 = 2 ^ 4 by rfl, ← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) hBW
  rw [pow2_eq, pow2_eq] at h0
  have hB0 := Nat.two_pow_pos B
  have hc : 2 ^ (B + 3) - 2 ^ B < 2 ^ W := by omega
  have := congrArg (lane W k) h0
  rw [lane_shr_mask hW (by omega), ite_pos' hk, lane_ones hW, ite_pos' hk,
    lane_add_const hW hu (fun k hk => by have := hf k hk; omega) hc hk,
    Nat.shiftRight_eq_div_pow] at this
  have hfk := hf k hk
  by_contra hlt
  have : f k + (2 ^ (B + 3) - 2 ^ B) < 2 ^ (B + 3) := by omega
  rw [Nat.div_eq_of_lt this] at *
  omega

private theorem fl_le_self {P a c : Nat} (hc : c ≤ 2 ^ P) : fl P a c ≤ a := by
  unfold fl; rw [Nat.shiftRight_eq_div_pow]
  exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right a hc)

private theorem cl_le_self {P a c : Nat} (hc : c ≤ 2 ^ P) : cl P a c ≤ a := by
  unfold cl; rw [Nat.shiftRight_eq_div_pow, pow2_eq]
  have h1 := Nat.mul_le_mul_left a hc
  have h2 := Nat.one_le_two_pow (n := P)
  have : a * c + (2 ^ P - 1) < (a + 1) * 2 ^ P := by rw [Nat.add_mul]; omega
  exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos P)).2 this)

private theorem le_cl_self {P a c : Nat} (hc : 2 ^ P ≤ c) : a ≤ cl P a c := by
  unfold cl; rw [Nat.shiftRight_eq_div_pow, pow2_eq]
  exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos P)).2
    (le_trans (Nat.mul_le_mul_left a hc) (Nat.le_add_right _ _))

private theorem le_fl_self {P a c : Nat} (hc : 2 ^ P ≤ c) : a ≤ fl P a c := le_fl_of_le hc

private theorem fl_comm (P a c : Nat) : fl P a c = fl P c a := by unfold fl; rw [Nat.mul_comm]

private theorem cl_comm (P a c : Nat) : cl P a c = cl P c a := by unfold cl; rw [Nat.mul_comm]

private theorem geo_le_self {P : Nat} {op : Nat → Nat → Nat} (hop : ∀ x c, c ≤ 2 ^ P → op x c ≤ x) :
    ∀ (cs : List Nat) (x j : Nat), (∀ c ∈ cs, c ≤ 2 ^ P) → geo op x cs j ≤ x
  | [], x, j, _ => by simp [geo]
  | c :: cs, x, j, h => by
    rw [geo]
    refine le_trans (geo_le_self hop cs _ _ fun d hd => h d (List.mem_cons_of_mem _ hd)) ?_
    split
    · exact hop x c (h c List.mem_cons_self)
    · exact le_rfl

private theorem le_geo_self {P : Nat} {op : Nat → Nat → Nat} (hop : ∀ x c, 2 ^ P ≤ c → x ≤ op x c) :
    ∀ (cs : List Nat) (x j : Nat), (∀ c ∈ cs, 2 ^ P ≤ c) → x ≤ geo op x cs j
  | [], x, j, _ => by simp [geo]
  | c :: cs, x, j, h => by
    rw [geo]
    refine le_trans ?_ (le_geo_self hop cs _ _ fun d hd => h d (List.mem_cons_of_mem _ hd))
    split
    · exact hop x c (h c List.mem_cons_self)
    · exact le_rfl

/-- What a block's base rows hold: for a difference (`sg = false`), the first sequence's lanes are
at least `2^P` and the second's at most. -/
structure BaseRows (W P n cL cH dL dH : Nat) (sg : Bool) (f₁ g₁ f₂ g₂ : Nat → Nat) : Prop where
  cL : Row W n f₁ cL
  cH : Row W n g₁ cH
  dL : Row W n f₂ dL
  dH : Row W n g₂ dH
  f₁lt : ∀ k < n, f₁ k < 2 ^ (P + 2)
  g₁lt : ∀ k < n, g₁ k < 2 ^ (P + 2)
  f₂lt : ∀ k < n, f₂ k < 2 ^ (P + 2)
  g₂lt : ∀ k < n, g₂ k < 2 ^ (P + 2)
  f₁ge : sg = false → ∀ k < n, 2 ^ P ≤ f₁ k
  g₁ge : sg = false → ∀ k < n, 2 ^ P ≤ g₁ k
  f₂le : sg = false → ∀ k < n, f₂ k ≤ 2 ^ P
  g₂le : sg = false → ∀ k < n, g₂ k ≤ 2 ^ P

theorem blockH_sound {C : HCfg} (hW1 : 2 * (C.P + 2) + 1 ≤ C.W) (hWQ : C.P + C.Q + 4 ≤ C.W)
    (hP : 26 ≤ C.P) (hMB : C.M ≤ C.P + 2) (hK : C.K < 2 ^ (C.P + 2)) {n cL cH dL dH : Nat}
    {ks : List Nat} {st : HSt} {f₁ g₁ f₂ g₂ : Nat → Nat}
    (hr : BaseRows C.W C.P n cL cH dL dH C.sg f₁ g₁ f₂ g₂)
    (h : blockH C n cL cH dL dH ks st = true) {j : Nat} (hj : j < n) (hks : j ∉ ks) :
    LaneOK C.pt C.P st.E (hLo C.P C.sg (f₁ j) (f₂ j) (g₂ j) st)
      (hHi C.P C.sg (g₁ j) (f₂ j) (g₂ j) st)
      (cl C.M (hHi C.P C.sg (g₁ j) (f₂ j) (g₂ j) st) C.K) := by
  simp only [blockH, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq, pow2_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨haL, haH⟩, hbL⟩, hbH⟩, hord⟩, hsl⟩, hsh⟩, hge1⟩, hs1⟩, hs0⟩, hs2⟩ := h
  have hW : 1 ≤ C.W := by omega
  set B := C.P + 2
  have hPW : C.P ≤ C.W := by omega
  have hQW : 2 ^ (C.P + 2) * 2 ^ C.Q * 4 ≤ 2 ^ C.W := by
    rw [← Nat.pow_add, show 4 = 2 ^ 2 by rfl, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hPB : 2 ^ C.P ≤ 2 ^ (C.P + 2) := Nat.pow_le_pow_right (by decide) (by omega)
  have hlt : ∀ {x y : Nat}, x < 2 ^ (C.P + 2) → y < 2 ^ C.Q → x * y + 2 ^ C.P < 2 ^ C.W / 2 :=
    fun hx hy => by
      have h1 := Nat.mul_lt_mul'' hx hy
      have h2 : 2 ^ C.P ≤ 2 ^ (C.P + 2) * 2 ^ C.Q := le_trans hPB (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
      have : 2 ^ C.W / 2 * 2 = 2 ^ C.W := Nat.div_mul_cancel (dvd_pow_self 2 (by omega))
      omega
  have hW2 : 2 ^ C.W / 2 ≤ 2 ^ C.W := Nat.div_le_self _ _
  have hP0 := Nat.two_pow_pos C.P
  have hWW : 2 ^ C.W / 2 * 2 = 2 ^ C.W := Nat.div_mul_cancel (dvd_pow_self 2 (by omega))
  -- the four scaled rows
  have r1 := row_fl hW (P := C.P) hPW hr.cL (c := st.aLo) fun k hk => by
    have := hlt (hr.f₁lt k hk) haL; omega
  have r2 := row_cl hW (P := C.P) hPW hr.cH (c := st.aHi) fun k hk => by
    have := hlt (hr.g₁lt k hk) haH; have := Nat.one_le_two_pow (n := C.P); omega
  have r3 := row_fl hW (P := C.P) hPW hr.dL (c := st.bLo) fun k hk => by
    have := hlt (hr.f₂lt k hk) hbL; omega
  have r4 := row_cl hW (P := C.P) hPW hr.dH (c := st.bHi) fun k hk => by
    have := hlt (hr.g₂lt k hk) hbH; have := Nat.one_le_two_pow (n := C.P); omega
  -- each scaled lane is below `2^W / 2`
  have hflt : ∀ {x y : Nat}, x < 2 ^ (C.P + 2) → y < 2 ^ C.Q → fl C.P x y < 2 ^ C.W / 2 :=
    fun hx hy => by
      have := hlt hx hy
      unfold fl; rw [Nat.shiftRight_eq_div_pow]
      exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have hclt : ∀ {x y : Nat}, x < 2 ^ (C.P + 2) → y < 2 ^ C.Q → cl C.P x y < 2 ^ C.W / 2 :=
    fun hx hy => by
      have := hlt hx hy
      unfold cl; rw [Nat.shiftRight_eq_div_pow, pow2_eq]
      have := Nat.one_le_two_pow (n := C.P)
      exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have hW22 : 2 ^ C.W / 2 + 2 ^ C.W / 2 ≤ 2 ^ C.W := by omega
  -- the rows of the lane scalars
  have rlo : Row C.W n (fun k => hLo C.P C.sg (f₁ k) (f₂ k) (g₂ k) st)
      (rowLoH C.W C.P n C.sg cL dL dH st) := by
    unfold rowLoH hLo
    cases hsg : C.sg with
    | true =>
      simp only [↓reduceIte]
      exact row_add hW r1 r3 fun k hk => by
        have := hflt (hr.f₁lt k hk) haL; have := hflt (hr.f₂lt k hk) hbL; omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      simp only [hsg, Bool.false_eq_true, false_or] at hord
      exact row_sub hW r1 r4 fun k hk =>
        le_trans (by rw [cl_comm]; exact cl_le_self (hr.g₂le hsg k hk))
          (le_trans hord.1 (by rw [fl_comm]; exact le_fl_self (hr.f₁ge hsg k hk)))
  have rhi : Row C.W n (fun k => hHi C.P C.sg (g₁ k) (f₂ k) (g₂ k) st)
      (rowHiH C.W C.P n C.sg cH dL dH st) := by
    unfold rowHiH hHi
    cases hsg : C.sg with
    | true =>
      simp only [↓reduceIte]
      exact row_add hW r2 r4 fun k hk => by
        have := hclt (hr.g₁lt k hk) haH; have := hclt (hr.g₂lt k hk) hbH; omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      simp only [hsg, Bool.false_eq_true, false_or] at hord
      exact row_sub hW r2 r3 fun k hk =>
        le_trans (by rw [fl_comm]; exact fl_le_self (hr.f₂le hsg k hk))
          (le_trans hord.2 (by rw [cl_comm]; exact le_cl_self (hr.g₁ge hsg k hk)))
  have hlB := small_sound hW (by omega) hsl
  have hhB := small_sound hW (by omega) hsh
  have hlo' : ∀ k < n, hLo C.P C.sg (f₁ k) (f₂ k) (g₂ k) st < 2 ^ B := fun k hk => by
    have := hlB k hk; rwa [rlo.2 k hk] at this
  have hhi' : ∀ k < n, hHi C.P C.sg (g₁ k) (f₂ k) (g₂ k) st < 2 ^ B := fun k hk => by
    have := hhB k hk; rwa [rhi.2 k hk] at this
  have hBB : 2 ^ B * 2 ^ B * 2 ≤ 2 ^ C.W := by
    rw [← Nat.pow_add, ← pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hMB' : 2 ^ C.M ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) hMB
  have rm := row_cl hW (P := C.M) (by omega) rhi (c := C.K) fun k hk => by
    show hHi C.P C.sg (g₁ k) (f₂ k) (g₂ k) st * C.K + (2 ^ C.M - 1) < 2 ^ C.W
    have h1 := Nat.mul_lt_mul'' (hhi' k hk) hK
    have h4 : 2 ^ B ≤ 2 ^ B * 2 ^ B := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    omega
  have sep := fun {s : Nat} (hs : s ≤ C.P + 1) (hr' : sepRow C.W C.pt s n _ _ _ ks = true) =>
    sepRow_sound hW (by omega) (B := B) (by omega) (by omega) (by omega) rlo rhi rm hlo' hhi' hr'
      hj hks
  have hge := allGe_sound hW (B := C.P - 1) (by omega) rlo
    (fun k hk => by have := hlo' k hk; rwa [show C.P - 1 + 3 = B + 0 by omega]) hge1
  refine ⟨hge j hj, hhi' j hj, fun _ => sep (gridS_le _ _ _ (by decide) hP) hs1, fun h0 => ?_, fun h2 => ?_⟩
  · rcases hs0 with h | h
    · have := allGe_sound hW (B := C.P) (by omega) rlo
        (fun k hk => by
          have := hlo' k hk
          exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega))) h j hj
      omega
    · exact sep (gridS_le _ _ _ (by decide) hP) h
  · rcases hs2 with h | h
    · have := small_sound hW (by omega) h j hj; rw [rhi.2 j hj] at this; dsimp only at this; omega
    · exact sep (gridS_le _ _ _ (by decide) hP) h

private theorem blocksH_spec {C : HCfg} (hW1 : 2 * (C.P + 2) + 1 ≤ C.W) (hWQ : C.P + C.Q + 4 ≤ C.W)
    (hP : 26 ≤ C.P) (hMB : C.M ≤ C.P + 2) (hK : C.K < 2 ^ (C.P + 2))
    {n cL cH dL dH rLo rHi sLo sHi : Nat} {exc : List (Nat × Nat)} {f₁ g₁ f₂ g₂ : Nat → Nat}
    (hr : BaseRows C.W C.P n cL cH dL dH C.sg f₁ g₁ f₂ g₂) :
    ∀ (k b : Nat) (st : HSt), blocksH C n cL cH dL dH rLo rHi sLo sHi exc k b st = true →
      ∀ i < k, ∀ j < n, j ∉ excAt exc (b + i) →
        LaneOK C.pt C.P (chainH C.P C.sg rLo rHi sLo sHi i st).E
          (hLo C.P C.sg (f₁ j) (f₂ j) (g₂ j) (chainH C.P C.sg rLo rHi sLo sHi i st))
          (hHi C.P C.sg (g₁ j) (f₂ j) (g₂ j) (chainH C.P C.sg rLo rHi sLo sHi i st))
          (cl C.M (hHi C.P C.sg (g₁ j) (f₂ j) (g₂ j) (chainH C.P C.sg rLo rHi sLo sHi i st)) C.K)
  | 0, _, _, _, i, hi, _, _, _ => absurd hi (Nat.not_lt_zero _)
  | k + 1, b, st, h, i, hi, j, hj, hexc => by
    simp only [blocksH, Bool.and_eq_true] at h
    cases i with
    | succ i =>
      have := blocksH_spec hW1 hWQ hP hMB hK hr k (b + 1) _ h.2 i (by omega) j hj
        (by rwa [show b + 1 + i = b + (i + 1) by omega])
      simpa only [chainH_succ] using this
    | zero =>
      simp only [chainH, Nat.add_zero] at hexc ⊢
      exact blockH_sound hW1 hWQ hP hMB hK hr h.1 hj hexc

/-- **A passing check of two sequences**, lane by lane. -/
theorem checkH_sound {C : HCfg} {cLo cHi dLo dHi : List Nat} {st0 : HSt} {rLo rHi sLo sHi : Nat}
    {exc : List (Nat × Nat)} {b0 nb : Nat}
    (h : checkH C cLo cHi dLo dHi st0 rLo rHi sLo sHi exc b0 nb = true) :
    ∀ i < nb, ∀ j < 2 ^ cLo.length, j ∉ excAt exc (b0 + i) →
      LaneOK C.pt C.P (chainH C.P C.sg rLo rHi sLo sHi (b0 + i) st0).E
        (lnLo C.P C.sg cLo dLo dHi (chainH C.P C.sg rLo rHi sLo sHi (b0 + i) st0) j)
        (lnHi C.P C.sg cHi dLo dHi (chainH C.P C.sg rLo rHi sLo sHi (b0 + i) st0) j)
        (cl C.M (lnHi C.P C.sg cHi dLo dHi (chainH C.P C.sg rLo rHi sLo sHi (b0 + i) st0) j)
          C.K) := by
  simp only [checkH, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrc, hrd⟩, hl1⟩, hl2⟩, hl3⟩, hWQ⟩, hBW⟩, hP⟩, hMB⟩, hK⟩, hc1⟩, hc2⟩,
    hd1⟩, hd2⟩, hblk⟩ := h
  have hl1' : cLo.length = cHi.length := Nat.eq_of_beq_eq_true hl1
  have hl2' : cLo.length = dLo.length := Nat.eq_of_beq_eq_true hl2
  have hl3' : cLo.length = dHi.length := Nat.eq_of_beq_eq_true hl3
  rw [pow2_eq] at hK
  have hW : 1 ≤ C.W := by omega
  have hPW : C.P < C.W := by omega
  have r0 : Row C.W 1 (fun _ => pow2 C.P) (pow2 C.P) := by
    refine ⟨?_, fun k hk => ?_⟩
    · rw [pow2_eq, Nat.mul_one]; exact Nat.pow_lt_pow_right (by decide) hPW
    · obtain rfl : k = 0 := by omega
      rw [lane_eq, pow2_eq, Nat.mul_zero, pow_zero, Nat.div_one,
        Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hPW)]
  obtain ⟨rl, rh, hf, hg⟩ := geoRows_spec hW (by omega) hBW cLo cHi 1 _ _ true _ _ Nat.one_pos
    hl1' r0 r0 hrc
  obtain ⟨dl, dh, hf', hg'⟩ := geoRows_spec hW (by omega) hBW dLo dHi 1 _ _ true _ _ Nat.one_pos
    (hl2'.symm.trans hl3') r0 r0 hrd
  rw [Nat.one_mul] at rl rh hf hg dl dh hf' hg'
  rw [← hl2'] at dl hf' dh hg'
  rw [pow2_eq] at hblk
  have eG : ∀ (op : Nat → Nat → Nat) (cs : List Nat), cs.length = cLo.length →
      ∀ j < 2 ^ cLo.length, G op cs (fun _ => pow2 C.P) 1 j = geo op (pow2 C.P) cs j :=
    fun op cs hcs j hj => by
      rw [G_eq _ _ _ 1 j Nat.one_pos (by simpa [hcs] using hj)]; simp
  have hP2 : (pow2 C.P : Nat) = 2 ^ C.P := pow2_eq _
  have hr : BaseRows C.W C.P (2 ^ cLo.length) _ _ _ _ C.sg (G (fl C.P) cLo (fun _ => pow2 C.P) 1)
      (G (cl C.P) cHi (fun _ => pow2 C.P) 1) (G (fl C.P) dLo (fun _ => pow2 C.P) 1)
      (G (cl C.P) dHi (fun _ => pow2 C.P) 1) :=
    { cL := rl, cH := rh, dL := dl, dH := dh, f₁lt := hf, g₁lt := hg, f₂lt := hf', g₂lt := hg'
      f₁ge := fun _ k hk => by
        rw [eG _ _ rfl k hk]
        exact le_geo_self (fun x c hc => le_fl_self hc) cLo _ k
          (fun c hc => by have := List.all_eq_true.1 hc1 c hc; simpa [pow2_eq] using this)
          |> le_trans (by rw [hP2])
      g₁ge := fun _ k hk => by
        rw [eG _ _ hl1'.symm k hk]
        exact le_geo_self (fun x c hc => le_cl_self hc) cHi _ k
          (fun c hc => by have := List.all_eq_true.1 hc2 c hc; simpa [pow2_eq] using this)
          |> le_trans (by rw [hP2])
      f₂le := fun _ k hk => by
        rw [eG _ _ hl2'.symm k hk]
        refine le_trans (geo_le_self (fun x c hc => fl_le_self hc) dLo _ k
          (fun c hc => by have := List.all_eq_true.1 hd1 c hc; simpa [pow2_eq] using this)) ?_
        rw [hP2]
      g₂le := fun _ k hk => by
        rw [eG _ _ hl3'.symm k hk]
        refine le_trans (geo_le_self (fun x c hc => cl_le_self hc) dHi _ k
          (fun c hc => by have := List.all_eq_true.1 hd2 c hc; simpa [pow2_eq] using this)) ?_
        rw [hP2] }
  intro i hi j hj hexc
  have := blocksH_spec hBW hWQ hP hMB hK hr nb b0 _ hblk i hi j hj hexc
  rw [eG _ _ rfl j hj, eG _ _ hl1'.symm j hj, eG _ _ hl2'.symm j hj, eG _ _ hl3'.symm j hj,
    chainH_add] at this
  exact this

/-- **One lane checked alone.** -/
theorem laneH_sound {C : HCfg} {K M : Nat} {cLo cHi dLo dHi : List Nat} {st0 : HSt}
    {rLo rHi sLo sHi j : Nat} (h : laneH C K M cLo cHi dLo dHi st0 rLo rHi sLo sHi j = true) :
    LaneOK C.pt C.P (chainH C.P C.sg rLo rHi sLo sHi (j / 2 ^ cLo.length) st0).E
      (lnLo C.P C.sg cLo dLo dHi (chainH C.P C.sg rLo rHi sLo sHi (j / 2 ^ cLo.length) st0)
        (j % 2 ^ cLo.length))
      (lnHi C.P C.sg cHi dLo dHi (chainH C.P C.sg rLo rHi sLo sHi (j / 2 ^ cLo.length) st0)
        (j % 2 ^ cLo.length))
      (cl M (lnHi C.P C.sg cHi dLo dHi (chainH C.P C.sg rLo rHi sLo sHi (j / 2 ^ cLo.length) st0)
        (j % 2 ^ cLo.length)) K) := by
  simp only [laneH, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq, decide_eq_true_eq,
    pow2_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, h2, fun h0 => ?_, fun h0 => ?_, fun h0 => ?_⟩
  · rcases h3 with h | h
    · omega
    · exact h
  · rcases h4 with h | h
    · omega
    · exact h
  · rcases h5 with h | h
    · omega
    · exact h

end Sound

end Mathri.LaneGeo
