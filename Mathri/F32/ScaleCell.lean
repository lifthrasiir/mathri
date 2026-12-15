/-
The scaled check of `Mathri.LaneGeo.checkS` against the cells of the 25-bit grid
(`Mathri.F32.g25`): no lane's enclosure, widened by its margin, may hold a point of the grid of
binary32 values and midpoints of its binade (`gridC`, half the binary32 ulp `gridS`).

* `checkCellS`: `checkS` with every lane checked against the points of `gridC` (`sepRow` with
  `pt = true`); `checkCellS_sound`, `LaneCellOK`: what a passing check means, lane by lane.
* `RegionS.CellOK`: a region of such checks; `RegionS.cellNear`: one lane checked with no margin,
  in a given cell.

What they say about real numbers is `Mathri.F32.ScaleCellReal`. This module imports
no real analysis, so that the certificates, which only run the checks, load little.
-/
module

public import Mathri.F32.LaneScale

@[expose] public section

namespace Mathri.LaneGeo

open FloatLib.Numerics.Packed

/-! ## Kernel programs -/

/-- The exponent, in lane units, of the 25-bit grid of the binade `[2^(dd-1), 2^dd)·2^(E-150)` of
a lane with `P` fraction bits: half the binary32 ulp `gridS`. -/
def gridC (P E dd : Nat) : Nat := gridS P E dd - 1

/-- The check of one block with scalars `st` against the points of the 25-bit grid. -/
def blockCellS (C : SCfg) (n bLo bHi : Nat) (ks : List Nat) (st : Nat × Nat × Nat) : Bool :=
  let lo := rowFl C.W C.P n bLo st.1
  let hi := rowCl C.W C.P n bHi st.2.1
  let mg := rowCl C.W C.M n hi C.K
  Nat.blt st.1 (pow2 (C.P + 2)) && Nat.blt st.2.1 (pow2 (C.P + 2)) &&
    Nat.ble (pow2 (C.P - 1)) st.1 &&
    small C.W (C.P + 2) n lo && small C.W (C.P + 2) n hi &&
    sepRow C.W true (gridC C.P st.2.2 1) n lo hi mg ks &&
    (Nat.ble (pow2 C.P) st.1 || sepRow C.W true (gridC C.P st.2.2 0) n lo hi mg ks) &&
    (small C.W (C.P + 1) n hi || sepRow C.W true (gridC C.P st.2.2 2) n lo hi mg ks)

/-- Blocks `b, b + 1, …` (`k` of them), from the scalars `st` of block `b`. -/
def blocksCellS (C : SCfg) (n bLo bHi rLo rHi : Nat) (exc : List (Nat × Nat)) :
    Nat → Nat → Nat × Nat × Nat → Bool
  | 0, _, _ => true
  | k + 1, b, st => blockCellS C n bLo bHi (excAt exc b) st &&
      blocksCellS C n bLo bHi rLo rHi exc k (b + 1) (stepS C.P rLo rHi st)

/-- The scaled check of blocks `b0 … b0 + nb - 1` against the 25-bit grid, from the scalars
`(aLo, aHi, E0)` of block 0. -/
def checkCellS (C : SCfg) (cLo cHi : List Nat) (aLo aHi E0 rLo rHi : Nat)
    (exc : List (Nat × Nat)) (b0 nb : Nat) : Bool :=
  let rows := geoRows C.W C.P (C.P + 2) cLo cHi 1 (pow2 C.P) (pow2 C.P) true
  rows.2.2 && Nat.beq cLo.length cHi.length && Nat.ble (2 * (C.P + 2) + 1) C.W &&
    Nat.ble 26 C.P && Nat.ble C.M (C.P + 2) && Nat.blt C.K (pow2 (C.P + 2)) &&
    Nat.blt rLo (pow2 (C.P + 2)) && Nat.blt rHi (pow2 (C.P + 2)) &&
    cLo.all (Nat.ble (pow2 C.P)) &&
    blocksCellS C (pow2 cLo.length) rows.1 rows.2.1 rLo rHi exc nb b0
      (chainS C.P rLo rHi b0 (aLo, aHi, E0))

-- `Mathri.F32.LaneHyp` declares the same instance; merging both into `LaneScale` waits, since it
-- would rebuild about 1600 modules.
instance instDecidableSepPtS (s lo hi mg : Nat) : Decidable (SepPt s lo hi mg) := by
  unfold SepPt; infer_instance

/-- The index of the cell `(N·2^s, (N+1)·2^s)` of the 25-bit grid, in lane units of block exponent
`E` with `P` fraction bits (`Mathri.F32.cellIdx` of `K = s - P + E - 150`). -/
def cellIdxS (P E s N : Nat) : Nat := if 2 ^ 24 ≤ N then (s + E - P) * 2 ^ 24 + N else N

/-- Lane `j`, in the binade `dd` of its block, checked with no margin against the points of the
25-bit grid, strictly inside the cell `n`: the proof of a listed input. -/
def cellNearS (P L : Nat) (cLo cHi : List Nat) (aLo aHi E0 rLo rHi : Nat) (j dd n : Nat) : Bool :=
  let st := chainS P rLo rHi (j / 2 ^ L) (aLo, aHi, E0)
  let lo := laneLo P cLo st (j % 2 ^ L)
  let hi := laneHi P cHi st (j % 2 ^ L)
  let s := gridC P st.2.2 dd
  Nat.ble dd 2 && Nat.ble 26 P && Nat.ble (pow2 (P + dd - 1)) lo && Nat.blt hi (pow2 (P + dd)) &&
    decide (SepPt s lo hi 0) && cellIdxS P st.2.2 s ((hi + 2 ^ s) / 2 ^ s - 1) == n

/-! ## Regions -/

/-- A region whose parts all pass `checkCellS`. -/
structure RegionS.CellOK (R : RegionS) : Prop where
  cover : R.covers = true
  parts : ∀ p ∈ R.parts,
    checkCellS R.C R.cLo R.cHi R.aLo R.aHi R.E0 R.rLo R.rHi R.exc p.1 p.2 = true

/-- A listed input of a region: lane `j` lies, with no margin, in the cell `n`. -/
def RegionS.cellNear (R : RegionS) (j n : Nat) : Bool :=
  [0, 1, 2].any fun dd =>
    cellNearS R.C.P R.cLo.length R.cLo R.cHi R.aLo R.aHi R.E0 R.rLo R.rHi j dd n

/-! ## Soundness -/

section Sound

variable {W : Nat}

private theorem chainS_add' (P rLo rHi : Nat) :
    ∀ b i st, chainS P rLo rHi i (chainS P rLo rHi b st) = chainS P rLo rHi (b + i) st
  | 0, i, st => by simp [chainS]
  | b + 1, i, st => by
    rw [show b + 1 + i = b + i + 1 by omega]; exact chainS_add' P rLo rHi b i _

private theorem fl_mono' {P x y c : Nat} (h : x ≤ y) : fl P x c ≤ fl P y c := by
  unfold fl; rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  exact Nat.div_le_div_right (Nat.mul_le_mul_right c h)

private theorem le_geo_fl' {P : Nat} : ∀ (cs : List Nat) (x j : Nat), (∀ c ∈ cs, 2 ^ P ≤ c) →
    x ≤ geo (fl P) x cs j
  | [], x, j, _ => by simp [geo]
  | c :: cs, x, j, h => by
    rw [geo]
    refine le_trans ?_ (le_geo_fl' cs _ _ fun d hd => h d (List.mem_cons_of_mem _ hd))
    split
    · exact le_fl_of_le (h c List.mem_cons_self)
    · exact le_rfl

/-- What one block's check says about lane `j`: it is separated from the points of the 25-bit grid
of each binade `[2^(P+dd-1), 2^(P+dd))` that it meets. -/
structure LaneCellOK (P E lo hi mg : Nat) : Prop where
  lo_ge : 2 ^ (P - 1) ≤ lo
  hi_lt : hi < 2 ^ (P + 2)
  sep1 : lo < 2 ^ (P + 1) → SepPt (gridC P E 1) lo hi mg
  sep0 : lo < 2 ^ P → SepPt (gridC P E 0) lo hi mg
  sep2 : 2 ^ (P + 1) ≤ hi → SepPt (gridC P E 2) lo hi mg

theorem gridC_le (P E dd : Nat) (hdd : dd ≤ 2) (hP : 26 ≤ P) : gridC P E dd ≤ P + 1 := by
  unfold gridC gridS; omega

private theorem blockCellS_sound {C : SCfg} (hW1 : 2 * (C.P + 2) + 1 ≤ C.W) (hP : 26 ≤ C.P)
    (hMB : C.M ≤ C.P + 2) (hK : C.K < 2 ^ (C.P + 2)) {n bLo bHi : Nat} {ks : List Nat}
    {st : Nat × Nat × Nat} {f g : Nat → Nat} (hlo : Row C.W n f bLo) (hhi : Row C.W n g bHi)
    (hf : ∀ k < n, f k < 2 ^ (C.P + 2)) (hg : ∀ k < n, g k < 2 ^ (C.P + 2))
    (hf1 : ∀ k < n, 2 ^ C.P ≤ f k)
    (h : blockCellS C n bLo bHi ks st = true) {j : Nat} (hj : j < n) (hks : j ∉ ks) :
    LaneCellOK C.P st.2.2 (fl C.P (f j) st.1) (cl C.P (g j) st.2.1)
      (cl C.M (cl C.P (g j) st.2.1) C.K) := by
  simp only [blockCellS, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq, pow2_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨haLo, haHi⟩, ha1⟩, hsl⟩, hsh⟩, hs1⟩, hs0⟩, hs2⟩ := h
  have hW : 1 ≤ C.W := by omega
  set B := C.P + 2
  have hPW : C.P ≤ C.W := by omega
  have hlt : ∀ {x y : Nat}, x < 2 ^ B → y < 2 ^ B → x * y + 2 ^ B < 2 ^ C.W := fun hx hy => by
    have h1 := Nat.mul_lt_mul'' hx hy
    have h2 : 2 ^ B * 2 ^ B * 2 ≤ 2 ^ C.W := by
      rw [← Nat.pow_add, ← pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega)
    have h4 : 2 ^ B ≤ 2 ^ B * 2 ^ B := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    omega
  have hPB : 2 ^ C.P ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) (by omega)
  have rl := row_fl hW (P := C.P) hPW hlo (c := st.1) fun k hk => by
    have := hlt (hf k hk) haLo; omega
  have rh := row_cl hW (P := C.P) hPW hhi (c := st.2.1) fun k hk => by
    have := hlt (hg k hk) haHi; omega
  have hlB := small_sound hW (by omega) hsl
  have hhB := small_sound hW (by omega) hsh
  have hlo' : ∀ k < n, fl C.P (f k) st.1 < 2 ^ B := fun k hk => by
    have := hlB k hk; rwa [rl.2 k hk] at this
  have hhi' : ∀ k < n, cl C.P (g k) st.2.1 < 2 ^ B := fun k hk => by
    have := hhB k hk; rwa [rh.2 k hk] at this
  have hMB' : 2 ^ C.M ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) hMB
  have rm := row_cl hW (P := C.M) (by omega) rh (c := C.K) fun k hk => by
    show cl C.P (g k) st.2.1 * C.K + (2 ^ C.M - 1) < 2 ^ C.W
    have := hlt (hhi' k hk) hK; omega
  have hge : st.1 ≤ fl C.P (f j) st.1 := by
    have := fl_mono' (P := C.P) (c := st.1) (hf1 j hj)
    unfold fl at this ⊢
    rw [Nat.shiftRight_eq_div_pow, Nat.mul_comm, Nat.mul_div_cancel _ (Nat.two_pow_pos _)] at this
    exact this
  have sep := fun {s : Nat} (hs : s ≤ C.P + 1) (hr : sepRow C.W true s n _ _ _ ks = true) =>
    sepRow_sound hW (by omega) (B := B) (by omega) (by omega) (by omega) rl rh rm hlo' hhi' hr hj hks
  refine ⟨le_trans ha1 hge, hhi' j hj, fun _ => sep (gridC_le _ _ _ (by decide) hP) hs1,
    fun h0 => ?_, fun h2 => ?_⟩
  · rcases hs0 with h | h
    · omega
    · exact sep (gridC_le _ _ _ (by decide) hP) h
  · rcases hs2 with h | h
    · have := small_sound hW (by omega) h j hj; rw [rh.2 j hj] at this; dsimp only at this; omega
    · exact sep (gridC_le _ _ _ (by decide) hP) h

private theorem blocksCellS_spec {C : SCfg} (hW1 : 2 * (C.P + 2) + 1 ≤ C.W) (hP : 26 ≤ C.P)
    (hMB : C.M ≤ C.P + 2) (hK : C.K < 2 ^ (C.P + 2)) {n bLo bHi rLo rHi : Nat}
    {exc : List (Nat × Nat)} {f g : Nat → Nat} (hlo : Row C.W n f bLo) (hhi : Row C.W n g bHi)
    (hf : ∀ k < n, f k < 2 ^ (C.P + 2)) (hg : ∀ k < n, g k < 2 ^ (C.P + 2))
    (hf1 : ∀ k < n, 2 ^ C.P ≤ f k) :
    ∀ (k b : Nat) (st : Nat × Nat × Nat), blocksCellS C n bLo bHi rLo rHi exc k b st = true →
      ∀ i < k, ∀ j < n, j ∉ excAt exc (b + i) →
        LaneCellOK C.P (chainS C.P rLo rHi i st).2.2 (fl C.P (f j) (chainS C.P rLo rHi i st).1)
          (cl C.P (g j) (chainS C.P rLo rHi i st).2.1)
          (cl C.M (cl C.P (g j) (chainS C.P rLo rHi i st).2.1) C.K)
  | 0, _, _, _, i, hi, _, _, _ => absurd hi (Nat.not_lt_zero _)
  | k + 1, b, st, h, i, hi, j, hj, hexc => by
    simp only [blocksCellS, Bool.and_eq_true] at h
    cases i with
    | succ i =>
      have := blocksCellS_spec hW1 hP hMB hK hlo hhi hf hg hf1 k (b + 1) _ h.2 i (by omega) j hj
        (by rwa [show b + 1 + i = b + (i + 1) by omega])
      simpa only [chainS_succ] using this
    | zero =>
      simp only [chainS, Nat.add_zero] at hexc ⊢
      exact blockCellS_sound hW1 hP hMB hK hlo hhi hf hg hf1 h.1 hj hexc

private theorem geo_fl_ge' {P : Nat} {cs : List Nat} (h : cs.all (Nat.ble (pow2 P)) = true)
    (j : Nat) : 2 ^ P ≤ geo (fl P) (pow2 P) cs j := by
  have := le_geo_fl' (P := P) cs (pow2 P) j fun c hc => by
    have := List.all_eq_true.1 h c hc; simpa [pow2_eq] using this
  rw [pow2_eq] at this ⊢; exact this

/-- **A passing `checkCellS`**, lane by lane. -/
theorem checkCellS_sound {C : SCfg} {cLo cHi : List Nat} {aLo aHi E0 rLo rHi : Nat}
    {exc : List (Nat × Nat)} {b0 nb : Nat}
    (h : checkCellS C cLo cHi aLo aHi E0 rLo rHi exc b0 nb = true) :
    ∀ i < nb, ∀ j < 2 ^ cLo.length, j ∉ excAt exc (b0 + i) →
      LaneCellOK C.P (chainS C.P rLo rHi (b0 + i) (aLo, aHi, E0)).2.2
        (laneLo C.P cLo (chainS C.P rLo rHi (b0 + i) (aLo, aHi, E0)) j)
        (laneHi C.P cHi (chainS C.P rLo rHi (b0 + i) (aLo, aHi, E0)) j)
        (cl C.M (laneHi C.P cHi (chainS C.P rLo rHi (b0 + i) (aLo, aHi, E0)) j) C.K) := by
  simp only [checkCellS, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hrows, hlen⟩, hBW⟩, hP⟩, hMB⟩, hK⟩, -⟩, -⟩, hc1⟩, hblk⟩ := h
  have hlen' : cLo.length = cHi.length := Nat.eq_of_beq_eq_true hlen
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
    hlen' r0 r0 hrows
  rw [Nat.one_mul] at rl rh hf hg
  rw [pow2_eq] at hblk
  have hGl : ∀ j < 2 ^ cLo.length, G (fl C.P) cLo (fun _ => pow2 C.P) 1 j =
      geo (fl C.P) (pow2 C.P) cLo j := fun j hj => by
    rw [G_eq _ _ _ 1 j Nat.one_pos (by simpa using hj)]; simp
  have hGh : ∀ j < 2 ^ cLo.length, G (cl C.P) cHi (fun _ => pow2 C.P) 1 j =
      geo (cl C.P) (pow2 C.P) cHi j := fun j hj => by
    rw [G_eq _ _ _ 1 j Nat.one_pos (by simpa [← hlen'] using hj)]; simp
  have hf1 : ∀ k < 2 ^ cLo.length, 2 ^ C.P ≤ G (fl C.P) cLo (fun _ => pow2 C.P) 1 k :=
    fun k hk => by rw [hGl k hk]; exact geo_fl_ge' hc1 k
  intro i hi j hj hexc
  have := blocksCellS_spec hBW hP hMB hK rl rh hf hg hf1 nb b0 _ hblk i hi j hj hexc
  rw [hGl j hj, hGh j hj, chainS_add'] at this
  exact this

theorem checkCellS_facts {C : SCfg} {cLo cHi : List Nat} {aLo aHi E0 rLo rHi : Nat}
    {exc : List (Nat × Nat)} {b0 nb : Nat}
    (h : checkCellS C cLo cHi aLo aHi E0 rLo rHi exc b0 nb = true) :
    26 ≤ C.P ∧ cLo.length = cHi.length := by
  simp only [checkCellS, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hlen⟩, -⟩, hP⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  exact ⟨hP, Nat.eq_of_beq_eq_true hlen⟩

end Sound

end Mathri.LaneGeo
