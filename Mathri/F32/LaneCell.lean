/-
The geometric check of `Mathri.LaneGeo` against the cells of the 25-bit grid (`Mathri.F32.g25`):
no lane's enclosure, widened by its margin, may hold a multiple of `2^s`, the points of a grid
whose midpoints are included.

* `checkCell`: `Mathri.LaneGeo.check` with `flagsC` set for the points of the grid `2^s`.
* `checkCell_sound`, `SepCell`: what a passing check means, lane by lane.
* `Region.CellOK`: a region of such checks; `Region.cellHardOK`: one lane checked with no margin.

What they say about real numbers is `Mathri.F32.CellReal`. This module imports no real analysis,
so that the certificates, which only run the checks, load little.
-/
module

public import Mathri.F32.LaneGeo

@[expose] public section

namespace Mathri.LaneGeo

open FloatLib.Numerics.Packed

/-! ## Kernel programs -/

/-- Blocks `b, b + 1, …` (`k` of them), with the scalars `aLo ≤ a·r^(b·2^L) ≤ aHi`: `blocks` for
the points of the grid `2^s`. -/
def blocksCell (C : Cfg) (n bLo bHi rLo rHi : Nat) (exc : List (Nat × Nat)) :
    Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | k + 1, b, aLo, aHi =>
    let lo := rowFl C.W C.P n bLo aLo
    let hi := rowCl C.W C.P n bHi aHi
    let mg := rowCl C.W C.M n hi C.K
    (Nat.blt aLo (pow2 C.B) && Nat.blt aHi (pow2 C.B) && small C.W C.B n lo &&
        small C.W C.B n hi && small C.W C.s n mg &&
        Nat.beq (flagsC C.W C.s n lo hi mg (pow2 C.s - 1) (pow2 C.s) &&&
          allow C.W n (excAt exc b)) 0) &&
      blocksCell C n bLo bHi rLo rHi exc k (b + 1) (fl C.P aLo rLo) (cl C.P aHi rHi)

/-- The geometric check of blocks `b0 … b0 + nb - 1` against the points of the grid `2^s`. -/
def checkCell (C : Cfg) (cLo cHi : List Nat) (aLo aHi rLo rHi : Nat) (exc : List (Nat × Nat))
    (b0 nb : Nat) : Bool :=
  let rows := geoRows C.W C.P C.B cLo cHi 1 (pow2 C.P) (pow2 C.P) true
  rows.2.2 && Nat.beq cLo.length cHi.length && Nat.ble (C.P + 1) C.B &&
    Nat.ble (2 * C.B + 1) C.W && Nat.ble 1 C.s && Nat.ble C.s C.W &&
    Nat.ble (C.s + 1) C.B && Nat.ble C.M C.B && Nat.blt C.K (pow2 C.B) &&
    Nat.blt rLo (pow2 C.B) && Nat.blt rHi (pow2 C.B) &&
    blocksCell C (pow2 cLo.length) rows.1 rows.2.1 rLo rHi exc nb b0
      (chain (fl C.P) rLo b0 aLo) (chain (cl C.P) rHi b0 aHi)

/-- No multiple of `2^s` in `[lo - mg - 1, hi + mg]`, in the form the lanes check. -/
def SepCell (s lo hi mg : Nat) : Prop :=
  mg < 2 ^ s ∧ (lo + (2 ^ s - 1) - mg) / 2 ^ s = (hi + mg + 2 ^ s) / 2 ^ s

instance (s lo hi mg : Nat) : Decidable (SepCell s lo hi mg) := by
  unfold SepCell; infer_instance

/-- A region checked against the points of its grid: `Region.OK` with `checkCell`. -/
structure Region.CellOK (R : Region) : Prop where
  cs : encListOK R.C.P R.Q R.up R.s0 0 R.cLo R.cHi = true
  r : encOK R.C.P R.Q R.up (R.s0 - R.cLo.length) R.rLo R.rHi = true
  a : R.aOK = true
  len : R.cLo.length ≤ R.s0
  s1 : 1 ≤ R.C.s
  cover : R.covers = true
  parts : ∀ p ∈ R.parts, checkCell R.C R.cLo R.cHi R.aLo R.aHi R.rLo R.rHi R.exc p.1 p.2 = true

/-- Lane `j` checked with no margin, strictly between `N·2^s` and `(N+1)·2^s`: the proof of a
listed input. -/
def Region.cellHardOK (R : Region) (j N : Nat) : Bool :=
  let b := j / 2 ^ R.cLo.length
  let l := j % 2 ^ R.cLo.length
  decide (SepCell R.C.s (blkLo R.C.P R.cLo R.aLo R.rLo b l) (blkHi R.C.P R.cHi R.aHi R.rHi b l) 0) &&
    (blkHi R.C.P R.cHi R.aHi R.rHi b l + 2 ^ R.C.s) / 2 ^ R.C.s == N + 1

/-! ## Soundness -/

section Sound

variable {W : Nat}

private theorem room_lt {C : Cfg} (R : Room C) {x y : Nat} (hx : x < 2 ^ C.B) (hy : y < 2 ^ C.B) :
    x * y + 2 ^ C.B < 2 ^ C.W := by
  have h1 := Nat.mul_lt_mul'' hx hy
  have h2 : 2 ^ C.B * 2 ^ C.B * 2 ≤ 2 ^ C.W := by
    rw [← Nat.pow_add, ← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by have := R.hBW; omega)
  have h3 : 1 ≤ 2 ^ C.B := Nat.one_le_two_pow
  have h4 : 2 ^ C.B ≤ 2 ^ C.B * 2 ^ C.B := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  omega

private theorem chain_add' (op : Nat → Nat → Nat) (r : Nat) :
    ∀ b i a, chain op r i (chain op r b a) = chain op r (b + i) a
  | 0, i, a => by simp [chain]
  | b + 1, i, a => by
    rw [show b + 1 + i = b + i + 1 by omega]; exact chain_add' op r b i (op a r)

private theorem blocksCell_spec {C : Cfg} (R : Room C) {n bLo bHi rLo rHi : Nat}
    {exc : List (Nat × Nat)} {f g : Nat → Nat} (hlo : Row C.W n f bLo) (hhi : Row C.W n g bHi)
    (hf : ∀ k < n, f k < 2 ^ C.B) (hg : ∀ k < n, g k < 2 ^ C.B) :
    ∀ (k b aLo aHi : Nat), blocksCell C n bLo bHi rLo rHi exc k b aLo aHi = true →
      ∀ i < k, ∀ j < n, j ∉ excAt exc (b + i) →
        SepCell C.s (fl C.P (f j) (chain (fl C.P) rLo i aLo))
          (cl C.P (g j) (chain (cl C.P) rHi i aHi))
          (cl C.M (cl C.P (g j) (chain (cl C.P) rHi i aHi)) C.K)
  | 0, _, _, _, _, i, hi, _, _, _ => absurd hi (Nat.not_lt_zero _)
  | k + 1, b, aLo, aHi, h, i, hi, j, hj, hexc => by
    simp only [blocksCell, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨haLo, haHi⟩, hsl⟩, hsh⟩, hsm⟩, hfl⟩, hrest⟩ := h
    cases i with
    | succ i =>
      have := blocksCell_spec R hlo hhi hf hg k (b + 1) _ _ hrest i (by omega) j hj
        (by rwa [show b + 1 + i = b + (i + 1) by omega])
      simpa only [chain_succ] using this
    | zero =>
      simp only [chain, Nat.add_zero] at hexc ⊢
      have hW := R.hW
      rw [pow2_eq] at haLo haHi
      have hPW : C.P ≤ C.W := by have := R.hPB; have := R.hBW; omega
      have rl := row_fl hW (P := C.P) hPW hlo (c := aLo) fun k hk => by
        have := room_lt R (hf k hk) haLo; omega
      have rh := row_cl hW (P := C.P) hPW hhi (c := aHi) fun k hk => by
        have := room_lt R (hg k hk) haHi
        have : 2 ^ C.P ≤ 2 ^ C.B := Nat.pow_le_pow_right (by decide) (by have := R.hPB; omega)
        omega
      have hlB := small_sound hW (by have := R.hBW; omega) hsl
      have hhB := small_sound hW (by have := R.hBW; omega) hsh
      have hlo' : ∀ k < n, fl C.P (f k) aLo < 2 ^ C.B := fun k hk => by
        have := hlB k hk; rw [rl.2 k hk] at this; exact this
      have hhi' : ∀ k < n, cl C.P (g k) aHi < 2 ^ C.B := fun k hk => by
        have := hhB k hk; rw [rh.2 k hk] at this; exact this
      have rm := row_cl hW (P := C.M) (by have := R.hMB; have := R.hBW; omega) rh (c := C.K)
        fun k hk => by
          show cl C.P (g k) aHi * C.K + (2 ^ C.M - 1) < 2 ^ C.W
          have := room_lt R (hhi' k hk) R.hK
          have : 2 ^ C.M ≤ 2 ^ C.B := Nat.pow_le_pow_right (by decide) R.hMB
          omega
      have hsW : C.s ≤ C.W := by have := R.hsB; have := R.hBW; omega
      have hmB := small_sound hW hsW hsm
      have hmg' : ∀ k < n, cl C.M (cl C.P (g k) aHi) C.K < 2 ^ C.s := fun k hk => by
        have := hmB k hk; rw [rm.2 k hk] at this; exact this
      have hsB : 2 ^ C.s * 2 ≤ 2 ^ C.B := by
        rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) (by have := R.hsB; omega)
      have hB2 : 2 ^ C.B * 2 ≤ 2 ^ C.W := by
        rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) (by have := R.hBW; omega)
      have hc2 : 2 ^ C.s < 2 ^ C.W := by omega
      have hp := Nat.two_pow_pos C.s
      rw [pow2_eq] at hfl
      refine ⟨hmg' j hj, flagsC_sound hW hsW rl rh rm (by omega) hc2 (fun k hk => ?_)
        (fun k hk => ?_) (fun k hk => ?_) hfl hj hexc⟩
      · have := hmg' k hk; omega
      · have := hlo' k hk; omega
      · have := hhi' k hk; have := hmg' k hk; omega

/-- **A passing `checkCell`**: every lane that is not excepted is separated from the points of the
grid `2^s`, widened by its margin. -/
theorem checkCell_sound {C : Cfg} {cLo cHi : List Nat} {aLo aHi rLo rHi : Nat}
    {exc : List (Nat × Nat)} {b0 nb : Nat}
    (h : checkCell C cLo cHi aLo aHi rLo rHi exc b0 nb = true) :
    ∀ i < nb, ∀ j < 2 ^ cLo.length, j ∉ excAt exc (b0 + i) →
      SepCell C.s (blkLo C.P cLo aLo rLo (b0 + i) j) (blkHi C.P cHi aHi rHi (b0 + i) j)
        (cl C.M (blkHi C.P cHi aHi rHi (b0 + i) j) C.K) := by
  simp only [checkCell, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrows, hlen⟩, hPB⟩, hBW⟩, hs1⟩, hsW⟩, hsB⟩, hMB⟩, hK⟩, hrLo⟩, hrHi⟩, hblk⟩ := h
  have hlen' : cLo.length = cHi.length := Nat.eq_of_beq_eq_true hlen
  rw [pow2_eq] at hK
  have R : Room C := ⟨by omega, hPB, hBW, hs1, hsB, hMB, hK⟩
  have hW := R.hW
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
  intro i hi j hj hexc
  have := blocksCell_spec R rl rh hf hg nb b0 _ _ hblk i hi j hj hexc
  rw [G_eq _ _ _ 1 j Nat.one_pos (by simpa using hj),
    G_eq _ _ _ 1 j Nat.one_pos (by simpa [← hlen'] using hj), chain_add', chain_add'] at this
  simpa [blkLo, blkHi] using this

end Sound

end Mathri.LaneGeo

