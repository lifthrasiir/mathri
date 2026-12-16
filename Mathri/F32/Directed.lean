/-
Rounding in every direction from a strict enclosure.

`IsRound m v y`: the binary32 `y` is the IEEE 754 rounding of the nonzero real `v` in the direction
`m` (`Model.roundAt fmt v m` on the unbounded grid, then the overflow of the direction: past the
largest finite value, `±∞` toward it and the largest finite value away from it; a zero result
carries the sign of `v`).

`EnclX lo hi v`: an enclosure (`Encl`) that is `[v, v]` whenever `v` is a binary32, and whose zero
ends carry the sign of `v`. Then `sel m lo hi` (`lo` down, `hi` up, toward zero the end on the side
of zero) is the rounding of `v` in the direction `m` (`sel_spec`): an interval program run in
round-to-nearest gives the result of every other direction.
-/
module

public import Mathri.F32.Interval

@[expose] public section

namespace Mathri.F32

set_option maxRecDepth 8000

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Floats.Formats.Flocq
open FloatLib.Numerics

/-- A rounding direction. -/
abbrev Mode := Model.IEEERoundingMode

/-- The largest finite binary32 value. -/
noncomputable abbrev maxR : ℝ := (Model.posMaxFinite fmt).toReal

/-- The sign bit of a word. -/
def signBit (y : Binary32) : Bool := decide (2 ^ 31 ≤ ExecFloat.Binary.toNatBits y)

/-- **The rounding of a nonzero real** `v` to binary32 in the direction `m`, with overflow. -/
def IsRound (m : Mode) (v : ℝ) (y : Binary32) : Prop :=
  if |Model.roundAt fmt v m| ≤ maxR then
    Fin32 y ∧ val y = Model.roundAt fmt v m ∧ (Model.roundAt fmt v m = 0 → (signBit y = true ↔ v < 0))
  else if 0 < Model.roundAt fmt v m then
    (if m = .down ∨ m = .towardZero then Fin32 y ∧ val y = maxR else y = pinf)
  else
    (if m = .up ∨ m = .towardZero then Fin32 y ∧ val y = -maxR else y = ninf)

/-- **A strict enclosure**: `[v, v]` when `v` is a binary32, zero ends with the sign of `v`. -/
def EnclX (lo hi : Binary32) (v : ℝ) : Prop :=
  Encl lo hi v ∧ (lo ≠ hi → ∀ z : Binary32, Fin32 z → val z ≠ v) ∧
    (0 < v → Fin32 lo → val lo = 0 → signBit lo = false) ∧
    (v < 0 → Fin32 hi → val hi = 0 → signBit hi = true)

/-- The end of an enclosure that is the rounding in the direction `m`. -/
def sel (m : Mode) (lo hi : Binary32) : Binary32 :=
  match m with
  | .up => hi
  | .towardZero => if signBit lo then hi else lo
  | _ => lo

/-! ## The grid and the binary32 values -/

/-- Every finite binary32 value is at most the largest in magnitude. -/
theorem abs_val_le_max {z : Binary32} (hz : Fin32 z) : |val z| ≤ maxR :=
  Model.abs_toReal_le_posMaxFinite_of_isFinite _ hz

/-- **A grid point within the finite range is a binary32 value.** -/
theorem exists_of_grid {g : ℝ} (hg : OnGrid g) (hb : |g| ≤ maxR) :
    ∃ z : Binary32, Fin32 z ∧ val z = g := by
  obtain ⟨m, e, rfl, hm, he⟩ := hg
  set q : ℚ := (m : ℚ) * 2 ^ e with hq
  have hqr : ((q : ℚ) : ℝ) = (m : ℝ) * 2 ^ e := by rw [hq]; push_cast; ring
  have hfin : Model.isFinite (Model.ofRat fmt q) = true :=
    Model.isFinite_ofRat q fmt_ieee (by rw [hqr]; exact hb)
  have hM : ExecFloat.Binary.toModel (ExecFloat.Binary.ofModel (Model.ofRat fmt q) : Binary32) =
      Model.ofRat fmt q := ExecFloat.Binary.toModel_ofModel _
  refine ⟨ExecFloat.Binary.ofModel (Model.ofRat fmt q), ?_, ?_⟩
  · show Model.isFinite (ExecFloat.Binary.toModel _) = true
    rw [hM]; exact hfin
  · show Model.toReal (ExecFloat.Binary.toModel _) = _
    rw [hM]
    refine (Model.toReal_ofRat_eq_roundAt q fmt_ieee hfin).trans ?_
    rw [hqr]
    exact roundAt_of_onGrid ⟨m, e, rfl, hm, he⟩

private theorem rd_point (v : ℝ) :
    RoundDownPoint (GenericRepresentable binaryRadix (Model.fexpOf fmt)) v
      (Model.roundAt fmt v .down) :=
  round_floor_point v

private theorem ru_point (v : ℝ) :
    RoundUpPoint (GenericRepresentable binaryRadix (Model.fexpOf fmt)) v
      (Model.roundAt fmt v .up) :=
  round_ceil_point v

/-- Toward zero is down on the nonnegative reals. -/
private theorem rz_eq_rd {v : ℝ} (hv : 0 ≤ v) : Model.roundAt fmt v .towardZero = Model.roundAt fmt v .down := by
  have h1 := ((round_trunc_point (β := binaryRadix) (fexp := Model.fexpOf fmt) v).1 hv)
  have h2 := rd_point v
  rw [show Model.roundAt fmt v .towardZero =
    round (β := binaryRadix) (fexp := Model.fexpOf fmt) truncRound v from rfl]
  exact le_antisymm (h2.2.2 _ h1.1 h1.2.1) (h1.2.2 _ h2.1 h2.2.1)

/-- Toward zero is up on the nonpositive reals. -/
private theorem rz_eq_ru {v : ℝ} (hv : v ≤ 0) : Model.roundAt fmt v .towardZero = Model.roundAt fmt v .up := by
  have h1 := ((round_trunc_point (β := binaryRadix) (fexp := Model.fexpOf fmt) v).2 hv)
  have h2 := ru_point v
  rw [show Model.roundAt fmt v .towardZero =
    round (β := binaryRadix) (fexp := Model.fexpOf fmt) truncRound v from rfl]
  exact le_antisymm (h1.2.2 _ h2.1 h2.2.1) (h2.2.2 _ h1.1 h1.2.1)

/-! ## Facts about the ends -/

private theorem grid_max : OnGrid maxR := by
  rw [maxR, posMax_eq]; exact_mod_cast onGrid_of_int 16777215 104 (by norm_num) (by norm_num)

private theorem maxR_pos : 0 < maxR := by rw [maxR, posMax_eq]; positivity

private theorem exists_max : ∃ z : Binary32, Fin32 z ∧ val z = maxR :=
  exists_of_grid grid_max (by rw [abs_of_pos maxR_pos])

private theorem exists_negmax : ∃ z : Binary32, Fin32 z ∧ val z = -maxR :=
  exists_of_grid (onGrid_neg grid_max) (by rw [abs_neg, abs_of_pos maxR_pos])

theorem exists_zero : ∃ z : Binary32, Fin32 z ∧ val z = 0 :=
  exists_of_grid onGrid_zero (by rw [abs_zero]; exact maxR_pos.le)

private theorem signBit_of_pos {z : Binary32} (hz : Fin32 z) (h0 : 0 < val z) : signBit z = false := by
  have := word_pos hz h0
  unfold signBit; simp only [decide_eq_false_iff_not]; omega

private theorem signBit_of_neg {z : Binary32} (hz : Fin32 z) (h0 : val z < 0) : signBit z = true := by
  unfold signBit; simp only [decide_eq_true_eq]
  by_contra h
  exact absurd ((val_word_sign z hz).1 (by omega)) (not_le.2 h0)

private theorem signBit_ninf : signBit ninf = true := by decide

/-- An enclosure from `-∞`: its `hi` is the least binary32, and `v` lies below it. -/
private theorem ninf_case {hi : Binary32} {v : ℝ} (h : EnclX ninf hi v) (hne : ninf ≠ hi) :
    v < -maxR ∧ Fin32 hi ∧ val hi = -maxR := by
  obtain ⟨⟨-, hh, hb⟩, hx, -, -⟩ := h
  obtain ⟨zm, zmf, zmv⟩ := exists_negmax
  have hhf : Fin32 hi ∧ v ≤ val hi := hh.resolve_left fun hp => hb zm zmf (.inl rfl) (.inl hp)
  have h1 : val hi ≤ -maxR := by
    by_contra hc
    exact hb zm zmf (.inl rfl) (.inr ⟨hhf.1, by rw [zmv]; linarith⟩)
  have h2 := neg_abs_le (val hi)
  have h3 := abs_val_le_max hhf.1
  have hvh : v ≠ val hi := fun e => hx hne hi hhf.1 e.symm
  exact ⟨lt_of_le_of_ne (hhf.2.trans h1) (fun e => hvh (by linarith)), hhf.1, by linarith⟩

/-- An enclosure up to `+∞`: its `lo` is the greatest binary32, and `v` lies above it. -/
private theorem pinf_case {lo : Binary32} {v : ℝ} (h : EnclX lo pinf v) (hne : lo ≠ pinf) :
    maxR < v ∧ Fin32 lo ∧ val lo = maxR := by
  obtain ⟨⟨hl, -, hb⟩, hx, -, -⟩ := h
  obtain ⟨zm, zmf, zmv⟩ := exists_max
  have hlf : Fin32 lo ∧ val lo ≤ v := hl.resolve_left fun hn => hb zm zmf (.inl hn) (.inl rfl)
  have h1 : maxR ≤ val lo := by
    by_contra hc
    exact hb zm zmf (.inr ⟨hlf.1, by rw [zmv]; linarith⟩) (.inl rfl)
  have h3 := le_abs_self (val lo)
  have h4 := abs_val_le_max hlf.1
  have hvl : val lo ≠ v := hx hne lo hlf.1
  exact ⟨lt_of_le_of_ne (h1.trans hlf.2) (fun e => hvl (by linarith)), hlf.1, by linarith⟩

/-- Equal ends enclose their own value. -/
private theorem eq_case {c : Binary32} {v : ℝ} (h : EnclX c c v) : Fin32 c ∧ val c = v := by
  obtain ⟨⟨hl, hh, -⟩, -⟩ := h
  rcases hl with hl | ⟨hlf, hlv⟩
  · rcases hh with hh | ⟨hhf, -⟩
    · exact absurd (hl.symm.trans hh) (by decide)
    · exact absurd (hl ▸ hhf) (by decide)
  · rcases hh with hh | ⟨-, hhv⟩
    · exact absurd (hh ▸ hlf) (by decide)
    · exact ⟨hlf, le_antisymm hlv hhv⟩

/-! ## Down and up -/

/-- **Rounding down is `lo`.** -/
private theorem rd_of_enclX {lo hi : Binary32} {v : ℝ} (h : EnclX lo hi v) (hv : v ≠ 0) :
    IsRound .down v lo := by
  obtain ⟨hp, hrv, hmx⟩ := rd_point v
  have hrg := (onGrid_iff _).1 hp
  set r := Model.roundAt fmt v .down with hr
  unfold IsRound
  rw [← hr]
  by_cases he : lo = hi
  · subst he
    obtain ⟨hf, hfv⟩ := eq_case h
    have hrv' : r = v := le_antisymm hrv (hmx _ ((onGrid_iff _).2 (hfv ▸ onGrid_val hf)) le_rfl)
    simp only [(hrv' ▸ hfv ▸ abs_val_le_max hf), ↓reduceIte]
    exact ⟨hf, hfv.trans hrv'.symm, fun h0 => absurd (hrv'.symm.trans h0) hv⟩
  have hnx := h.2.1 he
  obtain ⟨⟨hl, hh, hb⟩, -, hz0, hz1⟩ := h
  rcases hl with hl | ⟨hlf, hlv⟩
  · -- `lo = -∞`
    subst hl
    obtain ⟨hvm, -, -⟩ := ninf_case ⟨⟨.inl rfl, hh, hb⟩, fun _ => hnx, fun _ h => absurd h (by decide),
      hz1⟩ he
    have hrm : r < -maxR := hrv.trans_lt hvm
    have hra : ¬ |r| ≤ maxR := fun ha => by linarith [neg_abs_le r]
    have h0 : ¬ 0 < r := by linarith [maxR_pos]
    simp only [hra, h0, ↓reduceIte]
    simp
  have hlv' : val lo < v := lt_of_le_of_ne hlv (hnx lo hlf)
  have hlr : val lo ≤ r := hmx _ ((onGrid_iff _).2 (onGrid_val hlf)) hlv
  by_cases hrm : maxR < r
  · -- overflow: `hi = +∞`, `lo` the greatest binary32
    have hhp : hi = pinf := by
      rcases hh with hh | ⟨hhf, hhv⟩
      · exact hh
      · have := le_abs_self (val hi); have := abs_val_le_max hhf; linarith
    subst hhp
    obtain ⟨-, -, hlm⟩ := pinf_case ⟨⟨.inr ⟨hlf, hlv⟩, .inl rfl, hb⟩, fun _ => hnx, hz0,
      fun _ h => absurd h (by decide)⟩ he
    have hra : ¬ |r| ≤ maxR := fun ha => by linarith [le_abs_self r]
    have h0 : 0 < r := by linarith [maxR_pos]
    simp only [hra, h0, true_or, ↓reduceIte]
    exact ⟨hlf, hlm⟩
  -- `r` is a binary32 value, not above `lo`
  have hra : |r| ≤ maxR := by
    rw [abs_le]; have := neg_abs_le (val lo); have := abs_val_le_max hlf
    constructor <;> linarith
  have hrl : r = val lo := by
    by_contra hc
    obtain ⟨z, zf, zv⟩ := exists_of_grid hrg hra
    refine hb z zf (.inr ⟨hlf, by rw [zv]; exact lt_of_le_of_ne hlr (Ne.symm hc)⟩) ?_
    rcases hh with hh | ⟨hhf, hhv⟩
    · exact .inl hh
    · have hvh : v < val hi := lt_of_le_of_ne hhv (fun e => hnx hi hhf e.symm)
      exact .inr ⟨hhf, by rw [zv]; exact lt_of_le_of_lt hrv hvh⟩
  simp only [hra, ↓reduceIte]
  refine ⟨hlf, hrl.symm, fun h0 => ?_⟩
  have hv0 : 0 < v := by rw [← hrl, h0] at hlv'; exact hlv'
  rw [hz0 hv0 hlf (by rw [← hrl, h0])]
  simp only [Bool.false_eq_true, false_iff, not_lt]; exact hv0.le

/-- **Rounding up is `hi`.** -/
private theorem ru_of_enclX {lo hi : Binary32} {v : ℝ} (h : EnclX lo hi v) (hv : v ≠ 0) :
    IsRound .up v hi := by
  obtain ⟨hp, hrv, hmx⟩ := ru_point v
  have hrg := (onGrid_iff _).1 hp
  set r := Model.roundAt fmt v .up with hr
  unfold IsRound
  rw [← hr]
  by_cases he : lo = hi
  · subst he
    obtain ⟨hf, hfv⟩ := eq_case h
    have hrv' : r = v := le_antisymm (hmx _ ((onGrid_iff _).2 (hfv ▸ onGrid_val hf)) le_rfl) hrv
    simp only [(hrv' ▸ hfv ▸ abs_val_le_max hf), ↓reduceIte]
    exact ⟨hf, hfv.trans hrv'.symm, fun h0 => absurd (hrv'.symm.trans h0) hv⟩
  have hnx := h.2.1 he
  obtain ⟨⟨hl, hh, hb⟩, -, hz0, hz1⟩ := h
  rcases hh with hh | ⟨hhf, hhv⟩
  · -- `hi = +∞`
    subst hh
    obtain ⟨hvm, -, -⟩ := pinf_case ⟨⟨hl, .inl rfl, hb⟩, fun _ => hnx, hz0,
      fun _ h => absurd h (by decide)⟩ he
    have hrm : maxR < r := hvm.trans_le hrv
    have hra : ¬ |r| ≤ maxR := fun ha => by linarith [le_abs_self r]
    have h0 : 0 < r := by linarith [maxR_pos]
    simp only [hra, h0, ↓reduceIte]
    simp
  have hhv' : v < val hi := lt_of_le_of_ne hhv (fun e => hnx hi hhf e.symm)
  have hhr : r ≤ val hi := hmx _ ((onGrid_iff _).2 (onGrid_val hhf)) hhv
  by_cases hrm : r < -maxR
  · -- overflow: `lo = -∞`, `hi` the least binary32
    have hln : lo = ninf := by
      rcases hl with hl | ⟨hlf, hlv⟩
      · exact hl
      · have := neg_abs_le (val lo); have := abs_val_le_max hlf; linarith
    subst hln
    obtain ⟨-, -, hhm⟩ := ninf_case ⟨⟨.inl rfl, .inr ⟨hhf, hhv⟩, hb⟩, fun _ => hnx,
      fun _ h => absurd h (by decide), hz1⟩ he
    have hra : ¬ |r| ≤ maxR := fun ha => by linarith [neg_abs_le r]
    have h0 : ¬ 0 < r := by linarith [maxR_pos]
    simp only [hra, h0, true_or, ↓reduceIte]
    exact ⟨hhf, hhm⟩
  have hra : |r| ≤ maxR := by
    rw [abs_le]; have := le_abs_self (val hi); have := abs_val_le_max hhf
    constructor <;> linarith
  have hrh : r = val hi := by
    by_contra hc
    obtain ⟨z, zf, zv⟩ := exists_of_grid hrg hra
    refine hb z zf ?_ (.inr ⟨hhf, by rw [zv]; exact lt_of_le_of_ne hhr hc⟩)
    rcases hl with hl | ⟨hlf, hlv⟩
    · exact .inl hl
    · have hlv' : val lo < v := lt_of_le_of_ne hlv (hnx lo hlf)
      exact .inr ⟨hlf, by rw [zv]; exact lt_of_lt_of_le hlv' hrv⟩
  simp only [hra, ↓reduceIte]
  refine ⟨hhf, hrh.symm, fun h0 => ?_⟩
  have hv0 : v < 0 := by rw [← hrh, h0] at hhv'; exact hhv'
  rw [hz1 hv0 hhf (by rw [← hrh, h0])]
  simp only [true_iff]; exact hv0

/-! ## Toward zero, and the selection -/

/-- An enclosure of a positive real starts at a nonnegative binary32. -/
private theorem lo_of_pos {lo hi : Binary32} {v : ℝ} (h : EnclX lo hi v) (hv : 0 < v) :
    Fin32 lo ∧ signBit lo = false := by
  obtain ⟨⟨hl, hh, hb⟩, hx, hz0, hz1⟩ := h
  rcases hl with hl | ⟨hlf, hlv⟩
  · subst hl
    have hne : ninf ≠ hi := fun e => by
      subst e; rcases hh with hh | ⟨hhf, -⟩
      · exact absurd hh (by decide)
      · exact absurd hhf (by decide)
    obtain ⟨hvm, -⟩ := ninf_case ⟨⟨.inl rfl, hh, hb⟩, hx, hz0, hz1⟩ hne
    linarith [maxR_pos]
  refine ⟨hlf, ?_⟩
  rcases lt_trichotomy (val lo) 0 with h0 | h0 | h0
  · exfalso
    obtain ⟨z, zf, zv⟩ := exists_zero
    refine hb z zf (.inr ⟨hlf, by rw [zv]; exact h0⟩) ?_
    rcases hh with hh | ⟨hhf, hhv⟩
    · exact .inl hh
    · exact .inr ⟨hhf, by rw [zv]; linarith⟩
  · exact hz0 hv hlf h0
  · exact signBit_of_pos hlf h0

/-- An enclosure of a negative real starts at a negative binary32 or `-∞`. -/
private theorem lo_of_neg {lo hi : Binary32} {v : ℝ} (h : EnclX lo hi v) (hv : v < 0) :
    signBit lo = true := by
  obtain ⟨⟨hl, -, -⟩, -⟩ := h
  rcases hl with hl | ⟨hlf, hlv⟩
  · rw [hl]; exact signBit_ninf
  · exact signBit_of_neg hlf (hlv.trans_lt hv)

/-- **The selection is the rounding** in each direction but to nearest. -/
theorem sel_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {lo hi : Binary32} {v : ℝ} (h : EnclX lo hi v) (hv : v ≠ 0) :
    IsRound m v (sel m lo hi) := by
  rcases hm with rfl | rfl | rfl
  · exact rd_of_enclX h hv
  · exact ru_of_enclX h hv
  rcases lt_or_gt_of_ne hv with hn | hp
  · have hd := ru_of_enclX h hv
    simp only [sel, lo_of_neg h hn, ↓reduceIte]
    have r0 : Model.roundAt fmt v .up ≤ 0 := by
      have := Model.roundAt_mono fmt hn.le .up; have := Model.roundAt_zero fmt .up; linarith
    unfold IsRound at hd ⊢
    rw [rz_eq_ru hn.le]
    by_cases ha : |Model.roundAt fmt v .up| ≤ maxR
    · simp only [ha, ↓reduceIte] at hd ⊢; exact hd
    · have hn' : ¬ 0 < Model.roundAt fmt v .up := not_lt.2 r0
      simp only [ha, hn', ↓reduceIte] at hd ⊢
      simpa using hd
  · have hd := rd_of_enclX h hv
    simp only [sel, (lo_of_pos h hp).2, Bool.false_eq_true, ↓reduceIte]
    have r0 : 0 ≤ Model.roundAt fmt v .down := by
      have := Model.roundAt_mono fmt hp.le .down; have := Model.roundAt_zero fmt .down; linarith
    unfold IsRound at hd ⊢
    rw [rz_eq_rd hp.le]
    by_cases ha : |Model.roundAt fmt v .down| ≤ maxR
    · simp only [ha, ↓reduceIte] at hd ⊢; exact hd
    · have hp' : 0 < Model.roundAt fmt v .down := by
        rcases r0.lt_or_eq with h | h
        · exact h
        · exact absurd (by rw [← h, abs_zero]; exact maxR_pos.le) ha
      simp only [ha, hp', ↓reduceIte] at hd ⊢
      simpa using hd

/-- **Exactness from the ends**: the ends of a strict enclosure are equal exactly when `v` is a
binary32 value. The directed modes take the inexact flag from it (`lo ≠ hi`). -/
theorem enclX_eq_iff {lo hi : Binary32} {v : ℝ} (h : EnclX lo hi v) :
    lo = hi ↔ ∃ z : Binary32, Fin32 z ∧ val z = v := by
  constructor
  · rintro rfl
    exact ⟨lo, eq_case h⟩
  · rintro ⟨z, hz, hv⟩
    by_contra hne
    exact h.2.1 hne z hz hv

end Mathri.F32
