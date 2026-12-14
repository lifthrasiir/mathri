/-
The cells of the 25-bit grid for signed values: a nonzero binary64 `a` and a real `v` of the same
sign whose magnitudes lie in one cell give `F32.IsRound m v (rndM m a)` in every mode.

* `F64.signBit_rndM_neg`, `F64.rndM_isRound_neg`: `rnd` of a negative binary64 has its sign bit
  set, and gives the rounding of a negative `v` that rounds like it (the negative side of
  `F64.rndM_isRound`).
* `towardZeroMag m neg`, `awayMag m neg`: whether `m` rounds a value of the sign `neg` toward zero
  or away from it in magnitude.
* `isRound_of_cell_closed_signed`: `|val a|` in the cell `n`, at its lower end when the mode rounds
  toward zero in magnitude, at its upper end when away; `|v|` strictly inside.
  `isRound_of_cell_signed` is its open case.
-/
module

public import Mathri.F64.ModeRound
public import Mathri.F32.Cell
import Mathri.F32.Bits

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics
open Mathri.IR (Mode)

private theorem sign_magDown (s : Bool) (mant : ℕ) (e : ℤ) :
    Model.signBit (Model.roundDyadicMagnitudeDown F32.fmt s mant e) = s := by
  unfold Model.roundDyadicMagnitudeDown
  dsimp only
  cases s <;> split_ifs <;>
    simp only [Model.signBit_maxFinite, Model.signBit_ofFields,
      FloatFormat.isIEEE_binary32, Model.zero_eq_signedZero_of_isIEEE, Bool.false_eq_true,
      ↓reduceIte, Model.signBit_posZero, Model.signBit_negZero]

private theorem sign_magUp (s : Bool) (mant : ℕ) (e : ℤ) :
    Model.signBit (Model.roundDyadicMagnitudeUp F32.fmt s mant e) = s := by
  unfold Model.roundDyadicMagnitudeUp Model.packRoundedSubnormal Model.packRoundedNormal
  dsimp only
  cases s <;> split_ifs <;>
    simp only [Model.signBit_ofFields, FloatFormat.isIEEE_binary32,
      Model.nativeOverflow_eq_signedInf_of_isIEEE, Bool.false_eq_true, ↓reduceIte,
      Model.signBit_posInf, Model.signBit_negInf]

/-- Directed rounding of a dyadic keeps its sign. -/
private theorem sign_round (m : Mode) (d : FloatLib.Numerics.Dyadic) :
    Model.signBit (Model.Internal.Directed.roundDyadic F32.fmt m d) = d.negative := by
  have hz : ∀ s : Bool, Model.signBit
      (if s = true then Model.negZero F32.fmt else Model.posZero F32.fmt) = s := by decide
  have hn : Model.signBit (Model.roundDyadic F32.fmt d) = d.negative :=
    Model.signBit_roundDyadic (by decide) d
  have ha : Model.signBit (Model.roundDyadicAway F32.fmt d) = d.negative := by
    unfold Model.roundDyadicAway
    split_ifs <;> simp [sign_magUp, hz]
  cases m <;> simp only [Model.Internal.Directed.roundDyadic]
  · exact hn
  · unfold Model.roundDyadicNearestAway; split_ifs
    · exact ha
    · exact hn
  · unfold Model.roundDyadicTowardZero
    split_ifs <;> simp [sign_magDown, hz]
  · unfold Model.roundDyadicUp
    cases h : d.negative <;> split_ifs <;> simp_all [sign_magUp, sign_magDown]
  · unfold Model.roundDyadicDown
    cases h : d.negative <;> split_ifs <;> simp_all [sign_magUp, sign_magDown]
  · exact ha

/-- `rnd` of a negative binary64 has its sign bit set, in every mode. -/
theorem signBit_rndM_neg (m : Mode) {a : Binary64} (ha : Fin64 a) (hneg : val a < 0) :
    F32.signBit (rndM m a) = true := by
  obtain ⟨d, hd⟩ := Model.exists_toDyadic?_of_isFinite ha
  have hdv : d.toReal = val a := by
    show d.toReal = Model.toReal (ExecFloat.Binary.toModel a)
    rw [Model.toReal_eq, hd]
  have hdn : d.negative = true := by
    by_contra h
    have h' : d.negative = false := by simpa using h
    have : 0 ≤ d.toReal := by
      simp only [FloatLib.Numerics.Dyadic.toReal, FloatLib.Numerics.Dyadic.cast_signedSignificand,
        h', Bool.false_eq_true, ite_false]
      positivity
    linarith
  have hc : Model.cast FloatFormat.binary64 FloatFormat.binary32 (ExecFloat.Binary.toModel a) m =
      Model.Internal.Directed.roundDyadic F32.fmt m d :=
    KernelPath.cast_of_finite m _ d hd (by decide)
  have hM : ExecFloat.Binary.toModel (rndM m a) =
      Model.cast FloatFormat.binary64 FloatFormat.binary32 (ExecFloat.Binary.toModel a) m :=
    ExecFloat.Binary.toModel_ofModel _
  have hsb : Model.signBit (ExecFloat.Binary.toModel (rndM m a)) = true := by
    rw [hM, hc]; exact (sign_round m d).trans hdn
  obtain ⟨hs, -, -⟩ := F32.fields_of_word (ExecFloat.Binary.toModel (rndM m a))
  have hb : ExecFloat.Binary.toNatBits (rndM m a) =
      (ExecFloat.Binary.toModel (rndM m a)).bits.toNat := rfl
  have hlt := F32.bits32_lt (rndM m a)
  have h1 : (ExecFloat.Binary.toModel (rndM m a)).bits.toNat / 2 ^ 31 = 1 := by
    have := hs.symm.trans hsb
    simp only [decide_eq_true_eq] at this
    exact this
  unfold F32.signBit
  rw [hb] at hlt ⊢
  simp only [decide_eq_true_eq]
  omega

/-- **`rnd` gives the rounding of `v`** in every mode, from a negative binary64 down to the least
finite binary32 that rounds like the negative `v`. -/
theorem rndM_isRound_neg (m : Mode) {a : Binary64} (ha : Fin64 a) (hneg : val a < 0)
    (hmax : -F32.maxR ≤ val a) {v : ℝ} (hv : v < 0)
    (heq : Model.roundAt F32.fmt (val a) m = Model.roundAt F32.fmt v m) :
    F32.IsRound m v (rndM m a) := by
  have hr : |val a| ≤ (Model.posMaxFinite F32.fmt).toReal := by
    rw [abs_of_neg hneg]; exact neg_le.mp hmax
  obtain ⟨h1, h2⟩ := Model.cast_finite_roundAt F32.fmt_ieee m ha hr
  have hf : F32.Fin32 (rndM m a) :=
    (congrArg Model.isFinite (ExecFloat.Binary.toModel_ofModel _)).trans h1
  have hval : F32.val (rndM m a) = Model.roundAt F32.fmt v m := by
    unfold rndM F32.val
    exact ((ExecFloat.Binary.toReal_ofModel _).trans h2).trans heq
  have hb : |Model.roundAt F32.fmt v m| ≤ F32.maxR := hval ▸ F32.abs_val_le_max hf
  unfold F32.IsRound
  simp only [hb, ite_true]
  refine ⟨hf, hval, fun _ => ?_⟩
  rw [signBit_rndM_neg m ha hneg]
  simp only [true_iff]
  exact hv

end Mathri.F64

namespace Mathri.F32

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- Whether `m` rounds a value of the sign `neg` (`true`: negative) toward zero in magnitude:
toward zero, or down a positive value, or up a negative one. -/
def towardZeroMag (m : Mode) (neg : Bool) : Bool :=
  match m, neg with
  | .towardZero, _ | .down, false | .up, true => true
  | _, _ => false

/-- Whether `m` rounds a value of the sign `neg` (`true`: negative) away from zero in magnitude:
away, or up a positive value, or down a negative one. -/
def awayMag (m : Mode) (neg : Bool) : Bool :=
  match m, neg with
  | .away, _ | .up, false | .down, true => true
  | _, _ => false

private theorem tz_pos (m : Mode) (h : towardZeroMag m false = true) :
    m = .down ∨ m = .towardZero := by
  revert h; cases m <;> decide

private theorem tz_neg (m : Mode) (h : towardZeroMag m true = true) :
    m.negate = .down ∨ m.negate = .towardZero := by
  revert h; cases m <;> decide

private theorem aw_pos (m : Mode) (h : awayMag m false = true) : m = .up ∨ m = .away := by
  revert h; cases m <;> decide

private theorem aw_neg (m : Mode) (h : awayMag m true = true) :
    m.negate = .up ∨ m.negate = .away := by
  revert h; cases m <;> decide

private theorem g25_nonneg (n : ℕ) : 0 ≤ g25 n := by
  unfold g25; split_ifs <;> positivity

/-- The rounding of a magnitude in a closed cell, in the mode of its sign: a positive `z` in `m`,
a negative one through its magnitude in `m.negate`. -/
private theorem roundAt_signed (m : Mode) (n : ℕ) {z : ℝ} (hz : z ≠ 0) (h1 : g25 n ≤ |z|)
    (h2 : |z| ≤ g25 (n + 1))
    (hlo : g25 n = |z| → towardZeroMag m (decide (z < 0)) = true)
    (hhi : |z| = g25 (n + 1) → awayMag m (decide (z < 0)) = true) :
    Model.roundAt fmt z m =
      if z < 0 then -g25 (cellSel m.negate n) else g25 (cellSel m n) := by
  rcases hz.lt_or_gt with hn | hp
  · rw [abs_of_neg hn] at h1 h2 hlo hhi
    simp only [hn, decide_true, ite_true] at hlo hhi ⊢
    have e := Model.roundAt_neg fmt (-z) m
    rw [neg_neg] at e
    rw [e]
    congr 1
    exact roundAt_cell_closed m.negate n h1 h2 (fun h => tz_neg m (hlo h))
      (fun h => aw_neg m (hhi h))
  · rw [abs_of_pos hp] at h1 h2 hlo hhi
    simp only [not_lt.2 hp.le, decide_false, ite_false] at hlo hhi ⊢
    exact roundAt_cell_closed m n h1 h2 (fun h => tz_pos m (hlo h)) (fun h => aw_pos m (hhi h))

/-- **A half-closed cell, signed**: a nonzero finite binary64 `a` and a real `v` of the same sign,
`|val a|` up to the largest binary32 and in the cell `n` (at its lower end only when `m` rounds
toward zero in magnitude, at its upper end only when away), `|v|` strictly inside: `rnd` of `a`
is the rounding of `v`. -/
theorem isRound_of_cell_closed_signed (m : Mode) (n : ℕ) {a : Binary64} (ha : F64.Fin64 a)
    (ha0 : F64.val a ≠ 0) {v : ℝ} (hs : F64.val a < 0 ↔ v < 0) (hmax : |F64.val a| ≤ maxR)
    (h1 : g25 n ≤ |F64.val a|) (h2 : |F64.val a| ≤ g25 (n + 1))
    (hlo : g25 n = |F64.val a| → towardZeroMag m (decide (F64.val a < 0)) = true)
    (hhi : |F64.val a| = g25 (n + 1) → awayMag m (decide (F64.val a < 0)) = true)
    (hv1 : g25 n < |v|) (hv2 : |v| < g25 (n + 1)) :
    IsRound m v (F64.rndM m a) := by
  have hv0 : v ≠ 0 := fun h => by
    rw [h, abs_zero] at hv1; exact absurd hv1 (not_lt.2 (g25_nonneg n))
  have ea := roundAt_signed m n ha0 h1 h2 hlo hhi
  have ev := roundAt_signed m n hv0 hv1.le hv2.le (fun h => absurd h hv1.ne)
    (fun h => absurd h hv2.ne)
  have heq : Model.roundAt fmt (F64.val a) m = Model.roundAt fmt v m := by
    rw [ea, ev]; simp only [hs]
  rcases ha0.lt_or_gt with hn | hp
  · rw [abs_of_neg hn] at hmax
    exact F64.rndM_isRound_neg m ha hn (by linarith only [hmax]) (hs.1 hn) heq
  · rw [abs_of_pos hp] at hmax
    have hvp : 0 < v := by
      rcases hv0.lt_or_gt with h | h
      · exact absurd (hs.2 h) (not_lt.2 hp.le)
      · exact h
    exact F64.rndM_isRound m ha hp hmax hvp heq

/-- **A cell, signed**: a nonzero finite binary64 `a` and a real `v` of the same sign, `|val a|`
up to the largest binary32, both magnitudes strictly inside the cell `n`: `rnd` of `a` is the
rounding of `v` in every mode. -/
theorem isRound_of_cell_signed (m : Mode) (n : ℕ) {a : Binary64} (ha : F64.Fin64 a)
    (ha0 : F64.val a ≠ 0) {v : ℝ} (hs : F64.val a < 0 ↔ v < 0) (hmax : |F64.val a| ≤ maxR)
    (ha1 : g25 n < |F64.val a|) (ha2 : |F64.val a| < g25 (n + 1))
    (hv1 : g25 n < |v|) (hv2 : |v| < g25 (n + 1)) :
    IsRound m v (F64.rndM m a) :=
  isRound_of_cell_closed_signed m n ha ha0 hs hmax ha1.le ha2.le (fun h => absurd h ha1.ne)
    (fun h => absurd h ha2.ne) hv1 hv2

end Mathri.F32
