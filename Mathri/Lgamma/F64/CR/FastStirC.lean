/-
The constants of Stirling's series of the fast paths (`Mathri.Lgamma.stirDD`): the coefficients
(`stCoef`, `stHead`) and `1/y` as a double-double (`st_inv`).
-/
module

public import Mathri.Lgamma.F64.CR.FastHorn
public import Mathri.Real.StirlingK
import Mathri.Lgamma.F64.CR.Acc
import Mathri.Lgamma.F64.CR.AccConsts
import Mathri.F64.FastSum
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 Mathri.Pow Mathri.Real FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Lgamma.F64.CR.FastData

set_option exponentiation.threshold 2000

/-! ## The constants -/

private def stCoefOK (k : ℕ) (B : ℚ) : Bool :=
  match ExecFloat.Binary.toRat? (fw (fc.getD (10 + k) 0)) with
  | some c =>
    decide (|c * 2 ^ 192 - (F64.CR.AccData.stir.getD k 0 : ℚ)| ≤
      |(F64.CR.AccData.stir.getD k 0 : ℚ)| / 2 ^ 53 + 2) && decide (|c| ≤ B)
  | none => false

private theorem stCoefs_ok :
    (stCoefOK 1 (28 / 10000) && stCoefOK 2 (8 / 10000) && stCoefOK 3 (6 / 10000) &&
      stCoefOK 4 (9 / 10000) && stCoefOK 5 (2 / 1000) && stCoefOK 6 (7 / 1000) &&
      stCoefOK 7 (3 / 100) && stCoefOK 8 (2 / 10) && stCoefOK 9 (14 / 10) &&
      stCoefOK 10 14 && stCoefOK 11 160 && stCoefOK 12 2200 && stCoefOK 13 37000 &&
      stCoefOK 14 700000 && stCoefOK 15 16000000) = true := by
  decide +kernel

private def stHeadOK : Bool :=
  match ExecFloat.Binary.toRat? (fw (fc.getD 10 0)), ExecFloat.Binary.toRat? (fw (fc.getD 6 0)),
      ExecFloat.Binary.toRat? (fw (fc.getD 7 0)), ExecFloat.Binary.toRat? (fw (fc.getD 8 0)) with
  | some a, some b, some c, some d =>
    decide (|a + b - 1 / 12| ≤ 1 / 2 ^ 100) && decide (|a| ≤ 84 / 1000) &&
      decide (|b| ≤ 1 / 2 ^ 55) &&
      decide (|(c + d) * 2 ^ 192 - (hl2piW : ℚ)| ≤ 2 ^ 90) && decide (|c| ≤ 1) &&
      decide (|d| ≤ 1 / 2 ^ 50)
  | _, _, _, _ => false

private theorem stHead_ok : stHeadOK = true := by decide +kernel

private theorem of_toRat {x : Binary64} {q : ℚ} (h : ExecFloat.Binary.toRat? x = some q) :
    Fin64 x ∧ val x = q :=
  ⟨FloatLib.Floats.Formats.BinaryInterchange.Model.Algebraic.isFinite_of_toRat?_eq_some
    (value := ExecFloat.Binary.toModel x) h, ExecFloat.Binary.toReal_of_toRat?_eq_some h⟩

/-- The coefficient `k` of the series, rounded. -/
private theorem stCoef {k : ℕ} {B : ℚ} (hk : k < 19) (h : stCoefOK k B = true) :
    Fin64 (fcw (10 + k)) ∧ |val (fcw (10 + k)) - stirA k| ≤ |stirA k| / 2 ^ 53 + 1 / 2 ^ 180 ∧
      |val (fcw (10 + k))| ≤ B := by
  unfold stCoefOK at h
  change Fin64 (fw (fc.getD (10 + k) 0)) ∧ |val (fw (fc.getD (10 + k) 0)) - _| ≤ _ ∧
    |val (fw (fc.getD (10 + k) 0))| ≤ _
  generalize hq : ExecFloat.Binary.toRat? (fw (fc.getD (10 + k) 0)) = o at h
  cases o with
  | none => simp at h
  | some c =>
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    obtain ⟨f, v⟩ := of_toRat hq
    obtain ⟨h1, h2⟩ := h
    refine ⟨f, ?_, by rw [v]; exact_mod_cast h2⟩
    have s := accStir_err hk
    set w : ℝ := (F64.CR.AccData.stir.getD k 0 : ℝ) with hw
    have c1 : |(c : ℝ) * 2 ^ 192 - w| ≤ |w| / 2 ^ 53 + 2 := by
      have := (Rat.cast_le (K := ℝ)).2 h1
      push_cast at this
      exact this
    have P : (0 : ℝ) < 2 ^ 192 := by positivity
    have wa : |w| ≤ |stirA k| * 2 ^ 192 + 1 := by
      have := abs_le_of_sub s
      rwa [abs_mul, abs_of_pos P] at this
    have d : |((c : ℝ) - stirA k) * 2 ^ 192| ≤ (|stirA k| / 2 ^ 53 + 1 / 2 ^ 180) * 2 ^ 192 := by
      have e : ((c : ℝ) - stirA k) * 2 ^ 192 = ((c : ℝ) * 2 ^ 192 - w) +
          (w - stirA k * 2 ^ 192) := by ring
      have n : (1 : ℝ) / 2 ^ 53 + 2 + 1 ≤ 1 / 2 ^ 180 * 2 ^ 192 := by norm_num
      have h53 := div_le_div_of_nonneg_right wa (show (0 : ℝ) ≤ 2 ^ 53 by positivity)
      have e2 : (|stirA k| * 2 ^ 192 + 1) / 2 ^ 53 =
          |stirA k| / 2 ^ 53 * 2 ^ 192 + 1 / 2 ^ 53 := by ring
      have h1 : |(c : ℝ) * 2 ^ 192 - w| ≤ |stirA k| / 2 ^ 53 * 2 ^ 192 + 1 / 2 ^ 53 + 2 := by
        refine c1.trans (add_le_add (h53.trans e2.le) le_rfl)
      have h2 : |stirA k| / 2 ^ 53 * 2 ^ 192 + 1 / 2 ^ 53 + 2 + 1 =
          |stirA k| / 2 ^ 53 * 2 ^ 192 + (1 / 2 ^ 53 + 2 + 1) := by ring
      rw [e, add_mul]
      exact (abs_add_le _ _).trans ((add_le_add h1 s).trans (h2.le.trans (add_le_add le_rfl n)))
    rw [abs_mul, abs_of_pos P] at d
    rw [v]
    exact le_of_mul_le_mul_right d P

theorem stHead :
    Fin64 (fcw 10) ∧ Fin64 (fcw 6) ∧ |val (fcw 10) + val (fcw 6) - 1 / 12| ≤ 1 / 2 ^ 100 ∧
      |val (fcw 10)| ≤ 84 / 1000 ∧ |val (fcw 6)| ≤ 1 / 2 ^ 55 ∧ Fin64 (fcw 7) ∧ Fin64 (fcw 8) ∧
      |val (fcw 7) + val (fcw 8) - Real.log (2 * Real.pi) / 2| ≤ 1 / 2 ^ 100 ∧
      |val (fcw 7)| ≤ 1 ∧ |val (fcw 8)| ≤ 1 / 2 ^ 50 := by
  have ok := stHead_ok
  unfold stHeadOK at ok
  change Fin64 (fw (fc.getD 10 0)) ∧ Fin64 (fw (fc.getD 6 0)) ∧
    |val (fw (fc.getD 10 0)) + val (fw (fc.getD 6 0)) - 1 / 12| ≤ _ ∧
    |val (fw (fc.getD 10 0))| ≤ _ ∧ |val (fw (fc.getD 6 0))| ≤ _ ∧ Fin64 (fw (fc.getD 7 0)) ∧
    Fin64 (fw (fc.getD 8 0)) ∧ |val (fw (fc.getD 7 0)) + val (fw (fc.getD 8 0)) - _| ≤ _ ∧
    |val (fw (fc.getD 7 0))| ≤ _ ∧ |val (fw (fc.getD 8 0))| ≤ _
  generalize ha : ExecFloat.Binary.toRat? (fw (fc.getD 10 0)) = a at ok
  generalize hb : ExecFloat.Binary.toRat? (fw (fc.getD 6 0)) = b at ok
  generalize hc : ExecFloat.Binary.toRat? (fw (fc.getD 7 0)) = c at ok
  generalize hd : ExecFloat.Binary.toRat? (fw (fc.getD 8 0)) = d at ok
  cases a with
  | none => simp at ok
  | some aq =>
  cases b with
  | none => simp at ok
  | some bq =>
  cases c with
  | none => simp at ok
  | some cq =>
  cases d with
  | none => simp at ok
  | some dq =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := ok
  obtain ⟨fa, va⟩ := of_toRat ha
  obtain ⟨fb, vb⟩ := of_toRat hb
  obtain ⟨fc', vc⟩ := of_toRat hc
  obtain ⟨fd, vd⟩ := of_toRat hd
  have cast : ∀ {x y : ℚ}, x ≤ y → (x : ℝ) ≤ y := fun h => Rat.cast_le.2 h
  have r1 := cast h1
  have r2 := cast h2
  have r3 := cast h3
  have r4 := cast h4
  have r5 := cast h5
  have r6 := cast h6
  push_cast at r1 r2 r3 r4 r5 r6
  refine ⟨fa, fb, by rwa [va, vb], by rwa [va], by rwa [vb], fc', fd, ?_, by rwa [vc],
    by rwa [vd]⟩
  rw [vc, vd]
  have h := hl2piW_err
  have P : (0 : ℝ) < 2 ^ 192 := by positivity
  have e : ((cq : ℝ) + dq - Real.log (2 * Real.pi) / 2) * 2 ^ 192 =
      (((cq : ℝ) + dq) * 2 ^ 192 - hl2piW) +
        ((hl2piW : ℝ) - 2 ^ 192 * (Real.log (2 * Real.pi) / 2)) := by ring
  have d : |((cq : ℝ) + dq - Real.log (2 * Real.pi) / 2) * 2 ^ 192| ≤
      1 / 2 ^ 100 * 2 ^ 192 := by
    have n : (2 : ℝ) ^ 90 + 2 ^ 10 ≤ 1 / 2 ^ 100 * 2 ^ 192 := by norm_num
    rw [e]
    exact (abs_add_le _ _).trans ((add_le_add r4 h).trans n)
  rw [abs_mul, abs_of_pos P] at d
  exact le_of_mul_le_mul_right d P

/-- The bounds of the fifteen coefficients after the first. -/
noncomputable def stB : List ℝ := [28 / 10000, 8 / 10000, 6 / 10000, 9 / 10000, 2 / 1000,
  7 / 1000, 3 / 100, 2 / 10, 14 / 10, 14, 160, 2200, 37000, 700000, 16000000]

/-- The fifteen words, their values and their bounds. -/
theorem st_words :
    WordsLe ((List.range 15).map fun k => fc.getD (11 + k) 0) stB ∧
      ∀ k < 15, |val (fw (fc.getD (11 + k) 0)) - stirA (k + 1)| ≤ stB.getD k 0 / 2 ^ 52 ∧
        |stirA (k + 1)| ≤ stB.getD k 0 * (1 + 1 / 2 ^ 40) := by
  have ok := stCoefs_ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o5⟩, o6⟩, o7⟩, o8⟩, o9⟩, o10⟩, o11⟩, o12⟩, o13⟩,
    o14⟩, o15⟩ := ok
  obtain ⟨f1, e1, b1⟩ := stCoef (k := 1) (by norm_num) o1
  obtain ⟨f2, e2, b2⟩ := stCoef (k := 2) (by norm_num) o2
  obtain ⟨f3, e3, b3⟩ := stCoef (k := 3) (by norm_num) o3
  obtain ⟨f4, e4, b4⟩ := stCoef (k := 4) (by norm_num) o4
  obtain ⟨f5, e5, b5⟩ := stCoef (k := 5) (by norm_num) o5
  obtain ⟨f6, e6, b6⟩ := stCoef (k := 6) (by norm_num) o6
  obtain ⟨f7, e7, b7⟩ := stCoef (k := 7) (by norm_num) o7
  obtain ⟨f8, e8, b8⟩ := stCoef (k := 8) (by norm_num) o8
  obtain ⟨f9, e9, b9⟩ := stCoef (k := 9) (by norm_num) o9
  obtain ⟨f10, e10, b10⟩ := stCoef (k := 10) (by norm_num) o10
  obtain ⟨f11, e11, b11⟩ := stCoef (k := 11) (by norm_num) o11
  obtain ⟨f12, e12, b12⟩ := stCoef (k := 12) (by norm_num) o12
  obtain ⟨f13, e13, b13⟩ := stCoef (k := 13) (by norm_num) o13
  obtain ⟨f14, e14, b14⟩ := stCoef (k := 14) (by norm_num) o14
  obtain ⟨f15, e15, b15⟩ := stCoef (k := 15) (by norm_num) o15
  have hw : WordsLe ((List.range 15).map fun k => fc.getD (11 + k) 0) stB := by
    unfold WordsLe stB
    simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
      List.map_nil]
    exact .cons ⟨f1, le_of_le_of_eq b1 (by norm_num)⟩ (
      .cons ⟨f2, le_of_le_of_eq b2 (by norm_num)⟩ (
      .cons ⟨f3, le_of_le_of_eq b3 (by norm_num)⟩ (
      .cons ⟨f4, le_of_le_of_eq b4 (by norm_num)⟩ (
      .cons ⟨f5, le_of_le_of_eq b5 (by norm_num)⟩ (
      .cons ⟨f6, le_of_le_of_eq b6 (by norm_num)⟩ (
      .cons ⟨f7, le_of_le_of_eq b7 (by norm_num)⟩ (
      .cons ⟨f8, le_of_le_of_eq b8 (by norm_num)⟩ (
      .cons ⟨f9, le_of_le_of_eq b9 (by norm_num)⟩ (
      .cons ⟨f10, le_of_le_of_eq b10 (by norm_num)⟩ (
      .cons ⟨f11, le_of_le_of_eq b11 (by norm_num)⟩ (
      .cons ⟨f12, le_of_le_of_eq b12 (by norm_num)⟩ (
      .cons ⟨f13, le_of_le_of_eq b13 (by norm_num)⟩ (
      .cons ⟨f14, le_of_le_of_eq b14 (by norm_num)⟩ (
      .cons ⟨f15, le_of_le_of_eq b15 (by norm_num)⟩ (.nil)))))))))))))))
  refine ⟨hw, fun k hk => ?_⟩
  have key : ∀ (v a B : ℝ), |v - a| ≤ |a| / 2 ^ 53 + 1 / 2 ^ 180 → |v| ≤ B → 1 / 2 ^ 20 ≤ B →
      |v - a| ≤ B / 2 ^ 52 ∧ |a| ≤ B * (1 + 1 / 2 ^ 40) := by
    intro v a B h hv hB
    have h1 := abs_le_of_sub (x := a) (y := v) ((abs_sub_comm _ _).trans_le h)
    have n1 : (1 : ℝ) / 2 ^ 180 ≤ 1 / 2 ^ 20 * (1 / 2 ^ 100) := by norm_num
    have n2 := mul_le_mul_of_nonneg_right hB (show (0 : ℝ) ≤ 1 / 2 ^ 100 by positivity)
    have h180 : (1 : ℝ) / 2 ^ 180 ≤ B * (1 / 2 ^ 100) := n1.trans n2
    have B0 : 0 ≤ B := le_trans (by positivity) hB
    have e53 : |a| / 2 ^ 53 = |a| * (1 / 2 ^ 53) := by ring
    have ha : |a| ≤ B * (1 + 1 / 2 ^ 40) := by
      have a0 := abs_nonneg a
      have m : B * (1 + 1 / 2 ^ 100) ≤ B * (1 + 1 / 2 ^ 40) * (1 - 1 / 2 ^ 53) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by norm_num) B0
      have m2 : |a| * (1 - 1 / 2 ^ 53) ≤ B * (1 + 1 / 2 ^ 40) * (1 - 1 / 2 ^ 53) := by
        have e1 : |a| * (1 - 1 / 2 ^ 53) = |a| - |a| * (1 / 2 ^ 53) := by ring
        have e2 : B * (1 + 1 / 2 ^ 100) = B + B * (1 / 2 ^ 100) := by ring
        linarith only [h1, hv, h, h180, m, e1, e2, e53]
      exact le_of_mul_le_mul_right m2 (by norm_num)
    refine ⟨h.trans ?_, ha⟩
    have m : B * (1 + 1 / 2 ^ 40) * (1 / 2 ^ 53) + B * (1 / 2 ^ 100) ≤ B / 2 ^ 52 := by
      have e : B * (1 + 1 / 2 ^ 40) * (1 / 2 ^ 53) + B * (1 / 2 ^ 100) =
          B * ((1 + 1 / 2 ^ 40) * (1 / 2 ^ 53) + 1 / 2 ^ 100) := by ring
      rw [e, show B / 2 ^ 52 = B * (1 / 2 ^ 52) by ring]
      exact mul_le_mul_of_nonneg_left (by norm_num) B0
    have m2 := mul_le_mul_of_nonneg_right ha (show (0 : ℝ) ≤ 1 / 2 ^ 53 by positivity)
    rw [e53]
    exact (add_le_add m2 h180).trans m
  have : ∀ k < 15, |val (fcw (10 + (k + 1))) - stirA (k + 1)| ≤
      |stirA (k + 1)| / 2 ^ 53 + 1 / 2 ^ 180 ∧ |val (fcw (10 + (k + 1)))| ≤ stB.getD k 0 ∧
      1 / 2 ^ 20 ≤ stB.getD k 0 := by
    intro k hk
    have pick : ∀ {x y : ℝ} {c : ℚ}, x ≤ (c : ℝ) → (c : ℝ) = y → x ≤ y := fun h e => e ▸ h
    interval_cases k
    · exact ⟨e1, pick b1 (by norm_num [stB]), by norm_num [stB]⟩
    · exact ⟨e2, pick b2 (by norm_num [stB]), by norm_num [stB]⟩
    · exact ⟨e3, pick b3 (by norm_num [stB]), by norm_num [stB]⟩
    · exact ⟨e4, pick b4 (by norm_num [stB]), by norm_num [stB]⟩
    · exact ⟨e5, pick b5 (by norm_num [stB]), by norm_num [stB]⟩
    · exact ⟨e6, pick b6 (by norm_num [stB]), by norm_num [stB]⟩
    · exact ⟨e7, pick b7 (by norm_num [stB]), by norm_num [stB]⟩
    · exact ⟨e8, pick b8 (by norm_num [stB]), by norm_num [stB]⟩
    · exact ⟨e9, pick b9 (by norm_num [stB]), by norm_num [stB]⟩
    · exact ⟨e10, pick b10 (by norm_num [stB]), by norm_num [stB]⟩
    · exact ⟨e11, pick b11 (by norm_num [stB]), by norm_num [stB]⟩
    · exact ⟨e12, pick b12 (by norm_num [stB]), by norm_num [stB]⟩
    · exact ⟨e13, pick b13 (by norm_num [stB]), by norm_num [stB]⟩
    · exact ⟨e14, pick b14 (by norm_num [stB]), by norm_num [stB]⟩
    · exact ⟨e15, pick b15 (by norm_num [stB]), by norm_num [stB]⟩
  obtain ⟨h1, h2, h3⟩ := this k hk
  have ek : fw (fc.getD (11 + k) 0) = fcw (10 + (k + 1)) := by
    rw [show 10 + (k + 1) = 11 + k by omega]; rfl
  rw [ek]
  exact key _ _ _ h1 h2 h3

/-! ## `1/y` -/

/-- `1/y` as a double-double. -/
theorem st_inv (nf : Bool) {y : Binary64} (fy : Fin64 y) (hy : 17 / 2 ≤ val y)
    (hy2 : val y < 2 ^ 52) :
    let one : Binary64 := fw 0x3ff0000000000000
    let r := one / y
    let rr := if nf then (one - r * y) - pdTP nf r y (r * y) else pdMA nf (-r) y one
    let rl := rr * r
    Fin64 r ∧ Fin64 rl ∧ |val r - 1 / val y| ≤ 1 / val y / 2 ^ 53 + 1 / 2 ^ 1000 ∧
      0 ≤ val r ∧ val r ≤ 1 / val y * (1 + 1 / 2 ^ 50) ∧
      |val r + val rl - 1 / val y| ≤ 1 / 2 ^ 100 ∧ |val rl| ≤ 1 / 2 ^ 52 := by
  intro one r rr rl
  have h1 : ExecFloat.Binary.toRat? one = some 1 := by
    change ExecFloat.Binary.toRat? (fw 0x3ff0000000000000) = some 1
    decide +kernel
  obtain ⟨f1, v1'⟩ := of_toRat h1
  have v1 : val one = 1 := by rw [v1', Rat.cast_one]
  set Y := val y with hY
  have Y0 : 0 < Y := by linarith only [hy]
  set x := 1 / Y with hxd
  have x0 : 0 < x := by positivity
  have x1 : x ≤ 2 / 17 := by
    rw [hxd, div_le_iff₀ Y0]; linarith only [hy]
  have xl : 1 / 2 ^ 52 ≤ x := one_div_le_one_div_of_le Y0 hy2.le
  have xY : x * Y = 1 := by rw [hxd]; field_simp
  have big1 : ∀ z : ℝ, z ≤ 2 ^ 60 → z ≤ 2 ^ 1000 :=
    fun z h => h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have big : ∀ z : ℝ, z ≤ 2 ^ 60 → z ≤ 2 ^ 900 :=
    fun z h => h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have fr : Fin64 r := div_fin f1 fy (by rw [← hY]; exact Y0.ne') (by
    rw [v1, ← hY, ← hxd, abs_of_pos x0]
    exact x1.trans (le_trans (by norm_num) (one_le_zpow₀ one_le_two (by norm_num))))
  have vr : val r = Model.roundAt fmt x := by
    have := div_val fy fr
    rwa [v1, ← hY, ← hxd] at this
  have er := rerr x
  rw [← vr, abs_of_pos x0] at er
  have er' : |val r - x| ≤ x / 2 ^ 53 + 1 / 2 ^ 1000 := er.trans (le_of_eq (by ring))
  have eta : (1 : ℝ) / 2 ^ 1000 ≤ x / 2 ^ 53 := by
    have n : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 52 / 2 ^ 53 := by norm_num
    exact n.trans (div_le_div_of_nonneg_right xl (by positivity))
  have rl1 : x * (1 - 1 / 2 ^ 51) ≤ val r := by
    have := (abs_le.1 er').1
    have e : x * (1 - 1 / 2 ^ 51) = x - x * (1 / 2 ^ 53) - x * (1 / 2 ^ 53) -
        x * (1 / 2 ^ 52) + x * (0 : ℝ) := by ring
    have e2 : x / 2 ^ 53 = x * (1 / 2 ^ 53) := by ring
    have p : 0 ≤ x * (1 / 2 ^ 52) := by positivity
    linarith only [this, eta, e, e2, p]
  have rl2 : val r ≤ x * (1 + 1 / 2 ^ 51) := by
    have := (abs_le.1 er').2
    have e : x * (1 + 1 / 2 ^ 51) = x + x / 2 ^ 53 + x / 2 ^ 53 + x * (1 / 2 ^ 52) := by ring
    have p : 0 ≤ x * (1 / 2 ^ 52) := by positivity
    linarith only [this, eta, e, p]
  have r0 : 0 ≤ val r := le_trans (mul_nonneg x0.le (by norm_num)) rl1
  have r8 : val r ≤ 1 / 8 := by
    have := mul_le_mul_of_nonneg_right x1 (show (0 : ℝ) ≤ 1 + 1 / 2 ^ 51 by positivity)
    exact rl2.trans (this.trans (by norm_num))
  have ra : |val r| ≤ 1 / 8 := by rwa [abs_of_nonneg r0]
  -- `δ = 1 - r·y`
  set δ := 1 - val r * Y with hδ
  have δb : |δ| ≤ 1 / 2 ^ 51 := by
    have a := mul_le_mul_of_nonneg_right rl1 Y0.le
    have b := mul_le_mul_of_nonneg_right rl2 Y0.le
    rw [show x * (1 - 1 / 2 ^ 51) * Y = x * Y * (1 - 1 / 2 ^ 51) by ring, xY] at a
    rw [show x * (1 + 1 / 2 ^ 51) * Y = x * Y * (1 + 1 / 2 ^ 51) by ring, xY] at b
    rw [abs_le, hδ]
    constructor <;> linarith only [a, b]
  have frr : Fin64 rr ∧ |val rr - δ| ≤ 1 / 2 ^ 100 := by
    have yb : |val y| ≤ 2 ^ 52 := by rw [← hY, abs_of_pos Y0]; exact hy2.le
    have rY : |val r * val y| ≤ 2 := by
      rw [← hY]
      have e : val r * Y = 1 - δ := by rw [hδ]; ring
      rw [e]
      have := abs_sub 1 δ
      rw [abs_one] at this
      have n : (1 : ℝ) / 2 ^ 51 ≤ 1 := by norm_num
      linarith only [this, δb, n]
    cases nf
    · have fm : Fin64 (-r) := neg_fin fr
      have vm : val (-r) = -val r := val_neg fr
      have s : val (-r) * val y + val one = δ := by rw [vm, v1, hδ, hY]; ring
      obtain ⟨f, -⟩ := op_ma false fm fy f1
        (by rw [vm, neg_mul, abs_neg]; exact big _ (rY.trans (by norm_num)))
        (by rw [v1, abs_one]; exact one_le_pow₀ (by norm_num))
      have f' : Fin64 (ExecFloat.Binary.fma (-r) y one) := f
      change Fin64 (ExecFloat.Binary.fma (-r) y one) ∧
        |val (ExecFloat.Binary.fma (-r) y one) - δ| ≤ _
      refine ⟨f', ?_⟩
      rw [fma_val f', s]
      refine (rerr δ).trans ?_
      refine (add_le_add (mul_le_mul_of_nonneg_left δb (by norm_num)) le_rfl).trans (by norm_num)
    · obtain ⟨fp, vp, ep⟩ := op_mul fr fy (rY.trans (big1 _ (by norm_num)))
      obtain ⟨-, fe, he⟩ := op_tp true fr fy (ra.trans (by norm_num))
        (yb.trans (by norm_num))
      set p := val (r * y) with hpd
      have pe : |p - val r * val y| ≤ 1 / 2 ^ 51 := by
        refine ep.trans ?_
        refine (add_le_add (mul_le_mul_of_nonneg_left rY (by norm_num)) le_rfl).trans (by norm_num)
      have p1 : |p - 1| ≤ 1 / 2 ^ 50 := by
        have a := abs_sub_le p (val r * val y) 1
        have b : |val r * val y - 1| ≤ 1 / 2 ^ 51 := by
          rw [abs_sub_comm, ← hY, ← hδ]; exact δb
        have n : (1 : ℝ) / 2 ^ 51 + 1 / 2 ^ 51 ≤ 1 / 2 ^ 50 := by norm_num
        linarith only [a, b, pe, n]
      have p2 := abs_le.1 p1
      have c : (1 : ℝ) / 2 ^ 50 ≤ 1 / 4 := by norm_num
      have st : Model.roundAt fmt (val one - p) = val one - p :=
        sterbenz (onGrid_val f1) (onGrid_val fp) (by rw [v1]; linarith only [p2.1, c])
          (by rw [v1]; linarith only [p2.2, c])
      rw [v1] at st
      have d1 : |1 - p| ≤ 1 / 2 ^ 50 := by rw [abs_sub_comm]; exact p1
      obtain ⟨fd, vd, -⟩ := op_sub f1 fp
        (by rw [v1, ← hpd]; exact d1.trans (le_trans (by norm_num) (one_le_pow₀ (by norm_num))))
      rw [v1, ← hpd, st] at vd
      set e := val (pdTP true r y (r * y)) with hed
      have eb : |e| ≤ 1 / 2 ^ 50 := by
        have a := abs_le_of_sub he
        rw [abs_sub_comm (val r * val y)] at a
        have n : (1 : ℝ) / 2 ^ 290 + 1 / 2 ^ 51 ≤ 1 / 2 ^ 50 := by norm_num
        linarith only [a, pe, n]
      have de : |(1 - p) - e| ≤ 1 / 2 ^ 49 :=
        (abs_sub _ _).trans ((add_le_add d1 eb).trans (by norm_num))
      have δ2 : |(1 - p) - e - δ| ≤ 1 / 2 ^ 290 := by
        have e' : (1 - p) - e - δ = -(e - (val r * val y - p)) := by rw [hδ, hY]; ring
        rw [e', abs_neg]; exact he
      obtain ⟨f, -, ef⟩ := op_sub fd fe (by
        rw [vd, ← hed]; exact de.trans (le_trans (by norm_num) (one_le_pow₀ (by norm_num))))
      rw [vd, ← hed] at ef
      change Fin64 ((one - r * y) - pdTP true r y (r * y)) ∧
        |val ((one - r * y) - pdTP true r y (r * y)) - δ| ≤ _
      refine ⟨f, ?_⟩
      have δe : |(1 - p) - e| ≤ 1 / 2 ^ 50 := by
        have a := abs_le_of_sub δ2
        have n : (1 : ℝ) / 2 ^ 290 + 1 / 2 ^ 51 ≤ 1 / 2 ^ 50 := by norm_num
        linarith only [a, δb, n]
      have ef' : |val ((one - r * y) - pdTP true r y (r * y)) - ((1 - p) - e)| ≤ 1 / 2 ^ 101 := by
        refine ef.trans ((add_le_add (mul_le_mul_of_nonneg_left δe (by norm_num)) le_rfl).trans ?_)
        norm_num
      have a := abs_sub_le (val ((one - r * y) - pdTP true r y (r * y))) ((1 - p) - e) δ
      have n : (1 : ℝ) / 2 ^ 101 + 1 / 2 ^ 290 ≤ 1 / 2 ^ 100 := by norm_num
      linarith only [a, ef', δ2, n]
  obtain ⟨frr, err⟩ := frr
  have rrb : |val rr| ≤ 1 / 2 ^ 50 := by
    have a := abs_le_of_sub err
    have n : (1 : ℝ) / 2 ^ 100 + 1 / 2 ^ 51 ≤ 1 / 2 ^ 50 := by norm_num
    linarith only [a, δb, n]
  have prb : |val rr * val r| ≤ 1 / 2 ^ 53 * (1 / 1) := by
    rw [abs_mul]
    exact (mul_le_mul rrb ra (abs_nonneg _) (by positivity)).trans (by norm_num)
  obtain ⟨frl, -, el⟩ := op_mul frr fr (prb.trans (big1 _ (by norm_num)))
  change Fin64 rl at frl
  change |val rl - val rr * val r| ≤ _ at el
  have el' : |val rl - val rr * val r| ≤ 1 / 2 ^ 105 := by
    refine el.trans ((add_le_add (mul_le_mul_of_nonneg_left prb (by norm_num)) le_rfl).trans ?_)
    norm_num
  have rlb : |val rl| ≤ 1 / 2 ^ 52 := by
    have a := abs_le_of_sub el'
    have b : |val rr * val r| ≤ 1 / 2 ^ 50 * (1 / 8) := by
      rw [abs_mul]; exact mul_le_mul rrb ra (abs_nonneg _) (by positivity)
    have n : (1 : ℝ) / 2 ^ 105 + 1 / 2 ^ 50 * (1 / 8) ≤ 1 / 2 ^ 52 := by norm_num
    linarith only [a, b, n]
  refine ⟨fr, frl, er', r0, rl2.trans (mul_le_mul_of_nonneg_left (by norm_num) x0.le), ?_, rlb⟩
  have e : val r + val rl - x = (val rl - val rr * val r) + (val rr - δ) * val r -
      x * δ ^ 2 := by
    have q : val r = x * (1 - δ) := by
      rw [hδ, show x * (1 - (1 - val r * Y)) = val r * (x * Y) by ring, xY, mul_one]
    linear_combination (1 + δ) * q
  have a : |(val rr - δ) * val r| ≤ 1 / 2 ^ 100 * (1 / 8) := by
    rw [abs_mul]; exact mul_le_mul err ra (abs_nonneg _) (by positivity)
  have b : |x * δ ^ 2| ≤ 2 / 17 * (1 / 2 ^ 51) ^ 2 := by
    rw [abs_mul, abs_pow, abs_of_pos x0]
    exact mul_le_mul x1 (pow_le_pow_left₀ (abs_nonneg _) δb 2) (by positivity) (by norm_num)
  have n : (1 : ℝ) / 2 ^ 105 + 1 / 2 ^ 100 * (1 / 8) + 2 / 17 * (1 / 2 ^ 51) ^ 2 ≤
      1 / 2 ^ 100 := by norm_num
  rw [e]
  refine le_trans ?_ n
  exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add el' a)) b)

end Mathri.Lgamma
