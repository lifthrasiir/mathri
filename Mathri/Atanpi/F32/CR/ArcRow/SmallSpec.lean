/-
`Mathri.Atanpi.smallRest` with the kernels of `Mathri.Atanpi.F32.CR.ArcRow.Small` keeps the promises of
`mathri_asinpif_cr` and `mathri_acospif_cr` in every rounding mode when the slow path does, from the cell axioms
and the evaluation of the inputs that these list (`asinpiRest_spec`, `acospiRest_spec`).

For `|x| < 2^-25`, where the axiom of `acospi` says nothing, `acospi x` lies strictly inside the cell of the
25-bit grid next to `1/2`, and so does the result, or it is `1/2` in a mode that rounds `acospi x` to `1/2`
(`acospi_tiny`): `1/2 - x·G` is rounded once.
-/
module

public import Mathri.Atanpi.F32.CR.ArcRow.Small
public import Mathri.Atanpi.F32.CR.AsinSpec
public import Mathri.Atanpi.F32.CR.AcosSpec
import Mathri.Atan.F32.CR.CellPoly.ArcTiny
import Mathri.Atanpi.F64.MulReal
import Mathri.F32.Bits
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.Sign
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.ModeRound
import Mathri.Real.ArcsinTaylor
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.F64 Mathri.CellPoly Mathri.Atan Mathri.Atan.ArcRow FloatLib.Floats _root_.Real
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (wordOf)

set_option exponentiation.threshold 2000

private theorem c6 : (0x3c800000#32).toNat = 0x3c800000 := rfl

private theorem rest_big (m : Mode) (K : Binary32 → Binary64) (slow : Binary32 → Binary32) {x : Binary32}
    (h : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3c800000) : smallRest m K slow x = slow x := by
  unfold smallRest; rw [F32.ax_toNat, c6, ite_eq_right h]

private theorem rest_small (m : Mode) (K : Binary32 → Binary64) (slow : Binary32 → Binary32) {x : Binary32}
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3c800000) : smallRest m K slow x = rndM m (K x) := by
  unfold smallRest; rw [F32.ax_toNat, c6, ite_eq_left h]

/-- **`asinpi`** below the rows keeps the promise in the mode `m`. -/
theorem asinpiRest_spec (m : Mode) {slow : Binary32 → Binary32} (hs : AsinpiSpec32RM m slow)
    (hN : nearOddS m (asinpiSmall m) 0 Mathri.TMD.asinpifCellNear = true) :
    AsinpiSpec32RM m (smallRest m (asinpiSmall m) slow) := by
  refine ⟨fun x hx h1 h0 => ?_, fun x hx => ?_, fun x hx h0 => ?_, ?_, ?_⟩
  · by_cases h : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3c800000
    swap
    · rw [rest_big _ _ _ h]; exact hs.1 x hx h1 h0
    rw [rest_small _ _ _ h]
    obtain ⟨-, hlt⟩ := small_abs h
    obtain ⟨-, i0, i1⟩ := ip_close
    have hA := le_abs_arcsin hlt.le
    have hl : 1 / 2 ^ 149 ≤ |F32.val x| := by
      have := F32.min_le_abs_val hx h0
      rwa [zpow_neg, ← one_div, show (149 : ℤ) = ((149 : ℕ) : ℤ) from rfl, zpow_natCast] at this
    obtain ⟨fy, hy⟩ := asinpiSmall_acc m hx hlt.le
    have e : asinpiR (F32.val x) = 1 / π * arcsin (F32.val x) := by unfold asinpiR; ring
    have hF : 318 / 1000 * |F32.val x| ≤ |asinpiR (F32.val x)| := by
      rw [e, abs_mul, abs_of_nonneg (by linarith only [i0] : 0 ≤ 1 / π)]
      exact mul_le_mul i0 hA (abs_nonneg _) (by linarith only [i0])
    have hw0 : 1 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
      by_contra hc; exact h0 ((F32.val_word_sign x hx).2.2.2 (by omega))
    have hax := asp_ax Mathri.TMD.asinpif_cell hx hw0 (by omega)
    rw [← asinpiR_abs] at hax
    refine odd_small (M := 48) (by norm_num) (abs_pos.1 (by linarith only [hF, hl]))
      ((asinpiR_le_half _).trans (by norm_num)) fy ?_ hN (Nat.zero_le _) h (asp_sign hx h0) hax
    rw [e]; rw [e] at hF
    refine hy.trans ?_
    linarith only [hF, hl]
  · rw [rest_big _ _ _ fun h => hx ⟨(small_abs h).1, by linarith only [(small_abs h).2]⟩]; exact hs.2.1 x hx
  · have hw := F32.word_zero hx h0
    have hb := F32.bits32_lt x
    rw [rest_small _ _ _ (by omega)]
    have hx' := (ExecFloat.Binary.ofNatBits_toNatBits x).symm
    rcases (by omega : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 2 ^ 31)
      with e | e <;> rw [e] at hx' <;> rw [hx'] <;> cases m <;> decide +kernel
  · rw [rest_big _ _ _ (by decide)]; exact hs.2.2.2.1
  · rw [rest_big _ _ _ (by decide)]; exact hs.2.2.2.2

/-! ## `acospi` -/

private theorem half_grid : F64.OnGrid (1 / 2 : ℝ) := ⟨1, -1, by norm_num, by norm_num, by norm_num⟩

private theorem g_lo : F32.g25 (126 * 2 ^ 24 - 1) = 1 / 2 - 1 / 2 ^ 26 ∧
    F32.g25 (126 * 2 ^ 24 - 1 + 1) = 1 / 2 := by unfold F32.g25; norm_num

private theorem g_hi : F32.g25 (126 * 2 ^ 24) = 1 / 2 ∧
    F32.g25 (126 * 2 ^ 24 + 1) = 1 / 2 + 1 / 2 ^ 25 := by unfold F32.g25; norm_num

section
open FloatLib.Floats.Formats.Flocq FloatLib.Numerics

private theorem rd_le (z : ℝ) : Model.roundAt F64.fmt z .down ≤ z :=
  (round_floor_point (β := binaryRadix) (fexp := Model.fexpOf F64.fmt) z).2.1

private theorem le_ru (z : ℝ) : z ≤ Model.roundAt F64.fmt z .up :=
  (round_ceil_point (β := binaryRadix) (fexp := Model.fexpOf F64.fmt) z).2.1

private theorem rz_le {z : ℝ} (hz : 0 ≤ z) : Model.roundAt F64.fmt z .towardZero ≤ z :=
  ((round_trunc_point (β := binaryRadix) (fexp := Model.fexpOf F64.fmt) z).1 hz).2.1

private theorem le_ra {z : ℝ} (hz : 0 ≤ z) : z ≤ Model.roundAt F64.fmt z .away := by
  rw [Model.roundAt_away, round_congr (rnd' := ceilRound) (awayRound_eq_ceil (scaledMantissa_nonneg hz))]
  exact (round_ceil_point (β := binaryRadix) (fexp := Model.fexpOf F64.fmt) z).2.1

end

/-- `1/2` rounds as a real `v` whose rounding is `1/2`. -/
theorem half_isRound (m : Mode) {y : Binary64} (fy : Fin64 y) (hy : val y = 1 / 2) {v : ℝ} (hv : 0 < v)
    (h : Model.roundAt F32.fmt v m = 1 / 2) : F32.IsRound m v (rndM m y) := by
  have hM : (1 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
  have h2 : Model.roundAt F32.fmt (1 / 2 : ℝ) m = 1 / 2 :=
    Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 ⟨1, -1, by norm_num, by norm_num,
      by norm_num⟩) _
  exact rndM_isRound m fy (by rw [hy]; norm_num) (by rw [hy]; linarith only [hM]) hv (by rw [hy, h2, h])

/-- **`0 < |x| < 2^-25`**: one rounding of `1/2 - x·G`, `G` between `1/4` and `1/3`, rounds as `acospi x`. -/
theorem acospi_tiny (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hw0 : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0)
    (hw1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x33000000) {y : Binary64} (fy : Fin64 y) {G : ℝ}
    (vy : val y = Model.roundAt F64.fmt (1 / 2 - F32.val x * G) m) (g1 : |G| ≤ 1 / 3) (g0 : 1 / 4 ≤ G) :
    F32.IsRound m (acospiR (F32.val x)) (rndM m y) := by
  obtain ⟨t1, t2⟩ := aqp_tiny_cell hx hw0 hw1
  have hsg := F32.val_word_sign x hx
  have hx0 := hsg.2.2.1 hw0
  have c := F32.word_cmp32 hx (c := 0x33000000) (by norm_num)
  have cv : F32.wordAbs32 0x33000000 = 1 / 2 ^ 25 := by unfold F32.wordAbs32; norm_num
  rw [cv] at c
  have ha1 := c.1 hw1
  have hG1 : G ≤ 1 / 3 := (le_abs_self G).trans g1
  have hM : (1 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
  have r2 : Model.roundAt F64.fmt (1 / 2 : ℝ) m = 1 / 2 := roundAtM_of_onGrid m half_grid
  by_cases hp : ExecFloat.Binary.toNatBits x < 2 ^ 31
  · have hv : 0 < F32.val x := lt_of_le_of_ne (hsg.1 hp) (Ne.symm hx0)
    obtain ⟨b1, b2⟩ := t1 hp
    rw [abs_of_pos hv] at ha1
    have hpG : 0 < F32.val x * G := mul_pos hv (by linarith only [g0])
    have hqG : F32.val x * G ≤ 1 / 2 ^ 25 * (1 / 3) := mul_le_mul ha1.le hG1 (by linarith only [g0]) (by norm_num)
    have gl : F64.OnGrid (1 / 2 - 3 / 2 ^ 28 : ℝ) :=
      ⟨2 ^ 27 - 3, -28, by norm_num, by norm_num, by norm_num⟩
    have lo := Model.roundAt_mono F64.fmt (show (1 / 2 - 3 / 2 ^ 28 : ℝ) ≤ 1 / 2 - F32.val x * G by
      linarith only [hqG]) m
    have hi := Model.roundAt_mono F64.fmt (show 1 / 2 - F32.val x * G ≤ (1 / 2 : ℝ) by linarith only [hpG]) m
    rw [roundAtM_of_onGrid m gl, ← vy] at lo
    rw [r2, ← vy] at hi
    have hv0 : 0 < acospiR (F32.val x) := by rw [g_lo.1] at b1; exact lt_trans (by norm_num) b1
    rcases hi.lt_or_eq with h | h
    · exact isRound_of_cell m fy (by linarith only [hi, hM]) (n := 126 * 2 ^ 24 - 1)
        (by rw [g_lo.1]; linarith only [lo]) (by rw [g_lo.2]; exact h) b1 b2
    · refine half_isRound m fy h hv0 ?_
      rw [F32.roundAt_cell m _ b1 b2]
      have hd : m ≠ .down ∧ m ≠ .towardZero := by
        constructor <;> rintro rfl
        · have := rd_le (1 / 2 - F32.val x * G)
          rw [← vy, h] at this; linarith only [this, hpG]
        · have := rz_le (z := 1 / 2 - F32.val x * G) (by linarith only [hqG])
          rw [← vy, h] at this; linarith only [this, hpG]
      have e : F32.cellSel m (126 * 2 ^ 24 - 1) = 126 * 2 ^ 24 - 1 + 1 := by
        cases m <;> first | rfl | exact absurd rfl hd.1 | exact absurd rfl hd.2
      rw [e]; exact g_lo.2
  · have hv : F32.val x < 0 := lt_of_le_of_ne (hsg.2.1 (by omega)) hx0
    obtain ⟨b1, b2⟩ := t2 hp
    rw [abs_of_neg hv] at ha1
    have hpG : 0 < -F32.val x * G := mul_pos (by linarith only [hv]) (by linarith only [g0])
    have hqG : -F32.val x * G ≤ 1 / 2 ^ 25 * (1 / 3) :=
      mul_le_mul ha1.le hG1 (by linarith only [g0]) (by norm_num)
    have gl : F64.OnGrid (1 / 2 + 1 / 2 ^ 26 : ℝ) :=
      ⟨2 ^ 25 + 1, -26, by norm_num, by norm_num, by norm_num⟩
    have hi := Model.roundAt_mono F64.fmt (show 1 / 2 - F32.val x * G ≤ (1 / 2 + 1 / 2 ^ 26 : ℝ) by
      linarith only [hqG]) m
    have lo := Model.roundAt_mono F64.fmt (show (1 / 2 : ℝ) ≤ 1 / 2 - F32.val x * G by linarith only [hpG]) m
    rw [roundAtM_of_onGrid m gl, ← vy] at hi
    rw [r2, ← vy] at lo
    have hv0 : 0 < acospiR (F32.val x) := by rw [g_hi.1] at b1; exact lt_trans (by norm_num) b1
    rcases lo.lt_or_eq with h | h
    · exact isRound_of_cell m fy (by linarith only [hi, hM]) (n := 126 * 2 ^ 24)
        (by rw [g_hi.1]; exact h) (by rw [g_hi.2]; linarith only [hi]) b1 b2
    · refine half_isRound m fy h.symm hv0 ?_
      rw [F32.roundAt_cell m _ b1 b2]
      have hd : m ≠ .up ∧ m ≠ .away := by
        constructor <;> rintro rfl
        · have := le_ru (1 / 2 - F32.val x * G)
          rw [← vy, ← h] at this; linarith only [this, hpG]
        · have := le_ra (z := 1 / 2 - F32.val x * G) (by linarith only [hpG])
          rw [← vy, ← h] at this; linarith only [this, hpG]
      have e : F32.cellSel m (126 * 2 ^ 24) = 126 * 2 ^ 24 := by
        cases m <;> first | rfl | exact absurd rfl hd.1 | exact absurd rfl hd.2
      rw [e]; exact g_hi.1

/-- **`acospi`** below the rows keeps the promise in the mode `m`. -/
theorem acospiRest_spec (m : Mode) {slow : Binary32 → Binary32} (hs : AcospiSpec32RM m slow)
    (hN : nearPosS m (acospiSmall m) Mathri.TMD.acospifCellNear = true) :
    AcospiSpec32RM m (smallRest m (acospiSmall m) slow) := by
  refine ⟨fun x hx h1 => ?_, fun x hx => ?_⟩
  · by_cases h : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3c800000
    swap
    · rw [rest_big _ _ _ h]; exact hs.1 x hx h1
    rw [rest_small _ _ _ h]
    by_cases h0 : F32.val x = 0
    · obtain ⟨fy, G, vy, -⟩ := acospiSmall_acc m hx (by rw [h0, abs_zero]; norm_num)
      rw [h0, zero_mul, sub_zero, roundAtM_of_onGrid m half_grid] at vy
      have e : acospiR (F32.val x) = 1 / 2 := by unfold acospiR; rw [h0, arccos_zero]; field_simp
      rw [e]
      exact half_isRound m fy vy (by norm_num) (Model.roundAt_of_genericFormat F32.fmt
        ((F32.onGrid_iff _).2 ⟨1, -1, by norm_num, by norm_num, by norm_num⟩) _)
    have hw0 : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0 := fun e =>
      h0 ((F32.val_word_sign x hx).2.2.2 e)
    by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x33000000
    · obtain ⟨fy, G, vy, -, g1, g0⟩ := acospiSmall_acc m hx (small_abs h).2.le
      exact acospi_tiny m hx hw0 ht fy vy g1 g0
    obtain ⟨-, hlt⟩ := small_abs h
    obtain ⟨fy, G, vy, hG, -⟩ := acospiSmall_acc m hx hlt.le
    have hax := aqp_ax Mathri.TMD.acospif_cell hx (by omega) (by omega)
    have e : acospiR (F32.val x) = 1 / 2 - 1 / π * arcsin (F32.val x) := by
      unfold acospiR; rw [arccos_eq_pi_div_two_sub_arcsin]; field_simp
    have hB : |1 / π * arcsin (F32.val x)| ≤ 1 / 150 := by
      obtain ⟨-, i0, i1⟩ := ip_close
      have t := abs_le_of_sub (Mathri.Real.arcsin_taylor7 hlt.le)
      have ha0 := abs_nonneg (F32.val x)
      have hP : |Mathri.Real.arcsinP7 (F32.val x)| ≤ 1 / 60 := by
        have e : Mathri.Real.arcsinP7 (F32.val x) = F32.val x + F32.val x ^ 3 / 6 +
          3 * F32.val x ^ 5 / 40 + 5 * F32.val x ^ 7 / 112 := rfl
        have q3 := pow_le_pow_left₀ ha0 hlt.le 3
        have q5 := pow_le_pow_left₀ ha0 hlt.le 5
        have q7 := pow_le_pow_left₀ ha0 hlt.le 7
        have k := abs_add4 (F32.val x) (F32.val x ^ 3 / 6) (3 * F32.val x ^ 5 / 40) (5 * F32.val x ^ 7 / 112)
        rw [abs_div, abs_div, abs_div, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow,
          abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_of_pos (by norm_num : (0 : ℝ) < 40),
          abs_of_pos (by norm_num : (0 : ℝ) < 112), abs_of_pos (by norm_num : (0 : ℝ) < 3),
          abs_of_pos (by norm_num : (0 : ℝ) < 5)] at k
        rw [e]; norm_num at q3 q5 q7; linarith only [k, q3, q5, q7, hlt]
      have q9 := pow_le_pow_left₀ ha0 hlt.le 9
      have hA : |arcsin (F32.val x)| ≤ 1 / 50 := by norm_num at q9; linarith only [t, hP, q9]
      exact (pm (show |1 / π| ≤ 319 / 1000 by rw [abs_of_nonneg (by linarith only [i0])]; exact i1) hA).trans
        (by norm_num)
    rw [e] at hax ⊢
    have hxG := abs_le_of_sub hG
    have er := roundAtM_err m (1 / 2 - F32.val x * G)
    rw [← vy] at er
    replace er := wk er
    generalize 1 / π * arcsin (F32.val x) = B at *
    generalize F32.val x * G = V at *
    obtain ⟨B1, B2⟩ := abs_le.1 hB
    have hF0 : 0 < 1 / 2 - B := by linarith only [B2]
    have ha := abs_of_pos hF0
    have hV : |1 / 2 - V| ≤ 51 / 100 := by
      have := abs_sub (1 / 2) V
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
      linarith only [this, hxG, hB]
    refine pos_small (M := 48) (by norm_num) hF0.ne' (by rw [ha]; linarith only [B1]) fy ?_ hF0 hN h hax
    rw [ha, show val (acospiSmall m x) - (1 / 2 - B) = (val (acospiSmall m x) - (1 / 2 - V)) + -(V - B) by ring]
    have t := abs_add_le (val (acospiSmall m x) - (1 / 2 - V)) (-(V - B))
    rw [abs_neg] at t
    linarith only [t, er, hG, hV, B2]
  · rw [rest_big _ _ _ fun h => hx ⟨(small_abs h).1, by linarith only [(small_abs h).2]⟩]; exact hs.2 x hx

end Mathri.Atanpi
