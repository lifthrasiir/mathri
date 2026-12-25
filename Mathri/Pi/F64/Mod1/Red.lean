/-
The one-step reduction of the table-free binary64 `sinpi`, `cospi` and `tanpi`: `x` minus its
nearest multiple of a step `2^e` (1, or 1/2 for `tanpi`), read off the sum with `1.5·2^(52+e)`:

    kf = y + C;  k = kf - C;  t = x - k          C = 1.5·2^(52+e)

`k = K·2^e`, `|y - k| ≤ 2^e/2`, and the low bits of `kf`'s word are those of `K` (`shift_spec`). For
`y = x` with `|x| ≥ 2^-60` the difference is exact (`red_exact`). `cospi` takes `1/2 - |t|`, exact
but for `|t| < 1/4`, where it is within `2^-55` (`half_sub`).
The signs: `flipD y s` flips the sign of `y` by the sign word `s` (`flipD_spec`).
-/
module

public import Mathri.F64.Ops
import Mathri.F64.EFT
import Mathri.F64.Bits
import Mathri.F64.Near
import Mathri.F64.Err
import Mathri.F64.EndsZ
import Mathri.F64.Abs
import Mathri.F64.FastSum
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Pi.Mod1D

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `η`, next to what the kernels take. -/
theorem η_tiny : η ≤ 1 / 2 ^ 300 := by
  rw [show (1 : ℝ) / 2 ^ 300 = 2 ^ (-300 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-! ## The shift -/

/-- The shifting constant of step 1 (`half = false`) or 1/2: `1.5·2^52`, `1.5·2^51`. -/
def wShift (half : Bool) : Nat := if half then 0x4328000000000000 else 0x4338000000000000

/-- The exponent of the step. -/
def stepE (half : Bool) : ℤ := if half then -1 else 0

theorem wShift_val (half : Bool) : Fin64 (f64w (wShift half)) ∧
    val (f64w (wShift half)) = 3 * 2 ^ 51 * (2 : ℝ) ^ stepE half := by
  cases half
  · have h : Fin64 (f64w 0x4338000000000000) ∧ val (f64w 0x4338000000000000) = ((3 * 2 ^ 51 : ℚ) : ℝ) :=
      of_decodes (by decide +kernel)
    refine ⟨h.1, h.2.trans ?_⟩
    simp only [stepE, Bool.false_eq_true, ↓reduceIte]; norm_num
  · have h : Fin64 (f64w 0x4328000000000000) ∧ val (f64w 0x4328000000000000) = ((3 * 2 ^ 50 : ℚ) : ℝ) :=
      of_decodes (by decide +kernel)
    refine ⟨h.1, h.2.trans ?_⟩
    simp only [stepE, ↓reduceIte]; norm_num

theorem step_cases (half : Bool) : (2 : ℝ) ^ stepE half = 1 ∨ (2 : ℝ) ^ stepE half = 1 / 2 := by
  cases half <;> simp [stepE]

theorem step_int (half : Bool) : ∃ m : ℤ, (1 : ℝ) = m * 2 ^ stepE half := by
  cases half
  · exact ⟨1, by simp [stepE]⟩
  · exact ⟨2, by simp [stepE]⟩

/-- **The shift**: `K`, the multiple of the step nearest to `y`, from the sum with the constant. -/
theorem shift_spec (half : Bool) {y : Binary64} (fy : Fin64 y) (hy : |val y| ≤ 2 ^ 44) :
    ∃ K : ℤ, |K| ≤ 2 ^ 46 ∧
      (ExecFloat.Binary.toNatBits (y + f64w (wShift half)) : ℤ) % 4 = K % 4 ∧
      Fin64 (y + f64w (wShift half) - f64w (wShift half)) ∧
      val (y + f64w (wShift half) - f64w (wShift half)) = K * 2 ^ stepE half ∧
      |val y - K * 2 ^ stepE half| ≤ 2 ^ stepE half / 2 := by
  obtain ⟨fC, vC⟩ := wShift_val half
  set C := f64w (wShift half)
  set g : ℝ := 2 ^ stepE half with hg
  have hgc := step_cases half
  rw [← hg] at hgc
  have hg0 : 0 < g := by rcases hgc with h | h <;> rw [h] <;> norm_num
  have hY := abs_le.1 hy
  have hE : -1 ≤ stepE half ∧ stepE half ≤ 0 := by cases half <;> simp [stepE]
  -- the integer nearest to `y/g`, and the grid point `n·g`
  set k0 : ℤ := round (val y / g) with hk0
  have hk1 : |val y / g - k0| ≤ 1 / 2 := abs_sub_round _
  have hyg : |val y / g| ≤ 2 ^ 45 := by
    rw [abs_div, abs_of_pos hg0, div_le_iff₀ hg0]
    rcases hgc with h | h <;> rw [h] <;> linarith only [hy]
  have hk2 : |(k0 : ℝ)| < 2 ^ 46 := by
    have := abs_sub_abs_le_abs_sub (k0 : ℝ) (val y / g)
    rw [abs_sub_comm] at this; linarith only [this, hk1, hyg]
  have hk3 : |k0| < 2 ^ 46 := by rw [← Int.cast_abs] at hk2; exact_mod_cast hk2
  have gk : OnGrid (((3 * 2 ^ 51 + k0 : ℤ) : ℝ) * g) :=
    onGrid_of_int _ _ (by rw [abs_lt] at hk3 ⊢; omega) (by omega)
  have hz : |val y + val C| ≤ 2 ^ (1023 : ℤ) := by
    have : |val y + val C| ≤ 2 ^ 60 := by
      rw [vC, abs_le]
      rcases hgc with h | h <;> rw [h] <;> constructor <;> linarith only [hY.1, hY.2]
    exact this.trans (by norm_num)
  have fkf : Fin64 (y + C) := add_fin fy fC hz
  have hnear : |val (y + C) - (val y + val C)| ≤ g / 2 := by
    rw [add_val fkf]
    refine (round_nearest gk _).trans ?_
    rw [vC, show ((3 * 2 ^ 51 + k0 : ℤ) : ℝ) * g - (val y + 3 * 2 ^ 51 * g) =
      -(val y / g - k0) * g by push_cast; field_simp; ring, abs_mul, abs_neg, abs_of_pos hg0]
    have := mul_le_mul_of_nonneg_right hk1 hg0.le
    linarith only [this]
  -- `y + C` is a multiple of `g`
  have hlo : (2 : ℝ) ^ (52 + stepE half) ≤ |val (y + C)| := by
    rw [zpow_add₀ (by norm_num), ← hg, show (2 : ℝ) ^ (52 : ℤ) = 2 ^ 52 by norm_num]
    refine le_trans ?_ (le_abs_self _)
    have h1 := (abs_le.1 hnear).1
    rw [vC] at h1
    rcases hgc with h | h <;> rw [h] at h1 ⊢ <;> linarith only [h1, hY.1]
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fkf) _ hlo
  rw [show 52 + stepE half - 52 = stepE half by ring, ← hg] at hn
  set K : ℤ := n - 3 * 2 ^ 51 with hK
  have hKy : |val y - K * g| ≤ g / 2 := by
    rw [show val y - K * g = -(val (y + C) - (val y + val C)) by
      rw [hn, vC, hK]; push_cast; ring, abs_neg]; exact hnear
  have hKb : |(K : ℝ)| < 2 ^ 46 := by
    have h1 := abs_sub_abs_le_abs_sub (K * g) (val y)
    rw [abs_sub_comm, abs_mul, abs_of_pos hg0] at h1
    rcases hgc with h | h <;> rw [h] at h1 hKy <;> linarith only [h1, hKy, hy]
  have hKi : |K| < 2 ^ 46 := by rw [← Int.cast_abs] at hKb; exact_mod_cast hKb
  have hKi' := abs_lt.1 hKi
  have gK : OnGrid ((K : ℝ) * g) := onGrid_of_int _ _ (by rw [abs_lt]; omega) (by omega)
  have hv : val (y + C) - val C = K * g := by rw [hn, vC, hK]; push_cast; ring
  have fs : Fin64 (y + C - C) := sub_fin fkf fC (by
    rw [hv, abs_mul, abs_of_pos hg0]
    have : |(K : ℝ)| * g ≤ 2 ^ 46 := by
      rcases hgc with h | h <;> rw [h] <;> linarith only [hKb, abs_nonneg (K : ℝ)]
    exact this.trans (by norm_num))
  refine ⟨K, hKi.le, ?_, fs, ?_, hKy⟩
  · have hw := toNatBits_mod_normal (y + C) fkf n (stepE half) (by rw [hn]) (by omega) (by omega)
      (by omega)
    omega
  · rw [sub_exact fs (by rw [hv]; exact gK), hv]

/-! ## The differences -/

/-- `x - K·2^e` is a grid point, and 0 or at least `2^-150`, as `x` is. -/
theorem red_grid (half : Bool) {x : ℝ} (gx : OnGrid x) (hlo : x = 0 ∨ (2 : ℝ) ^ (-150 : ℤ) ≤ |x|) {K : ℤ}
    (hK : |x - K * 2 ^ stepE half| ≤ 2 ^ stepE half / 2) :
    OnGrid (x - K * 2 ^ stepE half) ∧
      (x - K * 2 ^ stepE half = 0 ∨ (2 : ℝ) ^ (-150 : ℤ) ≤ |x - K * 2 ^ stepE half|) := by
  by_cases hK0 : K = 0
  · subst hK0
    simp only [Int.cast_zero, zero_mul, sub_zero]
    exact ⟨gx, hlo⟩
  · have hK1 : (1 : ℝ) ≤ |(K : ℝ)| := by exact_mod_cast Int.one_le_abs hK0
    have hx : (2 : ℝ) ^ (-2 : ℤ) ≤ |x| := by
      have h1 := abs_sub_abs_le_abs_sub ((K : ℝ) * 2 ^ stepE half) x
      rw [abs_sub_comm, abs_mul] at h1
      rw [show (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 by norm_num]
      rcases step_cases half with h | h <;> rw [h] at h1 hK <;> norm_num at h1 hK <;>
        linarith only [h1, hK, hK1]
    obtain ⟨n, hn⟩ := exists_int_of_le gx (-2) hx
    obtain ⟨m, hm⟩ : ∃ m : ℤ, x - K * 2 ^ stepE half = m * 2 ^ (-54 : ℤ) := by
      cases half
      · refine ⟨n - K * 2 ^ 54, ?_⟩
        rw [hn]; simp only [stepE, Bool.false_eq_true, ↓reduceIte]; push_cast; norm_num; ring
      · refine ⟨n - K * 2 ^ 53, ?_⟩
        rw [hn]; simp only [stepE, ↓reduceIte]; push_cast; norm_num; ring
    rw [hm] at hK ⊢
    have hp : (0 : ℝ) < 2 ^ (-54 : ℤ) := by positivity
    rw [abs_mul, abs_of_pos hp] at hK ⊢
    have hm1 : |(m : ℝ)| ≤ 2 ^ 53 := by
      have : |(m : ℝ)| * 2 ^ (-54 : ℤ) ≤ 2 ^ 53 * 2 ^ (-54 : ℤ) := by
        refine hK.trans ?_
        rcases step_cases half with h | h <;> rw [h] <;> norm_num
      exact le_of_mul_le_mul_right this hp
    have hm2 : |m| ≤ 2 ^ 53 := by rw [← Int.cast_abs] at hm1; exact_mod_cast hm1
    refine ⟨onGrid_of_int_le _ _ hm2 (by norm_num), ?_⟩
    by_cases h0 : m = 0
    · left; rw [h0]; simp
    · right
      have : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs h0
      calc (2 : ℝ) ^ (-150 : ℤ) ≤ 1 * 2 ^ (-54 : ℤ) := by norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_right this hp.le

/-- **The reduction of `sinpi` and `tanpi`**, exact. -/
theorem red_exact (half : Bool) {x : Binary64} (fx : Fin64 x)
    (hlo : val x = 0 ∨ (2 : ℝ) ^ (-150 : ℤ) ≤ |val x|)
    (hhi : |val x| < 2 ^ 43) :
    ∃ K : ℤ, (ExecFloat.Binary.toNatBits (x + f64w (wShift half)) : ℤ) % 4 = K % 4 ∧
      Fin64 (x - (x + f64w (wShift half) - f64w (wShift half))) ∧
      val (x - (x + f64w (wShift half) - f64w (wShift half))) = val x - K * 2 ^ stepE half ∧
      |val x - K * 2 ^ stepE half| ≤ 2 ^ stepE half / 2 ∧
      (val x - K * 2 ^ stepE half = 0 ∨ (2 : ℝ) ^ (-150 : ℤ) ≤ |val x - K * 2 ^ stepE half|) := by
  obtain ⟨K, -, hw, fs, vs, hK⟩ := shift_spec half fx (hhi.le.trans (by norm_num))
  obtain ⟨hg, h0⟩ := red_grid half (onGrid_val fx) hlo hK
  have ft : Fin64 (x - (x + f64w (wShift half) - f64w (wShift half))) := sub_fin fx fs (by
    rw [vs]; refine hK.trans ?_
    rcases step_cases half with h | h <;> rw [h] <;> norm_num)
  exact ⟨K, hw, ft, by rw [sub_exact ft (by rw [vs]; exact hg), vs], hK, h0⟩

theorem half_val : Fin64 (f64w 0x3fe0000000000000) ∧ val (f64w 0x3fe0000000000000) = 1 / 2 := by
  have h : Fin64 (f64w 0x3fe0000000000000) ∧ val (f64w 0x3fe0000000000000) = ((1 / 2 : ℚ) : ℝ) :=
    of_decodes (by decide +kernel)
  refine ⟨h.1, h.2.trans (by norm_num)⟩

private theorem grid_half : OnGrid (1 / 2 : ℝ) := by
  have := onGrid_of_int 1 (-1) (by norm_num) (by norm_num); convert this using 1; norm_num

private theorem grid_quarter : OnGrid (1 / 4 : ℝ) := by
  have := onGrid_of_int 1 (-2) (by norm_num) (by norm_num); convert this using 1; norm_num

/-- **The reduction of `cospi`**, from that of `sinpi`: `t = 1/2 - |r|` for `|r| ≤ 1/2`, exact, or,
for `|r| < 1/4`, within `2^-55`; `0 ≤ t ≤ 1/2`, and 0 or at least `2^-54`. -/
theorem half_sub {r : Binary64} (fr : Fin64 r) (h : |val r| ≤ 1 / 2) :
    Fin64 (f64w 0x3fe0000000000000 - ExecFloat.Binary.abs r) ∧
      |val (f64w 0x3fe0000000000000 - ExecFloat.Binary.abs r)| ≤ 1 / 2 ∧
      (val (f64w 0x3fe0000000000000 - ExecFloat.Binary.abs r) = 0 ∨
        (2 : ℝ) ^ (-150 : ℤ) ≤ |val (f64w 0x3fe0000000000000 - ExecFloat.Binary.abs r)|) ∧
      (val (f64w 0x3fe0000000000000 - ExecFloat.Binary.abs r) = 1 / 2 - |val r| ∨
        (1 / 4 ≤ |val (f64w 0x3fe0000000000000 - ExecFloat.Binary.abs r)| ∧
          |val (f64w 0x3fe0000000000000 - ExecFloat.Binary.abs r) - (1 / 2 - |val r|)| ≤ 2 ^ (-55 : ℤ))) := by
  obtain ⟨fh, vh⟩ := half_val
  have fa := abs_fin fr
  have va := val_abs fr
  have ga : OnGrid |val r| := by rw [← va]; exact onGrid_val fa
  have ha0 := abs_nonneg (val r)
  have hz : |val (f64w 0x3fe0000000000000) - val (ExecFloat.Binary.abs r)| ≤ 1 / 2 := by
    rw [vh, va, abs_le]; constructor <;> linarith only [h, ha0]
  have ft : Fin64 (f64w 0x3fe0000000000000 - ExecFloat.Binary.abs r) := sub_fin fh fa (hz.trans (by norm_num))
  have vt : val (f64w 0x3fe0000000000000 - ExecFloat.Binary.abs r) =
      Model.roundAt fmt (1 / 2 - |val r|) := by rw [sub_val ft, vh, va]
  refine ⟨ft, ?_⟩
  rw [vt]
  set a := |val r|
  have h1 : 0 ≤ Model.roundAt fmt (1 / 2 - a) := rn_ge onGrid_zero (by linarith only [h])
  have h2 : Model.roundAt fmt (1 / 2 - a) ≤ 1 / 2 := rn_le grid_half (by linarith only [ha0])
  rw [abs_of_nonneg h1]
  refine ⟨h2, ?_⟩
  rcases le_or_gt (1 / 4) a with h4 | h4
  · -- exact
    have e : Model.roundAt fmt (1 / 2 - a) = 1 / 2 - a :=
      sterbenz grid_half ga (by linarith only [h4]) (by linarith only [h])
    rw [e]
    refine ⟨?_, .inl rfl⟩
    obtain ⟨n, hn⟩ := exists_int_of_le ga (-2) (by
      rw [abs_of_nonneg ha0]; exact le_trans (by norm_num) h4)
    have hm : 1 / 2 - a = ((2 ^ 53 - n : ℤ) : ℝ) * 2 ^ (-54 : ℤ) := by
      rw [hn]; push_cast; norm_num; ring
    by_cases h0 : (2 ^ 53 - n : ℤ) = 0
    · left; rw [hm, h0]; simp
    · right
      have k : (1 : ℝ) ≤ |((2 ^ 53 - n : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs h0
      have hp : (0 : ℝ) < 2 ^ (-54 : ℤ) := by positivity
      rw [← abs_of_nonneg (show 0 ≤ 1 / 2 - a by linarith only [h]), hm, abs_mul, abs_of_pos hp]
      calc (2 : ℝ) ^ (-150 : ℤ) ≤ 1 * 2 ^ (-54 : ℤ) := by norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_right k hp.le
  · have h3 : 1 / 4 ≤ Model.roundAt fmt (1 / 2 - a) := rn_ge grid_quarter (by linarith only [h4])
    refine ⟨.inr (le_trans (by norm_num) h3), .inr ⟨h3, ?_⟩⟩
    rcases eq_or_lt_of_le ha0 with h0 | h0
    · rw [← h0, sub_zero, roundAt_of_onGrid grid_half, sub_self, abs_zero]; positivity
    · have := rnd_half (z := 1 / 2 - a) (-1) (by norm_num) (by
        rw [abs_of_nonneg (by linarith only [h])]; norm_num; linarith only [h0])
      simpa using this

/-- The fast range of the binary64 programs lies in the domain of `red_exact`. -/
theorem red_dom {x : ℝ} (h : (2 : ℝ) ^ (-60 : ℤ) ≤ |x|) : x = 0 ∨ (2 : ℝ) ^ (-150 : ℤ) ≤ |x| :=
  .inr ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans h)

/-! ## Zeros -/

/-- A finite value is 0 exactly when its word is, up to the sign bit. -/
theorem zero_word_iff {t : Binary64} (ft : Fin64 t) :
    ExecFloat.Binary.toNatBits t % 2 ^ 63 = 0 ↔ val t = 0 := by
  have hw := toNatBits_lt64 t
  constructor
  · intro h
    have he : ExecFloat.Binary.toNatBits t / 2 ^ 52 % 2048 = 0 := by omega
    have hf : ExecFloat.Binary.toNatBits t % 2 ^ 52 = 0 := by omega
    rw [val_of_word_sub t he, hf]; simp
  · intro h; by_contra hc
    rcases eq_or_ne (ExecFloat.Binary.toNatBits t / 2 ^ 52 % 2048) 0 with he | he
    · have hf : ExecFloat.Binary.toNatBits t % 2 ^ 52 ≠ 0 := by omega
      rw [val_of_word_sub t he] at h
      have hpos : (0 : ℝ) < ((ExecFloat.Binary.toNatBits t % 2 ^ 52 : ℕ) : ℝ) * 2 ^ (-1074 : ℤ) := by
        have : (0 : ℝ) < (ExecFloat.Binary.toNatBits t % 2 ^ 52 : ℕ) := by
          exact_mod_cast Nat.pos_of_ne_zero hf
        positivity
      split_ifs at h <;> simp at h <;> omega
    · have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits t % 2 ^ 63 := by omega
      have := val_word ft hn
      rw [h] at this
      have hp := wordAbs_pos (ExecFloat.Binary.toNatBits t % 2 ^ 63)
      split_ifs at this <;> linarith only [this, hp]

/-- A zero is one of two words. -/
theorem zero_word {t : Binary64} (ft : Fin64 t) (h : val t = 0) : t = f64w 0 ∨ t = f64w (2 ^ 63) := by
  have hw := toNatBits_lt64 t
  have hm := (zero_word_iff ft).2 h
  have : ExecFloat.Binary.toNatBits t = 0 ∨ ExecFloat.Binary.toNatBits t = 2 ^ 63 := by omega
  rcases this with e | e
  · left; rw [← ExecFloat.Binary.ofNatBits_toNatBits t, e]
  · right; rw [← ExecFloat.Binary.ofNatBits_toNatBits t, e]

/-! ## Signs -/

/-- `y` with its sign flipped by the sign word `s` (`0` or `2^63`). -/
def flipD (y : Binary64) (s : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (bits64 y ^^^ s).toNat

/-- `(-1)^K`, from the parity. -/
noncomputable def sgn (K : ℤ) : ℝ := if K % 2 = 1 then -1 else 1

theorem sgn_abs (K : ℤ) : |sgn K| = 1 := by unfold sgn; split_ifs <;> simp

theorem sgn_mul_self (K : ℤ) : sgn K * sgn K = 1 := by unfold sgn; split_ifs <;> norm_num

/-- The sign word of a word: its low bit, moved to the top. -/
theorem shl63 (w : ℕ) (hw : w < 2 ^ 64) :
    (BitVec.ofNat 64 w <<< 63) = if w % 2 = 1 then 0x8000000000000000#64 else 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, Nat.shiftLeft_eq]
  split_ifs with h
  · show w * 2 ^ 63 % 2 ^ 64 = 2 ^ 63; omega
  · show w * 2 ^ 63 % 2 ^ 64 = 0; omega

/-- **`flipD`** by the parity of `K`. -/
theorem flipD_spec {y : Binary64} (fy : Fin64 y) {w : ℕ} (hw : w < 2 ^ 64) {K : ℤ}
    (h : (w : ℤ) % 4 = K % 4) :
    Fin64 (flipD y (BitVec.ofNat 64 w <<< 63)) ∧ val (flipD y (BitVec.ofNat 64 w <<< 63)) = sgn K * val y := by
  have hy := toNatBits_lt64 y
  have ey : (ExecFloat.Binary.ofNatBits (bits64 y).toNat : Binary64) = y := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hy, ExecFloat.Binary.ofNatBits_toNatBits]
  unfold flipD sgn
  rw [shl63 w hw]
  by_cases hp : w % 2 = 1
  · rw [ite_eq_left hp, ite_eq_left (by omega)]
    have := val_xor_sign (bits64 y) (by rw [ey]; exact fy)
    rw [ey] at this; exact ⟨this.1, by rw [this.2]; ring⟩
  · rw [ite_eq_right hp, ite_eq_right (by omega), BitVec.xor_zero, ey]
    exact ⟨fy, by ring⟩

end Mathri.Pi.Mod1D
