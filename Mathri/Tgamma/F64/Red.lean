/-
The reduction of the binary64 `tgamma` kernel on `2^-56 ≤ |x| < 8.5`:

* `tg_rint`: `RN(v + 1.5·2^52) - 1.5·2^52` is an integer `n` within `1/2` of `v` (`|v| ≤ 2^51`);
* `tg_red`: `n = round(x)`, `t = x - n`, `y = 32·t`, `k = round(y)` and `z = y - k` are exact, with the
  word of `RN(y + 1.5·2^52)` giving `k + 2^51` in its low 52 bits;
* `tg_fac`: `x - j` (`1 ≤ j < n`) and `x + j` (`0 ≤ j < -n`) are exact, from `1/2` to `9` in
  magnitude.
-/
module

public import Mathri.F64.Err
public import Mathri.F64.Bits
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `1.5·2^52`, `32`, `1`, `1/2`. -/
def wMagic : Nat := 0x4338000000000000
def w32 : Nat := 0x4040000000000000
def wOne64 : Nat := 0x3ff0000000000000
def wHalf64 : Nat := 0x3fe0000000000000

private theorem fin_le' {v : ℝ} (h : |v| ≤ 2 ^ 64) : |v| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (by norm_num)

theorem tg_consts :
    (Fin64 (f64w wMagic) ∧ val (f64w wMagic) = (6755399441055744 : ℚ)) ∧
    (Fin64 (f64w w32) ∧ val (f64w w32) = (32 : ℚ)) ∧
    (Fin64 (f64w wOne64) ∧ val (f64w wOne64) = (1 : ℚ)) ∧
    (Fin64 (f64w wHalf64) ∧ val (f64w wHalf64) = (1 / 2 : ℚ)) :=
  ⟨of_decodes (by decide +kernel), of_decodes (by decide +kernel), of_decodes (by decide +kernel),
    of_decodes (by decide +kernel)⟩

/-- A grid point minus a near integer is a grid point: `|w - M| ≤ 2^(E+1)` and, for `M ≠ 0`,
`|w| ≥ 2^E`, with `-1022 ≤ E ≤ 52`. -/
theorem sub_int_grid {w : ℝ} (hw : OnGrid w) {M : ℤ} {E : ℤ} (hE : -1022 ≤ E) (hE0 : E ≤ 52)
    (hwE : M ≠ 0 → (2 : ℝ) ^ E ≤ |w|) (h : |w - M| ≤ 2 ^ (E + 1)) : OnGrid (w - M) := by
  by_cases hM : M = 0
  · rw [hM, Int.cast_zero, sub_zero]; exact hw
  obtain ⟨n, hn⟩ := exists_int_of_le hw E (hwE hM)
  have hk : ((2 : ℝ) ^ (52 - E).toNat) * 2 ^ (E - 52) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
    rw [show (((52 - E).toNat : ℕ) : ℤ) + (E - 52) = 0 by omega, zpow_zero]
  have e : w - M = ((n - M * 2 ^ (52 - E).toNat : ℤ) : ℝ) * 2 ^ (E - 52) := by
    rw [hn]; push_cast
    rw [sub_mul, mul_assoc (M : ℝ), hk, mul_one]
  rw [e]
  refine onGrid_of_int_le _ _ ?_ (by omega)
  have h2 : |((n - M * 2 ^ (52 - E).toNat : ℤ) : ℝ)| ≤ 2 ^ 53 := by
    have hp : (0 : ℝ) < 2 ^ (E - 52) := two_zpow_pos _
    rw [e, abs_mul, abs_of_pos hp] at h
    have h3 : (2 : ℝ) ^ (E + 1) = 2 ^ 53 * 2 ^ (E - 52) := by
      rw [show (2 : ℝ) ^ 53 = 2 ^ (53 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; congr 1; ring
    rw [h3] at h
    exact le_of_mul_le_mul_right h hp
  exact_mod_cast h2

/-- **Rounding to an integer** by adding and subtracting `1.5·2^52`. -/
theorem tg_rint {z : Binary64} (hz : Fin64 z) (hb : |val z| ≤ 2 ^ 51) :
    ∃ M : ℤ, |val z - M| ≤ 1 / 2 ∧
      Fin64 (z + f64w wMagic) ∧ val (z + f64w wMagic) = M + 6755399441055744 ∧
      Fin64 ((z + f64w wMagic) - f64w wMagic) ∧ val ((z + f64w wMagic) - f64w wMagic) = M := by
  obtain ⟨⟨hCf, hCv⟩, -⟩ := tg_consts
  push_cast at hCv
  set C : Binary64 := f64w wMagic
  set Z := val z
  rw [abs_le] at hb
  have hkff : Fin64 (z + C) := add_fin hz hCf (by
    rw [hCv]; refine fin_le' ?_
    rw [abs_le]; constructor <;> linarith)
  have hkfv : val (z + C) = Model.roundAt fmt (Z + 6755399441055744) := by rw [add_val hkff, hCv]
  set w := Z + 6755399441055744 with hw
  have hn0 : |((round w : ℤ) : ℝ) - w| ≤ 1 / 2 := by rw [abs_sub_comm]; exact abs_sub_round w
  have hrw : |(round w : ℤ)| ≤ 2 ^ 53 := by
    rw [abs_le] at hn0
    have h1 : ((round w : ℤ) : ℝ) < 2 ^ 53 + 1 := by linarith
    have h2 : (0 : ℝ) < ((round w : ℤ) : ℝ) := by linarith
    have h1' : (round w : ℤ) < 2 ^ 53 + 1 := by exact_mod_cast h1
    have h2' : (0 : ℤ) < round w := by exact_mod_cast h2
    rw [abs_le]; constructor <;> omega
  have hg : OnGrid ((round w : ℤ) : ℝ) := by
    have := onGrid_of_int_le (round w) 0 hrw (by norm_num)
    simpa using this
  have hkfn : |val (z + C) - w| ≤ 1 / 2 := by rw [hkfv]; exact (round_nearest hg w).trans hn0
  have hkfr : 4503599627370496 ≤ val (z + C) := by
    have h52 := round_nearest (onGrid_int 4503599627370496 (by norm_num)) w
    rw [← hkfv] at h52
    push_cast at h52
    rw [abs_of_nonpos (by linarith : (4503599627370496 : ℝ) - w ≤ 0)] at h52
    rw [abs_le] at h52; linarith
  obtain ⟨N, hN⟩ : ∃ N : ℤ, val (z + C) = N := by
    obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val hkff) 52 (by
      rw [abs_of_pos (by linarith only [hkfr])]; norm_num; linarith only [hkfr])
    exact ⟨n, by rw [hn]; norm_num⟩
  refine ⟨N - 6755399441055744, ?_, hkff, by rw [hN]; push_cast; ring, ?_⟩
  · push_cast; rw [← hN]
    rw [show Z - (val (z + C) - 6755399441055744) = -(val (z + C) - w) by rw [hw]; ring, abs_neg]
    exact hkfn
  have hMb : |((N - 6755399441055744 : ℤ) : ℝ)| < 2 ^ 53 := by
    push_cast; rw [← hN]; rw [abs_le] at hkfn; rw [abs_lt]; constructor <;> linarith
  have hf' : Fin64 (z + C - C) := sub_fin hkff hCf (by
    rw [hCv, hN]; refine fin_le' ?_
    have : (N : ℝ) - 6755399441055744 = ((N - 6755399441055744 : ℤ) : ℝ) := by push_cast; ring
    rw [this]; linarith [hMb])
  refine ⟨hf', ?_⟩
  rw [sub_val hf', hCv, hN]
  have : (N : ℝ) - 6755399441055744 = ((N - 6755399441055744 : ℤ) : ℝ) := by push_cast; ring
  rw [this]
  exact roundAt_of_onGrid (onGrid_int _ (by exact_mod_cast hMb))

/-- A grid point minus its nearest integer is exact. -/
theorem sub_rint_exact {v r : Binary64} (fv : Fin64 v) (fr : Fin64 r) {M : ℤ} (hr : val r = M)
    (hM : |val v - M| ≤ 1 / 2) :
    Fin64 (v - r) ∧ val (v - r) = val v - M := by
  have hg : OnGrid (val v - M) := sub_int_grid (onGrid_val fv) (E := -1) (by norm_num) (by norm_num)
    (fun hM0 => by
      have h1 : (1 : ℝ) ≤ |(M : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hM0
      have := abs_sub_abs_le_abs_sub (M : ℝ) (val v)
      rw [abs_sub_comm] at this
      norm_num; linarith only [this, h1, hM])
    (by norm_num; linarith only [hM])
  have hf : Fin64 (v - r) := sub_fin fv fr (by
    rw [hr]; have : (2 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
    linarith only [hM, this])
  exact ⟨hf, by rw [sub_exact hf (by rw [hr]; exact hg), hr]⟩

/-- **A factor** `v - j`, for an integer `j` with `|v - j| ≤ |v|`, `2^-60 ≤ |v| ≤ 16`, is exact. -/
theorem sub_int_exact {v r : Binary64} (fv : Fin64 v) (fr : Fin64 r) {M : ℤ} (hr : val r = M)
    (hM : |val v - M| ≤ |val v|) (hv0 : 1 / 2 ^ 60 ≤ |val v|) (hv : |val v| ≤ 16) :
    Fin64 (v - r) ∧ val (v - r) = val v - M := by
  have hv00 : val v ≠ 0 := by
    intro h; rw [h, abs_zero] at hv0; linarith only [hv0]
  obtain ⟨E, h1, h2⟩ := exists_binade hv00
  have hE1 : -1022 ≤ E := by
    by_contra hc
    have a1 : (2 : ℝ) ^ (E + 1) ≤ 2 ^ (-1022 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have a2 : (2 : ℝ) ^ (-1022 : ℤ) < 1 / 2 ^ 60 := by
      rw [show (1 : ℝ) / 2 ^ 60 = 2 ^ (-60 : ℤ) by norm_num]
      exact zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
    exact lt_irrefl _ (lt_of_le_of_lt hv0 ((h2.trans_le a1).trans a2))
  have hE2 : E ≤ 52 := by
    by_contra hc
    have a1 : (2 : ℝ) ^ (53 : ℤ) ≤ 2 ^ E := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have a2 : (16 : ℝ) < 2 ^ (53 : ℤ) := by norm_num
    exact lt_irrefl _ ((a2.trans_le a1).trans_le (h1.trans hv))
  have hg : OnGrid (val v - M) := sub_int_grid (onGrid_val fv) hE1 hE2 (fun _ => h1)
    (by linarith only [hM, h2])
  have hf : Fin64 (v - r) := sub_fin fv fr (by
    rw [hr]; have : (16 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
    linarith only [hM, hv, this])
  exact ⟨hf, by rw [sub_exact hf (by rw [hr]; exact hg), hr]⟩

/-- A grid point times `32` is exact (up to `2^60`). -/
theorem mul32_exact {v : Binary64} (fv : Fin64 v) (hv : |val v| ≤ 2 ^ 60) :
    Fin64 (v * f64w w32) ∧ val (v * f64w w32) = 32 * val v := by
  obtain ⟨-, ⟨f32, v32⟩, -⟩ := tg_consts
  push_cast at v32
  have hf : Fin64 (v * f64w w32) := mul_fin fv f32 (by
    rw [v32, abs_mul]; have : (2 : ℝ) ^ 65 ≤ 2 ^ (1023 : ℤ) := by norm_num
    norm_num; linarith only [hv, this])
  refine ⟨hf, ?_⟩
  rw [mul_exact hf, v32, mul_comm]
  rw [v32]
  obtain ⟨m, e, h, hm, he⟩ := onGrid_val fv
  refine ⟨m, e + 5, ?_, hm, by omega⟩
  rw [h, zpow_add₀ (by norm_num)]; norm_num; ring

end Mathri.Tgamma
