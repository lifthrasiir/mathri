/-
The reduction of the binary32 `exp2` kernel: for a finite binary32 `x` with `-150 < x < 128`,

    s = x + SH  is  SH + k/64  with  |x - k/64| ≤ 1/128  (`SH = 1.5·2^46`, round to nearest)
    r = x - (s - SH)  is exactly  x - k/64

and the word of `s` holds `k` in its low bits: its index `k mod 64` and, shifted into the exponent
field, the word of `2^⌊k/64⌋` (`e2_scale`).
-/
module

public import Mathri.Exp2.F32.Fn
public import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Exp2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

theorem wSH_spec : Fin64 (f64w wSH) ∧ val (f64w wSH) = 105553116266496 := by
  have := of_decodes (w := wSH) (q := 105553116266496) (by decide +kernel)
  exact_mod_cast this

/-- A binary32 value is on the binary64 grid. -/
private theorem onGrid64_of_f32 {X : ℝ} (h : F32.OnGrid X) : OnGrid X := by
  obtain ⟨m, e, hX, hm, he⟩ := h
  exact ⟨m, e, hX, lt_trans hm (by norm_num), by omega⟩

set_option maxHeartbeats 1000000 in
/-- **The reduction.** -/
theorem e2_red {x : Binary32} (hx : F32.Fin32 x) (hlo : -150 < F32.val x)
    (hhi : F32.val x < 128) :
    ∃ k : ℤ, -9600 ≤ k ∧ k ≤ 8192 ∧
      Fin64 (extF x - (extF x + f64w wSH - f64w wSH)) ∧
      val (extF x - (extF x + f64w wSH - f64w wSH)) = F32.val x - k / 64 ∧
      |F32.val x - k / 64| ≤ 1 / 128 ∧
      (ExecFloat.Binary.toNatBits (extF x + f64w wSH) : ℤ) % 4503599627370496 =
        2251799813685248 + k := by
  set X := F32.val x with hXd
  obtain ⟨hxf, hxv⟩ := ext_spec hx
  obtain ⟨hSf, hSv⟩ := wSH_spec
  set SH : ℝ := 105553116266496 with hSHd
  -- s
  have hsf : Fin64 (extF x + f64w wSH) := add_fin hxf hSf (by
    rw [hxv, hSv]
    have : (0 : ℝ) ≤ X + SH := by rw [hSHd]; linarith
    rw [abs_of_nonneg this, show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]
    rw [hSHd]; norm_num; linarith)
  have hsv : val (extF x + f64w wSH) = Model.roundAt fmt (X + SH) := by
    rw [add_val hsf, hxv, hSv]
  -- the nearest multiple of 1/64
  set k0 : ℤ := ⌊64 * X + 1 / 2⌋ with hk0
  have hk0a : (k0 : ℝ) ≤ 64 * X + 1 / 2 := Int.floor_le _
  have hk0b : 64 * X + 1 / 2 < k0 + 1 := Int.lt_floor_add_one _
  have hk0lo : -9601 < k0 := by
    have : (-9601 : ℝ) < k0 := by linarith
    exact_mod_cast this
  have hk0hi : k0 < 8193 := by
    have : (k0 : ℝ) < 8193 := by linarith
    exact_mod_cast this
  have hg : OnGrid (SH + k0 / 64) := by
    refine ⟨6755399441055744 + k0, -6, ?_, ?_, by norm_num⟩
    · rw [hSHd]; push_cast; rw [show (2 : ℝ) ^ (-6 : ℤ) = 1 / 64 by norm_num]; ring
    · rw [abs_lt]; constructor <;> omega
  have hnear := round_nearest hg (X + SH)
  have hgz : |SH + k0 / 64 - (X + SH)| ≤ 1 / 128 := by
    rw [show SH + k0 / 64 - (X + SH) = k0 / 64 - X by ring, abs_le]
    constructor <;> linarith
  rw [← hsv] at hnear
  have hs1 : |val (extF x + f64w wSH) - (X + SH)| ≤ 1 / 128 := hnear.trans hgz
  -- `s` is a multiple of `1/64`
  have hsbig : (2 : ℝ) ^ (46 : ℤ) ≤ |val (extF x + f64w wSH)| := by
    have := (abs_le.1 hs1).1
    have h46 : (2 : ℝ) ^ (46 : ℤ) = 70368744177664 := by norm_num
    rw [h46, abs_of_nonneg (by rw [hSHd] at this; linarith)]
    rw [hSHd] at this; linarith
  obtain ⟨n, hn⟩ := exists_int_of_le (hsv ▸ onGrid_roundAt (X + SH)) 46 hsbig
  rw [show (46 : ℤ) - 52 = -6 by norm_num] at hn
  have h64 : (2 : ℝ) ^ (-6 : ℤ) = 1 / 64 := by norm_num
  set k : ℤ := n - 6755399441055744 with hkd
  have hsk : val (extF x + f64w wSH) = SH + k / 64 := by
    rw [hn, h64, hkd, hSHd]; push_cast; ring
  have hkX : |X - k / 64| ≤ 1 / 128 := by
    rw [hsk, show SH + k / 64 - (X + SH) = -(X - k / 64) by ring, abs_neg] at hs1
    exact hs1
  have hk1 : -9600 ≤ k := by
    have : (-9601 : ℝ) < k := by have := (abs_le.1 hkX).2; linarith
    have : (-9601 : ℤ) < k := by exact_mod_cast this
    omega
  have hk2 : k ≤ 8192 := by
    have : (k : ℝ) < 8193 := by have := (abs_le.1 hkX).1; linarith
    have : k < (8193 : ℤ) := by exact_mod_cast this
    omega
  -- kd = s - SH = k/64, exactly
  have hkg : OnGrid ((k : ℝ) / 64) :=
    ⟨k, -6, by rw [h64]; ring, by rw [abs_lt]; constructor <;> omega, by norm_num⟩
  have hkdf : Fin64 (extF x + f64w wSH - f64w wSH) := sub_fin hsf hSf (by
    rw [hsk, hSv, show SH + k / 64 - SH = (k : ℝ) / 64 by rw [hSHd]; ring]
    rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast, abs_le]
    constructor
    · have : (-9600 : ℝ) ≤ k := by exact_mod_cast hk1
      have : (0 : ℝ) < 2 ^ (1023 : ℕ) := by positivity
      norm_num; linarith
    · have : (k : ℝ) ≤ 8192 := by exact_mod_cast hk2
      norm_num; linarith)
  have hkdv : val (extF x + f64w wSH - f64w wSH) = k / 64 := by
    have : val (extF x + f64w wSH) - val (f64w wSH) = k / 64 := by rw [hsk, hSv, hSHd]; ring
    rw [sub_exact hkdf (by rw [this]; exact hkg), this]
  -- r = x - kd, exactly
  have hrg : OnGrid (X - k / 64) := by
    by_cases hk0 : k = 0
    · rw [hk0]; simp only [Int.cast_zero, zero_div, sub_zero]
      exact onGrid64_of_f32 (F32.onGrid_val hx)
    · obtain ⟨m, e, hX, hm, he⟩ := F32.onGrid_val hx
      rw [← hXd] at hX
      have hXa : 1 / 128 ≤ |X| := by
        have hk1' : (1 : ℝ) ≤ |(k : ℝ)| := by
          rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
        have := abs_sub_abs_le_abs_sub (k / 64 : ℝ) X
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 64), abs_sub_comm] at this
        linarith
      have he30 : -30 ≤ e := by
        by_contra hc
        push Not at hc
        have h1 : |X| < 2 ^ 24 * 2 ^ e := by
          rw [hX, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) e)]
          apply mul_lt_mul_of_pos_right _ (by positivity)
          rw [← Int.cast_abs]; exact_mod_cast hm
        have h2 : (2 : ℝ) ^ e ≤ 2 ^ (-31 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        have : (2 : ℝ) ^ 24 * 2 ^ (-31 : ℤ) = 1 / 128 := by norm_num
        have h3 : (2 : ℝ) ^ 24 * 2 ^ e ≤ 2 ^ 24 * 2 ^ (-31 : ℤ) :=
          mul_le_mul_of_nonneg_left h2 (by norm_num)
        exact absurd (lt_of_lt_of_le h1 (h3.trans this.le)) (not_lt.2 hXa)
      set N : ℤ := m * 2 ^ (e + 30).toNat - k * 2 ^ 24 with hN
      have hXN : X - k / 64 = N * 2 ^ (-30 : ℤ) := by
        have hz : (2 : ℝ) ^ e = 2 ^ ((e + 30).toNat : ℕ) * 2 ^ (-30 : ℤ) := by
          rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
          congr 1; omega
        rw [hX, hz, hN]; push_cast
        rw [show (2 : ℝ) ^ (-30 : ℤ) = 1 / 2 ^ 30 by norm_num]; ring
      refine ⟨N, -30, hXN, ?_, by norm_num⟩
      have : |(N : ℝ)| ≤ 2 ^ 23 := by
        have h1 : |(N : ℝ)| * 2 ^ (-30 : ℤ) ≤ 1 / 128 := by
          rw [← abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) (-30 : ℤ)), ← abs_mul, ← hXN]
          exact hkX
        rw [show (2 : ℝ) ^ (-30 : ℤ) = 1 / 2 ^ 30 by norm_num] at h1
        norm_num at h1 ⊢; linarith
      have : |N| ≤ 2 ^ 23 := by
        have h := this; rw [← Int.cast_abs] at h; exact_mod_cast h
      omega
  have hrf : Fin64 (extF x - (extF x + f64w wSH - f64w wSH)) := sub_fin hxf hkdf (by
    rw [hxv, hkdv]
    refine hkX.trans ?_
    rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]; norm_num)
  have hrv : val (extF x - (extF x + f64w wSH - f64w wSH)) = X - k / 64 := by
    rw [sub_exact hrf (by rw [hxv, hkdv]; exact hrg), hxv, hkdv]
  -- the low bits of s
  have hbits := toNatBits_mod_normal (extF x + f64w wSH) hsf (6755399441055744 + k) (-6)
    (by rw [hsk, h64, hSHd]; push_cast; ring) (by omega) (by omega) (by norm_num)
  refine ⟨k, hk1, hk2, hrf, hrv, hkX, ?_⟩
  rw [hbits]; ring

/-- The index and the power of two read off the word `w` of `s`: `k = 64·e + j`. -/
theorem e2_bits (w : ℕ) (hw : w < 2 ^ 64) (k : ℤ) (hk1 : -10240 ≤ k) (hk2 : k ≤ 8320)
    (hmod : (w : ℤ) % 4503599627370496 = 2251799813685248 + k) :
    ∃ e : ℤ, k = 64 * e + (w % 64 : ℕ) ∧ -160 ≤ e ∧ e ≤ 130 ∧
      ((((BitVec.ofNat 64 w) >>> 6) <<< 52) + wBias).toNat = (e + 1023).toNat * 2 ^ 52 ∧
      ((BitVec.ofNat 64 w).setWidth 32).toNat % 64 = w % 64 := by
  have ha : (((BitVec.ofNat 64 w) >>> 6) <<< 52).toNat = (w / 64 % 4096) * 2 ^ 52 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
      show 2 ^ 64 = 4096 * 2 ^ 52 by norm_num, Nat.mul_mod_mul_right]
  have hb : ((((BitVec.ofNat 64 w) >>> 6) <<< 52) + wBias).toNat =
      ((w / 64 % 4096 + 1023) % 4096) * 2 ^ 52 := by
    rw [BitVec.toNat_add, ha, show wBias.toNat = 1023 * 2 ^ 52 from rfl, ← add_mul,
      show 2 ^ 64 = 4096 * 2 ^ 52 by norm_num, Nat.mul_mod_mul_right]
  have hj : ((BitVec.ofNat 64 w).setWidth 32).toNat % 64 = w % 64 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
      Nat.mod_mod_of_dvd _ (by norm_num : 64 ∣ 2 ^ 32)]
  have h := (show k = 64 * ((k - (w % 64 : ℕ)) / 64) + (w % 64 : ℕ) ∧
      -160 ≤ (k - (w % 64 : ℕ)) / 64 ∧ (k - (w % 64 : ℕ)) / 64 ≤ 130 ∧
      (w / 64 % 4096 + 1023) % 4096 = ((k - (w % 64 : ℕ)) / 64 + 1023).toNat by omega)
  exact ⟨_, h.1, h.2.1, h.2.2.1, by rw [hb, h.2.2.2], hj⟩

end Mathri.Exp2
