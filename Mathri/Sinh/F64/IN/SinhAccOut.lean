/-
The truncating outputs of the accurate paths of the binary64 `sinh_in`: `atan`'s truncation of
`V/2^190` (`Mathri.Atan.arcOutZ`) is `Mathri.Sin.c64BitsZ` on `V·2^34`, a strict truncation of a
`s` within `B` of `V/2^190` that every binary64 is farther than `B` from
(`Mathri.Sin.c64z_truncOKSh`; `arcOutZ_trunc`). The difference of `exp` (`shB_trunc`) truncates
`s·2^-k` in `[1/64, 1)` first, then scales the word by `2^k` (`Mathri.Sinh.truncOK_scale`).
-/
module


public import Mathri.F64.EndsZ
import Mathri.Sinh.F64.IN.FastCosh
import Mathri.Sinh.F64.CR.Ziv
import Mathri.Sin.F64.IN.AccOut
import Mathri.Log2.F64.IN.AccOut
public import Mathri.Atan.F64.IN.AccOut
import Mathri.Atan.F64.IN.LinAcc
import Mathri.F64.FixOut
import Mathri.F64.Scale
import Mathri.Sin.F64.IN.LinAcc
import Mathri.Sinh.F64.CR.SinhAccBSpec

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- **`atan`'s truncating output** on `2^134 ≤ V < 2^191` truncates strictly a positive `s` within
`B < s` of `V/2^190`, when every binary64 is farther than `B` from `s`. -/
theorem arcOutZ_trunc {V : ℕ} (hV1 : 2 ^ 134 ≤ V) (hV2 : V < 2 ^ 191) {s B : ℝ} (hs0 : 0 < s)
    (herr : |(V : ℝ) / 2 ^ 190 - s| ≤ B) (hB : B < s)
    (hfar : ∀ w : Binary64, Fin64 w → B < |val w - s|) :
    TruncOK (ExecFloat.Binary.ofNatBits (Mathri.Atan.arcOutZ V false) : Binary64) s := by
  have hN1 : 2 ^ 162 ≤ V * 2 ^ 34 := by norm_num at hV1 ⊢; omega
  have hN2 : V * 2 ^ 34 < 2 ^ 225 := by norm_num at hV2 ⊢; omega
  have hL : 63 ≤ (V * 2 ^ 34).log2 :=
    (Nat.le_log2 (by positivity)).2 (le_trans (by norm_num) hN1)
  have hw : Mathri.Atan.arcOutZ V false = Mathri.Sin.c64BitsZSh (V * 2 ^ 34) false 0 0 := by
    unfold Mathri.Atan.arcOutZ
    have hb : ¬ 2 * Mathri.Atan.aF ≤ V := by show ¬ 2 * 2 ^ 190 ≤ V; omega
    simp only [hb, ↓reduceIte]
    unfold Mathri.Log2.c64BitsZ Mathri.Sin.c64BitsZSh Mathri.Sin.c64BitsZ
    rw [Mathri.Sin.jam_div11 hL]
    simp
  rw [hw]
  refine Mathri.Sin.c64z_truncOKSh hN1 hN2 (by norm_num) (by norm_num) (σ := false) (B := B) ?_
    (by rwa [abs_of_pos hs0]) (by rwa [abs_of_pos hs0])
  have e : (if false = true then (-1 : ℝ) else 1) * (((V * 2 ^ 34 : ℕ) : ℝ) / 2 ^ 224 *
      (2 : ℝ) ^ (((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ))) = (V : ℝ) / 2 ^ 190 := by
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, Nat.cast_zero, sub_zero, zpow_zero,
      mul_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
  rw [e]; exact herr

/-- **The difference, truncated**: `atan`'s truncation of `D/2^129` scaled by `2^(ip - 2048)` is a
strict truncation of `s` when `D·2^(ip - 2176)/2` is within `2^-118·s` of `s`. -/
theorem shB_trunc {Dv ip : ℕ} (hD1 : 2 ^ 124 ≤ Dv) (hD2 : Dv < 2 ^ 129) (hip1 : 2048 ≤ ip)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 2 ^ (1024 : ℤ) * (1 - 1 / 2 ^ 47))
    (herr : |(Dv : ℝ) * 2 ^ ((ip : ℤ) - 2048 - 128) / 2 - s| ≤ s / 2 ^ 118)
    (hfar : ∀ w : Binary64, Fin64 w → s / 2 ^ 118 < |val w - s|) :
    TruncOK (ExecFloat.Binary.ofNatBits
      ((Mathri.Atan.arcOutZ (Dv * 2 ^ 61) false + (ip - 2048) * 2 ^ 52) % 2 ^ 64) : Binary64) s := by
  set k : ℤ := ((ip - 2048 : ℕ) : ℤ) with hkd
  have hk0 : 0 ≤ k := by positivity
  have hK0 : (0 : ℝ) < 2 ^ k := two_zpow_pos k
  have hKi : (2 : ℝ) ^ k * 2 ^ (-k) = 1 := by rw [← zpow_add₀ (by norm_num)]; simp
  set s' := s * 2 ^ (-k) with hs'd
  have hKi0 : (0 : ℝ) < 2 ^ (-k) := two_zpow_pos (-k)
  have hs's : s' * 2 ^ k = s := by rw [hs'd, mul_assoc, mul_comm ((2 : ℝ) ^ (-k)), hKi, mul_one]
  have hs'0 : 0 < s' := mul_pos hs0 hKi0
  -- `D/2^129` near `s'`
  have hc : (Dv : ℝ) * 2 ^ ((ip : ℤ) - 2048 - 128) / 2 = (Dv : ℝ) / 2 ^ 129 * 2 ^ k := by
    rw [show ((ip : ℤ) - 2048 - 128) = k - 128 by rw [hkd]; push_cast [hip1]; ring,
      zpow_sub₀ (by norm_num)]
    norm_num; field_simp; ring
  have hV : (((Dv * 2 ^ 61 : ℕ) : ℝ)) / 2 ^ 190 = (Dv : ℝ) / 2 ^ 129 := by
    push_cast; field_simp; norm_num
  have herr' : |(((Dv * 2 ^ 61 : ℕ) : ℝ)) / 2 ^ 190 - s'| ≤ s' / 2 ^ 118 := by
    rw [hV]
    have e : (Dv : ℝ) / 2 ^ 129 - s' = ((Dv : ℝ) * 2 ^ ((ip : ℤ) - 2048 - 128) / 2 - s) * 2 ^ (-k) := by
      rw [hc, hs'd, sub_mul, mul_assoc, hKi, mul_one]
    rw [e, abs_mul, abs_of_pos hKi0]
    calc _ ≤ s / 2 ^ 118 * 2 ^ (-k) := mul_le_mul_of_nonneg_right herr hKi0.le
      _ = s' / 2 ^ 118 := by rw [hs'd]; ring
  clear_value s'
  have hT1 : (1 : ℝ) / 32 ≤ (Dv : ℝ) / 2 ^ 129 := by
    rw [le_div_iff₀ (by positivity)]
    have : ((2 ^ 124 : ℕ) : ℝ) ≤ Dv := by exact_mod_cast hD1
    push_cast at this; linarith only [this]
  have hT2 : (Dv : ℝ) / 2 ^ 129 < 1 := by
    rw [div_lt_one (by positivity)]
    exact_mod_cast hD2
  have he' := abs_le.1 herr'
  rw [hV] at he'
  have hs'1 : 1 / 64 ≤ s' := by linarith only [he'.2, hT1, hs'0]
  -- the far side, scaled
  have hfar' : ∀ w : Binary64, Fin64 w → s' / 2 ^ 118 < |val w - s'| := by
    intro w fw
    by_contra hn
    rw [not_lt] at hn
    have hn' := abs_le.1 hn
    have hw1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ val w := by
      have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 128 := by
        rw [show (1 : ℝ) / 128 = 2 ^ (-7 : ℤ) by norm_num]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have h7 : s' / 2 ^ 118 ≤ s' / 2 := div_le_div_of_nonneg_left hs'0.le (by norm_num) (by norm_num)
      exact this.trans (by linarith only [hn'.1, hs'1, h7])
    have hw2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ val w * 2 ^ k := le_trans hw1 (le_mul_of_one_le_right
      (by linarith only [hw1, two_zpow_pos (-1022 : ℤ)]) (one_le_zpow₀ (by norm_num) hk0))
    have hwk : val w * 2 ^ k ≤ s * (1 + 1 / 2 ^ 118) := by
      have := mul_le_mul_of_nonneg_right (show val w ≤ s' * (1 + 1 / 2 ^ 118) by linarith only [hn'.2])
        hK0.le
      rw [mul_right_comm, hs's] at this; exact this
    have hw3 : val w * 2 ^ k < 2 ^ (1024 : ℤ) := by
      have hz : (0 : ℝ) < 2 ^ (1024 : ℤ) := by positivity
      nlinarith only [hwk, hs1, hz, hs0]
    obtain ⟨f2, v2⟩ := scale_word fw k hw1 hw2 hw3
    have := hfar _ f2
    rw [v2, ← hs's, ← sub_mul, abs_mul, abs_of_pos hK0] at this
    have h2 := mul_le_mul_of_nonneg_right hn hK0.le
    rw [div_mul_eq_mul_div] at h2
    linarith only [this, h2]
  have hB : s' / 2 ^ 118 < s' := by linarith only [hs'0]
  have hV1 : 2 ^ 134 ≤ Dv * 2 ^ 61 := by
    calc 2 ^ 134 ≤ 2 ^ 124 * 2 ^ 61 := by norm_num
      _ ≤ Dv * 2 ^ 61 := Nat.mul_le_mul_right _ hD1
  have hV2 : Dv * 2 ^ 61 < 2 ^ 191 := by
    calc Dv * 2 ^ 61 < 2 ^ 129 * 2 ^ 61 := Nat.mul_lt_mul_of_pos_right hD2 (by positivity)
      _ ≤ 2 ^ 191 := by norm_num
  have t0 := arcOutZ_trunc hV1 hV2 hs'0 herr' hB hfar'
  -- `c ≥ 2^-50`
  obtain ⟨fE, vE⟩ := wE50_spec
  have hcE := truncOK_abs_ge t0 fE (by
    rw [vE, abs_of_pos hs'0, abs_of_pos (show (0 : ℝ) < 1 / 2 ^ 50 by norm_num)]; linarith only [hs'1])
  have hc0 : 0 < val (ExecFloat.Binary.ofNatBits (Mathri.Atan.arcOutZ (Dv * 2 ^ 61) false) : Binary64) := by
    have := t0.2.1
    by_contra hn; rw [not_lt] at hn; nlinarith only [this, hn, hs'0]
  have hc : (2 : ℝ) ^ (-1022 : ℤ) ≤
      val (ExecFloat.Binary.ofNatBits (Mathri.Atan.arcOutZ (Dv * 2 ^ 61) false) : Binary64) := by
    rw [vE, abs_of_pos (show (0 : ℝ) < 1 / 2 ^ 50 by norm_num), abs_of_pos hc0] at hcE
    have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 50 := by
      rw [show (1 : ℝ) / 2 ^ 50 = 2 ^ (-50 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact this.trans hcE
  have t1 := truncOK_scale t0 hc hk0 (by
    rw [hs's]; have : (0 : ℝ) < 2 ^ (1024 : ℤ) := by positivity
    nlinarith only [hs1, this])
  rw [hs's, hkd, shAccB_word _ _ (Mathri.Atan.arcOutZ_lt (by omega) (by omega) false)] at t1
  exact t1

end Mathri.Sinh
