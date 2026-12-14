/-
The fast paths of the binary64 `tanh_in` end in the last step of `Mathri.Sinh.zStepW` on a pair
`(h, l)` within `2^-57·T` of `T = tanh a`, `|l| ≤ 2^-6·T`, `T ∈ [2^-28, 1]` (the bounds of
`mathri_tanh_cr`'s Ziv test, `Mathri.Sinh.thCR_ziv`), with the width `RN(h·2^-56)` of that test
(`zStepTh_ok`).

The polynomial path on `2^-27 ≤ a < 1/8` (`thPolyIn`): the pair `(a, a·(z·h₃))` of
`mathri_tanh_cr`'s (`Mathri.Sinh.thPolyCRF`), with the bounds of `Mathri.Sinh.thPolyCR_spec`
(`thPolyL_pair`, on `Mathri.Sinh.thCR_polyR`).
-/
module

public import Mathri.Sinh.F64.IN.Near
public import Mathri.Sinh.F64.TanhPoly
public import Mathri.Sinh.F64.CR.FastFn
import Mathri.Sinh.F64.CR.TanhFastPoly
import Mathri.Sinh.F64.CR.TanhZiv
import Mathri.Exp2.F64.CR.Fast
import Mathri.Real.Tanh

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp2 Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- **The last step of `tanh_in`'s fast paths**: on a pair `(h, l)` within `2^-57·T` of
`T ∈ [2^-28, 1]`, `|l| ≤ 2^-6·T`, with the width `RN(h·2^-56)`, a strict truncation of `T` or not
finite. -/
theorem zStepTh_ok {h l : Binary64} {T : ℝ} (fh : Fin64 h) (fl : Fin64 l)
    (hy : |val h + val l - T| ≤ T / 2 ^ 57) (hl : |val l| ≤ T / 2 ^ 6) (hT0 : 1 / 2 ^ 28 ≤ T)
    (hT1 : T ≤ 1) :
    ¬ Fin64 (zStepW (h * d64 wE56) h l) ∨ TruncOK (zStepW (h * d64 wE56) h l) T := by
  have hT : 0 < T := lt_of_lt_of_le (by norm_num) hT0
  have hy' := abs_le.1 hy
  have hl' := abs_le.1 hl
  have hh0 : T * (1 - 1 / 2 ^ 5) ≤ val h := by linarith only [hy'.1, hl'.2, hT]
  have hh1 : val h ≤ 2 := by linarith only [hy'.2, hl'.1, hT1, hT]
  have hhp : 0 < val h := by linarith only [hh0, hT]
  obtain ⟨fE, vE⟩ := wE56_spec
  have fW : Fin64 (h * d64 wE56) := mul_fin fh fE (le_2_1023' (by
    rw [vE, abs_mul, abs_of_pos hhp]; norm_num; linarith only [hh1]))
  have ee : |val (h * d64 wE56) - val h * (1 / 2 ^ 56)| ≤ u * |val h * (1 / 2 ^ 56)| + η := by
    rw [mul_val fW, vE]; exact roundAt_err _
  rw [u_val, abs_of_pos (mul_pos hhp (by norm_num))] at ee
  have ve := (abs_le.1 ee).1
  have hη := η_le
  have hηT : η ≤ T / 2 ^ 200 := by linarith only [hη, hT0]
  have hW0 : 0 ≤ val (h * d64 wE56) := by linarith only [ve, hh0, hηT, hT]
  refine zStepW_ok fh fl fW (s := T) (B := T / 2 ^ 57) (by rw [abs_of_pos hT]; linarith only [hT])
    ?_ hy (by rw [abs_of_pos hT]; linarith only [hl, hT]) (by rw [abs_of_pos hT]; linarith only [hT0])
    (by rw [abs_of_pos hT]; linarith only [hT1])
  rw [abs_of_nonneg hW0]
  linarith only [ve, hh0, hηT, hT, hT0]

/-- The low part `a·(z·h₃)` of the polynomial path's pair, on `a`. -/
noncomputable def thPolyLIn (a : Binary64) : Binary64 :=
  let z := a * a
  let h13 := ExecFloat.Binary.fma z (d64 wTC15) (d64 wTC13)
  let h11 := ExecFloat.Binary.fma z h13 (d64 wTC11)
  let h9 := ExecFloat.Binary.fma z h11 (d64 wTC9)
  let h7 := ExecFloat.Binary.fma z h9 (d64 wTC7)
  let h5 := ExecFloat.Binary.fma z h7 (d64 wTC5)
  let h3 := ExecFloat.Binary.fma z h5 (d64 wTC3)
  a * (z * h3)

/-- The polynomial fast path of `tanh_in`, on `a`. -/
noncomputable def thPolyIn (a : Binary64) : Binary64 :=
  zStepW (a * d64 wE56) a (thPolyLIn a)

set_option maxRecDepth 10000 in
/-- **The pair of the polynomial path** on `2^-27 ≤ a < 1/8`, as in `Mathri.Sinh.thPolyCR_spec`. -/
theorem thPolyL_pair {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ^ 27 ≤ val a) (h1 : val a < 1 / 8) :
    Fin64 (thPolyLIn a) ∧ |val a + val (thPolyLIn a) - Real.tanh (val a)| ≤ Real.tanh (val a) / 2 ^ 57 ∧
      |val (thPolyLIn a)| ≤ Real.tanh (val a) / 2 ^ 6 ∧ 1 / 2 ^ 28 ≤ Real.tanh (val a) ∧
      Real.tanh (val a) ≤ 1 := by
  have ha0 : 0 < val a := lt_of_lt_of_le (by norm_num) h0
  have aa : |val a| ≤ 1 / 8 := by rw [abs_of_pos ha0]; exact h1.le
  set s := val a ^ 2 with hsd
  have hs0 : 1 / 2 ^ 54 ≤ s := by
    have : (1 / 2 ^ 27 : ℝ) ^ 2 ≤ val a ^ 2 := pow_le_pow_left₀ (by norm_num) h0 2
    rw [hsd]; norm_num at this ⊢; linarith only [this]
  have hs1 : s ≤ 1 / 64 := by rw [hsd]; nlinarith only [ha0, h1]
  have hsp : 0 ≤ s := le_trans (by norm_num) hs0
  -- `z`
  obtain ⟨fz, ez, -⟩ := rn_mul fa fa aa aa (by norm_num)
  have ez' := weaken_η ez
  rw [← sq, ← hsd] at ez'
  have hz : |val (a * a) - s| ≤ s / 2 ^ 52 := by
    rw [abs_of_nonneg hsp] at ez'
    have := abs_le.1 ez'
    rw [abs_le]; constructor <;> linarith only [this.1, this.2, hs0]
  have az : |val (a * a)| ≤ 1 := by
    have := abs_le.1 hz; rw [abs_le]; constructor <;> linarith only [this.1, this.2, hs1, hsp]
  obtain ⟨f3, v3⟩ := tc3
  obtain ⟨f5, v5⟩ := tc5
  obtain ⟨f7, v7⟩ := tc7
  obtain ⟨f9, v9⟩ := tc9
  obtain ⟨f11, v11⟩ := tc11
  obtain ⟨f13, v13⟩ := tc13
  obtain ⟨f15, v15⟩ := tc15
  have c3 : |val (d64 wTC3)| ≤ 34 / 100 := by
    rw [v3, abs_le]; constructor <;> norm_num
  have c5 : |val (d64 wTC5)| ≤ 34 / 100 := by
    rw [v5, abs_le]; constructor <;> norm_num
  have c7 : |val (d64 wTC7)| ≤ 34 / 100 := by
    rw [v7, abs_le]; constructor <;> norm_num
  have c9 : |val (d64 wTC9)| ≤ 34 / 100 := by
    rw [v9, abs_le]; constructor <;> norm_num
  have c11 : |val (d64 wTC11)| ≤ 34 / 100 := by
    rw [v11, abs_le]; constructor <;> norm_num
  have c13 : |val (d64 wTC13)| ≤ 34 / 100 := by
    rw [v13, abs_le]; constructor <;> norm_num
  have c15 : |val (d64 wTC15)| ≤ 34 / 100 := by
    rw [v15, abs_le]; constructor <;> norm_num
  have a1 : ∀ c : ℝ, |c| ≤ 34 / 100 → |c| ≤ 1 := fun c h => h.trans (by norm_num)
  have a15 : |val (d64 wTC15) - val (d64 wTC15)| ≤ 1 / 2 ^ 51 := by simp
  -- Horner
  simp only [thPolyLIn]
  obtain ⟨g13, e13, -⟩ := rn_fma fz f15 f13 az (a1 _ c15) (a1 _ c13) (by norm_num)
  obtain ⟨d13, b13, a13⟩ := th_step hz hsp hs1 a15 (c15.trans (by norm_num)) c13 (weaken_η e13)
  obtain ⟨g11, e11, -⟩ := rn_fma fz g13 f11 az a13 (a1 _ c11) (by norm_num)
  obtain ⟨d11, b11, a11⟩ := th_step hz hsp hs1 d13 b13 c11 (weaken_η e11)
  obtain ⟨g9, e9, -⟩ := rn_fma fz g11 f9 az a11 (a1 _ c9) (by norm_num)
  obtain ⟨d9, b9, a9⟩ := th_step hz hsp hs1 d11 b11 c9 (weaken_η e9)
  obtain ⟨g7, e7, -⟩ := rn_fma fz g9 f7 az a9 (a1 _ c7) (by norm_num)
  obtain ⟨d7, b7, a7⟩ := th_step hz hsp hs1 d9 b9 c7 (weaken_η e7)
  obtain ⟨g5, e5, -⟩ := rn_fma fz g7 f5 az a7 (a1 _ c5) (by norm_num)
  obtain ⟨d5, b5, a5⟩ := th_step hz hsp hs1 d7 b7 c5 (weaken_η e5)
  obtain ⟨g3, e3, -⟩ := rn_fma fz g5 f3 az a5 (a1 _ c3) (by norm_num)
  obtain ⟨-, -, a3⟩ := th_step hz hsp hs1 d5 b5 c3 (weaken_η e3)
  obtain ⟨gw, ew, aw⟩ := rn_mul fz g3 az a3 (by norm_num)
  obtain ⟨gl, el, -⟩ := rn_mul fa gw aa (B := 3) (by linarith only [aw]) (by norm_num)
  have e3' := weaken_η e3
  rw [v3] at e3'
  -- `tanh a` against the exact polynomial
  have hp : |val a * (1 + val a ^ 2 * thP (val a ^ 2))| ≤ 1 := by
    have hP := abs_le.1 (thP_small (sq_nonneg (val a)) (by rw [← hsd]; exact hs1))
    rw [abs_mul, abs_of_pos ha0]
    have : |1 + val a ^ 2 * thP (val a ^ 2)| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith only [hP.1, hP.2, hs1, hsp, hsd]
    nlinarith only [this, ha0, h1, abs_nonneg (1 + val a ^ 2 * thP (val a ^ 2))]
  have g := tanh_poly_hb thR ha0.le h1.le hp (by
      rw [show val a * expSd (val a ^ 2) - val a * (1 + val a ^ 2 * thP (val a ^ 2)) *
        expCs (val a ^ 2) = val a * (expSd (val a ^ 2) - (1 + val a ^ 2 * thP (val a ^ 2)) *
        expCs (val a ^ 2)) by ring, thR_eq]
      ring) thR_abs
  rw [← hsd] at g
  have hP : -6004799503160661 / 2 ^ 54 + s * (val (d64 wTC5) + s * (val (d64 wTC7) +
      s * (val (d64 wTC9) + s * (val (d64 wTC11) + s * (val (d64 wTC13) + s * val (d64 wTC15)))))) =
      thP s := by
    rw [v5, v7, v9, v11, v13, v15, thP]
  rw [← hP] at g
  push_cast at g
  have key := thCR_polyR h0 h1 hsd ez' d5 b5 e3' (weaken_η ew) (weaken_η el) g
  exact ⟨gl, key⟩

/-- **The polynomial fast path of `tanh_in`** on `2^-27 ≤ a < 1/8`: a strict truncation of
`tanh a`, or not finite. -/
theorem thPolyIn_spec {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ^ 27 ≤ val a) (h1 : val a < 1 / 8) :
    ¬ Fin64 (thPolyIn a) ∨ TruncOK (thPolyIn a) (Real.tanh (val a)) := by
  obtain ⟨fl, k1, k2, k3, k4⟩ := thPolyL_pair fa h0 h1
  exact zStepTh_ok fa fl k1 k2 k3 k4

end Mathri.Sinh
