/-
The fast path of the interval binary64 powers: with the kernel of `exp2` on `th` and `pow_cr`'s
`fl'` (`th' + fl'` within `δ` of `T = 2^(X - ie)`), when the test `RN(th'·E) < |d|` passes
(`E = pcWid th ≥ 2^-63`, `δ ≤ E·T/2`), the word of `y' = RN(th' + fl')` scaled by `2^ie`, less one
for a negative `d`, encloses `2^X` (`pcFastIn_gen`).

As for `exp2_in` (`Mathri.Exp2.e64InFast_encl`): `th' - y'` is exact (Sterbenz), so `d = RN(D)`,
`D = th' + fl' - y'`, and a nonzero `d` has the sign of `D`. Past the test `|D| > δ`, so `T` is
nearer to `th' + fl'` than `y'` is, and `Mathri.F64.enclX_near` gives the ends.
-/
module

public import Mathri.Pow.F64.IN.Fn
public import Mathri.F64.EndsX
import Mathri.Pow.F64.CR.Ziv
import Mathri.Pow.F64.CR.Fast
import Mathri.Pow.F64.P0.Spec
import Mathri.Pow.F64.Err
import Mathri.Pow.F64.Core
import Mathri.Pow.F64.Kernel
import Mathri.Pow.F64.Ops
import Mathri.Exp2.F64.IN.Fast
import Mathri.F64.Abs
import Mathri.F64.FastSum
import Mathri.F64.Scale
import Mathri.F64.Bits
import Mathri.F64.Ends
import Mathri.F64.Err
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `2^X` from `X = -1021 - 2^-30` up. -/
theorem two_rpow_lo {X : ℝ} (h : -1021 - 1 / 2 ^ 30 ≤ X) :
    (2 : ℝ) ^ (-1021 : ℤ) * (1 - 1 / 2 ^ 30) ≤ 2 ^ X := by
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl1 : Real.log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num); linarith only [this]
  have he : 1 - 1 / 2 ^ 30 ≤ (2 : ℝ) ^ (-(1 / 2 ^ 30 : ℝ)) := by
    rw [Mathri.Real.two_rpow_eq]
    have := Real.add_one_le_exp (-(1 / 2 ^ 30 : ℝ) * Real.log 2)
    nlinarith only [this, hl0, hl1]
  calc (2 : ℝ) ^ (-1021 : ℤ) * (1 - 1 / 2 ^ 30) ≤ 2 ^ (-1021 : ℤ) * 2 ^ (-(1 / 2 ^ 30 : ℝ)) :=
        mul_le_mul_of_nonneg_left he (by positivity)
    _ = 2 ^ ((-1021 : ℝ) + -(1 / 2 ^ 30)) := by
        rw [Mathri.Real.two_rpow_add, show (-1021 : ℝ) = ((-1021 : ℤ) : ℝ) by norm_num,
          Mathri.Real.two_rpow_int]
    _ ≤ 2 ^ X := Mathri.Real.two_rpow_le (by linarith only [h])

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- **The test encloses `2^X` strictly**, for `th`, `fl` within `W·T/2` of `T = 2^(X - ie)`,
`|fl| ≤ T/2^11` and a width `2^-63 ≤ W ≤ 2^-40`. -/
theorem inFast_encl {th fl Wd : Binary64} {sb : BitVec 64} {X : ℝ} {ie : ℤ}
    (h1 : X - 1 + 1 / 16384 ≤ ie) (h2 : ie ≤ X + 1 / 4096)
    (hsb : (sb >>> 12) <<< 52 = BitVec.ofInt 64 (ie * 2 ^ 52)) (fth : Fin64 th) (ffl : Fin64 fl)
    (fW : Fin64 Wd) (hW1 : 1 / 2 ^ 63 ≤ val Wd) (hW2 : val Wd ≤ 1 / 2 ^ 40)
    (herr : |val th + val fl - (2 : ℝ) ^ (X - ie)| ≤ val Wd * (2 : ℝ) ^ (X - ie) / 2)
    (hfl : |val fl| ≤ (2 : ℝ) ^ (X - ie) / 2 ^ 11)
    (hlo : -1021 - 1 / 2 ^ 30 ≤ X) (hhi : X ≤ 1024 - 1 / 2 ^ 30)
    (ht : th * Wd < absF (th - (th + fl) + fl)) :
    EnclX (endsF (scaleF (th + fl) sb)
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (th - (th + fl) + fl)))).1
      (endsF (scaleF (th + fl) sb)
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (th - (th + fl) + fl)))).2
      ((2 : ℝ) ^ X) ∧ Fin64 (th - (th + fl) + fl) ∧ val (th - (th + fl) + fl) ≠ 0 ∧
      Fin64 (scaleF (th + fl) sb) ∧
      0 < val (scaleF (th + fl) sb) := by
  obtain ⟨hT1, hT2, hX⟩ := e64T h1 h2
  set T := (2 : ℝ) ^ (X - ie) with hTd
  set TH := val th with hTH
  set FL := val fl with hFL
  set Wv := val Wd with hWv
  have hu := u_val
  have hη := η_le
  have hη0 : (0 : ℝ) ≤ η := by positivity
  have hT0 : 0 < T := by linarith only [hT1]
  -- `δ = W·T/2 ≤ T/2^41`
  have hδ : Wv * T / 2 ≤ T / 2 ^ 41 := by
    have := mul_le_mul_of_nonneg_right hW2 hT0.le
    linarith only [this]
  have hP : 1 / 2 ^ 64 ≤ Wv * T := by
    have := mul_le_mul hW1 hT1 (by norm_num) (by linarith only [hW1])
    linarith only [this]
  obtain ⟨he1, he2⟩ := abs_le.1 herr
  obtain ⟨hf1, hf2⟩ := abs_le.1 hfl
  -- `y = RN(v)`
  have fy : Fin64 (th + fl) := add_fin fth ffl (le_2_1023 (by
    rw [abs_le]; constructor <;> linarith only [he1, he2, hT1, hT2, hδ]))
  have vy : val (th + fl) = Model.roundAt fmt (TH + FL) := add_val fy
  set Y := val (th + fl) with hYd
  have ey := roundAt_err (TH + FL)
  rw [← vy, hu] at ey
  obtain ⟨ey1, ey2⟩ := abs_le.1 ey
  have hv1 : T / 2 ≤ TH + FL := by linarith only [he1, hT1, hδ]
  have hv2 : TH + FL ≤ 2 * T := by linarith only [he2, hT1, hδ]
  have hav : |TH + FL| ≤ 4 := by rw [abs_le]; constructor <;> linarith only [hv1, hv2, hT1, hT2]
  have hY1 : Y ≤ TH + FL + (4 / 2 ^ 53 + η) := by
    have := abs_nonneg (TH + FL); linarith only [ey2, hav, this]
  have hY2 : TH + FL - (4 / 2 ^ 53 + η) ≤ Y := by
    have := abs_nonneg (TH + FL); linarith only [ey1, hav, this]
  -- `th - y` is exact
  have hTHb1 : T - T / 2 ^ 11 - T / 2 ^ 41 ≤ TH := by linarith only [he1, hf2, hδ]
  have hTHb2 : TH ≤ T + T / 2 ^ 11 + T / 2 ^ 41 := by linarith only [he2, hf1, hδ]
  have fd1 : Fin64 (th - (th + fl)) := sub_fin fth fy (le_2_1023 (by
    rw [abs_le]; constructor <;> linarith only [hTHb1, hTHb2, hY1, hY2, hT1, hT2, hf1, hf2, hη]))
  have vd1 : val (th - (th + fl)) = TH - Y := by
    rw [sub_val fd1]
    exact sterbenz (onGrid_val fth) (onGrid_val fy)
      (by linarith only [hTHb1, hTHb2, hY1, hY2, hT1, hT2, hf1, hf2, hη])
      (by linarith only [hTHb1, hTHb2, hY1, hY2, hT1, hT2, hf1, hf2, hη])
  -- `d = RN(D)`, `D = v - y`
  set D := TH + FL - Y with hDd
  have fd : Fin64 (th - (th + fl) + fl) := add_fin fd1 ffl (le_2_1023 (by
    rw [vd1, abs_le]; constructor <;> linarith only [hY1, hY2, hT1, hT2, hf1, hf2, hη]))
  have vd : val (th - (th + fl) + fl) = Model.roundAt fmt D := by
    rw [add_val fd, vd1]; congr 1; rw [hDd]; ring
  set dd := th - (th + fl) + fl with hdd
  -- the test
  have hTH0 : 0 < TH := by linarith only [hTHb1, hT1]
  have hW0 : 0 < Wv := by linarith only [hW1]
  have hPW : (1 - 1 / 2 ^ 10) * (Wv * T) ≤ TH * Wv := by
    have := mul_le_mul_of_nonneg_right (show T * (1 - 1 / 2 ^ 10) ≤ TH by linarith only [hTHb1, hT1])
      hW0.le
    linarith only [this]
  have hPW2 : TH * Wv ≤ 2 * T * Wv := mul_le_mul_of_nonneg_right (by linarith only [hTHb2, hT1]) hW0.le
  have fthE : Fin64 (th * Wd) := mul_fin fth fW (le_2_1023 (by
    rw [abs_of_pos (mul_pos hTH0 hW0)]
    have : 2 * T * Wv ≤ 2 * 2 * (1 / 2 ^ 40) := by
      have := mul_le_mul (show 2 * T ≤ 2 * 2 by linarith only [hT2]) hW2 hW0.le (by norm_num)
      linarith only [this]
    linarith only [hPW2, this]))
  have ethE := roundAt_err (TH * Wv)
  rw [← mul_val fthE, hu, abs_of_pos (mul_pos hTH0 hW0)] at ethE
  obtain ⟨ethE1, -⟩ := abs_le.1 ethE
  obtain ⟨fa, va⟩ := absF_spec fd
  rw [lt_iff fthE fa, va, vd] at ht
  -- `|D| > δ`
  have ed := roundAt_err D
  rw [hu] at ed
  have hD : Wv * T / 2 < |D| := by
    have h3 := abs_sub_abs_le_abs_sub (Model.roundAt fmt D) D
    have h4 : |Model.roundAt fmt D| ≤ (1 + 1 / 2 ^ 53) * |D| + η := by linarith only [h3, ed]
    have h5 : TH * Wv * (1 - 1 / 2 ^ 53) - η < (1 + 1 / 2 ^ 53) * |D| + η := by
      linarith only [ht, h4, ethE1]
    by_contra hc
    rw [not_lt] at hc
    have h6 : (1 + 1 / 2 ^ 53) * |D| ≤ (1 + 1 / 2 ^ 53) * (Wv * T / 2) :=
      mul_le_mul_of_nonneg_left hc (by norm_num)
    linarith only [h5, h6, hPW, hP, hη]
  -- the sign of `d`
  have hd0 : val dd ≠ 0 := by
    intro h0
    rw [vd] at h0
    rw [h0, abs_zero] at ht
    linarith only [ht, ethE1, hPW, hP, hη]
  have sgn_p : 0 < val dd → 0 < D := by
    intro hp
    by_contra hc
    rw [not_lt] at hc
    have := Model.roundAt_mono fmt hc
    rw [roundAt_of_onGrid onGrid_zero, ← vd] at this
    linarith only [this, hp]
  have sgn_n : val dd < 0 → D < 0 := by
    intro hn
    by_contra hc
    rw [not_lt] at hc
    have := Model.roundAt_mono fmt hc
    rw [roundAt_of_onGrid onGrid_zero, ← vd] at this
    linarith only [this, hn]
  -- the scaling
  have h2e := two_zpow_pos ie
  have h2X1 : (2 : ℝ) ^ (-1021 : ℤ) * (1 - 1 / 2 ^ 30) ≤ T * 2 ^ ie := by rw [← hX]; exact two_rpow_lo hlo
  have h2X2 : T * 2 ^ ie ≤ 2 ^ (1024 : ℤ) * (1 - 1 / 2 ^ 33) := by
    rw [← hX]
    calc (2 : ℝ) ^ X ≤ 2 ^ ((1024 : ℝ) + -(1 / 2 ^ 30)) := Mathri.Real.two_rpow_le (by linarith only [hhi])
      _ = 2 ^ (1024 : ℝ) * 2 ^ (-(1 / 2 ^ 30 : ℝ)) := Mathri.Real.two_rpow_add _ _
      _ ≤ 2 ^ (1024 : ℝ) * (1 - 1 / 2 ^ 33) := mul_le_mul_of_nonneg_left (two_rpow_neg_le 30) (by positivity)
      _ = 2 ^ (1024 : ℤ) * (1 - 1 / 2 ^ 33) := by
          rw [show (1024 : ℝ) = ((1024 : ℤ) : ℝ) by norm_num, Mathri.Real.two_rpow_int]
  have hm21 : (2 : ℝ) ^ (-1022 : ℤ) * 2 = 2 ^ (-1021 : ℤ) := by
    rw [← zpow_add_one₀ (by norm_num)]; norm_num
  have hm2pos := two_zpow_pos (-1022)
  have hY0 : 1 / 8 ≤ Y := by linarith only [hY2, hv1, hT1, hη]
  have hYT1 : T * (1 - 1 / 2 ^ 10) ≤ Y := by linarith only [hY2, he1, hT1, hη, hf1, hf2, hδ]
  have hYT2 : Y ≤ T * (1 + 1 / 2 ^ 40) := by linarith only [hY1, he2, hT1, hη, hδ]
  have hvT1 : T * (1 - 1 / 2 ^ 10) ≤ TH + FL := by linarith only [he1, hT1, hδ]
  have hM : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-1021 : ℤ) * (1 - 1 / 2 ^ 30) * (1 - 1 / 2 ^ 10) := by
    rw [← hm21]; nlinarith only [hm2pos]
  have hTK : 2 ^ (-1021 : ℤ) * (1 - 1 / 2 ^ 30) * (1 - 1 / 2 ^ 10) ≤ T * (1 - 1 / 2 ^ 10) * 2 ^ ie := by
    have := mul_le_mul_of_nonneg_right h2X1 (show (0 : ℝ) ≤ 1 - 1 / 2 ^ 10 by norm_num)
    linarith only [this, show T * 2 ^ ie * (1 - 1 / 2 ^ 10) = T * (1 - 1 / 2 ^ 10) * 2 ^ ie by ring]
  have hyk1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ Y * 2 ^ ie :=
    hM.trans (hTK.trans (mul_le_mul_of_nonneg_right hYT1 h2e.le))
  have hyk2 : Y * 2 ^ ie < 2 ^ (1024 : ℤ) := by
    have := mul_le_mul_of_nonneg_right hYT2 h2e.le
    have h1024 := two_zpow_pos 1024
    have h3 := mul_le_mul_of_nonneg_right h2X2 (by norm_num : (0 : ℝ) ≤ 1 + 1 / 2 ^ 40)
    generalize (2 : ℝ) ^ (1024 : ℤ) = P at h3 h1024 ⊢
    generalize (2 : ℝ) ^ ie = K at this h3
    nlinarith only [this, h3, h1024]
  have hm4 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 8 := by
    rw [show (1 : ℝ) / 8 = 2 ^ (-3 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fc, vc⟩ := scale_word fy ie (le_trans hm4 (by rw [← hYd]; exact hY0)) hyk1 hyk2
  have hsc : scaleF (th + fl) sb = ExecFloat.Binary.ofNatBits (BitVec.ofNat 64
      (ExecFloat.Binary.toNatBits (th + fl)) + BitVec.ofInt 64 (ie * 2 ^ 52)).toNat := by
    rw [scaleF, hsb]
  rw [hsc]
  set c := (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (th + fl)) +
    BitVec.ofInt 64 (ie * 2 ^ 52)).toNat : Binary64)
  -- `c = RN(v·2^ie)`
  have hvk : (2 : ℝ) ^ (-1022 : ℤ) ≤ |(TH + FL) * 2 ^ ie| := by
    rw [abs_of_pos (mul_pos (by linarith only [hv1, hT1]) h2e)]
    exact hM.trans (hTK.trans (mul_le_mul_of_nonneg_right hvT1 h2e.le))
  have hrn : val c = Model.roundAt fmt ((TH + FL) * 2 ^ ie) := by
    have hv0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |TH + FL| := by
      rw [abs_of_pos (by linarith only [hv1, hT1])]; exact le_trans hm4 (by linarith only [hv1, hT1])
    rw [vc, roundAt_mul_two_zpow ie hv0 hvk, ← vy]
  have hc0 : 0 < val c := by rw [vc]; positivity
  have hh : (2 : ℝ) ^ (-1074 : ℤ) ≤ |(2 : ℝ) ^ X| := by
    rw [abs_of_pos (Real.rpow_pos_of_pos (by norm_num) X)]
    have h1 : (2 : ℝ) ^ (-1074 : ℤ) ≤ 2 ^ (-1022 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h3 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-1021 : ℤ) * (1 - 1 / 2 ^ 30) := by
      rw [← hm21]; nlinarith only [hm2pos]
    exact h1.trans (h3.trans (two_rpow_lo hlo))
  refine ⟨enclX_near (v := (TH + FL) * 2 ^ ie) fc hc0 (nearest_of_rn hrn) ?_ ?_ hh, fd, hd0, fc, hc0⟩
  · rw [vc, hX, show T * 2 ^ ie - (TH + FL) * 2 ^ ie = (T - (TH + FL)) * 2 ^ ie by ring,
      show (TH + FL) * 2 ^ ie - Y * 2 ^ ie = D * 2 ^ ie by rw [hDd]; ring, abs_mul, abs_mul,
      abs_of_pos h2e]
    refine mul_lt_mul_of_pos_right ?_ h2e
    rw [abs_sub_comm]
    exact lt_of_le_of_lt herr hD
  · rw [vc, show (TH + FL) * 2 ^ ie - Y * 2 ^ ie = D * 2 ^ ie by rw [hDd]; ring]
    exact signW_bits fd (fun h => absurd h hd0) (fun h => mul_pos (sgn_p h) h2e)
      (fun h => mul_neg_of_neg_of_pos (sgn_n h) h2e)

/-! ## The word -/

set_option maxRecDepth 8000 in
/-- **The ends as one word**: around a positive finite `c` and a nonzero sign word `e`, the ends of
`endsF` are the word of `c` less the sign bit of `e`, and the next. -/
theorem inN_of_endsF {c : Binary64} {e : BitVec 64} {v : ℝ} (fc : Fin64 c) (c0 : 0 < val c)
    (he : e.toNat % 2 ^ 63 ≠ 0) (h : EnclX (endsF c e).1 (endsF c e).2 v) :
    InN64 (word64 c - (e >>> 63)).toNat v := by
  obtain ⟨w0, w1⟩ := word_pos fc c0
  have hW : (word64 c).toNat = ExecFloat.Binary.toNatBits c := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits c)).toNat < (0x7ff0000000000000#64).toNat := by
    rw [show BitVec.ofNat 64 (ExecFloat.Binary.toNatBits c) = word64 c from rfl, hW]; exact w1
  unfold endsF at h
  rw [ite_eq_left hlt] at h
  obtain ⟨-, s2, s3⟩ := steps e (e &&& 0x7fffffffffffffff#64) (and_mask e)
  have ha : (e &&& 0x7fffffffffffffff#64) ≠ 0 := by
    intro h0; apply he; rw [← and_mask e, h0]; rfl
  have hsh : (e >>> 63).toNat = e.toNat / 2 ^ 63 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have he64 := e.isLt
  by_cases hs : e < 0x8000000000000000#64
  · obtain ⟨d0, d1⟩ := s2 ha hs
    rw [d1, d0] at h
    have hs' : e.toNat < 2 ^ 63 := by rw [BitVec.lt_def] at hs; exact hs
    have hw : (word64 c - (e >>> 63)).toNat = ExecFloat.Binary.toNatBits c := by
      rw [BitVec.toNat_sub, hsh, hW]; omega
    rw [hw]
    have e1 : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits c) - (0 : BitVec 64)).toNat = ExecFloat.Binary.toNatBits c := by
      rw [show (0 : BitVec 64) = 0#64 from rfl, BitVec.sub_zero, BitVec.toNat_ofNat]; omega
    have e2 : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits c) + (1 : BitVec 64)).toNat = ExecFloat.Binary.toNatBits c + 1 :=
      word_add_one (by omega)
    rw [e1, e2] at h
    exact ⟨_, _, by unfold wMaxF; omega, .inl ⟨rfl, .inl rfl⟩, h⟩
  · obtain ⟨d0, d1⟩ := s3 ha hs
    rw [d1, d0] at h
    have hs' : 2 ^ 63 ≤ e.toNat := by rw [BitVec.lt_def] at hs; push Not at hs; exact hs
    have hw : (word64 c - (e >>> 63)).toNat = ExecFloat.Binary.toNatBits c - 1 := by
      rw [BitVec.toNat_sub, hsh, hW]
      have : e.toNat / 2 ^ 63 = 1 := by omega
      rw [this]; omega
    rw [hw]
    have e1 : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits c) - (1 : BitVec 64)).toNat = ExecFloat.Binary.toNatBits c - 1 :=
      word_sub_one w0 (by omega)
    have e2 : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits c) + (0 : BitVec 64)).toNat = ExecFloat.Binary.toNatBits c - 1 + 1 := by
      rw [show (0 : BitVec 64) = 0#64 from rfl, BitVec.add_zero, BitVec.toNat_ofNat]; omega
    rw [e1, e2] at h
    exact ⟨_, _, by unfold wMaxF; omega, .inl ⟨rfl, .inl rfl⟩, h⟩

/-! ## The fast path of `pow` -/

set_option maxRecDepth 10000 in
private theorem wZ_spec' : (Fin64 (d64 wZ63) ∧ val (d64 wZ63) = 1 / 2 ^ 63) ∧
    (Fin64 (d64 wZ62) ∧ val (d64 wZ62) = 1 / 2 ^ 62) := by
  have h1 := of_decodes (w := wZ63) (q := 1 / 2 ^ 63) (by decide +kernel)
  have h2 := of_decodes (w := wZ62) (q := 1 / 2 ^ 62) (by decide +kernel)
  exact ⟨⟨h1.1, by rw [h1.2]; norm_num⟩, ⟨h2.1, by rw [h2.2]; norm_num⟩⟩

/-- The width: `(|th|·2^-63 + 2^-62)·(1 - 3·2^-53) - 2^-199 ≤ E ≤ 2^-40`. -/
private theorem pcWid_spec' {nf : Bool} {th : Binary64} (fth : Fin64 th) (hth : |val th| ≤ 1024) :
    Fin64 (pcWid nf th) ∧
      (|val th| / 2 ^ 63 + 1 / 2 ^ 62) * (1 - 3 / 2 ^ 53) - 1 / 2 ^ 199 ≤ val (pcWid nf th) ∧
      val (pcWid nf th) ≤ 1 / 2 ^ 40 := by
  obtain ⟨⟨f63, v63⟩, ⟨f62, v62⟩⟩ := wZ_spec'
  have fa := abs_fin fth
  have va := val_abs fth
  obtain ⟨ff, he⟩ := pdMA_spec nf fa f63 f62 (by rw [va, abs_abs]; linarith only [hth])
    (by rw [v63]; norm_num) (by rw [v62]; norm_num)
  have hA : 0 ≤ |val th| * (1 / 2 ^ 63) := by positivity
  rw [va, v63, v62, abs_of_nonneg (show (0 : ℝ) ≤ |val th| * (1 / 2 ^ 63) + 1 / 2 ^ 62 by positivity),
    abs_of_nonneg hA] at he
  obtain ⟨e1, e2⟩ := abs_le.1 he
  have hb : |val th| * (1 / 2 ^ 63) ≤ 1024 * (1 / 2 ^ 63) := mul_le_mul_of_nonneg_right hth (by norm_num)
  refine ⟨ff, ?_, ?_⟩
  · have e : (|val th| / 2 ^ 63 + 1 / 2 ^ 62) = |val th| * (1 / 2 ^ 63) + 1 / 2 ^ 62 := by ring
    rw [e]
    unfold pcWid
    linarith only [e1, hA]
  · unfold pcWid
    linarith only [e2, hb, hA]

set_option maxRecDepth 100000 in
/-- **The fast path encloses `2^X` when its test passes**, for `-1021 ≤ th ≤ 1023`, on any `th`,
`tl` within `2^-39` and `37·2^-69·|X| + 2^-80` of the exponent `X`. -/
theorem pcFastIn_gen {nf : Bool} {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4)
    {th tl : Binary64} {X : ℝ} (fth : Fin64 th) (ftl : Fin64 tl) (hlo : -1021 ≤ val th)
    (hhi : val th ≤ 1023) (hthX : |X - val th| ≤ 1 / 2 ^ 39) (htl : |val tl| ≤ 4208 / 2 ^ 53)
    (het : |val th + val tl - X| ≤ 37 / 2 ^ 69 * |X| + 1 / 2 ^ 80)
    (ht : (pdEK nf E th).1 * pcWid nf th <
      absF ((pdEK nf E th).1 - ((pdEK nf E th).1 + pdFl nf E th tl) + pdFl nf E th tl)) :
    InN64 (word64 ((pdEK nf E th).1 + pdFl nf E th tl) + (((pdEK nf E th).2.2 >>> 12) <<< 52) -
      (word64 ((pdEK nf E th).1 - ((pdEK nf E th).1 + pdFl nf E th tl) + pdFl nf E th tl) >>> 63)).toNat
      ((2 : ℝ) ^ X) := by
  have hth : |val th| ≤ 1023 := abs_le.2 ⟨by linarith only [hlo], hhi⟩
  obtain ⟨ie, hi1, hi2, hsc, fk, ffl, hK, hfl⟩ := pdKer_spec (nf := nf) hE fth (by linarith only [hlo])
    (by linarith only [hhi]) ftl (htl.trans (by norm_num))
  obtain ⟨hX1, hX2⟩ := abs_le.1 hthX
  have hXa : |X| ≤ 1024 := abs_le.2 ⟨by linarith only [hX1, hlo], by linarith only [hX2, hhi]⟩
  set d := 37 / 2 ^ 69 * |X| + 1 / 2 ^ 80 with hdd
  have hd1 : d ≤ 1 / 2 ^ 40 := by
    have : 37 / 2 ^ 69 * |X| ≤ 37 / 2 ^ 69 * 1024 := mul_le_mul_of_nonneg_left hXa (by norm_num)
    linarith only [this, hdd]
  have hdX : |val th + val tl - X| ≤ d := by rw [hdd]; exact het
  have hie1 : X - 1 + 1 / 16384 ≤ ie := by linarith only [hi1, hX2]
  have hie2 : ie ≤ X + 1 / 4096 := by linarith only [hi2, hX1]
  obtain ⟨hT1, hT2, -⟩ := e64T hie1 hie2
  set T := (2 : ℝ) ^ (X - ie) with hTd
  set S := (2 : ℝ) ^ (val th + val tl - ie) with hSd
  have hA := pc_comp (A := val (pdEK nf E th).1 + val (pdFl nf E th tl)) hSd hTd hK hdX hd1
  have hd2 : d ≤ 1 / 2 ^ 53 := by
    have : 37 / 2 ^ 69 * |X| ≤ 37 / 2 ^ 69 * 1024 := mul_le_mul_of_nonneg_left hXa (by norm_num)
    linarith only [this, hdd]
  have hT0 : 0 ≤ T := by linarith only [hT1]
  have hAT : |val (pdEK nf E th).1 + val (pdFl nf E th tl) - T| ≤ T / 2 ^ 52 := by
    have := mul_le_mul_of_nonneg_right (show 56 / 2 ^ 69 + 7 / 10 * d ≤ 1 / 2 ^ 52 by
      linarith only [hd2]) hT0
    linarith only [this, hA]
  have hS0 : 0 ≤ S := by rw [hSd]; exact (Mathri.Real.two_rpow_pos _).le
  have hST : S ≤ T * (1 + 1 / 2 ^ 51) := by
    obtain ⟨k1, -⟩ := abs_le.1 hK
    obtain ⟨-, k2⟩ := abs_le.1 hAT
    linarith only [k1, k2, hT0, hS0]
  have hl : |val (pdFl nf E th tl)| ≤ T / 2 ^ 11 := by linarith only [hfl, hST, hT0]
  obtain ⟨fW, hW1, hW2⟩ := pcWid_spec' (nf := nf) fth (hth.trans (by norm_num))
  have hE1 : 1 / 2 ^ 63 ≤ val (pcWid nf th) := by
    have : 0 ≤ |val th| / 2 ^ 63 * (1 - 3 / 2 ^ 53) := by positivity
    linarith only [hW1, this]
  have hXth : |X| ≤ |val th| + 1 / 2 ^ 39 := by
    have := abs_sub_abs_le_abs_sub X (val th)
    linarith only [this, hthX]
  have hδ : (56 / 2 ^ 69 + 7 / 10 * d) * T ≤ val (pcWid nf th) * T / 2 := by
    have h1 : 56 / 2 ^ 69 + 7 / 10 * d ≤ val (pcWid nf th) / 2 := by
      rw [hdd]; linarith only [hW1, hXth, abs_nonneg (val th)]
    have := mul_le_mul_of_nonneg_right h1 hT0
    linarith only [this]
  obtain ⟨hen, hfd, hd0, fc, hc0⟩ := inFast_encl hie1 hie2 hsc fk ffl fW hE1 hW2 (hA.trans hδ) hl
    (by linarith only [hX1, hlo]) (by linarith only [hX2, hhi]) ht
  have hw := inN_of_endsF fc hc0 (by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _)]
    intro h0; exact hd0 ((val_word_sign _ hfd).2.2.2 h0)) hen
  have hcw : word64 (scaleF ((pdEK nf E th).1 + pdFl nf E th tl) (pdEK nf E th).2.2) =
      word64 ((pdEK nf E th).1 + pdFl nf E th tl) + (((pdEK nf E th).2.2 >>> 12) <<< 52) := by
    unfold scaleF; exact word64_ofW64 _
  rwa [hcw] at hw

set_option maxRecDepth 100000 in
/-- **The fast path encloses `|x|^y` when its test passes**, for `-1021 < th < 1023`. -/
theorem pcFastIn_spec {nf : Bool} {L : Mathri.Log2.L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : Mathri.Log2.L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4) {ax : BitVec 64} {y : Binary64}
    (hx : Fin64 (ofW64 ax)) (hpos : 0 < val (ofW64 ax)) (fy : Fin64 y) (hy : |val y| ≤ 2 ^ 64)
    (hlo : -1021 ≤ val (pdTh nf L ax y)) (hhi : val (pdTh nf L ax y) ≤ 1023) (acW : BitVec 64)
    (ht : (pdEK nf E (pdTh nf L ax y)).1 * pcWid nf (pdTh nf L ax y) <
      absF ((pdEK nf E (pdTh nf L ax y)).1 - ((pdEK nf E (pdTh nf L ax y)).1 +
        pdFl nf E (pdTh nf L ax y) (pdTl nf L ax y)) + pdFl nf E (pdTh nf L ax y) (pdTl nf L ax y))) :
    InN64 (pcFastInW nf E acW (pdTh nf L ax y) (pdTl nf L ax y)).toNat (val (ofW64 ax) ^ val y) := by
  rw [pd_rpow hpos]
  have hth : |val (pdTh nf L ax y)| ≤ 1023 := abs_le.2 ⟨by linarith only [hlo], hhi⟩
  obtain ⟨fth, hcr⟩ := pd_crude hL hx hpos fy hy
  obtain ⟨-, ftl, htl, het⟩ := pd_t hL hx hpos fy hy (hth.trans (by norm_num))
  unfold pcFastInW
  simp only
  rw [ite_eq_left (decide_eq_true ht)]
  refine pcFastIn_gen hE fth ftl hlo hhi ?_ (htl.trans (by norm_num)) (het.trans (by norm_num)) ht
  have : 1 / 2 ^ 50 * |val (pdTh nf L ax y)| ≤ 1 / 2 ^ 50 * 1023 := mul_le_mul_of_nonneg_left hth (by norm_num)
  linarith only [hcr, this]

end Mathri.Pow
