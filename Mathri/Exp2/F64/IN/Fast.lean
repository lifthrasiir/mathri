/-
The fast path of the binary64 `exp2_in` (and `exp_in`): around a kernel that keeps `E64KerOK` on
`2^X`, when its test `|d| > th·2^-62` passes, `c = RN(th + fl)·2^ie` and the word of `d` give a
strict enclosure of `2^X` (`e64InFast_encl`), with no table-maker's dilemma.

With `v = th + fl` within `δ = 44·2^-69·T` of `T = 2^(X - ie)`, `y = RN(v)` and
`D = v - y`: `th - y` is exact (Sterbenz), so `d = RN(D)`, and a nonzero `d` has the sign of `D`.
Past the test `|D| > δ`, so `T` is nearer to `v` than `y` is. Scaled by `2^ie` (from `-1021` up,
every value here is normal), `c` is a nearest binary64 to `v·2^ie`, and `Mathri.F64.enclX_near`
gives the ends: `2^X`, nearer to `v·2^ie` than `c` is, is no binary64.
-/
module

public import Mathri.Exp2.F64.IN.Fn
public import Mathri.Exp2.F64.CR.Fast
public import Mathri.F64.EndsX
import Mathri.F64.Abs
import Mathri.F64.FastSum
import Mathri.F64.Scale
import Mathri.F64.Bits
import Mathri.F64.Ends
import Mathri.F64.Err
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Exp2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

theorem wE62_spec : Fin64 (d64 wE62) ∧ val (d64 wE62) = 1 / 2 ^ 62 := by
  have := of_decodes (w := wE62) (q := 1 / 2 ^ 62) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- `absF v` is `|v|`. -/
theorem absF_spec {v : Binary64} (hv : Fin64 v) : Fin64 (absF v) ∧ val (absF v) = |val v| := by
  have hw : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) &&& 0x7fffffffffffffff#64).toNat =
      ExecFloat.Binary.toNatBits v % 2 ^ 63 := by
    rw [and_mask, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 v)]
  unfold absF
  rw [hw, ← abs_eq_word]
  exact ⟨abs_fin hv, val_abs hv⟩

/-- `2^-1021 ≤ 2^X` from `-1021` up. -/
private theorem two_rpow_m1021 {X : ℝ} (h : -1021 ≤ X) : (2 : ℝ) ^ (-1021 : ℤ) ≤ 2 ^ X :=
  zpow_two_rpow (by push_cast; exact h)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- **The fast path encloses `2^X` strictly when its test passes** (from `X = -1021` up), for a kernel that
keeps `E64KerOK`. -/
theorem e64InFast_encl {ker : Ker64} {x : Binary64} {X : ℝ} (hK : E64KerOK X (ker x))
    (hlo : -1021 ≤ X) (hhi : X ≤ 1024 - 1 / 2 ^ 45)
    (ht : (ker x).1 * d64 wE62 < absF ((ker x).1 - ((ker x).1 + (ker x).2.1) + (ker x).2.1)) :
    EnclX (endsF (scaleF ((ker x).1 + (ker x).2.1) (ker x).2.2)
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits ((ker x).1 - ((ker x).1 + (ker x).2.1) + (ker x).2.1)))).1
      (endsF (scaleF ((ker x).1 + (ker x).2.1) (ker x).2.2)
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits ((ker x).1 - ((ker x).1 + (ker x).2.1) + (ker x).2.1)))).2
      ((2 : ℝ) ^ X) := by
  obtain ⟨ie, h1, h2, hsb, fth, ffl, herr, hfl⟩ := hK
  obtain ⟨hT1, hT2, hX⟩ := e64T h1 h2
  generalize (ker x).1 = th at ht fth herr ⊢
  generalize (ker x).2.1 = fl at ht ffl herr hfl ⊢
  generalize (ker x).2.2 = sb at hsb ⊢
  set T := (2 : ℝ) ^ (X - ie) with hTd
  set TH := val th with hTH
  set FL := val fl with hFL
  have hu := u_val
  have hη := η_le
  have hη0 : (0 : ℝ) ≤ η := by positivity
  obtain ⟨he1, he2⟩ := abs_le.1 herr
  obtain ⟨hf1, hf2⟩ := abs_le.1 hfl
  -- `y = RN(v)`
  have fy : Fin64 (th + fl) := add_fin fth ffl (le_2_1023 (by
    rw [abs_le]; constructor <;> linarith only [he1, he2, hT1, hT2]))
  have vy : val (th + fl) = Model.roundAt fmt (TH + FL) := add_val fy
  set Y := val (th + fl) with hYd
  have ey := roundAt_err (TH + FL)
  rw [← vy, hu] at ey
  obtain ⟨ey1, ey2⟩ := abs_le.1 ey
  have hv1 : T / 2 ≤ TH + FL := by linarith only [he1, hT1]
  have hv2 : TH + FL ≤ 2 * T := by linarith only [he2, hT1]
  have hav : |TH + FL| ≤ 4 := by rw [abs_le]; constructor <;> linarith only [hv1, hv2, hT1, hT2]
  have hY1 : Y ≤ TH + FL + (4 / 2 ^ 53 + η) := by
    have := abs_nonneg (TH + FL); linarith only [ey2, hav, this]
  have hY2 : TH + FL - (4 / 2 ^ 53 + η) ≤ Y := by
    have := abs_nonneg (TH + FL); linarith only [ey1, hav, this]
  -- `th - y` is exact
  have hTHb1 : T - T / 2 ^ 12 - 44 / 2 ^ 69 * T ≤ TH := by linarith only [he1, hf2]
  have hTHb2 : TH ≤ T + T / 2 ^ 12 + 44 / 2 ^ 69 * T := by linarith only [he2, hf1]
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
  obtain ⟨fE, vE⟩ := wE62_spec
  have hTH0 : 0 < TH := by linarith only [hTHb1, hT1]
  have fthE : Fin64 (th * d64 wE62) := mul_fin fth fE (le_2_1023 (by
    rw [vE, abs_le]; constructor <;> nlinarith only [hTHb1, hTHb2, hT1, hT2]))
  have ethE := roundAt_err (TH * val (d64 wE62))
  rw [← mul_val fthE, hu, vE, abs_of_pos (by positivity : (0 : ℝ) < TH * (1 / 2 ^ 62))] at ethE
  obtain ⟨ethE1, -⟩ := abs_le.1 ethE
  obtain ⟨fa, va⟩ := absF_spec fd
  rw [lt_iff fthE fa, va, vd] at ht
  -- `|D| > δ`
  have ed := roundAt_err D
  rw [hu] at ed
  have hD : 44 / 2 ^ 69 * T < |D| := by
    have h3 := abs_sub_abs_le_abs_sub (Model.roundAt fmt D) D
    have h4 : |Model.roundAt fmt D| ≤ (1 + 1 / 2 ^ 53) * |D| + η := by linarith only [h3, ed]
    have h5 : TH * (1 / 2 ^ 62) * (1 - 1 / 2 ^ 53) - η < (1 + 1 / 2 ^ 53) * |D| + η := by
      linarith only [ht, h4, ethE1]
    by_contra hc
    rw [not_lt] at hc
    have h6 : (1 + 1 / 2 ^ 53) * |D| ≤ (1 + 1 / 2 ^ 53) * (44 / 2 ^ 69 * T) :=
      mul_le_mul_of_nonneg_left hc (by norm_num)
    nlinarith only [h5, h6, hTHb1, hT1, hη]
  -- the sign of `d`
  have hd0 : val dd ≠ 0 := by
    intro h0
    rw [vd] at h0
    rw [h0, abs_zero] at ht
    linarith only [ht, ethE1, hTHb1, hT1, hη]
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
  have h2X1 : (2 : ℝ) ^ (-1021 : ℤ) ≤ T * 2 ^ ie := by rw [← hX]; exact two_rpow_m1021 hlo
  have h2X2 : T * 2 ^ ie ≤ 2 ^ (1024 : ℤ) * (1 - 1 / 2 ^ 48) := by rw [← hX]; exact two_rpow_hi hhi
  have hm21 : (2 : ℝ) ^ (-1022 : ℤ) * 2 = 2 ^ (-1021 : ℤ) := by
    rw [← zpow_add_one₀ (by norm_num)]; norm_num
  have hm2pos := two_zpow_pos (-1022)
  have hY0 : 1 / 8 ≤ Y := by linarith only [hY2, hv1, hT1, hη]
  have hYT1 : T * (1 - 1 / 2 ^ 10) ≤ Y := by linarith only [hY2, he1, hT1, hη, hf1, hf2]
  have hYT2 : Y ≤ T * (1 + 1 / 2 ^ 49) := by linarith only [hY1, he2, hT1, hη]
  have hvT1 : T * (1 - 1 / 2 ^ 10) ≤ TH + FL := by linarith only [he1, hT1]
  have hyk1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ Y * 2 ^ ie := by
    have := mul_le_mul_of_nonneg_right hYT1 h2e.le
    nlinarith only [this, h2X1, hm21, hm2pos]
  have hyk2 : Y * 2 ^ ie < 2 ^ (1024 : ℤ) := by
    have := mul_le_mul_of_nonneg_right hYT2 h2e.le
    have h1024 := two_zpow_pos 1024
    have h3 := mul_le_mul_of_nonneg_right h2X2 (by norm_num : (0 : ℝ) ≤ 1 + 1 / 2 ^ 49)
    generalize (2 : ℝ) ^ (1024 : ℤ) = P at h3 h1024 ⊢
    generalize (2 : ℝ) ^ ie = K at this h3
    nlinarith only [this, h3, h1024]
  have hm4 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 8 := by
    rw [show (1 : ℝ) / 8 = 2 ^ (-3 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fc, vc⟩ := scale_word fy ie (by linarith only [hY0, hm4]) hyk1 hyk2
  have hsc : scaleF (th + fl) sb = ExecFloat.Binary.ofNatBits (BitVec.ofNat 64
      (ExecFloat.Binary.toNatBits (th + fl)) + BitVec.ofInt 64 (ie * 2 ^ 52)).toNat := by
    rw [scaleF, hsb]
  rw [hsc]
  set c := (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (th + fl)) +
    BitVec.ofInt 64 (ie * 2 ^ 52)).toNat : Binary64)
  -- `c = RN(v·2^ie)`
  have hvk : (2 : ℝ) ^ (-1022 : ℤ) ≤ |(TH + FL) * 2 ^ ie| := by
    rw [abs_of_pos (mul_pos (by linarith only [hv1, hT1]) h2e)]
    have := mul_le_mul_of_nonneg_right hvT1 h2e.le
    nlinarith only [this, h2X1, hm21, hm2pos]
  have hrn : val c = Model.roundAt fmt ((TH + FL) * 2 ^ ie) := by
    have hv0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |TH + FL| := by
      rw [abs_of_pos (by linarith only [hv1, hT1])]; linarith only [hv1, hT1, hm4]
    rw [vc, roundAt_mul_two_zpow ie hv0 hvk, ← vy]
  have hc0 : 0 < val c := by rw [vc]; positivity
  have hh : (2 : ℝ) ^ (-1074 : ℤ) ≤ |(2 : ℝ) ^ X| := by
    rw [abs_of_pos (Real.rpow_pos_of_pos (by norm_num) X)]
    exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans (two_rpow_m1021 hlo)
  refine enclX_near (v := (TH + FL) * 2 ^ ie) fc hc0 (nearest_of_rn hrn) ?_ ?_ hh
  · rw [vc, hX, show T * 2 ^ ie - (TH + FL) * 2 ^ ie = (T - (TH + FL)) * 2 ^ ie by ring,
      show (TH + FL) * 2 ^ ie - Y * 2 ^ ie = D * 2 ^ ie by rw [hDd]; ring, abs_mul, abs_mul,
      abs_of_pos h2e]
    refine mul_lt_mul_of_pos_right ?_ h2e
    rw [abs_sub_comm]
    exact lt_of_le_of_lt herr hD
  · rw [vc, show (TH + FL) * 2 ^ ie - Y * 2 ^ ie = D * 2 ^ ie by rw [hDd]; ring]
    exact signW_bits fd (fun h => absurd h hd0) (fun h => mul_pos (sgn_p h) h2e)
      (fun h => mul_neg_of_neg_of_pos (sgn_n h) h2e)

end Mathri.Exp2
