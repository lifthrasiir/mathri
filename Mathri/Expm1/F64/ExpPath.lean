/-
The exp path of the binary64 `expm1` on `1/16 ≤ |x|`, `-emLoT < x ≤ (1024 - 2^-45)·log 2`: with the
kernel's `th + fl ≈ T = 2^(x/log 2 - ie)` and `Q = 2^-ie`, it computes `s + l ≈ Y` for
`Y = T - Q` (`x > 0`; `Q` dropped from `709` up) or `Y = Q - T` (`x < 0`), and `e^x - 1 = ±Y·2^ie`
(`emExpP_spec`).
-/
module

public import Mathri.Expm1.F64.ExpPair
public import Mathri.Expm1.F64.ExpOut
public import Mathri.Exp2.F64.Spec
public import Mathri.Expm1.F64.Shell
import Mathri.F64.Err
import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.F64.Special
import Mathri.Real.Exp

@[expose] public section

namespace Mathri.Expm1

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- What the exp path gives Ziv's test and the scaling at its end. -/
def ExpOK (x : Binary64) (p : Binary64 × Binary64 × Binary64 × BitVec 64) : Prop :=
  ∃ ie : ℤ, ∃ Y : ℝ, p.2.2.2 = BitVec.ofInt 64 (ie * 2 ^ 52) ∧ -60 ≤ ie ∧
    PairOK p.1 p.2.1 p.2.2.1 Y ∧ val p.2.2.1 ≤ Y / 2 ^ 56 ∧ 1 / 64 ≤ Y ∧ Y * 2 ^ ie ≤ 2 ^ (1024 : ℤ) * (1 - 1 / 2 ^ 48) ∧
    Real.exp (val x) - 1 = sgnOf x * (Y * 2 ^ ie)

/-- `2^-ie` from the word of `ie`. -/
abbrev mW (ie : ℤ) : Binary64 :=
  ExecFloat.Binary.ofNatBits (0x3ff0000000000000#64 - BitVec.ofInt 64 (ie * 2 ^ 52)).toNat

theorem wordAbs_709 : wordAbs 0x4086280000000000 = 709 := by unfold wordAbs; norm_num

/-- The kernel's bounds on `th` and `fl`. -/
theorem ker_bounds {th fl T : ℝ} (herr : |th + fl - T| ≤ 44 / 2 ^ 69 * T) (hfl : |fl| ≤ T / 2 ^ 12) :
    T * (1 - 1 / 2 ^ 11) ≤ th ∧ th ≤ T * (1 + 1 / 2 ^ 11) := by
  have a := abs_le.1 herr
  have b := abs_le.1 hfl
  constructor <;> linarith only [a.1, a.2, b.1, b.2]

set_option maxRecDepth 100000 in
/-- **The exp path for `x > 0`.** -/
theorem emExpP_pos {ker : Mathri.Exp2.Ker64} {x : Binary64} (hx : Fin64 x)
    (hK : Mathri.Exp2.E64KerOK (val x / Real.log 2) (ker x))
    (hs : ExecFloat.Binary.toNatBits x < 2 ^ 63) (ha : 1 / 16 ≤ val x)
    (hhi : val x ≤ (1024 - 1 / 2 ^ 45) * Real.log 2) : ExpOK x (emExpP ker x) := by
  obtain ⟨ie, h1, h2, hsb, fth, ffl, herr, hfl⟩ := hK
  obtain ⟨hT1, hT2, hX⟩ := Mathri.Exp2.e64T h1 h2
  have hL := Mathri.Real.log2_pos
  have hL1 := Real.log_two_gt_d9
  have hL2 := Real.log_two_lt_d9
  set X := val x / Real.log 2 with hXd
  set T := (2 : ℝ) ^ (X - ie)
  have hE : Real.exp (val x) = 2 ^ X := Mathri.Real.exp_eq_two_rpow _
  have hE1 : 17 / 16 ≤ Real.exp (val x) := by
    have := Real.add_one_le_exp (val x); linarith only [this, ha]
  have hX0 : 0 < X := div_pos (by linarith only [ha]) hL
  have hXh : X ≤ 1024 - 1 / 2 ^ 45 := by rw [hXd, div_le_iff₀ hL]; exact hhi
  have hie0 : 0 ≤ ie := by
    have : (-1 : ℝ) < ie := by linarith only [h1, hX0]
    have : (-1 : ℤ) < ie := by exact_mod_cast this
    omega
  have hP := two_zpow_pos ie
  have hQ := two_zpow_pos (-ie)
  have hPQ : (2 : ℝ) ^ ie * 2 ^ (-ie) = 1 := by rw [← zpow_add₀ (by norm_num)]; simp
  have hTQ : T = Real.exp (val x) * 2 ^ (-ie) := by
    rw [hE, hX, mul_assoc, hPQ, mul_one]
  have hQT : 2 ^ (-ie) * (17 / 16) ≤ T := by
    rw [hTQ, mul_comm]; exact mul_le_mul_of_nonneg_right hE1 hQ.le
  obtain ⟨hth1, hth2⟩ := ker_bounds herr hfl
  have hYt : (T - 2 ^ (-ie)) * 2 ^ ie ≤ 2 ^ (1024 : ℤ) * (1 - 1 / 2 ^ 48) := by
    have e : (T - 2 ^ (-ie)) * 2 ^ ie = 2 ^ X - 1 := by rw [hX, sub_mul, mul_comm (2 ^ (-ie) : ℝ), hPQ]
    rw [e]; have := Mathri.Exp2.two_rpow_hi hXh; linarith only [this]
  have hYE : Real.exp (val x) - 1 = sgnOf x * ((T - 2 ^ (-ie)) * 2 ^ ie) := by
    unfold sgnOf; rw [ite_eq_left hs, one_mul, sub_mul, mul_comm (2 ^ (-ie) : ℝ), hPQ, ← hX, hE]
  have hY1 : 1 / 64 ≤ T - 2 ^ (-ie) := by linarith only [hQT, hT1]
  have hW : ∀ v : ℝ, v = val (ker x).1 / 2 ^ 62 → v ≤ (T - 2 ^ (-ie)) / 2 ^ 56 := by
    intro v hv; rw [hv]; linarith only [hth2, hQT, hT1]
  -- the words
  have hn : ¬ (0x7fffffffffffffff#64).toNat < (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat := by
    rw [word64_toNat]; show ¬ 0x7fffffffffffffff < _; omega
  have h0 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    by_contra hc
    have := (word_cmp hx (c := 0x3fb0000000000000) (by norm_num)).1 (by omega)
    rw [wordAbs_emPoly, abs_of_pos (by linarith only [ha])] at this
    linarith only [this, ha]
  by_cases h709 : ExecFloat.Binary.toNatBits x < 0x4086280000000000
  · have hv := (word_cmp hx (c := 0x4086280000000000) (by norm_num)).1 (by omega)
    rw [wordAbs_709, abs_of_pos (by linarith only [ha])] at hv
    have hie2 : ie ≤ 1022 := by
      have : X < 1022.9 := by rw [hXd, div_lt_iff₀ hL]; linarith only [hv, hL1]
      have : (ie : ℝ) < 1023 := by linarith only [h2, this]
      have : ie < 1023 := by exact_mod_cast this
      omega
    obtain ⟨fm, vm⟩ := mWord_spec (ie := ie) (by omega) hie2
    have c : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < w709.toNat := by
      rw [word64_toNat]; exact h709
    have eq : emExpP ker x = ((ker x).1 - mW ie, (ker x).1 - ((ker x).1 - mW ie) - mW ie + (ker x).2.1,
        (ker x).1 * d64 wK62, BitVec.ofInt 64 (ie * 2 ^ 52)) := by
      unfold emExpP mW; simp only [hn, ite_false, c, ite_true, hsb]
    rw [eq]
    obtain ⟨hp, vw⟩ := emExpPair fth fm ffl (by linarith only [hth1, hT1]) (by linarith only [hth2, hT2])
      (by rw [vm]; exact hQ.le) (by rw [vm]; linarith only [hQT, hth1, hT1])
      (by linarith only [hth1, hT1]) (T := T) (Y := T - 2 ^ (-ie)) (by
        rw [vm, show val (ker x).1 - 2 ^ (-ie) + val (ker x).2.1 - (T - 2 ^ (-ie)) =
          val (ker x).1 + val (ker x).2.1 - T by ring]
        linarith only [herr]) hfl
    exact ⟨ie, _, rfl, by omega, hp, hW _ vw, hY1, hYt, hYE⟩
  · have hv := word_ge hx (c := 0x4086280000000000) (by norm_num) (by omega)
    rw [wordAbs_709, abs_of_pos (by linarith only [ha])] at hv
    have hie2 : 1022 ≤ ie := by
      have : 1022.8 < X := by rw [hXd, lt_div_iff₀ hL]; linarith only [hv, hL2]
      have : (1021 : ℝ) < ie := by linarith only [h1, this]
      have : (1021 : ℤ) < ie := by exact_mod_cast this
      omega
    have c : ¬ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < w709.toNat := by
      rw [word64_toNat]; exact h709
    have eq : emExpP ker x = ((ker x).1 - d64 0, (ker x).1 - ((ker x).1 - d64 0) - d64 0 + (ker x).2.1,
        (ker x).1 * d64 wK62, BitVec.ofInt 64 (ie * 2 ^ 52)) := by
      unfold emExpP; simp only [hn, ite_false, c, hsb]
    rw [eq]
    obtain ⟨fz, vz⟩ := zero64_spec
    unfold zero64 at fz vz
    have hQs : (2 : ℝ) ^ (-ie) ≤ 1 / 2 ^ 200 := by
      rw [show (1 : ℝ) / 2 ^ 200 = 2 ^ (-200 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    obtain ⟨hp, vw⟩ := emExpPair fth fz ffl (by linarith only [hth1, hT1])
      (by linarith only [hth2, hT2])
      (by rw [vz]) (by rw [vz]; linarith only [hth1, hT1])
      (by linarith only [hth1, hT1]) (T := T) (Y := T - 2 ^ (-ie)) (by
        rw [vz, show val (ker x).1 - 0 + val (ker x).2.1 - (T - 2 ^ (-ie)) =
          (val (ker x).1 + val (ker x).2.1 - T) + 2 ^ (-ie) by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_pos hQ]
        linarith only [herr, hQs]) hfl
    exact ⟨ie, _, rfl, by omega, hp, hW _ vw, hY1, hYt, hYE⟩

set_option maxRecDepth 100000 in
/-- **The exp path for `x < 0`.** -/
theorem emExpP_neg {ker : Mathri.Exp2.Ker64} {x : Binary64}
    (hK : Mathri.Exp2.E64KerOK (val x / Real.log 2) (ker x))
    (hs : ¬ ExecFloat.Binary.toNatBits x < 2 ^ 63) (ha : val x ≤ -(1 / 16))
    (hlo : -emLoT < val x) : ExpOK x (emExpP ker x) := by
  obtain ⟨ie, h1, h2, hsb, fth, ffl, herr, hfl⟩ := hK
  obtain ⟨hT1, hT2, hX⟩ := Mathri.Exp2.e64T h1 h2
  have hL := Mathri.Real.log2_pos
  have hL1 := Real.log_two_gt_d9
  set X := val x / Real.log 2 with hXd
  set T := (2 : ℝ) ^ (X - ie)
  have hE : Real.exp (val x) = 2 ^ X := Mathri.Real.exp_eq_two_rpow _
  have hE0 := Real.exp_pos (val x)
  have hE1 : Real.exp (val x) * (17 / 16) ≤ 1 := by
    have h := Real.add_one_le_exp (-val x)
    have e : Real.exp (val x) * Real.exp (-val x) = 1 := by rw [← Real.exp_add]; simp
    have := mul_le_mul_of_nonneg_left (show 17 / 16 ≤ Real.exp (-val x) by linarith only [h, ha])
      hE0.le
    linarith only [this, e]
  have hX0 : X < 0 := div_neg_of_neg_of_pos (by linarith only [ha]) hL
  have hXl : -54.5 < X := by
    rw [hXd, lt_div_iff₀ hL]
    have : emLoT < 37.7 := by unfold emLoT; norm_num
    linarith only [hlo, this, hL1]
  have hie0 : ie ≤ 0 := by
    have : (ie : ℝ) < 1 := by linarith only [h2, hX0]
    have : ie < 1 := by exact_mod_cast this
    omega
  have hie1 : -55 ≤ ie := by
    have : (-56 : ℝ) < ie := by linarith only [h1, hXl]
    have : (-56 : ℤ) < ie := by exact_mod_cast this
    omega
  have hP := two_zpow_pos ie
  have hQ := two_zpow_pos (-ie)
  have hPQ : (2 : ℝ) ^ ie * 2 ^ (-ie) = 1 := by rw [← zpow_add₀ (by norm_num)]; simp
  have hTQ : T = Real.exp (val x) * 2 ^ (-ie) := by
    rw [hE, hX, mul_assoc, hPQ, mul_one]
  have hQT : T * (17 / 16) ≤ 2 ^ (-ie) := by
    rw [hTQ, mul_right_comm]
    exact (mul_le_mul_of_nonneg_right hE1 hQ.le).trans (le_of_eq (one_mul _))
  have hQ1 : 1 ≤ (2 : ℝ) ^ (-ie) := one_le_zpow₀ (by norm_num) (by omega)
  have hQ55 : (2 : ℝ) ^ (-ie) ≤ 2 ^ 56 := by
    rw [show (2 : ℝ) ^ 56 = 2 ^ (56 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  obtain ⟨hth1, hth2⟩ := ker_bounds herr hfl
  have hYP : (2 ^ (-ie) - T) * 2 ^ ie = 1 - Real.exp (val x) := by
    rw [sub_mul, mul_comm (2 ^ (-ie) : ℝ), hPQ, hE, hX]
  have hYt : (2 ^ (-ie) - T) * 2 ^ ie ≤ 2 ^ (1024 : ℤ) * (1 - 1 / 2 ^ 48) := by
    rw [hYP]
    have : (2 : ℝ) ^ (1 : ℤ) ≤ 2 ^ (1024 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [zpow_one] at this
    generalize (2 : ℝ) ^ (1024 : ℤ) = K at this ⊢
    linarith only [this, hE0]
  have hYE : Real.exp (val x) - 1 = sgnOf x * ((2 ^ (-ie) - T) * 2 ^ ie) := by
    unfold sgnOf; rw [ite_eq_right hs, hYP]; ring
  have hY1 : 1 / 64 ≤ 2 ^ (-ie) - T := by linarith only [hQT, hQ1, hT1]
  have hn : (0x7fffffffffffffff#64).toNat < (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat := by
    rw [word64_toNat]; show 0x7fffffffffffffff < _; omega
  have eq : emExpP ker x = (mW ie - (ker x).1, mW ie - (mW ie - (ker x).1) - (ker x).1 + -(ker x).2.1,
      mW ie * d64 wK62, BitVec.ofInt 64 (ie * 2 ^ 52)) := by
    unfold emExpP mW; simp only [hn, ite_true, hsb]
  rw [eq]
  obtain ⟨fm, vm⟩ := mWord_spec (ie := ie) (by omega) (by omega)
  have vf := val_neg ffl
  obtain ⟨hp, vw⟩ := emExpPair fm fth (neg_fin ffl) (by rw [vm]; linarith only [hQ1])
    (by rw [vm]; exact hQ55) (by linarith only [hth1, hT1])
    (by rw [vm]; linarith only [hth2, hQT, hT1])
    (by rw [vm]; linarith only [hQT, hT1]) (T := T) (Y := 2 ^ (-ie) - T) (by
      rw [vm, vf, show 2 ^ (-ie) - val (ker x).1 + -val (ker x).2.1 - (2 ^ (-ie) - T) =
        -(val (ker x).1 + val (ker x).2.1 - T) by ring, abs_neg]
      linarith only [herr]) (by rw [vf, abs_neg]; exact hfl)
  refine ⟨ie, _, rfl, by omega, hp, ?_, hY1, hYt, hYE⟩
  rw [vw, vm]; linarith only [hQT, hT1]

set_option maxRecDepth 100000 in
/-- **The exp path.** -/
theorem emExpP_spec {ker : Mathri.Exp2.Ker64} {x : Binary64} (hx : Fin64 x)
    (hK : Mathri.Exp2.E64KerOK (val x / Real.log 2) (ker x)) (ha : 1 / 16 ≤ |val x|)
    (hlo : -emLoT < val x) (hhi : val x ≤ (1024 - 1 / 2 ^ 45) * Real.log 2) :
    ExpOK x (emExpP ker x) := by
  have h0 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    by_contra hc
    have := (word_cmp hx (c := 0x3fb0000000000000) (by norm_num)).1 (by omega)
    rw [wordAbs_emPoly] at this
    linarith only [this, ha]
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
  · have hp := (sign_word hx h0).1 hs
    rw [abs_of_pos hp] at ha
    exact emExpP_pos hx hK hs ha hhi
  · have hn := (sign_word hx h0).2 (by omega)
    rw [abs_of_neg hn] at ha
    exact emExpP_neg hK hs (by linarith only [ha]) hlo

end Mathri.Expm1
