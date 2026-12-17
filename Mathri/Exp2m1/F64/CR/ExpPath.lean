/-
The exp path of the correctly rounded binary64 `2^x - 1` on `23/256 ≤ |x|`, `-54 < x ≤ 1024 - 2^-45`:
`expm1`'s (`Mathri.Expm1.emExpP`) on a kernel of `exp2` at `x` itself. With the kernel's
`th + fl ≈ T = 2^(x - ie)` and `Q = 2^-ie`, it computes `s + l ≈ Y` for `Y = T - Q` (`x > 0`; `Q`
dropped from `709` up) or `Y = Q - T` (`x < 0`), and `2^x - 1 = ±Y·2^ie` (`e2ExpP_spec`). Copies of
`Mathri.Expm1.emExpP_pos`, `emExpP_neg`, `emExpP_spec` with `2^x` for `e^x` (merge candidate:
`expm1`'s on an abstract `X` with `2^X - 1`). From `23/256` on, `2^x ≥ 17/16` and `2^-x ≥ 17/16`, as
`expm1`'s needs of `e^x` from `1/16`.
-/
module

public import Mathri.Expm1.F64.ExpPath
import Mathri.F64.Err
import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.F64.Special
import Mathri.F64.Scale
import Mathri.Real.Exp

@[expose] public section

namespace Mathri.Exp2m1

open Mathri.F64 Mathri.Expm1 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- What the exp path gives Ziv's test and the scaling at its end (`Mathri.Expm1.ExpOK` for
`2^x`). -/
def ExpOK2 (x : Binary64) (p : Binary64 × Binary64 × Binary64 × BitVec 64) : Prop :=
  ∃ ie : ℤ, ∃ Y : ℝ, p.2.2.2 = BitVec.ofInt 64 (ie * 2 ^ 52) ∧ -60 ≤ ie ∧
    PairOK p.1 p.2.1 p.2.2.1 Y ∧ val p.2.2.1 ≤ Y / 2 ^ 56 ∧ 1 / 64 ≤ Y ∧ Y * 2 ^ ie ≤ 2 ^ (1024 : ℤ) * (1 - 1 / 2 ^ 48) ∧
    (2 : ℝ) ^ (val x) - 1 = sgnOf x * (Y * 2 ^ ie)

/-- `2^X ≥ 17/16` from `X ≥ 23/256`: `e^y ≥ 1 + y + y²/2`, `y = X·log 2`. -/
theorem two_rpow_17 {X : ℝ} (h : 23 / 256 ≤ X) : 17 / 16 ≤ (2 : ℝ) ^ X := by
  have hL := Real.log_two_gt_d9
  rw [Real.rpow_def_of_pos (by norm_num)]
  have hy : 23 / 256 * 0.6931471803 ≤ Real.log 2 * X := by nlinarith only [h, hL]
  have := Real.quadratic_le_exp_of_nonneg (x := Real.log 2 * X) (by linarith only [hy])
  nlinarith only [this, hy]

/-- `2^X·17/16 ≤ 1` from `X ≤ -23/256`. -/
theorem two_rpow_16 {X : ℝ} (h : X ≤ -(23 / 256)) : (2 : ℝ) ^ X * (17 / 16) ≤ 1 := by
  have h1 := two_rpow_17 (X := -X) (by linarith only [h])
  have e : (2 : ℝ) ^ X * 2 ^ (-X) = 1 := by
    rw [← Real.rpow_add (by norm_num)]; simp
  have h0 : 0 < (2 : ℝ) ^ X := Real.rpow_pos_of_pos (by norm_num) X
  nlinarith only [e, h1, h0]

set_option maxRecDepth 100000 in
theorem e2ExpP_pos {ker : Mathri.Exp2.Ker64} {x : Binary64} (hx : Fin64 x)
    (hK : Mathri.Exp2.E64KerOK (val x) (ker x))
    (hs : ExecFloat.Binary.toNatBits x < 2 ^ 63) (ha : 23 / 256 ≤ val x)
    (hhi : val x ≤ 1024 - 1 / 2 ^ 45) : ExpOK2 x (emExpP ker x) := by
  obtain ⟨ie, h1, h2, hsb, fth, ffl, herr, hfl⟩ := hK
  obtain ⟨hT1, hT2, hX⟩ := Mathri.Exp2.e64T h1 h2
  have hL := Mathri.Real.log2_pos
  have hL1 := Real.log_two_gt_d9
  have hL2 := Real.log_two_lt_d9
  set X := val x with hXd
  set T := (2 : ℝ) ^ (X - ie)
  have hE1 : 17 / 16 ≤ (2 : ℝ) ^ X := two_rpow_17 ha
  have hX0 : 0 < X := by rw [hXd]; linarith only [ha]
  have hXh : X ≤ 1024 - 1 / 2 ^ 45 := hhi
  have hie0 : 0 ≤ ie := by
    have : (-1 : ℝ) < ie := by linarith only [h1, hX0]
    have : (-1 : ℤ) < ie := by exact_mod_cast this
    omega
  have hP := two_zpow_pos ie
  have hQ := two_zpow_pos (-ie)
  have hPQ : (2 : ℝ) ^ ie * 2 ^ (-ie) = 1 := by rw [← zpow_add₀ (by norm_num)]; simp
  have hTQ : T = (2 : ℝ) ^ X * 2 ^ (-ie) := by
    rw [hX, mul_assoc, hPQ, mul_one]
  have hQT : 2 ^ (-ie) * (17 / 16) ≤ T := by
    rw [hTQ, mul_comm]; exact mul_le_mul_of_nonneg_right hE1 hQ.le
  obtain ⟨hth1, hth2⟩ := ker_bounds herr hfl
  have hYt : (T - 2 ^ (-ie)) * 2 ^ ie ≤ 2 ^ (1024 : ℤ) * (1 - 1 / 2 ^ 48) := by
    have e : (T - 2 ^ (-ie)) * 2 ^ ie = 2 ^ X - 1 := by rw [hX, sub_mul, mul_comm (2 ^ (-ie) : ℝ), hPQ]
    rw [e]; have := Mathri.Exp2.two_rpow_hi hXh; linarith only [this]
  have hYE : (2 : ℝ) ^ X - 1 = sgnOf x * ((T - 2 ^ (-ie)) * 2 ^ ie) := by
    unfold sgnOf; rw [ite_eq_left hs, one_mul, sub_mul, mul_comm (2 ^ (-ie) : ℝ), hPQ, ← hX]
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
      have : X < 1022.9 := by rw [hXd]; linarith only [hv]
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
    have hie2 : 708 ≤ ie := by
      have : (707 : ℝ) < ie := by rw [hXd] at h1; linarith only [h1, hv]
      have : (707 : ℤ) < ie := by exact_mod_cast this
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
theorem e2ExpP_neg {ker : Mathri.Exp2.Ker64} {x : Binary64}
    (hK : Mathri.Exp2.E64KerOK (val x) (ker x))
    (hs : ¬ ExecFloat.Binary.toNatBits x < 2 ^ 63) (ha : val x ≤ -(23 / 256))
    (hlo : -54 < val x) : ExpOK2 x (emExpP ker x) := by
  obtain ⟨ie, h1, h2, hsb, fth, ffl, herr, hfl⟩ := hK
  obtain ⟨hT1, hT2, hX⟩ := Mathri.Exp2.e64T h1 h2
  have hL := Mathri.Real.log2_pos
  have hL1 := Real.log_two_gt_d9
  set X := val x with hXd
  set T := (2 : ℝ) ^ (X - ie)
  have hE0 : 0 < (2 : ℝ) ^ X := Real.rpow_pos_of_pos (by norm_num) X
  have hE1 : (2 : ℝ) ^ X * (17 / 16) ≤ 1 := two_rpow_16 ha
  have hX0 : X < 0 := by rw [hXd]; linarith only [ha]
  have hXl : -54.5 < X := by rw [hXd]; linarith only [hlo]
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
  have hTQ : T = (2 : ℝ) ^ X * 2 ^ (-ie) := by
    rw [hX, mul_assoc, hPQ, mul_one]
  have hQT : T * (17 / 16) ≤ 2 ^ (-ie) := by
    rw [hTQ, mul_right_comm]
    exact (mul_le_mul_of_nonneg_right hE1 hQ.le).trans (le_of_eq (one_mul _))
  have hQ1 : 1 ≤ (2 : ℝ) ^ (-ie) := one_le_zpow₀ (by norm_num) (by omega)
  have hQ55 : (2 : ℝ) ^ (-ie) ≤ 2 ^ 56 := by
    rw [show (2 : ℝ) ^ 56 = 2 ^ (56 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  obtain ⟨hth1, hth2⟩ := ker_bounds herr hfl
  have hYP : (2 ^ (-ie) - T) * 2 ^ ie = 1 - (2 : ℝ) ^ X := by
    rw [sub_mul, mul_comm (2 ^ (-ie) : ℝ), hPQ, hX]
  have hYt : (2 ^ (-ie) - T) * 2 ^ ie ≤ 2 ^ (1024 : ℤ) * (1 - 1 / 2 ^ 48) := by
    rw [hYP]
    have : (2 : ℝ) ^ (1 : ℤ) ≤ 2 ^ (1024 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [zpow_one] at this
    generalize (2 : ℝ) ^ (1024 : ℤ) = K at this ⊢
    linarith only [this, hE0]
  have hYE : (2 : ℝ) ^ X - 1 = sgnOf x * ((2 ^ (-ie) - T) * 2 ^ ie) := by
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
theorem e2ExpP_spec {ker : Mathri.Exp2.Ker64} {x : Binary64} (hx : Fin64 x)
    (hK : Mathri.Exp2.E64KerOK (val x) (ker x)) (ha : 23 / 256 ≤ |val x|)
    (hlo : -54 < val x) (hhi : val x ≤ 1024 - 1 / 2 ^ 45) :
    ExpOK2 x (emExpP ker x) := by
  have h0 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    by_contra hc
    have := (word_cmp hx (c := 0x3fb0000000000000) (by norm_num)).1 (by omega)
    rw [wordAbs_emPoly] at this
    linarith only [this, ha]
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
  · have hp := (sign_word hx h0).1 hs
    rw [abs_of_pos hp] at ha
    exact e2ExpP_pos hx hK hs ha hhi
  · have hn := (sign_word hx h0).2 (by omega)
    rw [abs_of_neg hn] at ha
    exact e2ExpP_neg hK hs (by linarith only [ha]) hlo

end Mathri.Exp2m1
