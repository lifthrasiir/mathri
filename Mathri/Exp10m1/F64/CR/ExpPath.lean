/-
The exp path of the correctly rounded binary64 `exp10m1` on `27/1024 ≤ |x|`,
`-54 ≤ X ≤ 1024 - 2^-45` for `X = x·log2 10`: `expm1`'s exp path (`Mathri.Expm1.emExpP_spec`) with
`2^X = 10^x` for `e^x`, `300` for `709` (from it up, `2^-ie ≤ 2^-200` is dropped), and
`10^|x| ≥ 33/32` for `e^|x| ≥ 17/16`; then Ziv's test gives `RN(10^x - 1)` or calls the accurate path
(`crExpF_spec`).
-/
module

public import Mathri.Exp10m1.F64.CR.Fn
public import Mathri.Expm1.F64.ExpPair
public import Mathri.Expm1.F64.ExpOut
public import Mathri.Exp2.F64.Spec
import Mathri.Expm1.F64.ExpPath
import Mathri.Expm1.F64.Ziv
import Mathri.Exp10m1.F64.Spec
import Mathri.Exp10.Real
import Mathri.Real.Exp2
import Mathri.F64.Err
import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Exp10m1

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Expm1 (PairOK sgnOf emExpPair mWord_spec ker_bounds emFin emFin_val ulp_le_rel
  wordOf emZiv_spec)

/-- What the exp path gives Ziv's test and the scaling at its end (`Mathri.Expm1.ExpOK` for
`10^x - 1`). -/
def ExpOK10 (x : Binary64) (p : Binary64 × Binary64 × Binary64 × BitVec 64) : Prop :=
  ∃ ie : ℤ, ∃ Y : ℝ, p.2.2.2 = BitVec.ofInt 64 (ie * 2 ^ 52) ∧ -60 ≤ ie ∧
    PairOK p.1 p.2.1 p.2.2.1 Y ∧ val p.2.2.1 ≤ Y / 2 ^ 56 ∧ 1 / 64 ≤ Y ∧
    Y * 2 ^ ie ≤ 2 ^ (1024 : ℤ) * (1 - 1 / 2 ^ 48) ∧ e10m1 (val x) = sgnOf x * (Y * 2 ^ ie)

theorem wordAbs_300 : wordAbs 0x4072c00000000000 = 300 := by unfold wordAbs; norm_num
theorem wordAbs_XT : wordAbs 0x3f9b000000000000 = 27 / 1024 := by unfold wordAbs; norm_num

/-- `10^v ≥ 33/32` from `27/1024` up. -/
theorem ten_rpow_ge {v : ℝ} (h : 27 / 1024 ≤ v) : 33 / 32 ≤ (10 : ℝ) ^ v := by
  rw [Real.rpow_def_of_pos (by norm_num)]
  have := Real.add_one_le_exp (Real.log 10 * v)
  have hl := Exp10.ln10_mem.1
  have k : (2.3 : ℝ) ≤ (Exp10.ln10Lo : ℝ) := by unfold Exp10.ln10Lo; push_cast; norm_num
  nlinarith only [this, hl, k, h]

/-- `2^t ≥ 0.99` from `t ≥ -1/4096` up. -/
theorem two_rpow_ge99 {t : ℝ} (h : -(1 / 4096) ≤ t) : 0.99 ≤ (2 : ℝ) ^ t := by
  rw [Mathri.Real.two_rpow_eq]
  have := Real.add_one_le_exp (t * Real.log 2)
  have hl := Real.log_two_lt_d9
  have hl0 := Mathri.Real.log2_pos
  nlinarith only [this, hl, hl0, h]

set_option maxRecDepth 100000 in
/-- **The exp path for `x > 0`.** -/
theorem e10ExpP_pos {ker : Mathri.Exp2.Ker64} {x : Binary64} (hx : Fin64 x)
    (hK : Mathri.Exp2.E64KerOK (val x * (Real.log 10 / Real.log 2)) (ker x))
    (hs : ExecFloat.Binary.toNatBits x < 2 ^ 63) (ha : 27 / 1024 ≤ val x)
    (hhi : val x * (Real.log 10 / Real.log 2) ≤ 1024 - 1 / 2 ^ 45) : ExpOK10 x (expP ker x) := by
  obtain ⟨ie, h1, h2, hsb, fth, ffl, herr, hfl⟩ := hK
  obtain ⟨hT1, hT2, hX⟩ := Mathri.Exp2.e64T h1 h2
  set X := val x * (Real.log 10 / Real.log 2) with hXd
  set T := (2 : ℝ) ^ (X - ie) with hTd
  have hE : (10 : ℝ) ^ val x = 2 ^ X := Exp10.exp10_eq_two_rpow _
  have hE1 : 33 / 32 ≤ (10 : ℝ) ^ val x := ten_rpow_ge ha
  have hT99 : 0.99 ≤ T := two_rpow_ge99 (by linarith only [h2])
  have hX0 : 0 < X := mul_pos (by linarith only [ha]) L_pos
  have hie0 : 0 ≤ ie := by
    have : (-1 : ℝ) < ie := by linarith only [h1, hX0]
    have : (-1 : ℤ) < ie := by exact_mod_cast this
    omega
  have hP := two_zpow_pos ie
  have hQ := two_zpow_pos (-ie)
  have hPQ : (2 : ℝ) ^ ie * 2 ^ (-ie) = 1 := by rw [← zpow_add₀ (by norm_num)]; simp
  have hTQ : T = (10 : ℝ) ^ val x * 2 ^ (-ie) := by
    rw [hE, hX, mul_assoc, hPQ, mul_one]
  have hQT : 2 ^ (-ie) * (33 / 32) ≤ T := by
    rw [hTQ, mul_comm]; exact mul_le_mul_of_nonneg_right hE1 hQ.le
  obtain ⟨hth1, hth2⟩ := ker_bounds herr hfl
  have hYt : (T - 2 ^ (-ie)) * 2 ^ ie ≤ 2 ^ (1024 : ℤ) * (1 - 1 / 2 ^ 48) := by
    have e : (T - 2 ^ (-ie)) * 2 ^ ie = 2 ^ X - 1 := by
      rw [hX, sub_mul, mul_comm (2 ^ (-ie) : ℝ), hPQ]
    rw [e]; have := Mathri.Exp2.two_rpow_hi hhi; linarith only [this]
  have hYE : e10m1 (val x) = sgnOf x * ((T - 2 ^ (-ie)) * 2 ^ ie) := by
    unfold e10m1 sgnOf
    rw [ite_eq_left hs, one_mul, sub_mul, mul_comm (2 ^ (-ie) : ℝ), hPQ, ← hX, hE]
  have hY1 : 1 / 64 ≤ T - 2 ^ (-ie) := by linarith only [hQT, hT99]
  have hW : ∀ v : ℝ, v = val (ker x).1 / 2 ^ 62 → v ≤ (T - 2 ^ (-ie)) / 2 ^ 56 := by
    intro v hv; rw [hv]; linarith only [hth2, hQT, hT1]
  -- the words
  have hn : ¬ (0x7fffffffffffffff#64).toNat < (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat := by
    rw [word64_toNat]; show ¬ 0x7fffffffffffffff < _; omega
  by_cases h300 : ExecFloat.Binary.toNatBits x < 0x4072c00000000000
  · have hv := (word_cmp hx (c := 0x4072c00000000000) (by norm_num)).1 (by omega)
    rw [wordAbs_300, abs_of_pos (by linarith only [ha])] at hv
    have hie2 : ie ≤ 1022 := by
      have : X < 997 := by
        have := mul_L_le (c := 300) (a := 996.9) (by norm_num)
          (by unfold Exp10.ln10Hi Mathri.Real.ln2Lo; push_cast; norm_num)
        have k : X ≤ 300 * (Real.log 10 / Real.log 2) := ge_mul hv.le
        linarith only [this, k]
      have : (ie : ℝ) < 998 := by linarith only [h2, this]
      have : ie < 998 := by exact_mod_cast this
      omega
    obtain ⟨fm, vm⟩ := mWord_spec (ie := ie) (by omega) hie2
    have c : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < w300.toNat := by
      rw [word64_toNat]; exact h300
    have eq : expP ker x = ((ker x).1 - Mathri.Expm1.mW ie,
        (ker x).1 - ((ker x).1 - Mathri.Expm1.mW ie) - Mathri.Expm1.mW ie + (ker x).2.1,
        (ker x).1 * d64 Mathri.Expm1.wK62, BitVec.ofInt 64 (ie * 2 ^ 52)) := by
      unfold expP Mathri.Expm1.mW; simp only [hn, ite_false, c, ite_true, hsb]
    rw [eq]
    obtain ⟨hp, vw⟩ := emExpPair fth fm ffl (by linarith only [hth1, hT1]) (by linarith only [hth2, hT2])
      (by rw [vm]; exact hQ.le) (by rw [vm]; linarith only [hQT, hth1, hT1])
      (by linarith only [hth1, hT1]) (T := T) (Y := T - 2 ^ (-ie)) (by
        rw [vm, show val (ker x).1 - 2 ^ (-ie) + val (ker x).2.1 - (T - 2 ^ (-ie)) =
          val (ker x).1 + val (ker x).2.1 - T by ring]
        linarith only [herr]) hfl
    exact ⟨ie, _, rfl, by omega, hp, hW _ vw, hY1, hYt, hYE⟩
  · have hv := word_ge hx (c := 0x4072c00000000000) (by norm_num) (by omega)
    rw [wordAbs_300, abs_of_pos (by linarith only [ha])] at hv
    have hie2 : 996 ≤ ie := by
      have : 996.5 < X := by
        have := mul_L_ge (c := 300) (a := 996.55) (by norm_num)
          (by unfold Exp10.ln10Lo Mathri.Real.ln2Hi; push_cast; norm_num)
        have k : 300 * (Real.log 10 / Real.log 2) ≤ X := ge_mul hv
        linarith only [this, k]
      have : (995 : ℝ) < ie := by linarith only [h1, this]
      have : (995 : ℤ) < ie := by exact_mod_cast this
      omega
    have c : ¬ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < w300.toNat := by
      rw [word64_toNat]; exact h300
    have eq : expP ker x = ((ker x).1 - d64 0, (ker x).1 - ((ker x).1 - d64 0) - d64 0 + (ker x).2.1,
        (ker x).1 * d64 Mathri.Expm1.wK62, BitVec.ofInt 64 (ie * 2 ^ 52)) := by
      unfold expP; simp only [hn, ite_false, c, hsb]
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
theorem e10ExpP_neg {ker : Mathri.Exp2.Ker64} {x : Binary64}
    (hK : Mathri.Exp2.E64KerOK (val x * (Real.log 10 / Real.log 2)) (ker x))
    (hs : ¬ ExecFloat.Binary.toNatBits x < 2 ^ 63) (ha : val x ≤ -(27 / 1024))
    (hlo : -54 ≤ val x * (Real.log 10 / Real.log 2)) : ExpOK10 x (expP ker x) := by
  obtain ⟨ie, h1, h2, hsb, fth, ffl, herr, hfl⟩ := hK
  obtain ⟨hT1, hT2, hX⟩ := Mathri.Exp2.e64T h1 h2
  set X := val x * (Real.log 10 / Real.log 2) with hXd
  set T := (2 : ℝ) ^ (X - ie)
  have hE : (10 : ℝ) ^ val x = 2 ^ X := Exp10.exp10_eq_two_rpow _
  have hE0 : 0 < (10 : ℝ) ^ val x := Real.rpow_pos_of_pos (by norm_num) _
  have hE1 : (10 : ℝ) ^ val x * (33 / 32) ≤ 1 := by
    have h := ten_rpow_ge (v := -val x) (by linarith only [ha])
    have e : (10 : ℝ) ^ val x * (10 : ℝ) ^ (-val x) = 1 := by
      rw [Real.rpow_neg (by norm_num), mul_inv_cancel₀ hE0.ne']
    have := mul_le_mul_of_nonneg_left h hE0.le
    linarith only [this, e]
  have hX0 : X < 0 := mul_neg_of_neg_of_pos (by linarith only [ha]) L_pos
  have hie0 : ie ≤ 0 := by
    have : (ie : ℝ) < 1 := by linarith only [h2, hX0]
    have : ie < 1 := by exact_mod_cast this
    omega
  have hie1 : -55 ≤ ie := by
    have : (-56 : ℝ) < ie := by linarith only [h1, hlo]
    have : (-56 : ℤ) < ie := by exact_mod_cast this
    omega
  have hP := two_zpow_pos ie
  have hQ := two_zpow_pos (-ie)
  have hPQ : (2 : ℝ) ^ ie * 2 ^ (-ie) = 1 := by rw [← zpow_add₀ (by norm_num)]; simp
  have hTQ : T = (10 : ℝ) ^ val x * 2 ^ (-ie) := by
    rw [hE, hX, mul_assoc, hPQ, mul_one]
  have hQT : T * (33 / 32) ≤ 2 ^ (-ie) := by
    rw [hTQ, mul_right_comm]
    exact (mul_le_mul_of_nonneg_right hE1 hQ.le).trans (le_of_eq (one_mul _))
  have hQ1 : 1 ≤ (2 : ℝ) ^ (-ie) := one_le_zpow₀ (by norm_num) (by omega)
  have hQ55 : (2 : ℝ) ^ (-ie) ≤ 2 ^ 56 := by
    rw [show (2 : ℝ) ^ 56 = 2 ^ (56 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  obtain ⟨hth1, hth2⟩ := ker_bounds herr hfl
  have hYP : (2 ^ (-ie) - T) * 2 ^ ie = 1 - (10 : ℝ) ^ val x := by
    rw [sub_mul, mul_comm (2 ^ (-ie) : ℝ), hPQ, hE, hX]
  have hYt : (2 ^ (-ie) - T) * 2 ^ ie ≤ 2 ^ (1024 : ℤ) * (1 - 1 / 2 ^ 48) := by
    rw [hYP]
    have : (2 : ℝ) ^ (1 : ℤ) ≤ 2 ^ (1024 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [zpow_one] at this
    generalize (2 : ℝ) ^ (1024 : ℤ) = K at this ⊢
    linarith only [this, hE0]
  have hYE : e10m1 (val x) = sgnOf x * ((2 ^ (-ie) - T) * 2 ^ ie) := by
    unfold e10m1 sgnOf; rw [ite_eq_right hs, hYP]; ring
  have hY1 : 1 / 64 ≤ 2 ^ (-ie) - T := by linarith only [hQT, hQ1, hT1]
  have hn : (0x7fffffffffffffff#64).toNat < (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat := by
    rw [word64_toNat]; show 0x7fffffffffffffff < _; omega
  have eq : expP ker x = (Mathri.Expm1.mW ie - (ker x).1,
      Mathri.Expm1.mW ie - (Mathri.Expm1.mW ie - (ker x).1) - (ker x).1 + -(ker x).2.1,
      Mathri.Expm1.mW ie * d64 Mathri.Expm1.wK62, BitVec.ofInt 64 (ie * 2 ^ 52)) := by
    unfold expP Mathri.Expm1.mW; simp only [hn, ite_true, hsb]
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

/-- `cr`'s exp path ends correctly rounded (`Mathri.Expm1.emExpOut_cr` for `10^x - 1`). -/
theorem e10ExpOut_cr {x y0 : Binary64} {Y : ℝ} {ie : ℤ} (fy : Fin64 y0) (hY1 : 1 / 64 ≤ Y)
    (hie1 : -60 ≤ ie) (hYt : Y * 2 ^ ie ≤ 2 ^ (1024 : ℤ) * (1 - 1 / 2 ^ 48))
    (hy : val y0 = Model.roundAt fmt Y) (hE : e10m1 (val x) = sgnOf x * (Y * 2 ^ ie)) :
    Fin64 (emFin x (BitVec.ofInt 64 (ie * 2 ^ 52)) y0) ∧
      val (emFin x (BitVec.ofInt 64 (ie * 2 ^ 52)) y0) = Model.roundAt fmt (e10m1 (val x)) := by
  have hy' : |val y0 - Y| ≤ ulp Y := by
    rw [hy]; exact faithful (by
      rw [sub_self, abs_zero]; have := ulp64_ge_min Y; have := two_zpow_pos (-1074 : ℤ); linarith)
  obtain ⟨f, v⟩ := Mathri.Expm1.emExpOut (x := x) fy hY1 hie1 hYt hy'
  refine ⟨f, ?_⟩
  have hP := two_zpow_pos ie
  have hP60 : (2 : ℝ) ^ (-60 : ℤ) ≤ 2 ^ ie := zpow_le_zpow_right₀ (by norm_num) hie1
  have g1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |Y| := by
    rw [abs_of_pos (by linarith only [hY1])]
    exact le_trans (le_trans (zpow_le_zpow_right₀ (by norm_num) (show (-1022 : ℤ) ≤ -6 by norm_num))
      (le_of_eq (by norm_num))) hY1
  have g2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |Y * 2 ^ ie| := by
    rw [abs_of_pos (mul_pos (by linarith only [hY1]) hP)]
    have e : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-6 : ℤ) * 2 ^ (-60 : ℤ) := by
      rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact e.trans (mul_le_mul (le_trans (le_of_eq (by norm_num)) hY1) hP60 (by positivity)
      (by linarith only [hY1]))
  have hR := roundAt_mul_two_zpow ie g1 g2
  rw [v, hE, hy, ← hR]
  unfold sgnOf; split_ifs
  · rw [one_mul, one_mul]
  · rw [neg_one_mul, neg_one_mul, Model.roundAt_neg_nearest]

/-- **The exp path's pair and scaling**, for either sign of `x`. -/
theorem expP_ok {ker : Mathri.Exp2.Ker64} {x : Binary64}
    (hx : Fin64 x) (hK : Mathri.Exp2.E64KerOK (val x * (Real.log 10 / Real.log 2)) (ker x))
    (ha : 27 / 1024 ≤ |val x|) (hlo : -54 ≤ val x * (Real.log 10 / Real.log 2))
    (hhi : val x * (Real.log 10 / Real.log 2) ≤ 1024 - 1 / 2 ^ 45) : ExpOK10 x (expP ker x) := by
    have h0 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 :=
      word_normal (le_trans (by norm_num) ha)
    by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · have hp := (sign_word hx h0).1 hs
      rw [abs_of_pos hp] at ha
      exact e10ExpP_pos hx hK hs ha hhi
    · have hn := (sign_word hx h0).2 (by omega)
      rw [abs_of_neg hn] at ha
      exact e10ExpP_neg hK hs (by linarith only [ha]) hlo

set_option maxRecDepth 100000 in
/-- **`cr`'s exp path**: the accurate path, or `RN(10^x - 1)`. -/
theorem crExpF_spec {ker : Mathri.Exp2.Ker64} {acc : BitVec 64 → Binary64} {x : Binary64}
    (hx : Fin64 x) (hK : Mathri.Exp2.E64KerOK (val x * (Real.log 10 / Real.log 2)) (ker x))
    (ha : 27 / 1024 ≤ |val x|) (hlo : -54 ≤ val x * (Real.log 10 / Real.log 2))
    (hhi : val x * (Real.log 10 / Real.log 2) ≤ 1024 - 1 / 2 ^ 45) :
    crExpF ker acc x = acc (wordOf x) ∨
      (Fin64 (crExpF ker acc x) ∧ val (crExpF ker acc x) = Model.roundAt fmt (e10m1 (val x))) := by
  have hOK := expP_ok hx hK ha hlo hhi
  obtain ⟨ie, Y, hk, hie, ⟨δ, fs, fl, fw, hd, hm, hw0, hw1, hl, hs⟩, -, hY1, hYt, hYE⟩ := hOK
  unfold crExpF
  simp only
  rcases emZiv_spec (fin := emFin x (expP ker x).2.2.2) (acc := acc)
    (u := wordOf x) fs fl fw hd hw0 hw1 hl hs hm with h | ⟨lb, g, v, e⟩
  · exact Or.inl h
  · right
    rw [e, hk]
    exact e10ExpOut_cr g hY1 hie hYt v hYE

end Mathri.Exp10m1
