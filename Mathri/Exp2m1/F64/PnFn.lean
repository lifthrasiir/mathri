/-
The binary64 `exp2m1` tiers from an `exp2` program: below `2^-7` in magnitude the program `tiny`
(`mathri_exp2m1_p0`), elsewhere `exp2(x) - 1` with any program `e2` of `exp2` (`mathri_exp2_p1`):

    if (bits(x) & 0x7fffffffffffffff) < bits(2^-7):   tiny(x)
    else:                                             e2(x) - 1

From `2^-7` up in magnitude `2^x ≤ 186·|2^x - 1|` (`two_le_186`), so an `e2` within `2^p` ulp of
`2^x` gives `2^x - 1` within `(372·2^p + 2)` ulp (`m1Fin_real`); `p = 1` gives `p10`. The ends
come from `tiny` (`±0`) and from `e2` (`+∞`, `-∞`, NaN, overflow), the subtraction keeping them.
-/
module

public import Mathri.Exp2m1.Spec
public import Mathri.Exp2.Spec
public import Mathri.IR
import Mathri.F64.Word
import Mathri.F64.Scale
import Mathri.F64.Ovf
import Mathri.F64.Class
import Mathri.Real.Exp2
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SignedSemantics.Commutation

@[expose] public section

namespace Mathri.Exp2m1

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The program -/

/-- `tiny` below `2^-7` in magnitude, `e2 - 1` elsewhere. -/
def m1DIR (tiny e2 : Exp [.f64] .f64) : Exp [.f64] .f64 :=
  .ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0x3f80000000000000#64))
    tiny (.sub64 e2 (.f64 0x3ff0000000000000))

/-- The program named `name`. -/
def m1DFn (tiny e2 : Exp [.f64] .f64) (name : String) : Fn1D := ⟨name, m1DIR tiny e2⟩

/-- `1` in binary64. -/
def one64 : Binary64 := ExecFloat.Binary.ofNatBits 0x3ff0000000000000

theorem m1DFn_run (tiny e2 : Exp [.f64] .f64) (name : String) (x : Binary64) :
    (m1DFn tiny e2 name).run x =
      if ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1016 * 2 ^ 52 then tiny.eval (.cons x .nil)
      else e2.eval (.cons x .nil) - one64 := by
  unfold m1DFn Fn1D.run m1DIR Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, word64_abs_toNat]
  rfl

/-! ## The real part -/

/-- `2^(-1/128) ≤ 185/186`. -/
private theorem two_m128 : (2 : ℝ) ^ (-1 / 128 : ℝ) ≤ 185 / 186 := by
  have hL : (128 / 185 : ℝ) ≤ Real.log 2 := by
    have h := Mathri.Real.ln2_mem.1
    have : (128 / 185 : ℝ) ≤ (Mathri.Real.ln2Lo : ℝ) := by unfold Mathri.Real.ln2Lo; norm_num
    linarith only [h, this]
  rw [Mathri.Real.two_rpow_eq]
  set a := Real.log 2 / 128 with ha
  have e : (-1 / 128 : ℝ) * Real.log 2 = -a := by rw [ha]; ring
  rw [e, Real.exp_neg]
  have h1 := Real.add_one_le_exp a
  have ha0 : 1 / 185 ≤ a := by rw [ha]; linarith only [hL]
  rw [inv_le_iff_one_le_mul₀ (Real.exp_pos a)]
  nlinarith only [h1, ha0]

/-- From `2^-7` up in magnitude, `2^x ≤ 186·|2^x - 1|` and `1/186 ≤ |2^x - 1|`. -/
theorem two_le_186 {X : ℝ} (hX : 1 / 128 ≤ |X|) :
    (2 : ℝ) ^ X ≤ 186 * |(2 : ℝ) ^ X - 1| ∧ 1 / 186 ≤ |(2 : ℝ) ^ X - 1| := by
  have h := two_m128
  have hZ := Mathri.Real.two_rpow_pos X
  rcases le_or_gt 0 X with h0 | h0
  · rw [abs_of_nonneg h0] at hX
    have hm : (2 : ℝ) ^ (-X) ≤ 185 / 186 :=
      (Mathri.Real.two_rpow_le (by linarith only [hX])).trans h
    have hmul : (2 : ℝ) ^ X * 2 ^ (-X) = 1 := by
      rw [← Mathri.Real.two_rpow_add, add_neg_cancel, Real.rpow_zero]
    have h1 : 1 ≤ (2 : ℝ) ^ X := by
      have := Mathri.Real.two_rpow_le h0; rwa [Real.rpow_zero] at this
    have hge : (2 : ℝ) ^ X / 186 ≤ (2 : ℝ) ^ X - 1 := by nlinarith only [hm, hmul, hZ]
    rw [abs_of_nonneg (by linarith only [h1])]
    constructor <;> linarith only [hge, h1]
  · rw [abs_of_neg h0] at hX
    have hm : (2 : ℝ) ^ X ≤ 185 / 186 :=
      (Mathri.Real.two_rpow_le (by linarith only [hX])).trans h
    rw [abs_of_neg (by linarith only [hm])]
    constructor <;> linarith only [hm]

/-- `ulp z ≤ 2^-52·z + 2^-1074` for `z > 0`. -/
theorem ulp_le_rel {z : ℝ} (hz : 0 < z) : ulp z ≤ 1 / 2 ^ 52 * z + 1 / 2 ^ 1074 := by
  set E := Int.log 2 z
  have hE1 : (2 : ℝ) ^ E ≤ z := Int.zpow_log_le_self (by norm_num) hz
  have hE2 : z < (2 : ℝ) ^ (E + 1) := Int.lt_zpow_succ_log_self (by norm_num) z
  have hza : |z| = z := abs_of_pos hz
  by_cases hE : -1022 ≤ E
  · have h := ulp_le_of_lt hz.ne' (by omega) (hza.symm ▸ hE2)
    have e : (2 : ℝ) ^ (E + 1 - 53) = 1 / 2 ^ 52 * 2 ^ E := by
      rw [show E + 1 - 53 = E + (-52) by ring, zpow_add₀ (by norm_num)]; norm_num; ring
    rw [e] at h
    have : 1 / 2 ^ 52 * (2 : ℝ) ^ E ≤ 1 / 2 ^ 52 * z := mul_le_mul_of_nonneg_left hE1 (by norm_num)
    have : (0 : ℝ) ≤ 1 / 2 ^ 1074 := by norm_num
    linarith
  · have hlt : |z| < 2 ^ (-1021 : ℤ) := by
      rw [hza]
      exact hE2.trans_le (zpow_le_zpow_right₀ (by norm_num) (by omega))
    have h := ulp_le_of_lt hz.ne' (by norm_num) hlt
    have : (2 : ℝ) ^ (-1021 - 53 : ℤ) = 1 / 2 ^ 1074 := by norm_num
    rw [this] at h
    have : 0 ≤ 1 / 2 ^ 52 * z := by positivity
    linarith

/-- **The error of `e2(x) - 1`** in real arithmetic, for `|x| ≥ 2^-7`. -/
theorem m1Fin_real {X F Y : ℝ} {p : ℕ} (hX : 1 / 128 ≤ |X|) (hp : p ≤ 4)
    (hF : |F - (2 : ℝ) ^ X| ≤ 2 ^ p * ulp ((2 : ℝ) ^ X))
    (hY : |Y - (F - 1)| ≤ u * |F - 1| + η) :
    |Y - ((2 : ℝ) ^ X - 1)| ≤ (372 * 2 ^ p + 2) * ulp ((2 : ℝ) ^ X - 1) := by
  obtain ⟨h186, hw0⟩ := two_le_186 hX
  have hZ := Mathri.Real.two_rpow_pos X
  have hul := ulp_le_rel hZ
  have hU := ulp_ge ((2 : ℝ) ^ X - 1)
  generalize (2 : ℝ) ^ X = Z at h186 hw0 hZ hul hF hY hU ⊢
  generalize ulp Z = uZ at hul hF
  generalize ulp (Z - 1) = U at hU ⊢
  set w := |Z - 1| with hwd
  have hP : (1 : ℝ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
  have hP16 : (2 : ℝ) ^ p ≤ 16 := by
    calc (2 : ℝ) ^ p ≤ 2 ^ 4 := pow_le_pow_right₀ (by norm_num) hp
      _ = 16 := by norm_num
  have e53 : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
  rw [e53] at hU
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  have hη : η = 1 / 2 ^ 1075 := by
    rw [show η = (2 : ℝ) ^ (-1075 : ℤ) from rfl]; norm_num
  rw [hu, hη] at hY
  -- `|F - Z| ≤ D`
  set D := 2 ^ p * (1 / 2 ^ 52 * (186 * w) + 1 / 2 ^ 1074) with hDd
  have hD : |F - Z| ≤ D := by
    refine hF.trans ?_
    rw [hDd]
    refine mul_le_mul_of_nonneg_left (hul.trans ?_) (by positivity)
    have := mul_le_mul_of_nonneg_left h186 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    linarith only [this]
  have hF1 : |F - 1| ≤ w + D := by
    have := abs_sub_le F Z 1
    rw [hwd]; linarith only [this, hD]
  have hYZ : |Y - (Z - 1)| ≤ 1 / 2 ^ 53 * (w + D) + 1 / 2 ^ 1075 + D := by
    have := abs_sub_le Y (F - 1) (Z - 1)
    rw [show F - 1 - (Z - 1) = F - Z by ring] at this
    have h2 : 1 / 2 ^ 53 * |F - 1| ≤ 1 / 2 ^ 53 * (w + D) :=
      mul_le_mul_of_nonneg_left hF1 (by norm_num)
    linarith only [this, hY, h2, hD]
  -- the absolute parts are below `2^-1000·w`
  have hsmall : 2 ^ p * (1 / 2 ^ 1074 : ℝ) ≤ 1 / 2 ^ 1000 * w := by
    have : 2 ^ p * (1 / 2 ^ 1074 : ℝ) ≤ 16 * (1 / 2 ^ 1074) :=
      mul_le_mul_of_nonneg_right hP16 (by norm_num)
    have h2 : 1 / 2 ^ 1000 * (1 / 186 : ℝ) ≤ 1 / 2 ^ 1000 * w :=
      mul_le_mul_of_nonneg_left hw0 (by norm_num)
    linarith only [this, h2]
  have hD' : D ≤ 2 ^ p * (186 / 2 ^ 52) * w + 1 / 2 ^ 1000 * w := by
    rw [hDd]; linarith only [hsmall]
  have hη' : (1 / 2 ^ 1075 : ℝ) ≤ 1 / 2 ^ 1000 * w := by
    have h2 : 1 / 2 ^ 1000 * (1 / 186 : ℝ) ≤ 1 / 2 ^ 1000 * w :=
      mul_le_mul_of_nonneg_left hw0 (by norm_num)
    linarith only [h2]
  have hw00 : 0 ≤ w := abs_nonneg _
  have hPw : 2 ^ p * (186 / 2 ^ 52) * w ≤ 16 * (186 / 2 ^ 52) * w := by
    have := mul_le_mul_of_nonneg_right hP16 (by positivity : (0 : ℝ) ≤ (186 / 2 ^ 52) * w)
    linarith only [this]
  have hU0 : 0 ≤ U := le_trans (by positivity) hU
  have hfin : |Y - (Z - 1)| ≤ (372 * 2 ^ p + 2) * (1 / 2 ^ 53 * w) := by
    have h1 : 1 / 2 ^ 53 * D ≤ 1 / 2 ^ 53 * (16 * (186 / 2 ^ 52) * w + 1 / 2 ^ 1000 * w) :=
      mul_le_mul_of_nonneg_left (by linarith only [hD', hPw]) (by norm_num)
    have e : (372 * 2 ^ p + 2) * (1 / 2 ^ 53 * w) =
        2 ^ p * (186 / 2 ^ 52) * w + 2 * (1 / 2 ^ 53 * w) := by ring
    rw [e]
    have : 1 / 2 ^ 53 * (16 * (186 / 2 ^ 52) * w + 1 / 2 ^ 1000 * w) + 1 / 2 ^ 1000 * w +
        1 / 2 ^ 1000 * w ≤ 1 / 2 ^ 53 * w := by
      have : (1 / 2 ^ 53 * (16 * (186 / 2 ^ 52)) + 1 / 2 ^ 53 * (1 / 2 ^ 1000) + 1 / 2 ^ 1000 +
          1 / 2 ^ 1000 : ℝ) ≤ 1 / 2 ^ 53 := by norm_num
      nlinarith only [this, hw00]
    linarith only [hYZ, h1, hD', this, hη']
  refine hfin.trans ?_
  exact mul_le_mul_of_nonneg_left hU (by positivity)

/-! ## The promise -/

private theorem sub_one_fin {F : Binary64} (hF : Fin64 F) (hlo : -1 ≤ val F) : Fin64 (F - one64) := by
  have h1 : Fin64 one64 ∧ val one64 = 1 := by
    have h := Mathri.F64.of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
    push_cast at h; exact h
  unfold Fin64 ExecFloat.Binary.isFinite
  rw [ExecFloat.Binary.toModel_hSub]
  refine Model.isFinite_sub_of_abs_toReal_sub_le_posMaxFinite _ _ fmt_ieee hF h1.1 ?_
  change |val F - val one64| ≤ _
  rw [h1.2]
  rcases le_or_gt 1 (val F) with h | h
  · refine le_trans ?_ (abs_val_le_max hF)
    rw [abs_of_nonneg (by linarith only [h]), abs_of_nonneg (by linarith only [h])]
    linarith only
  · refine le_trans ?_ big_le_posMax
    rw [abs_of_neg (by linarith only [h])]
    have : (2 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
    linarith only [hlo, this]

/-- **Within `372·2^p + 2` ulp**: `e2` within `2^p` ulp of `2^x`, `tiny` faithful. -/
theorem m1DFn_spec {tiny e2 : Exp [.f64] .f64} {p : ℕ} {N : ℤ} (hp : p ≤ 4)
    (ht : Exp2m1Spec64 (fun x => tiny.eval (.cons x .nil)) 0)
    (he : Exp2.Exp2Spec64 (fun x => e2.eval (.cons x .nil)) p)
    (hN0 : 0 ≤ N) (hN : (372 * 2 ^ p + 2 : ℝ) ≤ 2 ^ N) (name : String) :
    Exp2m1Spec64 (m1DFn tiny e2 name).run N := by
  obtain ⟨ht0, htinf, htnan, -, -, htz, htnz⟩ := ht
  obtain ⟨he0, ⟨heinf, -, henan, heI, heNI⟩⟩ := he
  beta_reduce at ht0 htz htnz he0 heinf henan heI heNI
  have hrun := m1DFn_run tiny e2 name
  have one_dec : Fin64 one64 ∧ val one64 = 1 := by
    have h := Mathri.F64.of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
    push_cast at h; exact h
  have h2N : (1 : ℝ) ≤ 2 ^ N := one_le_zpow₀ (by norm_num) hN0
  refine ⟨fun x hx hl => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrun]
    split_ifs with h7
    · obtain ⟨hf, hb⟩ := ht0 x hx hl
      refine ⟨hf, hb.trans ?_⟩
      rw [zpow_zero, one_mul]
      exact le_mul_of_one_le_left (le_trans (by positivity) (ulp64_ge_min _)) h2N
    · have hge := word_ge hx (c := 1016 * 2 ^ 52) (by norm_num) h7
      rw [show wordAbs (1016 * 2 ^ 52) = 1 / 128 by unfold wordAbs; norm_num] at hge
      obtain ⟨hFf, hF⟩ := he0 x hx hl
      rw [zpow_natCast] at hF
      set F := e2.eval (.cons x .nil)
      have hFlo : -1 ≤ val F := by
        have hZ := Mathri.Real.two_rpow_pos (val x)
        have hul := ulp_le_rel hZ
        have hP : (2 : ℝ) ^ p ≤ 16 := by
          calc (2 : ℝ) ^ p ≤ 2 ^ 4 := pow_le_pow_right₀ (by norm_num) hp
            _ = 16 := by norm_num
        have h1 := (abs_le.1 hF).1
        have h2 : 2 ^ p * ulp ((2 : ℝ) ^ val x) ≤ 16 * (1 / 2 ^ 52 * (2 : ℝ) ^ val x + 1 / 2 ^ 1074) :=
          mul_le_mul hP hul (le_trans (by positivity) (ulp64_ge_min _)) (by norm_num)
        have : (16 : ℝ) / 2 ^ 1074 ≤ 1 := by norm_num
        have h3 : (16 : ℝ) / 2 ^ 52 ≤ 1 := by norm_num
        nlinarith only [h1, h2, hZ, this, h3]
      have hyf := sub_one_fin hFf hFlo
      refine ⟨hyf, ?_⟩
      have hY : |val (F - one64) - (val F - 1)| ≤ u * |val F - 1| + η := by
        rw [sub_val hyf, one_dec.2]; exact round_err _
      refine (m1Fin_real hge hp hF hY).trans ?_
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (le_trans (by positivity) (ulp64_ge_min _))
  · have h7 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1016 * 2 ^ 52 := by
      intro hc
      have := (word_cmp hx (c := 1016 * 2 ^ 52) (by norm_num)).1 hc
      rw [show wordAbs (1016 * 2 ^ 52) = 1 / 128 by unfold wordAbs; norm_num] at this
      linarith only [(abs_lt.1 this).2, h]
    rw [hrun, ite_eq_right_iff.mpr (fun h => absurd h h7), heinf x hx h]
    decide +kernel
  · have h7 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1016 * 2 ^ 52 := by
      have hw := toNatBits_lt64 x
      have := sp64_nan_word hx
      omega
    rw [hrun, ite_eq_right_iff.mpr (fun h => absurd h h7)]
    unfold ExecFloat.Binary.isNaN at *
    rw [ExecFloat.Binary.toModel_hSub]
    exact Model.isNaN_sub_of_isNaN (Or.inl (henan x hx)) _
  · rw [hrun, ite_eq_right_iff.mpr (fun h => absurd h (by decide)), heI]; decide +kernel
  · rw [hrun, ite_eq_right_iff.mpr (fun h => absurd h (by decide)), heNI]; decide +kernel
  · rw [hrun, ite_eq_left_iff.mpr (fun h => absurd (by decide) h)]; exact htz
  · rw [hrun, ite_eq_left_iff.mpr (fun h => absurd (by decide) h)]; exact htnz

end Mathri.Exp2m1
