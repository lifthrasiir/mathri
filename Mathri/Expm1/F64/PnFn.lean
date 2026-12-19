/-
The binary64 `expm1` tiers, and the generic program behind them and the `exp10m1` tiers
(`Mathri.Exp10m1.F64.PnFn`): below a threshold `T` in magnitude a faithful program `tiny` of the
function, elsewhere `e(x) - 1` with a program `e` of the base function `G` (`e^x`, `10^x`):

    if (bits(x) & 0x7fffffffffffffff) < bits(T):   tiny(x)
    else:                                           e(x) - 1

From `T` up in magnitude `G(x) ≤ K·|G(x) - 1|`, so an `e` within `2^p` ulp of `G(x)` gives
`G(x) - 1` within `(2K·2^p + 2)` ulp (`subOne_real`). For `expm1`, `T = 17·2^-11` and `K = 121`
(`exp_le_121`): `mathri_exp_p1` gives `p9`, `mathri_exp_p9` gives `p17`. The ends come from
`tiny` (`±0`) and from `e` (`+∞`, `-∞`, NaN, overflow), the subtraction keeping them. The same
shape for `exp2m1` is `Mathri.Exp2m1.m1DFn`.
-/
module

public import Mathri.Expm1.Spec
public import Mathri.Exp.Spec
public import Mathri.IR
import Mathri.F64.Word
import Mathri.F64.Scale
import Mathri.F64.Ovf
import Mathri.F64.Class
import Mathri.F64.Ops
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SignedSemantics.Commutation

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The program, for any base -/

/-- `tiny` below the word `c` in magnitude, `e - 1` elsewhere. -/
def subOneIR (c : BitVec 64) (tiny e : Exp [.f64] .f64) : Exp [.f64] .f64 :=
  .ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word c))
    tiny (.sub64 e (.f64 0x3ff0000000000000))

/-- The program named `name`. -/
def subOneFn (c : BitVec 64) (tiny e : Exp [.f64] .f64) (name : String) : Fn1D :=
  ⟨name, subOneIR c tiny e⟩

/-- `1` in binary64. -/
def one64 : Binary64 := ExecFloat.Binary.ofNatBits 0x3ff0000000000000

theorem subOneFn_run (c : BitVec 64) (tiny e : Exp [.f64] .f64) (name : String) (x : Binary64) :
    (subOneFn c tiny e name).run x =
      if ExecFloat.Binary.toNatBits x % 2 ^ 63 < c.toNat then tiny.eval (.cons x .nil)
      else e.eval (.cons x .nil) - one64 := by
  unfold subOneFn Fn1D.run subOneIR Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, word64_abs_toNat]
  rfl

theorem one64_dec : Fin64 one64 ∧ val one64 = 1 := by
  have h := Mathri.F64.of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  push_cast at h; exact h

theorem inf_sub_one : inf64 - one64 = inf64 := by decide +kernel

theorem ninf_sub_one : zero64 - one64 = mone64 := by decide +kernel

/-! ## The error, for any base -/

/-- `ulp z ≤ 2^-52·z + 2^-1074` for `z > 0`. -/
private theorem ulp_le_rel {z : ℝ} (hz : 0 < z) : ulp z ≤ 1 / 2 ^ 52 * z + 1 / 2 ^ 1074 := by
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

/-- **The error of `e(x) - 1`** in real arithmetic, where `Z ≤ K·|Z - 1|`. -/
theorem subOne_real {Z F Y K : ℝ} {p : ℕ} (hZ : 0 < Z) (hK : Z ≤ K * |Z - 1|)
    (hw0 : 1 / 256 ≤ |Z - 1|) (hK0 : 0 ≤ K) (hK256 : K ≤ 256) (hp : p ≤ 9)
    (hF : |F - Z| ≤ 2 ^ p * ulp Z) (hY : |Y - (F - 1)| ≤ u * |F - 1| + η) :
    |Y - (Z - 1)| ≤ (2 * K * 2 ^ p + 2) * ulp (Z - 1) := by
  have hul := ulp_le_rel hZ
  have hU := ulp_ge (Z - 1)
  generalize ulp Z = uZ at hul hF
  generalize ulp (Z - 1) = U at hU ⊢
  set w := |Z - 1| with hwd
  have hP : (1 : ℝ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
  have hP9 : (2 : ℝ) ^ p ≤ 512 := by
    calc (2 : ℝ) ^ p ≤ 2 ^ 9 := pow_le_pow_right₀ (by norm_num) hp
      _ = 512 := by norm_num
  have e53 : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
  rw [e53] at hU
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  have hη : η = 1 / 2 ^ 1075 := by
    rw [show η = (2 : ℝ) ^ (-1075 : ℤ) from rfl]; norm_num
  rw [hu, hη] at hY
  have hw00 : 0 ≤ w := abs_nonneg _
  -- `|F - Z| ≤ D`
  set A := 2 ^ p * (K / 2 ^ 52) * w with hAd
  set D := 2 ^ p * (1 / 2 ^ 52 * (K * w) + 1 / 2 ^ 1074) with hDd
  have hD : |F - Z| ≤ D := by
    refine hF.trans ?_
    rw [hDd]
    refine mul_le_mul_of_nonneg_left (hul.trans ?_) (by positivity)
    have := mul_le_mul_of_nonneg_left hK (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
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
    have : 2 ^ p * (1 / 2 ^ 1074 : ℝ) ≤ 512 * (1 / 2 ^ 1074) :=
      mul_le_mul_of_nonneg_right hP9 (by norm_num)
    have h2 : 1 / 2 ^ 1000 * (1 / 256 : ℝ) ≤ 1 / 2 ^ 1000 * w :=
      mul_le_mul_of_nonneg_left hw0 (by norm_num)
    linarith only [this, h2]
  have hD' : D ≤ A + 1 / 2 ^ 1000 * w := by
    have e : D = A + 2 ^ p * (1 / 2 ^ 1074 : ℝ) := by rw [hDd, hAd]; ring
    rw [e]; linarith only [hsmall]
  have hη' : (1 / 2 ^ 1075 : ℝ) ≤ 1 / 2 ^ 1000 * w := by
    have h2 : 1 / 2 ^ 1000 * (1 / 256 : ℝ) ≤ 1 / 2 ^ 1000 * w :=
      mul_le_mul_of_nonneg_left hw0 (by norm_num)
    linarith only [h2]
  have hA : A ≤ 1 / 2 ^ 35 * w := by
    have h1 : 2 ^ p * (K / 2 ^ 52) ≤ 512 * (256 / 2 ^ 52 : ℝ) :=
      mul_le_mul hP9 (div_le_div_of_nonneg_right hK256 (by norm_num)) (by positivity)
        (by norm_num)
    have h2 := mul_le_mul_of_nonneg_right h1 hw00
    rw [hAd]
    have : (512 * (256 / 2 ^ 52 : ℝ)) = 1 / 2 ^ 35 := by norm_num
    linarith only [h2, this]
  have hU0 : 0 ≤ U := le_trans (by positivity) hU
  have hfin : |Y - (Z - 1)| ≤ (2 * K * 2 ^ p + 2) * (1 / 2 ^ 53 * w) := by
    have e : (2 * K * 2 ^ p + 2) * (1 / 2 ^ 53 * w) = A + 2 * (1 / 2 ^ 53 * w) := by
      rw [hAd]; ring
    rw [e]
    have h1 : 1 / 2 ^ 53 * D ≤ 1 / 2 ^ 53 * (1 / 2 ^ 35 * w + 1 / 2 ^ 1000 * w) :=
      mul_le_mul_of_nonneg_left (by linarith only [hD', hA]) (by norm_num)
    have h2 : 1 / 2 ^ 53 * (1 / 2 ^ 35 * w + 1 / 2 ^ 1000 * w) + 1 / 2 ^ 1000 * w +
        1 / 2 ^ 1000 * w ≤ 1 / 2 ^ 53 * w := by
      have k : (1 / 2 ^ 53 * (1 / 2 ^ 35) + 1 / 2 ^ 53 * (1 / 2 ^ 1000) + 1 / 2 ^ 1000 +
          1 / 2 ^ 1000 : ℝ) ≤ 1 / 2 ^ 53 := by norm_num
      have := mul_le_mul_of_nonneg_right k hw00
      linarith only [this]
    linarith only [hYZ, h1, hD', h2, hη']
  refine hfin.trans ?_
  have : 0 ≤ 2 * K * 2 ^ p + 2 := by positivity
  exact mul_le_mul_of_nonneg_left hU this

private theorem sub_one_fin {F : Binary64} (hF : Fin64 F) (hlo : -1 ≤ val F) : Fin64 (F - one64) := by
  unfold Fin64 ExecFloat.Binary.isFinite
  rw [ExecFloat.Binary.toModel_hSub]
  refine Model.isFinite_sub_of_abs_toReal_sub_le_posMaxFinite _ _ fmt_ieee hF one64_dec.1 ?_
  change |val F - val one64| ≤ _
  rw [one64_dec.2]
  rcases le_or_gt 1 (val F) with h | h
  · refine le_trans ?_ (abs_val_le_max hF)
    rw [abs_of_nonneg (by linarith only [h]), abs_of_nonneg (by linarith only [h])]
    linarith only
  · refine le_trans ?_ big_le_posMax
    rw [abs_of_neg (by linarith only [h])]
    have : (2 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
    linarith only [hlo, this]

/-- **The finite case, for any base**: on a finite `x`, `tiny` faithful below the word `c` and
`e` within `2^p` ulp of `G(x)` from it up, where `G(x) ≤ K·|G(x) - 1|`. -/
theorem subOne_fin {G : ℝ → ℝ} {K : ℝ} {c : ℕ} {p : ℕ} {N : ℤ} {x t e : Binary64}
    (hc : 2 ^ 52 ≤ c) (hG : 0 < G (val x))
    (hKG : wordAbs c ≤ |val x| → G (val x) ≤ K * |G (val x) - 1| ∧ 1 / 256 ≤ |G (val x) - 1|)
    (hK0 : 0 ≤ K) (hK : K ≤ 256) (hp : p ≤ 9) (hN0 : 0 ≤ N)
    (hN : 2 * K * 2 ^ p + 2 ≤ (2 : ℝ) ^ N) (hx : Fin64 x)
    (ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < c →
      Fin64 t ∧ |val t - (G (val x) - 1)| ≤ ulp (G (val x) - 1))
    (he : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < c →
      Fin64 e ∧ |val e - G (val x)| ≤ 2 ^ p * ulp (G (val x))) :
    Fin64 (if ExecFloat.Binary.toNatBits x % 2 ^ 63 < c then t else e - one64) ∧
      |val (if ExecFloat.Binary.toNatBits x % 2 ^ 63 < c then t else e - one64) -
        (G (val x) - 1)| ≤ 2 ^ N * ulp (G (val x) - 1) := by
  have h2N : (1 : ℝ) ≤ 2 ^ N := one_le_zpow₀ (by norm_num) hN0
  split_ifs with h7
  · obtain ⟨hf, hb⟩ := ht h7
    exact ⟨hf, hb.trans (le_mul_of_one_le_left (le_trans (by positivity) (ulp64_ge_min _)) h2N)⟩
  · have hge := word_ge hx hc h7
    obtain ⟨hKx, hw0⟩ := hKG hge
    obtain ⟨hFf, hF⟩ := he h7
    have hFlo : -1 ≤ val e := by
      have hul := ulp_le_rel hG
      have hP : (2 : ℝ) ^ p ≤ 512 := by
        calc (2 : ℝ) ^ p ≤ 2 ^ 9 := pow_le_pow_right₀ (by norm_num) hp
          _ = 512 := by norm_num
      have h1 := (abs_le.1 hF).1
      have h2 : 2 ^ p * ulp (G (val x)) ≤ 512 * (1 / 2 ^ 52 * G (val x) + 1 / 2 ^ 1074) :=
        mul_le_mul hP hul (le_trans (by positivity) (ulp64_ge_min _)) (by norm_num)
      linarith only [h1, h2, hG]
    have hyf := sub_one_fin hFf hFlo
    refine ⟨hyf, ?_⟩
    have hY : |val (e - one64) - (val e - 1)| ≤ u * |val e - 1| + η := by
      rw [sub_val hyf, one64_dec.2]; exact round_err _
    refine (subOne_real hG hKx hw0 hK0 hK hp hF hY).trans ?_
    exact mul_le_mul_of_nonneg_right hN (le_trans (by positivity) (ulp64_ge_min _))

/-! ## `expm1` -/

/-- From `17·2^-11` up in magnitude, `e^X ≤ 121·|e^X - 1|` and `1/256 ≤ |e^X - 1|`. -/
theorem exp_le_121 {X : ℝ} (hX : 17 / 2048 ≤ |X|) :
    Real.exp X ≤ 121 * |Real.exp X - 1| ∧ 1 / 256 ≤ |Real.exp X - 1| := by
  rcases le_or_gt 0 X with h0 | h0
  · rw [abs_of_nonneg h0] at hX
    have hq := Real.quadratic_le_exp_of_nonneg h0
    have hX2 : (17 / 2048 : ℝ) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by norm_num) hX 2
    have h1 : 121 / 120 ≤ Real.exp X := by linarith only [hq, hX, hX2]
    rw [abs_of_nonneg (by linarith only [h1])]
    constructor <;> linarith only [h1]
  · rw [abs_of_neg h0] at hX
    have hm := Real.add_one_le_exp (-X)
    have hmul : Real.exp X * Real.exp (-X) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hE := Real.exp_pos X
    have h2 : 2065 / 2048 ≤ Real.exp (-X) := by linarith only [hm, hX]
    have h3 := mul_le_mul_of_nonneg_left h2 hE.le
    have h1 : Real.exp X ≤ 2048 / 2065 := by linarith only [h3, hmul]
    rw [abs_of_neg (by linarith only [h1])]
    constructor <;> linarith only [h1]

/-- The `expm1` tier: `tiny` below `17·2^-11`, `e - 1` elsewhere. -/
def em1PnFn (tiny e : Exp [.f64] .f64) (name : String) : Fn1D :=
  subOneFn 0x3f81000000000000#64 tiny e name

private theorem wT : wordAbs (0x3f81000000000000 : ℕ) = 17 / 2048 := by unfold wordAbs; norm_num

/-- **Within `2^N` ulp, where `242·2^p + 2 ≤ 2^N`**: `e` within `2^p` ulp of `e^x`, `tiny`
faithful. -/
theorem em1PnFn_spec {tiny e : Exp [.f64] .f64} {p : ℕ} {N : ℤ} (hp : p ≤ 9)
    (ht : Expm1Spec64 (fun x => tiny.eval (.cons x .nil)) 0)
    (he : Exp.ExpSpec64 (fun x => e.eval (.cons x .nil)) p)
    (hN0 : 0 ≤ N) (hN : (242 * 2 ^ p + 2 : ℝ) ≤ 2 ^ N) (name : String) :
    Expm1Spec64 (em1PnFn tiny e name).run N := by
  obtain ⟨ht0, htinf, htnan, -, -, htz⟩ := ht
  obtain ⟨he0, ⟨heinf, -, henan, heI, heNI⟩⟩ := he
  beta_reduce at ht0 htz he0 heinf henan heI heNI
  have hrun : ∀ x, (em1PnFn tiny e name).run x =
      if ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3f81000000000000 then tiny.eval (.cons x .nil)
      else e.eval (.cons x .nil) - one64 := fun x => subOneFn_run _ tiny e name x
  -- inputs from `1` up in magnitude take `e - 1`
  have hbig : ∀ x : Binary64, Fin64 x → 1 ≤ |val x| →
      ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3f81000000000000 := by
    intro x hx h hc'
    have := (word_cmp hx (c := 0x3f81000000000000) (by norm_num)).1 hc'
    rw [wT] at this
    linarith only [this, h]
  refine ⟨fun x hx hl => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_, ?_⟩
  · rw [hrun]
    have := subOne_fin (G := Real.exp) (K := 121) (p := p) (N := N) (t := tiny.eval (.cons x .nil))
      (e := e.eval (.cons x .nil)) (by norm_num) (Real.exp_pos _)
      (fun h => exp_le_121 (wT ▸ h)) (by norm_num) (by norm_num) hp hN0
      (by linarith only [hN]) hx (fun _ => by
        obtain ⟨hf, hb⟩ := ht0 x hx hl; rw [zpow_zero, one_mul] at hb; exact ⟨hf, hb⟩)
      (fun _ => by obtain ⟨hf, hb⟩ := he0 x hx hl; rw [zpow_natCast] at hb; exact ⟨hf, hb⟩)
    exact this
  · have hl2 : (1 : ℝ) ≤ Real.log 2 * 1024 := by
      have := Real.log_two_gt_d9
      linarith only [this]
    have h7 := hbig x hx (by rw [abs_of_nonneg (by linarith only [h, hl2])]; linarith only [h, hl2])
    rw [hrun, ite_eq_right_iff.mpr (fun h => absurd h h7), heinf x hx h, inf_sub_one]
  · have h7 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3f81000000000000 := by
      have hw := toNatBits_lt64 x
      have := sp64_nan_word hx
      omega
    rw [hrun, ite_eq_right_iff.mpr (fun h => absurd h h7)]
    unfold ExecFloat.Binary.isNaN at *
    rw [ExecFloat.Binary.toModel_hSub]
    exact Model.isNaN_sub_of_isNaN (Or.inl (henan x hx)) _
  · rw [hrun, ite_eq_right_iff.mpr (fun h => absurd h (by decide)), heI, inf_sub_one]
  · rw [hrun, ite_eq_right_iff.mpr (fun h => absurd h (by decide)), heNI, ninf_sub_one]
  · intro x hx h0
    have h7 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3f81000000000000 := by
      by_contra hc'
      have := word_ge hx (c := 0x3f81000000000000) (by norm_num) hc'
      rw [wT, h0] at this; norm_num at this
    rw [hrun, ite_eq_left_iff.mpr (fun h => absurd h7 h)]
    exact htz x hx h0

end Mathri.Expm1
