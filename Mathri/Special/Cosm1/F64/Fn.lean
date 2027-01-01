/-
`cosm1` in binary64 (`cdFn`), with FMA or without (`Mathri.F64.FmaChoice`), within an ulp:

    x = ±0          +0
    |x| < 2^-26     (-x/2)·x, the one rounding of `-x²/2`                       (`small_spec`)
    otherwise       -2·sin²(|x|/2), from the pair of `Mathri.Special.Sin.sinAPC`        (`Mathri.Special.Cosm1.sqPair`)
    ±∞, NaN         NaN
-/
module

public import Mathri.Special.Cosm1.F64.Pair
public import Mathri.Special.Cosm1.Spec
public import Mathri.Special.F64.WideShell
public import Mathri.Special.Sin.F64.AbsPair
import Mathri.Special.Cosm1.Real
import Mathri.F64.Word
import Mathri.Sin.F64.PHR
import Mathri.F64.Class
import Mathri.F64.EFT

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Cosm1.F64

open Mathri.IR Mathri.F64 Mathri.NoFma Mathri.Special.Sin FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option linter.concreteInstances false

variable [FmaChoice]

/-- Below `2^-26`, in the context `[|x|'s word, x]`. -/
def cdSmall : Exp [.u64, .f64] .f64 :=
  .ite (.eq (v# 0) (.word (0#64))) (.ofBits64 (.word (0#64)))
    (.mul64 (.mul64 (.f64 0xbfe0000000000000) (v# 1)) (v# 1))

/-- The model of `cdSmall`. -/
def cdSmallF (w : BitVec 64) (x : Binary64) : Binary64 :=
  if w = 0#64 then zero64 else d64 0xbfe0000000000000 * x * x

/-- `-2·sin²(|x|/2)`, in the context `[|x|'s word, x]`. -/
def cdK : Exp [.u64, .f64] .f64 :=
  .unpack (sinAPCIR (.mul64 (.ofBits64 (v# 0)) (.f64 0x3fe0000000000000))) sqPairIR

/-- The model of `cdK`. -/
def cdKF (w : BitVec 64) : Binary64 :=
  let r := sinAPC (d64 w.toNat * d64 0x3fe0000000000000)
  sqPair r.1 r.2

/-- The program. -/
def cdFn (name : String) : Fn1D :=
  ⟨name, shellIR (0x3e50000000000000#64) (0x7ff8000000000000#64) cdSmall cdK⟩

theorem cdFn_run (name : String) : (cdFn name).run =
    shellF (0x3e50000000000000#64) (0x7ff8000000000000#64) cdSmallF (fun w _ => cdKF w) := by
  refine shellIR_run _ _ _ _ _ _ _ (fun w x => ?_) (fun w x => ?_)
  · unfold cdSmall cdSmallF
    simp only [Exp.eval, Exp.evalP, Env.get, decide_eq_true_eq]
    rfl
  · unfold cdK cdKF
    simp only [Exp.eval, Exp.evalP, sinAPCIR_eval, Env.pushT, Env.get]
    exact sqPairIR_eval _ _ _

omit [FmaChoice] in
/-- **`(-x/2)·x`** is `cos x - 1` within an ulp for `|x| < 2^-26`. -/
theorem small_spec {x : Binary64} (hx : Fin64 x) (h : |val x| < 1 / 2 ^ 26) :
    Fin64 (d64 0xbfe0000000000000 * x * x) ∧
      |val (d64 0xbfe0000000000000 * x * x) - cosm1R (val x)| ≤ ulp (cosm1R (val x)) := by
  obtain ⟨f2, e2⟩ := of_decodes (w := 0xbfe0000000000000) (q := -1 / 2) (by decide +kernel)
  push_cast at e2
  have ax := abs_nonneg (val x)
  have h26 : (1 : ℝ) / 2 ^ 26 ≤ 1 := by norm_num
  have em : |(-1 / 2 : ℝ) * val x| = 1 / 2 * |val x| := by
    rw [abs_mul]; norm_num
  have fm : Fin64 (d64 0xbfe0000000000000 * x) := mul_fin f2 hx (small_big (by
    rw [e2, em]; linarith only [h, h26, ax]))
  have vm := mul_val fm
  rw [e2] at vm
  have hS := cosm1_small h.le
  have hu := ulp_ge (cosm1R (val x))
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  have hc0 := abs_nonneg (cosm1R (val x))
  -- the product's factor is exact, or everything is tiny
  have hm : val (d64 0xbfe0000000000000 * x) = -1 / 2 * val x ∨
      (|val x| ≤ 1 / 2 ^ 600 ∧ |val (d64 0xbfe0000000000000 * x)| ≤ 1) := by
    obtain ⟨m, e, hv, hm, he⟩ := onGrid_val hx
    by_cases he1 : e = -1074
    · right
      have hx1 : |val x| ≤ 1 / 2 ^ 600 := by
        rw [hv, he1, abs_mul, abs_of_pos (two_zpow_pos _)]
        have h1 : |(m : ℝ)| ≤ 2 ^ 53 := by exact_mod_cast hm.le
        calc |(m : ℝ)| * 2 ^ (-1074 : ℤ) ≤ 2 ^ 53 * 2 ^ (-1074 : ℤ) := by gcongr
          _ = 2 ^ (-1021 : ℤ) := by
              rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
          _ ≤ 2 ^ (-600 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
          _ = 1 / 2 ^ 600 := by rw [zpow_neg, one_div]; norm_cast
      refine ⟨hx1, ?_⟩
      rw [vm]
      have k1 := rnU (-1 / 2 * val x)
      have k2 := abs_sub_abs_le_abs_sub (Model.roundAt fmt (-1 / 2 * val x)) (-1 / 2 * val x)
      have k3 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 4 := by
        apply one_div_le_one_div_of_le (by norm_num)
        calc (4 : ℝ) = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      have k4 : (1 : ℝ) / 2 ^ 26 ≤ 1 / 4 := by norm_num
      rw [em] at k1 k2
      linarith only [k1, k2, k3, k4, h, ax]
    · left
      rw [vm]
      refine roundAt_of_onGrid ⟨-m, e - 1, ?_, by rwa [abs_neg], by omega⟩
      rw [hv, zpow_sub_one₀ (by norm_num)]; push_cast; ring
  have hmb : |val (d64 0xbfe0000000000000 * x)| ≤ 1 := by
    rcases hm with h1 | h1
    · rw [h1, em]; linarith only [h, h26, ax]
    · exact h1.2
  have hpb : |val (d64 0xbfe0000000000000 * x) * val x| ≤ 1 := by
    rw [abs_mul]
    calc _ ≤ 1 * 1 := mul_le_mul hmb (h.le.trans h26) ax (by norm_num)
      _ = 1 := by norm_num
  have fp : Fin64 (d64 0xbfe0000000000000 * x * x) := mul_fin fm hx (small_big (by
    linarith only [hpb]))
  refine ⟨fp, ?_⟩
  rw [mul_val fp]
  refine faithful ?_
  rcases hm with h1 | ⟨h1, h2⟩
  · rw [h1, show -1 / 2 * val x * val x = -(val x ^ 2 / 2) by ring]
    linarith only [hS, hu, hc0]
  · -- both sides are below `2^-600·2^-…`
    have k1 : |val (d64 0xbfe0000000000000 * x) * val x| ≤ 1 / 2 ^ 1100 := by
      have hm2 : |val (d64 0xbfe0000000000000 * x)| ≤ 1 / 2 ^ 550 := by
        rw [vm]
        have k1 := roundAt_err (-1 / 2 * val x)
        have k2 := abs_sub_abs_le_abs_sub (Model.roundAt fmt (-1 / 2 * val x)) (-1 / 2 * val x)
        have k3 : η ≤ 1 / 2 ^ 600 := by
          unfold η
          rw [show (1 : ℝ) / 2 ^ 600 = 2 ^ (-600 : ℤ) by rw [zpow_neg, one_div]; norm_cast]
          exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        have k4 : u = 1 / 2 ^ 53 := by norm_num [u]
        have k5 : 4 * ((1 : ℝ) / 2 ^ 600) ≤ 1 / 2 ^ 550 := by
          rw [show (2 : ℝ) ^ 600 = 2 ^ 550 * 2 ^ 50 by rw [← pow_add], one_div, mul_inv, one_div]
          have : (0 : ℝ) ≤ (2 ^ 550 : ℝ)⁻¹ := by positivity
          generalize ((2 : ℝ) ^ 550)⁻¹ = c at this ⊢
          norm_num
          linarith only [this]
        rw [em, k4] at k1
        rw [em] at k2
        linarith only [k1, k2, k3, k5, h1, ax]
      rw [abs_mul]
      calc _ ≤ 1 / 2 ^ 550 * (1 / 2 ^ 600) := mul_le_mul hm2 h1 ax (by positivity)
        _ = 1 / 2 ^ 1150 := by rw [div_mul_div_comm, one_mul, ← pow_add]
        _ ≤ 1 / 2 ^ 1100 := by
            apply one_div_le_one_div_of_le (by positivity)
            exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    have k2 : |cosm1R (val x)| ≤ 1 / 2 ^ 1100 := by
      refine (cosm1_le _).trans ?_
      rw [← sq_abs]
      have : |val x| ^ 2 ≤ (1 / 2 ^ 600) ^ 2 := by gcongr
      have e3 : ((1 : ℝ) / 2 ^ 600) ^ 2 ≤ 1 / 2 ^ 1100 := by
        rw [div_pow, one_pow, ← pow_mul]
        apply one_div_le_one_div_of_le (by positivity)
        exact pow_le_pow_right₀ (by norm_num) (by norm_num)
      have p0 : 0 ≤ |val x| ^ 2 := by positivity
      linarith only [this, e3, p0]
    have k3 := ulp64_ge_min (cosm1R (val x))
    have k4 : (1 : ℝ) / 2 ^ 1100 + 1 / 2 ^ 1100 ≤ 2 ^ (-1074 : ℤ) / 2 := by
      rw [zpow_neg, show ((2 : ℝ) ^ (1074 : ℤ)) = 2 ^ 1074 by norm_cast,
        show (2 : ℝ) ^ 1100 = 2 ^ 1074 * 2 ^ 26 by rw [← pow_add], one_div, mul_inv]
      have : (0 : ℝ) ≤ (2 ^ 1074 : ℝ)⁻¹ := by positivity
      generalize ((2 : ℝ) ^ 1074)⁻¹ = c at this ⊢
      norm_num
      linarith only [this]
    have k5 := abs_sub (val (d64 0xbfe0000000000000 * x) * val x) (cosm1R (val x))
    generalize (2 : ℝ) ^ (-1074 : ℤ) = c at k3 k4
    generalize (1 : ℝ) / 2 ^ 1100 = b at k1 k2 k4
    linarith only [k1, k2, k3, k4, k5]

omit [FmaChoice] in
/-- `|x|/2`, exactly. -/
theorem half_abs {x : Binary64} (hx : Fin64 x) (h : 1 / 2 ^ 26 ≤ |val x|) :
    Fin64 (d64 (absW x).toNat * d64 0x3fe0000000000000) ∧
      val (d64 (absW x).toNat * d64 0x3fe0000000000000) = |val x| / 2 := by
  have hn := word_normal (le_trans (by norm_num) h)
  obtain ⟨fa, -, e1, e3⟩ := sp64_abs hx hn
  rw [← e3] at e1
  obtain ⟨fh, eh⟩ := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
  push_cast at eh
  have fy : Fin64 (d64 (absW x).toNat * d64 0x3fe0000000000000) := mul_fin fa fh (by
    rw [e1, eh, abs_mul, abs_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h1 := Mathri.Sin.abs_val_lt_1024 hx
    rw [show (1024 : ℤ) = 1023 + 1 by norm_num, zpow_add₀ (by norm_num), zpow_one] at h1
    linarith only [h1])
  have vy : val (d64 (absW x).toNat * d64 0x3fe0000000000000) = |val x| / 2 := by
    rw [mul_exact fy ?_, e1, eh]
    · ring
    · rw [eh]
      have h2 : (2 : ℝ) ^ (-26 : ℤ) ≤ |val (d64 (absW x).toNat)| := by
        rw [e1, abs_abs]; exact le_trans (by norm_num) h
      obtain ⟨m, e, hv, hm, he⟩ := onGrid_val fa
      have he' : -1074 ≤ e - 1 := by
        by_contra hc
        have h1 : e ≤ -1000 := by omega
        rw [hv, abs_mul, abs_of_pos (two_zpow_pos e)] at h2
        have h3 : |(m : ℝ)| ≤ 2 ^ 53 := by exact_mod_cast hm.le
        have h4 : (2 : ℝ) ^ e ≤ 2 ^ (-1000 : ℤ) := zpow_le_zpow_right₀ (by norm_num) h1
        have h5 : |(m : ℝ)| * 2 ^ e ≤ 2 ^ 53 * 2 ^ (-1000 : ℤ) :=
          mul_le_mul h3 h4 (two_zpow_pos e).le (by norm_num)
        have h6 : (2 : ℝ) ^ 53 * 2 ^ (-1000 : ℤ) = 2 ^ (-947 : ℤ) := by
          rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
        have h7 : (2 : ℝ) ^ (-947 : ℤ) < 2 ^ (-26 : ℤ) :=
          zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
        rw [h6] at h5
        linarith only [h2, h5, h7]
      exact ⟨m, e - 1, by rw [hv, zpow_sub_one₀ (by norm_num)]; ring, hm, he'⟩
  exact ⟨fy, vy⟩

/-- **The kernel** for `|x| ≥ 2^-26`. -/
theorem main_spec {x : Binary64} (hx : Fin64 x) (h : 1 / 2 ^ 26 ≤ |val x|) :
    Fin64 (cdKF (bits64 x &&& 0x7fffffffffffffff#64)) ∧
      |val (cdKF (bits64 x &&& 0x7fffffffffffffff#64)) - cosm1R (val x)| ≤ ulp (cosm1R (val x)) := by
  obtain ⟨fy, vy⟩ := half_abs hx h
  unfold cdKF
  dsimp only
  obtain ⟨f1, f2, h1, h2, h3⟩ := sinAPC_spec fy (by rw [vy]; linarith only [h])
  rw [← cosm1_abs (val x), cosm1_half, ← vy]
  exact sqPair_spec f1 f2 h3 (Real.abs_sin_le_one _) h1 h2

omit [FmaChoice] in
/-- **`cosm1` within an ulp** on every finite input, for a kernel `k` that is so from `2^-26` up. -/
theorem cdShell_spec {k : BitVec 64 → Binary64}
    (hk : ∀ {x : Binary64}, Fin64 x → 1 / 2 ^ 26 ≤ |val x| → Fin64 (k (bits64 x &&& 0x7fffffffffffffff#64)) ∧
      |val (k (bits64 x &&& 0x7fffffffffffffff#64)) - cosm1R (val x)| ≤ ulp (cosm1R (val x))) :
    Cosm1Spec64 (shellF (0x3e50000000000000#64) (0x7ff8000000000000#64) cdSmallF (fun w _ => k w)) 0 := by
  have eT : (0x3e50000000000000#64).toNat = 0x3e50000000000000 := rfl
  have eW : wordAbs 0x3e50000000000000 = 1 / 2 ^ 26 := by unfold wordAbs; norm_num
  refine ⟨fun x hx => ?_, fun x hx h0 => ?_, ?_, ?_, fun x hx => shellF_nan hx⟩
  · rw [zpow_zero, one_mul]
    by_cases h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e50000000000000
    · rw [shellF_small hx (by rw [eT]; exact h)]
      have h1 := (word_cmp hx (c := 0x3e50000000000000) (by norm_num)).1 h
      rw [eW] at h1
      unfold cdSmallF
      split_ifs with hw
      · have hv : val x = 0 := by
          have := word64_abs_toNat x
          rw [hw] at this
          exact (zero_of_magword (x := x) this.symm).2
        have hc : cosm1R 0 = 0 := by unfold cosm1R; rw [Real.cos_zero, sub_self]
        rw [hv, hc, zero64_spec.2, sub_self, abs_zero]
        exact ⟨zero64_spec.1, le_trans (by positivity) (ulp64_ge_min 0)⟩
      · exact small_spec hx h1
    · rw [shellF_fin hx (by rw [eT]; exact h)]
      have h1 := word_ge hx (c := 0x3e50000000000000) (by norm_num) h
      rw [eW] at h1
      exact hk hx h1
  · have hw := sp64_zero hx h0
    rw [shellF_small hx (by rw [hw, eT]; norm_num)]
    unfold cdSmallF
    rw [ite_eq_left]
    apply BitVec.eq_of_toNat_eq
    rw [word64_abs_toNat, hw]; rfl
  · rw [shellF_inf.1]; exact sp64_isNaN_nan
  · rw [shellF_inf.2]; exact sp64_isNaN_nan

/-- **`cosm1` within an ulp** on every finite input. -/
theorem cdFn_spec (name : String) : Cosm1Spec64 (cdFn name).run 0 := by
  rw [cdFn_run]; exact cdShell_spec main_spec

end Mathri.Special.Cosm1.F64
