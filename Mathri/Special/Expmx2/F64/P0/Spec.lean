/-
`mathri_expmx2_p0`, faithful with no axiom and no FMA: on `a = |x|`, `a² = p + e` exactly (Dekker's
product) and `e^(-p - e)` by `exp`'s kernel (`Mathri.Special.Ndtr.ddKer`, `Mathri.Special.Ndtr.shellF`); `1` below
`2^-28`, `+0` from `27.2890625` on.
-/
module

public import Mathri.Special.Ndtr.F64.Square
public import Mathri.Special.Expmx2.Promise
import Mathri.F64.EFT
import Mathri.F64.Scale
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Special.Expmx2

open Mathri.IR Mathri.F64 Mathri.Special.Ndtr FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The end of the main path, `27.2890625`: from there `e^(-a²) < 2^-1074`. -/
def wHi64 : BitVec 64 := 0x403b4a0000000000#64

/-- The word after the greatest binary64 `a` with `a² ≤ 1022·log 2`: below it the result is
normal. -/
def wSub : BitVec 64 := 0x403a9d9fa9a5cf0a#64

private theorem one64 : Fin64 (f64w 0x3ff0000000000000) ∧ val (f64w 0x3ff0000000000000) = 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  exact ⟨f, by unfold f64w; rw [v]; norm_num⟩

private theorem zero64' : Fin64 (f64w (0#64).toNat) ∧ val (f64w (0#64).toNat) = 0 := by
  obtain ⟨f, v⟩ := of_decodes (w := (0#64).toNat) (q := 0) (by decide +kernel)
  exact ⟨f, by unfold f64w; rw [v]; norm_num⟩

theorem expmx2_abs64 (x : ℝ) : expmx2 |x| = expmx2 x := by unfold expmx2; rw [sq_abs]

private theorem expmx2_pos' (x : ℝ) : 0 < expmx2 x := Real.exp_pos _

private theorem wa_hi : wordAbs 0x403b4a0000000000 = 3493 / 128 := by unfold wordAbs; norm_num
private theorem wa_sub : wordAbs 0x403a9d9fa9a5cf0a = 7491658466053898 / 2 ^ 48 := by
  unfold wordAbs; norm_num
private theorem wa_sub' : wordAbs 0x403a9d9fa9a5cf09 = 7491658466053897 / 2 ^ 48 := by
  unfold wordAbs; norm_num

/-- `-a²` as a pair. -/
def nsqDD (a : Binary64) : Binary64 × Binary64 := (-(sqDD a).1, -(sqDD a).2)

/-- `nsqDD` as a program. -/
def nsqDDIR : PairIR := fun {_} =>
  .unpack sqDDIR (.tcons (.neg64 (v# 1)) (.tcons (.neg64 (v# 0)) .tnil))

theorem nsqDDIR_Eval : PairIR.Eval nsqDDIR nsqDD := by
  intro pool Γ a ρ
  have h := sqDDIR_Eval
  unfold PairIR.Eval at h
  simp only [nsqDDIR, Exp.evalP, h, Env.pushT, List.reverseAux, Env.get]
  rfl

/-- From the end of the main path on, the value is at most `2^-1074`. -/
private theorem tail_le {v : ℝ} (h : 3493 / 128 ≤ v) : expmx2 v ≤ 2 ^ (-1074 : ℤ) := by
  have h1 := pow_le_pow_left₀ (by norm_num) h 2
  have l2 := ln2_num.2
  have e : (2 : ℝ) ^ (-1074 : ℤ) = Real.exp (-(((1074 : ℕ) : ℝ) * Real.log 2)) := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), zpow_neg]; norm_num
  rw [e]
  refine Real.exp_le_exp.2 ?_
  norm_num at h1 l2 ⊢
  linarith only [h1, l2]

/-- Below `2^-28` the result is `1`. -/
private theorem tiny_ok {v : ℝ} (h0 : 0 ≤ v) (h : v < 1 / 2 ^ 28) :
    Fin64 (f64w 0x3ff0000000000000) ∧
      |val (f64w 0x3ff0000000000000) - expmx2 v| ≤ ulp (expmx2 v) := by
  obtain ⟨f1, v1⟩ := one64
  refine ⟨f1, ?_⟩
  have h2 : v ^ 2 ≤ (1 / 2 ^ 28) ^ 2 := pow_le_pow_left₀ h0 h.le 2
  have h20 : 0 ≤ v ^ 2 := by positivity
  have hb := Real.abs_exp_sub_one_le (x := -v ^ 2) (by rw [abs_neg, abs_of_nonneg h20]; exact h2.trans (by norm_num))
  rw [abs_neg, abs_of_nonneg h20] at hb
  have hb' : |expmx2 v - 1| ≤ 1 / 2 ^ 55 := by
    refine hb.trans ?_
    norm_num at h2 ⊢; linarith only [h2]
  have hg := ulp_ge (expmx2 v)
  rw [abs_of_pos (show 0 < expmx2 v from Real.exp_pos _), show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hg
  rw [v1, abs_sub_comm]
  have := (abs_le.1 hb').1
  linarith only [this, hg, hb']

private theorem main_ok {a : Binary64} (fa : Fin64 a) (h1 : 1 / 2 ^ 28 ≤ val a)
    (h2 : ExecFloat.Binary.toNatBits a < wHi64.toNat) :
    Fin64 (Exp2.e64MainG wSub (ddKer En nsqDD) a) ∧
      |val (Exp2.e64MainG wSub (ddKer En nsqDD) a) - expmx2 (val a)| ≤ ulp (expmx2 (val a)) := by
  have ha0 : 0 ≤ val a := le_trans (by norm_num) h1
  have hw : ExecFloat.Binary.toNatBits a % 2 ^ 63 = ExecFloat.Binary.toNatBits a :=
    Nat.mod_eq_of_lt (by rw [show wHi64.toNat = 0x403b4a0000000000 from rfl] at h2; omega)
  have hv := mag_le fa ha0 (by norm_num) wa_hi (by
    rw [hw]; rw [show wHi64.toNat = 0x403b4a0000000000 from rfl] at h2; omega)
  obtain ⟨g1, g2, e1, e2⟩ := sqDD_spec fa h1 (by linarith only [hv])
  have hs := pow_le_pow_left₀ ha0 hv 2
  have hs0 : 0 ≤ val a ^ 2 := by positivity
  obtain ⟨l1, l2⟩ := ln2_num
  have hs' : val a ^ 2 ≤ 7448 / 10 := by norm_num at hs ⊢; linarith only [hs]
  have he : |val (sqDD a).2| ≤ 1 / 2 ^ 43 := by
    refine e2.trans ?_
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 := by norm_num
    linarith only [hs', this]
  have v1 : val (nsqDD a).1 = -val (sqDD a).1 := val_neg g1
  have v2 : val (nsqDD a).2 = -val (sqDD a).2 := val_neg g2
  have hL := Mathri.Real.log2_pos
  have hr : expmx2 (val a) = Real.exp (-val a ^ 2) := rfl
  rw [hr]
  refine main_exp (neg_fin g1) (neg_fin g2) (by rw [v2, abs_neg]; exact he.trans (by norm_num))
    (by rw [v1, v2, show -val (sqDD a).1 + -val (sqDD a).2 - -val a ^ 2 = 0 by rw [← e1]; ring,
        abs_zero]; positivity) ?_ ?_ ?_ ?_
  · norm_num at l1 ⊢; linarith only [hs', l1]
  · have : 0 ≤ (1024 - 1 / 2 ^ 45) * Real.log 2 := mul_nonneg (by norm_num) hL.le
    linarith only [this, hs0]
  · rw [v1]
    have h3 := (abs_le.1 he).2
    linarith only [h3, e1, hs0, l1]
  · rw [show wSub.toNat = 0x403a9d9fa9a5cf0a from rfl]
    constructor
    · intro h
      have := pow_le_pow_left₀ ha0 (mag_le fa ha0 (by norm_num) wa_sub' (by rw [hw]; omega)) 2
      norm_num at this l1 ⊢
      linarith only [this, l1]
    · intro h
      by_contra hc
      have := pow_le_pow_left₀ (by norm_num) (le_mag fa ha0 (by norm_num) wa_sub (by rw [hw]; omega)) 2
      norm_num at this l2 h
      linarith only [this, l2, h]

/-- **The program is faithful** (`_p0`). -/
theorem p0_spec (name : String) :
    Spec64 (⟨name, shellIR wTinySq wHi64 wSub 0x3ff0000000000000 0#64 nsqDDIR⟩ : Fn1D).run 0 := by
  rw [show (⟨name, shellIR wTinySq wHi64 wSub 0x3ff0000000000000 0#64 nsqDDIR⟩ : Fn1D).run =
    shellF wTinySq wHi64 wSub 0x3ff0000000000000 0#64 nsqDD from
    funext (shellIR_run _ _ _ _ _ nsqDDIR_Eval name)]
  obtain ⟨s1, s2, s3⟩ := shellF_special wTinySq wHi64 wSub 0x3ff0000000000000 0#64 nsqDD (by decide)
  refine ⟨fun x hx => ?_, s1, s2, s3⟩
  rw [zpow_zero, one_mul, ← expmx2_abs64]
  obtain ⟨fa, va, wa⟩ := mag_spec hx
  have ha0 : 0 ≤ val (f64w (ExecFloat.Binary.toNatBits x % 2 ^ 63)) := by rw [va]; exact abs_nonneg _
  have wa' : ExecFloat.Binary.toNatBits (f64w (ExecFloat.Binary.toNatBits x % 2 ^ 63)) % 2 ^ 63 =
      ExecFloat.Binary.toNatBits x % 2 ^ 63 := by rw [wa]; exact Nat.mod_mod _ _
  rcases shellF_fin wTinySq wHi64 wSub 0x3ff0000000000000 0#64 nsqDD hx with
    ⟨h, he⟩ | ⟨h, h', he⟩ | ⟨h, he⟩
  · rw [he]
    have hv := mag_lt fa ha0 (by norm_num) wa_tinySq (by rw [wa']; exact h)
    rw [va] at hv
    exact tiny_ok (abs_nonneg _) hv
  · rw [he, ← va]
    exact main_ok fa (le_mag fa ha0 (by norm_num) wa_tinySq (by rw [wa']; exact h)) (by rw [wa]; exact h')
  · rw [he]
    have hv := le_mag fa ha0 (by norm_num) wa_hi (by rw [wa']; exact h)
    rw [va] at hv
    obtain ⟨f0, v0⟩ := zero64'
    refine ⟨f0, ?_⟩
    rw [v0, zero_sub, abs_neg, abs_of_pos (expmx2_pos' _)]
    exact (tail_le hv).trans (ulp64_ge_min _)

