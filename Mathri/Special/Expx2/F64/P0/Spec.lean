/-
`mathri_expx2_p0`, faithful with no axiom and no FMA: on `a = |x|`, `a² = p + e` exactly (Dekker's
product) and `e^(p + e)` by `exp`'s kernel (`Mathri.Special.Ndtr.ddKer`, `Mathri.Special.Ndtr.shellF`); `1` below
`2^-28`, `+∞` from `wHi64` on.
-/
module

public import Mathri.Special.Ndtr.F64.Square
public import Mathri.Special.Expx2.Promise
import Mathri.F64.EFT
import Mathri.F64.Scale
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Special.Expx2

open Mathri.IR Mathri.F64 Mathri.Special.Ndtr FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The end of the main path, the least binary64 `a` with `a² ≥ 1024·log 2`. -/
def wHi64 : BitVec 64 := 0x403aa4499161cd48#64

private theorem one64 : Fin64 (f64w 0x3ff0000000000000) ∧ val (f64w 0x3ff0000000000000) = 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  exact ⟨f, by unfold f64w; rw [v]; norm_num⟩

theorem expx2_abs64 (x : ℝ) : expx2 |x| = expx2 x := by unfold expx2; rw [sq_abs]

private theorem wa_hi : wordAbs 0x403aa4499161cd48 = 7498985273150792 / 2 ^ 48 := by
  unfold wordAbs; norm_num
private theorem wa_hi' : wordAbs 0x403aa4499161cd47 = 7498985273150791 / 2 ^ 48 := by
  unfold wordAbs; norm_num

/-- Below `2^-28` the result is `1`. -/
private theorem tiny_ok {v : ℝ} (h0 : 0 ≤ v) (h : v < 1 / 2 ^ 28) :
    Fin64 (f64w 0x3ff0000000000000) ∧
      |val (f64w 0x3ff0000000000000) - expx2 v| ≤ ulp (expx2 v) := by
  obtain ⟨f1, v1⟩ := one64
  refine ⟨f1, ?_⟩
  have h2 : v ^ 2 ≤ (1 / 2 ^ 28) ^ 2 := pow_le_pow_left₀ h0 h.le 2
  have h20 : 0 ≤ v ^ 2 := by positivity
  have hb := Real.abs_exp_sub_one_le (x := v ^ 2) (by rw [abs_of_nonneg h20]; exact h2.trans (by norm_num))
  rw [abs_of_nonneg h20] at hb
  have hb' : |expx2 v - 1| ≤ 1 / 2 ^ 55 := by
    refine hb.trans ?_
    norm_num at h2 ⊢; linarith only [h2]
  have hg := ulp_ge (expx2 v)
  rw [abs_of_pos (show 0 < expx2 v from Real.exp_pos _), show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hg
  rw [v1, abs_sub_comm]
  have := (abs_le.1 hb').1
  linarith only [this, hg, hb']

private theorem below {a : Binary64} {v : ℝ} {w : ℕ} (fa : Fin64 a) (h0 : 0 ≤ val a)
    (va : val a = |v|) (wa : ExecFloat.Binary.toNatBits a = w % 2 ^ 63)
    (h : w % 2 ^ 63 < wHi64.toNat) : v ^ 2 < 1024 * Real.log 2 := by
  have hv := mag_le fa h0 (by norm_num) wa_hi' (by
    rw [wa, Nat.mod_mod]
    rw [show wHi64.toNat = 0x403aa4499161cd48 from rfl] at h; omega)
  have hs := pow_le_pow_left₀ h0 hv 2
  rw [va, sq_abs] at hs
  have l1 := ln2_num.1
  norm_num at hs l1 ⊢
  linarith only [hs, l1]

private theorem main_ok {a : Binary64} (fa : Fin64 a) (h1 : 1 / 2 ^ 28 ≤ val a)
    (h2 : ExecFloat.Binary.toNatBits a < wHi64.toNat) :
    Fin64 (Exp2.e64MainG wHi64 (ddKer En sqDD) a) ∧
      |val (Exp2.e64MainG wHi64 (ddKer En sqDD) a) - expx2 (val a)| ≤ ulp (expx2 (val a)) := by
  have ha0 : 0 ≤ val a := le_trans (by norm_num) h1
  have hv := mag_le fa ha0 (by norm_num) wa_hi' (by
    rw [show wHi64.toNat = 0x403aa4499161cd48 from rfl] at h2; omega)
  obtain ⟨f1, f2, e1, e2⟩ := sqDD_spec fa h1 (by linarith only [hv])
  have hs := pow_le_pow_left₀ ha0 hv 2
  have hs0 : 0 ≤ val a ^ 2 := by positivity
  obtain ⟨l1, l2⟩ := ln2_num
  have hZ : val a ^ 2 ≤ (1024 - 1 / 2 ^ 45) * Real.log 2 := by
    have := mul_le_mul_of_nonneg_left l1 (by norm_num : (0 : ℝ) ≤ 1024 - 1 / 2 ^ 45)
    norm_num at hs this ⊢
    linarith only [hs, this]
  have hs' : val a ^ 2 ≤ 710 := by norm_num at hs ⊢; linarith only [hs]
  have he : |val (sqDD a).2| ≤ 1 / 2 ^ 43 := by
    refine e2.trans ?_
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 := by norm_num
    linarith only [hs', this]
  have hL := Mathri.Real.log2_pos
  refine main_exp f1 f2 (he.trans (by norm_num)) (by rw [e1, sub_self, abs_zero]; positivity) ?_ hZ ?_ ?_
  · norm_num at l1 ⊢; linarith only [hs0, l1]
  · have h3 := (abs_le.1 e2).1
    have h4 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 := by norm_num
    norm_num at hs l1 h3 h4 ⊢
    linarith only [hs, l1, h3, h4, e1]
  · exact ⟨fun _ => by linarith only [hs0, hL], fun _ => h2⟩

/-- **The program is faithful** (`_p0`). -/
theorem p0_spec (name : String) :
    Spec64 (⟨name, shellIR wTinySq wHi64 wHi64 0x3ff0000000000000 0x7ff0000000000000#64 sqDDIR⟩ : Fn1D).run 0 := by
  rw [show (⟨name, shellIR wTinySq wHi64 wHi64 0x3ff0000000000000 0x7ff0000000000000#64 sqDDIR⟩ : Fn1D).run =
    shellF wTinySq wHi64 wHi64 0x3ff0000000000000 0x7ff0000000000000#64 sqDD from
    funext (shellIR_run _ _ _ _ _ sqDDIR_Eval name)]
  obtain ⟨s1, s2, s3⟩ := shellF_special wTinySq wHi64 wHi64 0x3ff0000000000000 0x7ff0000000000000#64 sqDD (by decide)
  refine ⟨fun x hx hl => ?_, fun x hx hl => ?_, s1, s2, s3⟩
  rotate_left
  · obtain ⟨fa, va, wa⟩ := mag_spec hx
    have ha0 : 0 ≤ val (f64w (ExecFloat.Binary.toNatBits x % 2 ^ 63)) := by rw [va]; exact abs_nonneg _
    rcases shellF_fin wTinySq wHi64 wHi64 0x3ff0000000000000 0x7ff0000000000000#64 sqDD hx
      with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, he⟩
    · exact absurd hl (not_le.2 (below fa ha0 va wa (by
        rw [show wTinySq.toNat = 0x3e30000000000000 from rfl] at h
        rw [show wHi64.toNat = 0x403aa4499161cd48 from rfl]; omega)))
    · exact absurd hl (not_le.2 (below fa ha0 va wa h))
    · exact he
  rw [zpow_zero, one_mul, ← expx2_abs64]
  obtain ⟨fa, va, wa⟩ := mag_spec hx
  have ha0 : 0 ≤ val (f64w (ExecFloat.Binary.toNatBits x % 2 ^ 63)) := by rw [va]; exact abs_nonneg _
  have wa' : ExecFloat.Binary.toNatBits (f64w (ExecFloat.Binary.toNatBits x % 2 ^ 63)) % 2 ^ 63 =
      ExecFloat.Binary.toNatBits x % 2 ^ 63 := by rw [wa]; exact Nat.mod_mod _ _
  rcases shellF_fin wTinySq wHi64 wHi64 0x3ff0000000000000 0x7ff0000000000000#64 sqDD hx with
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
    exfalso
    have h1 := pow_le_pow_left₀ (by norm_num) hv 2
    rw [sq_abs] at h1
    have h2 := mul_le_mul_of_nonneg_left ln2_num.2 (by norm_num : (0 : ℝ) ≤ 1024)
    norm_num at h1 h2
    linarith only [h1, h2, hl]

