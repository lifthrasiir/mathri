/-
The kernel without FMA of the fast paths of the binary64 `exp10m1`: the reduction of `exp10`'s `pN`
tiers (`Mathri.Exp10.pnTn_lin`), `y = r·RN(log 10)`, and `Mathri.Expm1.kerNQF`. `t + t·q` is within
`4.13·2^-63·t` of `10^x` for `|x| < 270` (`kerN10_ok`). No axiom.
-/
module

public import Mathri.Exp10.F64.CR.QuickFn
public import Mathri.Exp10.F64.PnErr
public import Mathri.Expm1.F64.NoFma.Ker
import Mathri.Exp10.F64.PnInst
import Mathri.Exp10.Real
import Mathri.Exp2.F64.CR.Quick
import Mathri.Exp2.F64.CR.QuickData
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.Real.Exp
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp10m1

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Exp10 Mathri.Exp Mathri.Expm1 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `RN(log 10)`. -/
def wLn10 : Nat := 0x40026bb1bbb55516

/-- The kernel. -/
def kerN10 (T : List (BitVec 64)) : M1Ker where
  -- [q, w, lam, t, i, v, y, k, s, x]
  Γ := [.f64, .f64, .f64, .f64, .u64, .u64, .f64, .f64, .f64, .f64]
  t := .succ (.succ (.succ .zero))
  q := .zero
  x := .succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
  ir := fun c =>
    -- s: [s, x]
    .note (.rem "Reduction: x = k*log10(2)/512 + r, k an integer (log10(2)/512 in two parts).") <|
    .note (.rem "k is in the low bits of s = x*512/log10(2) + 1.5*2^52. y = r*log 10.") <|
    .let_ "s" (.add64 (.mul64 (v# 0) (.f64 wQInv10)) (.f64 wSH52))
    -- k: [k, s, x]
    (.let_ "k" (.sub64 (v# 0) (.f64 wSH52))
    -- y: [y, k, s, x]
    (.let_ "y" (.mul64 (.sub64 (.sub64 (v# 2) (.mul64 (v# 0) (.f64 wPnL2H10))) (.mul64 (v# 0) (.f64 wPnL2L10)))
        (.f64 wLn10))
    -- v: [v, y, k, s, x]
    (.let_ "v" (.bits64 (v# 2)) (kerNIR T c))))
  env := fun x =>
    let s := x * d64 wQInv10 + d64 wSH52
    let k := s - d64 wSH52
    let y := ((x - k * d64 wPnL2H10) - k * d64 wPnL2L10) * d64 wLn10
    let v := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)
    .cons (kerNQF y (quickTrF T v)) (.cons (y * y) (.cons (quickTrF T v) (.cons (quickTF T v)
      (.cons ((v &&& 511#64) <<< 1) (.cons v (.cons y (.cons k (.cons s (.cons x .nil)))))))))
  ir_eval := fun _ _ => rfl
  x_get := fun _ => rfl

/-- **The kernel keeps `M1W`** on `|x| < 270`. -/
theorem kerN10_ok {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true)
    (hs : quickShortOK T = true) {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 270) :
    M1W ((kerN10 T).T x) ((kerN10 T).Q x) ((10 : ℝ) ^ val x - 1) (413 / 100 / 2 ^ 63 : ℚ) := by
  obtain ⟨-, -, n, -, hz, fr, hrz, -, -, hmod⟩ := pnTn_lin false Mathri.Exp10.F64.PnInst.inst.coef
    Mathri.Exp2.F64.CR.QuickData.tabOK hx (hxa.trans (by norm_num))
  have hz0 : |val x - n * (Real.log 2 / (512 * Real.log 10))| ≤ 293976 / 10 ^ 9 := by
    unfold ρpT at hz; push_cast at hz; exact hz
  have hT0 := Mathri.Exp10.log10_pos
  obtain ⟨a, b⟩ := Mathri.Exp10.ln10_mem
  unfold Mathri.Exp10.ln10Lo at a; unfold Mathri.Exp10.ln10Hi at b
  push_cast at a b
  have hL : |Real.log 10| ≤ 23025851 / 10 ^ 7 := by
    rw [abs_of_pos hT0]; norm_num at b ⊢; linarith only [b]
  have hn : |n| ≤ 459966 := by
    obtain ⟨a, -⟩ := Mathri.Real.ln2_mem
    unfold Mathri.Real.ln2Lo at a; push_cast at a
    have hΛ : 587 / 10 ^ 6 ≤ Real.log 2 / (512 * Real.log 10) := by
      rw [le_div_iff₀ (by positivity)]
      have := (abs_le.1 hL).2
      norm_num at a this ⊢; linarith only [a, this]
    have h1 := abs_sub_abs_le_abs_sub (n * (Real.log 2 / (512 * Real.log 10))) (val x)
    rw [abs_sub_comm, abs_mul, abs_of_nonneg (le_trans (by norm_num) hΛ)] at h1
    have h3 := mul_le_mul_of_nonneg_left hΛ (abs_nonneg (n : ℝ))
    have h2 : |(n : ℝ)| < 459967 := by
      norm_num at hz0 h3 ⊢; linarith only [h1, hz0, hxa, h3]
    rw [← Int.cast_abs] at h2
    have : |n| < 459967 := by exact_mod_cast h2
    omega
  obtain ⟨n1, n2⟩ := abs_le.1 hn
  obtain ⟨fL, vL⟩ := of_decodes (w := wLn10) (q := 2592480341699211 / 1125899906842624) (by decide +kernel)
  push_cast at vL
  have vL : val (d64 wLn10) = 2592480341699211 / 1125899906842624 := vL
  have hc : |val (d64 wLn10) - Real.log 10| ≤ 2172 / 10 ^ 19 := by
    rw [vL, abs_le]; constructor <;> norm_num at a b ⊢ <;> linarith only [a, b]
  have hcL : |val (d64 wLn10)| ≤ 23026 / 10 ^ 4 := by rw [vL]; norm_num [abs_of_pos]
  set z := val x - n * (Real.log 2 / (512 * Real.log 10)) with hzd
  set r := pnZF false (pnTV false quickW10) x
    (pnSF false (pnTV false quickW10) x - d64 wSH52)
  have hr : |val r| ≤ 293977 / 10 ^ 9 := by
    have := abs_le_of_sub hrz; norm_num at this hz0 ⊢; linarith only [this, hz0]
  obtain ⟨fy, -, -⟩ := rn_mul fr fL hr hcL (by norm_num)
  have ey := rnd_lt (v := val r * val (d64 wLn10)) 10 (by norm_num) ((pm hr hcL).trans (by norm_num))
  rw [← mul_val fy] at ey
  refine kerN_ok (δ := 1684 / 1000) (n := n) (z := z * Real.log 10) (y := r * d64 wLn10) hT hs (by omega)
    (by omega) hmod fy ((pm hz0 hL).trans (by norm_num)) ?_ (by norm_num) (fun k j h => ?_)
    (by push_cast; norm_num)
  · rw [show val (r * d64 wLn10) - z * Real.log 10 = (val (r * d64 wLn10) - val r * val (d64 wLn10)) +
      val r * (val (d64 wLn10) - Real.log 10) + (val r - z) * Real.log 10 by ring]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
      (add_le_add ey (pm hr hc))) (pm hrz hL)).trans (by norm_num))
  · have hxe : Real.log 10 * val x = ((k : ℝ) + (j : ℝ) / 512) * Real.log 2 + z * Real.log 10 := by
      have : (n : ℝ) = 512 * k + j := by rw [h]; push_cast; ring
      rw [hzd, this]; field_simp; ring
    rw [Real.rpow_def_of_pos (by norm_num), hxe, Real.exp_add, ← Mathri.Real.two_rpow_eq,
      Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_int]

end Mathri.Exp10m1
