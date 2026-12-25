/-
The kernel without FMA of the fast paths of the binary64 `exp2m1`: the reduction of
`Mathri.Exp2m1.ker2`, which needs no FMA, `y = r·RN(log 2)`, and `Mathri.Expm1.kerNQF`. `t + t·q` is
within `3.17·2^-63·t` of `2^x` for `|x| < 900` (`kerN2_ok`). No axiom.
-/
module

public import Mathri.Expm1.F64.NoFma.Ker
import Mathri.Exp2.F64.CR.Quick
import Mathri.Exp2.F64.CR.QuickRed
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.Real.Exp
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp2m1

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Exp Mathri.Expm1 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `RN(log 2)`. -/
def wLn2 : Nat := 0x3fe62e42fefa39ef

/-- The kernel. -/
def kerN2 (T : List (BitVec 64)) : M1Ker where
  -- [q, w, lam, t, i, v, y, s, x]
  Γ := [.f64, .f64, .f64, .f64, .u64, .u64, .f64, .f64, .f64]
  t := .succ (.succ (.succ .zero))
  q := .zero
  x := .succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
  ir := fun c =>
    -- s: [s, x]
    .note (.rem "Reduction: x = k/512 + r, k an integer.") <|
    .note (.rem "k is in the low bits of s = x + 1.5*2^43. y = r*log 2.") <|
    .let_ "s" (.add64 (v# 0) (.f64 wSH43))
    -- y: [y, s, x]
    (.let_ "y" (.mul64 (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wSH43))) (.f64 wLn2))
    -- v: [v, y, s, x]
    (.let_ "v" (.bits64 (v# 1)) (kerNIR T c)))
  env := fun x =>
    let s := x + d64 wSH43
    let y := (x - (s - d64 wSH43)) * d64 wLn2
    let v := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)
    .cons (kerNQF y (quickTrF T v)) (.cons (y * y) (.cons (quickTrF T v) (.cons (quickTF T v)
      (.cons ((v &&& 511#64) <<< 1) (.cons v (.cons y (.cons s (.cons x .nil))))))))
  ir_eval := fun _ _ => rfl
  x_get := fun _ => rfl

/-- **The kernel keeps `M1W`** on `|x| < 900`. -/
theorem kerN2_ok {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true)
    (hs : quickShortOK T = true) {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 900) :
    M1W ((kerN2 T).T x) ((kerN2 T).Q x) ((2 : ℝ) ^ val x - 1) (317 / 100 / 2 ^ 63 : ℚ) := by
  obtain ⟨n, -, -, hrf, hrv, hnX, hmod⟩ := quickRed hx (hxa.trans (by norm_num))
  have hn : |n| ≤ 460800 := by
    have h1 := abs_sub_abs_le_abs_sub ((n : ℝ) / 512) (val x)
    rw [abs_sub_comm, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 512)] at h1
    have h2 : |(n : ℝ)| < 460801 := by linarith only [h1, hnX, hxa]
    rw [← Int.cast_abs] at h2
    have : |n| < 460801 := by exact_mod_cast h2
    omega
  obtain ⟨n1, n2⟩ := abs_le.1 hn
  obtain ⟨fL, vL⟩ := of_decodes (w := wLn2) (q := 6243314768165359 / 9007199254740992) (by decide +kernel)
  push_cast at vL
  have vL : val (d64 wLn2) = 6243314768165359 / 9007199254740992 := vL
  obtain ⟨a, b⟩ := Mathri.Real.ln2_mem
  unfold Mathri.Real.ln2Lo at a; unfold Mathri.Real.ln2Hi at b
  push_cast at a b
  have hL : |Real.log 2| ≤ 6931472 / 10 ^ 7 := by
    rw [abs_of_pos Mathri.Real.log2_pos]; norm_num at b ⊢; linarith only [b]
  have hc : |val (d64 wLn2) - Real.log 2| ≤ 24 / 10 ^ 18 := by
    rw [vL, abs_le]; constructor <;> norm_num at a b ⊢ <;> linarith only [a, b]
  have hcL : |val (d64 wLn2)| ≤ 7 / 10 := by rw [vL]; norm_num [abs_of_pos]
  set r := x - (x + d64 wSH43 - d64 wSH43) with hr'
  have hr : |val r| ≤ 1 / 1024 := by rw [hrv]; exact hnX
  obtain ⟨fy, -, -⟩ := rn_mul hrf fL hr hcL (by norm_num)
  have ey := rnd_lt (v := val r * val (d64 wLn2)) 10 (by norm_num) ((pm hr hcL).trans (by norm_num))
  rw [← mul_val fy] at ey
  refine kerN_ok (δ := 724 / 1000) (n := n) (z := val r * Real.log 2) hT hs (by omega) (by omega) hmod fy
    ((pm hr hL).trans (by norm_num)) ?_ (by norm_num) (fun k j h => ?_) (by push_cast; norm_num)
  · rw [show val (r * d64 wLn2) - val r * Real.log 2 = (val (r * d64 wLn2) - val r * val (d64 wLn2)) +
      val r * (val (d64 wLn2) - Real.log 2) by ring]
    exact (abs_add_le _ _).trans ((add_le_add ey (pm hr hc)).trans (by norm_num))
  · have hxe : val x = (k : ℝ) + (j : ℝ) / 512 + val r := by
      have : (n : ℝ) = 512 * k + j := by rw [h]; push_cast; ring
      rw [hrv, this]; ring
    rw [hxe, Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_int,
      Mathri.Real.two_rpow_eq (val r)]

end Mathri.Exp2m1
