/-
The kernel without FMA of the `p9` tier of the binary64 `exp2m1`: the reduction of `Mathri.Exp2m1.ker92`,
which needs no FMA, `y = r·RN(log 2)` and `Mathri.Expm1.ker9NQF`. Within `2^9` ulp for
`2^-54 ≤ |x| < 900` (`ker9N2_ok`), where `mathri_exp2m1_p9` runs it (`quick2NP9_spec`). No axiom.
-/
module

public import Mathri.Exp2m1.F64.NoFma.Ker
public import Mathri.Exp2m1.F64.P9.Ker
public import Mathri.Expm1.F64.P9.NoFma.Ker
import Mathri.Expm1.F64.M1End
import Mathri.Exp.F64.CR.Quick
import Mathri.Exp2.F64.CR.Quick
import Mathri.Exp2.F64.CR.QuickRed
import Mathri.Exp2m1.Real
import Mathri.Expm1.F64.P9.Poly
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Interval
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.Real.Exp
import Mathri.Real.Exp2
import Mathri.Promise

@[expose] public section

namespace Mathri.Exp2m1

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Exp Mathri.Expm1 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The kernel as a program. -/
def ker9N2 (T : List (BitVec 64)) : M1Ker where
  -- [q, w, t, i, v, y, s, x]
  Γ := [.f64, .f64, .f64, .u64, .u64, .f64, .f64, .f64]
  t := .succ (.succ .zero)
  q := .zero
  x := .succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))
  ir := fun c =>
    -- s: [s, x]
    .note (.rem "Reduction: x = k/512 + r, k an integer.") <|
    .note (.rem "k is in the low bits of s = x + 1.5*2^43. y = r*log 2.") <|
    .let_ "s" (.add64 (v# 0) (.f64 wSH43))
    -- y: [y, s, x]
    (.let_ "y" (.mul64 (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wSH43))) (.f64 wLn2))
    -- v: [v, y, s, x]
    (.let_ "v" (.bits64 (v# 1)) (ker9NIR T c)))
  env := fun x =>
    let s := x + d64 wSH43
    let y := (x - (s - d64 wSH43)) * d64 wLn2
    let v := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)
    .cons (ker9NQF y) (.cons (y * y) (.cons (quickTF T v) (.cons ((v &&& 511#64) <<< 1) (.cons v
      (.cons y (.cons s (.cons x .nil)))))))
  ir_eval := fun _ _ => rfl
  x_get := fun _ => rfl

/-- **The kernel** is within `2^9` ulp on `2^-54 ≤ |x| < 900`. -/
theorem ker9N2_ok {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 53) T = true)
    (hl : tailOK T = true) {x : Binary64} (hx : Fin64 x) (hxl : 1 / 2 ^ 54 ≤ |val x|)
    (hxa : |val x| < 900) :
    Fin64 (((ker9N2 T).T x - d64 wOne64) + (ker9N2 T).T x * (ker9N2 T).Q x) ∧
      |val (((ker9N2 T).T x - d64 wOne64) + (ker9N2 T).T x * (ker9N2 T).Q x) - ((2 : ℝ) ^ val x - 1)| ≤
        2 ^ (9 : ℤ) * ulp ((2 : ℝ) ^ val x - 1) := by
  obtain ⟨n, -, -, hrf, hrv, hnX, hmod⟩ := quickRed hx (hxa.trans (by norm_num))
  have hn : |n| ≤ 460800 := by
    have h1 := abs_sub_abs_le_abs_sub ((n : ℝ) / 512) (val x)
    rw [abs_sub_comm, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 512)] at h1
    have h2 : |(n : ℝ)| < 460801 := by linarith only [h1, hnX, hxa]
    rw [← Int.cast_abs] at h2
    have : |n| < 460801 := by exact_mod_cast h2
    omega
  obtain ⟨hn1, hn2⟩ := abs_le.1 hn
  obtain ⟨k, j, hj, hnk, ft, -, vt, -⟩ := quickT_entry hT _ n (by omega) (by omega) hmod
  obtain ⟨fL, vL⟩ := of_decodes (w := wLn2) (q := 6243314768165359 / 9007199254740992) (by decide +kernel)
  push_cast at vL
  have vL : val (d64 wLn2) = 6243314768165359 / 9007199254740992 := vL
  have hL0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL1 := Real.log_two_gt_d9
  have hL2 := Real.log_two_lt_d9
  obtain ⟨a, b⟩ := Mathri.Real.ln2_mem
  unfold Mathri.Real.ln2Lo at a; unfold Mathri.Real.ln2Hi at b
  push_cast at a b
  have hc : |val (d64 wLn2) - Real.log 2| ≤ 24 / 10 ^ 18 := by
    rw [vL, abs_le]; constructor <;> norm_num at a b ⊢ <;> linarith only [a, b]
  have hcL : |val (d64 wLn2)| ≤ 7 / 10 := by rw [vL]; norm_num [abs_of_pos]
  have hr : |val (x - (x + d64 wSH43 - d64 wSH43))| ≤ 1 / 1024 := by rw [hrv]; exact hnX
  set r := x - (x + d64 wSH43 - d64 wSH43)
  obtain ⟨fy, ey, -⟩ := rn_mul hrf fL hr hcL (by norm_num)
  have hUa : ∀ X : ℝ, |X * Real.log 2| = |X| * Real.log 2 := fun X => by rw [abs_mul, abs_of_pos hL0]
  have h0 := abs_nonneg (val r)
  obtain ⟨fq, hq⟩ := ker9NQ (ρ := val r * Real.log 2) fy (by
      rw [hUa]; have := mul_le_mul hr hL2.le hL0.le (by norm_num); norm_num at this ⊢; linarith only [this]) (by
    rw [show val (r * d64 wLn2) - val r * Real.log 2 = (val (r * d64 wLn2) - val r * val (d64 wLn2)) +
      val r * (val (d64 wLn2) - Real.log 2) by ring, hUa]
    have h1 := abs_add_le (val (r * d64 wLn2) - val r * val (d64 wLn2)) (val r * (val (d64 wLn2) - Real.log 2))
    have h2 := pm (le_refl |val r|) hc
    have h3 := pm (le_refl |val r|) hcL
    have h4 := mul_le_mul_of_nonneg_left hL1.le h0
    rw [u_val] at ey
    linarith only [h1, h2, h3, h4, ey, η_le, h0])
  rw [Mathri.Real.two_rpow_eq]
  refine (rough_fin (κ := 0) (z := (val x - n / 512) * Real.log 2) hT hl hj (by omega) ft fq vt ?_ ?_
    ?_ ?_ (le_refl _) (by norm_num) (by rw [zero_mul]; norm_num) hq).2
  · have hxe : val x * Real.log 2 = ((k : ℝ) + (j : ℝ) / 512) * Real.log 2 +
        (val x - n / 512) * Real.log 2 := by
      have : (n : ℝ) = 512 * k + j := by rw [hnk]; push_cast; ring
      rw [this]; ring
    rw [hxe, Real.exp_add, ← Mathri.Real.two_rpow_eq, Mathri.Real.two_rpow_add,
      Mathri.Real.two_rpow_int]
  · refine (pm hnX (abs_of_pos hL0).le).trans ?_
    linarith only [hL2]
  · by_cases hn0 : n = 0
    · exact .inl ⟨by rw [hn0]; simp, by rw [hrv]⟩
    · refine .inr ⟨?_, by rw [hrv, sub_self, abs_zero, zero_mul]⟩
      have hn1' : (1 : ℝ) ≤ |(n : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn0
      have h1 := abs_sub_abs_le_abs_sub ((n : ℝ) / 512) (val x)
      rw [abs_sub_comm, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 512)] at h1
      have h2 : 1 / 1024 ≤ |val x| := by linarith only [h1, hn1', hnX]
      rw [hUa]
      have := mul_le_mul h2 hL1.le (by norm_num) (abs_nonneg _)
      refine le_trans ?_ this
      norm_num
  · rw [hUa]
    have := mul_le_mul hxl hL1.le (by norm_num) (abs_nonneg _)
    refine le_trans ?_ this
    norm_num

/-! ## The program -/

private theorem rngP9 : M1Rng quick2LoP9 quick2HiP9 (1 / 2 ^ 54) 900 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · change wordAbs 0x3c90000000000000 = 1 / 2 ^ 54; unfold wordAbs; norm_num
  · change wordAbs 0x408c200000000000 = 900; unfold wordAbs; norm_num

/-- **`exp2m1_p9`** without FMA, given a faithful slow path. -/
theorem quick2NP9_spec {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 53) T = true)
    (hl : tailOK T = true) {slow : Fn1D} (hS : Exp2m1Spec64 slow.run 0) (name : String) :
    Exp2m1Spec64 (m1PnFn (ker9N2 T) quick2LoP9 quick2HiP9 slow name).run 9 := by
  rw [funext (m1PnFn_run (ker9N2 T) quick2LoP9 quick2HiP9 name · slow)]
  obtain ⟨hin, hhi, hnan, hinf, hninf, h0, h0'⟩ := hS
  have h : ∀ x : Binary64, (Fin64 x → |val x| < 1 / 2 ^ 54 ∨ 900 ≤ |val x|) →
      m1PFN (ker9N2 T) quick2LoP9 quick2HiP9 slow.run x = slow.run x := fun x hx =>
    m1Shell_out rngP9 _ _ hx
  have z0 : val zero64 = 0 := by
    have := of_decodes (w := 0) (q := 0) (by decide +kernel); exact_mod_cast this.2
  have z1 : val nzero64 = 0 := by
    have := of_decodes (w := 0x8000000000000000) (q := 0) (by decide +kernel); exact_mod_cast this.2
  refine ⟨fun x hx h1024 => ?_, fun x hx h1 => ?_, fun x hx => ?_, ?_, ?_, ?_, ?_⟩
  · unfold m1PFN
    rcases m1Shell rngP9 (fun x => ((ker9N2 T).T x - d64 wOne64) + (ker9N2 T).T x * (ker9N2 T).Q x) slow.run x with ⟨-, hxl, hxa, he⟩ | he
    · rw [he]; exact ker9N2_ok hT hl hx hxl hxa
    · rw [he]; exact close_mono (hin x hx h1024) (by norm_num)
  · rw [h x (fun _ => .inr (le_abs.2 (.inl (by linarith only [h1]))))]; exact hhi x hx h1
  · rw [h x (fun hf => absurd hf (not_fin_of_nan hx))]; exact hnan x hx
  · rw [h inf64 (fun hf => absurd hf (by decide))]; exact hinf
  · rw [h ninf64 (fun hf => absurd hf (by decide))]; exact hninf
  · rw [h zero64 (fun _ => .inl (by rw [z0, abs_zero]; norm_num))]; exact h0
  · rw [h nzero64 (fun _ => .inl (by rw [z1, abs_zero]; norm_num))]; exact h0'


end Mathri.Exp2m1
