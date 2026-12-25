/-
The kernel without FMA of the `p9` tier of the binary64 `exp10m1`: the reduction in two steps
(`Mathri.Exp.stepRedNk`), `y = r·RN(log 10)` and `Mathri.Expm1.ker9NQF`. Within `2^9` ulp for
`2^-54 ≤ |x| < 192` (`ker9N10_ok`), where `mathri_exp10m1_p9` runs it (`quick10mNP9_spec`). No axiom.
-/
module

public import Mathri.Exp10m1.F64.NoFma.Ker
public import Mathri.Exp10m1.F64.P9.Ker
public import Mathri.Expm1.F64.P9.NoFma.Ker
import Mathri.Expm1.F64.M1End
import Mathri.Exp.F64.CR.Quick
import Mathri.Exp.F64.CR.QuickRed
import Mathri.Exp.F64.Red
import Mathri.Exp10.F64.CR.Quick
import Mathri.Exp10.Real
import Mathri.Exp2.F64.CR.Quick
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

namespace Mathri.Exp10m1

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Exp10 Mathri.Exp Mathri.Expm1 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The kernel as a program. -/
def ker9N10 (T : List (BitVec 64)) : M1Ker where
  -- [q, w, t, i, v, y, k, s, x]
  Γ := [.f64, .f64, .f64, .u64, .u64, .f64, .f64, .f64, .f64]
  t := .succ (.succ .zero)
  q := .zero
  x := .succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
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
    (.let_ "v" (.bits64 (v# 2)) (ker9NIR T c))))
  env := fun x =>
    let s := x * d64 wQInv10 + d64 wSH52
    let k := s - d64 wSH52
    let y := ((x - k * d64 wPnL2H10) - k * d64 wPnL2L10) * d64 wLn10
    let v := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)
    .cons (ker9NQF y) (.cons (y * y) (.cons (quickTF T v) (.cons ((v &&& 511#64) <<< 1) (.cons v
      (.cons y (.cons k (.cons s (.cons x .nil))))))))
  ir_eval := fun _ _ => rfl
  x_get := fun _ => rfl

/-- The reduction, with `k = n` and with `x` itself when `n = 0`. -/
theorem redN10 {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 270) :
    let s := x * d64 wQInv10 + d64 wSH52
    let r := (x - (s - d64 wSH52) * d64 wPnL2H10) - (s - d64 wSH52) * d64 wPnL2L10
    ∃ n : ℤ, |(n : ℝ)| ≤ 459302 ∧ (Fin64 (s - d64 wSH52) ∧ val (s - d64 wSH52) = n) ∧ (n = 0 → val r = val x) ∧ Fin64 r ∧
      |val r - (val x - n * (Real.log 2 / (512 * Real.log 10)))| ≤ 1 / 2 ^ 65 + 1 / 2 ^ 73 ∧
      |val x - n * (Real.log 2 / (512 * Real.log 10))| ≤ 293976 / 10 ^ 9 ∧
      58794920 / 10 ^ 11 ≤ Real.log 2 / (512 * Real.log 10) ∧
      Real.log 2 / (512 * Real.log 10) ≤ 58794922 / 10 ^ 11 ∧
      (ExecFloat.Binary.toNatBits s : ℤ) % 4503599627370496 = 2251799813685248 + n := by
  intro s r
  obtain ⟨fS, vS⟩ := wSH52_spec
  obtain ⟨⟨f1, v1⟩, -, -⟩ := wQ10_red
  have h2 := of_decodes (w := wPnL2H10) (q := 646456993 / 1099511627776) (by decide +kernel)
  have h3 := of_decodes (w := wPnL2L10) (q := 8859860184723755 / 39614081257132168796771975168)
    (by decide +kernel)
  push_cast at h2 h3
  obtain ⟨f2, v2⟩ := h2
  obtain ⟨f3, v3⟩ := h3
  have v2 : val (d64 wPnL2H10) = ((646456993 : ℕ) : ℝ) / 2 ^ 40 := by
    rw [show val (d64 wPnL2H10) = _ from v2]; norm_num
  obtain ⟨hδ, hinv, hL0, hT0⟩ := step10 Mathri.Real.ln2_mem ln10_mem
  set Λ := Real.log 2 / (512 * Real.log 10) with hΛd
  have hΛ0 : 0 < Λ := by positivity
  obtain ⟨e1, e2⟩ := abs_le.1 hδ
  have hΛ1 : 58794920 / 10 ^ 11 ≤ Λ := by norm_num at e1 e2 ⊢; linarith only [e2]
  have hΛ2 : Λ ≤ 58794922 / 10 ^ 11 := by norm_num at e1 e2 ⊢; linarith only [e1]
  have hC : |val (d64 wQInv10)| ≤ 17009 / 10 := by rw [v1]; norm_num [abs_le]
  obtain ⟨n, hn, ⟨fk, vk⟩, fr, hrz, hz, hmod⟩ := stepRedNk (Λ := Λ) (N := 459301) (g := 11) hx f1 fS f2 f3
    vS v2 v3 (by norm_num) (by norm_num) (by norm_num) hΛ0
    (by norm_num at hΛ1 ⊢; linarith only [hΛ1]) (by norm_num at hΛ2 ⊢; linarith only [hΛ2])
    ((pm hxa.le hC).trans (by norm_num)) (by norm_num)
    (by
      rw [show val x * val (d64 wQInv10) - val x / Λ =
        val x * (7480317065143153 / 4398046511104 - 1 / Λ) by rw [v1]; ring]
      exact (pm hxa.le hinv).trans (by norm_num))
    (by rw [abs_of_pos (by positivity)]; norm_num)
    (by
      have : |((646456993 : ℕ) : ℝ) / 2 ^ 40 +
          8859860184723755 / 39614081257132168796771975168 - Λ| ≤ 1 / 2 ^ 118 + 53 / 10 ^ 31 := by
        rw [abs_le]; norm_num at e1 e2 ⊢; constructor <;> linarith only [e1, e2]
      refine (mul_le_mul_of_nonneg_left this (by norm_num)).trans (by norm_num))
  refine ⟨n, hn.trans (by norm_num), ⟨fk, vk⟩, fun h0 => ?_, fr, hrz, ?_, hΛ1, hΛ2, hmod⟩
  · exact redN_zero hx fk (by rw [vk, h0]; simp) f2 f3 (hxa.le.trans
      ((by norm_num : (270 : ℝ) ≤ 2 ^ (10 : ℤ)).trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))))
  · refine hz.trans ?_
    norm_num at hΛ2 ⊢; linarith only [hΛ2]

/-- **The kernel** is within `2^9` ulp on `2^-54 ≤ |x| < 192`. -/
theorem ker9N10_ok {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 53) T = true)
    (hl : tailOK T = true) {x : Binary64} (hx : Fin64 x) (hxl : 1 / 2 ^ 54 ≤ |val x|)
    (hxa : |val x| < 192) :
    Fin64 (((ker9N10 T).T x - d64 wOne64) + (ker9N10 T).T x * (ker9N10 T).Q x) ∧
      |val (((ker9N10 T).T x - d64 wOne64) + (ker9N10 T).T x * (ker9N10 T).Q x) - e10m1 (val x)| ≤
        2 ^ (9 : ℤ) * ulp (e10m1 (val x)) := by
  obtain ⟨n, hn, -, hr0, fr, hrz, hz, hΛ1, -, hmod⟩ := redN10 hx (hxa.trans (by norm_num))
  have hnZ : |n| ≤ 459302 := by rw [← Int.cast_abs] at hn; exact_mod_cast hn
  obtain ⟨n1, n2⟩ := abs_le.1 hnZ
  obtain ⟨k, j, hj, hnk, ft, -, vt, -⟩ := quickT_entry hT _ n (by omega) (by omega) hmod
  obtain ⟨fL, vL⟩ := of_decodes (w := wLn10) (q := 2592480341699211 / 1125899906842624) (by decide +kernel)
  push_cast at vL
  have vL : val (d64 wLn10) = 2592480341699211 / 1125899906842624 := vL
  obtain ⟨a, b⟩ := Mathri.Exp10.ln10_mem
  unfold Mathri.Exp10.ln10Lo at a; unfold Mathri.Exp10.ln10Hi at b
  push_cast at a b
  have hc : |val (d64 wLn10) - Real.log 10| ≤ 2172 / 10 ^ 19 := by
    rw [vL, abs_le]; constructor <;> norm_num at a b ⊢ <;> linarith only [a, b]
  have hcL : |val (d64 wLn10)| ≤ 23026 / 10 ^ 4 := by rw [vL]; norm_num [abs_of_pos]
  have l1 : 2302585 / 10 ^ 6 ≤ Real.log 10 := by norm_num at a ⊢; linarith only [a]
  have l2 : Real.log 10 ≤ 2302586 / 10 ^ 6 := by norm_num at b ⊢; linarith only [b]
  have hL0 : 0 < Real.log 10 := lt_of_lt_of_le (by norm_num) l1
  have hLa : |Real.log 10| = Real.log 10 := abs_of_pos hL0
  have hUa : ∀ X : ℝ, |X * Real.log 10| = |X| * Real.log 10 := fun X => by rw [abs_mul, hLa]
  have hx0 := abs_nonneg (val x)
  have hU1 := mul_le_mul_of_nonneg_left l1 hx0
  have hU2 := mul_le_mul_of_nonneg_left l2 hx0
  set r := (x - (x * d64 wQInv10 + d64 wSH52 - d64 wSH52) * d64 wPnL2H10) -
    (x * d64 wQInv10 + d64 wSH52 - d64 wSH52) * d64 wPnL2L10
  have hr : |val r| ≤ 293977 / 10 ^ 9 := by
    have := abs_le_of_sub hrz; norm_num at this hz ⊢; linarith only [this, hz]
  obtain ⟨fy, ey, -⟩ := rn_mul fr fL hr hcL (by norm_num)
  have h0 := abs_nonneg (val r)
  obtain ⟨fq, hq⟩ := ker9NQ (ρ := val r * Real.log 10) fy (by
      rw [hUa]; have := mul_le_mul hr l2 hL0.le (by norm_num); norm_num at this ⊢; linarith only [this]) (by
    rw [show val (r * d64 wLn10) - val r * Real.log 10 = (val (r * d64 wLn10) - val r * val (d64 wLn10)) +
      val r * (val (d64 wLn10) - Real.log 10) by ring, hUa]
    have h1 := abs_add_le (val (r * d64 wLn10) - val r * val (d64 wLn10)) (val r * (val (d64 wLn10) - Real.log 10))
    have h2 := pm (le_refl |val r|) hc
    have h3 := pm (le_refl |val r|) hcL
    have h4 := mul_le_mul_of_nonneg_left l1 h0
    rw [u_val] at ey
    linarith only [h1, h2, h3, h4, ey, η_le, h0])
  unfold e10m1
  rw [Real.rpow_def_of_pos (by norm_num), mul_comm (Real.log 10)]
  refine (rough_fin (κ := 458 / 10 ^ 19)
    (z := (val x - n * (Real.log 2 / (512 * Real.log 10))) * Real.log 10) hT hl hj (by omega) ft fq vt
    ?_ ?_ ?_ ?_ (by norm_num) (by norm_num) ?_ hq).2
  · have hxe : val x * Real.log 10 = ((k : ℝ) + (j : ℝ) / 512) * Real.log 2 +
        (val x - n * (Real.log 2 / (512 * Real.log 10))) * Real.log 10 := by
      have : (n : ℝ) = 512 * k + j := by rw [hnk]; push_cast; ring
      rw [this]; field_simp; ring
    rw [hxe, Real.exp_add, ← Mathri.Real.two_rpow_eq, Mathri.Real.two_rpow_add,
      Mathri.Real.two_rpow_int]
  · exact (pm hz (hLa.le.trans l2)).trans (by norm_num)
  · by_cases hn0 : n = 0
    · exact .inl ⟨by rw [hn0]; simp, by rw [hr0 hn0, hn0]; simp⟩
    · have hx1 : 293973 / 10 ^ 9 ≤ |val x| := by
        have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by
          rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn0
        have h1 := abs_sub_abs_le_abs_sub (n * (Real.log 2 / (512 * Real.log 10))) (val x)
        have hΛ0 : 0 ≤ Real.log 2 / (512 * Real.log 10) := le_trans (by norm_num) hΛ1
        rw [abs_sub_comm, abs_mul, abs_of_nonneg hΛ0] at h1
        have h2 := mul_le_mul_of_nonneg_right hn1 hΛ0
        norm_num at hΛ1 hz h1 h2 ⊢; linarith only [h1, h2, hz, hΛ1]
      have hU3 : 6768 / 10 ^ 7 ≤ |val x * Real.log 10| := by
        rw [hUa]; norm_num at hx1 hU1 ⊢; linarith only [hx1, hU1]
      refine .inr ⟨hU3, ?_⟩
      rw [← sub_mul]
      refine (pm hrz (hLa.le.trans l2)).trans ?_
      have := mul_le_mul_of_nonneg_left hU3 (by norm_num : (0 : ℝ) ≤ 458 / 10 ^ 19)
      norm_num at this ⊢; linarith only [this]
  · rw [hUa]; norm_num at hxl hU1 ⊢; linarith only [hU1, hxl]
  · rw [hUa]; norm_num at hU2 ⊢; linarith only [hU2, hxa]

/-! ## The program -/

/-- The word of `192`. -/
def quick10mNHiP9 : BitVec 64 := 0x4068000000000000#64

private theorem rngP9 : M1Rng quick10mLoP9 quick10mNHiP9 (1 / 2 ^ 54) 192 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · change wordAbs 0x3c90000000000000 = 1 / 2 ^ 54; unfold wordAbs; norm_num
  · change wordAbs 0x4068000000000000 = 192; unfold wordAbs; norm_num

/-- **`exp10m1_p9`** without FMA, given a faithful slow path. -/
theorem quick10mNP9_spec {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 53) T = true)
    (hl : tailOK T = true) {slow : Fn1D} (hS : Exp10m1Spec64 slow.run 0) (name : String) :
    Exp10m1Spec64 (m1PnFn (ker9N10 T) quick10mLoP9 quick10mNHiP9 slow name).run 9 := by
  rw [funext (m1PnFn_run (ker9N10 T) quick10mLoP9 quick10mNHiP9 name · slow)]
  obtain ⟨hin, hhi, hnan, hinf, hninf, h0⟩ := hS
  have h : ∀ x : Binary64, (Fin64 x → |val x| < 1 / 2 ^ 54 ∨ 192 ≤ |val x|) →
      m1PFN (ker9N10 T) quick10mLoP9 quick10mNHiP9 slow.run x = slow.run x := fun x hx =>
    m1Shell_out rngP9 _ _ hx
  refine ⟨fun x hx h1024 => ?_, fun x hx h1 => ?_, fun x hx => ?_, ?_, ?_, fun x hx h1 => ?_⟩
  · unfold m1PFN
    rcases m1Shell rngP9 (fun x => ((ker9N10 T).T x - d64 wOne64) + (ker9N10 T).T x * (ker9N10 T).Q x) slow.run x with ⟨-, hxl, hxa, he⟩ | he
    · rw [he]; exact ker9N10_ok hT hl hx hxl hxa
    · rw [he]; exact close_mono (hin x hx h1024) (by norm_num)
  · rw [h x (fun _ => .inr (le_abs.2 (.inl (by
      by_contra hc
      have h2 : (10 : ℝ) ^ val x ≤ 10 ^ (192 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hc])
      unfold e10m1 at h1
      rw [show (192 : ℝ) = ((192 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h2
      norm_num at h1 h2; linarith only [h1, h2]))))]
    exact hhi x hx h1
  · rw [h x (fun hf => absurd hf (not_fin_of_nan hx))]; exact hnan x hx
  · rw [h inf64 (fun hf => absurd hf (by decide))]; exact hinf
  · rw [h ninf64 (fun hf => absurd hf (by decide))]; exact hninf
  · rw [h x (fun _ => .inl (by rw [h1, abs_zero]; norm_num))]; exact h0 x hx h1


end Mathri.Exp10m1
