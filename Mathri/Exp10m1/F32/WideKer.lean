/-
The binary32 `exp10m1f` on the kernel in binary64 arithmetic of `Mathri.Expm1.F32.Wide`, in
round-to-nearest:

    X = x in binary64;  s = fma(X, INV, SH);  r = fma(-(s - SH), L2H, X)    `Mathri.Exp10m1.red910`
    y = fma(t·r, fma(r, fma(r, D3, D2), D1), t - 1)                         `Mathri.Expm1.wideF`

`wide10_ok`: within `2^-36·|10^x - 1|` for `2^-120 ≤ |x| < 38`; `wide10P0_spec`: rounded once it is
faithful, in front of a program that is; `wide10In_spec`: the ends by the neighbour test, in front
of an interval program, in every rounding mode. No axiom.
-/
module

public import Mathri.Exp10.F64.CR.QuickFn
public import Mathri.Expm1.F32.Ends
public import Mathri.Expm1.F32.WideFn
public import Mathri.Exp10m1.Spec
import Mathri.Exp.F64.CR.Quick
import Mathri.Exp10.Real
import Mathri.Exp10m1.F64.P9.Ker
import Mathri.Exp10m1.F32.CR.Shell
import Mathri.Exp10m1.F32.Range
import Mathri.Exp10m1.Real
import Mathri.Exp2.F64.CR.Quick
import Mathri.Expm1.F64.M1End
import Mathri.Expm1.F64.P9.Poly
import Mathri.F32.Class
import Mathri.F32.Special
import Mathri.F32.Word
import Mathri.F64.Err
import Mathri.F64.Scale
import Mathri.Real.Exp
import Mathri.Real.Exp2


@[expose] public section

namespace Mathri.Exp10m1

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.FastM Mathri.Expm1 FloatLib.Floats
open Mathri.Exp10
open Mathri.Exp (wSH52)
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The kernel. -/
def wide10 (T : List (BitVec 64)) (x : Binary32) : Binary64 :=
  let X := extF x
  let s := ExecFloat.Binary.fma X (d64 wQInv10) (d64 wSH52)
  wideF T quickW10.wC1 quickW10.wC2 quickW10.wC3 s
    (ExecFloat.Binary.fma (-(s - d64 wSH52)) (d64 wQL2H10) X)

/-- The kernel as a program, on `[ux, x]`. -/
def wide10IR (T : List (BitVec 64)) : Exp [.u32, .f32] .f64 :=
  -- X: [X, ux, x]
  .note (.rem "X = x, exact. Reduction: x = k*log10(2)/512 + r, k an integer.") <|
  .note (.rem "k is in the low bits of s = x*512/log10(2) + 1.5*2^52.") <|
  .let_ "X" (.ext (v# 1))
  -- s: [s, X, ux, x]
  (.let_ "s" (.fma64 (v# 0) (.f64 wQInv10) (.f64 wSH52))
  -- r: [r, s, X, ux, x]
  (.let_ "r" (.fma64 (.neg64 (.sub64 (v# 0) (.f64 wSH52))) (.f64 wQL2H10) (v# 1))
  -- v: [v, r, s, X, ux, x]
  (.let_ "v" (.bits64 (v# 1)) (wideIR T quickW10.wC1 quickW10.wC2 quickW10.wC3))))

/-- The end of the kernel, with FMA and without, for a reduced argument `r` and a polynomial `b`. -/
theorem wide10_fin {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 53) T = true) (hl : tailOK T = true)
    {X r b s : Binary64} {n : ℤ} (hxl : 1 / 2 ^ 120 ≤ |val X|) (hxa : |val X| < 38)
    (hnZ : |n| ≤ 459302) (fr : Fin64 r) (hz : |val X - n * (Real.log 2 / (512 * Real.log 10))| ≤ 293976 / 10 ^ 9)
    (hr : |val r| ≤ 2945 / 10 ^ 7) (h0 : n = 0 → val r = val X)
    (h1 : n ≠ 0 → 29394 / 10 ^ 8 ≤ |val X| ∧
      |val r - (val X - n * (Real.log 2 / (512 * Real.log 10)))| ≤ 160 / 100 / 2 ^ 53 * (|val X| + 294 / 10 ^ 6))
    (hmod : (ExecFloat.Binary.toNatBits s : ℤ) % 4503599627370496 = 2251799813685248 + n) (fb : Fin64 b)
    (eb : |val b - (2592480341699211 / 1125899906842624 + 5969406588676713 / 2251799813685248 * val r + 2290844483125419 / 1125899906842624 * val r ^ 2)| ≤ 1 / 2 ^ 50)
    (ab : |val b| ≤ 25 / 10) :
    let t := quickTF T (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s))
    (Fin64 (ExecFloat.Binary.fma (t * r) b (t - d64 wOne64)) ∧
      |val (ExecFloat.Binary.fma (t * r) b (t - d64 wOne64)) - (e10m1 (val X))| ≤ 1 / 2 ^ 36 * |e10m1 (val X)|) ∧
    Fin64 ((t - d64 wOne64) + t * r * b) ∧
      |val ((t - d64 wOne64) + t * r * b) - (e10m1 (val X))| ≤ 1 / 2 ^ 36 * |e10m1 (val X)| := by
  obtain ⟨n1, n2⟩ := abs_le.1 hnZ
  obtain ⟨k, j, hj, hnk, ft, -, vt, -⟩ := quickT_entry hT _ n (by omega) (by omega) hmod
  obtain ⟨l1, l2⟩ := Mathri.Exp10m1.ln10_lohi
  have hL0 : 0 < Real.log 10 := lt_of_lt_of_le (by norm_num) l1
  have hk : k ≤ 200 := by
    have hL := Real.log_two_gt_d9
    have hΛ : 58 / 10 ^ 5 ≤ Real.log 2 / (512 * Real.log 10) := by
      rw [le_div_iff₀ (by positivity)]
      norm_num at l2 hL ⊢; linarith only [l2, hL]
    have h2 : (n : ℝ) * (Real.log 2 / (512 * Real.log 10)) ≤ 39 := by
      have a := (abs_le.1 hz).1
      have b := (abs_lt.1 hxa).2
      linarith only [a, b]
    by_contra hc
    have h3 : (102400 : ℝ) ≤ n := by exact_mod_cast (by omega : (102400 : ℤ) ≤ n)
    have h4 := mul_le_mul h3 hΛ (by norm_num) (by linarith only [h3])
    norm_num at h4; linarith only [h2, h4]
  unfold e10m1
  rw [Real.rpow_def_of_pos (by norm_num), mul_comm (Real.log 10)]
  have p2 := (pow_le_pow_left₀ (by norm_num) l1 2 : _ ≤ Real.log 10 ^ 2)
  have p2' := (pow_le_pow_left₀ hL0.le l2 2 : Real.log 10 ^ 2 ≤ _)
  have p3 := (pow_le_pow_left₀ (by norm_num) l1 3 : _ ≤ Real.log 10 ^ 3)
  have p3' := (pow_le_pow_left₀ hL0.le l2 3 : Real.log 10 ^ 3 ≤ _)
  have p4 := (pow_le_pow_left₀ (by norm_num) l1 4 : _ ≤ Real.log 10 ^ 4)
  have p4' := (pow_le_pow_left₀ hL0.le l2 4 : Real.log 10 ^ 4 ≤ _)
  have hLa : |Real.log 10| = Real.log 10 := abs_of_pos hL0
  have hP := rel_poly (r := val r) (T := Real.log 10) (R := 2945 / 10 ^ 7)
    (c1 := 2592480341699211 / 1125899906842624) (c2 := 5969406588676713 / 2251799813685248)
    (c3 := 2290844483125419 / 1125899906842624) (c4 := 0) (d1 := 3 / 10 ^ 16) (d2 := 3 / 10 ^ 16)
    (d3 := 5 / 10 ^ 8) (d4 := 1172 / 1000) (A := 300 / 10 ^ 13) hr
    (by rw [hLa]; linarith only [l2]) ((pm hr (hLa.le.trans l2)).trans (by norm_num))
    (by rw [abs_le]; constructor <;> norm_num at l1 l2 ⊢ <;> linarith only [l1, l2])
    (by rw [abs_le]; constructor <;> norm_num at p2 p2' ⊢ <;> linarith only [p2, p2'])
    (by rw [abs_le]; constructor <;> norm_num at p3 p3' ⊢ <;> linarith only [p3, p3'])
    (by rw [abs_le]; constructor <;> norm_num at p4 p4' ⊢ <;> linarith only [p4, p4'])
    (by rw [hLa]; norm_num at l2 ⊢; linarith only [l2])
  rw [zero_mul, add_zero] at hP
  have hUa : |val (X) * Real.log 10| = |val (X)| * Real.log 10 := by rw [abs_mul, hLa]
  have hx0 := abs_nonneg (val (X))
  have hU1 := mul_le_mul_of_nonneg_left l1 hx0
  have hU2 := mul_le_mul_of_nonneg_left l2 hx0
  refine wide_fin (κ := 161 / 100 / 2 ^ 53) (L := Real.log 10) (ρ := val r * Real.log 10)
    (z := (val (X) - n * (Real.log 2 / (512 * Real.log 10))) * Real.log 10) hT hl hj hk ft fr
    fb vt ?_ ?_ ?_ ?_ (by norm_num) ?_
    (le_trans (by norm_num) l1) rfl (hr.trans (by norm_num)) (hP.trans ?_) eb ab
  · have hxe : val (X) * Real.log 10 = ((k : ℝ) + (j : ℝ) / 512) * Real.log 2 +
        (val (X) - n * (Real.log 2 / (512 * Real.log 10))) * Real.log 10 := by
      have : (n : ℝ) = 512 * k + j := by rw [hnk]; push_cast; ring
      rw [this]; field_simp; ring
    rw [hxe, Real.exp_add, ← Mathri.Real.two_rpow_eq, Mathri.Real.two_rpow_add,
      Mathri.Real.two_rpow_int]
  · exact (pm hz (hLa.le.trans l2)).trans (by norm_num)
  · by_cases hn0 : n = 0
    · exact .inl ⟨by rw [hn0]; simp, by rw [h0 hn0, hn0]; simp⟩
    · obtain ⟨g1, g2⟩ := h1 hn0
      refine .inr ⟨?_, ?_⟩
      · rw [hUa]; linarith only [g1, hU1]
      · rw [← sub_mul, hUa]
        refine (pm g2 (hLa.le.trans l2)).trans ?_
        linarith only [hU1, hx0]
  · rw [hUa]; linarith only [hU1, hxl]
  · rw [hUa]; linarith only [hU2, hxa]
  · rw [abs_mul, hLa]
    have := mul_le_mul_of_nonneg_left l1 (abs_nonneg (val r))
    linarith only [this, abs_nonneg (val r)]

/-- **The kernel** is within `2^-36·|10^x - 1|` of `10^x - 1`. -/
theorem wide10_ok {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 53) T = true) (hl : tailOK T = true)
    {x : Binary32} (hx : F32.Fin32 x) (hxl : 1 / 2 ^ 120 ≤ |F32.val x|) (hxa : |F32.val x| < 38) :
    Fin64 (wide10 T x) ∧ |val (wide10 T x) - (e10m1 (F32.val x))| ≤ 1 / 2 ^ 36 * |e10m1 (F32.val x)| := by
  obtain ⟨fX, vX⟩ := ext_spec hx
  rw [← vX] at hxl hxa ⊢
  obtain ⟨n, hn, fr, hz, hr, h0, h1, hmod⟩ := red910 fX (hxa.le.trans (by norm_num))
  have hnZ : |n| ≤ 459302 := by
    have : |(n : ℝ)| ≤ 459302 := hn.trans (by norm_num)
    rw [← Int.cast_abs] at this; exact_mod_cast this
  have w1 := of_decodes (w := quickW10.wC1) (q := 2592480341699211 / 1125899906842624) (by decide +kernel)
  have w2 := of_decodes (w := quickW10.wC2) (q := 5969406588676713 / 2251799813685248) (by decide +kernel)
  have w3 := of_decodes (w := quickW10.wC3) (q := 2290844483125419 / 1125899906842624) (by decide +kernel)
  push_cast at w1 w2 w3
  obtain ⟨fb, eb, ab⟩ := wide_poly fr (hr.trans (by norm_num)) w1 w2 w3 (by norm_num [abs_of_pos])
    (by norm_num [abs_of_pos]) (by norm_num [abs_of_pos])
  refine (wide10_fin hT hl hxl hxa hnZ fr hz hr h0 (fun h => ?_) hmod fb eb ab).1
  obtain ⟨g1, g2⟩ := h1 h
  exact ⟨le_trans (by norm_num) g1, g2.trans (by linarith only [abs_nonneg (val (extF x))])⟩

/-- The inputs of the fast path: `2^-120 ≤ |x| < 38`. -/
def wide10R : Range := ⟨0x03800000, 0x42180000, 0⟩

private theorem rOK : wide10R.ok := by unfold wide10R Range.ok; decide

/-- The word of `7.21875`: past it `b^x < 2^-24` for a negative `x`, where the neighbour test of `in` fails. -/
def wide10Hn : Nat := 0x40e70000

private theorem nOK : wide10R.lo ≤ wide10Hn ∧ wide10Hn ≤ wide10R.hi := by decide

private theorem rLo : F32.wordAbs32 wide10R.lo = 1 / 2 ^ 120 := by
  change F32.wordAbs32 0x03800000 = _; unfold F32.wordAbs32; norm_num

private theorem rHi : F32.wordAbs32 wide10R.hi = 38 := by
  change F32.wordAbs32 0x42180000 = _; unfold F32.wordAbs32; norm_num

/-- `|10^x - 1|` on the fast path. -/
private theorem low {x : ℝ} (h : 1 / 2 ^ 120 ≤ |x|) : 1 / 2 ^ 124 ≤ |e10m1 x| := by
  unfold e10m1
  rw [Real.rpow_def_of_pos (by norm_num)]
  have hl : 1 ≤ Real.log 10 := by have := Mathri.Exp10m1.ln10_gt; linarith only [this]
  refine le_trans (by norm_num) (Mathri.Expm1.expm1_ge (z0 := 1 / 2 ^ 121) (by norm_num) (by norm_num) ?_)
  rw [abs_mul, abs_of_pos (lt_of_lt_of_le (by norm_num) hl)]
  have := mul_le_mul hl h (by norm_num) (le_trans (by norm_num) hl)
  refine le_trans (by norm_num) this

theorem wide10_up {x : ℝ} (h : |x| < 38) : |e10m1 x| ≤ 5 / 2 * 2 ^ (126 : ℤ) := by
  unfold e10m1
  have h1 := (abs_lt.1 h).2
  have h2 : (10 : ℝ) ^ x ≤ 10 ^ (38 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1.le
  rw [show (38 : ℝ) = ((38 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h2
  have h3 := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 10) x
  rw [abs_le]; constructor <;> norm_num at h2 ⊢ <;> linarith only [h2, h3]

private theorem fin {x : Binary32} (h : 0x03800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
    ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x42180000) : F32.Fin32 x :=
  F32.fin_of_magword (h.2.trans (by norm_num))

private theorem inR {x : Binary32} (hx : F32.Fin32 x)
    (h : 0x03800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x42180000) : 1 / 2 ^ 120 ≤ |F32.val x| ∧ |F32.val x| < 38 := by
  refine ⟨?_, ?_⟩
  · rw [← rLo]
    obtain ⟨-, c2, c3⟩ := F32.word_cmp32 hx rOK.1
    rcases eq_or_lt_of_le h.1 with h' | h'
    · exact (c2 h'.symm).ge
    · exact (c3 h').le
  · rw [← rHi]; exact (F32.word_cmp32 hx (rOK.1.trans rOK.2.1.le)).1 h.2

private theorem big {x : Binary32} (h : 2 ^ 128 ≤ e10m1 (F32.val x)) : 38 ≤ |F32.val x| := by
  refine le_abs.2 (.inl ?_)
  by_contra hc
  have h2 : (10 : ℝ) ^ F32.val x ≤ 10 ^ (38 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (not_le.1 hc).le
  rw [show (38 : ℝ) = ((38 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h2
  unfold e10m1 at h
  norm_num at h h2; linarith only [h, h2]

/-- The faithful program on any such kernel, in front of a cold slow path. -/
private theorem wide10P0_fast {ker : Exp [.u32, .f32] .f64} {K : Binary32 → Binary64}
    (hK : ∀ ux x, ker.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = K x)
    (hok : ∀ x : Binary32, F32.Fin32 x → 1 / 2 ^ 120 ≤ |F32.val x| → |F32.val x| < 38 →
      Fin64 (K x) ∧ |val (K x) - (e10m1 (F32.val x))| ≤ 1 / 2 ^ 36 * |e10m1 (F32.val x)|)
    {slow : Fn1} (hS : Exp10m1Spec32 slow.run 0) (name : String) :
    Exp10m1Spec32 (fastFn wide10R ker slow name).run 0 := by
  have e : (fastFn wide10R ker slow name).run = (fastFn wide10R ker slow name).runM .nearest :=
    (funext (Fn1.runM_nearest _)).symm
  have es : slow.runM .nearest = slow.run := funext (Fn1.runM_nearest _)
  rw [e]
  have off : ∀ x : Binary32, ¬ (0x03800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x42180000) →
      (fastFn wide10R ker slow name).runM .nearest x = slow.run x := fun x h => by
    rw [fastFn_off rOK hK slow name h, es]
  refine ⟨fun x => ?_, fun x hx h1 => ?_, fun x hx => ?_, ?_, ?_, fun x hx h1 => ?_⟩
  rotate_left
  · rw [off x (fun h => absurd (inR hx h).2 (not_lt.2 (big h1)))]; exact hS.2.1 x hx h1
  · rw [off x (fun h => absurd (fin h) (F32.nan_not_fin hx))]; exact hS.2.2.1 x hx
  · rw [off F32.inf32 (by decide)]; exact hS.2.2.2.1
  · rw [off F32.ninf32 (by decide)]; exact hS.2.2.2.2.1
  · rw [off x (fun h => absurd (inR hx h).1 (by rw [h1, abs_zero]; norm_num))]
    exact hS.2.2.2.2.2 x hx h1
  refine fastFn_spec rOK hK (P := fun x y => F32.Fin32 x → e10m1 (F32.val x) < 2 ^ 128 →
    F32.Fin32 y ∧ |F32.val y - (e10m1 (F32.val x))| ≤
      (2 : ℝ) ^ (0 : ℤ) * F32.ulp (e10m1 (F32.val x)))
    (fun x => by rw [es]; exact hS.1 x) (fun x hx _ hlo hhi _ _ => ?_) x
  rw [rLo] at hlo; rw [rHi] at hhi
  obtain ⟨fy, ey⟩ := hok x hx hlo hhi
  rw [zpow_zero, one_mul]
  exact wide_faithful fy ey (wide10_up hhi)

/-- `Exp10m1Spec32` within one ulp in the form of `Mathri.Expm1.FaithEnds`. -/
private theorem faith10_iff {f : Binary32 → Binary32} :
    Exp10m1Spec32 f 0 ↔ FaithEnds (e10m1) (fun X => 2 ^ 128 ≤ e10m1 X) f := by
  unfold Exp10m1Spec32 Exp10m1Ends32 FaithEnds
  simp only [not_le, zpow_zero, one_mul]
  rfl

/-- The program of the other inputs: the selects of `Mathri.Expm1.endsIR`. -/
def wide10P0Fn (ker : Exp [.u32, .f32] .f64) (slow : Fn1) (slowName name : String) : Fn1 :=
  wideP0Fn wide10R ker 0x40026bb1bbb55516 0x421a209b slow slowName name

private theorem off10_spec {slow : Fn1} (hS : Exp10m1Spec32 slow.run 0) (slowName : String) :
    Exp10m1Spec32 (offFn wide10R 0x40026bb1bbb55516 0x421a209b slow slowName).run 0 := by
  refine faith10_iff.2 ?_
  refine offFn_spec rOK (by decide) (by decide +kernel)
    (faith10_iff.1 hS) (fun x hx h0 => ?_)
    (fun x hx h0 hlt => ?_) (fun X h => ?_) (fun x h => ?_) (fun X h => ?_) slowName
  · rcases zero_cases hx h0 with rfl | rfl <;> decide +kernel
  · rw [rLo] at hlt
    unfold e10m1
    rw [Real.rpow_def_of_pos (by norm_num)]
    refine tiny_mul (q := 2592480341699211 / 1125899906842624) (of_decodes (by decide +kernel)) ?_
      ⟨by linarith only [ln10_gt], by linarith only [ln10_lt]⟩ hx h0 (hlt.trans (by norm_num))
    obtain ⟨h1, h2⟩ := ln10_mem
    have h3 : (2592480341699211 / 1125899906842624 - 1 / 2 ^ 40 : ℝ) ≤ ln10Lo := by unfold ln10Lo l10N l54N Mathri.Real.ln2N256; norm_num
    have h4 : (ln10Hi : ℝ) ≤ 2592480341699211 / 1125899906842624 + 1 / 2 ^ 40 := by unfold ln10Hi l10N l54N Mathri.Real.ln2N256; norm_num
    push_cast; rw [abs_le]; constructor <;> linarith only [h1, h2, h3, h4]
  · rw [rHi] at h
    refine neg_one_faithful rfl (Real.rpow_pos_of_pos (by norm_num) X).le ?_
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [h] : X ≤ -26)).trans ?_
    rw [show (-26 : ℝ) = ((-26 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
  · have h1 : F32.wordAbs32 0x421a209b = 10100891 / 262144 := by unfold F32.wordAbs32; norm_num
    rw [h1] at h; exact x1_above h
  · rw [rHi]
    have h1 : (10 : ℝ) ^ X ≥ 2 ^ 128 := by unfold e10m1 at h; linarith only [h]
    by_contra hc
    have h2 : (10 : ℝ) ^ X ≤ 10 ^ (38 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (not_le.1 hc).le
    rw [show (38 : ℝ) = ((38 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h2
    norm_num at h1 h2; linarith only [h1, h2]

/-- The faithful program on any such kernel. -/
theorem wide10P0_of {ker : Exp [.u32, .f32] .f64} {K : Binary32 → Binary64}
    (hK : ∀ ux x, ker.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = K x)
    (hok : ∀ x : Binary32, F32.Fin32 x → 1 / 2 ^ 120 ≤ |F32.val x| → |F32.val x| < 38 →
      Fin64 (K x) ∧ |val (K x) - (e10m1 (F32.val x))| ≤ 1 / 2 ^ 36 * |e10m1 (F32.val x)|)
    {slow : Fn1} (hS : Exp10m1Spec32 slow.run 0) (slowName name : String) :
    Exp10m1Spec32 (wide10P0Fn ker slow slowName name).run 0 := by
  unfold wide10P0Fn
  rw [wideP0Fn_run rfl hK]
  exact wide10P0_fast hK hok (off10_spec hS slowName) name

/-- **`exp10m1f` on the kernel is faithful**, given a faithful slow path. -/
theorem wide10P0_spec {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 53) T = true)
    (hl : tailOK T = true) {slow : Fn1} (hS : Exp10m1Spec32 slow.run 0) (slowName name : String) :
    Exp10m1Spec32 (wide10P0Fn (wide10IR T) slow slowName name).run 0 :=
  wide10P0_of (K := wide10 T) (fun _ _ => rfl) (fun _ hx => wide10_ok hT hl hx) hS slowName name

/-- The interval program on any such kernel, in every rounding mode. -/
theorem wide10In_of {ker : Exp [.u32, .f32] .f64} {K : Binary32 → Binary64}
    (hK : ∀ ux x, ker.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = K x)
    (hok : ∀ x : Binary32, F32.Fin32 x → 1 / 2 ^ 120 ≤ |F32.val x| → |F32.val x| < 38 →
      Fin64 (K x) ∧ |val (K x) - (e10m1 (F32.val x))| ≤ 1 / 2 ^ 36 * |e10m1 (F32.val x)|)
    {slow : Fn1I} (hS : ∀ m : Mode, Exp10m1Spec32In (slow.runM m))
    (slowName name : String) (m : Mode) :
    Exp10m1Spec32In ((wideInFn wide10R wide10Hn ker slow slowName name).runM m) := by
  by_cases hm : m = .nearest
  · subst hm
    have h0 := hS .nearest
    rw [Fn1I.runM_nearest] at h0 ⊢
    have hor := fun x => wideInFn_or nOK rOK hK slow slowName name x
    have hout : ∀ x : Binary32, ¬ F32.Fin32 x →
        (wideInFn wide10R wide10Hn ker slow slowName name).run x = slow.run x :=
      fun x hx => (hor x).resolve_left fun h => hx h.1
    obtain ⟨hin, hnan, hinf, hninf⟩ := h0
    refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
    · rcases hor x with ⟨-, hlo, hhi, he⟩ | he
      · rw [rLo] at hlo; rw [rHi] at hhi
        rw [he]
        obtain ⟨fy, ey⟩ := hok x hx hlo hhi
        exact wide_encl (Y := e10m1 (F32.val x)) fy ey (low hlo) (wide10_up hhi) (hin x hx)
      · rw [he]; exact hin x hx
    · rw [hout x (F32.nan_not_fin hx)]; exact hnan x hx
    · rw [hout F32.inf32 (by decide)]; exact hinf
    · rw [hout F32.ninf32 (by decide)]; exact hninf
  · rw [funext (wideInFn_runM hm wide10R wide10Hn ker slow slowName name)]; exact hS m

/-- **`exp10m1f_in` on the kernel encloses strictly in every rounding mode**, given a slow path that
does. -/
theorem wide10In_spec {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 53) T = true)
    (hl : tailOK T = true) {slow : Fn1I} (hS : ∀ m : Mode, Exp10m1Spec32In (slow.runM m))
    (slowName name : String) (m : Mode) :
    Exp10m1Spec32In ((wideInFn wide10R wide10Hn (wide10IR T) slow slowName name).runM m) :=
  wide10In_of (K := wide10 T) (fun _ _ => rfl) (fun _ hx => wide10_ok hT hl hx) hS slowName name m

/-- **`exp10m1f` with the rounding test on a kernel is correctly rounded in every rounding mode**, given a
slow path that is. -/
theorem wide10CR_of {ker : Exp [.u32, .f32] .f64} {K : Binary32 → Binary64}
    (hK : ∀ ux x, ker.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = K x)
    (hok : ∀ x : Binary32, F32.Fin32 x → 1 / 2 ^ 120 ≤ |F32.val x| → |F32.val x| < 38 →
      Fin64 (K x) ∧ |val (K x) - (e10m1 (F32.val x))| ≤ 1 / 2 ^ 36 * |e10m1 (F32.val x)|)
    {slow : Fn1} (hS : ∀ m : Mode, Exp10m1Spec32RM m (slow.runM m)) (slowName name : String) (m : Mode) :
    Exp10m1Spec32RM m ((wideCRFn wide10R ker slow slowName name).runM m) := by
  by_cases hm : m = .nearest
  · subst hm
    have h0 := hS .nearest
    rw [show slow.runM .nearest = slow.run from funext (Fn1.runM_nearest _)] at h0
    rw [show (wideCRFn wide10R ker slow slowName name).runM .nearest =
      (wideCRFn wide10R ker slow slowName name).run from funext (Fn1.runM_nearest _)]
    have hor := fun x => wideCRFn_or rOK hK slow slowName name x
    have hout : ∀ x : Binary32, (F32.Fin32 x → F32.val x = 0) →
        (wideCRFn wide10R ker slow slowName name).run x = slow.run x :=
      fun x hx => (hor x).resolve_left fun h => by
        have h1 := h.2.1
        rw [rLo, hx h.1, abs_zero] at h1
        norm_num at h1
    obtain ⟨hin, hnan, hinf, hninf, hz⟩ := h0
    refine ⟨fun x hx hx0 => ?_, fun x hx => ?_, ?_, ?_, fun x hx hx0 => ?_⟩
    · rcases hor x with ⟨-, hlo, hhi, ht, he⟩ | he
      · rw [rLo] at hlo; rw [rHi] at hhi
        rw [he]
        obtain ⟨fy, ey⟩ := hok x hx hlo hhi
        exact wide_test fy ey (low hlo) (wide10_up hhi) ht
      · rw [he]; exact hin x hx hx0
    · rw [hout x (fun h => absurd h (F32.nan_not_fin hx))]; exact hnan x hx
    · rw [hout F32.inf32 (fun h => absurd h (by decide))]; exact hinf
    · rw [hout F32.ninf32 (fun h => absurd h (by decide))]; exact hninf
    · rw [hout x (fun _ => hx0)]; exact hz x hx hx0
  · rw [funext (wideCRFn_runM hm wide10R ker slow slowName name)]; exact hS m

end Mathri.Exp10m1
