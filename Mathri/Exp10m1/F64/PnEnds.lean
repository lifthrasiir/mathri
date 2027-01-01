/-
The tiny and the large arguments of the binary64 `exp10m1_pN` with FMA in round-to-nearest, in front of their slow
paths (`ends10Fn`): `x·c + 2x`, `c` the binary64 next to `log 10 - 2`, for `|x| < 2^-56`, `+∞` from `309` up and `-1`
from `-309` down. Selects choose among the three: which of them an input of any magnitude takes cannot be predicted.

`e10m1MidFn` is `e10m1PnFn` with its tiny and its huge arguments on one path.
-/
module

public import Mathri.Expm1.F64.AnyMode.WideFn
public import Mathri.Exp10m1.F64.PnFn
public import Mathri.Exp10m1.Spec
import Mathri.Expm1.F64.AnyMode.NoFma.Spec
import Mathri.Expm1.F64.AnyMode.Spec
import Mathri.Expm1.F64.AnyMode.WideSpec
import Mathri.Exp10.Real
import Mathri.Exp10m1.Real
import Mathri.Exp10m1.Real
import Mathri.Exp10m1.F64.CR.Shell
import Mathri.F64.Abs
import Mathri.F64.Bits
import Mathri.F64.Class
import Mathri.F64.EFT
import Mathri.F64.FastSum
import Mathri.F64.Mode
import Mathri.F64.ModeDD
import Mathri.F64.Sign
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Exp10m1

open Mathri.IR Mathri.Expm1 Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `log 10 - 2` rounded: unlike that of `log 10` itself, its error is far below `2^-54`. -/
def wMid : ℕ := 0x3fd35d8dddaaa8ac

/-- The word of `309`. -/
def wOver10 : ℕ := 0x4073500000000000

/-- The ends on `x` (variable 0). -/
def ends10IR : Exp [.f64] .f64 :=
  endsPIR wTinyB.toNat (.fma64 (v# 0) (.f64 wMid) (.add64 (v# 0) (v# 0)))

/-- `f` with the ends in front. -/
def ends10Fn (f : Fn1D) : Fn1D :=
  ⟨f.name, .note (.rem "Tiny or huge x, without a branch between the two: x*log(10), +inf or -1.") <|
    .ite (quickCond wTinyB.toNat wOver10) ends10IR f.body⟩

/-- `x·c + 2x` is faithful below `2^-56`. -/
theorem tiny10_close {x : Binary64} (fx : Fin64 x) (hX : |val x| ≤ 1 / 2 ^ 56) :
    Fin64 (ExecFloat.Binary.fma x (d64 wMid) (x + x)) ∧
      |val (ExecFloat.Binary.fma x (d64 wMid) (x + x)) - e10m1 (val x)| ≤ ulp (e10m1 (val x)) := by
  obtain ⟨fc, vc⟩ := of_decodes (w := wMid) (q := 1362722112055851 / 4503599627370496) (by decide +kernel)
  obtain ⟨lo, hi⟩ := Mathri.Exp10.ln10_mem
  unfold Mathri.Exp10.ln10Lo at lo
  unfold Mathri.Exp10.ln10Hi at hi
  push_cast at lo hi vc
  have e0 : e10m1 (val x) = Real.exp (val x * Real.log 10) - 1 := by
    unfold e10m1; rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
  rw [e0]
  obtain ⟨e, -, h3⟩ := tinyProd_err (c := val (d64 wMid) + 2) (L := Real.log 10) (δ := 1 / 16) hX
    (by linarith only [lo]) (by linarith only [hi]) (by
      rw [abs_le]; constructor <;> linarith only [vc, lo, hi]) (by linarith only [hi])
  have big : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  obtain ⟨ft, vt⟩ := addM_spec .nearest fx fx (by
    refine (abs_add_le _ _).trans ?_
    linarith only [hX, big])
  rw [← two_mul, roundAtM_of_onGrid .nearest (onGrid_two_mul (onGrid_val fx))] at vt
  change Fin64 (x + x) at ft
  change val (x + x) = _ at vt
  have eV : val x * val (d64 wMid) + val (x + x) = val x * (val (d64 wMid) + 2) := by rw [vt]; ring
  have hV : |val x * (val (d64 wMid) + 2)| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (val x * (val (d64 wMid) + 2)) (Real.exp (val x * Real.log 10) - 1)
    linarith only [this, e, h3, hX]
  obtain ⟨fy, vy⟩ := fmaM_val .nearest fx fc ft (by rw [eV]; exact hV.trans big)
  refine ⟨fy, ?_⟩
  rw [eV] at vy
  rw [vy]
  refine faithful (e.trans ?_)
  have u := ulp_ge (Real.exp (val x * Real.log 10) - 1)
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at u
  have := abs_nonneg (Real.exp (val x * Real.log 10) - 1)
  linarith only [u, this]

/-- The program is `f`, or on a finite `x` the value of the end of `x`. -/
theorem ends10_run (f : Fn1D) (x : Binary64) :
    (ends10Fn f).run x = f.run x ∨ Fin64 x ∧
      ((|val x| ≤ 1 / 2 ^ 56 ∧ (ends10Fn f).run x = ExecFloat.Binary.fma x (d64 wMid) (x + x)) ∨
        (309 ≤ val x ∧ (ends10Fn f).run x = inf64) ∨ (val x ≤ -309 ∧ (ends10Fn f).run x = mone64)) := by
  let pool : ℕ → Binary32 := fun w => ExecFloat.Binary.ofNatBits w
  have run : (ends10Fn f).run x = if (quickCond wTinyB.toNat wOver10).evalM .nearest pool (.cons x .nil) = true then
      ends10IR.evalM .nearest pool (.cons x .nil) else f.run x := by
    simp only [← Exp.evalM_nearest, ends10Fn, Fn1D.run, Exp.eval, Exp.evalM]
    rfl
  by_cases c : (quickCond wTinyB.toNat wOver10).evalM .nearest pool (.cons x .nil) = true
  swap
  · rw [ite_eq_right c] at run; exact .inl run
  rw [ite_eq_left c] at run
  have v : ends10IR.evalM .nearest pool (.cons x .nil) = _ := endsPIR_evalM (by decide) _ .nearest pool x
  rw [v] at run
  obtain ⟨fx, h⟩ := quickCond_spec (by decide) (by decide) (by decide) c
  refine .inr ⟨fx, ?_⟩
  have wS : wordAbs wTinyB.toNat = 1 / 2 ^ 56 := by
    unfold wordAbs; norm_num [show wTinyB.toNat = 0x3c70000000000000 from rfl]
  have wB : wordAbs wOver10 = 309 := by unfold wordAbs; norm_num [wOver10]
  rw [wS, wB] at h
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · rw [ite_eq_left a] at run
    exact .inl ⟨b.le, run⟩
  · have n : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTinyB.toNat :=
      not_lt.2 (le_trans (by decide) a)
    rw [ite_eq_right n] at run
    obtain ⟨s1, s2, -, -⟩ := val_word_sign x fx
    by_cases s : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · rw [ite_eq_left s] at run
      rw [abs_of_nonneg (s1 s)] at b
      exact .inr (.inl ⟨b, run⟩)
    · rw [ite_eq_right s] at run
      rw [abs_of_nonpos (s2 (not_lt.1 s))] at b
      exact .inr (.inr ⟨by linarith only [b], run⟩)

/-- **The ends keep the promise** of `f`, within `2^p` ulp. -/
theorem ends10_spec {f : Fn1D} {p : ℤ} (hp : 0 ≤ p) (h : Exp10m1Spec64 f.run p) :
    Exp10m1Spec64 (ends10Fn f).run p := by
  obtain ⟨hm, hhi, hnan, hinf, hninf, h0⟩ := h
  have p1 : (1 : ℝ) ≤ 2 ^ p := one_le_zpow₀ (by norm_num) hp
  have small : ∀ X : ℝ, X ≤ 1 → ¬ 2 ^ 1024 ≤ e10m1 X := by
    intro X hX hc
    have h1 : (10 : ℝ) ^ X ≤ 10 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hX
    rw [Real.rpow_one] at h1
    have h2 : (10 : ℝ) ≤ 2 ^ 1024 :=
      le_trans (by norm_num : (10 : ℝ) ≤ 2 ^ 4) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    unfold e10m1 at hc
    linarith only [h1, h2, hc]
  have large : ∀ X : ℝ, 309 ≤ X → 2 ^ 1024 ≤ e10m1 X := by
    intro X hX
    have h1 : (10 : ℝ) ^ (309 : ℝ) ≤ 10 ^ X := Real.rpow_le_rpow_of_exponent_le (by norm_num) hX
    rw [show (309 : ℝ) = ((309 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
    have h2 : (2 : ℝ) ^ 1024 + 1 ≤ 10 ^ 309 := by norm_num
    unfold e10m1
    linarith only [h1, h2]
  have out : ∀ x, ¬ Fin64 x → (ends10Fn f).run x = f.run x := fun x hx =>
    (ends10_run f x).resolve_right fun c => hx c.1
  refine ⟨fun x hx hl => ?_, fun x hx hv => ?_, fun x hx => ?_, ?_, ?_, fun x hx hv => ?_⟩
  · rcases ends10_run f x with e | ⟨-, ⟨a, e⟩ | ⟨a, e⟩ | ⟨a, e⟩⟩
    · rw [e]; exact hm x hx hl
    · rw [e]
      obtain ⟨f1, e1⟩ := tiny10_close hx a
      exact ⟨f1, e1.trans (le_mul_of_one_le_left
        (le_trans (mul_nonneg (by positivity) (abs_nonneg _)) (ulp_ge _)) p1)⟩
    · exact absurd hl (not_lt.2 (large _ a))
    · rw [e]
      have t : val x * Real.log 10 ≤ -40 := by
        have l := ln10_gt
        have := mul_le_mul_of_nonneg_right a (show 0 ≤ Real.log 10 by linarith only [l])
        linarith only [this, l]
      have g := farNf_spec .down t
      rw [show emNfFar .down = mone64 from by decide +kernel] at g
      have e0 : e10m1 (val x) = Real.exp (val x * Real.log 10) - 1 := by
        unfold e10m1; rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
      rw [e0]
      exact ⟨g.1, g.2.2.trans (le_mul_of_one_le_left
        (le_trans (mul_nonneg (by positivity) (abs_nonneg _)) (ulp_ge _)) p1)⟩
  · rcases ends10_run f x with e | ⟨-, ⟨a, e⟩ | ⟨a, e⟩ | ⟨a, e⟩⟩
    · rw [e]; exact hhi x hx hv
    · exact absurd hv (small _ ((le_abs_self _).trans (a.trans (by norm_num))))
    · exact e
    · exact absurd hv (small _ (by linarith only [a]))
  · rw [out x (nan_not_fin hx)]; exact hnan x hx
  · rw [out inf64 (by decide)]; exact hinf
  · rw [out ninf64 (by decide)]; exact hninf
  · rcases ends10_run f x with e | ⟨-, ⟨-, e⟩ | ⟨a, -⟩ | ⟨a, -⟩⟩
    · rw [e]; exact h0 x hx hv
    · have w := sp64_zero hx hv
      have l := toNatBits_lt64 x
      have t : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 0x8000000000000000 := by omega
      rw [e]
      rcases t with t | t <;> rw [← ExecFloat.Binary.ofNatBits_toNatBits x, t] <;> decide +kernel
    · linarith only [a, hv]
    · linarith only [a, hv]

/-! ## `e(x) - 1` between -/

/-- A program that takes its value from one of two that keep the promise keeps it. -/
theorem spec_either {f g h : Binary64 → Binary64} {p : ℤ} (hf : ∀ x, f x = g x ∨ f x = h x)
    (hg : Exp10m1Spec64 g p) (hh : Exp10m1Spec64 h p) : Exp10m1Spec64 f p := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hg
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hh
  refine ⟨fun x hx hl => ?_, fun x hx hv => ?_, fun x hx => ?_, ?_, ?_, fun x hx hv => ?_⟩
  · rcases hf x with e | e <;> rw [e]
    exacts [g1 x hx hl, h1 x hx hl]
  · rcases hf x with e | e <;> rw [e]
    exacts [g2 x hx hv, h2 x hx hv]
  · rcases hf x with e | e <;> rw [e]
    exacts [g3 x hx, h3 x hx]
  · rcases hf inf64 with e | e <;> rw [e] <;> assumption
  · rcases hf ninf64 with e | e <;> rw [e] <;> assumption
  · rcases hf x with e | e <;> rw [e]
    exacts [g6 x hx hv, h6 x hx hv]

/-- `e(x) - 1` for `2^-7 ≤ |x| < 309`, and `rest` for the tiny and the huge arguments. -/
def e10m1MidFn (rest e : Exp [.f64] .f64) (name : String) : Fn1D :=
  ⟨name, .ite (.expect (rangeE 0x3f80000000000000 wOver10) true) (.sub64 e (.f64 0x3ff0000000000000)) rest⟩

/-- **Within `2^N` ulp**, as `e10m1PnFn` is. -/
theorem e10m1MidFn_spec {rest e : Exp [.f64] .f64} {p : ℕ} {N : ℤ} (hp : p ≤ 9)
    (ht : Exp10m1Spec64 (fun x => rest.eval (.cons x .nil)) 0)
    (he : Exp10.Exp10Spec64 (fun x => e.eval (.cons x .nil)) p)
    (hN0 : 0 ≤ N) (hN : (114 * 2 ^ p + 2 : ℝ) ≤ 2 ^ N) (name : String) :
    Exp10m1Spec64 (e10m1MidFn rest e name).run N := by
  refine spec_either (g := (e10m1PnFn rest e name).run) (fun x => ?_) (e10m1PnFn_spec hp ht he hN0 hN name)
    (show Exp10m1Spec64 (fun x => rest.eval (.cons x .nil)) N from
      ⟨fun x hx hl => F64.close_mono (ht.1 x hx hl) hN0, ht.2⟩)
  let pool : ℕ → Binary32 := fun w => ExecFloat.Binary.ofNatBits w
  have h := rangeE_iff .nearest pool x (S := 0x3f80000000000000) (H := wOver10) (by decide) (by decide)
  have run : (e10m1MidFn rest e name).run x =
      if (rangeE 0x3f80000000000000 wOver10).evalM .nearest pool (.cons x .nil) = true then
        e.eval (.cons x .nil) - one64 else rest.eval (.cons x .nil) := by
    simp only [← Exp.evalM_nearest, e10m1MidFn, Fn1D.run, Exp.eval, Exp.evalM]
    rfl
  rw [run]
  by_cases c : (rangeE 0x3f80000000000000 wOver10).evalM .nearest pool (.cons x .nil) = true
  · left
    have g : (e10m1PnFn rest e name).run x = _ := subOneFn_run _ rest e name x
    rw [ite_eq_left c, g, ite_eq_right (show ¬ _ < (0x3f80000000000000#64).toNat from not_lt.2 (h.1 c).1)]
  · right
    rw [ite_eq_right c]

end Mathri.Exp10m1
