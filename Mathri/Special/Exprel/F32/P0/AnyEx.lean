/-
`mathri_exprelf_p0_any` (`anyFn`): `exprelf` within an ulp in every rounding mode, without FMA and
with no axiom, which `mathri_exprelf_p0` runs outside round-to-nearest, in binary64 in the caller's
mode: `(K(x) - 1)/x` with the FMA-free kernel of `mathri_expf_p0`, `K(x/2)^2/x` from `64` on, `-1/x`
below `-64` and `1 + x/2 + x^2/6 + x^3/24` for `|x| < 2^-10`, rounded to nearest on its words.
-/
module

public import Mathri.Special.Exprel.Promise
public import Mathri.Special.Exprel.F32.P0.Inst
public import Mathri.Special.F32.AnyRnd
public import Mathri.Registry.Base
public import Mathri.Exp.F32.Inst
import Mathri.Exp.F32.AnyMode.Kernel
import Mathri.Special.Exprel.F32.P0.Spec
import Mathri.Special.Logistic.F64.Err
import Mathri.F64.Mode
import Mathri.F64.ModeDiv
import Mathri.F32.Class
import Mathri.F32.Decode
import Mathri.F32.Word
import Mathri.Real.Exp

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Exprel.F32.P0.AnyEx

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Exprel Mathri.Special Mathri.Special.Logistic Mathri.Exp
open Mathri.Special.F32 (rndW_faithful_max halfM half_exact)
open Mathri.Exp.F32.Inst (E inst poly63)

def w64 : Nat := 0x4050000000000000
def wM10 : Nat := 0xbf50000000000000
def w10 : Nat := 0x3f50000000000000
def wSix : Nat := 0x3fc5555555555555
def wTf : Nat := 0x3fa5555555555555

/-- `1 + y (1/2 + y (1/6 + y/24))`, `y` at variable 0. -/
def serIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .add64 (.f64 0x3ff0000000000000) (.mul64 (v# 0) (.add64 (.f64 0x3fe0000000000000)
    (.mul64 (v# 0) (.add64 (.f64 wSix) (.mul64 (v# 0) (.f64 wTf))))))

/-- The kernel of `expf_p0` on the binary32 `e`. -/
def kerIR {Γ : List Ty} (e : Exp Γ .f32) : Exp Γ .f64 :=
  .call (ps := [.f32, .u32]) "exprelf_any_exp" .hot (efKerIR E) (.tcons e (.tcons (.bits e) .tnil)) ["x", "ux"]

/-- The body, in `[y, x]`. -/
def bodyIR : Exp [.f64, .f32] .f32 :=
  .ite (.lt64 (v# 0) (.f64 wOvf))
    (.ite (.lt64 (v# 0) (.f64 wM64))
      (.note (.rem "x < -64: -1/x.") <|
        F32.rndWIR (.div64 (.f64 0xbff0000000000000) (v# 0)))
      (.ite (.ite (.lt64 (.f64 wM10) (v# 0)) (.lt64 (v# 0) (.f64 w10)) (.bconst false))
        (.note (.rem "|x| < 2^-10: the series.") <|
          .let_ "s" serIR (F32.rndWIR (v# 0)))
        (.ite (.lt64 (v# 0) (.f64 w64))
          (.let_ "q" (.div64 (.sub64 (kerIR (v# 1)) (.f64 0x3ff0000000000000)) (v# 0))
            (F32.rndWIR (v# 0)))
          (.note (.rem "From 64 on e^x = e^(x/2)^2, and the 1 is below 2^-92 of it.") <|
            .let_ "k" (kerIR (.mul (v# 1) (.f32 0x3f000000)))
              (.let_ "q" (.div64 (.mul64 (v# 0) (v# 0)) (v# 1)) (F32.rndWIR (v# 0)))))))
    (.flag .overflow (v# 1) (k32 0x7f800000#32))

def anyIR : Exp [.f32] .f32 :=
  .note (.rem "(e^x - 1)/x in binary64 in the current mode, rounded to nearest on its words.") <|
  shIR bodyIR (k32 0x7f800000#32) (k32 0#32)

def anyFn : Fn1 := ⟨"mathri_exprelf_p0_any", anyIR⟩

/-- The series in the mode `m`. -/
def serM (m : Mode) (y : Binary64) : Binary64 :=
  add64M m (ExecFloat.Binary.ofNatBits 0x3ff0000000000000)
    (mul64M m y (add64M m (ExecFloat.Binary.ofNatBits 0x3fe0000000000000)
      (mul64M m y (add64M m (ExecFloat.Binary.ofNatBits wSix)
        (mul64M m y (ExecFloat.Binary.ofNatBits wTf))))))

/-- The body in the mode `m`. -/
noncomputable def bodyM (m : Mode) (x : Binary32) (y : Binary64) : Binary32 :=
  if decide (y < ExecFloat.Binary.ofNatBits wOvf) then
    if decide (y < ExecFloat.Binary.ofNatBits wM64) then
      F32.rndWF (div64M m (ExecFloat.Binary.ofNatBits 0xbff0000000000000) y)
    else if (if decide ((ExecFloat.Binary.ofNatBits wM10 : Binary64) < y)
        then decide (y < ExecFloat.Binary.ofNatBits w10) else false) then F32.rndWF (serM m y)
    else if decide (y < ExecFloat.Binary.ofNatBits w64) then
      F32.rndWF (div64M m
        (sub64M m (efKerM m E x) (ExecFloat.Binary.ofNatBits 0x3ff0000000000000)) y)
    else F32.rndWF (div64M m (mul64M m (efKerM m E (halfM m x)) (efKerM m E (halfM m x))) y)
  else cF32 0x7f800000#32

/-- The program in the mode `m`. -/
noncomputable def anyF (m : Mode) (x : Binary32) : Binary32 :=
  shG (fun x _ => bodyM m x (extM m x)) 0x7f800000#32 0#32 x

private theorem kerCall (m : Mode) {Γ : List Ty} (e : Exp Γ .f32) (ρ : Env Γ) :
    (kerIR e).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      efKerM m E (e.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ) := by
  simp only [kerIR, Exp.evalM, Env.pushT]
  simp only [efKerIR, Exp.evalM]
  rfl

theorem anyFn_runM (m : Mode) (x : Binary32) : anyFn.runM m x = anyF m x := by
  unfold anyFn Fn1.runM anyIR anyF shG shIR bodyIR bodyM serM halfM k32
  simp only [serIR, Exp.evalM, Env.get, F32.rndWIR_evalM, kerCall, decide_eq_true_eq]
  rfl

private theorem big : (2 : ℝ) ^ 200 ≤ 2 ^ (1023 : ℤ) :=
  le_trans (by norm_num : (2 : ℝ) ^ 200 ≤ 2 ^ (200 : ℤ))
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num))

private theorem u2 : 2 * u = 1 / 2 ^ 52 := by unfold u; norm_num

private theorem eta_le : 2 * η ≤ 1 / 2 ^ 500 := by
  unfold η
  have : (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ (-501 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  rw [show (1 : ℝ) / 2 ^ 500 = 2 * 2 ^ (-501 : ℤ) by norm_num]
  linarith only [this]

/-- One operation: the error, and a bound of the result. -/
private theorem step {v z B : ℝ} (hv : |v - z| ≤ 2 * u * |z| + 2 * η) (hz : |z| ≤ B)
    (hB : 1 / 2 ^ 20 ≤ B) : |v - z| ≤ 1 / 2 ^ 51 * B ∧ |v| ≤ 2 * B := by
  have hη := eta_le
  have B0 : 0 ≤ B := le_trans (by positivity) hB
  have h1 : (1 : ℝ) / 2 ^ 500 ≤ 1 / 2 ^ 52 * B := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hB (by positivity))
    norm_num
  have h2 := mul_le_mul_of_nonneg_left hz (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
  have e : |v - z| ≤ 1 / 2 ^ 51 * B := by
    rw [u2] at hv
    linarith only [hv, hη, h1, h2]
  refine ⟨e, ?_⟩
  have h3 := abs_sub_abs_le_abs_sub v z
  have h4 := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ^ 51 ≤ 1 by norm_num) B0
  linarith only [h3, h4, e, hz]

/-- The series of `exprel`. -/
theorem exprel_ser {x : ℝ} (h : |x| ≤ 1 / 2 ^ 10) :
    |exprel x - (1 + x * (1 / 2 + x * (1 / 6 + x * (1 / 24))))| ≤ 1 / 2 ^ 40 := by
  unfold exprel
  by_cases h0 : x = 0
  · rw [ite_eq_left h0, h0]; norm_num
  rw [ite_eq_right h0]
  have hx1 : |x| ≤ 1 := h.trans (by norm_num)
  have hb := Real.exp_bound hx1 (n := 5) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hb
  have e : (Real.exp x - 1) / x - (1 + x * (1 / 2 + x * (1 / 6 + x * (1 / 24)))) =
      (Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24)) / x := by field_simp; ring
  have hp : 0 < |x| := abs_pos.2 h0
  rw [e, abs_div, div_le_iff₀ hp]
  refine hb.trans ?_
  have h4 := pow_le_pow_left₀ (abs_nonneg x) h 4
  have h5 : |x| ^ 5 = |x| ^ 4 * |x| := by ring
  rw [h5]
  have h6 := mul_le_mul_of_nonneg_right h4 hp.le
  norm_num at h6 ⊢
  linarith only [h6, hp]

theorem ser_spec (m : Mode) {y : Binary64} (hy : Fin64 y) (h : |val y| ≤ 1 / 2 ^ 10) :
    Fin64 (serM m y) ∧ |val (serM m y) - exprel (val y)| ≤ 1 / 2 ^ 26 * |exprel (val y)| := by
  obtain ⟨o1, o2⟩ := F64.of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  obtain ⟨h1, h2⟩ := F64.of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
  obtain ⟨s1, s2⟩ := F64.of_decodes (w := wSix) (q := 6004799503160661 / 2 ^ 55) (by decide +kernel)
  obtain ⟨t1, t2⟩ := F64.of_decodes (w := wTf) (q := 6004799503160661 / 2 ^ 57) (by decide +kernel)
  change Fin64 (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) at o1
  change val (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) = _ at o2
  change Fin64 (ExecFloat.Binary.ofNatBits 0x3fe0000000000000) at h1
  change val (ExecFloat.Binary.ofNatBits 0x3fe0000000000000 : Binary64) = _ at h2
  change Fin64 (ExecFloat.Binary.ofNatBits wSix) at s1
  change val (ExecFloat.Binary.ofNatBits wSix : Binary64) = _ at s2
  change Fin64 (ExecFloat.Binary.ofNatBits wTf) at t1
  change val (ExecFloat.Binary.ofNatBits wTf : Binary64) = _ at t2
  push_cast at o2 h2 s2 t2
  unfold serM
  set x := val y with hxv
  have hx := abs_le.1 h
  norm_num at hx
  have le_big : ∀ {r : ℝ}, r ≤ 4 → r ≤ 2 ^ (1023 : ℤ) := fun hr =>
    hr.trans (le_trans (by norm_num) big)
  have B : ∀ a b : ℝ, |a| ≤ 1 / 2 ^ 10 → |b| ≤ 2 → |a * b| ≤ 1 / 2 ^ 9 := fun a b ha hb => by
    rw [abs_mul]; exact (mul_le_mul ha hb (abs_nonneg _) (by positivity)).trans (by norm_num)
  have ct : |val (ExecFloat.Binary.ofNatBits wTf : Binary64)| ≤ 2 := by
    rw [t2, abs_of_nonneg (by positivity)]; norm_num
  -- x/24
  have z1 := B x _ h ct
  obtain ⟨f1, v1⟩ := mulM_err m hy t1 (by rw [← hxv]; exact le_big (z1.trans (by norm_num)))
  rw [← hxv] at v1
  obtain ⟨d1, b1⟩ := step v1 z1 (by norm_num)
  change Fin64 (mul64M m y _) at f1
  change |val (mul64M m y _) - _| ≤ _ at d1
  change |val (mul64M m y _)| ≤ _ at b1
  -- 1/6 + x/24
  have z2 : |val (ExecFloat.Binary.ofNatBits wSix : Binary64) +
      val (mul64M m y (ExecFloat.Binary.ofNatBits wTf))| ≤ 1 := by
    refine (abs_add_le _ _).trans ?_
    rw [s2, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 6004799503160661 / 2 ^ 55)]
    refine (add_le_add le_rfl b1).trans (by norm_num)
  obtain ⟨f2, v2⟩ := addM_err m s1 f1 (le_big (z2.trans (by norm_num)))
  obtain ⟨d2, b2⟩ := step v2 z2 (by norm_num)
  change Fin64 (add64M m _ (mul64M m y _)) at f2
  change |val (add64M m _ (mul64M m y _)) - _| ≤ _ at d2
  change |val (add64M m _ (mul64M m y _))| ≤ _ at b2
  -- x (1/6 + x/24)
  have z3 := B x _ h (b2.trans (by norm_num : (2 : ℝ) * 1 ≤ 2))
  obtain ⟨f3, v3⟩ := mulM_err m hy f2 (by rw [← hxv]; exact le_big (z3.trans (by norm_num)))
  rw [← hxv] at v3
  obtain ⟨d3, b3⟩ := step v3 z3 (by norm_num)
  change Fin64 (mul64M m y _) at f3
  change |val (mul64M m y _) - _| ≤ _ at d3
  change |val (mul64M m y _)| ≤ _ at b3
  -- 1/2 + ...
  have z4 : |val (ExecFloat.Binary.ofNatBits 0x3fe0000000000000 : Binary64) +
      val (mul64M m y (add64M m (ExecFloat.Binary.ofNatBits wSix)
        (mul64M m y (ExecFloat.Binary.ofNatBits wTf))))| ≤ 1 := by
    refine (abs_add_le _ _).trans ?_
    rw [h2, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    refine (add_le_add le_rfl b3).trans (by norm_num)
  obtain ⟨f4, v4⟩ := addM_err m h1 f3 (le_big (z4.trans (by norm_num)))
  obtain ⟨d4, b4⟩ := step v4 z4 (by norm_num)
  change Fin64 (add64M m _ (mul64M m y _)) at f4
  change |val (add64M m _ (mul64M m y _)) - _| ≤ _ at d4
  change |val (add64M m _ (mul64M m y _))| ≤ _ at b4
  have z5 := B x _ h (b4.trans (by norm_num : (2 : ℝ) * 1 ≤ 2))
  obtain ⟨f5, v5⟩ := mulM_err m hy f4 (by rw [← hxv]; exact le_big (z5.trans (by norm_num)))
  rw [← hxv] at v5
  obtain ⟨d5, b5⟩ := step v5 z5 (by norm_num)
  change Fin64 (mul64M m y _) at f5
  change |val (mul64M m y _) - _| ≤ _ at d5
  change |val (mul64M m y _)| ≤ _ at b5
  have z6 : |val (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) +
      val (mul64M m y (add64M m (ExecFloat.Binary.ofNatBits 0x3fe0000000000000)
        (mul64M m y (add64M m (ExecFloat.Binary.ofNatBits wSix)
          (mul64M m y (ExecFloat.Binary.ofNatBits wTf))))))| ≤ 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [o2, abs_one]
    refine (add_le_add le_rfl b5).trans (by norm_num)
  obtain ⟨f6, v6⟩ := addM_err m o1 f5 (le_big (z6.trans (by norm_num)))
  obtain ⟨d6, -⟩ := step v6 z6 (by norm_num)
  change Fin64 (add64M m _ (mul64M m y _)) at f6
  change |val (add64M m _ (mul64M m y _)) - _| ≤ _ at d6
  refine ⟨f6, ?_⟩
  rw [t2] at d1
  rw [s2] at d2
  rw [h2] at d4
  rw [o2] at d6
  set c3 : ℝ := 6004799503160661 / 2 ^ 55 with hc3
  set c4 : ℝ := 6004799503160661 / 2 ^ 57 with hc4
  set a1 := val (mul64M m y (ExecFloat.Binary.ofNatBits wTf))
  set a2 := val (add64M m (ExecFloat.Binary.ofNatBits wSix)
    (mul64M m y (ExecFloat.Binary.ofNatBits wTf)))
  set a3 := val (mul64M m y (add64M m (ExecFloat.Binary.ofNatBits wSix)
    (mul64M m y (ExecFloat.Binary.ofNatBits wTf))))
  set a4 := val (add64M m (ExecFloat.Binary.ofNatBits 0x3fe0000000000000)
    (mul64M m y (add64M m (ExecFloat.Binary.ofNatBits wSix)
      (mul64M m y (ExecFloat.Binary.ofNatBits wTf)))))
  set a5 := val (mul64M m y (add64M m (ExecFloat.Binary.ofNatBits 0x3fe0000000000000)
    (mul64M m y (add64M m (ExecFloat.Binary.ofNatBits wSix)
      (mul64M m y (ExecFloat.Binary.ofNatBits wTf))))))
  set a6 := val (add64M m (ExecFloat.Binary.ofNatBits 0x3ff0000000000000)
    (mul64M m y (add64M m (ExecFloat.Binary.ofNatBits 0x3fe0000000000000)
      (mul64M m y (add64M m (ExecFloat.Binary.ofNatBits wSix)
        (mul64M m y (ExecFloat.Binary.ofNatBits wTf)))))))
  have xm : ∀ {a b e : ℝ}, |a - b| ≤ e → |x * a - x * b| ≤ 1 / 2 ^ 10 * e := fun hab => by
    rw [← mul_sub, abs_mul]; exact mul_le_mul h hab (abs_nonneg _) (by positivity)
  have e2 : |a2 - (c3 + x * c4)| ≤ 1 / 2 ^ 49 := by
    have := abs_sub_le a2 (c3 + a1) (c3 + x * c4)
    rw [add_sub_add_left_eq_sub] at this
    exact this.trans ((add_le_add d2 d1).trans (by norm_num))
  have e4 : |a4 - (1 / 2 + x * (c3 + x * c4))| ≤ 1 / 2 ^ 49 := by
    have h7 := abs_sub_le a4 (1 / 2 + a3) (1 / 2 + x * (c3 + x * c4))
    rw [add_sub_add_left_eq_sub] at h7
    have h8 := abs_sub_le a3 (x * a2) (x * (c3 + x * c4))
    exact h7.trans ((add_le_add d4 (h8.trans (add_le_add d3 (xm e2)))).trans (by norm_num))
  have e6 : |a6 - (1 + x * (1 / 2 + x * (c3 + x * c4)))| ≤ 1 / 2 ^ 48 := by
    have h7 := abs_sub_le a6 (1 + a5) (1 + x * (1 / 2 + x * (c3 + x * c4)))
    rw [add_sub_add_left_eq_sub] at h7
    have h8 := abs_sub_le a5 (x * a4) (x * (1 / 2 + x * (c3 + x * c4)))
    exact h7.trans ((add_le_add d6 (h8.trans (add_le_add d5 (xm e4)))).trans (by norm_num))
  have cc : |x * (1 / 2 + x * (c3 + x * c4)) - x * (1 / 2 + x * (1 / 6 + x * (1 / 24)))| ≤
      1 / 2 ^ 70 := by
    rw [show x * (1 / 2 + x * (c3 + x * c4)) - x * (1 / 2 + x * (1 / 6 + x * (1 / 24))) =
      x ^ 2 * (c3 - 1 / 6) + x ^ 3 * (c4 - 1 / 24) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_pow, abs_pow]
    have k3 : |c3 - 1 / 6| ≤ 1 / 2 ^ 55 := by rw [hc3, abs_le]; constructor <;> norm_num
    have k4 : |c4 - 1 / 24| ≤ 1 / 2 ^ 57 := by rw [hc4, abs_le]; constructor <;> norm_num
    have m1 := mul_le_mul (pow_le_pow_left₀ (abs_nonneg x) h 2) k3 (abs_nonneg _) (by positivity)
    have m2 := mul_le_mul (pow_le_pow_left₀ (abs_nonneg x) h 3) k4 (abs_nonneg _) (by positivity)
    refine (add_le_add m1 m2).trans (by norm_num)
  have n := exprel_ser h
  have lo : 1 / 2 ≤ exprel x := by
    have n1 := (abs_le.1 n).1
    have : |x * (1 / 2 + x * (1 / 6 + x * (1 / 24)))| ≤ 1 / 4 := by
      rw [abs_mul]
      have : |1 / 2 + x * (1 / 6 + x * (1 / 24))| ≤ 1 := by
        rw [abs_le]
        have q : |x * (1 / 6 + x * (1 / 24))| ≤ 1 / 4 := by
          rw [abs_mul]
          have : |1 / 6 + x * (1 / 24)| ≤ 1 := by
            rw [abs_le]; constructor <;> linarith only [hx.1, hx.2]
          exact (mul_le_mul h this (abs_nonneg _) (by positivity)).trans (by norm_num)
        have q' := abs_le.1 q
        constructor <;> linarith only [q'.1, q'.2]
      exact (mul_le_mul h this (abs_nonneg _) (by positivity)).trans (by norm_num)
    have := (abs_le.1 this).1
    linarith only [n1, this, show (1 : ℝ) / 2 ^ 40 ≤ 1 / 4 by norm_num]
  rw [abs_of_nonneg (le_trans (by norm_num) lo : 0 ≤ exprel x)]
  have g1 := abs_sub_le a6 (1 + x * (1 / 2 + x * (c3 + x * c4)))
    (1 + x * (1 / 2 + x * (1 / 6 + x * (1 / 24))))
  rw [add_sub_add_left_eq_sub] at g1
  have g2 := abs_sub_le a6 (1 + x * (1 / 2 + x * (1 / 6 + x * (1 / 24)))) (exprel x)
  rw [abs_sub_comm] at n
  linarith only [g1, g2, e6, cc, n, lo, show (1 : ℝ) / 2 ^ 48 + 1 / 2 ^ 70 + 1 / 2 ^ 40 ≤
    1 / 2 ^ 26 * (1 / 2) by norm_num]

/-- A quotient with a relative error of the numerator. -/
private theorem quot (m : Mode) {p y : Binary64} (hp : Fin64 p) (hy : Fin64 y) {N : ℝ}
    (hN : |val p - N| ≤ 1 / 2 ^ 32 * |N|) (_ : |N| ≤ 2 ^ 150) (hy1 : 1 / 2 ^ 10 ≤ |val y|)
    (hQl : 1 / 2 ^ 20 ≤ |N / val y|) (hQh : |N / val y| ≤ 2 ^ 150) :
    Fin64 (div64M m p y) ∧
      |val (div64M m p y) - N / val y| ≤ 1 / 2 ^ 30 * |N / val y| := by
  have y0 : val y ≠ 0 := by
    intro h; rw [h, abs_zero] at hy1; exact absurd hy1 (by norm_num)
  set Q := N / val y with hQ
  have q1 : |val p / val y - Q| ≤ 1 / 2 ^ 32 * |Q| := by
    rw [hQ, ← sub_div, abs_div, abs_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hN (abs_nonneg _)
  have q2 : |val p / val y| ≤ 2 * |Q| := by
    have h1 := abs_sub_abs_le_abs_sub (val p / val y) Q
    have h2 := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ^ 32 ≤ 1 by norm_num) (abs_nonneg Q)
    linarith only [h1, h2, q1]
  obtain ⟨f, v⟩ := divM_err m hp hy y0
    (q2.trans ((mul_le_mul_of_nonneg_left hQh (by norm_num)).trans (le_trans (by norm_num) big)))
  change Fin64 (div64M m p y) at f
  change |val (div64M m p y) - val p / val y| ≤ _ at v
  refine ⟨f, ?_⟩
  obtain ⟨d, -⟩ := step v q2 (le_trans (by norm_num : (1 : ℝ) / 2 ^ 20 ≤ 2 * (1 / 2 ^ 20))
    (mul_le_mul_of_nonneg_left hQl (by norm_num)))
  have g := abs_sub_le (val (div64M m p y)) (val p / val y) Q
  have Q0 := abs_nonneg Q
  linarith only [g, d, q1, Q0]

/-- `K(x) - 1` over `x`, `2^-10 ≤ |x| < 64`. -/
private theorem mid_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) {y : Binary64} (hy : Fin64 y)
    (hyv : val y = F32.val x) (h0 : 1 / 2 ^ 10 ≤ |F32.val x|) (h1 : -64 ≤ F32.val x)
    (h2 : F32.val x ≤ 64) :
    Fin64 (div64M m
        (sub64M m (efKerM m E x) (ExecFloat.Binary.ofNatBits 0x3ff0000000000000)) y) ∧
      |val (div64M m
        (sub64M m (efKerM m E x) (ExecFloat.Binary.ofNatBits 0x3ff0000000000000)) y) -
        exprel (F32.val x)| ≤ 1 / 2 ^ 26 * |exprel (F32.val x)| := by
  set X := F32.val x with hX
  have l0 := Mathri.Real.log2_pos
  have l1 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this ⊢; linarith only [this]
  obtain ⟨fK, eK⟩ := Exp.efKerM_spec m inst poly63 hx (by
      rw [← hX, lt_div_iff₀ l0]; linarith only [l1, h1]) (by
      rw [← hX, div_lt_iff₀ l0]; linarith only [l1, h2])
  rw [← hX] at eK
  obtain ⟨o1, o2⟩ := F64.of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  change Fin64 (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) at o1
  change val (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) = _ at o2
  push_cast at o2
  set K := val (efKerM m E x)
  have he := Real.exp_pos X
  have he64 : Real.exp X ≤ 2 ^ 100 := by
    refine (Real.exp_le_exp.2 h2).trans ?_
    have h3 : Real.exp 64 = Real.exp 1 ^ 64 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h3]
    have h4 := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 64
    exact h4.trans (by norm_num)
  have K1 : |K| ≤ 2 ^ 101 := by
    have h3 := abs_sub_abs_le_abs_sub K (Real.exp X)
    rw [abs_of_pos he] at h3
    have h4 := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ^ 45 ≤ 1 by norm_num) he.le
    linarith only [h3, h4, eK, he64, show (2 : ℝ) ^ 101 = 2 * 2 ^ 100 by norm_num]
  have z : |K - 1| ≤ 2 ^ 102 := by
    have h3 := abs_sub K 1
    rw [abs_one] at h3
    linarith only [h3, K1, show (2 : ℝ) ^ 101 + 1 ≤ 2 ^ 102 by norm_num]
  obtain ⟨fd, vd⟩ := subM_err m fK o1 (by
    rw [o2]; exact z.trans (le_trans (by norm_num) big))
  rw [o2, u2] at vd
  change Fin64 (sub64M m (efKerM m E x) _) at fd
  change |val (sub64M m (efKerM m E x) _) - (K - 1)| ≤ _ at vd
  set D := val (sub64M m (efKerM m E x) (ExecFloat.Binary.ofNatBits 0x3ff0000000000000))
  set N := Real.exp X - 1 with hN
  -- `|e^x - 1| ≥ 2^-12 (e^x + 1)` from `2^-10` on
  have low : 1 / 2 ^ 12 * (Real.exp X + 1) ≤ |N| := by
    rcases le_total 0 X with h | h
    · rw [abs_of_nonneg h] at h0
      have h3 := Real.add_one_le_exp X
      rw [abs_of_nonneg (by linarith only [h, h3, hN] : 0 ≤ N), hN]
      norm_num at h0 ⊢; linarith only [h3, h0]
    · rw [abs_of_nonpos h] at h0
      have h3 : Real.exp X ≤ 1024 / 1025 := by
        have h4 := Real.add_one_le_exp (1 / 2 ^ 10 : ℝ)
        have h5 : Real.exp X * Real.exp (1 / 2 ^ 10 : ℝ) ≤ 1 := by
          rw [← Real.exp_add, Real.exp_le_one_iff]; linarith only [h0]
        have h6 := mul_le_mul_of_nonneg_left h4 he.le
        norm_num at h5 h6 ⊢; linarith only [h5, h6]
      rw [abs_of_nonpos (by linarith only [h3, hN] : N ≤ 0), hN]
      norm_num; linarith only [h3]
  have N0 := abs_nonneg N
  have big1 : Real.exp X + 1 ≤ 2 ^ 12 * |N| := by
    have := mul_le_mul_of_nonneg_left low (show (0 : ℝ) ≤ 2 ^ 12 by positivity)
    rwa [← mul_assoc, show (2 : ℝ) ^ 12 * (1 / 2 ^ 12) = 1 by norm_num, one_mul] at this
  have dN : |D - N| ≤ 1 / 2 ^ 32 * |N| := by
    have g := abs_sub_le D (K - 1) N
    have e1 : K - 1 - N = K - Real.exp X := by rw [hN]; ring
    rw [e1] at g
    have h3 : |K - 1| ≤ 2 * (Real.exp X + 1) := by
      have h4 := abs_sub_le K (Real.exp X) 1
      have h5 := abs_sub (Real.exp X) 1
      rw [abs_of_pos he, abs_one] at h5
      have h6 := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ^ 45 ≤ 1 by norm_num) he.le
      linarith only [h4, h5, h6, eK]
    have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
    have hη := eta_le
    have h5 : (1 : ℝ) / 2 ^ 500 ≤ 1 / 2 ^ 52 := by norm_num
    norm_num at g vd h4 h5 big1 eK hη ⊢
    linarith only [g, vd, h4, h5, big1, eK, hη, he]
  have Nh : |N| ≤ 2 ^ 101 := by
    have h3 := abs_sub (Real.exp X) 1
    rw [abs_of_pos he, abs_one, ← hN] at h3
    linarith only [h3, he64, show (2 : ℝ) ^ 100 + 1 ≤ 2 ^ 101 by norm_num]
  have hX0 : X ≠ 0 := by
    intro h; rw [h, abs_zero] at h0; exact absurd h0 (by norm_num)
  have hE : exprel X = N / val y := by
    unfold exprel; rw [ite_eq_right hX0, hyv]
  have aX : |X| ≤ 64 := abs_le.2 ⟨h1, h2⟩
  have Ql : 1 / 2 ^ 20 ≤ |N / val y| := by
    rw [abs_div, le_div_iff₀ (by rw [hyv]; exact lt_of_lt_of_le (by positivity) h0), hyv]
    refine le_trans ?_ low
    have := mul_le_mul_of_nonneg_left aX (show (0 : ℝ) ≤ 1 / 2 ^ 20 by positivity)
    norm_num at this ⊢; linarith only [this, he]
  have Qh : |N / val y| ≤ 2 ^ 150 := by
    rw [abs_div, div_le_iff₀ (by rw [hyv]; exact lt_of_lt_of_le (by positivity) h0), hyv]
    have := mul_le_mul_of_nonneg_left h0 (show (0 : ℝ) ≤ 2 ^ 150 by positivity)
    exact le_trans (Nh.trans (by norm_num)) this
  obtain ⟨f, v⟩ := quot m fd hy dN (Nh.trans (by norm_num)) (by rw [hyv]; exact h0) Ql Qh
  refine ⟨f, ?_⟩
  rw [hE]
  exact v.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))

/-- `K(x/2)^2 / x` from `64` on. -/
private theorem high_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) {y : Binary64}
    (hy : Fin64 y) (hyv : val y = F32.val x) (h1 : 64 ≤ F32.val x) (h2 : F32.val x ≤ 94) :
    Fin64 (div64M m (mul64M m (efKerM m E (halfM m x)) (efKerM m E (halfM m x))) y) ∧
      |val (div64M m (mul64M m (efKerM m E (halfM m x)) (efKerM m E (halfM m x))) y) -
        exprel (F32.val x)| ≤ 1 / 2 ^ 26 * |exprel (F32.val x)| := by
  set X := F32.val x with hX
  have l0 := Mathri.Real.log2_pos
  have l1 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this ⊢; linarith only [this]
  obtain ⟨fh, vh⟩ := half_exact m hx (by
    rw [← hX, abs_of_nonneg (by linarith only [h1])]; linarith only [h1])
  rw [← hX] at vh
  obtain ⟨fK, eK⟩ := Exp.efKerM_spec m inst poly63 fh (by
      rw [vh, lt_div_iff₀ l0]; linarith only [l1, h1]) (by
      rw [vh, div_lt_iff₀ l0]; linarith only [l1, h2])
  rw [vh] at eK
  set K := val (efKerM m E (halfM m x))
  set H := Real.exp (X / 2) with hH
  have he := Real.exp_pos (X / 2)
  rw [← hH] at he
  have hE : H * H = Real.exp X := by rw [hH, ← Real.exp_add, add_halves]
  have H47 : H ≤ 2 ^ 70 := by
    refine (Real.exp_le_exp.2 (show X / 2 ≤ 47 by linarith only [h2])).trans ?_
    have h3 : Real.exp 47 = Real.exp 1 ^ 47 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h3]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 47).trans (by norm_num)
  have H32 : 2 ^ 32 ≤ H := by
    refine le_trans ?_ (Real.exp_le_exp.2 (show (32 : ℝ) ≤ X / 2 by linarith only [h1]))
    have h3 : Real.exp 32 = Real.exp 1 ^ 32 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h3]
    exact le_trans (by norm_num)
      (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 32)
  have k2 : |K * K - H * H| ≤ 1 / 2 ^ 43 * (H * H) := by
    obtain ⟨a, b⟩ := abs_le.1 eK
    have K1 : |K| ≤ 2 * H := by
      rw [abs_le]
      have h4 := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ^ 45 ≤ 1 by norm_num) he.le
      constructor <;> linarith only [a, b, h4, he]
    have s : |K + H| ≤ 3 * H := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_pos he]; linarith only [K1]
    rw [show K * K - H * H = (K - H) * (K + H) by ring, abs_mul]
    refine (mul_le_mul eK s (abs_nonneg _) (by positivity)).trans ?_
    have := mul_nonneg he.le he.le
    norm_num; linarith only [this]
  have HH0 : 0 < H * H := mul_pos he he
  have HHh : H * H ≤ 2 ^ 140 := by
    exact (mul_le_mul H47 H47 he.le (by positivity)).trans (by norm_num)
  have HHl : 2 ^ 64 ≤ H * H := by
    exact le_trans (by norm_num) (mul_le_mul H32 H32 (by positivity) he.le)
  have KK : |K * K| ≤ 2 * (H * H) := by
    have h3 := abs_sub_abs_le_abs_sub (K * K) (H * H)
    rw [abs_of_pos HH0] at h3
    have h4 := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ^ 43 ≤ 1 by norm_num) HH0.le
    linarith only [h3, h4, k2]
  obtain ⟨fp, vp⟩ := mulM_err m fK fK (KK.trans
    ((mul_le_mul_of_nonneg_left HHh (by norm_num)).trans (le_trans (by norm_num) big)))
  change Fin64 (mul64M m (efKerM m E (halfM m x)) _) at fp
  change |val (mul64M m (efKerM m E (halfM m x)) (efKerM m E (halfM m x))) - K * K| ≤ _ at vp
  set p := val (mul64M m (efKerM m E (halfM m x)) (efKerM m E (halfM m x)))
  obtain ⟨dp, -⟩ := step vp KK (le_trans (by norm_num : (1 : ℝ) / 2 ^ 20 ≤ 2 * 2 ^ 64)
    (mul_le_mul_of_nonneg_left HHl (by norm_num)))
  set N := Real.exp X - 1 with hN
  have NH : N = H * H - 1 := by rw [hN, hE]
  have N0 : 0 < N := by rw [NH]; linarith only [HHl, show (1 : ℝ) < 2 ^ 64 by norm_num]
  have Nlo : H * H ≤ 2 * N := by
    rw [NH]; linarith only [HHl, show (2 : ℝ) ≤ 2 ^ 64 by norm_num]
  have dN : |p - N| ≤ 1 / 2 ^ 32 * |N| := by
    rw [abs_of_pos N0]
    have g := abs_sub_le p (K * K) N
    have g2 := abs_sub_le (K * K) (H * H) N
    have e1 : H * H - N = 1 := by rw [NH]; ring
    rw [e1, abs_one] at g2
    have one : 1 ≤ 1 / 2 ^ 40 * (H * H) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left HHl (by positivity))
      norm_num
    norm_num at dp k2 one ⊢
    linarith only [g, g2, dp, k2, one, Nlo, HH0]
  have hX0 : 0 < X := lt_of_lt_of_le (by norm_num) h1
  have hEx : exprel X = N / val y := by
    unfold exprel; rw [ite_eq_right hX0.ne', hyv]
  have Nh : |N| ≤ 2 ^ 140 := by
    rw [abs_of_pos N0, NH]; linarith only [HHh]
  have yp : 0 < val y := by rw [hyv]; exact hX0
  have Ql : 1 / 2 ^ 20 ≤ |N / val y| := by
    rw [abs_div, abs_of_pos N0, abs_of_pos yp, le_div_iff₀ yp, hyv]
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 1 / 2 ^ 20 by positivity)
    have h4 : (1 : ℝ) / 2 ^ 20 * 94 ≤ 2 ^ 63 := by norm_num
    have h5 : (2 : ℝ) ^ 64 = 2 * 2 ^ 63 := by norm_num
    linarith only [h3, h4, h5, HHl, Nlo]
  have Qh : |N / val y| ≤ 2 ^ 150 := by
    rw [abs_div, abs_of_pos yp, div_le_iff₀ yp, hyv]
    have := mul_le_mul_of_nonneg_left (le_trans (by norm_num : (1 : ℝ) ≤ 64) h1)
      (show (0 : ℝ) ≤ 2 ^ 150 by positivity)
    rw [mul_one] at this
    exact le_trans (Nh.trans (by norm_num)) this
  obtain ⟨f, v⟩ := quot m fp hy dN (Nh.trans (by norm_num))
    (by rw [abs_of_pos yp, hyv]; exact le_trans (by norm_num) h1) Ql Qh
  refine ⟨f, ?_⟩
  rw [hEx]
  exact v.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))

/-- `-1/x` below `-64`. -/
private theorem low_spec (m : Mode) {y : Binary64} (hy : Fin64 y) (h1 : val y ≤ -64)
    (h2 : |val y| ≤ 2 ^ 128) :
    Fin64 (div64M m (ExecFloat.Binary.ofNatBits 0xbff0000000000000) y) ∧
      |val (div64M m (ExecFloat.Binary.ofNatBits 0xbff0000000000000) y) - exprel (val y)| ≤
        1 / 2 ^ 26 * |exprel (val y)| := by
  obtain ⟨n1, n2⟩ := F64.of_decodes (w := 0xbff0000000000000) (q := -1) (by decide +kernel)
  change Fin64 (ExecFloat.Binary.ofNatBits 0xbff0000000000000) at n1
  change val (ExecFloat.Binary.ofNatBits 0xbff0000000000000 : Binary64) = _ at n2
  push_cast at n2
  set X := val y with hX
  have X0 : X < 0 := lt_of_le_of_lt h1 (by norm_num)
  have aX : |X| = -X := abs_of_neg X0
  have he := Real.exp_pos X
  have small : Real.exp X ≤ 1 / 2 ^ 40 := by
    refine (Real.exp_le_exp.2 h1).trans ?_
    rw [Real.exp_neg, inv_eq_one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h3 : Real.exp 64 = Real.exp 1 ^ 64 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h3]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 64)
  set N := Real.exp X - 1 with hN
  have dN : |(-1 : ℝ) - N| ≤ 1 / 2 ^ 32 * |N| := by
    rw [show (-1 : ℝ) - N = -Real.exp X by rw [hN]; ring, abs_neg, abs_of_pos he,
      abs_of_neg (by linarith only [small, hN, show (1 : ℝ) / 2 ^ 40 < 1 by norm_num] : N < 0), hN]
    have h3 : (1 : ℝ) / 2 ^ 40 ≤ 1 / 2 ^ 32 * (1 / 2) := by norm_num
    have h4 : Real.exp X ≤ 1 / 2 := small.trans (by norm_num)
    linarith only [small, h3, h4]
  have hEx : exprel X = N / X := by
    unfold exprel; rw [ite_eq_right X0.ne]
  have Nb : 1 / 2 ≤ |N| ∧ |N| ≤ 1 := by
    have h4 : Real.exp X ≤ 1 / 2 := small.trans (by norm_num)
    rw [abs_of_neg (by linarith only [h4, hN] : N < 0), hN]
    constructor <;> linarith only [h4, he]
  have Ql : 1 / 2 ^ 129 ≤ |N / X| := by
    rw [abs_div, le_div_iff₀ (abs_pos.2 X0.ne)]
    have := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 1 / 2 ^ 129 by positivity)
    exact le_trans (this.trans (by norm_num)) Nb.1
  have Qh : |N / X| ≤ 1 := by
    rw [abs_div, div_le_one (abs_pos.2 X0.ne), aX]
    linarith only [Nb.2, h1]
  set Q := N / X
  have q1 : |val (ExecFloat.Binary.ofNatBits 0xbff0000000000000 : Binary64) / X - Q| ≤
      1 / 2 ^ 32 * |Q| := by
    rw [n2, show Q = N / X from rfl, ← sub_div, abs_div, abs_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right dN (abs_nonneg _)
  have q2 : |val (ExecFloat.Binary.ofNatBits 0xbff0000000000000 : Binary64) / X| ≤ 2 * |Q| := by
    have h3 := abs_sub_abs_le_abs_sub
      (val (ExecFloat.Binary.ofNatBits 0xbff0000000000000 : Binary64) / X) Q
    have h4 := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ^ 32 ≤ 1 by norm_num) (abs_nonneg Q)
    linarith only [h3, h4, q1]
  obtain ⟨f, v⟩ := divM_err m n1 hy (by rw [← hX]; exact X0.ne) (by
    rw [← hX]
    exact q2.trans ((mul_le_mul_of_nonneg_left Qh (by norm_num)).trans
      (le_trans (by norm_num) big)))
  rw [← hX, u2] at v
  change Fin64 (div64M m _ y) at f
  change |val (div64M m _ y) - _| ≤ _ at v
  refine ⟨f, ?_⟩
  rw [hEx]
  have hη : 2 * η ≤ 1 / 2 ^ 40 * |Q| := by
    refine eta_le.trans (le_trans ?_ (mul_le_mul_of_nonneg_left Ql (by positivity)))
    norm_num
  have g := abs_sub_le (val (div64M m (ExecFloat.Binary.ofNatBits 0xbff0000000000000) y))
    (val (ExecFloat.Binary.ofNatBits 0xbff0000000000000 : Binary64) / X) Q
  have h3 := mul_le_mul_of_nonneg_left q2 (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
  have Q0 := abs_nonneg Q
  change |val (div64M m (ExecFloat.Binary.ofNatBits 0xbff0000000000000) y) - Q| ≤ 1 / 2 ^ 26 * |Q|
  linarith only [g, v, h3, hη, q1, Q0]

/-- **`exprelf` within an ulp** in every mode. -/
theorem anyFn_spec (m : Mode) : Spec32 ExDom exprel ExEnds (anyFn.runM m) 0 := by
  rw [show anyFn.runM m = anyF m from funext (anyFn_runM m)]
  have hbody : ∀ x : Binary32, F32.Fin32 x → anyF m x =
      if F32.val x ≤ ovfX then
        if F32.val x < -64 then
          F32.rndWF (div64M m (ExecFloat.Binary.ofNatBits 0xbff0000000000000) (extM m x))
        else if (if decide (-(1 / 2 ^ 10) < F32.val x) then decide (F32.val x < 1 / 2 ^ 10)
            else false) then F32.rndWF (serM m (extM m x))
        else if F32.val x < 64 then
          F32.rndWF (div64M m
            (sub64M m (efKerM m E x) (ExecFloat.Binary.ofNatBits 0x3ff0000000000000)) (extM m x))
        else F32.rndWF (div64M m (mul64M m (efKerM m E (halfM m x)) (efKerM m E (halfM m x)))
          (extM m x))
      else cF32 0x7f800000#32 := by
    intro x hx
    obtain ⟨yf, yv⟩ := extM_spec m hx
    have c0 := lt_w yf dOvf
    have c1 := lt_w yf dM64
    have c2 := w_lt yf (w := wM10) (q := -(1 / 2 ^ 10)) (by decide +kernel)
    have c3 := lt_w yf (w := w10) (q := 1 / 2 ^ 10) (by decide +kernel)
    have c4 := lt_w yf (w := w64) (q := 64) (by decide +kernel)
    push_cast at c0 c1 c2 c3 c4
    rw [yv, dom_iff hx] at c0
    rw [anyF, shG_fin hx]
    unfold bodyM
    change (if decide (extM m x < f64w wOvf) then
      (if decide (extM m x < f64w wM64) then _
        else if (if decide (f64w wM10 < extM m x) then decide (extM m x < f64w w10) else false)
          then _ else if decide (extM m x < f64w w64) then _ else _) else _) = _
    simp only [c0, c1, c2, c3, c4, yv, decide_eq_true_eq]
  refine ⟨fun x hx hd => ?_, fun x hx => shG_nan hx, fun x hx h => ?_, ?_, ?_⟩
  · have hd' : F32.val x ≤ ovfX := hd
    rw [hbody x hx, ite_eq_left hd', zpow_zero, one_mul]
    obtain ⟨yf, yv⟩ := extM_spec m hx
    have h94 : F32.val x ≤ 94 := hd'.trans (by unfold ovfX; norm_num)
    -- the rounding of a result within `2^-26`
    have fin : ∀ v : Binary64, Fin64 v →
        |val v - exprel (F32.val x)| ≤ 1 / 2 ^ 26 * |exprel (F32.val x)| →
        F32.Fin32 (F32.rndWF v) ∧ |F32.val (F32.rndWF v) - exprel (F32.val x)| ≤
          F32.ulp (exprel (F32.val x)) := by
      intro v vf ve
      refine rndW_faithful_max vf ?_
        (ve.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)))
      have h1 := exprel_top hd'
      have h2 := abs_sub_abs_le_abs_sub (val v) (exprel (F32.val x))
      have h3 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 / 2 ^ 26 by positivity)
      norm_num at h1 h2 h3 ve ⊢; linarith only [h1, h2, h3, ve]
    simp only [Bool.ite_false_right, Bool.and_eq_true, decide_eq_true_eq]
    split_ifs with hl hs hm
    · have h128 : |val (extM m x)| ≤ 2 ^ 128 := by
        rw [yv]; exact (F32.abs_val_lt x hx).le.trans (by norm_num)
      obtain ⟨f, e⟩ := low_spec m yf (by rw [yv]; exact hl.le) h128
      rw [yv] at e
      exact fin _ f e
    · have hs' : |F32.val x| ≤ 1 / 2 ^ 10 := by rw [abs_le]; exact ⟨hs.1.le, hs.2.le⟩
      obtain ⟨f, e⟩ := ser_spec m yf (by rw [yv]; exact hs')
      rw [yv] at e
      exact fin _ f e
    all_goals
      have h0 : 1 / 2 ^ 10 ≤ |F32.val x| := by
        by_contra hc
        rw [not_le, abs_lt] at hc
        exact hs hc
    · obtain ⟨f, e⟩ := mid_spec m hx yf yv h0 (not_lt.1 hl) hm.le
      exact fin _ f e
    · obtain ⟨f, e⟩ := high_spec m hx yf yv (not_lt.1 hm) h94
      exact fin _ f e
  · rw [hbody x hx, ite_eq_right (not_le.2 h)]; rfl
  · rw [anyF, shG_inf]; rfl
  · rw [anyF, shG_ninf]; rfl

/-! ## The registrations -/

def certified : Certified32 ExDom exprel ExEnds where
  fn := anyFn
  p := 0
  theorem_ := "Mathri.Special.Exprel.F32.P0.AnyEx.certified"
  sound := (funext anyFn.runM_nearest : anyFn.runM .nearest = anyFn.run) ▸ anyFn_spec .nearest

open Mathri.Registry

def alt : AnyMode32 where
  F := exprelf
  onRun f a := match a with
    | .cr => False
    | .p n => Spec32 ExDom exprel ExEnds f n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofExprelf certified
  anyMode := anyFn_spec
  theorem_ := "Mathri.Special.Exprel.F32.P0.AnyEx.anyFn_spec"

theorem exprelf_alt_any (p : Certified32 ExDom exprel ExEnds) (hp : (0 : ℤ) = p.p) (m : Mode) :
    Spec32 ExDom exprel ExEnds (p.fn.runAlt anyFn m) p.p := by
  by_cases h : m = .nearest
  · rw [h, Fn1.runAlt_nearest]; exact p.sound
  · rw [Fn1.runAlt_ne _ _ h, ← hp]; exact anyFn_spec m

/-- The program of the FMA-free ladder. -/
def altP0 : AltMode32 where
  F := exprelf
  onRun := alt.onRun
  promise_iff := alt.promise_iff
  impl := ofExprelf Exprel.F32.P0.Inst.exprelf_p0
  alt := alt
  anyMode := exprelf_alt_any Exprel.F32.P0.Inst.exprelf_p0 rfl
  theorem_ := "Mathri.Special.Exprel.F32.P0.AnyEx.exprelf_alt_any"

end Mathri.Special.Exprel.F32.P0.AnyEx
