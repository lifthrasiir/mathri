/-
`mathri_cosm1f_p0_any` (`anyFn`): `cosm1f` within an ulp in every rounding mode, with FMA and without, and with
no axiom, which `mathri_cosm1f_p0` runs outside round-to-nearest, on binary64 rounded to nearest on
its words: `+0` below `|x| < 2^-75`, `-x^2/2` below `2^-11`, else `-2 sin(x/2)^2`
(`Mathri.Special.F32.SinAny`, `x/2` exact in binary32).
-/
module

public import Mathri.Special.Cosm1.Promise
public import Mathri.Special.Cosm1.F32.P0.Gen
public import Mathri.Special.Cosm1.F32.P0.NoFma
public import Mathri.Special.F32.SinAny
public import Mathri.Special.F32.AnyRnd
import Mathri.Special.Cosm1.Real
import Mathri.F64.Mode
import Mathri.F64.Snap
import Mathri.Sin.F32.NoFma
import Mathri.Sin.F32.CR.Tiny
import Mathri.F32.Class
import Mathri.F32.Decode

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Cosm1.F32.P0.Any

open Mathri.Special.F32 (halfM half_exact)
open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.F32 (SinAny rndW_faithful snapIR snapIR_evalM)
open Mathri.Sin (abs_sin_ge_of_dist)

/-! ## The program, over a sine of every mode -/

variable (S : SinAny)

/-- The program, `[x]`. -/
def anyIR : Exp [.f32] .f32 :=
  .let_ "ax" (.and (.bits (v# 0)) (.word 0x7fffffff#32))
  (.ite (.ult (v# 0) (.word 0x7f800000#32))
    (.note (.rem "|x| < 2^-75 gives +0, |x| < 2^-11 the series -x^2/2.") <|
    .ite (.ult (v# 0) (.word 0x1a000000#32)) (.ofBits (.word 0#32))
    (.ite (.ult (v# 0) (.word 0x3a000000#32))
      (.let_ "xd" (.ext (v# 1))
        (F32.rndWIR (.mul64 (.mul64 (.f64 0xbfe0000000000000) (v# 0)) (v# 0))))
      (.note (.rem "cos(x) - 1 = -2 sin(x/2)^2.") <|
      .let_ "s" (S.call (.mul (v# 1) (.f32 0x3f000000)))
        (snapIR (.mul64 (.mul64 (.f64 0xc000000000000000) (v# 0)) (v# 0))))))
    (.ofBits (.word 0x7fc00000#32)))

def anyFn : Fn1 := ⟨"mathri_cosm1f_p0_any", anyIR S⟩

/-- The program in the mode `m`. -/
noncomputable def anyF (m : Mode) (x : Binary32) : Binary32 :=
  if (F32.wordOf x &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    if (F32.wordOf x &&& 0x7fffffff#32).toNat < (0x1a000000#32).toNat then
      ExecFloat.Binary.ofNatBits (0#32).toNat
    else if (F32.wordOf x &&& 0x7fffffff#32).toNat < (0x3a000000#32).toNat then
      F32.rndWF (mul64M m (mul64M m (ExecFloat.Binary.ofNatBits 0xbfe0000000000000) (extM m x))
        (extM m x))
    else rndM m (Prim.snapdS (mul64M m (mul64M m (ExecFloat.Binary.ofNatBits 0xc000000000000000)
      (S.K m (halfM m x))) (S.K m (halfM m x))))
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

theorem anyFn_runM (m : Mode) (x : Binary32) : (anyFn S).runM m x = anyF S m x := by
  unfold anyFn Fn1.runM anyIR anyF F32.wordOf
  simp only [Exp.evalM, Env.get, S.evalM, snapIR_evalM, F32.rndWIR_evalM, decide_eq_true_eq]
  rfl

/-! ## The promise -/

/-- Twice the kernel's error and the two roundings. -/
private theorem prod_bound {a b c t : ℝ} (ha : |a - (-2 * t)| ≤ (1 / 2 ^ 27 + 1 / 2 ^ 39) * |t|)
    (hb : |b - t| ≤ 1 / 2 ^ 28 * |t|) (hc : |c - a * b| ≤ 1 / 2 ^ 52 * |a * b| + 1 / 2 ^ 500)
    (ht : 1 / 2 ^ 160 ≤ |t * t|) : |c - (-2 * t * t)| ≤ 1 / 2 ^ 26 * |(-2 * t * t)| := by
  have e : |(-2 * t * t)| = 2 * (|t| * |t|) := by
    rw [abs_mul, abs_mul, abs_neg, abs_two]; ring
  have t0 := abs_nonneg t
  have hb' : |b| ≤ (1 + 1 / 2 ^ 28) * |t| := by
    have := abs_sub_abs_le_abs_sub b t
    linarith only [this, hb]
  have h1 : |a * b - (-2 * t * t)| ≤ ((1 / 2 ^ 27 + 1 / 2 ^ 39) * |t|) *
      ((1 + 1 / 2 ^ 28) * |t|) + (2 * |t|) * (1 / 2 ^ 28 * |t|) := by
    rw [show a * b - (-2 * t * t) = (a - (-2 * t)) * b + (-2 * t) * (b - t) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul ha hb' (abs_nonneg _) (by positivity)
    · rw [abs_mul, abs_mul, abs_neg, abs_two]; exact mul_le_mul_of_nonneg_left hb (by positivity)
  have h2 := abs_sub_abs_le_abs_sub (a * b) (-2 * t * t)
  have h3 := abs_sub_le c (a * b) (-2 * t * t)
  rw [abs_mul t t] at ht
  rw [e] at h2 ⊢
  have p0 : 0 ≤ |t| * |t| := mul_nonneg t0 t0
  have e1 : ((1 / 2 ^ 27 + 1 / 2 ^ 39) * |t|) * ((1 + 1 / 2 ^ 28) * |t|) +
      (2 * |t|) * (1 / 2 ^ 28 * |t|) =
      ((1 / 2 ^ 27 + 1 / 2 ^ 39) * (1 + 1 / 2 ^ 28) + 2 / 2 ^ 28) * (|t| * |t|) := by ring
  rw [e1] at h1
  have hη : (1 : ℝ) / 2 ^ 500 ≤ 1 / 2 ^ 300 * (|t| * |t|) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by positivity))
    norm_num
  generalize |t| * |t| = p at *
  linarith only [h1, h2, h3, hc, hη, p0]

private theorem eta_le : 2 * η ≤ 1 / 2 ^ 500 := by
  unfold η
  have : (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ (-501 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  rw [show (1 : ℝ) / 2 ^ 500 = 2 * 2 ^ (-501 : ℤ) by norm_num]
  linarith only [this]

private theorem u2 : 2 * u = 1 / 2 ^ 52 := by unfold u; norm_num

private theorem big {z : ℝ} (h : |z| ≤ 2 ^ 10) : |z| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (le_trans (by norm_num : (2 : ℝ) ^ 10 ≤ 2 ^ (10 : ℤ))
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))

/-- The kernel from `2^-11` on. -/
private theorem big_core (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hlo : 1 / 2048 ≤ |F32.val x|) :
    F32.Fin32 (rndM m (Prim.snapdS (mul64M m (mul64M m (ExecFloat.Binary.ofNatBits 0xc000000000000000)
        (S.K m (halfM m x))) (S.K m (halfM m x))))) ∧
      |F32.val (rndM m (Prim.snapdS (mul64M m (mul64M m (ExecFloat.Binary.ofNatBits 0xc000000000000000)
        (S.K m (halfM m x))) (S.K m (halfM m x))))) - cosm1R (F32.val x)| ≤
        F32.ulp (cosm1R (F32.val x)) := by
  obtain ⟨fh, vh⟩ := half_exact m hx hlo
  have hlo' : 1 / 4096 ≤ |F32.val (halfM m x)| := by
    rw [vh, abs_div, abs_two]; linarith only [hlo]
  obtain ⟨fk, hk⟩ := S.spec m fh hlo'
  have hs : 1 / 2 ^ 31 ≤ |Real.sin (F32.val (halfM m x))| := by
    have h := abs_sin_ge_of_dist (x := F32.val (halfM m x)) (δ := 1 / 2 ^ 29)
      (le_trans (by norm_num) hlo') (Mathri.NoFma.hdist32 _ fh)
    have : (1 : ℝ) / 2 ^ 31 ≤ 2 / Real.pi * (1 / 2 ^ 29) := by
      rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
      have := Real.pi_lt_d2
      norm_num at this ⊢; linarith only [this]
    linarith only [this, h]
  rw [cosm1_half, ← vh]
  have hs1 := Real.abs_sin_le_one (F32.val (halfM m x))
  set t := Real.sin (F32.val (halfM m x))
  set s := S.K m (halfM m x)
  obtain ⟨f2, e2⟩ := of_decodes (w := 0xc000000000000000) (q := -2) (by decide +kernel)
  push_cast at e2
  have hSb : |val s| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val s) t
    have h0 := abs_nonneg t
    linarith only [this, hk, hs1, h0]
  have h2S : |(-2 : ℝ) * val s| ≤ 4 := by rw [abs_mul, abs_neg, abs_two]; linarith only [hSb]
  obtain ⟨fa, ha⟩ := mulM_err m f2 fk (by rw [e2]; exact big (h2S.trans (by norm_num)))
  rw [e2, u2] at ha
  set A := mul64M m (ExecFloat.Binary.ofNatBits 0xc000000000000000) s
  have hη := eta_le
  have ht2 : 1 / 2 ^ 62 ≤ |t| * |t| := by
    refine le_trans ?_ (mul_le_mul hs hs (by positivity) (abs_nonneg _))
    norm_num
  have ht3 : 1 / 2 ^ 31 ≤ |t| := hs
  have haa : |val A - -2 * t| ≤ (1 / 2 ^ 27 + 1 / 2 ^ 39) * |t| := by
    have h1 : |(-2 : ℝ) * val s - -2 * t| = 2 * |val s - t| := by
      rw [← mul_sub, abs_mul, abs_neg, abs_two]
    have h3 := abs_sub_le (val A) (-2 * val s) (-2 * t)
    have h4 : |(-2 : ℝ) * val s| = 2 * |val s| := by rw [abs_mul, abs_neg, abs_two]
    have h5 := abs_sub_abs_le_abs_sub (val s) t
    have h6 : 2 * η ≤ 1 / 2 ^ 40 * |t| := by
      refine hη.trans (le_trans ?_ (mul_le_mul_of_nonneg_left ht3 (by positivity)))
      norm_num
    have h0 := abs_nonneg t
    have h7 : |val s| ≤ 2 * |t| := by linarith only [h5, hk, h0]
    have h8 : (1 : ℝ) / 2 ^ 52 * |(-2 * val s)| ≤ 1 / 2 ^ 52 * (4 * |t|) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [h4]; linarith only [h7]
    linarith only [ha, h1, h3, h8, h6, hk, h0]
  have hAb : |val A| ≤ 8 := by
    have h1 := abs_sub_abs_le_abs_sub (val A) (-2 * t)
    have h4 : |(-2 : ℝ) * t| = 2 * |t| := by rw [abs_mul, abs_neg, abs_two]
    have h0 := abs_nonneg t
    linarith only [h1, h4, haa, hs1, h0]
  have hAS : |val A * val s| ≤ 16 := by
    rw [abs_mul]; exact (mul_le_mul hAb hSb (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨fc, hc⟩ := mulM_err m fa fk (big (hAS.trans (by norm_num)))
  rw [u2] at hc
  have hv : |(-2 * t * t)| ≤ 2 := by
    rw [show -2 * t * t = -2 * (t * t) by ring, abs_mul, abs_mul, abs_neg, abs_two]
    have := mul_le_mul hs1 hs1 (abs_nonneg _) (by norm_num)
    linarith only [this]
  refine snap_faithful m fc ?_ (hv.trans (by norm_num)) ?_
  · rw [show -2 * t * t = -2 * (t * t) by ring, abs_mul, abs_mul, abs_neg, abs_two]
    have : (1 : ℝ) / 2 ^ 90 ≤ 2 * (1 / 2 ^ 62) := by norm_num
    linarith only [this, ht2]
  refine prod_bound haa hk (hc.trans (add_le_add le_rfl hη)) ?_
  rw [abs_mul]; exact le_trans (by norm_num) ht2

/-- The series below `2^-11`. -/
private theorem series_core (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hlo : 1 / 2 ^ 75 ≤ |F32.val x|) (hhi : |F32.val x| ≤ 1 / 2048) :
    F32.Fin32 (F32.rndWF (mul64M m (mul64M m (ExecFloat.Binary.ofNatBits 0xbfe0000000000000)
        (extM m x)) (extM m x))) ∧
      |F32.val (F32.rndWF (mul64M m (mul64M m (ExecFloat.Binary.ofNatBits 0xbfe0000000000000)
        (extM m x)) (extM m x))) - cosm1R (F32.val x)| ≤ F32.ulp (cosm1R (F32.val x)) := by
  obtain ⟨fX, eX⟩ := extM_spec m hx
  obtain ⟨fh, eh⟩ := of_decodes (w := 0xbfe0000000000000) (q := -(1 / 2)) (by decide +kernel)
  push_cast at eh
  set v := F32.val x with hv
  have v0 := abs_nonneg v
  have hH : |(-(1 / 2 : ℝ)) * v| ≤ 1 := by
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith only [hhi, v0]
  obtain ⟨fa, ha⟩ := mulM_err m fh fX (by rw [eh, eX]; exact big (hH.trans (by norm_num)))
  rw [eh, eX, u2] at ha
  set A := mul64M m (ExecFloat.Binary.ofNatBits 0xbfe0000000000000) (extM m x)
  have hη := eta_le
  have hηv : 2 * η ≤ 1 / 2 ^ 200 * |v| := by
    refine hη.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hlo (by positivity)))
    norm_num
  have hHa : |(-(1 / 2 : ℝ)) * v| = |v| / 2 := by
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
  rw [hHa] at ha
  have hAe : |val A - -(1 / 2) * v| ≤ 1 / 2 ^ 52 * |v| := by linarith only [ha, hηv, v0]
  have hAb : |val A| ≤ |v| := by
    have h1 := abs_sub_abs_le_abs_sub (val A) (-(1 / 2) * v)
    linarith only [h1, hHa, hAe, v0]
  have hAv : |val A * val (extM m x)| ≤ |v| * |v| := by
    rw [abs_mul, eX]; exact mul_le_mul_of_nonneg_right hAb v0
  have hvv : |v| * |v| ≤ (1 / 2048) * (1 / 2048) := mul_le_mul hhi hhi v0 (by norm_num)
  obtain ⟨fc, hc⟩ := mulM_err m fa fX (big (hAv.trans (hvv.trans (by norm_num))))
  rw [u2] at hc
  -- the truncation
  have hcos := Real.cos_bound (x := v) (hhi.trans (by norm_num))
  have hT : |cosm1R v - -(1 / 2) * v * v| ≤ |v| * |v| * (|v| * |v| * (5 / 96)) := by
    have e : cosm1R v - -(1 / 2) * v * v = Real.cos v - (1 - v ^ 2 / 2) := by unfold cosm1R; ring
    rw [e, show |v| * |v| * (|v| * |v| * (5 / 96)) = |v| ^ 4 * (5 / 96) by ring]
    exact hcos
  have hsq : |(-(1 / 2 : ℝ)) * v * v| = |v| * |v| / 2 := by
    rw [abs_mul, hHa]; ring
  have p0 : 0 ≤ |v| * |v| := mul_nonneg v0 v0
  have hplo : 1 / 2 ^ 150 ≤ |v| * |v| := by
    refine le_trans ?_ (mul_le_mul hlo hlo (by positivity) v0)
    norm_num
  have h1 : |val A * val (extM m x) - -(1 / 2) * v * v| ≤ 1 / 2 ^ 52 * (|v| * |v|) := by
    rw [eX, ← sub_mul, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hAe v0
  have hW : |val (mul64M m A (extM m x)) - -(1 / 2) * v * v| ≤ 1 / 2 ^ 50 * (|v| * |v|) := by
    have h3 := abs_sub_le (val (mul64M m A (extM m x))) (val A * val (extM m x))
      (-(1 / 2) * v * v)
    have h4 : 2 * η ≤ 1 / 2 ^ 200 * (|v| * |v|) := by
      refine hη.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hplo (by positivity)))
      norm_num
    have h5 := mul_le_mul_of_nonneg_left hAv (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
    linarith only [h3, h4, h5, hc, h1, p0]
  have hcv : |v| * |v| / 2 - |v| * |v| * (|v| * |v| * (5 / 96)) ≤ |cosm1R v| := by
    have := abs_sub_abs_le_abs_sub (-(1 / 2) * v * v) (cosm1R v)
    rw [abs_sub_comm (-(1 / 2) * v * v)] at this
    linarith only [this, hsq, hT]
  have hc1 : |cosm1R v| ≤ 1 := by
    have h2 := cosm1_le v
    rw [← sq_abs] at h2
    have e : |v| ^ 2 = |v| * |v| := sq _
    linarith only [h2, e, hvv]
  refine rndW_faithful fc (hc1.trans (by norm_num)) ?_
  have h3 := abs_sub_le (val (mul64M m A (extM m x))) (-(1 / 2) * v * v) (cosm1R v)
  rw [abs_sub_comm (-(1 / 2) * v * v)] at h3
  have h6 : |v| * |v| * (|v| * |v| * (5 / 96)) ≤
      |v| * |v| * ((1 / 2048) * (1 / 2048) * (5 / 96)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hvv (by norm_num)) p0
  generalize |v| * |v| = p at *
  linarith only [h3, hW, hT, hcv, h6, p0]

/-- **`cosm1f` within an ulp** in every mode. -/
theorem anyFn_spec (m : Mode) : Cosm1Spec32 ((anyFn S).runM m) 0 := by
  rw [show (anyFn S).runM m = anyF S m from funext (anyFn_runM S m)]
  have word : ∀ (x : Binary32), F32.Fin32 x → ∀ t : ℕ, 2 ^ 23 ≤ t →
      ((F32.wordOf x &&& 0x7fffffff#32).toNat < t → |F32.val x| < F32.wordAbs32 t) ∧
      (¬ (F32.wordOf x &&& 0x7fffffff#32).toNat < t → F32.wordAbs32 t ≤ |F32.val x|) := by
    intro x hx t ht
    rw [F32.ax_toNat]
    obtain ⟨h1, h2, h3⟩ := F32.word_cmp32 hx (c := t) ht
    refine ⟨h1, fun h => ?_⟩
    rcases lt_or_eq_of_le (not_lt.1 h) with h' | h'
    · exact (h3 h').le
    · exact (h2 h'.symm).ge
  have e1 : F32.wordAbs32 (0x1a000000#32).toNat = 1 / 2 ^ 75 := by
    rw [show (0x1a000000#32).toNat = 0x1a000000 from rfl, F32.wordAbs32]; norm_num
  have e2 : F32.wordAbs32 (0x3a000000#32).toNat = 1 / 2048 := by
    rw [show (0x3a000000#32).toNat = 0x3a000000 from rfl, F32.wordAbs32]; norm_num
  refine ⟨fun x hx => ?_, fun x hx h0 => ?_, ?_, ?_, fun x hx => ?_⟩
  · rw [zpow_zero, one_mul]
    obtain ⟨a1, a2⟩ := word x hx (0x1a000000#32).toNat (by decide)
    obtain ⟨b1, b2⟩ := word x hx (0x3a000000#32).toNat (by decide)
    rw [e1] at a1 a2
    rw [e2] at b1 b2
    unfold anyF
    rw [ite_eq_left (F32.fin_ax hx)]
    split_ifs with h h'
    · obtain ⟨f, e⟩ := F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
      refine ⟨f, ?_⟩
      rw [show (0#32).toNat = 0 from rfl, e, Rat.cast_zero, zero_sub, abs_neg]
      refine (cosm1_le _).trans ?_
      obtain ⟨c, hc, hu, -, -⟩ := F32.ulp_spec (cosm1R (F32.val x))
      rw [hu]
      refine le_trans ?_ (zpow_le_zpow_right₀ (by norm_num) hc)
      rw [← sq_abs]
      have := mul_self_le_mul_self (abs_nonneg _) (a1 h).le
      norm_num at this ⊢
      linarith only [this]
    · exact series_core m hx (a2 h) (b1 h').le
    · exact big_core S m hx (b2 h')
  · obtain ⟨a1, a2⟩ := word x hx (0x1a000000#32).toNat (by decide)
    rw [e1] at a1 a2
    unfold anyF
    rw [ite_eq_left (F32.fin_ax hx), ite_eq_left]
    · rfl
    · by_contra h
      have := a2 h
      rw [h0, abs_zero] at this; norm_num at this
  · have h : F32.wordOf F32.inf32 &&& 0x7fffffff#32 = 0x7f800000#32 := by decide
    unfold anyF
    rw [h, ite_eq_right (lt_irrefl _)]; exact F32.nan32_isNaN
  · have h : F32.wordOf F32.ninf32 &&& 0x7fffffff#32 = 0x7f800000#32 := by decide
    unfold anyF
    rw [h, ite_eq_right (lt_irrefl _)]; exact F32.nan32_isNaN
  · have h := F32.nan_ax hx
    rw [show (0x7f800001#32).toNat = 0x7f800001 from rfl] at h
    have e0 : (0x7f800000#32).toNat = 0x7f800000 := rfl
    unfold anyF
    rw [ite_eq_right (by rw [e0]; omega)]
    exact F32.nan32_isNaN

/-! ## The registrations -/

/-- `anyFn` as a `p0` program, `thm` the name of this. -/
def cert (thm : String) : CertifiedCosm132 where
  fn := anyFn S
  p := 0
  theorem_ := thm
  sound := (funext (anyFn S).runM_nearest : (anyFn S).runM .nearest = (anyFn S).run) ▸ anyFn_spec S .nearest

/-- With FMA. -/
def certified : CertifiedCosm132 := cert .fma "Mathri.Special.Cosm1.F32.P0.Any.certified"

/-- Without. -/
def noFma : CertifiedCosm132 := cert .plain "Mathri.Special.Cosm1.F32.P0.Any.noFma"

/-- `cert` keeps its promise in every mode. -/
def any (thm thm' : String) : AnyMode32 where
  F := cosm1f
  onRun f a := match a with
    | .cr => False
    | .p n => Cosm1Spec32 f n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofCosm1f (cert S thm)
  anyMode := anyFn_spec S
  theorem_ := thm'

theorem certified_any (m : Mode) : Cosm1Spec32 (certified.fn.runM m) 0 := anyFn_spec .fma m

theorem noFma_any (m : Mode) : Cosm1Spec32 (noFma.fn.runM m) 0 := anyFn_spec .plain m

/-- `mathri_cosm1f_p0_any` in every mode, with FMA. -/
def alt : AnyMode32 := any .fma certified.theorem_ "Mathri.Special.Cosm1.F32.P0.Any.certified_any"

/-- The same without FMA. -/
def altNf : AnyMode32 := any .plain noFma.theorem_ "Mathri.Special.Cosm1.F32.P0.Any.noFma_any"

/-- `mathri_cosm1f_p0`, `alt` outside round-to-nearest. -/
def altFma : AltMode32 :=
  alt.alt (ofCosm1f P0.Gen.certified) rfl "Mathri.Special.Cosm1.F32.P0.Any.altFma"

/-- The same without FMA. -/
def altNoFma : AltMode32 :=
  altNf.alt (ofCosm1f P0.NoFma.certified) rfl "Mathri.Special.Cosm1.F32.P0.Any.altNoFma"

end Mathri.Special.Cosm1.F32.P0.Any
