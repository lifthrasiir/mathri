/-
`cexp_pe3`: `e^x`, `sin y` and `cos y`, correctly rounded, multiplied in binary64. Nothing cancels:
each product costs half an ulp, so the errors stay relative.

* `x ≤ 708`: `e^x·cos y` and `e^x·sin y`. Where `e^x` or a product is subnormal or 0, the errors are
  counted in units of the least subnormal, which is an ulp there.
* `x > 708`: `e^x` may overflow where a part does not, `|sin y|` being as small as `2^-1074`. Then
  `e^x = e^400·e^(x - 800)·e^400`, and the sine or cosine is multiplied by one factor after the other
  (`Mathri.Complex.four_close`); `x - 800` is exact. `x` is cut to 1500 first: `e^1500 > 2^2164`, so
  both the cut and the exact parts are beyond binary64.

Infinities and NaNs take the other arm (`specialE`).
-/
module

public import Mathri.Complex.Exp.Promise
public import Mathri.Exp.Spec
public import Mathri.Sin.Spec
public import Mathri.Cos.Spec
import Mathri.Complex.Exp.Special
import Mathri.Complex.Sinh.F64.Last
import Mathri.F64.Exact
import Mathri.F64.EndsX

@[expose] public section

namespace Mathri.Complex.Exp.F64.PE3

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val)

/-! ## The program -/

/-- `y = v# 0` itself where it is a zero, else `a`. -/
def orZeroE {Γ : List Ty} (y a : Exp Γ .f64) : Exp Γ .f64 := .ite (isZero64E y) y a

/-- Both parts for finite `x = v# 1`, at most 708, and `y = v# 0`. -/
def smallE (e s c : Fn1D) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "e^x*cos y and e^x*sin y; where y = +-0 the imaginary part is y itself.") <|
  .let_ "e" (call1 e (v# 1))
    (pairE (.mul64 (v# 0) (call1 c (v# 1)))
      (orZeroE (v# 1) (.mul64 (v# 0) (call1 s (v# 1)))))

/-- Both parts for finite `x = v# 1` above 708 and `y = v# 0`: the bindings are `e^400` and
`e^(min(x, 1500) - 800)`. -/
def bigE (e s c : Fn1D) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "x > 708: e^x = e^400 * e^(x - 800) * e^400 may overflow where a part need not.") <|
  .note (.rem "x is cut at 1500, where every nonzero part overflows. x - 800 is exact.") <|
  .let_ "e400" (call1 e (.f64 0x4079000000000000)) (.let_ "e"
    (call1 e (.sub64 (.ite (.lt64 (.f64 0x4097700000000000) (v# 2)) (.f64 0x4097700000000000) (v# 2))
      (.f64 0x4089000000000000)))
    (.note (.rem "cos y and sin y are multiplied by one factor after the other.") <|
    pairE (.mul64 (.mul64 (.mul64 (call1 c (v# 2)) (v# 1)) (v# 0)) (v# 1))
      (orZeroE (v# 2) (.mul64 (.mul64 (.mul64 (call1 s (v# 2)) (v# 1)) (v# 0)) (v# 1)))))

/-- Both parts where `x` or `y` is infinite or NaN: with a finite `y`, at `x = -∞`, `x = +∞` and a
NaN; then a `y` that is infinite or NaN, where the invalid flag comes from `y - y`. -/
def specialE (s c : Fn1D) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .ite (isFin64E (v# 0))
    (.note (.rem "y finite, so x is -inf, +inf or NaN.") <|
    .ite (isNInf64E (v# 1))
      (.note (.rem "x = -inf: zeros with the signs of cos y and sin y.") <|
        pairE (zeroOf64E (call1 c (v# 0))) (orZeroE (v# 0) (zeroOf64E (call1 s (v# 0)))))
      (.ite (isPInf64E (v# 1))
        (.note (.rem "x = +inf: infinities with those signs.") <|
          pairE (infOf64E (call1 c (v# 0))) (orZeroE (v# 0) (infOf64E (call1 s (v# 0)))))
        (.note (.rem "x NaN.") <| pairE (v# 1) (orZeroE (v# 0) (v# 1)))))
    (.note (.rem "y infinite or NaN.") <|
    .ite (isNInf64E (v# 1)) (.note (.rem "x = -inf: +0 and +0.") <| pairE (.f64 0) (.f64 0))
      (.note (.rem "y - y is NaN and raises invalid for an infinite y.") <|
      .let_ "d" (.sub64 (v# 0) (v# 0)) (pairE (.ite (isFin64E (v# 2)) (v# 0) (v# 2)) (v# 0))))

/-- `cexp` on the certified `exp`, `sin` and `cos`. -/
def fn (e : Mathri.Exp.CertifiedExpCR) (s : Sin.CertifiedSin64CR)
    (c : Cos.CertifiedCos64CR) : Fn2DI where
  name := "mathri_cexp_pe3"
  body := .ite (.expect (.ite (isFin64E (v# 0)) (isFin64E (v# 1)) (.bconst false)) true)
    (.ite (.expect (.lt64 (.f64 0x4086200000000000) (v# 1)) false)
      (bigE e.fn s.fn c.fn) (smallE e.fn s.fn c.fn))
    (.note (.rem "An infinite or NaN argument.") <|
      .call (ps := [.f64, .f64]) "mathri_cexp_special" .cold (specialE s.fn c.fn)
      (.tcons (v# 1) (.tcons (v# 0) .tnil)) (params := ["x", "y"]))

/-! ## What it computes -/

/-- The arguments. -/
private abbrev env0 (x y : Binary64) : Env [.f64, .f64] := .cons y (.cons x .nil)

private theorem ite_t {Γ : List Ty} {t : Ty} {b : Exp Γ .bool} {p q : Exp Γ t} {ρ : Env Γ}
    (h : b.eval ρ = true) : (Exp.ite b p q).eval ρ = p.eval ρ := ite_eq_left h

private theorem ite_f {Γ : List Ty} {t : Ty} {b : Exp Γ .bool} {p q : Exp Γ t} {ρ : Env Γ}
    (h : ¬ b.eval ρ = true) : (Exp.ite b p q).eval ρ = q.eval ρ := ite_eq_right h

private theorem orZero_zero {Γ : List Ty} {ρ : Env Γ} {y a : Exp Γ .f64}
    (h : Fin64 (y.eval ρ) ∧ val (y.eval ρ) = 0) : (orZeroE y a).eval ρ = y.eval ρ :=
  ite_t ((isZero64E_iff ρ y).2 h)

private theorem orZero_ne {Γ : List Ty} {ρ : Env Γ} {y a : Exp Γ .f64}
    (h : ¬ (Fin64 (y.eval ρ) ∧ val (y.eval ρ) = 0)) : (orZeroE y a).eval ρ = a.eval ρ :=
  ite_f (fun h' => h ((isZero64E_iff ρ y).1 h'))

def c400 : Binary64 := ExecFloat.Binary.ofNatBits 0x4079000000000000
def c708 : Binary64 := ExecFloat.Binary.ofNatBits 0x4086200000000000
def c800 : Binary64 := ExecFloat.Binary.ofNatBits 0x4089000000000000
def c1500 : Binary64 := ExecFloat.Binary.ofNatBits 0x4097700000000000

/-- `x` cut to 1500. -/
def cut (a : Binary64) : Binary64 := if c1500 < a then c1500 else a

/-- `(((g·e^400)·e^(x - 800))·e^400`, as computed. -/
def four (e : Fn1D) (x g : Binary64) : Binary64 :=
  g * e.run c400 * e.run (cut x - c800) * e.run c400

section

variable (e : Mathri.Exp.CertifiedExpCR) (s : Sin.CertifiedSin64CR) (c : Cos.CertifiedCos64CR)

private theorem fin_cond {x y : Binary64} :
    (Exp.expect (.ite (isFin64E (v# 0)) (isFin64E (v# 1)) (.bconst false)) true).eval (env0 x y)
      = true ↔ Fin64 x ∧ Fin64 y := by
  change (Exp.ite (isFin64E (v# 0)) (isFin64E (v# 1)) (.bconst false)).eval (env0 x y) = true ↔ _
  by_cases h0 : (isFin64E (v# 0)).eval (env0 x y) = true
  · rw [ite_t h0, isFin64E_iff (env0 x y) (v# 1)]
    exact ⟨fun h => ⟨h, (isFin64E_iff (env0 x y) (v# 0)).1 h0⟩, fun h => h.1⟩
  · rw [ite_f h0]
    exact ⟨fun h => absurd h Bool.false_ne_true,
      fun h => absurd ((isFin64E_iff (env0 x y) (v# 0)).2 h.2) h0⟩

private theorem run_def (x y : Binary64) : (fn e s c).run x y =
    (((fn e s c).body.eval (env0 x y)).1, ((fn e s c).body.eval (env0 x y)).2.1) := rfl

private theorem special_run {x y : Binary64} (h : ¬ (Fin64 x ∧ Fin64 y)) :
    (fn e s c).run x y = (((specialE s.fn c.fn).eval (env0 x y)).1,
      ((specialE s.fn c.fn).eval (env0 x y)).2.1) := by
  rw [run_def, fn, ite_f (fun h' => h (fin_cond.1 h'))]
  rfl

private theorem lt_cond {x : Binary64} (y : Binary64) :
    (Exp.expect (.lt64 (.f64 0x4086200000000000) (v# 1)) false).eval (env0 x y) = true ↔
      c708 < x := decide_eq_true_iff

/-- The environment of `smallE`'s last line. -/
private abbrev envS (e : Fn1D) (x y : Binary64) : Env [.f64, .f64, .f64] :=
  .cons (e.run x) (env0 x y)

private theorem small_run {x y : Binary64} (hx : Fin64 x) (hy : Fin64 y) (h : ¬ c708 < x) :
    ((fn e s c).run x y).1 = e.fn.run x * c.fn.run y ∧
      (val y = 0 → ((fn e s c).run x y).2 = y) ∧
      (val y ≠ 0 → ((fn e s c).run x y).2 = e.fn.run x * s.fn.run y) := by
  rw [run_def, fn, ite_t (fin_cond.2 ⟨hx, hy⟩), ite_f (fun h' => h ((lt_cond y).1 h'))]
  refine ⟨rfl, fun h0 => ?_, fun h0 => ?_⟩
  · exact orZero_zero (ρ := envS e.fn x y) (y := v# 1) ⟨hy, h0⟩
  · exact orZero_ne (ρ := envS e.fn x y) (y := v# 1) (fun h' => h0 h'.2)

private theorem cut_eval (x : Binary64) :
    (if decide (c1500 < x) = true then c1500 else x) = cut x := by
  unfold cut; simp only [decide_eq_true_iff]

/-- The environment of `bigE`'s last line. -/
private abbrev envB (e : Fn1D) (x y : Binary64) : Env [.f64, .f64, .f64, .f64] :=
  .cons (e.run ((if decide (c1500 < x) = true then c1500 else x) - c800))
    (.cons (e.run c400) (env0 x y))

private theorem big_run {x y : Binary64} (hx : Fin64 x) (hy : Fin64 y) (h : c708 < x) :
    ((fn e s c).run x y).1 = four e.fn x (c.fn.run y) ∧
      (val y = 0 → ((fn e s c).run x y).2 = y) ∧
      (val y ≠ 0 → ((fn e s c).run x y).2 = four e.fn x (s.fn.run y)) := by
  rw [run_def, fn, ite_t (fin_cond.2 ⟨hx, hy⟩), ite_t ((lt_cond y).2 h)]
  unfold four
  rw [← cut_eval]
  refine ⟨rfl, fun h0 => ?_, fun h0 => ?_⟩
  · exact orZero_zero (ρ := envB e.fn x y) (y := v# 2) ⟨hy, h0⟩
  · exact orZero_ne (ρ := envB e.fn x y) (y := v# 2) (fun h' => h0 h'.2)

/-! ## Finite arguments -/

private theorem c400_spec : Fin64 c400 ∧ val c400 = 400 := by
  have := F64.of_decodes (w := 0x4079000000000000) (q := 400) (by decide +kernel)
  exact ⟨this.1, by rw [c400, this.2]; norm_num⟩

private theorem c708_spec : Fin64 c708 ∧ val c708 = 708 := by
  have := F64.of_decodes (w := 0x4086200000000000) (q := 708) (by decide +kernel)
  exact ⟨this.1, by rw [c708, this.2]; norm_num⟩

private theorem c800_spec : Fin64 c800 ∧ val c800 = 800 := by
  have := F64.of_decodes (w := 0x4089000000000000) (q := 800) (by decide +kernel)
  exact ⟨this.1, by rw [c800, this.2]; norm_num⟩

private theorem c1500_spec : Fin64 c1500 ∧ val c1500 = 1500 := by
  have := F64.of_decodes (w := 0x4097700000000000) (q := 1500) (by decide +kernel)
  exact ⟨this.1, by rw [c1500, this.2]; norm_num⟩

private theorem cut_spec {a : Binary64} (ha : Fin64 a) : Fin64 (cut a) ∧
    ((val (cut a) = val a ∧ val a ≤ 1500) ∨ (val (cut a) = 1500 ∧ 1500 < val a)) := by
  unfold cut
  split_ifs with h
  · rw [F64.lt_iff c1500_spec.1 ha, c1500_spec.2] at h
    exact ⟨c1500_spec.1, .inr ⟨c1500_spec.2, h⟩⟩
  · rw [F64.lt_iff c1500_spec.1 ha, c1500_spec.2] at h
    exact ⟨ha, .inl ⟨rfl, not_lt.1 h⟩⟩

private theorem mul_neg_iff_of_pos {a b : ℝ} (ha : 0 < a) : a * b < 0 ↔ b < 0 :=
  ⟨fun h => by by_contra h'; exact absurd h (not_lt.2 (mul_nonneg ha.le (not_lt.1 h'))),
    fun h => mul_neg_of_pos_of_neg ha h⟩

/-- One part for `x ≤ 708`: `G` is `sin y` or `cos y`. -/
private theorem small_part {x g : Binary64} {G : ℝ} (hx : Fin64 x) (h : ¬ c708 < x)
    (hg : Rel g G uu) (h1 : |G| ≤ 1) :
    F64.Close64 (e.fn.run x * g) (Real.exp (val x) * G) 3 := by
  rw [F64.lt_iff c708_spec.1 hx, c708_spec.2, not_lt] at h
  obtain ⟨e1, e2⟩ := exp_err e.sound hx (h.trans (by norm_num))
  obtain ⟨p1, p2⟩ := prod_err e1 hg.1 (Real.exp_pos _).le
    (exp_le_two_pow 1022 (h.trans (by norm_num))) h1 e2 hg.2
  exact close64_of_rel p1 (by positivity) (by norm_num) p2 (by norm_num [uu])

/-- One part for `x > 708`: `G` is `sin y` or `cos y`, not 0. -/
private theorem big_part {x g : Binary64} {G : ℝ} (hx : Fin64 x) (h : c708 < x)
    (hg : Rel g G uu) (h1 : |G| ≤ 1) (h0 : (2 : ℝ) ^ (-1075 : ℤ) ≤ |G|) :
    F64.Close64 (four e.fn x g) (Real.exp (val x) * G) 3 := by
  rw [F64.lt_iff c708_spec.1 hx, c708_spec.2] at h
  obtain ⟨f1, f2⟩ := cut_spec hx
  have hlo : 708 ≤ val (cut x) := by
    rcases f2 with ⟨h', -⟩ | ⟨h', -⟩ <;> rw [h']
    · exact h.le
    · norm_num
  have hhi : val (cut x) ≤ 1500 := by
    rcases f2 with ⟨h', h2⟩ | ⟨h', -⟩ <;> rw [h']
    exact h2
  obtain ⟨d1, d2⟩ := F64.sub_sterb f1 c800_spec.1 (by rw [c800_spec.2]; linarith only [hhi])
    (by rw [c800_spec.2]; linarith only [hlo])
    (hhi.trans (by norm_num))
  rw [c800_spec.2] at d2
  have hG0 : G ≠ 0 := by
    rintro rfl; rw [abs_zero] at h0; exact absurd h0 (not_le.2 (by positivity))
  have hA := exp_rel e.sound c400_spec.1 (by rw [c400_spec.2]; norm_num)
  have hB := exp_rel e.sound d1 (by rw [d2, abs_le]; constructor <;> linarith only [hlo, hhi])
  rw [c400_spec.2] at hA
  rw [d2] at hB
  have hf : Factors g (e.fn.run c400) (e.fn.run (cut x - c800)) (e.fn.run c400) G
      (Real.exp (val (cut x) - 800)) (Real.exp 400) uu uu :=
    { hs := hg.mono (le_add_of_nonneg_right (by positivity)), hA := hA, hB := hB, hH := hA,
      kB0 := by positivity, kB1 := by norm_num [uu], kH0 := by positivity, kH1 := by norm_num [uu],
      g1 := h1, g0 := fun _ => h0
      b0 := by
        have h2 := exp_le_two_pow 150 (a := -(val (cut x) - 800)) (by norm_num; linarith only [hlo])
        rw [Real.exp_neg] at h2
        rw [show (-150 : ℤ) = -((150 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
        exact inv_le_of_inv_le₀ (Real.exp_pos _) h2
      h0 := by
        rw [show (400 : ℤ) = ((400 : ℕ) : ℤ) by norm_num, zpow_natCast]
        exact two_pow_le_exp 400 (by norm_num) }
  have hprod : G * Real.exp 400 * Real.exp (val (cut x) - 800) * Real.exp 400 =
      Real.exp (val (cut x)) * G := by
    rw [show val (cut x) = 400 + (val (cut x) - 800) + 400 by ring, Real.exp_add, Real.exp_add,
      show 400 + (val (cut x) - 800) + 400 - 800 = val (cut x) - 800 by ring]
    ring
  unfold four
  rcases f2 with ⟨h', -⟩ | ⟨h', h2⟩
  · have := four_close (p := 3) (by norm_num [uu]) hf
    rwa [hprod, h'] at this
  · rw [h'] at hprod
    have hv : (2 : ℝ) ^ 1026 ≤ |Real.exp 1500 * G| := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      calc (2 : ℝ) ^ 1026 ≤ 2 ^ 2150 * 2 ^ (-1075 : ℤ) := by
            rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
            exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        _ ≤ _ := mul_le_mul (two_pow_le_exp 2150 (by norm_num)) h0 (by positivity)
          (Real.exp_pos _).le
    rw [four_big hf hG0 (by rw [h', hprod]; exact hv)]
    refine .inr ⟨infOf64_congr (mul_neg_iff_of_pos (Real.exp_pos _)).symm, ?_⟩
    have hle : |Real.exp 1500 * G| ≤ |Real.exp (val x) * G| := by
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h2.le) (abs_nonneg _)
    have hm : F64.max64 < 2 ^ 1026 := by
      rw [F64.max64_def]
      exact (sub_lt_self _ (by positivity)).trans (pow_lt_pow_right₀ (by norm_num) (by norm_num))
    exact hm.trans_le ((hv.trans hle).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (ulp64_nonneg _))))

private theorem cexp_fin {x y : Binary64} (hx : Fin64 x) (hy : Fin64 y) :
    CClose64 ((fn e s c).run x y) (Complex.exp (c64 (x, y))) 3 := by
  obtain ⟨p1, p2⟩ := cexp_parts (val x) (val y)
  have hc := (zpow_le_zpow_right₀ (by norm_num) (by norm_num) :
    (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ (-61 : ℤ)).trans (cos_lower64 hy)
  have hs : val y ≠ 0 → (2 : ℝ) ^ (-1075 : ℤ) ≤ |Real.sin (val y)| := fun h =>
    sin_lower64 hy (e := -1074) (by norm_num) (val_lower64 hy h)
  have h0 : val y = 0 → F64.Close64 y (Real.exp (val x) * Real.sin (val y)) 3 := fun h => by
    rw [h, Real.sin_zero, mul_zero]
    refine .inl ⟨hy, ?_⟩
    rw [h, sub_zero, abs_zero]
    exact mul_nonneg (by positivity) (ulp64_nonneg _)
  unfold CClose64 c64
  rw [p1, p2]
  by_cases hb : c708 < x
  · obtain ⟨h1, h2, h3⟩ := big_run e s c hx hy hb
    refine ⟨by rw [h1]; exact big_part e hx hb (rel_cos c.sound hy) (Real.abs_cos_le_one _) hc, ?_⟩
    by_cases h : val y = 0
    · rw [h2 h]; exact h0 h
    · rw [h3 h]; exact big_part e hx hb (rel_sin s.sound hy) (Real.abs_sin_le_one _) (hs h)
  · obtain ⟨h1, h2, h3⟩ := small_run e s c hx hy hb
    refine ⟨by rw [h1]; exact small_part e hx hb (rel_cos c.sound hy) (Real.abs_cos_le_one _), ?_⟩
    by_cases h : val y = 0
    · rw [h2 h]; exact h0 h
    · rw [h3 h]; exact small_part e hx hb (rel_sin s.sound hy) (Real.abs_sin_le_one _)

/-! ## Special values -/

private theorem cos_sign {y : Binary64} (hy : Fin64 y) :
    val (c.fn.run y) < 0 ↔ Real.cos (val y) < 0 := rel_neg_iff (rel_cos c.sound hy)

private theorem sin_sign {y : Binary64} (hy : Fin64 y) :
    val (s.fn.run y) < 0 ↔ Real.sin (val y) < 0 := rel_neg_iff (rel_sin s.sound hy)

/-- The environment of the last arm. -/
private abbrev envN (x y : Binary64) : Env [.f64, .f64, .f64] :=
  .cons (y - y : Binary64) (.cons y (.cons x .nil))

private theorem let_n {x y : Binary64} {t : Ty} {b : Exp [.f64, .f64, .f64] t} :
    (Exp.let_ "d" (.sub64 (v# 0) (v# 0)) b).eval (env0 x y) = b.eval (envN x y) := rfl

private theorem note_ev {Γ : List Ty} {t : Ty} {n : Note} {b : Exp Γ t} {ρ : Env Γ} :
    (Exp.note n b).eval ρ = b.eval ρ := rfl

private theorem run_ninf {y : Binary64} (hy : Fin64 y) :
    (fn e s c).run F64.ninf64 y =
      ((zeroOf64E (call1 c.fn (v# 0))).eval (env0 F64.ninf64 y),
        (orZeroE (v# 0) (zeroOf64E (call1 s.fn (v# 0)))).eval (env0 F64.ninf64 y)) := by
  rw [special_run e s c (fun h => absurd h.1 (by decide))]
  rw [specialE]
  simp only [note_ev, ite_t ((isFin64E_iff (env0 F64.ninf64 y) (v# 0)).2 hy),
    ite_t ((isNInf64E_iff (env0 F64.ninf64 y) (v# 1)).2 rfl)]
  rfl

private theorem run_pinf {y : Binary64} (hy : Fin64 y) :
    (fn e s c).run F64.inf64 y =
      ((infOf64E (call1 c.fn (v# 0))).eval (env0 F64.inf64 y),
        (orZeroE (v# 0) (infOf64E (call1 s.fn (v# 0)))).eval (env0 F64.inf64 y)) := by
  rw [special_run e s c (fun h => absurd h.1 (by decide))]
  rw [specialE]
  simp only [note_ev, ite_t ((isFin64E_iff (env0 F64.inf64 y) (v# 0)).2 hy),
    ite_f (fun h => (show F64.inf64 ≠ F64.ninf64 by decide)
      ((isNInf64E_iff (env0 F64.inf64 y) (v# 1)).1 h)),
    ite_t ((isPInf64E_iff (env0 F64.inf64 y) (v# 1)).2 rfl)]
  rfl

private theorem nan_ne {x : Binary64} (hx : NaN64 x) :
    ¬ Fin64 x ∧ x ≠ F64.ninf64 ∧ x ≠ F64.inf64 := by
  refine ⟨fun h => ?_, ?_, ?_⟩
  · have := F64.not_nan_of_fin h
    unfold NaN64 at hx; rw [hx] at this; exact absurd this (by decide)
  · rintro rfl; revert hx; unfold NaN64; decide
  · rintro rfl; revert hx; unfold NaN64; decide

private theorem run_nan {x y : Binary64} (hx : NaN64 x) (hy : Fin64 y) :
    (fn e s c).run x y = (x, (orZeroE (v# 0) (v# 1)).eval (env0 x y)) := by
  obtain ⟨n0, n1, n2⟩ := nan_ne hx
  rw [special_run e s c (fun h => n0 h.1)]
  rw [specialE]
  simp only [note_ev, ite_t ((isFin64E_iff (env0 x y) (v# 0)).2 hy),
    ite_f (fun h => n1 ((isNInf64E_iff (env0 x y) (v# 1)).1 h)),
    ite_f (fun h => n2 ((isPInf64E_iff (env0 x y) (v# 1)).1 h))]
  rfl

private theorem run_ninf' {y : Binary64} (hy : ¬ Fin64 y) :
    (fn e s c).run F64.ninf64 y = (F64.zero64, F64.zero64) := by
  rw [special_run e s c (fun h => hy h.2)]
  rw [specialE]
  simp only [note_ev, ite_f (fun h => hy ((isFin64E_iff (env0 F64.ninf64 y) (v# 0)).1 h)),
    ite_t ((isNInf64E_iff (env0 F64.ninf64 y) (v# 1)).2 rfl)]
  rfl

private theorem run_ynan {x y : Binary64} (hx : x ≠ F64.ninf64) (hy : ¬ Fin64 y) :
    (Fin64 x → ((fn e s c).run x y).1 = y - y) ∧
      (¬ Fin64 x → ((fn e s c).run x y).1 = x) ∧
      ((fn e s c).run x y).2 = y - y := by
  rw [special_run e s c (fun h => hy h.2)]
  rw [specialE]
  simp only [note_ev, ite_f (fun h => hy ((isFin64E_iff (env0 x y) (v# 0)).1 h)),
    ite_f (fun h => hx ((isNInf64E_iff (env0 x y) (v# 1)).1 h)), let_n]
  have hf := isFin64E_iff (envN x y) (v# 2)
  exact ⟨fun h => ite_t (hf.2 h), fun h => ite_f (fun h' => h (hf.1 h')), rfl⟩

private theorem cexp_ends : CexpEnds64 (fn e s c).run := by
  refine ⟨fun x y hx h0 hy h1 => ?_, fun x y hy h => ?_, fun y hy => ?_, fun y hy h => ?_,
    fun y hy => ⟨fun x hx => ?_, ?_, ?_, run_ninf' e s c hy⟩, fun x y hx => ?_⟩
  · have hs : ¬ c708 < x := by
      rw [F64.lt_iff c708_spec.1 hx, c708_spec.2, h0]; norm_num
    rw [(small_run e s c hx hy hs).1]
    obtain ⟨e1, e2⟩ := e.sound.1 _ hx (by rw [h0]; positivity)
    obtain ⟨c1, c2⟩ := c.sound.1 _ hy
    rw [h0, Real.exp_zero, F64.roundAt_of_onGrid F64.onGrid_one] at e2
    rw [h1, Real.cos_zero, F64.roundAt_of_onGrid F64.onGrid_one] at c2
    have fm := F64.mul_fin e1 c1 (by
      rw [e2, c2, mul_one, abs_one]; exact one_le_zpow₀ (by norm_num) (by norm_num))
    have vm := F64.mul_val fm
    rw [e2, c2, one_mul, F64.roundAt_of_onGrid F64.onGrid_one] at vm
    exact ⟨fm, vm⟩
  · by_cases hx : Fin64 x
    · by_cases hb : c708 < x
      · exact (big_run e s c hx hy hb).2.1 h
      · exact (small_run e s c hx hy hb).2.1 h
    · rcases inf_or_nan64 hx with (rfl | rfl) | hx
      · rw [run_pinf e s c hy]; exact orZero_zero (ρ := env0 F64.inf64 y) (y := v# 0) ⟨hy, h⟩
      · rw [run_ninf e s c hy]; exact orZero_zero (ρ := env0 F64.ninf64 y) (y := v# 0) ⟨hy, h⟩
      · rw [run_nan e s c hx hy]; exact orZero_zero (ρ := env0 x y) (y := v# 0) ⟨hy, h⟩
  · have hs := cos_sign c hy
    rw [run_pinf e s c hy, run_ninf e s c hy]
    exact ⟨infOf64E_eval (env0 _ y) (call1 c.fn (v# 0)) (c.sound.1 _ hy).1 hs,
      zeroOf64E_eval (env0 _ y) (call1 c.fn (v# 0)) (c.sound.1 _ hy).1 hs⟩
  · have hs := sin_sign s hy
    rw [run_pinf e s c hy, run_ninf e s c hy]
    exact ⟨(orZero_ne (ρ := env0 F64.inf64 y) (y := v# 0) (fun h' => h h'.2)).trans
        (infOf64E_eval (env0 _ y) (call1 s.fn (v# 0)) (s.sound.1 _ hy).1 hs),
      (orZero_ne (ρ := env0 F64.ninf64 y) (y := v# 0) (fun h' => h h'.2)).trans
        (zeroOf64E_eval (env0 _ y) (call1 s.fn (v# 0)) (s.sound.1 _ hy).1 hs)⟩
  · obtain ⟨h1, -, h2⟩ := run_ynan e s c (x := x) (by rintro rfl; revert hx; decide) hy
    rw [h1 hx, h2]
    exact ⟨nan_self_sub64 hy, nan_self_sub64 hy⟩
  · exact (run_ynan e s c (x := F64.inf64) (by decide) hy).2.1 (by decide)
  · rw [(run_ynan e s c (x := F64.inf64) (by decide) hy).2.2]; exact nan_self_sub64 hy
  · by_cases hy : Fin64 y
    · rw [run_nan e s c hx hy]
      exact ⟨hx, fun h => by exact (orZero_ne (ρ := env0 x y) (y := v# 0) h).symm ▸ hx⟩
    · obtain ⟨-, h1, h2⟩ := run_ynan e s c (nan_ne hx).2.1 hy
      rw [h1 (nan_ne hx).1, h2]
      exact ⟨hx, fun _ => nan_self_sub64 hy⟩

/-- **`cexp_pe3`.** Each part within `2^3` ulp at every finite argument, and the special values of
Annex G. -/
theorem fn_spec : CexpSpec64 (fn e s c).run 3 :=
  ⟨fun _ _ hx hy => cexp_fin e s c hx hy, cexp_ends e s c⟩

/-- `mathri_cexp_pe3` on the certified `exp`, `sin` and `cos`. -/
def impl : CImpl cexp where
  fn := fn e s c
  p := 3
  theorem_ := "Mathri.Complex.Exp.F64.PE3.fn_spec"
  sound := fn_spec e s c

end

end Mathri.Complex.Exp.F64.PE3
