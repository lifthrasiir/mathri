/-
`cexpf_pe0`: `e^x`, `sin y` and `cos y`, correctly rounded in binary64, multiplied in binary64 and
rounded to binary32. Nothing cancels, and each part is within `2^-51` of its value, relatively,
before the last rounding.

`x` is cut to 400 first: `|sin y| ≥ 2^-150` at every nonzero binary32 and `e^400 > 2^577`, so both the
cut and the exact parts are beyond binary32, and nothing overflows in binary64. Far below, `e^x` is
subnormal or 0 in binary64 and both parts round to 0. Infinities and NaNs take the other arm
(`specialE`).
-/
module

public import Mathri.Complex.Exp.Promise
public import Mathri.Exp.Spec
public import Mathri.Sin.Spec
public import Mathri.Cos.Spec
import Mathri.Complex.Exp.Special
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Complex.Exp.F32.PE0

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val rndF extF)

/-! ## The program -/

/-- Both parts for finite `x = v# 1` and `y = v# 0`. -/
def mainE (e s c : Fn1D) : Exp [.f32, .f32] (.tup [.f32, .f32]) :=
  .note (.rem "e^x*cos y and e^x*sin y in binary64, rounded once; x is cut to 400, beyond binary32.") <|
  .let_ "xd" (.ext (v# 1)) (.let_ "yd" (.ext (v# 1)) (.let_ "e"
    (call1 e (.ite (.lt64 (.f64 0x4079000000000000) (v# 1)) (.f64 0x4079000000000000) (v# 1)))
    (pairE (.rnd (.mul64 (v# 0) (call1 c (v# 1))))
      (.ite (isZeroE (v# 3)) (v# 3) (.rnd (.mul64 (v# 0) (call1 s (v# 1))))))))

/-- Both parts where `x` or `y` is infinite or NaN: at `x = -∞`, then `x = +∞` or NaN with a finite
`y`, then a `y` that is infinite or NaN, where the invalid flag comes from `y - y`. -/
def specialE (s c : Fn1D) : Exp [.f32, .f32] (.tup [.f32, .f32]) :=
  .ite (isFinE (v# 0))
    (.note (.rem "y finite, so x is -inf, +inf or NaN.") <|
    .let_ "yd" (.ext (v# 0))
      (.ite (isNInfE (v# 2))
        (.note (.rem "x = -inf: zeros with the signs of cos y and sin y.") <|
        pairE (zeroOf32E (call1 c (v# 0)))
          (.ite (isZeroE (v# 1)) (v# 1) (zeroOf32E (call1 s (v# 0)))))
        (.ite (isPInfE (v# 2))
          (.note (.rem "x = +inf: infinities with those signs.") <|
          pairE (infOf32E (call1 c (v# 0)))
            (.ite (isZeroE (v# 1)) (v# 1) (infOf32E (call1 s (v# 0)))))
          (.note (.rem "x NaN.") <| pairE (v# 2) (.ite (isZeroE (v# 1)) (v# 1) (v# 2))))))
    (.note (.rem "y infinite or NaN.") <|
    .ite (isNInfE (v# 1)) (.note (.rem "x = -inf: +0 and +0.") <| pairE (.f32 0) (.f32 0))
      (.note (.rem "y - y is NaN and raises invalid for an infinite y.") <|
      .let_ "d" (.sub (v# 0) (v# 0)) (pairE (.ite (isFinE (v# 2)) (v# 0) (v# 2)) (v# 0))))

/-- `cexpf` on the certified `exp`, `sin` and `cos`. -/
def fn (e : Mathri.Exp.CertifiedExpCR) (s : Sin.CertifiedSin64CR)
    (c : Cos.CertifiedCos64CR) : Fn2I where
  name := "mathri_cexpf_pe0"
  body := .ite (.expect (.ite (isFinE (v# 0)) (isFinE (v# 1)) (.bconst false)) true)
    (mainE e.fn s.fn c.fn)
    (.note (.rem "An infinite or NaN argument.") <|
      .call (ps := [.f32, .f32]) "mathri_cexpf_special" .cold (specialE s.fn c.fn)
      (.tcons (v# 1) (.tcons (v# 0) .tnil)) (params := ["x", "y"]))

/-! ## What it computes -/

/-- The arguments. -/
private abbrev env0 (x y : Binary32) : Env [.f32, .f32] := .cons y (.cons x .nil)

/-- `x` cut to 400. -/
def cut (a : Binary64) : Binary64 :=
  if (ExecFloat.Binary.ofNatBits 0x4079000000000000 : Binary64) < a then
    ExecFloat.Binary.ofNatBits 0x4079000000000000 else a

section

variable (e : Mathri.Exp.CertifiedExpCR) (s : Sin.CertifiedSin64CR) (c : Cos.CertifiedCos64CR)

private theorem run_ite (x y : Binary32) : (fn e s c).run x y =
    if (if (isFinE (v# 0)).eval (env0 x y) = true then
      (isFinE (v# 1)).eval (env0 x y) else false) = true
    then (((mainE e.fn s.fn c.fn).eval (env0 x y)).1,
      ((mainE e.fn s.fn c.fn).eval (env0 x y)).2.1)
    else (((specialE s.fn c.fn).eval (env0 x y)).1,
      ((specialE s.fn c.fn).eval (env0 x y)).2.1) := by
  exact apply_ite (fun r : Ty.denote (.tup [.f32, .f32]) => (r.1, r.2.1)) _ _ _

private theorem main_run {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y) :
    ((fn e s c).run x y).1 = rndF (e.fn.run (cut (extF x)) * c.fn.run (extF y)) ∧
      (F32.val y = 0 → ((fn e s c).run x y).2 = y) ∧
      (F32.val y ≠ 0 → ((fn e s c).run x y).2 =
        rndF (e.fn.run (cut (extF x)) * s.fn.run (extF y))) := by
  have h0 := (isFinE_iff (env0 x y) (v# 0)).2 hy
  have h1 := (isFinE_iff (env0 x y) (v# 1)).2 hx
  rw [run_ite, h0, h1]
  have hc : (if decide ((ExecFloat.Binary.ofNatBits 0x4079000000000000 : Binary64) < extF x) = true
      then (ExecFloat.Binary.ofNatBits 0x4079000000000000 : Binary64) else extF x) =
        cut (extF x) := by
    unfold cut; simp only [decide_eq_true_iff]
  have hz := isZeroE_iff (env0 x y) (v# 0)
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · rw [← hc]; rfl
  · exact ite_eq_left (hz.2 ⟨hy, h⟩)
  · rw [← hc]; exact ite_eq_right (fun h' => h (hz.1 h').2)

private theorem special_run {x y : Binary32} (h : ¬ (F32.Fin32 x ∧ F32.Fin32 y)) :
    (fn e s c).run x y = (((specialE s.fn c.fn).eval (env0 x y)).1,
      ((specialE s.fn c.fn).eval (env0 x y)).2.1) := by
  rw [run_ite]
  refine ite_eq_right fun h' => h ?_
  by_cases h0 : (isFinE (v# 0)).eval (env0 x y) = true
  · rw [ite_eq_left h0] at h'
    exact ⟨(isFinE_iff (env0 x y) (v# 1)).1 h', (isFinE_iff (env0 x y) (v# 0)).1 h0⟩
  · rw [ite_eq_right h0] at h'; exact absurd h' (by decide)

end

/-! ## Finite arguments -/

private theorem c400_spec : Fin64 (ExecFloat.Binary.ofNatBits 0x4079000000000000) ∧
    val (ExecFloat.Binary.ofNatBits 0x4079000000000000) = 400 := by
  have := F64.of_decodes (w := 0x4079000000000000) (q := 400) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem cut_spec {a : Binary64} (ha : Fin64 a) : Fin64 (cut a) ∧
    ((cut a = a ∧ val a ≤ 400) ∨ (val (cut a) = 400 ∧ 400 < val a)) := by
  unfold cut
  split_ifs with h
  · rw [F64.lt_iff c400_spec.1 ha, c400_spec.2] at h
    exact ⟨c400_spec.1, .inr ⟨c400_spec.2, h⟩⟩
  · rw [F64.lt_iff c400_spec.1 ha, c400_spec.2] at h
    exact ⟨ha, .inl ⟨rfl, not_lt.1 h⟩⟩

/-- A part beyond binary32, from `w` near a value `v` beyond it and the exact `r` beyond `v`. -/
private theorem close32_big {w : Binary64} {v r : ℝ} (hw : Fin64 w)
    (h2 : |val w - v| ≤ 1 / 4 * |v|) (hv : (2 : ℝ) ^ 130 ≤ |v|) (hr : |v| ≤ |r|)
    (hs : r < 0 ↔ v < 0) : Close32 (rndF w) r 0 := by
  have hu := ulp32_nonneg r
  have h130 : (2 : ℝ) ^ 130 = 1361129467683753853853498429727072845824 := by norm_num
  rw [h130] at hv
  refine .inr ⟨?_, ?_⟩
  · unfold infOf32
    by_cases h0 : v < 0
    · rw [ite_eq_left (hs.2 h0)]
      rw [abs_of_neg h0] at h2 hv
      exact rnd_ninf hw (by linarith only [(abs_le.1 h2).2, hv])
    · rw [ite_eq_right (fun h => h0 (hs.1 h))]
      rw [abs_of_nonneg (not_lt.1 h0)] at h2 hv
      exact F64.rnd_inf hw (by linarith only [(abs_le.1 h2).1, hv])
  · rw [zpow_zero, one_mul]
    unfold max32
    linarith only [hv, hr, hu]

/-- A nonzero binary32 is at least the least subnormal. -/
private theorem val_lower32 {y : Binary32} (hy : F32.Fin32 y) (h : F32.val y ≠ 0) :
    (2 : ℝ) ^ (-149 : ℤ) ≤ |F32.val y| := by
  obtain ⟨m, e, hx, -, he⟩ := F32.onGrid_val hy
  rw [hx] at h ⊢
  have hm : m ≠ 0 := by rintro rfl; simp at h
  have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
  rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ e by positivity)]
  calc (2 : ℝ) ^ (-149 : ℤ) ≤ 1 * 2 ^ e := by
        rw [one_mul]; exact zpow_le_zpow_right₀ (by norm_num) he
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)

private theorem mul_neg_iff_of_pos {a b : ℝ} (ha : 0 < a) : a * b < 0 ↔ b < 0 :=
  ⟨fun h => by by_contra h'; exact absurd h (not_lt.2 (mul_nonneg ha.le (not_lt.1 h'))),
    fun h => mul_neg_of_pos_of_neg ha h⟩

/-- One part: `G` is `sin y` or `cos y`, not 0. -/
private theorem part (e : Mathri.Exp.CertifiedExpCR) {x : Binary32} {g : Binary64} {G : ℝ}
    (hx : F32.Fin32 x) (hg : Rel g G uu) (h1 : |G| ≤ 1) (h0 : (2 : ℝ) ^ (-150 : ℤ) ≤ |G|) :
    Close32 (rndF (e.fn.run (cut (extF x)) * g)) (Real.exp (F32.val x) * G) 0 := by
  obtain ⟨fx, vx⟩ := F64.ext_spec hx
  obtain ⟨f1, f2⟩ := cut_spec fx
  have hle : val (cut (extF x)) ≤ 400 := by
    rcases f2 with ⟨h, h'⟩ | ⟨h, -⟩
    · rw [h]; exact h'
    · exact h.le
  obtain ⟨e1, e2⟩ := exp_err e.sound f1 (hle.trans (by norm_num))
  obtain ⟨p1, p2⟩ := prod_err e1 hg.1 (Real.exp_pos _).le
    (exp_le_two_pow 1022 (hle.trans (by norm_num))) h1 e2 hg.2
  have hP := abs_nonneg (Real.exp (val (cut (extF x))) * G)
  have hd : 4 * dd ≤ 2 ^ (-200 : ℤ) := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  rw [uu_eq] at p2
  rcases f2 with ⟨h, -⟩ | ⟨h, hbig⟩
  · rw [h, vx] at p2 hP
    rw [h] at p1 ⊢
    refine close32_rnd p1 ?_
    rw [show (2 : ℝ) ^ (-26 : ℤ) = 1 / 67108864 by norm_num]
    have hw := p2.trans (add_le_add_right hd _)
    refine hw.trans (add_le_add_left (mul_le_mul_of_nonneg_right (by norm_num) hP) _)
  · rw [h] at p2 hP
    rw [vx] at hbig
    have hexp := Real.exp_le_exp.2 hbig.le
    have hv : (2 : ℝ) ^ 130 ≤ |Real.exp 400 * G| := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      calc (2 : ℝ) ^ 130 ≤ 2 ^ 577 * 2 ^ (-150 : ℤ) := by
            rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
            exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        _ ≤ _ := mul_le_mul (two_pow_le_exp 577 (by norm_num)) h0 (by positivity)
          (Real.exp_pos _).le
    have hd1 : 4 * dd ≤ 1 / 8 := hd.trans (by norm_num)
    have hv1 : 1 ≤ |Real.exp 400 * G| := le_trans (by norm_num) hv
    have hw := p2.trans (add_le_add_right hd1 _)
    refine close32_big p1 (by linarith only [hw, hv1]) hv ?_ ?_
    · rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right hexp (abs_nonneg _)
    · rw [mul_neg_iff_of_pos (Real.exp_pos _), mul_neg_iff_of_pos (Real.exp_pos _)]

section

variable (e : Mathri.Exp.CertifiedExpCR) (s : Sin.CertifiedSin64CR) (c : Cos.CertifiedCos64CR)

private theorem cexpf_fin {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y) :
    CClose32 ((fn e s c).run x y) (Complex.exp (c32 (x, y))) 0 := by
  obtain ⟨h1, h2, h3⟩ := main_run e s c hx hy
  obtain ⟨p1, p2⟩ := cexp_parts (F32.val x) (F32.val y)
  obtain ⟨fy, vy⟩ := F64.ext_spec hy
  unfold CClose32 c32
  rw [p1, p2]
  constructor
  · rw [h1, ← vy]
    exact part e hx (rel_cos c.sound fy) (Real.abs_cos_le_one _)
      ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans (cos_lower64 fy))
  · by_cases h : F32.val y = 0
    · rw [h2 h, h, Real.sin_zero, mul_zero]
      refine .inl ⟨hy, ?_⟩
      rw [h, sub_zero, abs_zero, zpow_zero, one_mul]
      exact ulp32_nonneg _
    · rw [h3 h, ← vy]
      refine part e hx (rel_sin s.sound fy) (Real.abs_sin_le_one _) ?_
      exact sin_lower64 fy (e := -149) (by norm_num) (by rw [vy]; exact val_lower32 hy h)

/-! ## Special values -/

private theorem cos_sign {y : Binary64} (hy : Fin64 y) :
    val (c.fn.run y) < 0 ↔ Real.cos (val y) < 0 := rel_neg_iff (rel_cos c.sound hy)

private theorem sin_sign {y : Binary64} (hy : Fin64 y) :
    val (s.fn.run y) < 0 ↔ Real.sin (val y) < 0 := rel_neg_iff (rel_sin s.sound hy)

private theorem ite_t {Γ : List Ty} {t : Ty} {b : Exp Γ .bool} {p q : Exp Γ t} {ρ : Env Γ}
    (h : b.eval ρ = true) : (Exp.ite b p q).eval ρ = p.eval ρ := ite_eq_left h

private theorem ite_f {Γ : List Ty} {t : Ty} {b : Exp Γ .bool} {p q : Exp Γ t} {ρ : Env Γ}
    (h : ¬ b.eval ρ = true) : (Exp.ite b p q).eval ρ = q.eval ρ := ite_eq_right h

/-- The environment of the arms with a finite `y`. -/
private abbrev env (x y : Binary32) : Env [.f64, .f32, .f32] :=
  .cons (extF y) (env0 x y)

private theorem let_y {x y : Binary32} {t : Ty} {b : Exp [.f64, .f32, .f32] t} :
    (Exp.let_ "yd" (.ext (v# 0)) b).eval (env0 x y) = b.eval (env x y) := rfl

/-- The environment of the last arm. -/
private abbrev envN (x y : Binary32) : Env [.f32, .f32, .f32] :=
  .cons (y - y : Binary32) (.cons y (.cons x .nil))

private theorem let_n {x y : Binary32} {t : Ty} {b : Exp [.f32, .f32, .f32] t} :
    (Exp.let_ "d" (.sub (v# 0) (v# 0)) b).eval (env0 x y) = b.eval (envN x y) := rfl

/-- `y` where it is a zero, else `a`. -/
private abbrev orZero (a : Exp [.f64, .f32, .f32] .f32) : Exp [.f64, .f32, .f32] .f32 :=
  .ite (isZeroE (v# 1)) (v# 1) a

private theorem orZero_zero {x y : Binary32} {a} (hy : F32.Fin32 y) (h : F32.val y = 0) :
    (orZero a).eval (env x y) = y :=
  ite_t ((isZeroE_iff (env x y) (v# 1)).2 ⟨hy, h⟩)

private theorem orZero_ne {x y : Binary32} {a} (h : ¬ (F32.Fin32 y ∧ F32.val y = 0)) :
    (orZero a).eval (env x y) = a.eval (env x y) :=
  ite_f (fun h' => h ((isZeroE_iff (env x y) (v# 1)).1 h'))

private theorem note_ev {Γ : List Ty} {t : Ty} {n : Note} {b : Exp Γ t} {ρ : Env Γ} :
    (Exp.note n b).eval ρ = b.eval ρ := rfl

private theorem run_ninf {y : Binary32} (hy : F32.Fin32 y) :
    (fn e s c).run F32.ninf32 y =
      ((zeroOf32E (call1 c.fn (v# 0))).eval (env F32.ninf32 y),
        (orZero (zeroOf32E (call1 s.fn (v# 0)))).eval (env F32.ninf32 y)) := by
  rw [special_run e s c (fun h => absurd h.1 (by decide))]
  rw [specialE]
  simp only [note_ev, ite_t ((isFinE_iff (env0 F32.ninf32 y) (v# 0)).2 hy), let_y,
    ite_t ((isNInfE_iff (env F32.ninf32 y) (v# 2)).2 rfl)]
  rfl

private theorem run_pinf {y : Binary32} (hy : F32.Fin32 y) :
    (fn e s c).run F32.inf32 y =
      ((infOf32E (call1 c.fn (v# 0))).eval (env F32.inf32 y),
        (orZero (infOf32E (call1 s.fn (v# 0)))).eval (env F32.inf32 y)) := by
  rw [special_run e s c (fun h => absurd h.1 (by decide))]
  rw [specialE]
  simp only [note_ev, ite_t ((isFinE_iff (env0 F32.inf32 y) (v# 0)).2 hy), let_y,
    ite_f (fun h => (show F32.inf32 ≠ F32.ninf32 by decide)
      ((isNInfE_iff (env F32.inf32 y) (v# 2)).1 h)),
    ite_t ((isPInfE_iff (env F32.inf32 y) (v# 2)).2 rfl)]
  rfl

private theorem nan_ne {x : Binary32} (hx : NaN32 x) :
    ¬ F32.Fin32 x ∧ x ≠ F32.ninf32 ∧ x ≠ F32.inf32 := by
  refine ⟨fun h => ?_, ?_, ?_⟩
  · have := F32.not_nan_of_fin h
    unfold NaN32 at hx; rw [hx] at this; exact absurd this (by decide)
  · rintro rfl; revert hx; unfold NaN32; decide
  · rintro rfl; revert hx; unfold NaN32; decide

private theorem run_nan {x y : Binary32} (hx : NaN32 x) (hy : F32.Fin32 y) :
    (fn e s c).run x y = (x, (orZero (v# 2)).eval (env x y)) := by
  obtain ⟨n0, n1, n2⟩ := nan_ne hx
  rw [special_run e s c (fun h => n0 h.1)]
  rw [specialE]
  simp only [note_ev, ite_t ((isFinE_iff (env0 x y) (v# 0)).2 hy), let_y,
    ite_f (fun h => n1 ((isNInfE_iff (env x y) (v# 2)).1 h)),
    ite_f (fun h => n2 ((isPInfE_iff (env x y) (v# 2)).1 h))]
  rfl

private theorem run_ninf' {y : Binary32} (hy : ¬ F32.Fin32 y) :
    (fn e s c).run F32.ninf32 y = (F32.zero32, F32.zero32) := by
  rw [special_run e s c (fun h => hy h.2)]
  rw [specialE]
  simp only [note_ev, ite_f (fun h => hy ((isFinE_iff (env0 F32.ninf32 y) (v# 0)).1 h)),
    ite_t ((isNInfE_iff (env0 F32.ninf32 y) (v# 1)).2 rfl)]
  rfl

private theorem run_ynan {x y : Binary32} (hx : x ≠ F32.ninf32) (hy : ¬ F32.Fin32 y) :
    (F32.Fin32 x → ((fn e s c).run x y).1 = y - y) ∧
      (¬ F32.Fin32 x → ((fn e s c).run x y).1 = x) ∧
      ((fn e s c).run x y).2 = y - y := by
  rw [special_run e s c (fun h => hy h.2)]
  rw [specialE]
  simp only [note_ev, ite_f (fun h => hy ((isFinE_iff (env0 x y) (v# 0)).1 h)),
    ite_f (fun h => hx ((isNInfE_iff (env0 x y) (v# 1)).1 h)), let_n]
  have hf := isFinE_iff (envN x y) (v# 2)
  exact ⟨fun h => ite_t (hf.2 h), fun h => ite_f (fun h' => h (hf.1 h')), rfl⟩

private theorem cexpf_ends : CexpEnds32 (fn e s c).run := by
  refine ⟨fun x y hx h0 hy h1 => ?_, fun x y hy h => ?_, fun y hy => ?_, fun y hy h => ?_,
    fun y hy => ⟨fun x hx => ?_, ?_, ?_, run_ninf' e s c hy⟩, fun x y hx => ?_⟩
  · obtain ⟨fx, vx⟩ := F64.ext_spec hx
    obtain ⟨fy, vy⟩ := F64.ext_spec hy
    rw [h0] at vx; rw [h1] at vy
    rw [(main_run e s c hx hy).1]
    have hc : cut (extF x) = extF x := by
      rcases (cut_spec fx).2 with h | h
      · exact h.1
      · rw [vx] at h; exact absurd h.2 (by norm_num)
    obtain ⟨e1, e2⟩ := e.sound.1 _ fx (by rw [vx]; positivity)
    obtain ⟨c1, c2⟩ := c.sound.1 _ fy
    rw [vx, Real.exp_zero, F64.roundAt_of_onGrid F64.onGrid_one] at e2
    rw [vy, Real.cos_zero, F64.roundAt_of_onGrid F64.onGrid_one] at c2
    have fm := F64.mul_fin e1 c1 (by rw [e2, c2, mul_one, abs_one]; exact one_le_zpow₀ (by norm_num) (by norm_num))
    have vm := F64.mul_val fm
    rw [e2, c2, one_mul, F64.roundAt_of_onGrid F64.onGrid_one] at vm
    rw [hc]
    obtain ⟨r1, r2⟩ := rnd_fin fm (by rw [vm]; norm_num)
    refine ⟨r1, ?_⟩
    rw [r2, vm]
    exact F32.roundAt_of_onGrid (by simpa using F32.onGrid_of_int 1 0 (by norm_num) (by norm_num))
  · by_cases hx : F32.Fin32 x
    · exact (main_run e s c hx hy).2.1 h
    · rcases inf_or_nan32 hx with (rfl | rfl) | hx
      · rw [run_pinf e s c hy]; exact orZero_zero hy h
      · rw [run_ninf e s c hy]; exact orZero_zero hy h
      · rw [run_nan e s c hx hy]; exact orZero_zero hy h
  · obtain ⟨fy, vy⟩ := F64.ext_spec hy
    have hs := cos_sign c fy
    rw [vy] at hs
    rw [run_pinf e s c hy, run_ninf e s c hy]
    exact ⟨infOf32E_eval (env _ y) (call1 c.fn (v# 0)) (c.sound.1 _ fy).1 hs,
      zeroOf32E_eval (env _ y) (call1 c.fn (v# 0)) (c.sound.1 _ fy).1 hs⟩
  · obtain ⟨fy, vy⟩ := F64.ext_spec hy
    have hs := sin_sign s fy
    rw [vy] at hs
    rw [run_pinf e s c hy, run_ninf e s c hy]
    exact ⟨(orZero_ne (fun h' => h h'.2)).trans
        (infOf32E_eval (env _ y) (call1 s.fn (v# 0)) (s.sound.1 _ fy).1 hs),
      (orZero_ne (fun h' => h h'.2)).trans
        (zeroOf32E_eval (env _ y) (call1 s.fn (v# 0)) (s.sound.1 _ fy).1 hs)⟩
  · obtain ⟨h1, -, h2⟩ := run_ynan e s c (x := x) (by rintro rfl; revert hx; decide) hy
    rw [h1 hx, h2]
    exact ⟨nan_self_sub32 hy, nan_self_sub32 hy⟩
  · exact (run_ynan e s c (x := F32.inf32) (by decide) hy).2.1 (by decide)
  · rw [(run_ynan e s c (x := F32.inf32) (by decide) hy).2.2]; exact nan_self_sub32 hy
  · by_cases hy : F32.Fin32 y
    · rw [run_nan e s c hx hy]
      exact ⟨hx, fun h => by rw [orZero_ne h]; exact hx⟩
    · obtain ⟨-, h1, h2⟩ := run_ynan e s c (nan_ne hx).2.1 hy
      rw [h1 (nan_ne hx).1, h2]
      exact ⟨hx, fun _ => nan_self_sub32 hy⟩

/-- **`cexpf_pe0`.** Each part within one ulp at every finite argument, and the special values of
Annex G. -/
theorem fn_spec : CexpSpec32 (fn e s c).run 0 :=
  ⟨fun _ _ hx hy => cexpf_fin e s c hx hy, cexpf_ends e s c⟩

/-- `mathri_cexpf_pe0` on the certified `exp`, `sin` and `cos`. -/
def impl : CImpl cexpf where
  fn := fn e s c
  p := 0
  theorem_ := "Mathri.Complex.Exp.F32.PE0.fn_spec"
  sound := fn_spec e s c

end

end Mathri.Complex.Exp.F32.PE0
