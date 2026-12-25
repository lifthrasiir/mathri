/-
`mathri_catanhf_pe0`: both parts of `atanh (x + iy)` within one ulp, on every pair of binary32 inputs.

In binary64, from the correctly rounded `log1p` and `atan2`, with `d = 1 - |x|`:

  `re = ±log1p (4|x| / (d² + y²)) / 4`,  `im = atan2 (2y, d (1 + |x|) - y²) / 2`.

`d` is exact or far from cancelling, the first sum has terms of one sign, and the cancellation of the
second moves the angle no more than its operands' errors do (`Mathri.Complex.Atanh.ang_rel`): each
part is within `8 · 2^-53` before its rounding to binary32. The cuts and poles (`y = ±0`, `|x| ≥ 1`),
infinities and NaN are told apart.
-/
module

public import Mathri.Complex.Atanh.Promise
public import Mathri.Complex.Atanh.Final
import Mathri.F32.Class
import Mathri.F32.Sign
import Mathri.F32.Decode
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Complex.Atanh.F32.PE0

open FloatLib.Floats
open Mathri.F64 (Fin64 extF rndF d64)

/-! ## The program -/

section
open Mathri.IR

/-- `±π/2` with the sign bit of `a`. -/
def halfE {Γ : List Ty} (a : Exp Γ .f32) : Exp Γ .f32 :=
  .ite (isNegE a) (.f32 0xbfc90fdb) (.f32 0x3fc90fdb)

/-- The real part from `|x|` and `y`, off the poles; the context is `[y, |x|, y, x]`. -/
def reE (l : Fn1D) : Exp [.f64, .f64, .f32, .f32] .f32 :=
  .note (.rem "re = +-log1p(4|x| / (d^2 + y^2)) / 4, d = 1 - |x|") <|
  .let_ "d" (.sub64 (.f64 0x3ff0000000000000) (v# 1)) <|
  .rnd (.mul64
    (call1 l (.div64 (.mul64 (.f64 0x4010000000000000) (v# 2))
      (.add64 (.mul64 (v# 0) (v# 0)) (.mul64 (v# 1) (v# 1)))))
    (.ite (.lt (v# 4) (.f32 0)) (.f64 0xbfd0000000000000) (.f64 0x3fd0000000000000)))

/-- The imaginary part from `|x|` and a nonzero `y`; the context is `[re, y, |x|, y, x]`. -/
def imE (t : Fn2D) : Exp [.f32, .f64, .f64, .f32, .f32] .f32 :=
  .note (.rem "im = atan2(2y, (1 - |x|)(1 + |x|) - y^2) / 2") <|
  .rnd (.mul64
    (call2 t (.add64 (v# 1) (v# 1))
      (.sub64 (.mul64 (.sub64 (.f64 0x3ff0000000000000) (v# 2))
        (.add64 (.f64 0x3ff0000000000000) (v# 2))) (.mul64 (v# 1) (v# 1))))
    (.f64 0x3fe0000000000000))

/-- The result from the real part `v# 0` off the poles, on finite inputs. -/
def armsE (t : Fn2D) : Exp [.f32, .f64, .f64, .f32, .f32] (.tup [.f32, .f32]) :=
  .note (.rem "y = +-0: the real axis, with the cuts and poles from |x| = 1 on") <|
  .ite (isZeroE (v# 3))
    (.ite (.lt64 (v# 2) (.f64 0x3ff0000000000000))
      (pairE (.ite (isZeroE (v# 4)) (v# 4) (v# 0)) (v# 3))
      (.ite (.lt64 (.f64 0x3ff0000000000000) (v# 2))
        (.note (.rem "the cuts: the imaginary part is half of pi with the sign of y") <|
          pairE (v# 0) (halfE (v# 3)))
        (.note (.rem "the poles x = +-1: a signed infinity, raising divide-by-zero") <|
          pairE (.flag .divByZero (v# 3)
          (.ite (.lt (v# 4) (.f32 0)) (.f32 0xff800000) (.f32 0x7f800000))) (v# 3))))
    (pairE (.ite (isZeroE (v# 4)) (v# 4) (v# 0)) (imE t))

/-- Both parts on finite inputs. -/
def mainE (l : Fn1D) (t : Fn2D) : Exp [.f32, .f32] (.tup [.f32, .f32]) :=
  .let_ "ax" (.ext (.abs (v# 1))) <|
  .let_ "yd" (.ext (v# 1)) <|
  .let_ "re" (reE l) (armsE t)

/-- The imaginary part for an infinite `x` or `y`. -/
def infIm : Exp [.f32, .f32] .f32 :=
  .ite (isFinE (v# 0)) (halfE (v# 0)) <| .ite (isInfE (v# 0)) (halfE (v# 0)) (.f32 0x7fc00000)

/-- `x` or `y` infinite. -/
def infE : Exp [.f32, .f32] (.tup [.f32, .f32]) :=
  .note (.rem "x or y infinite: the real part is a zero with the sign of x") <|
  pairE (.ite (isNegE (v# 1)) (.f32 0x80000000) (.f32 0))
    infIm

/-- `x` or `y` a NaN, neither infinite. -/
def nansE : Exp [.f32, .f32] (.tup [.f32, .f32]) :=
  .note (.rem "a NaN part: NaNs, except that a zero real part stays") <|
  pairE (.ite (isZeroE (v# 1)) (v# 1) (.f32 0x7fc00000)) (.f32 0x7fc00000)

/-- `catanhf` from binary64 `log1p` and `atan2`. -/
def body (l : Fn1D) (t : Fn2D) : Exp [.f32, .f32] (.tup [.f32, .f32]) :=
  .ite (isFinE (v# 1))
    (.ite (isFinE (v# 0)) (mainE l t) (.ite (isInfE (v# 0)) infE nansE))
    (.ite (isInfE (v# 1)) infE (.ite (isInfE (v# 0)) infE nansE))

end

variable (l : Log1p.CertifiedLog1pCR) (t : Atan2.CertifiedAtan2CR)

/-- The program. -/
def fn : IR.Fn2I := ⟨"mathri_catanhf_pe0", body l.fn t.fn⟩

/-! ## The program, arm by arm -/

section
variable {l t} {x y : Binary32}

/-- The arguments, as the body sees them. -/
def env (x y : Binary32) : IR.Env [.f32, .f32] := .cons y (.cons x .nil)

private theorem ite_t {Γ : List IR.Ty} {t : IR.Ty} {b : IR.Exp Γ .bool} {p q : IR.Exp Γ t}
    {ρ : IR.Env Γ} (h : b.eval ρ = true) : (IR.Exp.ite b p q).eval ρ = p.eval ρ := ite_eq_left h

private theorem ite_f {Γ : List IR.Ty} {t : IR.Ty} {b : IR.Exp Γ .bool} {p q : IR.Exp Γ t}
    {ρ : IR.Env Γ} (h : ¬ b.eval ρ = true) : (IR.Exp.ite b p q).eval ρ = q.eval ρ := ite_eq_right h

/-- A pair of a body's results. -/
private def two (r : Binary32 × Binary32 × Unit) : Binary32 × Binary32 := (r.1, r.2.1)

private theorem note_eval {Γ : List IR.Ty} {t : IR.Ty} (n : IR.Note) (e : IR.Exp Γ t) (ρ : IR.Env Γ) :
    (IR.Exp.note n e).eval ρ = e.eval ρ := rfl

private theorem run_eq : (fn l t).run x y = two ((body l.fn t.fn).eval (env x y)) := rfl

private theorem pair_eval {Γ : List IR.Ty} (a b : IR.Exp Γ .f32) (ρ : IR.Env Γ) :
    two ((IR.pairE a b).eval ρ) = (a.eval ρ, b.eval ρ) := rfl

private theorem inf_not_fin (hx : Inf32 x) : ¬ F32.Fin32 x := by
  rcases hx with rfl | rfl <;> decide

private theorem run_main (hx : F32.Fin32 x) (hy : F32.Fin32 y) :
    (fn l t).run x y = two ((mainE l.fn t.fn).eval (env x y)) := by
  rw [run_eq, body, ite_t ((IR.isFinE_iff (env x y) (v# 1)).2 hx),
    ite_t ((IR.isFinE_iff (env x y) (v# 0)).2 hy)]

private theorem run_inf (h : Inf32 x ∨ Inf32 y) :
    (fn l t).run x y = two (infE.eval (env x y)) := by
  rw [run_eq, body]
  by_cases hx : F32.Fin32 x
  · have hy : Inf32 y := h.resolve_left fun h => inf_not_fin h hx
    rw [ite_t ((IR.isFinE_iff (env x y) (v# 1)).2 hx),
      ite_f (fun h => inf_not_fin hy ((IR.isFinE_iff (env x y) (v# 0)).1 h)),
      ite_t ((IR.isInfE_iff (env x y) (v# 0)).2 hy)]
  · rw [ite_f (fun h => hx ((IR.isFinE_iff (env x y) (v# 1)).1 h))]
    by_cases hi : Inf32 x
    · rw [ite_t ((IR.isInfE_iff (env x y) (v# 1)).2 hi)]
    · rw [ite_f (fun h => hi ((IR.isInfE_iff (env x y) (v# 1)).1 h)),
        ite_t ((IR.isInfE_iff (env x y) (v# 0)).2 (h.resolve_left hi))]

private theorem run_nan (hx : ¬ Inf32 x) (hy : ¬ Inf32 y) (h : NaN32 x ∨ NaN32 y) :
    (fn l t).run x y = two (nansE.eval (env x y)) := by
  rw [run_eq, body]
  have iy := ite_f (p := infE) (q := nansE) fun h => hy ((IR.isInfE_iff (env x y) (v# 0)).1 h)
  by_cases fx : F32.Fin32 x
  · have ny : ¬ F32.Fin32 y :=
      F32.nan_not_fin (h.resolve_left fun h => F32.nan_not_fin h fx)
    rw [ite_t ((IR.isFinE_iff (env x y) (v# 1)).2 fx),
      ite_f (fun h => ny ((IR.isFinE_iff (env x y) (v# 0)).1 h)), iy]
  · rw [ite_f (fun h => fx ((IR.isFinE_iff (env x y) (v# 1)).1 h)),
      ite_f (fun h => hx ((IR.isInfE_iff (env x y) (v# 1)).1 h)), iy]

/-- The context of the real part, and that of the arms. -/
private def env4 (x y : Binary32) : IR.Env [.f64, .f64, .f32, .f32] :=
  .cons (extF y) (.cons (extF (ExecFloat.Binary.abs x)) (env x y))

private def env5 (R : Binary32) (x y : Binary32) : IR.Env [.f32, .f64, .f64, .f32, .f32] :=
  .cons R (env4 x y)

/-- `±1/4`. -/
def quarter (x : Binary32) : Binary64 :=
  if decide (x < (ExecFloat.Binary.ofNatBits 0 : Binary32)) = true then d64 0xbfd0000000000000
    else d64 0x3fd0000000000000

/-- The real part off the poles. -/
def reR (l : Binary64 → Binary64) (x y : Binary32) : Binary32 :=
  rndF (reF l (extF (ExecFloat.Binary.abs x)) (extF y) * quarter x)

/-- The imaginary part for `y ≠ 0`. -/
def imR (t : Binary64 → Binary64 → Binary64) (x y : Binary32) : Binary32 :=
  rndF (angF t (extF (ExecFloat.Binary.abs x)) (extF y) * d64 0x3fe0000000000000)

private theorem let_eval {nm : String} {Γ : List IR.Ty} {s t : IR.Ty} (e : IR.Exp Γ s)
    (b : IR.Exp (s :: Γ) t) (ρ : IR.Env Γ) :
    (IR.Exp.let_ nm e b).eval ρ = b.eval (.cons (e.eval ρ) ρ) := rfl

private theorem re_eval : (reE l.fn).eval (env4 x y) = reR l.fn.run x y := by
  rw [reE, note_eval, let_eval]; rfl

private theorem main_eval : (mainE l.fn t.fn).eval (env x y) =
    (armsE t.fn).eval (env5 (reR l.fn.run x y) x y) := by
  rw [← re_eval, mainE, let_eval, let_eval, let_eval]; rfl

private theorem im_eval (R : Binary32) :
    (imE t.fn).eval (env5 R x y) = imR t.fn.run x y := rfl

private theorem lt1_eval (R : Binary32) :
    (IR.Exp.lt64 (v# 2) (.f64 0x3ff0000000000000)).eval (env5 R x y) =
      decide (extF (ExecFloat.Binary.abs x) < d64 0x3ff0000000000000) := rfl

private theorem gt1_eval (R : Binary32) :
    (IR.Exp.lt64 (.f64 0x3ff0000000000000) (v# 2)).eval (env5 R x y) =
      decide (d64 0x3ff0000000000000 < extF (ExecFloat.Binary.abs x)) := rfl

private theorem one_spec : Fin64 (d64 0x3ff0000000000000) ∧ F64.val (d64 0x3ff0000000000000) = 1 := by
  have := F64.of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  exact ⟨this.1, this.2.trans (by norm_num)⟩

private theorem abs_spec (hx : F32.Fin32 x) : Fin64 (extF (ExecFloat.Binary.abs x)) ∧
    F64.val (extF (ExecFloat.Binary.abs x)) = |F32.val x| := by
  have h := F64.ext_spec (F32.abs_fin hx)
  rwa [F32.val_abs hx] at h

private theorem lt1_iff (hx : F32.Fin32 x) (R : Binary32) :
    (IR.Exp.lt64 (v# 2) (.f64 0x3ff0000000000000)).eval (env5 R x y) = true ↔ |F32.val x| < 1 := by
  rw [lt1_eval, decide_eq_true_iff, F64.lt_iff (abs_spec hx).1 one_spec.1, (abs_spec hx).2,
    one_spec.2]

private theorem gt1_iff (hx : F32.Fin32 x) (R : Binary32) :
    (IR.Exp.lt64 (.f64 0x3ff0000000000000) (v# 2)).eval (env5 R x y) = true ↔ 1 < |F32.val x| := by
  rw [gt1_eval, decide_eq_true_iff, F64.lt_iff one_spec.1 (abs_spec hx).1, (abs_spec hx).2,
    one_spec.2]

private theorem zy_iff (R : Binary32) : (IR.isZeroE (v# 3)).eval (env5 R x y) = true ↔
    F32.Fin32 y ∧ F32.val y = 0 := IR.isZeroE_iff (env5 R x y) (v# 3)

/-- The real part with the zero `x` kept. -/
private theorem oz_eval (hx : F32.Fin32 x) (R : Binary32) :
    (F32.val x = 0 → (IR.Exp.ite (IR.isZeroE (v# 4)) (v# 4) (v# 0)).eval (env5 R x y) = x) ∧
      (F32.val x ≠ 0 → (IR.Exp.ite (IR.isZeroE (v# 4)) (v# 4) (v# 0)).eval (env5 R x y) = R) :=
  ⟨fun h => ite_t ((IR.isZeroE_iff (env5 R x y) (v# 4)).2 ⟨hx, h⟩),
    fun h => ite_f (fun h' => h ((IR.isZeroE_iff (env5 R x y) (v# 4)).1 h').2)⟩

/-- `y ≠ 0`. -/
private theorem run_gen (hx : F32.Fin32 x) (hy : F32.Fin32 y) (h : F32.val y ≠ 0) :
    ((fn l t).run x y).2 = imR t.fn.run x y ∧
      (F32.val x = 0 → ((fn l t).run x y).1 = x) ∧
      (F32.val x ≠ 0 → ((fn l t).run x y).1 = reR l.fn.run x y) := by
  rw [run_main hx hy, main_eval, armsE, note_eval,
    ite_f (fun h' => h ((zy_iff _).1 h').2), pair_eval,
    im_eval]
  exact ⟨rfl, oz_eval hx _⟩

/-- `y = 0`, `|x| < 1`. -/
private theorem run_in (hx : F32.Fin32 x) (hy : F32.Fin32 y) (h : F32.val y = 0)
    (h1 : |F32.val x| < 1) : ((fn l t).run x y).2 = y ∧
      (F32.val x = 0 → ((fn l t).run x y).1 = x) ∧
      (F32.val x ≠ 0 → ((fn l t).run x y).1 = reR l.fn.run x y) := by
  rw [run_main hx hy, main_eval, armsE, note_eval, ite_t ((zy_iff _).2 ⟨hy, h⟩),
    ite_t ((lt1_iff hx _).2 h1), pair_eval]
  exact ⟨rfl, oz_eval hx _⟩

private theorem run_cut (hx : F32.Fin32 x) (hy : F32.Fin32 y) (h : F32.val y = 0)
    (h1 : 1 < |F32.val x|) : ((fn l t).run x y).2 = (halfE (v# 0)).eval (env x y) ∧
      ((fn l t).run x y).1 = reR l.fn.run x y := by
  rw [run_main hx hy, main_eval, armsE, note_eval, ite_t ((zy_iff _).2 ⟨hy, h⟩),
    ite_f (fun h' => absurd ((lt1_iff hx _).1 h') (not_lt.2 h1.le)), ite_t ((gt1_iff hx _).2 h1),
    note_eval, pair_eval]
  exact ⟨rfl, rfl⟩

private theorem run_pole (hx : F32.Fin32 x) (hy : F32.Fin32 y) (h : F32.val y = 0)
    (h1 : |F32.val x| = 1) : ((fn l t).run x y).2 = y ∧
      ((fn l t).run x y).1 = if decide (x < (ExecFloat.Binary.ofNatBits 0 : Binary32)) = true
        then ExecFloat.Binary.ofNatBits 0xff800000 else ExecFloat.Binary.ofNatBits 0x7f800000 := by
  rw [run_main hx hy, main_eval, armsE, note_eval, ite_t ((zy_iff _).2 ⟨hy, h⟩),
    ite_f (fun h' => absurd ((lt1_iff hx _).1 h') (not_lt.2 h1.ge)),
    ite_f (fun h' => absurd ((gt1_iff hx _).1 h') (not_lt.2 h1.le)), note_eval, pair_eval]
  exact ⟨rfl, rfl⟩

end

/-! ## The values -/

private theorem zero_spec : F32.Fin32 (ExecFloat.Binary.ofNatBits 0 : Binary32) ∧
    F32.val (ExecFloat.Binary.ofNatBits 0 : Binary32) = 0 := by
  have := F32.of_decodes (w := 0) (q := 0) (by decide +kernel); exact_mod_cast this

private theorem lt0 {x : Binary32} (hx : F32.Fin32 x) :
    decide (x < (ExecFloat.Binary.ofNatBits 0 : Binary32)) = decide (F32.val x < 0) := by
  rw [decide_eq_decide, F32.lt_iff hx zero_spec.1, zero_spec.2]

private theorem quarter_spec {x : Binary32} (hx : F32.Fin32 x) : Fin64 (quarter x) ∧
    F64.val (quarter x) = (if F32.val x < 0 then -1 else 1) / 4 := by
  have a := F64.of_decodes (w := 0xbfd0000000000000) (q := -1 / 4) (by decide +kernel)
  have b := F64.of_decodes (w := 0x3fd0000000000000) (q := 1 / 4) (by decide +kernel)
  unfold quarter; rw [lt0 hx]
  by_cases h : F32.val x < 0
  · rw [ite_eq_left (decide_eq_true h), ite_eq_left h]
    exact ⟨a.1, a.2.trans (by norm_num)⟩
  · rw [ite_eq_right (by simpa using h), ite_eq_right h]
    exact ⟨b.1, b.2.trans (by norm_num)⟩

private theorem dom {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y)
    (h : ¬ (|F32.val x| = 1 ∧ F32.val y = 0)) :
    Dom (extF (ExecFloat.Binary.abs x)) (extF y) := by
  obtain ⟨fa, va⟩ := abs_spec hx
  obtain ⟨fy, vy⟩ := F64.ext_spec hy
  have big : ∀ {z : Binary32}, F32.Fin32 z → |F32.val z| ≤ 2 ^ (200 : ℤ) := fun {z} hz => by
    by_cases h0 : F32.val z = 0
    · rw [h0, abs_zero]; positivity
    · exact (mag32 hz h0).2.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  refine ⟨fa, fy, va ▸ abs_nonneg _, va ▸ big hx, vy ▸ big hy, ?_⟩
  rw [va, vy]
  by_cases h1 : |F32.val x| = 1
  · exact .inr ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans
      (mag32 hy fun h0 => h ⟨h1, h0⟩).1)
  · exact .inl h1

private theorem fin_close {w : Binary64} {v k j : ℝ}
    (h : Fin64 w ∧ |F64.val w - v| ≤ k * 2 ^ (-53 : ℤ) * |v| + j * 2 ^ (-1074 : ℤ))
    (hk : k ≤ 8) (hj : j ≤ 4) : Close32 (rndF w) v 0 := by
  refine close32_rnd h.1 (h.2.trans (add_le_add (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) ?_))
  · exact (mul_le_mul_of_nonneg_right hk (by positivity)).trans (by norm_num)
  · refine (mul_le_mul_of_nonneg_right hj (by positivity)).trans ?_
    rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private theorem re_close {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y)
    (h : ¬ (|F32.val x| = 1 ∧ F32.val y = 0)) :
    Close32 (reR l.fn.run x y) (atanhC (c32 (x, y))).re 0 := by
  have q := quarter_spec hx
  have := reW_ok l.sound (dom hx hy h) q.1 (abs_spec hx).2.symm q.2
  rw [(F64.ext_spec hy).2] at this
  exact fin_close this (by norm_num) (by norm_num)

private theorem im_close {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y)
    (h : F32.val y ≠ 0) : Close32 (imR t.fn.run x y) (atanhC (c32 (x, y))).im 0 := by
  have hy' := (F64.ext_spec hy).2
  have := imW_ok t.sound (dom hx hy fun h' => h h'.2) (by rwa [hy']) (abs_spec hx).2.symm
  rw [hy'] at this
  exact fin_close this (by norm_num) (by norm_num)

private theorem close_exact {z : Binary32} {v : ℝ} (hz : F32.Fin32 z) (h : F32.val z = v) :
    Close32 z v 0 :=
  .inl ⟨hz, by rw [h, sub_self, abs_zero, zpow_zero, one_mul]; exact ulp32_nonneg _⟩

private theorem half_close {Γ : List IR.Ty} (a : IR.Exp Γ .f32) (ρ : IR.Env Γ) :
    Close32 ((halfE a).eval ρ) (halfPi32 (a.eval ρ)) 0 := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  have hs := IR.isNegE_iff ρ a
  have key : ∀ {w : ℕ} {v : ℝ}, F32.Fin32 (ExecFloat.Binary.ofNatBits w : Binary32) →
      |F32.val (ExecFloat.Binary.ofNatBits w : Binary32) - v| ≤ 2 ^ (-24 : ℤ) → 1 ≤ |v| →
      Close32 (ExecFloat.Binary.ofNatBits w) v 0 := fun {w v} hf h hv => .inl ⟨hf, by
    rw [zpow_zero, one_mul]
    refine h.trans (le_trans ?_ (ulp32_ge_rel v))
    exact le_mul_of_one_le_right (by positivity) hv⟩
  unfold halfPi32
  by_cases h : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits (a.eval ρ)
  · have b := F32.of_decodes (w := 0xbfc90fdb) (q := -13176795 / 8388608) (by decide +kernel)
    rw [ite_eq_left h, halfE, ite_t (hs.2 h)]
    refine key b.1 ?_ ?_
    · rw [b.2, abs_le]; push_cast; constructor <;> norm_num <;> linarith only [h1, h2]
    · rw [abs_neg, abs_of_pos (by linarith only [h1])]; linarith only [h1]
  · have b := F32.of_decodes (w := 0x3fc90fdb) (q := 13176795 / 8388608) (by decide +kernel)
    rw [ite_eq_right h, halfE, ite_f (fun h' => h (hs.1 h'))]
    refine key b.1 ?_ ?_
    · rw [b.2, abs_le]; push_cast; constructor <;> norm_num <;> linarith only [h1, h2]
    · rw [abs_of_pos (by linarith only [h1])]; linarith only [h1]

private theorem nan_word : NaN32 (ExecFloat.Binary.ofNatBits 0x7fc00000) := by
  unfold NaN32; decide

private theorem re_zero {x : ℝ} (h : x = 0) (y : ℝ) : (atanhC ⟨x, y⟩).re = 0 := by
  rw [atanhC_re (by rw [h, abs_zero]; exact fun h => zero_ne_one h.1), reA, qA, h]; simp

/-- The real part off the poles, `x = 0` included. -/
private theorem re_all {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y)
    (h : ¬ (|F32.val x| = 1 ∧ F32.val y = 0)) {r : Binary32}
    (hr : (F32.val x = 0 → r = x) ∧ (F32.val x ≠ 0 → r = reR l.fn.run x y)) :
    Close32 r (atanhC (c32 (x, y))).re 0 := by
  by_cases h0 : F32.val x = 0
  · rw [hr.1 h0]; exact close_exact hx (h0.trans (re_zero h0 _).symm)
  · rw [hr.2 h0]; exact re_close l hx hy h

/-- **`mathri_catanhf_pe0`**: each part within one ulp, and the special values. -/
theorem fn_spec : Spec32 (fn l t).run 0 where
  main x y hx hy h := by
    by_cases h0 : F32.val y = 0
    · have h1 : |F32.val x| < 1 := by by_contra h1; exact h ⟨not_lt.1 h1, h0⟩
      obtain ⟨r2, r1⟩ := run_in (l := l) (t := t) hx hy h0 h1
      refine ⟨re_all l hx hy (fun h' => h1.ne h'.1) r1, ?_⟩
      rw [r2]
      refine close_exact hy ?_
      rw [c32]; simp only [h0]; exact (atanhC_im_zero h1).symm
    · obtain ⟨r2, r1⟩ := run_gen (l := l) (t := t) hx hy h0
      exact ⟨re_all l hx hy (fun h' => h0 h'.2) r1, by rw [r2]; exact im_close t hx hy h0⟩
  cut x y hx hy h1 h0 := by
    obtain ⟨r2, r1⟩ := run_cut (l := l) (t := t) hx hy h0 h1
    rw [r1, r2]
    exact ⟨re_close l hx hy fun h => h1.ne' h.1, half_close _ _⟩
  pole x y hx hy h1 h0 := by
    obtain ⟨r2, r1⟩ := run_pole (l := l) (t := t) hx hy h0 h1
    refine ⟨?_, r2⟩
    rw [r1, lt0 hx, infOf32]
    by_cases h : F32.val x < 0
    · rw [ite_eq_left (decide_eq_true h), ite_eq_left h]
    · rw [ite_eq_right (by simpa using h), ite_eq_right h]
  zeroRe x y hx h := by
    by_cases hy : F32.Fin32 y
    · by_cases h0 : F32.val y = 0
      · exact (run_in hx hy h0 (by rw [h, abs_zero]; exact zero_lt_one)).2.1 h
      · exact (run_gen hx hy h0).2.1 h
    · by_cases hi : Inf32 y
      · rw [run_inf (.inr hi), infE, note_eval, pair_eval]
        have hz := F32.word_zero hx h
        have hlt := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
        have hlt' : ExecFloat.Binary.toNatBits x < 2 ^ 32 := hlt
        by_cases hs : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x
        · refine (ite_t ((IR.isNegE_iff (env x y) (v# 1)).2 hs)).trans ?_
          have : ExecFloat.Binary.toNatBits x = 0x80000000 := by omega
          rw [← ExecFloat.Binary.ofNatBits_toNatBits x, this]; rfl
        · refine (ite_f (fun h => hs ((IR.isNegE_iff (env x y) (v# 1)).1 h))).trans ?_
          have : ExecFloat.Binary.toNatBits x = 0 := by omega
          rw [← ExecFloat.Binary.ofNatBits_toNatBits x, this]; rfl
      · have hn : NaN32 y := by
          rcases IR.class32 y with h | h | h | h
          · exact absurd h hy
          · exact absurd (.inl h) hi
          · exact absurd (.inr h) hi
          · exact h
        rw [run_nan (fun h => inf_not_fin h hx) hi (.inr hn), nansE, note_eval, pair_eval]
        exact ite_t ((IR.isZeroE_iff (env x y) (v# 1)).2 ⟨hx, h⟩)
  zeroIm x y hx hy h1 h0 := by
    rcases h1.lt_or_eq with h1 | h1
    · exact (run_in hx hy h0 h1).1
    · exact (run_pole hx hy h0 h1).1
  inf x y hi := by
    rw [run_inf hi, infE, note_eval, pair_eval]
    refine ⟨?_, fun hn => ?_, fun hn => ?_⟩
    · unfold bitZero32
      by_cases hs : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x
      · rw [ite_eq_left hs]; exact ite_t ((IR.isNegE_iff (env x y) (v# 1)).2 hs)
      · rw [ite_eq_right hs]; exact ite_f (fun h => hs ((IR.isNegE_iff (env x y) (v# 1)).1 h))
    · have e : infIm.eval (env x y) = (halfE (v# 0)).eval (env x y) := by
        by_cases hy : F32.Fin32 y
        · exact ite_t ((IR.isFinE_iff (env x y) (v# 0)).2 hy)
        · refine (ite_f (fun h => hy ((IR.isFinE_iff (env x y) (v# 0)).1 h))).trans
            (ite_t ((IR.isInfE_iff (env x y) (v# 0)).2 ?_))
          rcases IR.class32 y with h | h | h | h
          · exact absurd h hy
          · exact .inl h
          · exact .inr h
          · exact absurd h hn
      change Close32 (infIm.eval (env x y)) _ 0
      rw [e]; exact half_close _ _
    · have hi : ¬ Inf32 y := by
        intro h; revert hn; rcases h with rfl | rfl <;> unfold NaN32 <;> decide
      have e : infIm.eval (env x y) = ExecFloat.Binary.ofNatBits 0x7fc00000 :=
        (ite_f (fun h => F32.nan_not_fin hn ((IR.isFinE_iff (env x y) (v# 0)).1 h))).trans
          (ite_f (fun h => hi ((IR.isInfE_iff (env x y) (v# 0)).1 h)))
      change NaN32 (infIm.eval (env x y))
      rw [e]; exact nan_word
  nan x y hx hy h := by
    rw [run_nan hx hy h, nansE, note_eval, pair_eval]
    refine ⟨fun h => ?_, nan_word⟩
    have e : (IR.Exp.ite (IR.isZeroE (v# 1)) (v# 1) (.f32 0x7fc00000)).eval (env x y) = ExecFloat.Binary.ofNatBits 0x7fc00000 :=
      ite_f (fun h' => h ((IR.isZeroE_iff (env x y) (v# 1)).1 h'))
    change NaN32 ((IR.Exp.ite (IR.isZeroE (v# 1)) (v# 1) (.f32 0x7fc00000)).eval (env x y))
    rw [e]; exact nan_word

/-- `mathri_catanhf_pe0`. -/
def impl : CImpl catanhf := ⟨fn l t, 0, "Mathri.Complex.Atanh.F32.PE0.fn_spec", fn_spec l t⟩

end Mathri.Complex.Atanh.F32.PE0
