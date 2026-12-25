/-
`mathri_catanh_pe4`: both parts of `atanh (x + iy)` within 16 ulp (the proof's bound is 12), on every
pair of binary64 inputs.

From the correctly rounded `log1p`, `atan2`, `log` and `hypot`, with `d = 1 - |x|`:

  `re = ±log1p (4|x| / (d² + y²)) / 4`,  `im = atan2 (2y, d (1 + |x|) - y²) / 2`

(`Mathri.Complex.Atanh.Core`) where no part of the argument reaches `2^200`, and other terms there
and next to the poles (`Mathri.Complex.Atanh.F64.PE4.Core`). The cuts and poles (`y = ±0`, `|x| ≥ 1`),
infinities and NaN are told apart.
-/
module

public import Mathri.Complex.Atanh.Promise
public import Mathri.Complex.Atanh.F64.PE4.Core
import Mathri.F64.Class
import Mathri.F64.Sign
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Complex.Atanh.F64.PE4

open FloatLib.Floats
open Mathri.F64 (Fin64 val d64)

/-! ## The program -/

section
open Mathri.IR

/-- `±π/2` with the sign bit of `a`. -/
def halfE {Γ : List Ty} (a : Exp Γ .f64) : Exp Γ .f64 :=
  .ite (isNeg64E a) (.f64 0xbff921fb54442d18) (.f64 0x3ff921fb54442d18)

/-- `|a|`, up to the sign of a zero. -/
def absE {Γ : List Ty} (a : Exp Γ .f64) : Exp Γ .f64 := .ite (.lt64 a (.f64 0)) (.neg64 a) a

/-- One of two constants by the sign of `a`. -/
def sgnE {Γ : List Ty} (m p : Nat) (a : Exp Γ .f64) : Exp Γ .f64 :=
  .ite (.lt64 a (.f64 0)) (.f64 m) (.f64 p)

/-- A part from `2^200` up; `|x| = 1` and `|y| < 2^-300`; on `a = |x|`, `b = |y|`. -/
def farE {Γ : List Ty} (a b : Exp Γ .f64) : Exp Γ .bool :=
  .ite (.lt64 a (.f64 0x4c70000000000000))
    (.ite (.lt64 b (.f64 0x4c70000000000000)) (.bconst false) (.bconst true)) (.bconst true)
def nearE {Γ : List Ty} (a b : Exp Γ .f64) : Exp Γ .bool :=
  .ite (.lt64 a (.f64 0x3ff0000000000000)) (.bconst false)
    (.ite (.lt64 (.f64 0x3ff0000000000000) a) (.bconst false) (.lt64 b (.f64 0x2d30000000000000)))

/-- The real part, far; the context is `[|y|, |x|, y, x]`. -/
def farReE (h : Fn2D) : Exp [.f64, .f64, .f64, .f64] .f64 :=
  .note (.rem "far: |x| / |z|^2 = (|x| / 4) / h / h with h = |z| / 2") <|
  .let_ "h" (call2 h (.mul64 (v# 3) (.f64 0x3fe0000000000000)) (.mul64 (v# 2) (.f64 0x3fe0000000000000))) <|
  .div64 (.div64 (.mul64 (v# 4) (.f64 0x3fd0000000000000)) (v# 0)) (v# 0)

/-- The real part, near a pole. -/
def nearReE (lg : Fn1D) : Exp [.f64, .f64, .f64, .f64] .f64 :=
  .note (.rem "|x| = 1, |y| tiny: (log 2 - log |y|) / 2 with the sign of x") <|
  .mul64 (.sub64 (.f64 0x3fe62e42fefa39ef) (call1 lg (v# 0)))
    (sgnE 0xbfe0000000000000 0x3fe0000000000000 (v# 3))

/-- The real part elsewhere. -/
def coreReE (l : Fn1D) : Exp [.f64, .f64, .f64, .f64] .f64 :=
  .note (.rem "re = +-log1p(4|x| / (d^2 + y^2)) / 4, d = 1 - |x|") <|
  .let_ "d" (.sub64 (.f64 0x3ff0000000000000) (v# 1)) <|
  .mul64
    (call1 l (.div64 (.mul64 (.f64 0x4010000000000000) (v# 2))
      (.add64 (.mul64 (v# 0) (v# 0)) (.mul64 (v# 3) (v# 3)))))
    (sgnE 0xbfd0000000000000 0x3fd0000000000000 (v# 4))

/-- The real part off the poles. -/
def reE (l lg : Fn1D) (h : Fn2D) : Exp [.f64, .f64, .f64, .f64] .f64 :=
  .ite (farE (v# 1) (v# 0)) (farReE h) (.ite (nearE (v# 1) (v# 0)) (nearReE lg) (coreReE l))

/-- The imaginary part for a nonzero `y`; the context is `[re, |y|, |x|, y, x]`. -/
def coreImE (t : Fn2D) : Exp [.f64, .f64, .f64, .f64, .f64] .f64 :=
  .note (.rem "im = atan2(2|y|, (1 - |x|)(1 + |x|) - y^2) / 2") <|
  .mul64
    (call2 t (.add64 (v# 3) (v# 3))
      (.sub64 (.mul64 (.sub64 (.f64 0x3ff0000000000000) (v# 2))
        (.add64 (.f64 0x3ff0000000000000) (v# 2))) (.mul64 (v# 3) (v# 3))))
    (.f64 0x3fe0000000000000)
def imE (t : Fn2D) : Exp [.f64, .f64, .f64, .f64, .f64] .f64 :=
  .note (.rem "far: +-pi/2; |x| = 1 and |y| tiny: +-pi/4; both with the sign of y") <|
  .ite (farE (v# 2) (v# 1)) (sgnE 0xbff921fb54442d18 0x3ff921fb54442d18 (v# 3))
    (.ite (nearE (v# 2) (v# 1)) (sgnE 0xbfe921fb54442d18 0x3fe921fb54442d18 (v# 3)) (coreImE t))

/-- The result from the real part `v# 0` off the poles, on finite inputs. -/
def armsE (t : Fn2D) : Exp [.f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "y = +-0: the real axis, with the cuts and poles from |x| = 1 on") <|
  .ite (isZero64E (v# 3))
    (.ite (.lt64 (v# 2) (.f64 0x3ff0000000000000))
      (pairE (.ite (isZero64E (v# 4)) (v# 4) (v# 0)) (v# 3))
      (.ite (.lt64 (.f64 0x3ff0000000000000) (v# 2))
        (.note (.rem "the cuts: the imaginary part is half of pi with the sign of y") <|
          pairE (v# 0) (halfE (v# 3)))
        (.note (.rem "the poles x = +-1: a signed infinity, raising divide-by-zero") <|
          pairE (.flag .divByZero (v# 3)
          (.ite (.lt64 (v# 4) (.f64 0)) (.f64 0xfff0000000000000) (.f64 0x7ff0000000000000))) (v# 3))))
    (pairE (.ite (isZero64E (v# 4)) (v# 4) (v# 0)) (imE t))

/-- Both parts on finite inputs. -/
def mainE (l : Fn1D) (t : Fn2D) (lg : Fn1D) (h : Fn2D) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .let_ "ax" (absE (v# 1)) <|
  .let_ "ay" (absE (v# 1)) <|
  .let_ "re" (reE l lg h) (armsE t)

/-- The imaginary part for an infinite `x` or `y`. -/
def infIm : Exp [.f64, .f64] .f64 :=
  .ite (isFin64E (v# 0)) (halfE (v# 0)) <| .ite (isInf64E (v# 0)) (halfE (v# 0)) (.f64 0x7ff8000000000000)

/-- `x` or `y` infinite. -/
def infE : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "x or y infinite: the real part is a zero with the sign of x") <|
  pairE (.ite (isNeg64E (v# 1)) (.f64 0x8000000000000000) (.f64 0))
    infIm

/-- `x` or `y` a NaN, neither infinite. -/
def nansE : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "a NaN part: NaNs, except that a zero real part stays") <|
  pairE (.ite (isZero64E (v# 1)) (v# 1) (.f64 0x7ff8000000000000)) (.f64 0x7ff8000000000000)

/-- `catanh` from `log1p`, `atan2`, `log` and `hypot`. -/
def body (l : Fn1D) (t : Fn2D) (lg : Fn1D) (h : Fn2D) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .ite (isFin64E (v# 1))
    (.ite (isFin64E (v# 0)) (mainE l t lg h) (.ite (isInf64E (v# 0)) infE nansE))
    (.ite (isInf64E (v# 1)) infE (.ite (isInf64E (v# 0)) infE nansE))

end

variable (l : Log1p.CertifiedLog1pCR) (t : Atan2.CertifiedAtan2CR)
  (lg : Log.CertifiedLogCR) (hh : Hypot.CertifiedHypotCR)

/-- The program. -/
def fn : IR.Fn2DI := ⟨"mathri_catanh_pe4", body l.fn t.fn lg.fn hh.fn⟩

/-! ## The program, arm by arm -/

section
variable {l t lg hh} {x y : Binary64}

/-- The arguments, as the body sees them. -/
def env (x y : Binary64) : IR.Env [.f64, .f64] := .cons y (.cons x .nil)

private theorem ite_t {Γ : List IR.Ty} {t : IR.Ty} {b : IR.Exp Γ .bool} {p q : IR.Exp Γ t}
    {ρ : IR.Env Γ} (h : b.eval ρ = true) : (IR.Exp.ite b p q).eval ρ = p.eval ρ := ite_eq_left h

private theorem ite_f {Γ : List IR.Ty} {t : IR.Ty} {b : IR.Exp Γ .bool} {p q : IR.Exp Γ t}
    {ρ : IR.Env Γ} (h : ¬ b.eval ρ = true) : (IR.Exp.ite b p q).eval ρ = q.eval ρ := ite_eq_right h

/-- A pair of a body's results. -/
private def two (r : Binary64 × Binary64 × Unit) : Binary64 × Binary64 := (r.1, r.2.1)

private theorem note_eval {Γ : List IR.Ty} {t : IR.Ty} (n : IR.Note) (e : IR.Exp Γ t) (ρ : IR.Env Γ) :
    (IR.Exp.note n e).eval ρ = e.eval ρ := rfl

private theorem run_eq : (fn l t lg hh).run x y = two ((body l.fn t.fn lg.fn hh.fn).eval (env x y)) := rfl

private theorem pair_eval {Γ : List IR.Ty} (a b : IR.Exp Γ .f64) (ρ : IR.Env Γ) :
    two ((IR.pairE a b).eval ρ) = (a.eval ρ, b.eval ρ) := rfl

private theorem inf_not_fin (hx : Inf64 x) : ¬ Fin64 x := by
  rcases hx with rfl | rfl <;> decide

private theorem run_main (hx : Fin64 x) (hy : Fin64 y) :
    (fn l t lg hh).run x y = two ((mainE l.fn t.fn lg.fn hh.fn).eval (env x y)) := by
  rw [run_eq, body, ite_t ((IR.isFin64E_iff (env x y) (v# 1)).2 hx),
    ite_t ((IR.isFin64E_iff (env x y) (v# 0)).2 hy)]

private theorem run_inf (h : Inf64 x ∨ Inf64 y) :
    (fn l t lg hh).run x y = two (infE.eval (env x y)) := by
  rw [run_eq, body]
  by_cases hx : Fin64 x
  · have hy : Inf64 y := h.resolve_left fun h => inf_not_fin h hx
    rw [ite_t ((IR.isFin64E_iff (env x y) (v# 1)).2 hx),
      ite_f (fun h => inf_not_fin hy ((IR.isFin64E_iff (env x y) (v# 0)).1 h)),
      ite_t ((IR.isInf64E_iff (env x y) (v# 0)).2 hy)]
  · rw [ite_f (fun h => hx ((IR.isFin64E_iff (env x y) (v# 1)).1 h))]
    by_cases hi : Inf64 x
    · rw [ite_t ((IR.isInf64E_iff (env x y) (v# 1)).2 hi)]
    · rw [ite_f (fun h => hi ((IR.isInf64E_iff (env x y) (v# 1)).1 h)),
        ite_t ((IR.isInf64E_iff (env x y) (v# 0)).2 (h.resolve_left hi))]

private theorem run_nan (hx : ¬ Inf64 x) (hy : ¬ Inf64 y) (h : NaN64 x ∨ NaN64 y) :
    (fn l t lg hh).run x y = two (nansE.eval (env x y)) := by
  rw [run_eq, body]
  have iy := ite_f (p := infE) (q := nansE) fun h => hy ((IR.isInf64E_iff (env x y) (v# 0)).1 h)
  by_cases fx : Fin64 x
  · have ny : ¬ Fin64 y :=
      F64.nan_not_fin (h.resolve_left fun h => F64.nan_not_fin h fx)
    rw [ite_t ((IR.isFin64E_iff (env x y) (v# 1)).2 fx),
      ite_f (fun h => ny ((IR.isFin64E_iff (env x y) (v# 0)).1 h)), iy]
  · rw [ite_f (fun h => fx ((IR.isFin64E_iff (env x y) (v# 1)).1 h)),
      ite_f (fun h => hx ((IR.isInf64E_iff (env x y) (v# 1)).1 h)), iy]

/-- The context of the real part, and that of the arms. -/
private def env4 (x y : Binary64) : IR.Env [.f64, .f64, .f64, .f64] :=
  .cons (aF y) (.cons (aF x) (env x y))

private def env5 (R : Binary64) (x y : Binary64) : IR.Env [.f64, .f64, .f64, .f64, .f64] :=
  .cons R (env4 x y)

private theorem let_eval {nm : String} {Γ : List IR.Ty} {s t : IR.Ty} (e : IR.Exp Γ s)
    (b : IR.Exp (s :: Γ) t) (ρ : IR.Env Γ) :
    (IR.Exp.let_ nm e b).eval ρ = b.eval (.cons (e.eval ρ) ρ) := rfl

private theorem far_eval : (farE (v# 1) (v# 0)).eval (env4 x y) = far (aF x) (aF y) := rfl

private theorem near_eval : (nearE (v# 1) (v# 0)).eval (env4 x y) = near (aF x) (aF y) := rfl

private theorem far_eval' (R : Binary64) :
    (farE (v# 2) (v# 1)).eval (env5 R x y) = far (aF x) (aF y) := rfl

private theorem near_eval' (R : Binary64) :
    (nearE (v# 2) (v# 1)).eval (env5 R x y) = near (aF x) (aF y) := rfl

private theorem ite_ev {Γ : List IR.Ty} {t : IR.Ty} (b : IR.Exp Γ .bool) (p q : IR.Exp Γ t)
    (ρ : IR.Env Γ) : (IR.Exp.ite b p q).eval ρ = if b.eval ρ = true then p.eval ρ else q.eval ρ :=
  rfl

private theorem farRe_eval : (farReE hh.fn).eval (env4 x y) = farRe hh.fn.run x y := by
  rw [farReE, note_eval, let_eval]; rfl

private theorem nearRe_eval : (nearReE lg.fn).eval (env4 x y) = nearRe lg.fn.run x y := rfl

private theorem coreRe_eval : (coreReE l.fn).eval (env4 x y) =
    reF l.fn.run (aF x) y * sgnW 0xbfd0000000000000 0x3fd0000000000000 x := by
  rw [coreReE, note_eval, let_eval]; rfl

private theorem re_eval : (reE l.fn lg.fn hh.fn).eval (env4 x y) =
    reR l.fn.run lg.fn.run hh.fn.run x y := by
  rw [reE, ite_ev, ite_ev, far_eval, near_eval, farRe_eval, nearRe_eval, coreRe_eval, reR]

private theorem main_eval : (mainE l.fn t.fn lg.fn hh.fn).eval (env x y) =
    (armsE t.fn).eval (env5 (reR l.fn.run lg.fn.run hh.fn.run x y) x y) := by
  rw [← re_eval, mainE, let_eval, let_eval, let_eval]; rfl

private theorem sg_eval (R : Binary64) (m p : ℕ) :
    (sgnE m p (v# 3)).eval (env5 R x y) = sgnW m p y := rfl

private theorem coreIm_eval (R : Binary64) : (coreImE t.fn).eval (env5 R x y) =
    angF t.fn.run (aF x) y * d64 0x3fe0000000000000 := rfl

private theorem im_eval (R : Binary64) :
    (imE t.fn).eval (env5 R x y) = imR t.fn.run x y := by
  rw [imE, note_eval, ite_ev, ite_ev, far_eval', near_eval', sg_eval, sg_eval, coreIm_eval, imR]

private theorem lt1_iff (hx : Fin64 x) (R : Binary64) :
    (IR.Exp.lt64 (v# 2) (.f64 0x3ff0000000000000)).eval (env5 R x y) = true ↔ |val x| < 1 :=
  lt_one_iff hx

private theorem gt1_iff (hx : Fin64 x) (R : Binary64) :
    (IR.Exp.lt64 (.f64 0x3ff0000000000000) (v# 2)).eval (env5 R x y) = true ↔ 1 < |val x| :=
  gt_one_iff hx

private theorem zy_iff (R : Binary64) : (IR.isZero64E (v# 3)).eval (env5 R x y) = true ↔
    Fin64 y ∧ val y = 0 := IR.isZero64E_iff (env5 R x y) (v# 3)

/-- The real part with the zero `x` kept. -/
private theorem oz_eval (hx : Fin64 x) (R : Binary64) :
    (val x = 0 → (IR.Exp.ite (IR.isZero64E (v# 4)) (v# 4) (v# 0)).eval (env5 R x y) = x) ∧
      (val x ≠ 0 → (IR.Exp.ite (IR.isZero64E (v# 4)) (v# 4) (v# 0)).eval (env5 R x y) = R) :=
  ⟨fun h => ite_t ((IR.isZero64E_iff (env5 R x y) (v# 4)).2 ⟨hx, h⟩),
    fun h => ite_f (fun h' => h ((IR.isZero64E_iff (env5 R x y) (v# 4)).1 h').2)⟩

/-- `y ≠ 0`. -/
private theorem run_gen (hx : Fin64 x) (hy : Fin64 y) (h : val y ≠ 0) :
    ((fn l t lg hh).run x y).2 = imR t.fn.run x y ∧
      (val x = 0 → ((fn l t lg hh).run x y).1 = x) ∧
      (val x ≠ 0 → ((fn l t lg hh).run x y).1 = reR l.fn.run lg.fn.run hh.fn.run x y) := by
  rw [run_main hx hy, main_eval, armsE, note_eval,
    ite_f (fun h' => h ((zy_iff _).1 h').2), pair_eval,
    im_eval]
  exact ⟨rfl, oz_eval hx _⟩

/-- `y = 0`, `|x| < 1`. -/
private theorem run_in (hx : Fin64 x) (hy : Fin64 y) (h : val y = 0)
    (h1 : |val x| < 1) : ((fn l t lg hh).run x y).2 = y ∧
      (val x = 0 → ((fn l t lg hh).run x y).1 = x) ∧
      (val x ≠ 0 → ((fn l t lg hh).run x y).1 = reR l.fn.run lg.fn.run hh.fn.run x y) := by
  rw [run_main hx hy, main_eval, armsE, note_eval, ite_t ((zy_iff _).2 ⟨hy, h⟩),
    ite_t ((lt1_iff hx _).2 h1), pair_eval]
  exact ⟨rfl, oz_eval hx _⟩

private theorem run_cut (hx : Fin64 x) (hy : Fin64 y) (h : val y = 0)
    (h1 : 1 < |val x|) : ((fn l t lg hh).run x y).2 = (halfE (v# 0)).eval (env x y) ∧
      ((fn l t lg hh).run x y).1 = reR l.fn.run lg.fn.run hh.fn.run x y := by
  rw [run_main hx hy, main_eval, armsE, note_eval, ite_t ((zy_iff _).2 ⟨hy, h⟩),
    ite_f (fun h' => absurd ((lt1_iff hx _).1 h') (not_lt.2 h1.le)), ite_t ((gt1_iff hx _).2 h1),
    note_eval, pair_eval]
  exact ⟨rfl, rfl⟩

private theorem run_pole (hx : Fin64 x) (hy : Fin64 y) (h : val y = 0)
    (h1 : |val x| = 1) : ((fn l t lg hh).run x y).2 = y ∧
      ((fn l t lg hh).run x y).1 = if decide (x < (d64 0 : Binary64)) = true
        then ExecFloat.Binary.ofNatBits 0xfff0000000000000 else ExecFloat.Binary.ofNatBits 0x7ff0000000000000 := by
  rw [run_main hx hy, main_eval, armsE, note_eval, ite_t ((zy_iff _).2 ⟨hy, h⟩),
    ite_f (fun h' => absurd ((lt1_iff hx _).1 h') (not_lt.2 h1.ge)),
    ite_f (fun h' => absurd ((gt1_iff hx _).1 h') (not_lt.2 h1.le)), note_eval, pair_eval]
  exact ⟨rfl, rfl⟩

end

/-! ## The values -/

private theorem lt0 {x : Binary64} (hx : Fin64 x) :
    decide (x < (d64 0 : Binary64)) = decide (val x < 0) := by
  rw [decide_eq_decide, F64.lt_iff hx zero_spec.1, zero_spec.2]

private theorem close_exact {z : Binary64} {v : ℝ} (hz : Fin64 z) (h : val z = v) :
    F64.Close64 z v 4 :=
  .inl ⟨hz, by rw [h, sub_self, abs_zero]; exact mul_nonneg (by positivity) (ulp64_nonneg _)⟩

private theorem half_close {Γ : List IR.Ty} (a : IR.Exp Γ .f64) (ρ : IR.Env Γ) :
    F64.Close64 ((halfE a).eval ρ) (halfPi64 (a.eval ρ)) 4 := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  have hs := IR.isNeg64E_iff ρ a
  have key : ∀ {w : ℕ} {v : ℝ}, Fin64 (ExecFloat.Binary.ofNatBits w : Binary64) →
      |val (ExecFloat.Binary.ofNatBits w : Binary64) - v| ≤ 2 ^ (-53 : ℤ) → 1 ≤ |v| →
      F64.Close64 (ExecFloat.Binary.ofNatBits w) v 4 := fun {w v} hf h hv => .inl ⟨hf, by
    refine (h.trans (le_trans ?_ (F64.ulp_ge v))).trans
      (le_mul_of_one_le_left (ulp64_nonneg _) (by norm_num))
    exact le_mul_of_one_le_right (by positivity) hv⟩
  unfold halfPi64
  by_cases h : 2 ^ 63 ≤ ExecFloat.Binary.toNatBits (a.eval ρ)
  · have b := F64.of_decodes (w := 0xbff921fb54442d18) (q := -884279719003555 / 562949953421312) (by decide +kernel)
    rw [ite_eq_left h, halfE, ite_t (hs.2 h)]
    refine key b.1 ?_ ?_
    · rw [b.2, abs_le]; push_cast; constructor <;> norm_num <;> linarith only [h1, h2]
    · rw [abs_neg, abs_of_pos (by linarith only [h1])]; linarith only [h1]
  · have b := F64.of_decodes (w := 0x3ff921fb54442d18) (q := 884279719003555 / 562949953421312) (by decide +kernel)
    rw [ite_eq_right h, halfE, ite_f (fun h' => h (hs.1 h'))]
    refine key b.1 ?_ ?_
    · rw [b.2, abs_le]; push_cast; constructor <;> norm_num <;> linarith only [h1, h2]
    · rw [abs_of_pos (by linarith only [h1])]; linarith only [h1]

private theorem nan_word : NaN64 (ExecFloat.Binary.ofNatBits 0x7ff8000000000000) := by
  unfold NaN64; decide

private theorem re_zero {x : ℝ} (h : x = 0) (y : ℝ) : (atanhC ⟨x, y⟩).re = 0 := by
  rw [atanhC_re (by rw [h, abs_zero]; exact fun h => zero_ne_one h.1), reA, qA, h]; simp

/-- The real part off the poles, `x = 0` included. -/
private theorem re_all {x y : Binary64} (hx : Fin64 x) (hy : Fin64 y)
    (hp : ¬ (|val x| = 1 ∧ val y = 0)) {r : Binary64}
    (hr : (val x = 0 → r = x) ∧ (val x ≠ 0 → r = reR l.fn.run lg.fn.run hh.fn.run x y)) :
    F64.Close64 r (atanhC (c64 (x, y))).re 4 := by
  by_cases h0 : val x = 0
  · rw [hr.1 h0]; exact close_exact hx (h0.trans (re_zero h0 _).symm)
  · rw [hr.2 h0]; exact re_close l.sound lg.sound hh.sound hx hy hp

/-- **`mathri_catanh_pe4`**: each part within 16 ulp, and the special values. -/
theorem fn_spec : Spec64 (fn l t lg hh).run 4 where
  main x y hx hy hc := by
    by_cases h0 : val y = 0
    · have h1 : |val x| < 1 := by by_contra h1; exact hc ⟨not_lt.1 h1, h0⟩
      obtain ⟨r2, r1⟩ := run_in (l := l) (t := t) (lg := lg) (hh := hh) hx hy h0 h1
      refine ⟨re_all l lg hh hx hy (fun h' => h1.ne h'.1) r1, ?_⟩
      rw [r2]
      refine close_exact hy ?_
      rw [c64]; simp only [h0]; exact (atanhC_im_zero h1).symm
    · obtain ⟨r2, r1⟩ := run_gen (l := l) (t := t) (lg := lg) (hh := hh) hx hy h0
      exact ⟨re_all l lg hh hx hy (fun h' => h0 h'.2) r1, by rw [r2]; exact im_close t.sound hx hy h0⟩
  cut x y hx hy h1 h0 := by
    obtain ⟨r2, r1⟩ := run_cut (l := l) (t := t) (lg := lg) (hh := hh) hx hy h0 h1
    rw [r1, r2]
    exact ⟨re_close l.sound lg.sound hh.sound hx hy fun h => h1.ne' h.1, half_close _ _⟩
  pole x y hx hy h1 h0 := by
    obtain ⟨r2, r1⟩ := run_pole (l := l) (t := t) (lg := lg) (hh := hh) hx hy h0 h1
    refine ⟨?_, r2⟩
    rw [r1, lt0 hx, F64.infOf64]
    by_cases h : val x < 0
    · rw [ite_eq_left (decide_eq_true h), ite_eq_left h]
    · rw [ite_eq_right (by simpa using h), ite_eq_right h]
  zeroRe x y hx h := by
    by_cases hy : Fin64 y
    · by_cases h0 : val y = 0
      · exact (run_in hx hy h0 (by rw [h, abs_zero]; exact zero_lt_one)).2.1 h
      · exact (run_gen hx hy h0).2.1 h
    · by_cases hi : Inf64 y
      · rw [run_inf (.inr hi), infE, note_eval, pair_eval]
        have hz := F64.word_zero hx h
        have hlt := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
        have hlt' : ExecFloat.Binary.toNatBits x < 2 ^ 64 := hlt
        by_cases hs : 2 ^ 63 ≤ ExecFloat.Binary.toNatBits x
        · refine (ite_t ((IR.isNeg64E_iff (env x y) (v# 1)).2 hs)).trans ?_
          have : ExecFloat.Binary.toNatBits x = 0x8000000000000000 := by omega
          rw [← ExecFloat.Binary.ofNatBits_toNatBits x, this]; rfl
        · refine (ite_f (fun h => hs ((IR.isNeg64E_iff (env x y) (v# 1)).1 h))).trans ?_
          have : ExecFloat.Binary.toNatBits x = 0 := by omega
          rw [← ExecFloat.Binary.ofNatBits_toNatBits x, this]; rfl
      · have hn : NaN64 y := by
          rcases IR.class64 y with h | h | h | h
          · exact absurd h hy
          · exact absurd (.inl h) hi
          · exact absurd (.inr h) hi
          · exact h
        rw [run_nan (fun h => inf_not_fin h hx) hi (.inr hn), nansE, note_eval, pair_eval]
        exact ite_t ((IR.isZero64E_iff (env x y) (v# 1)).2 ⟨hx, h⟩)
  zeroIm x y hx hy h1 h0 := by
    rcases h1.lt_or_eq with h1 | h1
    · exact (run_in hx hy h0 h1).1
    · exact (run_pole hx hy h0 h1).1
  inf x y hi := by
    rw [run_inf hi, infE, note_eval, pair_eval]
    refine ⟨?_, fun hn => ?_, fun hn => ?_⟩
    · unfold bitZero64
      by_cases hs : 2 ^ 63 ≤ ExecFloat.Binary.toNatBits x
      · rw [ite_eq_left hs]; exact ite_t ((IR.isNeg64E_iff (env x y) (v# 1)).2 hs)
      · rw [ite_eq_right hs]; exact ite_f (fun h => hs ((IR.isNeg64E_iff (env x y) (v# 1)).1 h))
    · have e : infIm.eval (env x y) = (halfE (v# 0)).eval (env x y) := by
        by_cases hy : Fin64 y
        · exact ite_t ((IR.isFin64E_iff (env x y) (v# 0)).2 hy)
        · refine (ite_f (fun h => hy ((IR.isFin64E_iff (env x y) (v# 0)).1 h))).trans
            (ite_t ((IR.isInf64E_iff (env x y) (v# 0)).2 ?_))
          rcases IR.class64 y with h | h | h | h
          · exact absurd h hy
          · exact .inl h
          · exact .inr h
          · exact absurd h hn
      change F64.Close64 (infIm.eval (env x y)) _ 4
      rw [e]; exact half_close _ _
    · have hi : ¬ Inf64 y := by
        intro h; revert hn; rcases h with rfl | rfl <;> unfold NaN64 <;> decide
      have e : infIm.eval (env x y) = ExecFloat.Binary.ofNatBits 0x7ff8000000000000 :=
        (ite_f (fun h => F64.nan_not_fin hn ((IR.isFin64E_iff (env x y) (v# 0)).1 h))).trans
          (ite_f (fun h => hi ((IR.isInf64E_iff (env x y) (v# 0)).1 h)))
      change NaN64 (infIm.eval (env x y))
      rw [e]; exact nan_word
  nan x y hx hy h := by
    rw [run_nan hx hy h, nansE, note_eval, pair_eval]
    refine ⟨fun h => ?_, nan_word⟩
    have e : (IR.Exp.ite (IR.isZero64E (v# 1)) (v# 1) (.f64 0x7ff8000000000000)).eval (env x y) = ExecFloat.Binary.ofNatBits 0x7ff8000000000000 :=
      ite_f (fun h' => h ((IR.isZero64E_iff (env x y) (v# 1)).1 h'))
    change NaN64 ((IR.Exp.ite (IR.isZero64E (v# 1)) (v# 1) (.f64 0x7ff8000000000000)).eval (env x y))
    rw [e]; exact nan_word

/-- `mathri_catanh_pe4`. -/
def impl : CImpl catanh := ⟨fn l t lg hh, 4, "Mathri.Complex.Atanh.F64.PE4.fn_spec", fn_spec l t lg hh⟩

end Mathri.Complex.Atanh.F64.PE4
