/-
`casinhf_pe0` and `cacoshf_pe0`, from the magnitudes that `casinf` and `cacosf` compute in binary64
(`Mathri.Complex.Asin.F32.Core`): `arsinh(x + iy)` has the parts of `arcsin(y + ix)`, exchanged, and
`arcosh z` those of `arccos z`, up to the signs, which are set last.
-/
module

public import Mathri.Complex.Asinh.Promise
public import Mathri.Complex.Asin.F32.Core
public import Mathri.Complex.Asin.F32.Special
import Mathri.Complex.Asin.Signs
import Mathri.F64.Cvt
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SignedSemantics.Commutation

@[expose] public section

namespace Mathri.Complex.Asinh.F32.PE0

open Mathri.IR FloatLib.Floats Mathri.Complex.Asin
open Mathri.F64 (Fin64 val zero64 rndF extF)
open Mathri.Real (atan2R)

/-! ## The programs -/

/-- `arsinh` for finite `x = v# 1` and `y = v# 0`. -/
def sinhMainE (h t : Fn2D) (a : Fn1D) : Exp [.f32, .f32] (.tup [.f32, .f32]) :=
  .note (.rem "asinh z is arcsin(y + ix) with the parts exchanged; signs last") <|
  .unpack (names := ["im", "re"]) (asinE h t a false (.ext (v# 0)) (abs64E (.ext (v# 1))))
    (pairE (.rnd (sgXE (v# 3) (v# 0))) (.rnd (sgXE (v# 2) (v# 1))))

/-- `arcosh`, likewise. -/
def coshMainE (h t : Fn2D) (a : Fn1D) : Exp [.f32, .f32] (.tup [.f32, .f32]) :=
  .note (.rem "acosh z has the parts of acos z exchanged, up to the signs") <|
  .unpack (names := ["im", "re"]) (acosE h t a false (.ext (v# 1)) (abs64E (.ext (v# 0))))
    (pairE (.rnd (v# 0)) (.rnd (sgXE (v# 2) (v# 1))))

/-- `arsinh` where a part is infinite or NaN. -/
def sinhSpecialE : Exp [.f32, .f32] (.tup [.f32, .f32]) :=
  .note (.rem "Annex G values where a part is infinite or NaN") <|
  pairE (imSpE (v# 0) (v# 1) (infSgE (v# 1))) (sinSpE (angles false) (v# 0) (v# 1))

/-- `arcosh`, likewise. -/
def coshSpecialE : Exp [.f32, .f32] (.tup [.f32, .f32]) :=
  .note (.rem "Annex G values where a part is infinite or NaN") <|
  pairE (imSpE (v# 1) (v# 0) (.f32 0x7f800000)) (sgE (v# 0) (cosSpE (angles false) (v# 1) (v# 0)))

/-- `casinhf` on the certified `hypot`, `atan2` and `asinh`. -/
def sinhFn (h : Hypot.CertifiedHypotCR) (t : Atan2.CertifiedAtan2CR) (a : Asinh.CertifiedAsinhCR) :
    Fn2I where
  name := "mathri_casinhf_pe0"
  body := .ite (bothFinE (v# 1) (v# 0)) (sinhMainE h.fn t.fn a.fn)
    (.call (ps := [.f32, .f32]) (params := ["x", "y"])
      "mathri_casinhf_special" .cold sinhSpecialE
      (.tcons (v# 1) (.tcons (v# 0) .tnil)))

/-- `cacoshf`, likewise. -/
def coshFn (h : Hypot.CertifiedHypotCR) (t : Atan2.CertifiedAtan2CR) (a : Asinh.CertifiedAsinhCR) :
    Fn2I where
  name := "mathri_cacoshf_pe0"
  body := .ite (bothFinE (v# 1) (v# 0)) (coshMainE h.fn t.fn a.fn)
    (.call (ps := [.f32, .f32]) (params := ["x", "y"])
      "mathri_cacoshf_special" .cold coshSpecialE
      (.tcons (v# 1) (.tcons (v# 0) .tnil)))

private abbrev env0 (x y : Binary32) : Env [.f32, .f32] := .cons y (.cons x .nil)

/-! ## The exact values -/

private theorem casinh_side {x y : ℝ} {nx ny : Bool} (a1 : 0 < x → nx = false)
    (a2 : x < 0 → nx = true) (b1 : 0 < y → ny = false) (b2 : y < 0 → ny = true) :
    (sideRe (casinhC ⟨x, y⟩) x nx).re =
      (if nx then -Real.arsinh (asS y x) else Real.arsinh (asS y x)) ∧
    (sideRe (casinhC ⟨x, y⟩) x nx).im =
      if ny then -atan2R |y| (asN y x) else atan2R |y| (asN y x) := by
  obtain ⟨q1, q2⟩ := casinhC_parts x y
  obtain ⟨p1, p2, p3, p4⟩ := casinC_parts y (-x)
  obtain ⟨s1, s2⟩ := sideRe_eq (w := casinhC ⟨x, y⟩)
    (fun h => by rw [q1]; exact neg_nonneg.2 (p4 (neg_neg_of_pos h)).le)
    (fun h => by rw [q1]; exact neg_nonpos.2 (p3 (neg_pos.2 h)).le) a1 a2
  rw [s1, s2, q1, q2, abs_neg, p1, p2, asS_neg, asN_neg]
  exact ⟨rfl, atan2R_sgn (asN_nonneg y x) b1 b2⟩

private theorem cacosh_side {x y : ℝ} {ny : Bool} (b1 : 0 < y → ny = false)
    (b2 : y < 0 → ny = true) :
    (sideIm (cacoshC ⟨x, y⟩) y ny).re = Real.arsinh (asS x y) ∧
    (sideIm (cacoshC ⟨x, y⟩) y ny).im =
      if ny then -(2 * atan2R (sqRe (1 - x) y) (sqRe (1 + x) y))
      else 2 * atan2R (sqRe (1 - x) y) (sqRe (1 + x) y) := by
  obtain ⟨p1, p2, p3, p4⟩ := cacoshC_parts x y
  obtain ⟨s1, s2⟩ := sideIm_eq (w := cacoshC ⟨x, y⟩) p3 p4 b1 b2
  rw [s1, s2, p1, p2]
  exact ⟨rfl, rfl⟩

private theorem nan_sg {y m : Binary32} (h : NaN32 m) : NaN32 (sg32 y m) := by
  unfold sg32
  cases neg32 y
  · exact h
  · unfold NaN32 ExecFloat.Binary.isNaN at *
    rw [ite_eq_left rfl, ExecFloat.Binary.toModel_neg]
    exact (Formats.BinaryInterchange.Model.isNaN_neg _).trans h

section

variable (h : Hypot.CertifiedHypotCR) (t : Atan2.CertifiedAtan2CR) (a : Asinh.CertifiedAsinhCR)

/-! ## Finite arguments -/

private theorem sinh_run {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y) {p q : Binary64}
    (hp : sinF h.fn t.fn false (extF y) (abs64F (extF x)) = p)
    (hq : imF h.fn a.fn false (extF y) (abs64F (extF x)) = q) :
    (sinhFn h t a).run x y = (rndF (sgX x q), rndF (sgX y p)) := by
  have e1 : (asinE h.fn t.fn a.fn false (.ext (v# 0)) (abs64E (.ext (v# 1)))).eval (env0 x y) =
      (p, q, ()) := by
    rw [← hp, ← hq]; exact asinE_eval h.fn t.fn a.fn false _ _ _ _ _ rfl rfl
  clear hp hq
  have e : (sinhMainE h.fn t.fn a.fn).eval (env0 x y) = (rndF (sgX x q), rndF (sgX y p), ()) := by
    refine (unpack2 _ _ _ e1).trans ?_
    let ρ : Env [.f64, .f64, .f32, .f32] := .cons q (.cons p (env0 x y))
    exact congrArg₂ (fun b c => (rndF b, rndF c, ())) (sgXE_eval (v# 3) (v# 0) ρ)
      (sgXE_eval (v# 2) (v# 1) ρ)
  rw [run_fin (f := sinhFn h t a) rfl hx hy]
  change (((sinhMainE h.fn t.fn a.fn).eval (env0 x y)).1,
    ((sinhMainE h.fn t.fn a.fn).eval (env0 x y)).2.1) = _
  rw [e]

private theorem cosh_run {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y) {p q : Binary64}
    (hp : cosF h.fn t.fn false (extF x) (abs64F (extF y)) = p)
    (hq : imF h.fn a.fn false (extF x) (abs64F (extF y)) = q) :
    (coshFn h t a).run x y = (rndF q, rndF (sgX y p)) := by
  have e1 : (acosE h.fn t.fn a.fn false (.ext (v# 1)) (abs64E (.ext (v# 0)))).eval (env0 x y) =
      (p, q, ()) := by
    rw [← hp, ← hq]; exact acosE_eval h.fn t.fn a.fn false _ _ _ _ _ rfl rfl
  clear hp hq
  have e : (coshMainE h.fn t.fn a.fn).eval (env0 x y) = (rndF q, rndF (sgX y p), ()) := by
    refine (unpack2 _ _ _ e1).trans ?_
    let ρ : Env [.f64, .f64, .f32, .f32] := .cons q (.cons p (env0 x y))
    exact congrArg (fun c => (rndF q, rndF c, ())) (sgXE_eval (v# 2) (v# 1) ρ)
  rw [run_fin (f := coshFn h t a) rfl hx hy]
  change (((coshMainE h.fn t.fn a.fn).eval (env0 x y)).1,
    ((coshMainE h.fn t.fn a.fn).eval (env0 x y)).2.1) = _
  rw [e]

private theorem sinh_fin {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y) :
    CClose32 ((sinhFn h t a).run x y)
      (sideRe (casinhC (c32 (x, y))) (F32.val x) (neg32 x)) 0 := by
  have h1 := sin_near (pi := false) h.sound t.sound hy hx
  have h2 := im_near (pi := false) h.sound a.sound hy hx
  obtain ⟨n1, n2⟩ := neg32_val hx
  obtain ⟨n3, n4⟩ := neg32_val hy
  obtain ⟨s1, s2⟩ := casinh_side n1 n2 n3 n4
  rw [sinh_run h t a hx hy rfl rfl]
  unfold CClose32 c32
  rw [s1, s2]
  exact ⟨h2.close32_sg (by norm_num) x, h1.close32_sg (by norm_num) y⟩

private theorem cosh_fin {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y) :
    CClose32 ((coshFn h t a).run x y)
      (sideIm (cacoshC (c32 (x, y))) (F32.val y) (neg32 y)) 0 := by
  have h1 := cos_near (pi := false) h.sound t.sound hx hy
  have h2 := im_near (pi := false) h.sound a.sound hx hy
  obtain ⟨n3, n4⟩ := neg32_val hy
  obtain ⟨s1, s2⟩ := cacosh_side (x := F32.val x) n3 n4
  rw [cosh_run h t a hx hy rfl rfl]
  unfold CClose32 c32
  rw [s1, s2]
  exact ⟨h2.close32 (by norm_num), h1.close32_sg (by norm_num) y⟩

private theorem im_zero {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y)
    (h0 : F32.val y = 0) (h1 : |F32.val x| ≤ 1) :
    imF h.fn a.fn false (extF x) (abs64F (extF y)) = zero64 := by
  have h2 := im_near (pi := false) h.sound a.sound hx hy
  refine (imF_pz _ _).zero h2.rel.1 (h2.zero ?_)
  rw [h0, asS_zero h1, Real.arsinh_zero, scR_zero]

private theorem sin_zero {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y)
    (h0 : F32.val x = 0) : sinF h.fn t.fn false (extF x) (abs64F (extF y)) = zero64 := by
  have h1 := sin_near (pi := false) h.sound t.sound hx hy
  exact (sinF_pz _ _).zero h1.rel.1 (h1.zero (by
    rw [h0, abs_zero, atan2R_zero_left (asN_nonneg _ _), scR_zero]))

private theorem cos_zero {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y)
    (h0 : F32.val y = 0) (h1 : 1 ≤ F32.val x) :
    cosF h.fn t.fn false (extF x) (abs64F (extF y)) = zero64 := by
  have h2 := cos_near (pi := false) h.sound t.sound hx hy
  exact (cosF_pz _ _).zero h2.rel.1 (h2.zero (by rw [h0, acR_zero h1, scR_zero]))

/-! ## The special values -/

private theorem sinh_special {x y : Binary32} (hf : ¬ (F32.Fin32 y ∧ F32.Fin32 x)) :
    (sinhFn h t a).run x y =
      (imSp y x (sg32 x F32.inf32), sinSp (angles false) y x) := by
  have e : sinhSpecialE.eval (env0 x y) =
      (imSp y x (sg32 x F32.inf32), sinSp (angles false) y x, ()) :=
    congrArg₂ (fun b c => (b, c, ()))
      ((imSpE_eval (v# 0) (v# 1) (infSgE (v# 1)) (env0 x y)).trans
        (congrArg (imSp y x) (infSgE_eval (v# 1) (env0 x y))))
      (sinSpE_eval (angles false) (v# 0) (v# 1) (env0 x y))
  rw [run_special (f := sinhFn h t a) rfl (fun h' => hf h'.symm)]
  change ((sinhSpecialE.eval (env0 x y)).1, (sinhSpecialE.eval (env0 x y)).2.1) = _
  rw [e]

private theorem cosh_special {x y : Binary32} (hf : ¬ (F32.Fin32 x ∧ F32.Fin32 y)) :
    (coshFn h t a).run x y = (imSp x y F32.inf32, sg32 y (cosSp (angles false) x y)) := by
  have e : coshSpecialE.eval (env0 x y) =
      (imSp x y F32.inf32, sg32 y (cosSp (angles false) x y), ()) :=
    congrArg₂ (fun b c => (b, c, ()))
      (imSpE_eval (v# 1) (v# 0) (.f32 0x7f800000) (env0 x y))
      ((sgE_eval (v# 0) (cosSpE (angles false) (v# 1) (v# 0)) (env0 x y)).trans
        (congrArg (sg32 y) (cosSpE_eval (angles false) (v# 1) (v# 0) (env0 x y))))
  rw [run_special (f := coshFn h t a) rfl hf]
  change ((coshSpecialE.eval (env0 x y)).1, (coshSpecialE.eval (env0 x y)).2.1) = _
  rw [e]

private theorem mix_inf {x y : Binary32} (h : Inf32 x ∧ NaN32 y ∨ NaN32 x ∧ Inf32 y) :
    Inf32 x ∨ Inf32 y := h.imp And.left And.right

/- Here `x` is the imaginary and `y` the real part, as in the table of `casinf`. -/
private theorem sinh_ends : CasinhEnds32 (sinhFn h t a).run := by
  refine ⟨fun x y hx h0 => ⟨fun hy => ?_, fun hy => ?_⟩, fun x y hx hy h0 h1 => ?_,
    fun x y hx => ⟨fun hy => ?_, fun hy => ?_⟩, fun x y hx hy => ?_, fun x y hm => ?_,
    fun x y hx hy h0 hn => ?_⟩ <;> dsimp only
  · rw [sinh_run h t a hy hx (sin_zero h t hx hy h0) rfl]
    exact rnd_sg_zero hx h0
  · rw [sinh_special h t a (nfin_nan (.inr hy))]
    exact ⟨sinSp_zero hx h0 hy, imSp_nan (not_inf_fin hx) (not_inf_nan hy) (.inr hy)⟩
  · rw [sinh_run h t a hy hx rfl (im_zero h a hx hy h0 h1)]
    exact rnd_sg_zero hy h0
  · rw [sinh_special h t a (nfin_inf (.inl hx)), sinSp_inf_fin hx hy, imSp_inf (.inl hx)]
  · rw [sinh_special h t a (nfin_inf (.inl hx)), sinSp_inf_inf hx hy, imSp_inf (.inl hx)]
  · rw [sinh_special h t a (nfin_inf (.inr hy)), sinSp_fin_inf hx hy, imSp_inf (.inr hy)]
  · rw [sinh_special h t a (nfin_inf (mix_inf hm)), imSp_inf (mix_inf hm)]
    exact ⟨sinSp_mix hm, rfl⟩
  · rw [sinh_special h t a (nfin_nan hn)]
    exact ⟨sinSp_nan hx hy h0 hn, imSp_nan hx hy hn⟩

private theorem cosh_ends : CacoshEnds32 (coshFn h t a).run := by
  have ip : Inf32 F32.inf32 := .inl rfl
  have im : Inf32 F32.ninf32 := .inr rfl
  refine ⟨fun x y hx hy h0 => ⟨fun h1 => ?_, fun h1 => ?_⟩,
    fun x y hi => ?_, fun y hy => ?_, fun y hy => ?_, fun x y hx hy => ?_,
    fun x y hm => ?_, fun x y hx h0 hy => ?_, fun x y hx hy h0 hn => ?_⟩
  · rw [cosh_run h t a hx hy rfl (im_zero h a hx hy h0 h1)]
    exact rnd_zero32
  · rw [cosh_run h t a hx hy (cos_zero h t hx hy h0 h1) rfl]
    exact rnd_sg_zero hy h0
  · rw [cosh_special h t a (nfin_inf hi), imSp_inf hi]
  · rw [cosh_special h t a (nfin_inf (.inl ip)), cosh_special h t a (nfin_inf (.inl im)),
      (cosSp_inf_fin hy).1, (cosSp_inf_fin hy).2]
    exact ⟨rfl, rfl⟩
  · rw [cosh_special h t a (nfin_inf (.inl ip)), cosh_special h t a (nfin_inf (.inl im)),
      (cosSp_inf_inf hy).1, (cosSp_inf_inf hy).2]
    exact ⟨rfl, rfl⟩
  · rw [cosh_special h t a (nfin_inf (.inr hy)), cosSp_fin_inf hx hy]
  · rw [cosh_special h t a (nfin_inf (mix_inf hm))]; exact nan_sg (cosSp_mix hm)
  · rw [cosh_special h t a (nfin_nan (.inr hy)), cosSp_zero hx h0 hy]
    exact ⟨imSp_nan (not_inf_fin hx) (not_inf_nan hy) (.inr hy), rfl⟩
  · rw [cosh_special h t a (nfin_nan hn)]
    exact ⟨imSp_nan hx hy hn, nan_sg (cosSp_nan hx hy h0 hn)⟩

/-! ## The functions -/

/-- **`casinhf_pe0`.** Each part within one ulp at every finite argument, and the special values. -/
theorem casinhf_spec : CasinhSpec32 (sinhFn h t a).run 0 :=
  ⟨fun _ _ hx hy => sinh_fin h t a hx hy, sinh_ends h t a⟩

/-- **`cacoshf_pe0`.** Likewise. -/
theorem cacoshf_spec : CacoshSpec32 (coshFn h t a).run 0 :=
  ⟨fun _ _ hx hy => cosh_fin h t a hx hy, cosh_ends h t a⟩

/-- `mathri_casinhf_pe0` on the certified `hypot`, `atan2` and `asinh`. -/
def casinhfImpl : CImpl casinhf where
  fn := sinhFn h t a
  p := 0
  theorem_ := "Mathri.Complex.Asinh.F32.PE0.casinhf_spec"
  sound := casinhf_spec h t a

/-- `mathri_cacoshf_pe0`, likewise. -/
def cacoshfImpl : CImpl cacoshf where
  fn := coshFn h t a
  p := 0
  theorem_ := "Mathri.Complex.Asinh.F32.PE0.cacoshf_spec"
  sound := cacoshf_spec h t a

end

end Mathri.Complex.Asinh.F32.PE0
