/-
`casinh_pe4` and `cacosh_pe4`, from the magnitudes that `casin` and `cacos` compute
(`Mathri.Complex.Asin.F64.Core`): `arsinh(x + iy)` has the parts of `arcsin(y + ix)`, exchanged, and
`arcosh z` those of `arccos z`, up to the signs, which are set last.
-/
module

public import Mathri.Complex.Asinh.Promise
public import Mathri.Complex.Asin.F64.Near
public import Mathri.Complex.Asin.F64.Special
import Mathri.Complex.Asin.Signs
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SignedSemantics.Commutation

@[expose] public section

namespace Mathri.Complex.Asinh.F64.PE4

open Mathri.IR FloatLib.Floats Mathri.Complex.Asin
open Mathri.F64 (zero64)
open Mathri.Real (atan2R)

/-! ## The programs -/

/-- `arsinh` for finite `x = v# 1` and `y = v# 0`. -/
def sinhMainE (h t : Fn2D) (a : Fn1D) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "asinh z is arcsin(y + ix) with the parts exchanged; signs last") <|
  .unpack (names := ["im", "re"]) (asin64E h t a false (v# 0) (abs64E (v# 1)))
    (pairE (sgE64 (v# 3) (v# 0)) (sgE64 (v# 2) (v# 1)))

/-- `arcosh`, likewise. -/
def coshMainE (h t : Fn2D) (a : Fn1D) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "acosh z has the parts of acos z exchanged, up to the signs") <|
  .unpack (names := ["im", "re"]) (acos64E h t a false (v# 1) (abs64E (v# 0)))
    (pairE (v# 0) (sgE64 (v# 2) (v# 1)))

/-- `arsinh` where a part is infinite or NaN. -/
def sinhSpecialE : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "Annex G values where a part is infinite or NaN") <|
  pairE (imSpE64 (v# 0) (v# 1) (infSgE64 (v# 1))) (sinSpE64 (angles64 false) (v# 0) (v# 1))

/-- `arcosh`, likewise. -/
def coshSpecialE : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "Annex G values where a part is infinite or NaN") <|
  pairE (imSpE64 (v# 1) (v# 0) (.f64 0x7ff0000000000000)) (sgE64 (v# 0) (cosSpE64 (angles64 false) (v# 1) (v# 0)))

/-- `casinh` on the certified `hypot`, `atan2` and `asinh`. -/
def sinhFn (h : Hypot.CertifiedHypotCR) (t : Atan2.CertifiedAtan2CR) (a : Asinh.CertifiedAsinhCR) :
    Fn2DI where
  name := "mathri_casinh_pe4"
  body := .ite (bothFin64E (v# 1) (v# 0)) (sinhMainE h.fn t.fn a.fn)
    (.call (ps := [.f64, .f64]) (params := ["x", "y"])
      "mathri_casinh_special" .cold sinhSpecialE
      (.tcons (v# 1) (.tcons (v# 0) .tnil)))

/-- `cacosh`, likewise. -/
def coshFn (h : Hypot.CertifiedHypotCR) (t : Atan2.CertifiedAtan2CR) (a : Asinh.CertifiedAsinhCR) :
    Fn2DI where
  name := "mathri_cacosh_pe4"
  body := .ite (bothFin64E (v# 1) (v# 0)) (coshMainE h.fn t.fn a.fn)
    (.call (ps := [.f64, .f64]) (params := ["x", "y"])
      "mathri_cacosh_special" .cold coshSpecialE
      (.tcons (v# 1) (.tcons (v# 0) .tnil)))

private abbrev env0 (x y : Binary64) : Env [.f64, .f64] := .cons y (.cons x .nil)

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

private theorem nan_sg {y m : Binary64} (h : NaN64 m) : NaN64 (sg64 y m) := by
  unfold sg64
  cases neg64 y
  · exact h
  · unfold NaN64 ExecFloat.Binary.isNaN at *
    rw [ite_eq_left rfl, ExecFloat.Binary.toModel_neg]
    exact (Formats.BinaryInterchange.Model.isNaN_neg _).trans h

/-- What `|y|` gives. -/
private theorem absv {y : Binary64} (hy : F64.Fin64 y) :
    F64.Fin64 (abs64F y) ∧ 0 ≤ F64.val (abs64F y) ∧ F64.val (abs64F y) = |F64.val y| := by
  obtain ⟨h1, h2⟩ := abs64F_spec hy
  exact ⟨h1, by rw [h2]; exact abs_nonneg _, h2⟩

section

variable (h : Hypot.CertifiedHypotCR) (t : Atan2.CertifiedAtan2CR) (a : Asinh.CertifiedAsinhCR)

/-! ## Finite arguments -/

private theorem sinh_run {x y : Binary64} (hx : F64.Fin64 x) (hy : F64.Fin64 y) {p q : Binary64}
    (hp : sinF64 h.fn t.fn false (abs64F x) y = p)
    (hq : imF64 h.fn a.fn false (abs64F x) y = q) :
    (sinhFn h t a).run x y = (sg64 x q, sg64 y p) := by
  have e1 : (asin64E h.fn t.fn a.fn false (v# 0) (abs64E (v# 1))).eval (env0 x y) =
      (p, q, ()) := by
    rw [← hp, ← hq]; exact asin64E_eval h.fn t.fn a.fn false _ _ _ rfl rfl
  clear hp hq
  have e : (sinhMainE h.fn t.fn a.fn).eval (env0 x y) = (sg64 x q, sg64 y p, ()) := by
    refine (unpack2 _ _ _ e1).trans ?_
    let ρ : Env [.f64, .f64, .f64, .f64] := .cons q (.cons p (env0 x y))
    exact congrArg₂ (fun b c => (b, c, ())) (sgE64_eval (v# 3) (v# 0) ρ)
      (sgE64_eval (v# 2) (v# 1) ρ)
  exact run_fin64 (f := sinhFn h t a) rfl hx hy e

private theorem cosh_run {x y : Binary64} (hx : F64.Fin64 x) (hy : F64.Fin64 y) {p q : Binary64}
    (hp : cosF64 h.fn t.fn false (abs64F y) x = p)
    (hq : imF64 h.fn a.fn false (abs64F y) x = q) :
    (coshFn h t a).run x y = (q, sg64 y p) := by
  have e1 : (acos64E h.fn t.fn a.fn false (v# 1) (abs64E (v# 0))).eval (env0 x y) =
      (p, q, ()) := by
    rw [← hp, ← hq]; exact acos64E_eval h.fn t.fn a.fn false _ _ _ rfl rfl
  clear hp hq
  have e : (coshMainE h.fn t.fn a.fn).eval (env0 x y) = (q, sg64 y p, ()) := by
    refine (unpack2 _ _ _ e1).trans ?_
    let ρ : Env [.f64, .f64, .f64, .f64] := .cons q (.cons p (env0 x y))
    exact congrArg (fun c => (q, c, ())) (sgE64_eval (v# 2) (v# 1) ρ)
  exact run_fin64 (f := coshFn h t a) rfl hx hy e

private theorem sinh_fin {x y : Binary64} (hx : F64.Fin64 x) (hy : F64.Fin64 y) :
    CClose64 ((sinhFn h t a).run x y)
      (sideRe (casinhC (c64 (x, y))) (F64.val x) (neg64 x)) 4 := by
  obtain ⟨x1, x2, x3⟩ := absv hx
  have h1 := sin_near64 (pi := false) h.sound t.sound hy x1 x2
  have h2 := im_near64 (pi := false) h.sound a.sound hy x1 x2
  rw [x3, asN_absy] at h1
  rw [x3, asS_absy] at h2
  obtain ⟨n1, n2⟩ := neg64_val hx
  obtain ⟨n3, n4⟩ := neg64_val hy
  obtain ⟨s1, s2⟩ := casinh_side n1 n2 n3 n4
  rw [sinh_run h t a hx hy rfl rfl]
  unfold CClose64 c64
  rw [s1, s2]
  exact ⟨close64_sg h2.fin (close16 h2), close64_sg h1.fin (close16 h1)⟩

private theorem cosh_fin {x y : Binary64} (hx : F64.Fin64 x) (hy : F64.Fin64 y) :
    CClose64 ((coshFn h t a).run x y)
      (sideIm (cacoshC (c64 (x, y))) (F64.val y) (neg64 y)) 4 := by
  obtain ⟨y1, y2, y3⟩ := absv hy
  have h1 := cos_near64 (pi := false) h.sound t.sound hx y1 y2
  have h2 := im_near64 (pi := false) h.sound a.sound hx y1 y2
  rw [y3, asN_absy] at h1
  rw [y3, asS_absy] at h2
  obtain ⟨n3, n4⟩ := neg64_val hy
  obtain ⟨s1, s2⟩ := cacosh_side (x := F64.val x) n3 n4
  rw [cosh_run h t a hx hy rfl rfl]
  unfold CClose64 c64
  rw [s1, s2, acR_eq]
  exact ⟨close16 h2, close64_sg h1.fin (close16 h1)⟩

private theorem im_zero {x y : Binary64} (hx : F64.Fin64 x) (hy : F64.Fin64 y)
    (h0 : F64.val y = 0) (h1 : |F64.val x| ≤ 1) :
    imF64 h.fn a.fn false (abs64F y) x = zero64 := by
  obtain ⟨y1, -, y3⟩ := absv hy
  exact im_zero64 h.sound a.sound hx y1 (by rw [y3, h0, abs_zero]) h1

private theorem sin_zero {x y : Binary64} (hx : F64.Fin64 x) (hy : F64.Fin64 y)
    (h0 : F64.val x = 0) : sinF64 h.fn t.fn false (abs64F y) x = zero64 := by
  obtain ⟨y1, y2, -⟩ := absv hy
  exact sin_zero64 h.sound t.sound hx y1 y2 h0

private theorem cos_zero {x y : Binary64} (hx : F64.Fin64 x) (hy : F64.Fin64 y)
    (h0 : F64.val y = 0) (h1 : 1 ≤ F64.val x) :
    cosF64 h.fn t.fn false (abs64F y) x = zero64 := by
  obtain ⟨y1, -, y3⟩ := absv hy
  exact cos_zero64 h.sound t.sound hx y1 (by rw [y3, h0, abs_zero]) h1

/-! ## The special values -/

private theorem sinh_special {x y : Binary64} (hf : ¬ (F64.Fin64 y ∧ F64.Fin64 x)) :
    (sinhFn h t a).run x y =
      (imSp64 y x (sg64 x F64.inf64), sinSp64 (angles64 false) y x) := by
  have e : sinhSpecialE.eval (env0 x y) =
      (imSp64 y x (sg64 x F64.inf64), sinSp64 (angles64 false) y x, ()) :=
    congrArg₂ (fun b c => (b, c, ()))
      ((imSpE64_eval (v# 0) (v# 1) (infSgE64 (v# 1)) (env0 x y)).trans
        (congrArg (imSp64 y x) (infSgE64_eval (v# 1) (env0 x y))))
      (sinSpE64_eval (angles64 false) (v# 0) (v# 1) (env0 x y))
  exact run_special64 (f := sinhFn h t a) rfl (fun h' => hf h'.symm) e

private theorem cosh_special {x y : Binary64} (hf : ¬ (F64.Fin64 x ∧ F64.Fin64 y)) :
    (coshFn h t a).run x y = (imSp64 x y F64.inf64, sg64 y (cosSp64 (angles64 false) x y)) := by
  have e : coshSpecialE.eval (env0 x y) =
      (imSp64 x y F64.inf64, sg64 y (cosSp64 (angles64 false) x y), ()) :=
    congrArg₂ (fun b c => (b, c, ()))
      (imSpE64_eval (v# 1) (v# 0) (.f64 0x7ff0000000000000) (env0 x y))
      ((sgE64_eval (v# 0) (cosSpE64 (angles64 false) (v# 1) (v# 0)) (env0 x y)).trans
        (congrArg (sg64 y) (cosSpE64_eval (angles64 false) (v# 1) (v# 0) (env0 x y))))
  exact run_special64 (f := coshFn h t a) rfl hf e

private theorem mix_inf {x y : Binary64} (h : Inf64 x ∧ NaN64 y ∨ NaN64 x ∧ Inf64 y) :
    Inf64 x ∨ Inf64 y := h.imp And.left And.right

/- Here `x` is the imaginary and `y` the real part, as in the table of `casin`. -/
private theorem sinh_ends : CasinhEnds64 (sinhFn h t a).run := by
  refine ⟨fun x y hx h0 => ⟨fun hy => ?_, fun hy => ?_⟩, fun x y hx hy h0 h1 => ?_,
    fun x y hx => ⟨fun hy => ?_, fun hy => ?_⟩, fun x y hx hy => ?_, fun x y hm => ?_,
    fun x y hx hy h0 hn => ?_⟩ <;> dsimp only
  · rw [sinh_run h t a hy hx (sin_zero h t hx hy h0) rfl]
    exact sg64_zero hx h0
  · rw [sinh_special h t a (nfin_nan64 (.inr hy))]
    exact ⟨sinSp64_zero hx h0 hy, imSp64_nan (not_inf_fin64 hx) (not_inf_nan64 hy) (.inr hy)⟩
  · rw [sinh_run h t a hy hx rfl (im_zero h a hx hy h0 h1)]
    exact sg64_zero hy h0
  · rw [sinh_special h t a (nfin_inf64 (.inl hx)), sinSp64_inf_fin hx hy, imSp64_inf (.inl hx)]
  · rw [sinh_special h t a (nfin_inf64 (.inl hx)), sinSp64_inf_inf hx hy, imSp64_inf (.inl hx)]
  · rw [sinh_special h t a (nfin_inf64 (.inr hy)), sinSp64_fin_inf hx hy, imSp64_inf (.inr hy)]
  · rw [sinh_special h t a (nfin_inf64 (mix_inf hm)), imSp64_inf (mix_inf hm)]
    exact ⟨sinSp64_mix hm, rfl⟩
  · rw [sinh_special h t a (nfin_nan64 hn)]
    exact ⟨sinSp64_nan hx hy h0 hn, imSp64_nan hx hy hn⟩

private theorem cosh_ends : CacoshEnds64 (coshFn h t a).run := by
  have ip : Inf64 F64.inf64 := .inl rfl
  have im : Inf64 F64.ninf64 := .inr rfl
  refine ⟨fun x y hx hy h0 => ⟨fun h1 => ?_, fun h1 => ?_⟩,
    fun x y hi => ?_, fun y hy => ?_, fun y hy => ?_, fun x y hx hy => ?_,
    fun x y hm => ?_, fun x y hx h0 hy => ?_, fun x y hx hy h0 hn => ?_⟩
  · rw [cosh_run h t a hx hy rfl (im_zero h a hx hy h0 h1)]
  · rw [cosh_run h t a hx hy (cos_zero h t hx hy h0 h1) rfl]
    exact sg64_zero hy h0
  · rw [cosh_special h t a (nfin_inf64 hi), imSp64_inf hi]
  · rw [cosh_special h t a (nfin_inf64 (.inl ip)), cosh_special h t a (nfin_inf64 (.inl im)),
      (cosSp64_inf_fin hy).1, (cosSp64_inf_fin hy).2]
    exact ⟨rfl, rfl⟩
  · rw [cosh_special h t a (nfin_inf64 (.inl ip)), cosh_special h t a (nfin_inf64 (.inl im)),
      (cosSp64_inf_inf hy).1, (cosSp64_inf_inf hy).2]
    exact ⟨rfl, rfl⟩
  · rw [cosh_special h t a (nfin_inf64 (.inr hy)), cosSp64_fin_inf hx hy]
  · rw [cosh_special h t a (nfin_inf64 (mix_inf hm))]; exact nan_sg (cosSp64_mix hm)
  · rw [cosh_special h t a (nfin_nan64 (.inr hy)), cosSp64_zero hx h0 hy]
    exact ⟨imSp64_nan (not_inf_fin64 hx) (not_inf_nan64 hy) (.inr hy), rfl⟩
  · rw [cosh_special h t a (nfin_nan64 hn)]
    exact ⟨imSp64_nan hx hy hn, nan_sg (cosSp64_nan hx hy h0 hn)⟩

/-! ## The functions -/

/-- **`casinh_pe4`.** Each part within 16 ulps at every finite argument, and the special values. -/
theorem casinh_spec : CasinhSpec64 (sinhFn h t a).run 4 :=
  ⟨fun _ _ hx hy => sinh_fin h t a hx hy, sinh_ends h t a⟩

/-- **`cacosh_pe4`.** Likewise. -/
theorem cacosh_spec : CacoshSpec64 (coshFn h t a).run 4 :=
  ⟨fun _ _ hx hy => cosh_fin h t a hx hy, cosh_ends h t a⟩

/-- `mathri_casinh_pe4` on the certified `hypot`, `atan2` and `asinh`. -/
def casinhImpl : CImpl casinh where
  fn := sinhFn h t a
  p := 4
  theorem_ := "Mathri.Complex.Asinh.F64.PE4.casinh_spec"
  sound := casinh_spec h t a

/-- `mathri_cacosh_pe4`, likewise. -/
def cacoshImpl : CImpl cacosh where
  fn := coshFn h t a
  p := 4
  theorem_ := "Mathri.Complex.Asinh.F64.PE4.cacosh_spec"
  sound := cacosh_spec h t a

end

end Mathri.Complex.Asinh.F64.PE4
