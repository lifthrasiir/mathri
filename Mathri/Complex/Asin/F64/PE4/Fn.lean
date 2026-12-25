/-
`casin_pe4`, `cacos_pe4`, `casinpi_pe4` and `cacospi_pe4`: the magnitudes of both parts
(`Mathri.Complex.Asin.F64.Core`), within `14U` and 1.05 times the least subnormal, `U` a little above
`2^-53`: at most 16 ulps. The signs of `x` and `y` are set last.
-/
module

public import Mathri.Complex.Asin.Promise
public import Mathri.Complex.Asin.F64.Near
public import Mathri.Complex.Asin.F64.Special
import Mathri.Complex.Asin.Signs

@[expose] public section

namespace Mathri.Complex.Asin.F64.PE4

open Mathri.IR FloatLib.Floats
open Mathri.F64 (zero64)
open Mathri.Real (atan2R)

/-! ## The programs -/

/-- `arcsin` for finite `x = v# 1` and `y = v# 0`. -/
def sinMainE (h t : Fn2D) (a : Fn1D) (pi : Bool) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "magnitudes for |y|; then the signs of x and of y") <|
  .unpack (names := ["re", "im"]) (asin64E h t a pi (v# 1) (abs64E (v# 0)))
    (pairE (sgE64 (v# 3) (v# 1)) (sgE64 (v# 2) (v# 0)))

/-- `arccos`, likewise. -/
def cosMainE (h t : Fn2D) (a : Fn1D) (pi : Bool) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "both parts for |y|, nonnegative; then Im takes the sign of -y") <|
  .unpack (names := ["re", "im"]) (acos64E h t a pi (v# 1) (abs64E (v# 0)))
    (pairE (v# 1) (sgE64 (v# 2) (.neg64 (v# 0))))

/-- `arcsin` where a part is infinite or NaN. -/
def sinSpecialE (pi : Bool) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "Annex G values from a table of angles; NaN otherwise") <|
  pairE (sinSpE64 (angles64 pi) (v# 1) (v# 0)) (imSpE64 (v# 1) (v# 0) (infSgE64 (v# 0)))

/-- `arccos`, likewise. -/
def cosSpecialE (pi : Bool) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "Annex G values from a table of angles; NaN otherwise") <|
  pairE (cosSpE64 (angles64 pi) (v# 1) (v# 0)) (imSpE64 (v# 1) (v# 0) (.neg64 (infSgE64 (v# 0))))

/-- `casin`, or `casinpi`, on the certified `hypot`, `atan2` and `asinh`. -/
def sinFn (h : Hypot.CertifiedHypotCR) (t : Atan2.CertifiedAtan2CR) (a : Asinh.CertifiedAsinhCR)
    (pi : Bool) : Fn2DI where
  name := if pi then "mathri_casinpi_pe4" else "mathri_casin_pe4"
  body := .ite (bothFin64E (v# 1) (v# 0)) (sinMainE h.fn t.fn a.fn pi)
    (.call (ps := [.f64, .f64]) (params := ["x", "y"])
      (if pi then "mathri_casinpi_special" else "mathri_casin_special")
      .cold (sinSpecialE pi) (.tcons (v# 1) (.tcons (v# 0) .tnil)))

/-- `cacos`, or `cacospi`, likewise. -/
def cosFn (h : Hypot.CertifiedHypotCR) (t : Atan2.CertifiedAtan2CR) (a : Asinh.CertifiedAsinhCR)
    (pi : Bool) : Fn2DI where
  name := if pi then "mathri_cacospi_pe4" else "mathri_cacos_pe4"
  body := .ite (bothFin64E (v# 1) (v# 0)) (cosMainE h.fn t.fn a.fn pi)
    (.call (ps := [.f64, .f64]) (params := ["x", "y"])
      (if pi then "mathri_cacospi_special" else "mathri_cacos_special")
      .cold (cosSpecialE pi) (.tcons (v# 1) (.tcons (v# 0) .tnil)))

private abbrev env0 (x y : Binary64) : Env [.f64, .f64] := .cons y (.cons x .nil)

/-- What `|y|` gives. -/
private theorem absv {y : Binary64} (hy : F64.Fin64 y) :
    F64.Fin64 (abs64F y) ∧ 0 ≤ F64.val (abs64F y) ∧ F64.val (abs64F y) = |F64.val y| := by
  obtain ⟨h1, h2⟩ := abs64F_spec hy
  exact ⟨h1, by rw [h2]; exact abs_nonneg _, h2⟩

section

variable (h : Hypot.CertifiedHypotCR) (t : Atan2.CertifiedAtan2CR) (a : Asinh.CertifiedAsinhCR)
  (pi : Bool)

/-! ## Finite arguments -/

private theorem sin_run {x y : Binary64} (hx : F64.Fin64 x) (hy : F64.Fin64 y) {p q : Binary64}
    (hp : sinF64 h.fn t.fn pi (abs64F y) x = p)
    (hq : imF64 h.fn a.fn pi (abs64F y) x = q) :
    (sinFn h t a pi).run x y = (sg64 x p, sg64 y q) := by
  have e1 : (asin64E h.fn t.fn a.fn pi (v# 1) (abs64E (v# 0))).eval (env0 x y) =
      (p, q, ()) := by
    rw [← hp, ← hq]; exact asin64E_eval h.fn t.fn a.fn pi _ _ _ rfl rfl
  clear hp hq
  have e : (sinMainE h.fn t.fn a.fn pi).eval (env0 x y) = (sg64 x p, sg64 y q, ()) := by
    refine (unpack2 _ _ _ e1).trans ?_
    let ρ : Env [.f64, .f64, .f64, .f64] := .cons q (.cons p (env0 x y))
    exact congrArg₂ (fun b c => (b, c, ())) (sgE64_eval (v# 3) (v# 1) ρ)
      (sgE64_eval (v# 2) (v# 0) ρ)
  exact run_fin64 (f := sinFn h t a pi) rfl hx hy e

private theorem cos_run {x y : Binary64} (hx : F64.Fin64 x) (hy : F64.Fin64 y) {p q : Binary64}
    (hp : cosF64 h.fn t.fn pi (abs64F y) x = p)
    (hq : imF64 h.fn a.fn pi (abs64F y) x = q) :
    (cosFn h t a pi).run x y = (p, sg64 y (-q)) := by
  have e1 : (acos64E h.fn t.fn a.fn pi (v# 1) (abs64E (v# 0))).eval (env0 x y) =
      (p, q, ()) := by
    rw [← hp, ← hq]; exact acos64E_eval h.fn t.fn a.fn pi _ _ _ rfl rfl
  clear hp hq
  have e : (cosMainE h.fn t.fn a.fn pi).eval (env0 x y) = (p, sg64 y (-q), ()) := by
    refine (unpack2 _ _ _ e1).trans ?_
    let ρ : Env [.f64, .f64, .f64, .f64] := .cons q (.cons p (env0 x y))
    exact congrArg (fun c => (p, c, ())) (sgE64_eval (v# 2) (.neg64 (v# 0)) ρ)
  exact run_fin64 (f := cosFn h t a pi) rfl hx hy e

private theorem sin_fin {x y : Binary64} (hx : F64.Fin64 x) (hy : F64.Fin64 y) :
    CClose64 ((sinFn h t a pi).run x y)
      ⟨scR pi (sideIm (casinC (c64 (x, y))) (F64.val y) (neg64 y)).re,
        scR pi (sideIm (casinC (c64 (x, y))) (F64.val y) (neg64 y)).im⟩ 4 := by
  obtain ⟨y1, y2, y3⟩ := absv hy
  have h1 := sin_near64 (pi := pi) h.sound t.sound hx y1 y2
  have h2 := im_near64 (pi := pi) h.sound a.sound hx y1 y2
  rw [y3, asN_absy] at h1
  rw [y3, asS_absy] at h2
  obtain ⟨n1, n2⟩ := neg64_val hx
  obtain ⟨n3, n4⟩ := neg64_val hy
  obtain ⟨s1, s2⟩ := casin_side n1 n2 n3 n4
  rw [sin_run h t a pi hx hy rfl rfl]
  unfold CClose64 c64
  rw [s1, s2, scR_ite, scR_ite]
  exact ⟨close64_sg h1.fin (close16 h1), close64_sg h2.fin (close16 h2)⟩

private theorem cos_fin {x y : Binary64} (hx : F64.Fin64 x) (hy : F64.Fin64 y) :
    CClose64 ((cosFn h t a pi).run x y)
      ⟨scR pi (sideIm (cacosC (c64 (x, y))) (F64.val y) (!neg64 y)).re,
        scR pi (sideIm (cacosC (c64 (x, y))) (F64.val y) (!neg64 y)).im⟩ 4 := by
  obtain ⟨y1, y2, y3⟩ := absv hy
  have h1 := cos_near64 (pi := pi) h.sound t.sound hx y1 y2
  have h2 := im_near64 (pi := pi) h.sound a.sound hx y1 y2
  rw [y3, asN_absy] at h1
  rw [y3, asS_absy] at h2
  obtain ⟨n3, n4⟩ := neg64_val hy
  obtain ⟨s1, s2⟩ := cacos_side (x := F64.val x) n3 n4
  rw [cos_run h t a pi hx hy rfl rfl]
  unfold CClose64 c64
  rw [s1, s2, acR_eq]
  refine ⟨close16 h1, ?_⟩
  have := close16_neg (y := y) h2
  dsimp only
  cases hn : neg64 y <;> rw [hn] at this
  · simp only [Bool.false_eq_true, ite_false] at this ⊢; rwa [scR_neg]
  · simp only [ite_true] at this ⊢; exact this

private theorem im_zero {x y : Binary64} (hx : F64.Fin64 x) (hy : F64.Fin64 y)
    (h0 : F64.val y = 0) (h1 : |F64.val x| ≤ 1) :
    imF64 h.fn a.fn pi (abs64F y) x = zero64 := by
  obtain ⟨y1, -, y3⟩ := absv hy
  exact im_zero64 h.sound a.sound hx y1 (by rw [y3, h0, abs_zero]) h1

private theorem sin_zero {x y : Binary64} (hx : F64.Fin64 x) (hy : F64.Fin64 y)
    (h0 : F64.val x = 0) : ((sinFn h t a pi).run x y).1 = x := by
  obtain ⟨y1, y2, -⟩ := absv hy
  rw [sin_run h t a pi hx hy (sin_zero64 h.sound t.sound hx y1 y2 h0) rfl]
  exact sg64_zero hx h0

private theorem cos_zero {x y : Binary64} (hx : F64.Fin64 x) (hy : F64.Fin64 y)
    (h0 : F64.val y = 0) (h1 : 1 ≤ F64.val x) :
    ((cosFn h t a pi).run x y).1 = F64.zero64 := by
  obtain ⟨y1, -, y3⟩ := absv hy
  rw [cos_run h t a pi hx hy (cos_zero64 h.sound t.sound hx y1 (by rw [y3, h0, abs_zero]) h1) rfl]

/-! ## The special values -/

private theorem sin_special {x y : Binary64} (hf : ¬ (F64.Fin64 x ∧ F64.Fin64 y)) :
    (sinFn h t a pi).run x y =
      (sinSp64 (angles64 pi) x y, imSp64 x y (sg64 y F64.inf64)) := by
  have e : (sinSpecialE pi).eval (env0 x y) =
      (sinSp64 (angles64 pi) x y, imSp64 x y (sg64 y F64.inf64), ()) :=
    congrArg₂ (fun b c => (b, c, ())) (sinSpE64_eval (angles64 pi) (v# 1) (v# 0) (env0 x y))
      ((imSpE64_eval (v# 1) (v# 0) (infSgE64 (v# 0)) (env0 x y)).trans
        (congrArg (imSp64 x y) (infSgE64_eval (v# 0) (env0 x y))))
  exact run_special64 (f := sinFn h t a pi) rfl hf e

private theorem cos_special {x y : Binary64} (hf : ¬ (F64.Fin64 x ∧ F64.Fin64 y)) :
    (cosFn h t a pi).run x y =
      (cosSp64 (angles64 pi) x y, imSp64 x y (-sg64 y F64.inf64)) := by
  have e : (cosSpecialE pi).eval (env0 x y) =
      (cosSp64 (angles64 pi) x y, imSp64 x y (-sg64 y F64.inf64), ()) :=
    congrArg₂ (fun b c => (b, c, ())) (cosSpE64_eval (angles64 pi) (v# 1) (v# 0) (env0 x y))
      ((imSpE64_eval (v# 1) (v# 0) (.neg64 (infSgE64 (v# 0))) (env0 x y)).trans
        (congrArg (fun m : Binary64 => imSp64 x y (-m)) (infSgE64_eval (v# 0) (env0 x y))))
  exact run_special64 (f := cosFn h t a pi) rfl hf e

private theorem mix_inf {x y : Binary64} (h : Inf64 x ∧ NaN64 y ∨ NaN64 x ∧ Inf64 y) :
    Inf64 x ∨ Inf64 y := h.imp And.left And.right

private theorem sin_ends : CasinEnds64 (angles64 pi) (sinFn h t a pi).run := by
  refine ⟨fun x y hx h0 => ⟨fun hy => sin_zero h t a pi hx hy h0, fun hy => ?_⟩,
    fun x y hx hy h0 h1 => ?_, fun x y hx => ⟨fun hy => ?_, fun hy => ?_⟩, fun x y hx hy => ?_,
    fun x y hm => ?_, fun x y hx hy h0 hn => ?_⟩
  · rw [sin_special h t a pi (nfin_nan64 (.inr hy))]
    exact ⟨sinSp64_zero hx h0 hy, imSp64_nan (not_inf_fin64 hx) (not_inf_nan64 hy) (.inr hy)⟩
  · rw [sin_run h t a pi hx hy rfl (im_zero h a pi hx hy h0 h1)]
    exact sg64_zero hy h0
  · rw [sin_special h t a pi (nfin_inf64 (.inl hx)), sinSp64_inf_fin hx hy, imSp64_inf (.inl hx)]
  · rw [sin_special h t a pi (nfin_inf64 (.inl hx)), sinSp64_inf_inf hx hy, imSp64_inf (.inl hx)]
  · rw [sin_special h t a pi (nfin_inf64 (.inr hy)), sinSp64_fin_inf hx hy, imSp64_inf (.inr hy)]
  · rw [sin_special h t a pi (nfin_inf64 (mix_inf hm)), imSp64_inf (mix_inf hm)]
    exact ⟨sinSp64_mix hm, rfl⟩
  · rw [sin_special h t a pi (nfin_nan64 hn)]
    exact ⟨sinSp64_nan hx hy h0 hn, imSp64_nan hx hy hn⟩

private theorem cos_ends : CacosEnds64 (angles64 pi) (cosFn h t a pi).run := by
  have ip : Inf64 F64.inf64 := .inl rfl
  have im : Inf64 F64.ninf64 := .inr rfl
  refine ⟨fun x y hx hy h0 => ⟨fun h1 => cos_zero h t a pi hx hy h0 h1, fun h1 => ?_⟩,
    fun x y hi => ?_, fun y hy => ?_, fun y hy => ?_, fun x y hx hy => ?_,
    fun x y hm => ?_, fun x y hx h0 hy => ?_, fun x y hx hy h0 hn => ?_⟩
  · rw [cos_run h t a pi hx hy rfl (im_zero h a pi hx hy h0 h1)]
    exact sg64_neg_zero hy h0
  · rw [cos_special h t a pi (nfin_inf64 hi), imSp64_inf hi]
  · rw [cos_special h t a pi (nfin_inf64 (.inl ip)), cos_special h t a pi (nfin_inf64 (.inl im))]
    exact cosSp64_inf_fin hy
  · rw [cos_special h t a pi (nfin_inf64 (.inl ip)), cos_special h t a pi (nfin_inf64 (.inl im))]
    exact cosSp64_inf_inf hy
  · rw [cos_special h t a pi (nfin_inf64 (.inr hy))]; exact cosSp64_fin_inf hx hy
  · rw [cos_special h t a pi (nfin_inf64 (mix_inf hm))]; exact cosSp64_mix hm
  · rw [cos_special h t a pi (nfin_nan64 (.inr hy))]
    exact ⟨cosSp64_zero hx h0 hy, imSp64_nan (not_inf_fin64 hx) (not_inf_nan64 hy) (.inr hy)⟩
  · rw [cos_special h t a pi (nfin_nan64 hn)]
    exact ⟨cosSp64_nan hx hy h0 hn, imSp64_nan hx hy hn⟩

/-! ## The functions -/

/-- **`casin_pe4`.** Each part within 16 ulps at every finite argument, and the special values. -/
theorem casin_spec : CasinSpec64 (sinFn h t a false).run 4 :=
  ⟨fun _ _ hx hy => sin_fin h t a false hx hy, sin_ends h t a false⟩

/-- **`cacos_pe4`.** Likewise. -/
theorem cacos_spec : CacosSpec64 (cosFn h t a false).run 4 :=
  ⟨fun _ _ hx hy => cos_fin h t a false hx hy, cos_ends h t a false⟩

/-- **`casinpi_pe4`.** Likewise. -/
theorem casinpi_spec : CasinpiSpec64 (sinFn h t a true).run 4 := by
  refine ⟨fun x y hx hy => ?_, sin_ends h t a true⟩
  have := sin_fin h t a true hx hy
  unfold CClose64 at this ⊢
  obtain ⟨e1, e2⟩ := sideIm_div (casinC (c64 (x, y))) (F64.val y) (neg64 y)
  unfold casinpiC
  rw [e1, e2]
  exact this

/-- **`cacospi_pe4`.** Likewise. -/
theorem cacospi_spec : CacospiSpec64 (cosFn h t a true).run 4 := by
  refine ⟨fun x y hx hy => ?_, cos_ends h t a true⟩
  have := cos_fin h t a true hx hy
  unfold CClose64 at this ⊢
  obtain ⟨e1, e2⟩ := sideIm_div (cacosC (c64 (x, y))) (F64.val y) (!neg64 y)
  unfold cacospiC
  rw [e1, e2]
  exact this

/-- `mathri_casin_pe4` on the certified `hypot`, `atan2` and `asinh`. -/
def casinImpl : CImpl casin where
  fn := sinFn h t a false
  p := 4
  theorem_ := "Mathri.Complex.Asin.F64.PE4.casin_spec"
  sound := casin_spec h t a

/-- `mathri_cacos_pe4`, likewise. -/
def cacosImpl : CImpl cacos where
  fn := cosFn h t a false
  p := 4
  theorem_ := "Mathri.Complex.Asin.F64.PE4.cacos_spec"
  sound := cacos_spec h t a

/-- `mathri_casinpi_pe4`, likewise. -/
def casinpiImpl : CImpl casinpi where
  fn := sinFn h t a true
  p := 4
  theorem_ := "Mathri.Complex.Asin.F64.PE4.casinpi_spec"
  sound := casinpi_spec h t a

/-- `mathri_cacospi_pe4`, likewise. -/
def cacospiImpl : CImpl cacospi where
  fn := cosFn h t a true
  p := 4
  theorem_ := "Mathri.Complex.Asin.F64.PE4.cacospi_spec"
  sound := cacospi_spec h t a

end

end Mathri.Complex.Asin.F64.PE4
