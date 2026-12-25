/-
`casinf_pe0`, `cacosf_pe0`, `casinpif_pe0` and `cacospif_pe0`: the magnitudes of both parts in binary64
(`Mathri.Complex.Asin.F32.Core`), each rounded once to binary32, the signs of `x` and `y` set last.
-/
module

public import Mathri.Complex.Asin.Promise
public import Mathri.Complex.Asin.F32.Core
public import Mathri.Complex.Asin.F32.Special
import Mathri.Complex.Asin.Signs
import Mathri.F64.Cvt

@[expose] public section

namespace Mathri.Complex.Asin.F32.PE0

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val zero64 rndF extF)
open Mathri.Real (atan2R)

/-! ## The programs -/

/-- `arcsin` for finite `x = v# 1` and `y = v# 0`. -/
def sinMainE (h t : Fn2D) (a : Fn1D) (pi : Bool) : Exp [.f32, .f32] (.tup [.f32, .f32]) :=
  .note (.rem "magnitudes for |y|; then the signs of x and of y") <|
  .unpack (names := ["re", "im"]) (asinE h t a pi (.ext (v# 1)) (abs64E (.ext (v# 0))))
    (pairE (.rnd (sgXE (v# 3) (v# 1))) (.rnd (sgXE (v# 2) (v# 0))))

/-- `arccos`, likewise. -/
def cosMainE (h t : Fn2D) (a : Fn1D) (pi : Bool) : Exp [.f32, .f32] (.tup [.f32, .f32]) :=
  .note (.rem "both parts for |y|, nonnegative; then Im takes the sign of -y") <|
  .unpack (names := ["re", "im"]) (acosE h t a pi (.ext (v# 1)) (abs64E (.ext (v# 0))))
    (pairE (.rnd (v# 1)) (.rnd (sgXE (v# 2) (.neg64 (v# 0)))))

/-- `arcsin` where a part is infinite or NaN. -/
def sinSpecialE (pi : Bool) : Exp [.f32, .f32] (.tup [.f32, .f32]) :=
  .note (.rem "Annex G values from a table of angles; NaN otherwise") <|
  pairE (sinSpE (angles pi) (v# 1) (v# 0)) (imSpE (v# 1) (v# 0) (infSgE (v# 0)))

/-- `arccos`, likewise. -/
def cosSpecialE (pi : Bool) : Exp [.f32, .f32] (.tup [.f32, .f32]) :=
  .note (.rem "Annex G values from a table of angles; NaN otherwise") <|
  pairE (cosSpE (angles pi) (v# 1) (v# 0)) (imSpE (v# 1) (v# 0) (.neg (infSgE (v# 0))))

/-- `casinf`, or `casinpif`, on the certified `hypot`, `atan2` and `asinh`. -/
def sinFn (h : Hypot.CertifiedHypotCR) (t : Atan2.CertifiedAtan2CR) (a : Asinh.CertifiedAsinhCR)
    (pi : Bool) : Fn2I where
  name := if pi then "mathri_casinpif_pe0" else "mathri_casinf_pe0"
  body := .ite (bothFinE (v# 1) (v# 0)) (sinMainE h.fn t.fn a.fn pi)
    (.call (ps := [.f32, .f32]) (params := ["x", "y"])
      (if pi then "mathri_casinpif_special" else "mathri_casinf_special")
      .cold (sinSpecialE pi) (.tcons (v# 1) (.tcons (v# 0) .tnil)))

/-- `cacosf`, or `cacospif`, likewise. -/
def cosFn (h : Hypot.CertifiedHypotCR) (t : Atan2.CertifiedAtan2CR) (a : Asinh.CertifiedAsinhCR)
    (pi : Bool) : Fn2I where
  name := if pi then "mathri_cacospif_pe0" else "mathri_cacosf_pe0"
  body := .ite (bothFinE (v# 1) (v# 0)) (cosMainE h.fn t.fn a.fn pi)
    (.call (ps := [.f32, .f32]) (params := ["x", "y"])
      (if pi then "mathri_cacospif_special" else "mathri_cacosf_special")
      .cold (cosSpecialE pi) (.tcons (v# 1) (.tcons (v# 0) .tnil)))

private abbrev env0 (x y : Binary32) : Env [.f32, .f32] := .cons y (.cons x .nil)

section

variable (h : Hypot.CertifiedHypotCR) (t : Atan2.CertifiedAtan2CR) (a : Asinh.CertifiedAsinhCR)
  (pi : Bool)

/-! ## Finite arguments -/

private theorem sin_run {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y) {p q : Binary64}
    (hp : sinF h.fn t.fn pi (extF x) (abs64F (extF y)) = p)
    (hq : imF h.fn a.fn pi (extF x) (abs64F (extF y)) = q) :
    (sinFn h t a pi).run x y = (rndF (sgX x p), rndF (sgX y q)) := by
  have e1 : (asinE h.fn t.fn a.fn pi (.ext (v# 1)) (abs64E (.ext (v# 0)))).eval (env0 x y) =
      (p, q, ()) := by
    rw [← hp, ← hq]; exact asinE_eval h.fn t.fn a.fn pi _ _ _ _ _ rfl rfl
  clear hp hq
  have e : (sinMainE h.fn t.fn a.fn pi).eval (env0 x y) = (rndF (sgX x p), rndF (sgX y q), ()) := by
    refine (unpack2 _ _ _ e1).trans ?_
    let ρ : Env [.f64, .f64, .f32, .f32] := .cons q (.cons p (env0 x y))
    exact congrArg₂ (fun b c => (rndF b, rndF c, ())) (sgXE_eval (v# 3) (v# 1) ρ)
      (sgXE_eval (v# 2) (v# 0) ρ)
  rw [run_fin (f := sinFn h t a pi) rfl hx hy]
  change (((sinMainE h.fn t.fn a.fn pi).eval (env0 x y)).1,
    ((sinMainE h.fn t.fn a.fn pi).eval (env0 x y)).2.1) = _
  rw [e]

private theorem cos_run {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y) {p q : Binary64}
    (hp : cosF h.fn t.fn pi (extF x) (abs64F (extF y)) = p)
    (hq : imF h.fn a.fn pi (extF x) (abs64F (extF y)) = q) :
    (cosFn h t a pi).run x y = (rndF p, rndF (sgX y (-q))) := by
  have e1 : (acosE h.fn t.fn a.fn pi (.ext (v# 1)) (abs64E (.ext (v# 0)))).eval (env0 x y) =
      (p, q, ()) := by
    rw [← hp, ← hq]; exact acosE_eval h.fn t.fn a.fn pi _ _ _ _ _ rfl rfl
  clear hp hq
  have e : (cosMainE h.fn t.fn a.fn pi).eval (env0 x y) = (rndF p, rndF (sgX y (-q)), ()) := by
    refine (unpack2 _ _ _ e1).trans ?_
    let ρ : Env [.f64, .f64, .f32, .f32] := .cons q (.cons p (env0 x y))
    exact congrArg (fun c => (rndF p, rndF c, ())) (sgXE_eval (v# 2) (.neg64 (v# 0)) ρ)
  rw [run_fin (f := cosFn h t a pi) rfl hx hy]
  change (((cosMainE h.fn t.fn a.fn pi).eval (env0 x y)).1,
    ((cosMainE h.fn t.fn a.fn pi).eval (env0 x y)).2.1) = _
  rw [e]

private theorem sin_fin {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y) :
    CClose32 ((sinFn h t a pi).run x y)
      ⟨scR pi (sideIm (casinC (c32 (x, y))) (F32.val y) (neg32 y)).re,
        scR pi (sideIm (casinC (c32 (x, y))) (F32.val y) (neg32 y)).im⟩ 0 := by
  have h1 := sin_near (pi := pi) h.sound t.sound hx hy
  have h2 := im_near (pi := pi) h.sound a.sound hx hy
  obtain ⟨n1, n2⟩ := neg32_val hx
  obtain ⟨n3, n4⟩ := neg32_val hy
  obtain ⟨s1, s2⟩ := casin_side n1 n2 n3 n4
  rw [sin_run h t a pi hx hy rfl rfl]
  unfold CClose32 c32
  rw [s1, s2, scR_ite, scR_ite]
  exact ⟨h1.close32_sg (by norm_num) x, h2.close32_sg (by norm_num) y⟩

private theorem cos_fin {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y) :
    CClose32 ((cosFn h t a pi).run x y)
      ⟨scR pi (sideIm (cacosC (c32 (x, y))) (F32.val y) (!neg32 y)).re,
        scR pi (sideIm (cacosC (c32 (x, y))) (F32.val y) (!neg32 y)).im⟩ 0 := by
  have h1 := cos_near (pi := pi) h.sound t.sound hx hy
  have h2 := im_near (pi := pi) h.sound a.sound hx hy
  obtain ⟨n3, n4⟩ := neg32_val hy
  obtain ⟨s1, s2⟩ := cacos_side (x := F32.val x) n3 n4
  rw [cos_run h t a pi hx hy rfl rfl]
  unfold CClose32 c32
  rw [s1, s2]
  refine ⟨h1.close32 (by norm_num), ?_⟩
  have := h2.close32_sg' (by norm_num) y
  dsimp only
  cases hn : neg32 y <;> rw [hn] at this
  · simp only [Bool.false_eq_true, ite_false] at this ⊢; rwa [scR_neg]
  · simp only [ite_true] at this ⊢; exact this

private theorem im_zero {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y)
    (h0 : F32.val y = 0) (h1 : |F32.val x| ≤ 1) :
    imF h.fn a.fn pi (extF x) (abs64F (extF y)) = zero64 := by
  have h2 := im_near (pi := pi) h.sound a.sound hx hy
  refine (imF_pz _ _).zero h2.rel.1 (h2.zero ?_)
  rw [h0, asS_zero h1, Real.arsinh_zero, scR_zero]

private theorem sin_zero {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y)
    (h0 : F32.val x = 0) : ((sinFn h t a pi).run x y).1 = x := by
  have h1 := sin_near (pi := pi) h.sound t.sound hx hy
  have := (sinF_pz _ _).zero h1.rel.1 (h1.zero (by
    rw [h0, abs_zero, atan2R_zero_left (asN_nonneg _ _), scR_zero]))
  rw [sin_run h t a pi hx hy this rfl]
  exact rnd_sg_zero hx h0

private theorem cos_zero {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y)
    (h0 : F32.val y = 0) (h1 : 1 ≤ F32.val x) :
    ((cosFn h t a pi).run x y).1 = F32.zero32 := by
  have h2 := cos_near (pi := pi) h.sound t.sound hx hy
  have := (cosF_pz _ _).zero h2.rel.1 (h2.zero (by rw [h0, acR_zero h1, scR_zero]))
  rw [cos_run h t a pi hx hy this rfl]
  exact rnd_zero32

/-! ## The special values -/

private theorem sin_special {x y : Binary32} (hf : ¬ (F32.Fin32 x ∧ F32.Fin32 y)) :
    (sinFn h t a pi).run x y =
      (sinSp (angles pi) x y, imSp x y (sg32 y F32.inf32)) := by
  have e : (sinSpecialE pi).eval (env0 x y) =
      (sinSp (angles pi) x y, imSp x y (sg32 y F32.inf32), ()) :=
    congrArg₂ (fun b c => (b, c, ())) (sinSpE_eval (angles pi) (v# 1) (v# 0) (env0 x y))
      ((imSpE_eval (v# 1) (v# 0) (infSgE (v# 0)) (env0 x y)).trans
        (congrArg (imSp x y) (infSgE_eval (v# 0) (env0 x y))))
  rw [run_special (f := sinFn h t a pi) rfl hf]
  change (((sinSpecialE pi).eval (env0 x y)).1, ((sinSpecialE pi).eval (env0 x y)).2.1) = _
  rw [e]

private theorem cos_special {x y : Binary32} (hf : ¬ (F32.Fin32 x ∧ F32.Fin32 y)) :
    (cosFn h t a pi).run x y =
      (cosSp (angles pi) x y, imSp x y (-sg32 y F32.inf32)) := by
  have e : (cosSpecialE pi).eval (env0 x y) =
      (cosSp (angles pi) x y, imSp x y (-sg32 y F32.inf32), ()) :=
    congrArg₂ (fun b c => (b, c, ())) (cosSpE_eval (angles pi) (v# 1) (v# 0) (env0 x y))
      ((imSpE_eval (v# 1) (v# 0) (.neg (infSgE (v# 0))) (env0 x y)).trans
        (congrArg (fun m : Binary32 => imSp x y (-m)) (infSgE_eval (v# 0) (env0 x y))))
  rw [run_special (f := cosFn h t a pi) rfl hf]
  change (((cosSpecialE pi).eval (env0 x y)).1, ((cosSpecialE pi).eval (env0 x y)).2.1) = _
  rw [e]

private theorem mix_inf {x y : Binary32} (h : Inf32 x ∧ NaN32 y ∨ NaN32 x ∧ Inf32 y) :
    Inf32 x ∨ Inf32 y := h.imp And.left And.right

private theorem sin_ends : CasinEnds32 (angles pi) (sinFn h t a pi).run := by
  refine ⟨fun x y hx h0 => ⟨fun hy => sin_zero h t a pi hx hy h0, fun hy => ?_⟩,
    fun x y hx hy h0 h1 => ?_, fun x y hx => ⟨fun hy => ?_, fun hy => ?_⟩, fun x y hx hy => ?_,
    fun x y hm => ?_, fun x y hx hy h0 hn => ?_⟩
  · rw [sin_special h t a pi (nfin_nan (.inr hy))]
    exact ⟨sinSp_zero hx h0 hy, imSp_nan (not_inf_fin hx) (not_inf_nan hy) (.inr hy)⟩
  · rw [sin_run h t a pi hx hy rfl (im_zero h a pi hx hy h0 h1)]
    exact rnd_sg_zero hy h0
  · rw [sin_special h t a pi (nfin_inf (.inl hx)), sinSp_inf_fin hx hy, imSp_inf (.inl hx)]
  · rw [sin_special h t a pi (nfin_inf (.inl hx)), sinSp_inf_inf hx hy, imSp_inf (.inl hx)]
  · rw [sin_special h t a pi (nfin_inf (.inr hy)), sinSp_fin_inf hx hy, imSp_inf (.inr hy)]
  · rw [sin_special h t a pi (nfin_inf (mix_inf hm)), imSp_inf (mix_inf hm)]
    exact ⟨sinSp_mix hm, rfl⟩
  · rw [sin_special h t a pi (nfin_nan hn)]
    exact ⟨sinSp_nan hx hy h0 hn, imSp_nan hx hy hn⟩

private theorem cos_ends : CacosEnds32 (angles pi) (cosFn h t a pi).run := by
  have ip : Inf32 F32.inf32 := .inl rfl
  have im : Inf32 F32.ninf32 := .inr rfl
  refine ⟨fun x y hx hy h0 => ⟨fun h1 => cos_zero h t a pi hx hy h0 h1, fun h1 => ?_⟩,
    fun x y hi => ?_, fun y hy => ?_, fun y hy => ?_, fun x y hx hy => ?_,
    fun x y hm => ?_, fun x y hx h0 hy => ?_, fun x y hx hy h0 hn => ?_⟩
  · rw [cos_run h t a pi hx hy rfl (im_zero h a pi hx hy h0 h1)]
    exact rnd_sg_zero' hy h0
  · rw [cos_special h t a pi (nfin_inf hi), imSp_inf hi]
  · rw [cos_special h t a pi (nfin_inf (.inl ip)), cos_special h t a pi (nfin_inf (.inl im))]
    exact cosSp_inf_fin hy
  · rw [cos_special h t a pi (nfin_inf (.inl ip)), cos_special h t a pi (nfin_inf (.inl im))]
    exact cosSp_inf_inf hy
  · rw [cos_special h t a pi (nfin_inf (.inr hy))]; exact cosSp_fin_inf hx hy
  · rw [cos_special h t a pi (nfin_inf (mix_inf hm))]; exact cosSp_mix hm
  · rw [cos_special h t a pi (nfin_nan (.inr hy))]
    exact ⟨cosSp_zero hx h0 hy, imSp_nan (not_inf_fin hx) (not_inf_nan hy) (.inr hy)⟩
  · rw [cos_special h t a pi (nfin_nan hn)]
    exact ⟨cosSp_nan hx hy h0 hn, imSp_nan hx hy hn⟩

/-! ## The functions -/

/-- **`casinf_pe0`.** Each part within one ulp at every finite argument, and the special values. -/
theorem casinf_spec : CasinSpec32 (sinFn h t a false).run 0 :=
  ⟨fun _ _ hx hy => sin_fin h t a false hx hy, sin_ends h t a false⟩

/-- **`cacosf_pe0`.** Likewise. -/
theorem cacosf_spec : CacosSpec32 (cosFn h t a false).run 0 :=
  ⟨fun _ _ hx hy => cos_fin h t a false hx hy, cos_ends h t a false⟩

/-- **`casinpif_pe0`.** Likewise. -/
theorem casinpif_spec : CasinpiSpec32 (sinFn h t a true).run 0 := by
  refine ⟨fun x y hx hy => ?_, sin_ends h t a true⟩
  have := sin_fin h t a true hx hy
  unfold CClose32 at this ⊢
  obtain ⟨e1, e2⟩ := sideIm_div (casinC (c32 (x, y))) (F32.val y) (neg32 y)
  unfold casinpiC
  rw [e1, e2]
  exact this

/-- **`cacospif_pe0`.** Likewise. -/
theorem cacospif_spec : CacospiSpec32 (cosFn h t a true).run 0 := by
  refine ⟨fun x y hx hy => ?_, cos_ends h t a true⟩
  have := cos_fin h t a true hx hy
  unfold CClose32 at this ⊢
  obtain ⟨e1, e2⟩ := sideIm_div (cacosC (c32 (x, y))) (F32.val y) (!neg32 y)
  unfold cacospiC
  rw [e1, e2]
  exact this

/-- `mathri_casinf_pe0` on the certified `hypot`, `atan2` and `asinh`. -/
def casinfImpl : CImpl casinf where
  fn := sinFn h t a false
  p := 0
  theorem_ := "Mathri.Complex.Asin.F32.PE0.casinf_spec"
  sound := casinf_spec h t a

/-- `mathri_cacosf_pe0`, likewise. -/
def cacosfImpl : CImpl cacosf where
  fn := cosFn h t a false
  p := 0
  theorem_ := "Mathri.Complex.Asin.F32.PE0.cacosf_spec"
  sound := cacosf_spec h t a

/-- `mathri_casinpif_pe0`, likewise. -/
def casinpifImpl : CImpl casinpif where
  fn := sinFn h t a true
  p := 0
  theorem_ := "Mathri.Complex.Asin.F32.PE0.casinpif_spec"
  sound := casinpif_spec h t a

/-- `mathri_cacospif_pe0`, likewise. -/
def cacospifImpl : CImpl cacospif where
  fn := cosFn h t a true
  p := 0
  theorem_ := "Mathri.Complex.Asin.F32.PE0.cacospif_spec"
  sound := cacospif_spec h t a

end

end Mathri.Complex.Asin.F32.PE0
