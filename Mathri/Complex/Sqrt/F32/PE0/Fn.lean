/-
`csqrtf_pe0`: `t = √((hypot(x, y) + |x|)/2)` and `|y|/(2t)` in binary64, where nothing cancels,
overflows or underflows, each rounded once to binary32 as the real or the imaginary part, by the
sign of `x`. The imaginary part takes the sign of `y`, a zero's included.
-/
module

public import Mathri.Complex.Sqrt.Promise
import Mathri.F64.Cvt

@[expose] public section

namespace Mathri.Complex.Sqrt.F32.PE0

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val zero64 rndF extF)

/-- Both parts for finite `x = v# 1` and `y = v# 0`. -/
def mainE (h : Fn2D) : Exp [.f32, .f32] (.tup [.f32, .f32]) :=
  .note (.rem "the parts for |y| in binary64, rounded once; the imaginary part takes the sign of y") <|
  .unpack (names := ["re", "im"]) (partsE h (.ext (v# 1)) (abs64E (.ext (v# 0))))
    (pairE (.rnd (v# 1)) (.rnd (sgXE (v# 2) (v# 0))))

/-- Both parts where `x` or `y` is infinite or NaN. -/
def specialE : Exp [.f32, .f32] (.tup [.f32, .f32]) :=
  .note (.rem "an infinite y gives (+inf, y), whatever x") <|
  .ite (isInfE (v# 0)) (pairE (.f32 0x7f800000) (v# 0))
  (.note (.rem "x = +inf: (x, +-0 with the sign of y), the imaginary part NaN for a NaN y") <|
  .ite (isPInfE (v# 1))
    (pairE (v# 1) (.ite (isFinE (v# 0)) (sgE (v# 0) (.f32 0)) (.sub (v# 0) (v# 0))))
  (.note (.rem "x = -inf: (+0 or NaN, inf with the sign of y)") <|
  .ite (isNInfE (v# 1))
    (pairE (.ite (isFinE (v# 0)) (.f32 0) (.sub (v# 0) (v# 0))) (sgE (v# 0) (.f32 0x7f800000)))
    (.note (.rem "otherwise a part is a NaN: x - y makes both parts NaN") <|
    pairE (.sub (v# 1) (v# 0)) (.sub (v# 1) (v# 0)))))

/-- `csqrtf` on the certified `hypot`. -/
def fn (h : Hypot.CertifiedHypotCR) : Fn2I where
  name := "mathri_csqrtf_pe0"
  body := .ite (bothFinE (v# 1) (v# 0)) (mainE h.fn)
    (.call (ps := [.f32, .f32]) (params := ["x", "y"])
      "mathri_csqrtf_special" .cold specialE
      (.tcons (v# 1) (.tcons (v# 0) .tnil)))

private abbrev env0 (x y : Binary32) : Env [.f32, .f32] := .cons y (.cons x .nil)

section

variable (h : Hypot.CertifiedHypotCR)

private theorem main_run {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y) :
    (fn h).run x y = (rndF (partRe h.fn (extF x) (abs64F (extF y))),
      rndF (sgX y (partIm h.fn (extF x) (abs64F (extF y))))) := by
  have e : (mainE h.fn).eval (env0 x y) = (rndF (partRe h.fn (extF x) (abs64F (extF y))),
      rndF (sgX y (partIm h.fn (extF x) (abs64F (extF y)))), ()) := by
    have hp : (partsE h.fn (.ext (v# 1)) (abs64E (.ext (v# 0)))).eval (env0 x y) =
        (partRe h.fn (extF x) (abs64F (extF y)), partIm h.fn (extF x) (abs64F (extF y)), ()) :=
      partsE_eval h.fn _ _ _
    refine (unpack2 _ _ _ hp).trans ?_
    clear hp
    generalize partRe h.fn (extF x) (abs64F (extF y)) = a
    generalize partIm h.fn (extF x) (abs64F (extF y)) = b
    let ρ : Env [.f64, .f64, .f32, .f32] := .cons b (.cons a (env0 x y))
    exact congrArg (fun c => (rndF a, rndF c, ())) (sgXE_eval (v# 2) (v# 0) ρ)
  rw [run_fin (f := fn h) rfl hx hy]
  change (((mainE h.fn).eval (env0 x y)).1, ((mainE h.fn).eval (env0 x y)).2.1) = _
  rw [e]

open Classical in
private theorem special_run {x y : Binary32} (hf : ¬ (F32.Fin32 x ∧ F32.Fin32 y)) :
    (fn h).run x y =
      if Inf32 y then (F32.inf32, y)
      else if x = F32.inf32 then (x, if F32.Fin32 y then sg32 y F32.zero32 else y - y)
      else if x = F32.ninf32 then (if F32.Fin32 y then F32.zero32 else y - y, sg32 y F32.inf32)
      else (x - y, x - y) := by
  have e : specialE.eval (env0 x y) = if Inf32 y then (F32.inf32, y, ())
      else if x = F32.inf32 then (x, if F32.Fin32 y then sg32 y F32.zero32 else y - y, ())
      else if x = F32.ninf32 then (if F32.Fin32 y then F32.zero32 else y - y, sg32 y F32.inf32, ())
      else (x - y, x - y, ()) := by
    refine ite_ev (isInf_ev (v# 0) (env0 x y)) rfl (ite_ev (isPInfE_iff (env0 x y) (v# 1)) ?_
      (ite_ev (isNInfE_iff (env0 x y) (v# 1)) ?_ rfl))
    · exact congrArg (fun a => (x, a, ())) (ite_ev (isFinE_iff (env0 x y) (v# 0))
        (sgE_eval (v# 0) (.f32 0) (env0 x y)) rfl)
    · exact congrArg₂ (fun a b => (a, b, ())) (ite_ev (isFinE_iff (env0 x y) (v# 0)) rfl rfl)
        (sgE_eval (v# 0) (.f32 0x7f800000) (env0 x y))
  rw [run_special (f := fn h) rfl hf]
  change ((specialE.eval (env0 x y)).1, (specialE.eval (env0 x y)).2.1) = _
  rw [e]
  split_ifs <;> rfl

private theorem csqrtf_fin {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y) :
    CClose32 ((fn h).run x y) (sideIm (csqrtC (c32 (x, y))) (F32.val y) (neg32 y)) 0 := by
  have hu : Rel (extF x) (F32.val x) ((0 : ℕ) * U) := by
    obtain ⟨h1, h2⟩ := F64.ext_spec hx
    exact ⟨h1, by rw [h2]; simp⟩
  have h1 := partRe_near h.sound hu (rg32 hx) (ext_abs hy) (by norm_num) (by norm_num)
  have h2 := partIm_near h.sound hu (rg32 hx) (ext_abs hy) (by norm_num) (by norm_num)
  obtain ⟨n1, n2⟩ := neg32_val hy
  obtain ⟨s1, s2⟩ := sideIm_eq (w := csqrtC (c32 (x, y))) (fun h => csqrtC_im_nonneg h.le)
    csqrtC_im_nonpos n1 n2
  rw [main_run h hx hy]
  unfold CClose32
  rw [s1, s2]
  unfold c32
  rw [csqrtC_re, csqrtC_abs_im]
  exact ⟨h1.close32 (by norm_num), h2.close32_sg (by norm_num) y⟩

private theorem csqrtf_zero {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y)
    (h0 : F32.val y = 0) : (0 ≤ F32.val x → ((fn h).run x y).2 = y) ∧
      (F32.val x ≤ 0 → ((fn h).run x y).1 = F32.zero32) := by
  have hu : Rel (extF x) (F32.val x) ((0 : ℕ) * U) := by
    obtain ⟨h1, h2⟩ := F64.ext_spec hx
    exact ⟨h1, by rw [h2]; simp⟩
  have h1 := partRe_near h.sound hu (rg32 hx) (ext_abs hy) (by norm_num) (by norm_num)
  have h2 := partIm_near h.sound hu (rg32 hx) (ext_abs hy) (by norm_num) (by norm_num)
  have hn : Hypot.norm (F32.val x) 0 = |F32.val x| := by
    unfold Hypot.norm; simp [Real.sqrt_sq_eq_abs]
  rw [h0] at h1 h2
  rw [main_run h hx hy]
  constructor
  · intro hx0
    have := partIm_pz.zero h2.rel.1 (h2.zero (by rw [sqIm_eq, hn, abs_of_nonneg hx0]; simp))
    dsimp only
    rw [this]; exact rnd_sg_zero hy h0
  · intro hx0
    have := partRe_pz.zero h1.rel.1 (h1.zero (by rw [sqRe_eq, hn, abs_of_nonpos hx0]; simp))
    dsimp only
    rw [this]; exact rnd_zero32

private theorem csqrtf_ends : CsqrtEnds32 (fn h).run := by
  have hpn : F32.ninf32 ≠ F32.inf32 := by decide
  have fp : ¬ F32.Fin32 F32.inf32 := by decide
  have fn' : ¬ F32.Fin32 F32.ninf32 := by decide
  refine ⟨fun x y hx hy h0 => csqrtf_zero h hx hy h0, fun x y hy => ?_, fun y hy => ⟨?_, ?_⟩,
    fun y hy => ⟨?_, ?_, ?_, ?_⟩, fun x y hx hy hn => ?_⟩
  · rw [special_run h (fun h' => not_fin_inf hy h'.2), ite_eq_left hy]
  · rw [special_run h (fun h' => fp h'.1), ite_eq_right (not_inf_fin hy), ite_eq_left rfl,
      ite_eq_left hy]
  · rw [special_run h (fun h' => fn' h'.1), ite_eq_right (not_inf_fin hy), ite_eq_right hpn,
      ite_eq_left rfl, ite_eq_left hy]
  · rw [special_run h (fun h' => fp h'.1), ite_eq_right (not_inf_nan hy), ite_eq_left rfl]
  · rw [special_run h (fun h' => fp h'.1), ite_eq_right (not_inf_nan hy), ite_eq_left rfl,
      ite_eq_right (not_fin_nan hy)]
    exact nan_sub' (.inl hy)
  · rw [special_run h (fun h' => fn' h'.1), ite_eq_right (not_inf_nan hy), ite_eq_right hpn,
      ite_eq_left rfl, ite_eq_right (not_fin_nan hy)]
    exact nan_sub' (.inl hy)
  · rw [special_run h (fun h' => fn' h'.1), ite_eq_right (not_inf_nan hy), ite_eq_right hpn,
      ite_eq_left rfl]
    exact inf_sg y
  · rw [special_run h (fun h' => hn.elim (fun k => not_fin_nan k h'.1) (fun k => not_fin_nan k h'.2)),
      ite_eq_right hy, ite_eq_right (fun h' => hx (.inl h')), ite_eq_right (fun h' => hx (.inr h'))]
    exact ⟨nan_sub' hn, nan_sub' hn⟩

/-- **`csqrtf_pe0`.** Each part within one ulp at every finite argument, and the special values of
Annex G. -/
theorem fn_spec : CsqrtSpec32 (fn h).run 0 :=
  ⟨fun _ _ hx hy => csqrtf_fin h hx hy, csqrtf_ends h⟩

/-- `mathri_csqrtf_pe0` on the certified `hypot`. -/
def impl : CImpl csqrtf where
  fn := fn h
  p := 0
  theorem_ := "Mathri.Complex.Sqrt.F32.PE0.fn_spec"
  sound := fn_spec h

end

end Mathri.Complex.Sqrt.F32.PE0
