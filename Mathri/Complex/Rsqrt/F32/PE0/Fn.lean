/-
`crsqrtf_pe0`: with the parts `a + ib` of `√z` in binary64 (`Mathri.Complex.Sqrt.Parts`), the parts of
`1/√z = (a - ib)/(a² + b²)`, each rounded once to binary32. Nothing cancels, overflows or underflows
in binary64.
-/
module

public import Mathri.Complex.Rsqrt.Promise
import Mathri.F64.Cvt

@[expose] public section

namespace Mathri.Complex.Rsqrt.F32.PE0

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val zero64 rndF extF)

/-- Both parts for finite `x = v# 1` and `y = v# 0`, not both 0. -/
def mainE (h : Fn2D) : Exp [.f32, .f32] (.tup [.f32, .f32]) :=
  .note (.rem "sqrt(x + i|y|) = a + ib in binary64; 1/sqrt z = (a - ib) / (a^2 + b^2)") <|
  .unpack (names := ["a", "b"]) (partsE h (.ext (v# 1)) (abs64E (.ext (v# 0))))
    (.let_ "den" (.add64 (.mul64 (v# 1) (v# 1)) (.mul64 (v# 0) (v# 0)))
      (pairE (.rnd (abs64E (.div64 (v# 2) (v# 0)))) (.rnd (sgXE (v# 3) (.neg64 (abs64E (.div64 (v# 1) (v# 0))))))))

/-- Finite arguments: the pole at 0 apart. -/
def finE (h : Fn2D) : Exp [.f32, .f32] (.tup [.f32, .f32]) :=
  .note (.rem "the pole at 0 gives (+inf, -y) and raises divide-by-zero") <|
  .ite (.ite (isZeroE (v# 1)) (isZeroE (v# 0)) (.bconst false))
    (pairE (.flag .divByZero (v# 1) (.f32 0x7f800000)) (.neg (v# 0))) (mainE h)

/-- Both parts where `x` or `y` is infinite or NaN. -/
def specialE : Exp [.f32, .f32] (.tup [.f32, .f32]) :=
  .note (.rem "an infinite part gives (+0, +-0 with the sign opposite to that of y)") <|
  .ite (.ite (isInfE (v# 1)) (.bconst true) (isInfE (v# 0)))
    (pairE (.f32 0) (.neg (sgE (v# 0) (.f32 0))))
    (.note (.rem "otherwise a part is a NaN: x - y makes both parts NaN") <|
    pairE (.sub (v# 1) (v# 0)) (.sub (v# 1) (v# 0)))

/-- `crsqrtf` on the certified `hypot`. -/
def fn (h : Hypot.CertifiedHypotCR) : Fn2I where
  name := "mathri_crsqrtf_pe0"
  body := .ite (bothFinE (v# 1) (v# 0)) (finE h.fn)
    (.call (ps := [.f32, .f32]) (params := ["x", "y"])
      "mathri_crsqrtf_special" .cold specialE
      (.tcons (v# 1) (.tcons (v# 0) .tnil)))

private abbrev env0 (x y : Binary32) : Env [.f32, .f32] := .cons y (.cons x .nil)

section

variable (h : Hypot.CertifiedHypotCR)

/-- `a² + b²`. -/
private def den (a b : Binary64) : Binary64 := a * a + b * b

private theorem zero_iff (x y : Binary32) :
    (Exp.ite (isZeroE (v# 1)) (isZeroE (v# 0)) (.bconst false)).eval (env0 x y) = true ↔
      (F32.Fin32 x ∧ F32.val x = 0) ∧ F32.Fin32 y ∧ F32.val y = 0 := by
  have h1 := isZeroE_iff (env0 x y) (v# 1)
  have h2 := isZeroE_iff (env0 x y) (v# 0)
  change (if (isZeroE (v# 1)).eval (env0 x y) = true then (isZeroE (v# 0)).eval (env0 x y)
    else false) = true ↔ _
  by_cases k : (isZeroE (v# 1)).eval (env0 x y) = true
  · rw [ite_eq_left k]; exact ⟨fun k' => ⟨h1.1 k, h2.1 k'⟩, fun k' => h2.2 k'.2⟩
  · rw [ite_eq_right k]; exact ⟨fun k' => absurd k' (by decide), fun k' => absurd (h1.2 k'.1) k⟩

private theorem main_run {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y)
    (h0 : ¬ (F32.val x = 0 ∧ F32.val y = 0)) {a b : Binary64}
    (ha : partRe h.fn (extF x) (abs64F (extF y)) = a)
    (hb : partIm h.fn (extF x) (abs64F (extF y)) = b) :
    (fn h).run x y = (rndF (abs64F (a / den a b)), rndF (sgX y (-abs64F (b / den a b)))) := by
  have hp : (partsE h.fn (.ext (v# 1)) (abs64E (.ext (v# 0)))).eval (env0 x y) = (a, b, ()) := by
    rw [← ha, ← hb]; exact partsE_eval h.fn _ _ _
  have e : (mainE h.fn).eval (env0 x y) =
      (rndF (abs64F (a / den a b)), rndF (sgX y (-abs64F (b / den a b))), ()) := by
    refine (unpack2 _ _ _ hp).trans ?_
    clear hp
    let ρ : Env [.f64, .f64, .f64, .f32, .f32] := .cons (den a b) (.cons b (.cons a (env0 x y)))
    exact congrArg (fun c => (rndF (abs64F (a / den a b)), rndF c, ()))
      (sgXE_eval (v# 3) (.neg64 (abs64E (.div64 (v# 1) (v# 0)))) ρ)
  have e' : (finE h.fn).eval (env0 x y) = (mainE h.fn).eval (env0 x y) :=
    ite_f (fun h' => h0 (((zero_iff x y).1 h').imp And.right And.right))
  rw [run_fin (f := fn h) rfl hx hy]
  change (((finE h.fn).eval (env0 x y)).1, ((finE h.fn).eval (env0 x y)).2.1) = _
  rw [e', e]

private theorem pole_run {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y)
    (h0 : F32.val x = 0) (h1 : F32.val y = 0) : (fn h).run x y = (F32.inf32, -y) := by
  have e' : (finE h.fn).eval (env0 x y) = (F32.inf32, -y, ()) :=
    ite_t ((zero_iff x y).2 ⟨⟨hx, h0⟩, hy, h1⟩)
  rw [run_fin (f := fn h) rfl hx hy]
  change (((finE h.fn).eval (env0 x y)).1, ((finE h.fn).eval (env0 x y)).2.1) = _
  rw [e']

open Classical in
private theorem special_run {x y : Binary32} (hf : ¬ (F32.Fin32 x ∧ F32.Fin32 y)) :
    (fn h).run x y =
      if Inf32 x ∨ Inf32 y then (F32.zero32, -sg32 y F32.zero32) else (x - y, x - y) := by
  have hi : (Exp.ite (isInfE (v# 1)) (.bconst true) (isInfE (v# 0))).eval (env0 x y) = true ↔
      Inf32 x ∨ Inf32 y := by
    have h1 := isInf_ev (v# 1) (env0 x y)
    have h2 := isInf_ev (v# 0) (env0 x y)
    change (if (isInfE (v# 1)).eval (env0 x y) = true then true
      else (isInfE (v# 0)).eval (env0 x y)) = true ↔ _
    by_cases k : (isInfE (v# 1)).eval (env0 x y) = true
    · rw [ite_eq_left k]; exact ⟨fun _ => .inl (h1.1 k), fun _ => rfl⟩
    · rw [ite_eq_right k]
      exact ⟨fun k' => .inr (h2.1 k'), fun k' => h2.2 (k'.resolve_left (fun q => k (h1.2 q)))⟩
  have e : specialE.eval (env0 x y) =
      if Inf32 x ∨ Inf32 y then (F32.zero32, -sg32 y F32.zero32, ()) else (x - y, x - y, ()) :=
    ite_ev hi (congrArg (fun a : Binary32 => (F32.zero32, -a, ()))
      (sgE_eval (v# 0) (.f32 0) (env0 x y))) rfl
  rw [run_special (f := fn h) rfl hf]
  change ((specialE.eval (env0 x y)).1, (specialE.eval (env0 x y)).2.1) = _
  rw [e]
  split_ifs <;> rfl

private theorem parts_near {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y) :
    Nr 6 302 (partRe h.fn (extF x) (abs64F (extF y))) (sqRe (F32.val x) (F32.val y)) ∧
      Nr 6 302 (partIm h.fn (extF x) (abs64F (extF y))) (sqIm (F32.val x) (F32.val y)) := by
  have hu : Rel (extF x) (F32.val x) ((0 : ℕ) * U) := by
    obtain ⟨h1, h2⟩ := F64.ext_spec hx
    exact ⟨h1, by rw [h2]; simp⟩
  exact ⟨partRe_near h.sound hu (rg32 hx) (ext_abs hy) (by norm_num) (by norm_num),
    partIm_near h.sound hu (rg32 hx) (ext_abs hy) (by norm_num) (by norm_num)⟩

/-- The two quotients. -/
private theorem quot_near {a b : Binary64} {r s : ℝ} (ha : Nr 6 302 a r) (hb : Nr 6 302 b s)
    (h0 : r * r + s * s ≠ 0) :
    Nr 21 907 (abs64F (a / den a b)) (r / (r * r + s * s)) ∧ Nr 21 907 (abs64F (b / den a b)) (s / (r * r + s * s)) := by
  have hd := (ha.mul ha (by norm_num) (by norm_num)).add (hb.mul hb (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)
  exact ⟨(ha.div hd h0 (by norm_num) (by norm_num)).absF (by norm_num),
    (hb.div hd h0 (by norm_num) (by norm_num)).absF (by norm_num)⟩

private theorem crsqrtf_fin {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y)
    (h0 : ¬ (F32.val x = 0 ∧ F32.val y = 0)) :
    CClose32 ((fn h).run x y) (sideIm (crsqrtC (c32 (x, y))) (F32.val y) (!neg32 y)) 0 := by
  obtain ⟨h1, h2⟩ := parts_near h hx hy
  obtain ⟨q1, q2⟩ := quot_near h1 h2 (den_ne h0)
  obtain ⟨n1, n2⟩ := neg32_val hy
  obtain ⟨i1, i2⟩ := crsqrtC_im_sign (F32.val x) (F32.val y)
  obtain ⟨s1, s2⟩ := sideIm_eq' (w := crsqrtC (c32 (x, y))) i1 i2 n1 n2
  rw [main_run h hx hy h0 rfl rfl]
  unfold CClose32
  rw [s1, s2]
  unfold c32
  rw [crsqrtC_re, crsqrtC_abs_im]
  exact ⟨q1.close32 (by norm_num), q2.close32_sg' (by norm_num) y⟩

private theorem crsqrtf_zero {x y : Binary32} (hx : F32.Fin32 x) (hy : F32.Fin32 y)
    (h0 : F32.val y = 0) : (0 < F32.val x → ((fn h).run x y).2 = -y) ∧
      (F32.val x < 0 → ((fn h).run x y).1 = F32.zero32) := by
  obtain ⟨h1, h2⟩ := parts_near h hx hy
  have hn : Hypot.norm (F32.val x) 0 = |F32.val x| := by
    unfold Hypot.norm; simp [Real.sqrt_sq_eq_abs]
  constructor
  · intro hx0
    have hne : ¬ (F32.val x = 0 ∧ F32.val y = 0) := fun h => hx0.ne' h.1
    obtain ⟨-, q2⟩ := quot_near h1 h2 (den_ne hne)
    have hz : sqIm (F32.val x) (F32.val y) = 0 := by
      rw [h0, sqIm_eq, hn, abs_of_nonneg hx0.le]; simp
    rw [main_run h hx hy hne rfl rfl]
    have := (abs64F_pz _).zero q2.rel.1 (q2.zero (by rw [hz]; exact zero_div _))
    dsimp only
    rw [this]; exact rnd_sg_zero' hy h0
  · intro hx0
    have hne : ¬ (F32.val x = 0 ∧ F32.val y = 0) := fun h => hx0.ne h.1
    obtain ⟨q1, -⟩ := quot_near h1 h2 (den_ne hne)
    have hz : sqRe (F32.val x) (F32.val y) = 0 := by
      rw [h0, sqRe_eq, hn, abs_of_nonpos hx0.le]; simp
    rw [main_run h hx hy hne rfl rfl]
    have := (abs64F_pz _).zero q1.rel.1 (q1.zero (by rw [hz]; exact zero_div _))
    dsimp only
    rw [this]; exact rnd_zero32

private theorem crsqrtf_ends : CrsqrtEnds32 (fn h).run := by
  refine ⟨fun x y hx h0 hy h1 => pole_run h hx hy h0 h1,
    fun x y hx hy h0 => crsqrtf_zero h hx hy h0, fun x y hi => ?_, fun x y hx hy hn => ?_⟩
  · rw [special_run h (fun h' => hi.elim (fun k => not_fin_inf k h'.1)
      (fun k => not_fin_inf k h'.2)), ite_eq_left hi]
  · rw [special_run h (fun h' => hn.elim (fun k => not_fin_nan k h'.1) (fun k => not_fin_nan k h'.2)),
      ite_eq_right (not_or.2 ⟨hx, hy⟩)]
    exact ⟨nan_sub' hn, nan_sub' hn⟩

/-- **`crsqrtf_pe0`.** Each part within one ulp at every finite argument but 0, the pole there, and
the special values. -/
theorem fn_spec : CrsqrtSpec32 (fn h).run 0 :=
  ⟨fun _ _ hx hy h0 => crsqrtf_fin h hx hy h0, crsqrtf_ends h⟩

/-- `mathri_crsqrtf_pe0` on the certified `hypot`. -/
def impl : CImpl crsqrtf where
  fn := fn h
  p := 0
  theorem_ := "Mathri.Complex.Rsqrt.F32.PE0.fn_spec"
  sound := fn_spec h

end

end Mathri.Complex.Rsqrt.F32.PE0
