/-
`csqrt_pe2`: `T = d √(hypot(cx, cy) + c|x|)`, with the scales `c` and `d` that keep it off overflow
and underflow (`Mathri.Complex.Sqrt.Scale`), and `|y|/(2T)`: the real and the imaginary part by the
sign of `x`. The errors are `2U` for `T` and `3U` and half the least subnormal for the quotient, with
`U` a little above `2^-53`, so at most 4 ulps. The imaginary part takes the sign of `y`.
-/
module

public import Mathri.Complex.Sqrt.Promise
public import Mathri.Complex.Sqrt.Parts64

@[expose] public section

namespace Mathri.Complex.Sqrt.F64.PE2

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val zero64)

/-- The larger and the smaller part of the root in magnitude, for `|x| = v# 1` and `|y| = v# 0`. -/
def partsE (h : Fn2D) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "scale by c, up for small arguments, else down: nothing overflows or underflows") <|
  .let_ "c" (cE (smallE (v# 1) (v# 0)))
  (.let_ "d" (dE (smallE (v# 2) (v# 1)))
  (.let_ "xc" (.mul64 (v# 3) (v# 1))
  (.note (.rem "t = sqrt(hypot(xc, yc) + xc) * d is the larger part, ay / (2t) the other") <|
  .let_ "t" (abs64E (.mul64 (.sqrt64 (.add64 (call2 h (v# 0) (.mul64 (v# 3) (v# 2))) (v# 0))) (v# 1)))
  (pairE (v# 0) (abs64E (.div64 (v# 4) (dblE (v# 0))))))))

/-- Both parts for finite `x = v# 1` and `y = v# 0`. -/
def mainE (h : Fn2D) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "x < 0 exchanges the parts; the imaginary part takes the sign of y") <|
  .unpack (names := ["t", "o"]) (.call (ps := [.f64, .f64]) (params := ["ax", "ay"])
      "mathri_csqrt_parts64" .dontCare (partsE h)
      (.tcons (abs64E (v# 1)) (.tcons (abs64E (v# 0)) .tnil)))
    (pairE (.ite (.lt64 (v# 3) (.f64 0)) (v# 0) (v# 1))
      (sgE64 (v# 2) (.ite (.lt64 (v# 3) (.f64 0)) (v# 1) (v# 0))))

/-- Both parts where `x` or `y` is infinite or NaN. -/
def specialE : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "an infinite y gives (+inf, y), whatever x") <|
  .ite (isInf64E (v# 0)) (pairE (.f64 0x7ff0000000000000) (v# 0))
  (.note (.rem "x = +inf: (x, +-0 with the sign of y), the imaginary part NaN for a NaN y") <|
  .ite (isPInf64E (v# 1))
    (pairE (v# 1) (.ite (isFin64E (v# 0)) (sgE64 (v# 0) (.f64 0)) (.sub64 (v# 0) (v# 0))))
  (.note (.rem "x = -inf: (+0 or NaN, inf with the sign of y)") <|
  .ite (isNInf64E (v# 1))
    (pairE (.ite (isFin64E (v# 0)) (.f64 0) (.sub64 (v# 0) (v# 0)))
      (sgE64 (v# 0) (.f64 0x7ff0000000000000)))
    (.note (.rem "otherwise a part is a NaN: x - y makes both parts NaN") <|
    pairE (.sub64 (v# 1) (v# 0)) (.sub64 (v# 1) (v# 0)))))

/-- `csqrt` on the certified `hypot`. -/
def fn (h : Hypot.CertifiedHypotCR) : Fn2DI where
  name := "mathri_csqrt_pe2"
  body := .ite (bothFin64E (v# 1) (v# 0)) (mainE h.fn)
    (.call (ps := [.f64, .f64]) (params := ["x", "y"])
      "mathri_csqrt_special" .cold specialE
      (.tcons (v# 1) (.tcons (v# 0) .tnil)))

private abbrev env0 (x y : Binary64) : Env [.f64, .f64] := .cons y (.cons x .nil)

section

variable (h : Hypot.CertifiedHypotCR)

private theorem parts_eval (X Y : Binary64) : (partsE h.fn).eval (env0 X Y) =
    (tF h.fn X Y (smallF X Y), oF Y (tF h.fn X Y (smallF X Y)), ()) := by
  have h1 : (cE (smallE (v# 1) (v# 0))).eval (env0 X Y) = cF (smallF X Y) := cE_eval _ rfl
  have h2 : ∀ c : Binary64, (dE (smallE (v# 2) (v# 1))).eval
      (.cons c (env0 X Y) : Env [.f64, .f64, .f64]) = dF (smallF X Y) := fun c => dE_eval _ rfl
  unfold partsE
  refine (let_ev h1).trans ((let_ev (h2 _)).trans ?_)
  rfl

private theorem lt_zero (x : Binary64) (hx : Fin64 x) :
    decide (x < zero64) = decide (val x < 0) := by
  have h0 := F64.zero64_spec
  have := F64.lt_iff hx h0.1
  rw [h0.2] at this
  exact decide_eq_decide.2 this

private theorem main_run {x y : Binary64} (hx : Fin64 x) (hy : Fin64 y) {T o : Binary64}
    (hT : tF h.fn (abs64F x) (abs64F y) (smallF (abs64F x) (abs64F y)) = T)
    (ho : oF (abs64F y) T = o) :
    (fn h).run x y = if val x < 0 then (o, sg64 y T) else (T, sg64 y o) := by
  have e1 : (Exp.call (ps := [.f64, .f64]) (params := ["ax", "ay"]) "mathri_csqrt_parts64" .dontCare
      (partsE h.fn) (.tcons (abs64E (v# 1)) (.tcons (abs64E (v# 0)) .tnil))).eval
      (env0 x y) = (T, o, ()) := by
    refine (parts_eval h (abs64F x) (abs64F y)).trans ?_
    rw [hT, ho]
  clear hT ho
  have e : (mainE h.fn).eval (env0 x y) =
      ((if decide (x < zero64) then o else T), sg64 y (if decide (x < zero64) then T else o), ()) := by
    refine (unpack2 _ _ _ e1).trans ?_
    let ρ : Env [.f64, .f64, .f64, .f64] := .cons o (.cons T (env0 x y))
    exact congrArg (fun c => ((if decide (x < zero64) then o else T), c, ()))
      (sgE64_eval (v# 2) (.ite (.lt64 (v# 3) (.f64 0)) (v# 1) (v# 0)) ρ)
  rw [run_fin64 (f := fn h) rfl hx hy e, lt_zero x hx]
  by_cases hn : val x < 0
  · rw [ite_eq_left hn, decide_eq_true hn]; rfl
  · rw [ite_eq_right hn, decide_eq_false hn]; rfl

open Classical in
private theorem special_run {x y : Binary64} (hf : ¬ (Fin64 x ∧ Fin64 y)) :
    (fn h).run x y =
      if Inf64 y then (F64.inf64, y)
      else if x = F64.inf64 then (x, if Fin64 y then sg64 y zero64 else y - y)
      else if x = F64.ninf64 then (if Fin64 y then zero64 else y - y, sg64 y F64.inf64)
      else (x - y, x - y) := by
  have e : specialE.eval (env0 x y) = if Inf64 y then (F64.inf64, y, ())
      else if x = F64.inf64 then (x, if Fin64 y then sg64 y zero64 else y - y, ())
      else if x = F64.ninf64 then (if Fin64 y then zero64 else y - y, sg64 y F64.inf64, ())
      else (x - y, x - y, ()) := by
    refine ite_ev (isInf64_ev (v# 0) (env0 x y)) rfl (ite_ev (isPInf64E_iff (env0 x y) (v# 1)) ?_
      (ite_ev (isNInf64E_iff (env0 x y) (v# 1)) ?_ rfl))
    · exact congrArg (fun a => (x, a, ())) (ite_ev (isFin64E_iff (env0 x y) (v# 0))
        (sgE64_eval (v# 0) (.f64 0) (env0 x y)) rfl)
    · exact congrArg₂ (fun a b => (a, b, ())) (ite_ev (isFin64E_iff (env0 x y) (v# 0)) rfl rfl)
        (sgE64_eval (v# 0) (.f64 0x7ff0000000000000) (env0 x y))
  have r := run_special64 (f := fn h) rfl hf (a := (specialE.eval (env0 x y)).1)
    (b := (specialE.eval (env0 x y)).2.1) rfl
  rw [r, e]
  split_ifs <;> rfl

/-- The two parts of the root of a finite argument, in magnitude. -/
private theorem parts_ok {x y : Binary64} (hx : Fin64 x) (hy : Fin64 y) :
    ∃ T o, tF h.fn (abs64F x) (abs64F y) (smallF (abs64F x) (abs64F y)) = T ∧
      oF (abs64F y) T = o ∧ Rel T (sqBig (val x) (val y)) (2 * U) ∧
      Ab 3 eta o (sqOth (val x) (val y)) ∧
      (val x = 0 → val y = 0 → T = zero64) ∧ (val y = 0 → o = zero64) := by
  obtain ⟨x1, x2⟩ := abs64F_spec hx
  obtain ⟨y1, y2⟩ := abs64F_spec hy
  have px : 0 ≤ val (abs64F x) := by rw [x2]; exact abs_nonneg _
  have py : 0 ≤ val (abs64F y) := by rw [y2]; exact abs_nonneg _
  refine ⟨_, _, rfl, rfl, ?_⟩
  by_cases h0 : val x = 0 ∧ val y = 0
  · have hx0 : val (abs64F x) = 0 := by rw [x2, h0.1, abs_zero]
    have hy0 : val (abs64F y) = 0 := by rw [y2, h0.2, abs_zero]
    have hT := tF_zero h.sound x1 y1 hx0 hy0 (smallF (abs64F x) (abs64F y))
    obtain ⟨d1, d2⟩ := dblF_zero hT
    have ho := oF_zero y1 hy0 d1 d2
    have z := F64.zero64_spec
    rw [ho, hT, h0.1, h0.2]
    have b0 : sqBig 0 0 = 0 := by unfold sqBig Hypot.norm; simp
    have o0 : sqOth 0 0 = 0 := by unfold sqOth; simp
    rw [b0, o0]
    exact ⟨⟨z.1, by rw [z.2]; simp⟩, ⟨z.1, le_rfl, by rw [z.2]; simpa using eta_pos.le⟩,
      fun _ _ => rfl, fun _ => rfl⟩
  · have h0' : ¬ (val (abs64F x) = 0 ∧ val (abs64F y) = 0) := by
      rw [x2, y2, abs_eq_zero, abs_eq_zero]; exact h0
    have hs := smallF_ok x1 y1 px py
    have hT := tF_near h.sound x1 y1 px hs h0'
    have ho := oF_near x1 y1 py hT h0'
    have hB := sqBig_pos h0'
    have hd := dblF_near hT hB (sqBig_le x1 y1)
    rw [x2, y2, sqBig_absl, sqBig_abs] at hT hB hd
    rw [x2, y2, sqOth_absl, sqOth_abs] at ho
    refine ⟨hT, ho, fun a b => absurd ⟨a, b⟩ h0, fun b => ?_⟩
    refine oF_zero y1 (by rw [y2, b, abs_zero]) hd.1 fun h' => ?_
    have := (rel_pos hd (by unfold U; norm_num)).1.2 (add_pos hB hB)
    exact this.ne' h'

private theorem close_big {T : Binary64} {B : ℝ} (hT : Rel T B (2 * U)) : F64.Close64 T B 2 :=
  hT.close64 (by have := U_pos; positivity) (by unfold U; norm_num)

private theorem close_oth {o : Binary64} {O : ℝ} (hO : Ab 3 eta o O) : F64.Close64 o O 2 := by
  refine close64_of_rel (k := (3 : ℕ) * U) (j := 1 / 2) hO.fin (by have := U_pos; positivity)
    (by norm_num) ?_ (by unfold U; norm_num)
  rw [abs_of_nonneg hO.nn]
  refine hO.err.trans (le_of_eq ?_)
  have : eta = 1 / 2 * 2 ^ (-1074 : ℤ) := by
    unfold eta
    rw [show (-1074 : ℤ) = -1075 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring
  rw [this]

private theorem csqrt_fin {x y : Binary64} (hx : Fin64 x) (hy : Fin64 y) :
    CClose64 ((fn h).run x y) (sideIm (csqrtC (c64 (x, y))) (val y) (neg64 y)) 2 := by
  obtain ⟨T, o, e1, e2, h1, h2, -, -⟩ := parts_ok h hx hy
  obtain ⟨n1, n2⟩ := neg64_val hy
  obtain ⟨s1, s2⟩ := sideIm_eq (w := csqrtC (c64 (x, y))) (fun h => csqrtC_im_nonneg h.le)
    csqrtC_im_nonpos n1 n2
  rw [main_run h hx hy e1 e2]
  unfold CClose64
  rw [s1, s2]
  unfold c64
  rw [csqrtC_re, csqrtC_abs_im]
  unfold sqRe sqIm
  by_cases hn : val x < 0
  · rw [ite_eq_left hn, ite_eq_left hn, ite_eq_left hn]
    exact ⟨close_oth h2, close64_sg h1.1 (close_big h1)⟩
  · rw [ite_eq_right hn, ite_eq_right hn, ite_eq_right hn]
    exact ⟨close_big h1, close64_sg h2.fin (close_oth h2)⟩

private theorem csqrt_zero {x y : Binary64} (hx : Fin64 x) (hy : Fin64 y) (h0 : val y = 0) :
    (0 ≤ val x → ((fn h).run x y).2 = y) ∧ (val x ≤ 0 → ((fn h).run x y).1 = zero64) := by
  obtain ⟨T, o, e1, e2, -, -, z1, z2⟩ := parts_ok h hx hy
  rw [main_run h hx hy e1 e2, z2 h0]
  constructor
  · intro h1
    rw [ite_eq_right (not_lt.2 h1)]; exact sg64_zero hy h0
  · intro h1
    by_cases hn : val x < 0
    · rw [ite_eq_left hn]
    · rw [ite_eq_right hn]; exact z1 (le_antisymm h1 (not_lt.1 hn)) h0

private theorem csqrt_ends : CsqrtEnds64 (fn h).run := by
  have hpn : F64.ninf64 ≠ F64.inf64 := by decide
  have fp : ¬ Fin64 F64.inf64 := by decide
  have fn' : ¬ Fin64 F64.ninf64 := by decide
  refine ⟨fun x y hx hy h0 => csqrt_zero h hx hy h0, fun x y hy => ?_, fun y hy => ⟨?_, ?_⟩,
    fun y hy => ⟨?_, ?_, ?_, ?_⟩, fun x y hx hy hn => ?_⟩
  · rw [special_run h (fun h' => inf64_not_fin hy h'.2), ite_eq_left hy]
  · rw [special_run h (fun h' => fp h'.1), ite_eq_right (not_inf_fin64 hy), ite_eq_left rfl,
      ite_eq_left hy]
  · rw [special_run h (fun h' => fn' h'.1), ite_eq_right (not_inf_fin64 hy), ite_eq_right hpn,
      ite_eq_left rfl, ite_eq_left hy]
  · rw [special_run h (fun h' => fp h'.1), ite_eq_right (not_inf_nan64 hy), ite_eq_left rfl]
  · rw [special_run h (fun h' => fp h'.1), ite_eq_right (not_inf_nan64 hy), ite_eq_left rfl,
      ite_eq_right (not_fin_nan64 hy)]
    exact nan_sub64' (.inl hy)
  · rw [special_run h (fun h' => fn' h'.1), ite_eq_right (not_inf_nan64 hy), ite_eq_right hpn,
      ite_eq_left rfl, ite_eq_right (not_fin_nan64 hy)]
    exact nan_sub64' (.inl hy)
  · rw [special_run h (fun h' => fn' h'.1), ite_eq_right (not_inf_nan64 hy), ite_eq_right hpn,
      ite_eq_left rfl]
    exact inf_sg64 y
  · rw [special_run h (fun h' => hn.elim (fun k => not_fin_nan64 k h'.1)
        (fun k => not_fin_nan64 k h'.2)),
      ite_eq_right hy, ite_eq_right (fun h' => hx (.inl h')), ite_eq_right (fun h' => hx (.inr h'))]
    exact ⟨nan_sub64' hn, nan_sub64' hn⟩

/-- **`csqrt_pe2`.** Each part within 4 ulps at every finite argument, and the special values of
Annex G. -/
theorem fn_spec : CsqrtSpec64 (fn h).run 2 :=
  ⟨fun _ _ hx hy => csqrt_fin h hx hy, csqrt_ends h⟩

/-- `mathri_csqrt_pe2` on the certified `hypot`. -/
def impl : CImpl csqrt where
  fn := fn h
  p := 2
  theorem_ := "Mathri.Complex.Sqrt.F64.PE2.fn_spec"
  sound := fn_spec h

end

end Mathri.Complex.Sqrt.F64.PE2
