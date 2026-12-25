/-
`crsqrt_pe3`: with the larger part `T` of `√z`, computed as in `csqrt`, and `|z|`, the magnitudes
`T/|z|` and `|y|/(2T|z|)` (`Mathri.Complex.Rsqrt.Parts64`): the real and the imaginary part by the sign of
`x`. The errors are at most `5U`, and `6U` with 1.1 times the least subnormal, `U` a little above
`2^-53`: at most 8 ulps. The imaginary part takes the sign of `-y`.
-/
module

public import Mathri.Complex.Rsqrt.Promise
public import Mathri.Complex.Rsqrt.Parts64

@[expose] public section

namespace Mathri.Complex.Rsqrt.F64.PE3

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val zero64)
open Hypot (norm)

/-- `T/|z|` and `|y|/(2T|z|)`, for `|x| = v# 1` and `|y| = v# 0`, not both 0. -/
def partsE (h : Fn2D) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "scale by c, up for small arguments, else down: nothing overflows or underflows") <|
  .let_ "c" (cE (smallE (v# 1) (v# 0)))
  (.let_ "d" (dE (smallE (v# 2) (v# 1)))
  (.let_ "xc" (.mul64 (v# 3) (v# 1))
  (.let_ "h" (call2 h (v# 0) (.mul64 (v# 3) (v# 2)))
  (.note (.rem "t = sqrt(h + xc) * d is the larger part of sqrt z, and h = |z| * c") <|
  .let_ "t" (abs64E (.mul64 (.sqrt64 (.add64 (v# 0) (v# 1))) (v# 2)))
  (.note (.rem "q = ay / (2 t |z|), the other part, with a scale still to apply") <|
  .let_ "q" (.div64 (.div64 (.ite (smallE (v# 6) (v# 5)) (.mul64 (v# 5) (v# 4)) (v# 5)) (dblE (v# 0)))
    (v# 1))
  (pairE (abs64E (.mul64 (.div64 (v# 1) (v# 2)) (v# 5)))
    (abs64E (.ite (smallE (v# 7) (v# 6)) (v# 0) (.mul64 (v# 0) (v# 5))))))))))

/-- Both parts for finite `x = v# 1` and `y = v# 0`, not both 0. -/
def mainE (h : Fn2D) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "x < 0 exchanges the parts; the imaginary part takes the opposite sign of y") <|
  .unpack (names := ["p", "q"]) (.call (ps := [.f64, .f64]) (params := ["ax", "ay"])
      "mathri_crsqrt_parts64" .dontCare (partsE h)
      (.tcons (abs64E (v# 1)) (.tcons (abs64E (v# 0)) .tnil)))
    (pairE (.ite (.lt64 (v# 3) (.f64 0)) (v# 0) (v# 1))
      (.neg64 (sgE64 (v# 2) (.ite (.lt64 (v# 3) (.f64 0)) (v# 1) (v# 0)))))

/-- Finite arguments: the pole at 0 apart. -/
def finE (h : Fn2D) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "the pole at 0 gives (+inf, -y) and raises divide-by-zero") <|
  .ite (.ite (isZero64E (v# 1)) (isZero64E (v# 0)) (.bconst false))
    (pairE (.flag .divByZero (v# 1) (.f64 0x7ff0000000000000)) (.neg64 (v# 0))) (mainE h)

/-- Both parts where `x` or `y` is infinite or NaN. -/
def specialE : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "an infinite part gives (+0, +-0 with the sign opposite to that of y)") <|
  .ite (.ite (isInf64E (v# 1)) (.bconst true) (isInf64E (v# 0)))
    (pairE (.f64 0) (.neg64 (sgE64 (v# 0) (.f64 0))))
    (.note (.rem "otherwise a part is a NaN: x - y makes both parts NaN") <|
    pairE (.sub64 (v# 1) (v# 0)) (.sub64 (v# 1) (v# 0)))

/-- `crsqrt` on the certified `hypot`. -/
def fn (h : Hypot.CertifiedHypotCR) : Fn2DI where
  name := "mathri_crsqrt_pe3"
  body := .ite (bothFin64E (v# 1) (v# 0)) (finE h.fn)
    (.call (ps := [.f64, .f64]) (params := ["x", "y"])
      "mathri_crsqrt_special" .cold specialE
      (.tcons (v# 1) (.tcons (v# 0) .tnil)))

private abbrev env0 (x y : Binary64) : Env [.f64, .f64] := .cons y (.cons x .nil)

private theorem ite_sel {Γ : List Ty} {t : Ty} {b : Exp Γ .bool} {p q : Exp Γ t} {ρ : Env Γ}
    {s : Bool} (h : b.eval ρ = s) :
    (Exp.ite b p q).eval ρ = if s then p.eval ρ else q.eval ρ := by subst h; rfl

/-- `|√z|² = |z|`. -/
private theorem den_eq (u v : ℝ) :
    sqRe u v * sqRe u v + sqIm u v * sqIm u v = norm u v := by
  have h1 := sqBig_sq u v
  have h2 : sqOth u v ^ 2 = (norm u v - |u|) / 2 := by
    rw [← sqOth_eq]
    exact Real.sq_sqrt (by have := abs_le_norm u v; linarith only [this])
  unfold sqRe sqIm
  split_ifs <;> linarith only [h1, h2]

section

variable (h : Hypot.CertifiedHypotCR)

private theorem parts_eval {X Y T H : Binary64} {s : Bool} (hs : smallF X Y = s)
    (hH : hF h.fn X Y s = H) (hT : tF h.fn X Y s = T) :
    (partsE h.fn).eval (env0 X Y) = (bF T H s, rF Y T H s, ()) := by
  have h1 : (cE (smallE (v# 1) (v# 0))).eval (env0 X Y) = cF s := cE_eval _ hs
  have h2 : (dE (smallE (v# 2) (v# 1))).eval
      (.cons (cF s) (env0 X Y) : Env [.f64, .f64, .f64]) = dF s := dE_eval _ hs
  let ρ2 : Env [.f64, .f64, .f64, .f64, .f64] := .cons (X * cF s) (.cons (dF s) (.cons (cF s) (env0 X Y)))
  have h3 : (call2 h.fn (v# 0) (.mul64 (v# 3) (v# 2))).eval ρ2 = H := hH
  have hT' : abs64F (ExecFloat.Binary.sqrt (H + X * cF s) * dF s) = T := by rw [← hH]; exact hT
  have h4 : (abs64E (.mul64 (.sqrt64 (.add64 (v# 0) (v# 1))) (v# 2))).eval
      (.cons H ρ2 : Env [.f64, .f64, .f64, .f64, .f64, .f64]) = T := hT'
  let ρ4 : Env [.f64, .f64, .f64, .f64, .f64, .f64, .f64] := .cons T (.cons H ρ2)
  have h5 : (Exp.div64 (.div64 (.ite (smallE (v# 6) (v# 5)) (.mul64 (v# 5) (v# 4)) (v# 5))
      (dblE (v# 0))) (v# 1)).eval ρ4 = qF Y T H s := by
    have e : (Exp.ite (smallE (v# 6) (v# 5)) (.mul64 (v# 5) (v# 4)) (v# 5)).eval ρ4 =
        if s then Y * cF s else Y := ite_sel hs
    exact congrArg (fun a : Binary64 => a / dblF T / H) e
  let ρ5 : Env [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64] := .cons (qF Y T H s) ρ4
  have h6 : (Exp.ite (smallE (v# 7) (v# 6)) (v# 0) (.mul64 (v# 0) (v# 5))).eval ρ5 =
      if s then qF Y T H s else qF Y T H s * cF s := ite_sel hs
  have nt : ∀ {Γ : List Ty} {t : Ty} (n : Note) (e : Exp Γ t) (ρ : Env Γ),
      (Exp.note n e).eval ρ = e.eval ρ := fun _ _ _ => rfl
  unfold partsE
  rw [nt]
  refine (let_ev h1).trans ((let_ev h2).trans ((let_ev (a := X * cF s) rfl).trans
    ((let_ev h3).trans ?_)))
  rw [nt]
  refine (let_ev h4).trans ?_
  rw [nt]
  refine (let_ev h5).trans ?_
  exact congrArg (fun a : Binary64 => (bF T H s, abs64F a, ())) h6

private theorem lt_zero (x : Binary64) (hx : Fin64 x) :
    decide (x < zero64) = decide (val x < 0) := by
  have h0 := F64.zero64_spec
  have := F64.lt_iff hx h0.1
  rw [h0.2] at this
  exact decide_eq_decide.2 this

private theorem zero_iff (x y : Binary64) :
    (Exp.ite (isZero64E (v# 1)) (isZero64E (v# 0)) (.bconst false)).eval (env0 x y) = true ↔
      (Fin64 x ∧ val x = 0) ∧ Fin64 y ∧ val y = 0 := by
  have h1 := isZero64E_iff (env0 x y) (v# 1)
  have h2 := isZero64E_iff (env0 x y) (v# 0)
  by_cases k : (isZero64E (v# 1)).eval (env0 x y) = true
  · rw [ite_t k]; exact ⟨fun k' => ⟨h1.1 k, h2.1 k'⟩, fun k' => h2.2 k'.2⟩
  · rw [ite_f k]; exact ⟨fun k' => absurd k' Bool.false_ne_true, fun k' => absurd (h1.2 k'.1) k⟩

private theorem main_run {x y : Binary64} (hx : Fin64 x) (hy : Fin64 y)
    (h0 : ¬ (val x = 0 ∧ val y = 0)) {T H : Binary64} {s : Bool}
    (hs : smallF (abs64F x) (abs64F y) = s) (hH : hF h.fn (abs64F x) (abs64F y) s = H)
    (hT : tF h.fn (abs64F x) (abs64F y) s = T) {p q : Binary64} (hp : bF T H s = p)
    (hq : rF (abs64F y) T H s = q) :
    (fn h).run x y = if val x < 0 then (q, -sg64 y p) else (p, -sg64 y q) := by
  have e1 : (Exp.call (ps := [.f64, .f64]) (params := ["ax", "ay"]) "mathri_crsqrt_parts64" .dontCare
      (partsE h.fn) (.tcons (abs64E (v# 1)) (.tcons (abs64E (v# 0)) .tnil))).eval
      (env0 x y) = (p, q, ()) := by
    refine (parts_eval h hs hH hT).trans ?_
    rw [hp, hq]
  clear hs hH hT hp hq
  have e : (mainE h.fn).eval (env0 x y) = ((if decide (x < zero64) then q else p),
      -sg64 y (if decide (x < zero64) then p else q), ()) := by
    refine (unpack2 _ _ _ e1).trans ?_
    let ρ : Env [.f64, .f64, .f64, .f64] := .cons q (.cons p (env0 x y))
    exact congrArg (fun c : Binary64 => ((if decide (x < zero64) then q else p), -c, ()))
      (sgE64_eval (v# 2) (.ite (.lt64 (v# 3) (.f64 0)) (v# 1) (v# 0)) ρ)
  have e' : (finE h.fn).eval (env0 x y) = _ :=
    (ite_f (fun h' => h0 (((zero_iff x y).1 h').imp And.right And.right))).trans e
  rw [run_fin64 (f := fn h) rfl hx hy e', lt_zero x hx]
  by_cases hn : val x < 0
  · rw [ite_eq_left hn, decide_eq_true hn]; rfl
  · rw [ite_eq_right hn, decide_eq_false hn]; rfl

private theorem pole_run {x y : Binary64} (hx : Fin64 x) (hy : Fin64 y)
    (h0 : val x = 0) (h1 : val y = 0) : (fn h).run x y = (F64.inf64, -y) :=
  run_fin64 (f := fn h) rfl hx hy
    (show (finE h.fn).eval (env0 x y) = _ from ite_t ((zero_iff x y).2 ⟨⟨hx, h0⟩, hy, h1⟩))

open Classical in
private theorem special_run {x y : Binary64} (hf : ¬ (Fin64 x ∧ Fin64 y)) :
    (fn h).run x y =
      if Inf64 x ∨ Inf64 y then (zero64, -sg64 y zero64) else (x - y, x - y) := by
  have hi : (Exp.ite (isInf64E (v# 1)) (.bconst true) (isInf64E (v# 0))).eval (env0 x y) = true ↔
      Inf64 x ∨ Inf64 y := by
    have h1 := isInf64_ev (v# 1) (env0 x y)
    have h2 := isInf64_ev (v# 0) (env0 x y)
    by_cases k : (isInf64E (v# 1)).eval (env0 x y) = true
    · rw [ite_t k]; exact ⟨fun _ => .inl (h1.1 k), fun _ => rfl⟩
    · rw [ite_f k]
      exact ⟨fun k' => .inr (h2.1 k'), fun k' => h2.2 (k'.resolve_left (fun q => k (h1.2 q)))⟩
  have e : specialE.eval (env0 x y) =
      if Inf64 x ∨ Inf64 y then (zero64, -sg64 y zero64, ()) else (x - y, x - y, ()) :=
    ite_ev hi (congrArg (fun a : Binary64 => (zero64, -a, ()))
      (sgE64_eval (v# 0) (.f64 0) (env0 x y))) rfl
  have r := run_special64 (f := fn h) rfl hf (a := (specialE.eval (env0 x y)).1)
    (b := (specialE.eval (env0 x y)).2.1) rfl
  rw [r, e]
  split_ifs <;> rfl

/-- The two parts for a finite argument other than 0, in magnitude. -/
private theorem parts_ok {x y : Binary64} (hx : Fin64 x) (hy : Fin64 y)
    (h0 : ¬ (val x = 0 ∧ val y = 0)) :
    ∃ p q, (fn h).run x y = (if val x < 0 then (q, -sg64 y p) else (p, -sg64 y q)) ∧
      Rel p (sqBig (val x) (val y) / norm (val x) (val y)) ((5 : ℕ) * U) ∧
      Ab 6 (11 / 5 * eta) q (sqOth (val x) (val y) / norm (val x) (val y)) ∧
      (val y = 0 → q = zero64) := by
  obtain ⟨x1, x2⟩ := abs64F_spec hx
  obtain ⟨y1, y2⟩ := abs64F_spec hy
  have px : 0 ≤ val (abs64F x) := by rw [x2]; exact abs_nonneg _
  have py : 0 ≤ val (abs64F y) := by rw [y2]; exact abs_nonneg _
  have h0' : ¬ (val (abs64F x) = 0 ∧ val (abs64F y) = 0) := by
    rw [x2, y2, abs_eq_zero, abs_eq_zero]; exact h0
  have hs := smallF_ok x1 y1 px py
  have hT := tF_near h.sound x1 y1 px hs h0'
  obtain ⟨g1, g2⟩ := hF_near h.sound x1 y1 hs h0'
  have hH : Rel (hF h.fn (abs64F x) (abs64F y) (smallF (abs64F x) (abs64F y)))
      (cR (smallF (abs64F x) (abs64F y)) * norm (val (abs64F x)) (val (abs64F y)))
      ((1 : ℕ) * U) := by
    refine ⟨g1, g2.trans ?_⟩
    have hp := mul_nonneg (cR_pos (smallF (abs64F x) (abs64F y))).le
      (norm_nonneg' (val (abs64F x)) (val (abs64F y)))
    rw [abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_right (by unfold U; norm_num) hp
  have S : Setup (abs64F x) (abs64F y) _ _ _ := ⟨x1, y1, py, hs, h0', hT, hH⟩
  have b := bF_near S
  have r := rF_near S
  have z := rF_zero S
  have en : norm |val x| |val y| = norm (val x) (val y) := by
    rw [norm_abs]; unfold Hypot.norm; rw [sq_abs]
  rw [x2, y2, sqBig_absl, sqBig_abs, en] at b
  rw [x2, y2, sqOth_absl, sqOth_abs, en] at r
  exact ⟨_, _, main_run h hx hy h0 rfl rfl rfl rfl rfl, b, r,
    fun hy0 => z (by rw [y2, hy0, abs_zero])⟩

private theorem close_big {T : Binary64} {B : ℝ} (hT : Rel T B ((5 : ℕ) * U)) :
    F64.Close64 T B 3 :=
  hT.close64 (by have := U_pos; positivity) (by unfold U; norm_num)

private theorem close_oth {o : Binary64} {O : ℝ} (hO : Ab 6 (11 / 5 * eta) o O) :
    F64.Close64 o O 3 := by
  refine close64_of_rel (k := (6 : ℕ) * U) (j := 11 / 10) hO.fin (by have := U_pos; positivity)
    (by norm_num) ?_ (by unfold U; norm_num)
  rw [abs_of_nonneg hO.nn]
  refine hO.err.trans (le_of_eq ?_)
  have : eta = 1 / 2 * 2 ^ (-1074 : ℤ) := by
    unfold eta
    rw [show (-1074 : ℤ) = -1075 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring
  rw [this]; ring

/-- The sign turned. -/
private theorem neg_sg {y m : Binary64} {r : ℝ} (hf : Fin64 m) (hm : F64.Close64 m r 3) :
    F64.Close64 (-sg64 y m) (if neg64 y then r else -r) 3 := by
  have hf' : Fin64 (sg64 y m) := by
    unfold sg64; cases neg64 y
    · exact hf
    · exact F64.neg_fin hf
  have h1 := close64_sg (y := y) hf hm
  have h2 := close64_sg (y := -zero64) hf' h1
  have e : neg64 (-zero64) = true := by decide
  unfold sg64 at h2 ⊢
  rw [e] at h2
  cases hy : neg64 y <;> rw [hy] at h2
  · exact h2
  · simp only [ite_true, neg_neg] at h2 ⊢; exact h2

private theorem crsqrt_fin {x y : Binary64} (hx : Fin64 x) (hy : Fin64 y)
    (h0 : ¬ (val x = 0 ∧ val y = 0)) :
    CClose64 ((fn h).run x y) (sideIm (crsqrtC (c64 (x, y))) (val y) (!neg64 y)) 3 := by
  obtain ⟨p, q, e, h1, h2, -⟩ := parts_ok h hx hy h0
  obtain ⟨n1, n2⟩ := neg64_val hy
  obtain ⟨i1, i2⟩ := crsqrtC_im_sign (val x) (val y)
  obtain ⟨s1, s2⟩ := sideIm_eq' (w := crsqrtC (c64 (x, y))) i1 i2 n1 n2
  rw [e]
  unfold CClose64
  rw [s1, s2]
  unfold c64
  rw [crsqrtC_re, crsqrtC_abs_im, den_eq]
  unfold sqRe sqIm
  by_cases hn : val x < 0
  · rw [ite_eq_left hn, ite_eq_left hn, ite_eq_left hn]
    exact ⟨close_oth h2, neg_sg h1.1 (close_big h1)⟩
  · rw [ite_eq_right hn, ite_eq_right hn, ite_eq_right hn]
    exact ⟨close_big h1, neg_sg h2.fin (close_oth h2)⟩

private theorem crsqrt_zero {x y : Binary64} (hx : Fin64 x) (hy : Fin64 y) (h0 : val y = 0) :
    (0 < val x → ((fn h).run x y).2 = -y) ∧ (val x < 0 → ((fn h).run x y).1 = zero64) := by
  constructor
  · intro h1
    obtain ⟨p, q, e, -, -, z⟩ := parts_ok h hx hy (fun h' => h1.ne' h'.1)
    rw [e, z h0, ite_eq_right (not_lt.2 h1.le)]
    exact congrArg (fun a : Binary64 => -a) (sg64_zero hy h0)
  · intro h1
    obtain ⟨p, q, e, -, -, z⟩ := parts_ok h hx hy (fun h' => h1.ne h'.1)
    rw [e, z h0, ite_eq_left h1]

private theorem crsqrt_ends : CrsqrtEnds64 (fn h).run := by
  refine ⟨fun x y hx h0 hy h1 => pole_run h hx hy h0 h1,
    fun x y hx hy h0 => crsqrt_zero h hx hy h0, fun x y hi => ?_, fun x y hx hy hn => ?_⟩
  · rw [special_run h (fun h' => hi.elim (fun k => inf64_not_fin k h'.1)
      (fun k => inf64_not_fin k h'.2)), ite_eq_left hi]
  · rw [special_run h (fun h' => hn.elim (fun k => not_fin_nan64 k h'.1)
        (fun k => not_fin_nan64 k h'.2)),
      ite_eq_right (not_or.2 ⟨hx, hy⟩)]
    exact ⟨nan_sub64' hn, nan_sub64' hn⟩

/-- **`crsqrt_pe3`.** Each part within 8 ulps at every finite argument but 0, the pole there, and the
special values. -/
theorem fn_spec : CrsqrtSpec64 (fn h).run 3 :=
  ⟨fun _ _ hx hy h0 => crsqrt_fin h hx hy h0, crsqrt_ends h⟩

/-- `mathri_crsqrt_pe3` on the certified `hypot`. -/
def impl : CImpl crsqrt where
  fn := fn h
  p := 3
  theorem_ := "Mathri.Complex.Rsqrt.F64.PE3.fn_spec"
  sound := fn_spec h

end

end Mathri.Complex.Rsqrt.F64.PE3
