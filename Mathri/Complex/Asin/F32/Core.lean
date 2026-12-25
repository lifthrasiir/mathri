/-
What the binary32 inverse sines and cosines, circular and hyperbolic, share: the magnitudes of the
parts of `arcsin z` and `arccos z` in binary64, from the parts `a + ib` of `√(1-z)` and `c + id` of
`√(1+z)`, all taken without sign (`z = x + iy`):

* `|Re arcsin z| = atan2(|x|, ac + bd)` and `Re arccos z = 2 atan2(a, c)`;
* `|Im arcsin z| = |Im arccos z| = arsinh(ad + bc)`.

These are Kahan's formulas ("Branch cuts for complex elementary functions", 1987) with every
subtraction gone, so each value is within a few roundings of the exact one, near the branch points
and zeros too. In binary64 nothing overflows or underflows for binary32 arguments.
-/
module

public import Mathri.Complex.Sqrt.Sign
public import Mathri.Complex.Asin.Scale
public import Mathri.Complex.Asin.Real
import Mathri.F64.Cvt
import Mathri.F64.Exact
import Mathri.F32.Decode
import Mathri.F32.Ops
import Mathri.F64.Ops

@[expose] public section

namespace Mathri.Complex.Asin

open FloatLib.Floats Mathri.IR
open Mathri.F64 (Fin64 val zero64 rndF extF)
open Mathri.Real (atan2R)

/-! ## The programs -/

/-- `√(1-z)` as `v# 3 + i v# 2` and `√(1+z)` as `v# 1 + i v# 0`, for `x = v# 5` and `|y| = v# 4`. -/
def rootsE (h : Fn2D) {t : Ty} (e : Exp [.f64, .f64, .f64, .f64, .f64, .f64] t) :
    Exp [.f64, .f64] t :=
  .note (.rem "a + ib = sqrt((1 - u) + iv) and c + id = sqrt((1 + u) + iv), all nonnegative") <|
  .unpack (names := ["a", "b"]) (partsE h (.sub64 oneE (v# 1)) (v# 0))
    (.unpack (names := ["c", "d"]) (partsE h (.add64 oneE (v# 3)) (v# 2)) e)

/-- `arsinh(ad + bc)`. -/
def imE (a : Fn1D) (pi : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64] .f64 :=
  abs64E (sclE pi (call1 a (.add64 (.mul64 (v# 3) (v# 0)) (.mul64 (v# 2) (v# 1)))))

/-- `atan2(|x|, ac + bd)`. -/
def sinE (t : Fn2D) (pi : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64] .f64 :=
  abs64E (sclE pi (call2 t (abs64E (v# 5))
    (abs64E (.add64 (.mul64 (v# 3) (v# 1)) (.mul64 (v# 2) (v# 0))))))

/-- `2 atan2(a, c)`. -/
def cosE (t : Fn2D) (pi : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64] .f64 :=
  .let_ "t" (call2 t (v# 3) (v# 1)) (abs64E (sclE pi (.add64 (v# 0) (v# 0))))

/-- `(|Re arcsin z|, |Im arcsin z|)` for `z = u + iv`, `v ≥ 0`; over `π` with `pi`. -/
def asinE {Γ : List Ty} (h t : Fn2D) (a : Fn1D) (pi : Bool) (u v : Exp Γ .f64) :
    Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64]) (params := ["u", "v"])
    (if pi then "mathri_casinpif_parts" else "mathri_casinf_parts") .dontCare
    (rootsE h (.note (.rem "atan2(|u|, ac + bd) and asinh(ad + bc): Kahan's formulas, nothing subtracts") <|
      pairE (sinE t pi) (imE a pi))) (.tcons u (.tcons v .tnil))

/-- `(Re arccos z, |Im arccos z|)`, likewise. -/
def acosE {Γ : List Ty} (h t : Fn2D) (a : Fn1D) (pi : Bool) (u v : Exp Γ .f64) :
    Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64]) (params := ["u", "v"])
    (if pi then "mathri_cacospif_parts" else "mathri_cacosf_parts") .dontCare
    (rootsE h (.note (.rem "2 atan2(a, c) and asinh(ad + bc): Kahan's formulas, nothing subtracts") <|
      pairE (cosE t pi) (imE a pi))) (.tcons u (.tcons v .tnil))

/-! ## Their values -/

section

variable (h t : Fn2D) (a : Fn1D) (pi : Bool) (u v : Binary64)


/-- `|Im arcsin z|`. -/
def imF : Binary64 := abs64F (sclF pi (a.run
  (partRe h (oneF - u) v * partIm h (oneF + u) v + partIm h (oneF - u) v * partRe h (oneF + u) v)))

/-- `|Re arcsin z|`. -/
def sinF : Binary64 := abs64F (sclF pi (t.run (abs64F u) (abs64F
  (partRe h (oneF - u) v * partRe h (oneF + u) v + partIm h (oneF - u) v * partIm h (oneF + u) v))))

/-- `Re arccos z`. -/
def cosF : Binary64 := abs64F (sclF pi (t.run (partRe h (oneF - u) v) (partRe h (oneF + u) v) +
  t.run (partRe h (oneF - u) v) (partRe h (oneF + u) v)))

private abbrev env6 (d c b a v u : Binary64) : Env [.f64, .f64, .f64, .f64, .f64, .f64] :=
  .cons d (.cons c (.cons b (.cons a (.cons v (.cons u .nil)))))

private theorem roots_eval {ty : Ty} (e : Exp [.f64, .f64, .f64, .f64, .f64, .f64] ty)
    {p q r s m n : Binary64} (hm : oneF - u = m) (hn : oneF + u = n) (hp : partRe h m v = p)
    (hq : partIm h m v = q) (hr : partRe h n v = r) (hs : partIm h n v = s) :
    (rootsE h e).eval (.cons v (.cons u .nil)) = e.eval (env6 s r q p v u) := by
  have e1 : (partsE h (.sub64 oneE (v# 1)) (v# 0)).eval (.cons v (.cons u .nil)) = (p, q, ()) := by
    refine (partsE_eval h _ _ _).trans ?_
    change (partRe h (oneF - u) v, partIm h (oneF - u) v, ()) = _
    rw [hm, hp, hq]
  have e2 : (partsE h (.add64 oneE (v# 3)) (v# 2)).eval
      (.cons q (.cons p (.cons v (.cons u .nil))) : Env [.f64, .f64, .f64, .f64]) = (r, s, ()) := by
    refine (partsE_eval h _ _ _).trans ?_
    change (partRe h (oneF + u) v, partIm h (oneF + u) v, ()) = _
    rw [hn, hr, hs]
  clear hm hn hp hq hr hs
  exact (unpack2 _ _ _ e1).trans (unpack2 _ _ _ e2)

private theorem abs_eval {Γ : List Ty} (m : Exp Γ .f64) (ρ : Env Γ) :
    (abs64E (sclE pi m)).eval ρ = abs64F (sclF pi (m.eval ρ)) := by
  cases pi
  · rfl
  · exact congrArg abs64F (rfl : (Exp.mul64 m (.f64 0x3fd45f306dc9c883)).eval ρ =
      m.eval ρ * ExecFloat.Binary.ofNatBits 0x3fd45f306dc9c883)

private theorem im_eval (p q r s : Binary64) :
    (imE a pi).eval (env6 s r q p v u) = abs64F (sclF pi (a.run (p * s + q * r))) :=
  abs_eval pi _ _

private theorem sin_eval (p q r s : Binary64) :
    (sinE t pi).eval (env6 s r q p v u) =
      abs64F (sclF pi (t.run (abs64F u) (abs64F (p * r + q * s)))) := abs_eval pi _ _

private theorem cos_eval (p q r s : Binary64) :
    (cosE t pi).eval (env6 s r q p v u) = abs64F (sclF pi (t.run p r + t.run p r)) :=
  abs_eval pi (.add64 (v# 0) (v# 0)) (.cons (t.run p r) (env6 s r q p v u))

theorem asinE_eval {Γ : List Ty} (x y : Exp Γ .f64) (ρ : Env Γ) (hu : x.eval ρ = u)
    (hv : y.eval ρ = v) :
    (asinE h t a pi x y).eval ρ = (sinF h t pi u v, imF h a pi u v, ()) := by
  change (rootsE h (pairE (sinE t pi) (imE a pi))).eval
    (.cons (y.eval ρ) (.cons (x.eval ρ) .nil)) = _
  rw [hu, hv]
  refine (roots_eval h u v _ rfl rfl rfl rfl rfl rfl).trans ?_
  exact congrArg₂ (fun p q => (p, q, ())) (sin_eval t pi u v _ _ _ _) (im_eval a pi u v _ _ _ _)

theorem acosE_eval {Γ : List Ty} (x y : Exp Γ .f64) (ρ : Env Γ) (hu : x.eval ρ = u)
    (hv : y.eval ρ = v) :
    (acosE h t a pi x y).eval ρ = (cosF h t pi u v, imF h a pi u v, ()) := by
  change (rootsE h (pairE (cosE t pi) (imE a pi))).eval
    (.cons (y.eval ρ) (.cons (x.eval ρ) .nil)) = _
  rw [hu, hv]
  refine (roots_eval h u v _ rfl rfl rfl rfl rfl rfl).trans ?_
  exact congrArg₂ (fun p q => (p, q, ())) (cos_eval t pi u v _ _ _ _) (im_eval a pi u v _ _ _ _)

end

/-! ## Their accuracy -/

section

variable {h t : Fn2D} {a : Fn1D} {pi : Bool} {x y : Binary32}

private theorem one32 : F32.Fin32 (ExecFloat.Binary.ofNatBits 0x3f800000) ∧
    F32.val (ExecFloat.Binary.ofNatBits 0x3f800000) = 1 := by
  have := F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem ab_near (hh : Hypot.HypotSpec64CR h.run) (hx : F32.Fin32 x) (hy : F32.Fin32 y) :
    (Nr 8 302 (partRe h (oneF - extF x) (abs64F (extF y))) (sqRe (1 - F32.val x) (F32.val y)) ∧
      Nr 8 302 (partIm h (oneF - extF x) (abs64F (extF y))) (sqIm (1 - F32.val x) (F32.val y))) ∧
    (Nr 8 302 (partRe h (oneF + extF x) (abs64F (extF y))) (sqRe (1 + F32.val x) (F32.val y)) ∧
      Nr 8 302 (partIm h (oneF + extF x) (abs64F (extF y))) (sqIm (1 + F32.val x) (F32.val y))) := by
  obtain ⟨o1, o2⟩ := F64.wOne64_spec
  obtain ⟨x1, x2⟩ := F64.ext_spec hx
  have m1 := F32.neg_fin hx
  have m2 := F32.val_neg hx
  have g1 : Rg 149 (1 + F32.val x) := by
    have := rg32_add one32.1 hx; rwa [one32.2] at this
  have g2 : Rg 149 (1 - F32.val x) := by
    have := rg32_add one32.1 m1; rwa [one32.2, m2, ← sub_eq_add_neg] at this
  have r1 : Rel (oneF + extF x) (1 + F32.val x) ((1 : ℕ) * U) := by
    refine .of_op (z := 1 + F32.val x) (k := 0) (by norm_num) (by simp) (g1.nml (by norm_num))
      (fun hz => ?_) (by unfold U; norm_num)
    have f := F64.add_fin o1 x1 (by rw [o2, x2]; exact hz)
    have e := F64.add_val f
    rw [o2, x2] at e; exact ⟨f, e⟩
  have r2 : Rel (oneF - extF x) (1 - F32.val x) ((1 : ℕ) * U) := by
    refine .of_op (z := 1 - F32.val x) (k := 0) (by norm_num) (by simp) (g2.nml (by norm_num))
      (fun hz => ?_) (by unfold U; norm_num)
    have f := F64.sub_fin o1 x1 (by rw [o2, x2]; exact hz)
    have e := F64.sub_val f
    rw [o2, x2] at e; exact ⟨f, e⟩
  have hv := (ext_abs hy).mono (Nat.zero_le 1) le_rfl
  exact ⟨⟨partRe_near hh r2 g2 hv (by norm_num) (by norm_num),
    partIm_near hh r2 g2 hv (by norm_num) (by norm_num)⟩,
    partRe_near hh r1 g1 hv (by norm_num) (by norm_num),
    partIm_near hh r1 g1 hv (by norm_num) (by norm_num)⟩

theorem im_near (hh : Hypot.HypotSpec64CR h.run) (ha : Asinh.AsinhSpec64CR a.run)
    (hx : F32.Fin32 x) (hy : F32.Fin32 y) :
    Nr 21 608 (imF h a pi (extF x) (abs64F (extF y)))
      (scR pi (Real.arsinh (asS (F32.val x) (F32.val y)))) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := ab_near hh hx hy
  have hs := (h1.mul h4 (by norm_num) (by norm_num)).add (h2.mul h3 (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)
  exact (scl_near pi (asinh_near ha hs (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num)).absF (by norm_num)

theorem sqRe_pos {u v : ℝ} (h : 0 < u) : 0 < sqRe u v := by
  unfold sqRe
  rw [ite_eq_right (not_lt.2 h.le)]
  exact lt_of_le_of_ne (sqBig_nonneg u v) fun h' => h.ne' (sqBig_eq_zero h'.symm).1

theorem asN_pos (y : ℝ) : 0 < asN 0 y := by
  unfold asN
  have := mul_pos (sqRe_pos (v := y) (u := 1 - 0) (by norm_num))
    (sqRe_pos (v := y) (u := 1 + 0) (by norm_num))
  exact add_pos_of_pos_of_nonneg this (mul_nonneg (sqIm_nonneg _ _) (sqIm_nonneg _ _))

theorem sin_near (hh : Hypot.HypotSpec64CR h.run) (ht : Atan2.Atan2Spec64CR t.run)
    (hx : F32.Fin32 x) (hy : F32.Fin32 y) :
    Nr 22 757 (sinF h t pi (extF x) (abs64F (extF y)))
      (scR pi (atan2R |F32.val x| (asN (F32.val x) (F32.val y)))) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := ab_near hh hx hy
  have hs := ((h1.mul h3 (by norm_num) (by norm_num)).add (h2.mul h4 (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)).absF (by norm_num)
  have hv := ext_abs hx
  refine (scl_near pi (atan2_near ht hv hs ?_
    (fun h' => (abs64F_pz _).zero hv.rel.1 (hv.zero h')) (abs64F_pz _) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)).absF (by norm_num)
  by_cases h0 : F32.val x = 0
  · right; rw [h0]; have := asN_pos (F32.val y); unfold asN at this; exact this.ne'
  · left; exact abs_ne_zero.2 h0

theorem sqRe_both (x y : ℝ) : sqRe (1 - x) y ≠ 0 ∨ sqRe (1 + x) y ≠ 0 := by
  by_cases h : 0 < 1 - x
  · exact .inl (sqRe_pos h).ne'
  · exact .inr (sqRe_pos (by linarith)).ne'

theorem cos_near (hh : Hypot.HypotSpec64CR h.run) (ht : Atan2.Atan2Spec64CR t.run)
    (hx : F32.Fin32 x) (hy : F32.Fin32 y) :
    Nr 21 608 (cosF h t pi (extF x) (abs64F (extF y)))
      (scR pi (2 * atan2R (sqRe (1 - F32.val x) (F32.val y)) (sqRe (1 + F32.val x) (F32.val y)))) := by
  obtain ⟨⟨h1, -⟩, h3, -⟩ := ab_near hh hx hy
  have hr := atan2_near ht h1 h3 (sqRe_both _ _)
    (fun h' => partRe_pz.zero h1.rel.1 (h1.zero h')) partRe_pz (by norm_num) (by norm_num)
  have := (scl_near pi (hr.add hr (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num)).absF (by norm_num)
  rw [two_mul]
  exact this

theorem imF_pz (u v : Binary64) : Pz (imF h a pi u v) := abs64F_pz _
theorem sinF_pz (u v : Binary64) : Pz (sinF h t pi u v) := abs64F_pz _
theorem cosF_pz (u v : Binary64) : Pz (cosF h t pi u v) := abs64F_pz _

end

end Mathri.Complex.Asin
