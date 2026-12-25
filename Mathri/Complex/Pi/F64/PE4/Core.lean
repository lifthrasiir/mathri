/-
`sinh(πw)` and `cosh(πw)` in binary64 with certified real functions, within 16 ulp on finite arguments, and
the programs of `csinpi_pe4` and `ccospi_pe4` from them: at `w = y + ix`, the parts swapped, and at
`w = -y + ix`.
-/
module

public import Mathri.Complex.Pi.F64.Ends
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Complex.Pi

open Mathri.IR FloatLib.Floats Mathri.Complex.Sinh
open Mathri.F64 (Fin64 val inf64 ninf64 zero64)

/-! ## From the hyperbolic functions -/

/-- `(x, y) ↦ (b, a)` for `(a, b) = g y x`. -/
def swapFn64 (n : String) (g : Fn2DI) : Fn2DI where
  name := n
  body := .note (.rem "g(y, x) with its parts exchanged.") <|
    .unpack (names := ["re", "im"])
    (.call (ps := [.f64, .f64]) g.name .dontCare g.body (.tcons (v# 0) (.tcons (v# 1) .tnil))
      (params := ["x", "y"]))
    (pairE (v# 0) (v# 1))

/-- `(x, y) ↦ g (-y) x`. -/
def negFn64 (n : String) (g : Fn2DI) : Fn2DI where
  name := n
  body := .note (.rem "g(-y, x).") <|
    .call (ps := [.f64, .f64]) g.name .dontCare g.body (.tcons (.neg64 (v# 0)) (.tcons (v# 1) .tnil))
      (params := ["x", "y"])

theorem swapFn64_run (n : String) (g : Fn2DI) (x y : Binary64) :
    (swapFn64 n g).run x y = (g.run y x).swap := rfl

theorem negFn64_run (n : String) (g : Fn2DI) (x y : Binary64) :
    (negFn64 n g).run x y = g.run (-y) x := rfl

/-- `sinh(π(u + iv))`; `s` is `sinpi` and `c` is `cospi`. -/
def csinhpiFn (sh : Mathri.Sinh.CertifiedSinhCR) (ch : Mathri.Sinh.CertifiedCoshCR)
    (s c : Mathri.Pi.CertifiedPi64) (e : Exp.CertifiedExpCR) : Fn2DI where
  name := "mathri_csinhpi_pe4"
  body := shellE64 "mathri_csinhpi_special" (mainPi64 true sh.fn ch.fn s.fn c.fn e.fn)
    (sinhPiSpecial64 s.fn c.fn)

/-- `cosh(π(u + iv))`. -/
def ccoshpiFn (sh : Mathri.Sinh.CertifiedSinhCR) (ch : Mathri.Sinh.CertifiedCoshCR)
    (s c : Mathri.Pi.CertifiedPi64) (e : Exp.CertifiedExpCR) : Fn2DI where
  name := "mathri_ccoshpi_pe4"
  body := shellE64 "mathri_ccoshpi_special" (mainPi64 false sh.fn ch.fn s.fn c.fn e.fn)
    (coshPiSpecial64 s.fn c.fn)

def csinpiFn (sh : Mathri.Sinh.CertifiedSinhCR) (ch : Mathri.Sinh.CertifiedCoshCR)
    (s c : Mathri.Pi.CertifiedPi64) (e : Exp.CertifiedExpCR) : Fn2DI :=
  swapFn64 "mathri_csinpi_pe4" (csinhpiFn sh ch s c e)

def ccospiFn (sh : Mathri.Sinh.CertifiedSinhCR) (ch : Mathri.Sinh.CertifiedCoshCR)
    (s c : Mathri.Pi.CertifiedPi64) (e : Exp.CertifiedExpCR) : Fn2DI :=
  negFn64 "mathri_ccospi_pe4" (ccoshpiFn sh ch s c e)

section

variable (sh : Mathri.Sinh.CertifiedSinhCR) (ch : Mathri.Sinh.CertifiedCoshCR)
  (s c : Mathri.Pi.CertifiedPi64) (e : Exp.CertifiedExpCR)

section
variable {u v : Binary64} (hu : Fin64 u) (hv : Fin64 v)
include hu hv

theorem sinh_small_pe4 (h : ¬ c222 < signF (cutU u) (cutU u)) :
    (csinhpiFn sh ch s c e).run u v = (sinhF sh.fn.run ch.fn.run (cutU u) * c.fn.run v,
      coshF sh.fn.run ch.fn.run (cutU u) * s.fn.run (upF v) * downF v) :=
  (shellE64_fin u v _ _ (sinhPiSpecial64 s.fn c.fn) hu hv).trans
    ((mainPi64_ev true sh.fn ch.fn s.fn c.fn e.fn u v).trans (ite_eq_right h))

theorem sinh_big_pe4 (h : c222 < signF (cutU u) (cutU u)) :
    (csinhpiFn sh ch s c e).run u v =
      (farF e.fn.run (cutU u) (signF (cutU u) (c.fn.run v)) (e.fn.run c400 * chalf),
        farF e.fn.run (cutU u) (s.fn.run (upF v)) (e.fn.run c400 * chalf * downF v)) :=
  (shellE64_fin u v _ _ (sinhPiSpecial64 s.fn c.fn) hu hv).trans
    ((mainPi64_ev true sh.fn ch.fn s.fn c.fn e.fn u v).trans (ite_eq_left h))

theorem cosh_small_pe4 (h : ¬ c222 < signF (cutU u) (cutU u)) :
    (ccoshpiFn sh ch s c e).run u v = (coshF sh.fn.run ch.fn.run (cutU u) * c.fn.run v,
      sinhF sh.fn.run ch.fn.run (cutU u) * s.fn.run (upF v) * downF v) :=
  (shellE64_fin u v _ _ (coshPiSpecial64 s.fn c.fn) hu hv).trans
    ((mainPi64_ev false sh.fn ch.fn s.fn c.fn e.fn u v).trans (ite_eq_right h))

theorem cosh_big_pe4 (h : c222 < signF (cutU u) (cutU u)) :
    (ccoshpiFn sh ch s c e).run u v =
      (farF e.fn.run (cutU u) (c.fn.run v) (e.fn.run c400 * chalf),
        farF e.fn.run (cutU u) (signF (cutU u) (s.fn.run (upF v))) (e.fn.run c400 * chalf * downF v)) :=
  (shellE64_fin u v _ _ (coshPiSpecial64 s.fn c.fn) hu hv).trans
    ((mainPi64_ev false sh.fn ch.fn s.fn c.fn e.fn u v).trans (ite_eq_left h))

end

theorem sinh_run_pe4 {x y : Binary64} (h : ¬ (Fin64 x ∧ Fin64 y)) :
    (csinhpiFn sh ch s c e).run x y = ev64 x y (sinhPiSpecial64 s.fn c.fn) := shellE64_not x y _ _ _ h

theorem cosh_run_pe4 {x y : Binary64} (h : ¬ (Fin64 x ∧ Fin64 y)) :
    (ccoshpiFn sh ch s c e).run x y = ev64 x y (coshPiSpecial64 s.fn c.fn) := shellE64_not x y _ _ _ h

/-! ## The main arm -/

/-- The factor `cos πv`. -/
private theorem cos_factor (hc : IsCos c) {v : Binary64} (hv : Fin64 v) :
    Rel (c.fn.run v) (Real.cos (Real.pi * val v)) (uu + 2 ^ (-90 : ℤ)) ∧
      (Real.cos (Real.pi * val v) ≠ 0 → (2 : ℝ) ^ (-1000 : ℤ) ≤ |Real.cos (Real.pi * val v)|) := by
  refine ⟨(rel_cospi hc.sound hv).mono (by norm_num [uu]), fun h => ?_⟩
  exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans
    (cos_pi_lower (F64.onGrid_val hv) fun n hn => h (by rw [hn, cos_pi_half]))

private theorem y_low {y q : ℝ} (h : y ≠ 0 → (2 : ℝ) ^ (-1000 : ℤ) ≤ |y|) (hq : 1 / 2 ^ 100 ≤ q)
    (h0 : y ≠ 0) : (2 : ℝ) ^ (-1100 : ℤ) ≤ |y| * q := by
  refine le_trans (le_of_eq ?_) (mul_le_mul (h h0) hq (by positivity) (abs_nonneg _))
  rw [show (1 : ℝ) / 2 ^ 100 = 2 ^ (-100 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; norm_num

section

variable {u sv k : Binary64} {y q : ℝ} (hu : Fin64 u) (h222 : 222 < |val u|)
  (hs : Rel sv y (uu + 2 ^ (-90 : ℤ))) (y1 : |y| ≤ 1) (y0 : y ≠ 0 → (2 : ℝ) ^ (-1000 : ℤ) ≤ |y|)
include hu h222 hs y1 y0

omit hu hs y1 y0 in
private theorem pi_ge : 500 ≤ |Real.pi * val u| := by
  rw [abs_mul, abs_of_pos Real.pi_pos]
  have := mul_le_mul Real.pi_gt_three.le h222.le (by norm_num) Real.pi_pos.le
  linarith only [this]

/-- The even part beyond 222, without and with `k`. -/
private theorem far_even (hk : Fin64 k ∧ val k = q) (q0 : 1 / 2 ^ 100 ≤ q) (q1 : q ≤ 1) :
    F64.Close64 (farF e.fn.run (cutU u) sv (e.fn.run c400 * chalf)) (Real.cosh (Real.pi * val u) * y) 4 ∧
      F64.Close64 (farF e.fn.run (cutU u) sv (e.fn.run c400 * chalf * k))
        (Real.cosh (Real.pi * val u) * (y * q)) 4 := by
  obtain ⟨d, hd, hC⟩ := (half_exp' (pi_ge h222)).1
  constructor
  · have := part_far e.sound hu h222 hC hd hs y1 y0 one_pos (y_low y0 (by norm_num))
      (H := e.fn.run c400 * chalf) (fun d hd => by
        obtain ⟨h1, -, h3, -⟩ := rel_Hk e.sound hk q0 q1 hd
        rw [mul_one]; exact ⟨h1, h3⟩)
    rwa [mul_one] at this
  · exact part_far e.sound hu h222 hC hd hs y1 y0 (lt_of_lt_of_le (by positivity) q0) (y_low y0 q0)
      (fun d hd => by
        obtain ⟨-, h2, -, h4⟩ := rel_Hk e.sound hk q0 q1 hd
        exact ⟨h2, h4⟩)

/-- The odd part beyond 222. -/
private theorem far_odd (hsg : val (cutU u) < 0 ↔ val u < 0) (hk : Fin64 k ∧ val k = q)
    (q0 : 1 / 2 ^ 100 ≤ q) (q1 : q ≤ 1) :
    F64.Close64 (farF e.fn.run (cutU u) (signF (cutU u) sv) (e.fn.run c400 * chalf))
        (Real.sinh (Real.pi * val u) * y) 4 ∧
      F64.Close64 (farF e.fn.run (cutU u) (signF (cutU u) sv) (e.fn.run c400 * chalf * k))
        (Real.sinh (Real.pi * val u) * (y * q)) 4 := by
  obtain ⟨d, hd, hC⟩ := (half_exp' (pi_ge h222)).2
  obtain ⟨f, w⟩ := signF_spec (cutU_spec hu).1 hs.1
  have key : ∃ z : ℝ, Rel (signF (cutU u) sv) z (uu + 2 ^ (-90 : ℤ)) ∧ |z| ≤ 1 ∧
      (z ≠ 0 → (2 : ℝ) ^ (-1000 : ℤ) ≤ |z|) ∧
      ∀ r, Real.sinh (Real.pi * val u) * (y * r) = Real.sinh |Real.pi * val u| * (z * r) := by
    by_cases h0 : val u < 0
    · have hp : Real.pi * val u < 0 := mul_neg_of_pos_of_neg Real.pi_pos h0
      refine ⟨-y, ⟨f, ?_⟩, by rwa [abs_neg], fun hz => by rw [abs_neg]; exact y0 (neg_ne_zero.1 hz),
        fun r => ?_⟩
      · have := hs.neg.2
        rwa [F64.val_neg hs.1, ← w.trans (ite_eq_left (hsg.2 h0))] at this
      · rw [abs_of_neg hp, Real.sinh_neg]; ring
    · have hp : 0 ≤ Real.pi * val u := mul_nonneg Real.pi_pos.le (not_lt.1 h0)
      refine ⟨y, ⟨f, ?_⟩, y1, y0, fun r => by rw [abs_of_nonneg hp]⟩
      have := hs.2
      rwa [← w.trans (ite_eq_right (fun h => h0 (hsg.1 h)))] at this
  obtain ⟨z, hz, z1, z0, hr⟩ := key
  constructor
  · have := part_far e.sound hu h222 hC hd hz z1 z0 one_pos (y_low z0 (by norm_num))
      (H := e.fn.run c400 * chalf) (fun d hd => by
        obtain ⟨h1, -, h3, -⟩ := rel_Hk e.sound hk q0 q1 hd
        rw [mul_one]; exact ⟨h1, h3⟩)
    rwa [← hr, mul_one] at this
  · rw [hr]
    exact part_far e.sound hu h222 hC hd hz z1 z0 (lt_of_lt_of_le (by positivity) q0) (y_low z0 q0)
      (fun d hd => by
        obtain ⟨-, h2, -, h4⟩ := rel_Hk e.sound hk q0 q1 hd
        exact ⟨h2, h4⟩)

end

section

variable (hs : IsSin s) (hc : IsCos c)
include hs hc

theorem csinhpi_close {u v : Binary64} (hu : Fin64 u) (hv : Fin64 v) :
    F64.Close64 ((csinhpiFn sh ch s c e).run u v).1
        (Real.sinh (Real.pi * val u) * Real.cos (Real.pi * val v)) 4 ∧
      F64.Close64 ((csinhpiFn sh ch s c e).run u v).2
        (Real.cosh (Real.pi * val u) * Real.sin (Real.pi * val v)) 4 := by
  obtain ⟨c1, c0⟩ := cos_factor c hc hv
  obtain ⟨y, q, k1, k2, q0, q1, r1, y1, y0, hy⟩ := sin_factor hs.sound hv
  have cl := Real.abs_cos_le_one (Real.pi * val v)
  have q0' : 0 ≤ q := le_trans (by positivity) q0
  rw [← hy]
  rcases cut_cases hu with ⟨h, h1, h2⟩ | ⟨h, -, h1, h2⟩
  · rw [sinh_small_pe4 sh ch s c e hu hv h]
    have f1 := (cutU_spec hu).1
    have hS := ap_sinhF f1 h1 sh.sound ch.sound
    have hC := Ap.of_rel (rel_coshF f1 h1 sh.sound ch.sound) (l := 4 * uu) (by norm_num [uu])
      zero_le_one
    obtain ⟨b1, b2⟩ := hyp_bd f1 h1
    rw [h2] at hS hC b1 b2
    exact ⟨(part_small hS b1 c1 cl ⟨k1, k2⟩ q0' q1).1, (part_small hC b2 r1 y1 ⟨k1, k2⟩ q0' q1).2⟩
  · rw [sinh_big_pe4 sh ch s c e hu hv h]
    exact ⟨(far_odd e hu h1 c1 cl c0 h2 ⟨k1, k2⟩ q0 q1).1,
      (far_even e hu h1 r1 y1 y0 ⟨k1, k2⟩ q0 q1).2⟩

theorem ccoshpi_close {u v : Binary64} (hu : Fin64 u) (hv : Fin64 v) :
    F64.Close64 ((ccoshpiFn sh ch s c e).run u v).1
        (Real.cosh (Real.pi * val u) * Real.cos (Real.pi * val v)) 4 ∧
      F64.Close64 ((ccoshpiFn sh ch s c e).run u v).2
        (Real.sinh (Real.pi * val u) * Real.sin (Real.pi * val v)) 4 := by
  obtain ⟨c1, c0⟩ := cos_factor c hc hv
  obtain ⟨y, q, k1, k2, q0, q1, r1, y1, y0, hy⟩ := sin_factor hs.sound hv
  have cl := Real.abs_cos_le_one (Real.pi * val v)
  have q0' : 0 ≤ q := le_trans (by positivity) q0
  rw [← hy]
  rcases cut_cases hu with ⟨h, h1, h2⟩ | ⟨h, -, h1, h2⟩
  · rw [cosh_small_pe4 sh ch s c e hu hv h]
    have f1 := (cutU_spec hu).1
    have hS := ap_sinhF f1 h1 sh.sound ch.sound
    have hC := Ap.of_rel (rel_coshF f1 h1 sh.sound ch.sound) (l := 4 * uu) (by norm_num [uu])
      zero_le_one
    obtain ⟨b1, b2⟩ := hyp_bd f1 h1
    rw [h2] at hS hC b1 b2
    exact ⟨(part_small hC b2 c1 cl ⟨k1, k2⟩ q0' q1).1, (part_small hS b1 r1 y1 ⟨k1, k2⟩ q0' q1).2⟩
  · rw [cosh_big_pe4 sh ch s c e hu hv h]
    exact ⟨(far_even e hu h1 c1 cl c0 ⟨k1, k2⟩ q0 q1).1,
      (far_odd e hu h1 r1 y1 y0 h2 ⟨k1, k2⟩ q0 q1).2⟩

end

end

end Mathri.Complex.Pi
