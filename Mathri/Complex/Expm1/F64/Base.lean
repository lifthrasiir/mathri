/-
The angle `y·log B` for `cexp2m1` and `cexp10m1`: the cosine and the sine of
`Mathri.Complex.Exp2.F64.Cis`, and `y·log B` for the sine below `|y| = 2^-90`, where that one is not
defined. Both are within `4.3·2^-53`, relatively, up to the subnormal numbers.
-/
module

public import Mathri.Complex.Expm1.F64.Sound
public import Mathri.Complex.Exp2.F64.Core
import Mathri.Complex.Sinh.Rel
import Mathri.Complex.Sinh.F64.Ends
import Mathri.Complex.Sinh.F64.Last
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Complex.Expm1

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val)
open Mathri.Complex.Exp2 (RedTab64 cisBody64 cis64 tinyE)

/-- `(cos(y·log B), sin(y·log B))`, `y = v# 0`; `cL` is the word of `log B`, and `cn` the name of the
function of the angle. -/
def angB (cn : String) (s c : Fn1D) (T : RedTab64) (cL : ℕ) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .unpack (names := ["c", "s"])
    (.call (ps := [.f64]) cn .dontCare (cisBody64 s c T) (.tcons (v# 0) .tnil) (params := ["y"]))
    (.note (.rem "Below 2^-90 sin(y log B) is y log B, which the reduction leaves out.") <|
      pairE (v# 1) (.ite (tinyE (v# 2)) (.mul64 (v# 2) (.f64 cL)) (v# 0)))

private theorem unpack_call (cn : String) (X : Exp [.f64] (.tup [.f64, .f64]))
    (k : Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64])) (x y : Binary64) :
    (Exp.unpack (.call (ps := [.f64]) cn .dontCare X (.tcons (v# 0) .tnil)) k).eval (env2 x y) =
      k.eval (env4 (X.eval (.cons y .nil)).2.1 (X.eval (.cons y .nil)).1 x y) := rfl

section

variable (cn : String) (s c : Fn1D) (T : RedTab64) (cL : ℕ)

private theorem angB_eval (x y : Binary64) : (angB cn s c T cL).eval (env2 x y) =
    (pairE (v# 1) (.ite (tinyE (v# 2)) (.mul64 (v# 2) (.f64 cL)) (v# 0)) :
      Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64])).eval
        (env4 (cis64 s c T y).2 (cis64 s c T y).1 x y) := by
  have h := unpack_call cn (cisBody64 s c T)
    (pairE (v# 1) (.ite (tinyE (v# 2)) (.mul64 (v# 2) (.f64 cL)) (v# 0))) x y
  rw [cis64]
  exact h

private theorem cosA_ev (x y : Binary64) : cosA (angB cn s c T cL) x y = (cis64 s c T y).1 := by
  unfold cosA; rw [angB_eval]; exact (Sinh.pair_ev _ _ _).1

private theorem sinA_ev (x y : Binary64) : sinA (angB cn s c T cL) x y =
    (Exp.ite (tinyE (v# 2)) (.mul64 (v# 2) (.f64 cL)) (v# 0)).eval
      (env4 (cis64 s c T y).2 (cis64 s c T y).1 x y) := by
  unfold sinA; rw [angB_eval]; exact (Sinh.pair_ev _ _ _).2

end

/-- `y·log B` for a tiny `y`. -/
private theorem tiny_ang {y l : Binary64} {L : ℝ} (hy : Fin64 y) (h0 : val y ≠ 0)
    (hl : |val y| < 1 / 2 ^ 90) (hL0 : 69 / 100 ≤ L) (hL1 : L ≤ 3) (hL : Rel l L uu) :
    Fin64 (y * l) ∧ |val (y * l) - Real.sin (val y * L)| ≤ 43 / 10 * uu * |Real.sin (val y * L)| + hh ∧
      13 / 10 * hh ≤ |Real.sin (val y * L)| := by
  have hLp : 0 < L := by linarith only [hL0]
  have hu : 0 < uu := by unfold uu; positivity
  have bl : |val l - L| ≤ uu * L := by have := hL.2; rwa [abs_of_pos hLp] at this
  have hy0 := val_lower64 hy h0
  have e74 : (2 : ℝ) ^ (-1074 : ℤ) = 2 * hh := by
    unfold hh; rw [show (-1074 : ℤ) = -1075 + 1 by norm_num, zpow_add₀ (by norm_num), zpow_one]; ring
  rw [e74] at hy0
  have hp : |val y * val l - val y * L| ≤ uu * |val y * L| := by
    rw [← mul_sub, abs_mul, abs_mul, abs_of_pos hLp]
    have := mul_le_mul_of_nonneg_left bl (abs_nonneg (val y)); linarith only [this]
  have ht : |val y * L| ≤ 1 / 2 ^ 88 := by
    rw [abs_mul, abs_of_pos hLp]
    exact (mul_le_mul hl.le hL1 hLp.le (by positivity)).trans (by norm_num)
  have htn : val y * L ≠ 0 := mul_ne_zero h0 hLp.ne'
  have hlow : 138 / 100 * hh ≤ |val y * L| := by
    rw [abs_mul, abs_of_pos hLp]
    have h1 := mul_le_mul hy0 hL0 (by norm_num) (abs_nonneg _)
    linarith only [h1]
  obtain ⟨s1, s2⟩ := sin_tiny htn
  obtain ⟨f, v⟩ := F64.mul_ok hy hL.1 (by
    have h1 := abs_sub_abs_le_abs_sub (val y * val l) (val y * L)
    rw [uu_eq] at hp
    have : (1 : ℝ) / 2 ^ 88 ≤ 1 := by norm_num
    have h2 : (4 : ℝ) ≤ 2 ^ 64 := by norm_num
    generalize (1 : ℝ) / 2 ^ 88 = q at *
    generalize (2 : ℝ) ^ 64 = q' at *
    linarith only [h1, hp, ht, this, h2, abs_nonneg (val y * L)])
  have r : Rnd (val (y * l)) (val y * val l) := by rw [v]; exact rnd_roundAt _
  have r1 := r.err hp
  generalize val y * L = t at *
  have ht0 := abs_nonneg t
  have h3 : |t| ^ 3 ≤ 1 / 1000 * uu * |t| := by
    rw [pow_succ]
    refine mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ ht0 ht 2).trans ?_) ht0
    rw [uu_eq]; norm_num
  have h4 := abs_sub_le (val (y * l)) t (Real.sin t)
  have h0' := hh_pos
  refine ⟨f, ?_, ?_⟩
  · rw [uu_eq] at r1 h3 ⊢
    linarith only [r1, h3, h4, s1, s2, ht0]
  · rw [uu_eq] at h3
    linarith only [h3, s1, hlow, ht0, h0']

/-- **The angle.** -/
theorem angB_ok (cn : String) {s c : Fn1D} (hs : Mathri.Pi.SinPiSpec64 s.run none)
    (hc : Mathri.Pi.CosPiSpec64 c.run none) {T : RedTab64} {L : ℝ} {cL : ℕ}
    (hT : T.OK (2 * L / Real.pi)) (hL0 : 69 / 100 ≤ L) (hL1 : L ≤ 3) (hL : Rel (F64.d64 cL) L uu)
    (x : Binary64) {y : Binary64} (hy : Fin64 y) (h0 : val y ≠ 0) :
    Ang (cosA (angB cn s c T cL) x y) (sinA (angB cn s c T cL) x y) (val y * L) (43 / 10) := by
  obtain ⟨⟨c1, c2⟩, c3⟩ := Exp2.cis64_spec hs hc hT hy
  have ek : Exp2.κ64 = 43 / 10 * uu := by unfold Exp2.κ64; rw [Exp2.uu_u]
  rw [ek] at c1 c3
  have hp : (0 : ℝ) < 1 / 2 ^ 159 := by positivity
  have hc0 : Real.cos (val y * L) ≠ 0 := abs_pos.1 (hp.trans_le c2)
  have ht := Exp2.Run64.tiny_iff (ρ := env4 (cis64 s c T y).2 (cis64 s c T y).1 x y) (i := v# 2) hy
  rw [cosA_ev, sinA_ev]
  by_cases h : (tinyE (v# 2)).eval (env4 (cis64 s c T y).2 (cis64 s c T y).1 x y) = true
  · rw [ite_t h, Sinh.mul_ev]
    obtain ⟨f, a1, a2⟩ := tiny_ang (l := F64.d64 cL) hy h0 (ht.1 h) hL0 hL1 hL
    have h1 := hh_pos
    have hs0 : Real.sin (val y * L) ≠ 0 := abs_pos.1 (by linarith only [h1, a2])
    have a3 : |val (y * F64.d64 cL) - Real.sin (val y * L)| ≤ 8 / 10 * |Real.sin (val y * L)| := by
      rw [uu_eq] at a1
      linarith only [a1, a2, abs_nonneg (Real.sin (val y * L)), h1]
    obtain ⟨n1, n2⟩ := sign_rel (by norm_num) a3 hs0
    exact ⟨c1.1, c1.2, hc0, f, a1, n1, n2⟩
  · rw [ite_f h]
    obtain ⟨a1, a2⟩ := c3 (ht.2 h)
    have hs0 : Real.sin (val y * L) ≠ 0 := abs_pos.1 (hp.trans_le a2)
    obtain ⟨n1, n2⟩ := sign_rel (by rw [uu_eq]; norm_num) a1.2 hs0
    exact ⟨c1.1, c1.2, hc0, a1.1, a1.2.trans (le_add_of_nonneg_right hh_pos.le), n1, n2⟩

end Mathri.Complex.Expm1
