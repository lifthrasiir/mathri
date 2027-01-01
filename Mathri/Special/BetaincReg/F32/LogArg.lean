/-
`log(1 + q)` for a small `q` known to a relative error, or `log h` for a product `h` (`logF_near`): with `G = 1 + Q` rounded, the rounding
error goes into the second argument of `lgF`.
-/
module

public import Mathri.Special.BetaincReg.F32.Lg
import Mathri.F64.FastSum
import Mathri.F64.Exact
import FloatLib.Floats.Formats.BinaryInterchange.Analysis.HalfUlp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincReg.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.GammaInc

/-- `log(1 + Q)` or `log P`. -/
def logF (g : Bool) (Q P : Binary64) : Binary64 :=
  let G := cN 1 + Q
  lgF (if g then G else P) (if g then Q - (G - cN 1) else cN 0)

theorem log_lip {m s t : ℝ} (hm : 0 < m) (hs : m ≤ s) (ht : m ≤ t) : |Real.log s - Real.log t| ≤ |s - t| / m := by
  have key : ∀ {s t : ℝ}, m ≤ s → m ≤ t → Real.log s - Real.log t ≤ |s - t| / m := fun {s t} hs ht => by
    have s0 := hm.trans_le hs
    have t0 := hm.trans_le ht
    rw [← Real.log_div s0.ne' t0.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos s0 t0)).trans ?_
    rw [show s / t - 1 = (s - t) / t by field_simp]
    refine (le_abs_self _).trans ?_
    rw [abs_div, abs_of_pos t0]; exact div_le_div_of_nonneg_left (abs_nonneg _) hm ht
  rw [abs_le]
  have h1 := key hs ht
  have h2 := key ht hs
  rw [abs_sub_comm] at h2
  constructor <;> linarith only [h1, h2]

theorem log_two_terms {t : ℝ} (h : |t| ≤ 1 / 2) : |Real.log (1 - t) + t| ≤ 2 * t ^ 2 := by
  have h1 := Real.abs_log_sub_add_sum_range_le (x := t) (by linarith only [h]) 1
  simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one] at h1
  rw [add_comm]
  refine h1.trans ?_
  rw [div_le_iff₀ (by linarith only [h]), ← sq_abs t]
  have := mul_le_mul_of_nonneg_left h (sq_nonneg |t|)
  rw [show 1 + 1 = 2 from rfl]; linarith only [this]

private theorem big : (2 : ℝ) ^ 400 ≤ 2 ^ (1023 : ℤ) := by
  rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)

/-- The case `1 + Q`. -/
private theorem one_near {Q : Binary64} {q : ℝ} (fQ : Fin64 Q) (hQ : |val Q - q| ≤ 3 / 2 ^ 52 * |q| + 1 / 2 ^ 930)
    (h1 : -(1 / 2) ≤ val Q) (h2 : val Q ≤ 1 / 2) :
    Fin64 (logF true Q Q) ∧ |val (logF true Q Q) - Real.log (1 + q)| ≤ 1150 / 2 ^ 52 * |q| + 1 / 2 ^ 920 := by
  have η0 : 0 ≤ η := by unfold η; positivity
  have η1 : η ≤ 1 / 2 ^ 1070 := by norm_num [η]
  have u0 : u = 1 / 2 ^ 53 := by norm_num [u]
  have t1 : (1 : ℝ) / 2 ^ 1070 ≤ 1 / 2 ^ 80 * (1 / 2 ^ 920) := by norm_num
  have t2 : (1 : ℝ) / 2 ^ 930 ≤ 1 / 2 ^ 10 * (1 / 2 ^ 920) := by norm_num
  have t3 : (1 : ℝ) / 2 ^ 1060 ≤ 1 / 2 ^ 80 * (1 / 2 ^ 920) := by norm_num
  have t4 : (1 : ℝ) / 2 ^ 920 ≤ 1 / 2 ^ 100 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have t0 : (0 : ℝ) < 1 / 2 ^ 920 := by positivity
  obtain ⟨fO, vO⟩ := cN_spec (n := 1) (by norm_num)
  rw [Nat.cast_one] at vO
  have big' : ∀ {z : ℝ}, |z| ≤ 4 → |z| ≤ 2 ^ (1023 : ℤ) := fun h => h.trans (le_trans (by norm_num) big)
  have g1 : OnGrid 1 := by have := onGrid_val fO; rwa [vO] at this
  have gh : OnGrid (1 / 2) := by
    have := onGrid_of_int 1 (-1) (by norm_num) (by norm_num); norm_num at this ⊢; exact this
  have g3 : OnGrid (3 / 2) := by
    have := onGrid_of_int 3 (-1) (by norm_num) (by norm_num); norm_num at this ⊢; exact this
  have fG := add_fin fO fQ (big' (by rw [vO, abs_le]; constructor <;> linarith only [h1, h2]))
  have vG := add_val fG
  rw [vO] at vG
  set Q0 := val Q with hQ0
  set G := val (cN 1 + Q) with hG
  have G1 : 1 / 2 ≤ G := by rw [vG]; exact rn_ge gh (by linarith only [h1])
  have G2 : G ≤ 3 / 2 := by rw [vG]; exact rn_le g3 (by linarith only [h2])
  have G0 : 0 < G := by linarith only [G1]
  -- the rounding error
  set ε := G - (1 + Q0) with hε
  have e1 : |ε| ≤ 1 / 2 ^ 52 := by
    have := roundAt_err (1 + Q0)
    rw [← vG, u0, abs_of_nonneg (by linarith only [h1] : 0 ≤ 1 + Q0)] at this
    norm_num at t1 t4 η1 ⊢; linarith only [this, η1, h2, t1, t4]
  have e2 : |ε| ≤ |Q0| := by
    have := Model.abs_roundAt_sub_le_abs_sub (fmt := fmt) (f := 1) ((onGrid_iff _).2 g1) (1 + Q0)
    rw [← vG] at this
    refine this.trans (le_of_eq ?_); rw [← abs_neg]; congr 1; ring
  have fM := sub_fin fG fO (big' (by rw [vO, abs_le]; constructor <;> linarith only [G1, G2]))
  have vM : val (cN 1 + Q - cN 1) = G - 1 := by
    rw [sub_val fM, vO]; exact sterbenz (onGrid_val fG) g1 (by linarith only [G2]) (by linarith only [G1])
  have fL := sub_fin fQ fM (big' (by rw [vM, abs_le]; constructor <;> linarith only [G1, G2, h1, h2]))
  have vL := sub_val fL
  have eL : |val (Q - (cN 1 + Q - cN 1)) - -ε| ≤ 1 / 2 ^ 53 * |ε| + 1 / 2 ^ 1070 := by
    rw [vL, vM, show Q0 - (G - 1) = -ε by rw [hε]; ring]
    have := roundAt_err (-ε); rw [u0, abs_neg] at this; exact this.trans (by linarith only [η1])
  set L := val (Q - (cN 1 + Q - cN 1)) with hL
  have a0 := abs_nonneg ε
  have L1 : |L| ≤ 2 * |ε| + 1 / 2 ^ 1070 := by
    have := abs_sub_abs_le_abs_sub L (-ε); rw [abs_neg] at this; linarith only [this, eL, a0]
  have L2 : |L| ≤ 1 / 2 ^ 50 := by norm_num at t1 t4 L1 e1 ⊢; linarith only [L1, e1, t1, t4]
  obtain ⟨F, hF⟩ := lgF_near fG fL (le_trans (by norm_num) G1) (by rw [← hL, ← hG]; norm_num at L2 ⊢; linarith only [L2, G1])
  refine ⟨F, ?_⟩
  rw [← hL, ← hG] at hF
  -- `log G`
  have q0 := abs_nonneg Q0
  have k1 : |Real.log G| ≤ 4 * |Q0| := by
    have := log_lip (m := 1 / 2) (by norm_num) G1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
    rw [Real.log_one, sub_zero] at this
    have a := abs_add_le ε Q0
    rw [show ε + Q0 = G - 1 by rw [hε]; ring] at a
    linarith only [this, a, e2]
  have k2 : |L / G| ≤ 2 * |L| := by
    rw [abs_div, abs_of_pos G0, div_le_iff₀ G0]; have := mul_le_mul_of_nonneg_left G1 (abs_nonneg L); linarith only [this]
  -- `log(1 + Q)`
  have tt : |ε / G| ≤ 2 * |ε| := by
    rw [abs_div, abs_of_pos G0, div_le_iff₀ G0]; have := mul_le_mul_of_nonneg_left G1 a0; linarith only [this]
  have k3 : |Real.log (1 + Q0) - (Real.log G - ε / G)| ≤ 8 / 2 ^ 52 * |Q0| := by
    have p : 0 < 1 - ε / G := by have := (abs_le.1 tt).2; norm_num at e1; linarith only [this, e1]
    have e : Real.log (1 + Q0) = Real.log G + Real.log (1 - ε / G) := by
      rw [← Real.log_mul G0.ne' p.ne']; congr 1; rw [hε]; field_simp; ring
    rw [e, show Real.log G + Real.log (1 - ε / G) - (Real.log G - ε / G) = Real.log (1 - ε / G) + ε / G by ring]
    refine (log_two_terms (by norm_num at e1 ⊢; linarith only [tt, e1])).trans ?_
    rw [← sq_abs]
    have m1 := mul_le_mul tt tt (abs_nonneg _) (by positivity)
    have m2 := mul_le_mul e1 e2 a0 (by positivity)
    linarith only [m1, m2]
  have k4 : |L / G + ε / G| ≤ 2 * (1 / 2 ^ 53 * |ε| + 1 / 2 ^ 1070) := by
    rw [← add_div, abs_div, abs_of_pos G0, div_le_iff₀ G0]
    rw [sub_neg_eq_add] at eL
    have := mul_le_mul_of_nonneg_left G1 (by positivity : 0 ≤ 2 * (1 / 2 ^ 53 * |ε| + 1 / 2 ^ 1070)); linarith only [this, eL]
  -- `log(1 + q)`
  have q1 := abs_nonneg q
  have hq : |Q0| ≤ (1 + 1 / 2 ^ 50) * |q| + 1 / 2 ^ 930 := by
    have := abs_sub_abs_le_abs_sub Q0 q; norm_num at this hQ ⊢; linarith only [this, hQ, q1]
  have qa : |q| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub q Q0; rw [abs_sub_comm q] at this
    have r : |Q0| ≤ 1 / 2 := abs_le.2 ⟨h1, h2⟩
    norm_num at this hQ t2 t4 ⊢; linarith only [this, hQ, r, t2, t4]
  have k5 : |Real.log (1 + Q0) - Real.log (1 + q)| ≤ 4 * |Q0 - q| := by
    have r := abs_le.1 (hQ.trans (by norm_num at t2 t4 ⊢; linarith only [qa, t2, t4] : _ ≤ (1 : ℝ) / 4))
    have := log_lip (m := 1 / 4) (s := 1 + Q0) (t := 1 + q) (by norm_num) (by linarith only [h1]) (by linarith only [h1, r.2])
    rw [show 1 + Q0 - (1 + q) = Q0 - q by ring] at this; linarith only [this]
  have s : val (logF true Q Q) - Real.log (1 + q) = (val (lgF (cN 1 + Q) (Q - (cN 1 + Q - cN 1))) - (Real.log G + L / G)) + (L / G + ε / G)
      - (Real.log (1 + Q0) - (Real.log G - ε / G)) + (Real.log (1 + Q0) - Real.log (1 + q)) := by
    simp only [logF, ite_true]; ring
  rw [s]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl).trans ?_
  norm_num at hF k4 k3 k5 hQ hq L1 k2 t1 t2 t3 t0 ⊢
  linarith only [hF, k1, k2, k3, k4, k5, hQ, hq, L1, e2, t1, t2, t3, t0, q1, q0]

/-- A larger `Q`, where an error of `1 + q` in proportion is enough. -/
private theorem one_big {Q : Binary64} {q : ℝ} (fQ : Fin64 Q) (hQ : |val Q - q| ≤ 3 / 2 ^ 52 * |q| + 1 / 2 ^ 930)
    (h1 : 1 / 2 ≤ val Q) (h2 : val Q ≤ 2 ^ 300) :
    Fin64 (logF true Q Q) ∧ |val (logF true Q Q) - Real.log (1 + q)| ≤ 281 / 2 ^ 52 * |Real.log (1 + q)| + 1150 / 2 ^ 52 * |q| + 1 / 2 ^ 920 := by
  have η1 : η ≤ 1 / 2 ^ 100 := by norm_num [η]
  have u0 : u = 1 / 2 ^ 53 := by norm_num [u]
  have t2 : (1 : ℝ) / 2 ^ 930 ≤ 1 / 2 ^ 100 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have t3 : (1 : ℝ) / 2 ^ 1060 ≤ 1 / 2 ^ 100 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have t0 : (0 : ℝ) < 1 / 2 ^ 920 := by positivity
  obtain ⟨fO, vO⟩ := cN_spec (n := 1) (by norm_num)
  rw [Nat.cast_one] at vO
  have big' : ∀ {z : ℝ}, |z| ≤ 2 ^ 302 → |z| ≤ 2 ^ (1023 : ℤ) := fun h => h.trans (le_trans (by norm_num) big)
  have h2' : 4 * val Q ≤ 2 ^ 302 := by norm_num at h2 ⊢; linarith only [h2]
  have Q4 : (4 : ℝ) ≤ 2 ^ 299 := by norm_num
  have fG := add_fin fO fQ (big' (by rw [vO, abs_of_nonneg (by linarith only [h1])]; linarith only [h1, h2']))
  have vG := add_val fG
  rw [vO] at vG
  set Q0 := val Q with hQ0
  set G := val (cN 1 + Q) with hG
  have a1 := abs_le.1 (roundAt_err (1 + Q0))
  rw [← vG, u0, abs_of_nonneg (by linarith only [h1] : 0 ≤ 1 + Q0)] at a1
  norm_num at a1 η1
  have G1 : 1 ≤ G := by linarith only [a1.1, η1, h1]
  have G2 : G ≤ 4 * Q0 := by linarith only [a1.2, η1, h1]
  have G0 : 0 < G := by linarith only [G1]
  have fM := sub_fin fG fO (big' (by rw [vO, abs_of_nonneg (by linarith only [G1])]; linarith only [G1, G2, h2']))
  have a2 := abs_le.1 (roundAt_err (G - 1))
  rw [u0, abs_of_nonneg (by linarith only [G1] : 0 ≤ G - 1)] at a2
  have vM := sub_val fM
  rw [vO, ← hG] at vM
  rw [← vM] at a2
  set M := val (cN 1 + Q - cN 1) with hM
  have a3 : |Q0 - M| ≤ 21 / 10 / 2 ^ 53 * (1 + Q0) := by
    norm_num at a2 ⊢; rw [abs_le]; constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, η1, h1]
  have fL := sub_fin fQ fM (big' (a3.trans (by norm_num; norm_num at h2'; linarith only [h2', h1])))
  have vL := sub_val fL
  rw [← hM, ← hQ0] at vL
  have a4 := roundAt_err (Q0 - M)
  rw [← vL, u0] at a4
  set L := val (Q - (cN 1 + Q - cN 1)) with hL
  have L1 : |L| ≤ 1 / 2 ^ 51 * G := by
    have := abs_sub_abs_le_abs_sub L (Q0 - M)
    norm_num at a3 a4 ⊢; linarith only [this, a3, a4, η1, a1.1, h1]
  obtain ⟨F, hF⟩ := lgF_near fG fL (le_trans (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)) G1)
    (by rw [← hL, ← hG]; refine L1.trans ?_; norm_num; linarith only [G0])
  refine ⟨F, ?_⟩
  rw [← hL, ← hG] at hF
  have k2 : |L / G| ≤ 1 / 2 ^ 51 := by rw [abs_div, abs_of_pos G0, div_le_iff₀ G0]; exact L1
  -- `q`
  have hq := abs_le.1 hQ
  have q0 : 1 / 4 ≤ q := by
    by_contra hh
    rw [not_le] at hh
    rcases le_total 0 q with s | s
    · rw [abs_of_nonneg s] at hq; norm_num at hq t2; linarith only [hq.1, hq.2, h1, hh, t2]
    · rw [abs_of_nonpos s] at hq; norm_num at hq t2; linarith only [hq.1, hq.2, h1, s, t2]
  rw [abs_of_pos (by linarith only [q0] : 0 < q)] at hq ⊢
  have k5 : |Real.log G - Real.log (1 + q)| ≤ 10 / 2 ^ 52 := by
    refine (log_lip (m := (1 + q) / 2) (by linarith only [q0]) ?_ (by linarith only [q0])).trans ?_
    · norm_num at hq t2; linarith only [a1.1, η1, hq.1, q0, t2]
    · rw [div_le_iff₀ (by linarith only [q0]), abs_le]
      norm_num at hq t2 ⊢; constructor <;> linarith only [a1.1, a1.2, η1, hq.1, hq.2, q0, t2]
  have s : val (logF true Q Q) - Real.log (1 + q) = (val (lgF (cN 1 + Q) (Q - (cN 1 + Q - cN 1))) - (Real.log G + L / G)) + L / G + (Real.log G - Real.log (1 + q)) := by
    simp only [logF, ite_true]; ring
  rw [s]
  refine (abs_add_three _ _ _).trans ?_
  have b := abs_sub_abs_le_abs_sub (Real.log G) (Real.log (1 + q))
  have c := abs_nonneg (Real.log (1 + q))
  norm_num at hF k2 k5 t3 t0 ⊢
  linarith only [hF, k2, k5, t3, t0, b, c, q0]

/-- Just below `-1/2`, where a rounding can take a quotient. -/
private theorem one_low {Q : Binary64} {q : ℝ} (fQ : Fin64 Q) (hQ : |val Q - q| ≤ 3 / 2 ^ 52 * |q| + 1 / 2 ^ 930)
    (h1 : -(51 / 100) ≤ val Q) (h2 : val Q ≤ -(1 / 2)) :
    Fin64 (logF true Q Q) ∧ |val (logF true Q Q) - Real.log (1 + q)| ≤ 1150 / 2 ^ 52 * |q| + 1 / 2 ^ 920 := by
  have η1 : η ≤ 1 / 2 ^ 100 := by norm_num [η]
  have u0 : u = 1 / 2 ^ 53 := by norm_num [u]
  have t2 : (1 : ℝ) / 2 ^ 930 ≤ 1 / 2 ^ 100 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have t3 : (1 : ℝ) / 2 ^ 1060 ≤ 1 / 2 ^ 100 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have t0 : (0 : ℝ) < 1 / 2 ^ 920 := by positivity
  obtain ⟨fO, vO⟩ := cN_spec (n := 1) (by norm_num)
  rw [Nat.cast_one] at vO
  have big' : ∀ {z : ℝ}, |z| ≤ 4 → |z| ≤ 2 ^ (1023 : ℤ) := fun h => h.trans (by
    rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]
    exact le_trans (by norm_num : (4 : ℝ) ≤ 2 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have r : ∀ {z : ℝ}, |z| ≤ 1 → |Model.roundAt fmt z - z| ≤ 1 / 2 ^ 52 := fun {z} hz => by
    have E := roundAt_err z
    rw [u0] at E; norm_num at η1 ⊢; linarith only [E, η1, hz]
  have fG : Fin64 (cN 1 + Q) := add_fin fO fQ (big' (by rw [vO, abs_le]; constructor <;> linarith only [h1, h2]))
  have eG := r (z := 1 + val Q) (by rw [abs_le]; constructor <;> linarith only [h1, h2])
  rw [← vO, ← add_val fG, vO] at eG
  have eG := abs_le.1 eG
  norm_num at eG
  have fG1 : Fin64 (cN 1 + Q - cN 1) := sub_fin fG fO (big' (by rw [vO, abs_le]; constructor <;> linarith only [h1, h2, eG.1, eG.2]))
  have e1 := r (z := val (cN 1 + Q) - 1) (by rw [abs_le]; constructor <;> linarith only [h1, h2, eG.1, eG.2])
  rw [← vO, ← sub_val fG1, vO] at e1
  have e1 := abs_le.1 e1
  norm_num at e1
  have fL : Fin64 (Q - (cN 1 + Q - cN 1)) := sub_fin fQ fG1 (big' (by rw [abs_le]; constructor <;> linarith only [h1, h2, eG.1, eG.2, e1.1, e1.2]))
  have e2 := r (z := val Q - val (cN 1 + Q - cN 1)) (by rw [abs_le]; constructor <;> linarith only [h1, h2, eG.1, eG.2, e1.1, e1.2])
  rw [← sub_val fL] at e2
  have e2 := abs_le.1 e2
  norm_num at e2
  have G0 : 48 / 100 ≤ val (cN 1 + Q) := by linarith only [eG.1, h1]
  have l : |val (Q - (cN 1 + Q - cN 1))| ≤ 3 / 2 ^ 52 := by norm_num; rw [abs_le]; constructor <;> linarith only [eG.1, eG.2, e1.1, e1.2, e2.1, e2.2]
  obtain ⟨F, k⟩ := lgF_near' fG fL (le_trans (le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num : 2 ≤ 1010))) (by norm_num)) G0)
    (l.trans (le_trans (by norm_num) G0))
  have e : logF true Q Q = lgF (cN 1 + Q) (Q - (cN 1 + Q - cN 1)) := by simp only [logF, ite_true]
  rw [e]
  refine ⟨F, ?_⟩
  have gp : 0 < val (cN 1 + Q) := by linarith only [G0]
  have d : |val (Q - (cN 1 + Q - cN 1)) / val (cN 1 + Q)| ≤ 7 / 2 ^ 52 := by
    rw [abs_div, abs_of_pos gp, div_le_iff₀ gp]; norm_num at l ⊢; linarith only [l, G0]
  have hq := abs_le.1 hQ
  have qb : |q| ≤ 6 / 10 ∧ 49 / 100 ≤ |q| := by
    have q0 : q < 0 := by
      by_contra c; rw [abs_of_nonneg (not_lt.1 c)] at hq; norm_num at hq t2; linarith only [hq.1, h2, not_lt.1 c, t2]
    rw [abs_of_neg q0] at hq ⊢
    norm_num at hq t2
    constructor <;> linarith only [hq.1, hq.2, h1, h2, t2]
  have lG := log_lip (m := 48 / 100) (s := val (cN 1 + Q)) (t := 1) (by norm_num) G0 (by norm_num)
  rw [Real.log_one, sub_zero] at lG
  have lG' : |Real.log (val (cN 1 + Q))| ≤ 11 / 10 := lG.trans (by
    rw [div_le_iff₀ (by norm_num), abs_le]; norm_num; constructor <;> linarith only [eG.1, eG.2, h1, h2])
  have q1 : 48 / 100 ≤ 1 + q := by norm_num at hq t2; linarith only [hq.2, h1, t2, qb.1]
  have lq := log_lip (m := 48 / 100) (s := val (cN 1 + Q)) (t := 1 + q) (by norm_num) G0 q1
  have lq' : |Real.log (val (cN 1 + Q)) - Real.log (1 + q)| ≤ 8 / 2 ^ 52 := lq.trans (by
    rw [div_le_iff₀ (by norm_num), abs_le]; norm_num at hq t2 ⊢; constructor <;> linarith only [eG.1, eG.2, hq.1, hq.2, t2, qb.1])
  have A := abs_le.1 k; have B := abs_le.1 d; have C := abs_le.1 lq'
  norm_num at A B C t3 lG' d t0 ⊢
  rw [abs_le]; constructor <;> linarith only [A.1, A.2, B.1, B.2, C.1, C.2, t3, lG', d, qb.2, t0]

/-- **The logarithm.** -/
theorem logF_near' {g : Bool} {Q P : Binary64} {h : ℝ}
    (h1 : g = true → Fin64 Q ∧ |val Q - (h - 1)| ≤ 3 / 2 ^ 52 * |h - 1| + 1 / 2 ^ 930 ∧ -(51 / 100) ≤ val Q ∧ val Q ≤ 2 ^ 300)
    (h2 : g = false → Nr 5 P h ∧ 1 / 2 ^ 1005 ≤ h ∧ h ≤ 2 ^ 390) :
    Fin64 (logF g Q P) ∧ |val (logF g Q P) - Real.log h| ≤
      281 / 2 ^ 52 * |Real.log h| + (if g then 1150 / 2 ^ 52 * |h - 1| else 6 / 2 ^ 52) + 1 / 2 ^ 920 := by
  cases g with
  | true =>
    obtain ⟨fQ, hQ, q1, q2⟩ := h1 rfl
    have e : logF true Q P = logF true Q Q := by simp only [logF, ite_true]
    rw [e]
    simp only [ite_true]
    rcases le_total (val Q) (-(1 / 2)) with q4 | q4
    · obtain ⟨F, k⟩ := one_low fQ hQ q1 q4
      rw [add_sub_cancel] at k
      refine ⟨F, k.trans ?_⟩
      have := abs_nonneg (Real.log h); linarith only [this]
    rcases le_total (val Q) (1 / 2) with q3 | q3
    · obtain ⟨F, k⟩ := one_near fQ hQ q4 q3
      rw [add_sub_cancel] at k
      refine ⟨F, k.trans ?_⟩
      have := abs_nonneg (Real.log h); linarith only [this]
    · have k := one_big fQ hQ q3 q2
      rwa [add_sub_cancel] at k
  | false =>
    obtain ⟨n, l1, l2⟩ := h2 rfl
    obtain ⟨f0, v0⟩ := cN_spec (n := 0) (by norm_num)
    rw [Nat.cast_zero] at v0
    have p : 0 < h := lt_of_lt_of_le (by positivity) l1
    have nn := abs_le.1 n.2.2
    norm_num at nn
    have lo : 1 / 2 ^ 1010 ≤ val P := by
      have t : (1 : ℝ) / 2 ^ 1010 = 1 / 2 ^ 5 * (1 / 2 ^ 1005) := by norm_num
      rw [t]; linarith only [nn.1, l1, p]
    have P0 : 0 < val P := lt_of_lt_of_le (by positivity) lo
    obtain ⟨F, k⟩ := lgF_near' n.1 f0 lo (by rw [v0, abs_zero]; exact P0.le)
    have e : logF false Q P = lgF P (cN 0) := by simp only [logF, Bool.false_eq_true, ite_false]
    rw [e]
    refine ⟨F, ?_⟩
    rw [v0, zero_div, add_zero, abs_zero, mul_zero, add_zero] at k
    simp only [Bool.false_eq_true, ite_false]
    have lp : |Real.log (val P) - Real.log h| ≤ 51 / 10 / 2 ^ 52 := by
      refine (log_lip (m := (1 - 1 / 2 ^ 49) * h) (by positivity) (by norm_num; linarith only [nn.1, p]) (by norm_num; linarith only [p])).trans ?_
      rw [div_le_iff₀ (by positivity)]
      refine n.2.2.trans ?_
      norm_num; linarith only [p]
    have a := abs_sub_le (val (lgF P (cN 0))) (Real.log (val P)) (Real.log h)
    have b := abs_sub_abs_le_abs_sub (Real.log (val P)) (Real.log h)
    have c := abs_nonneg (Real.log h)
    have t3 : (1 : ℝ) / 2 ^ 1060 ≤ 1 / 2 ^ 80 * (1 / 2 ^ 920) := by norm_num
    have t0 : (0 : ℝ) < 1 / 2 ^ 920 := by positivity
    norm_num at k lp t3 t0 ⊢; linarith only [k, lp, a, b, c, t3, t0]

theorem logF_near {g : Bool} {Q P : Binary64} {h : ℝ}
    (h1 : g = true → Fin64 Q ∧ |val Q - (h - 1)| ≤ 3 / 2 ^ 52 * |h - 1| + 1 / 2 ^ 930 ∧ -(1 / 2) ≤ val Q ∧ val Q ≤ 2 ^ 300)
    (h2 : g = false → Nr 5 P h ∧ 1 / 2 ^ 390 ≤ h ∧ h ≤ 2 ^ 390) :
    Fin64 (logF g Q P) ∧ |val (logF g Q P) - Real.log h| ≤
      281 / 2 ^ 52 * |Real.log h| + (if g then 1150 / 2 ^ 52 * |h - 1| else 6 / 2 ^ 52) + 1 / 2 ^ 920 :=
  logF_near' (fun hg => by obtain ⟨a, b, c, d⟩ := h1 hg; exact ⟨a, b, by linarith only [c], d⟩)
    (fun hg => by obtain ⟨a, b, c⟩ := h2 hg; exact ⟨a, (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans b, c⟩)

end Mathri.Special.BetaincReg.F32
