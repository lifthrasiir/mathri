/-
`tnMT`: the numerator `M = (A - (A + B) p) Z`, `Z` a power of two for which `1 ≤ A Z < 2` (`tnM_spec`). Either it is far from 0 with its sign, or
nearly exact.
-/
module

public import Mathri.Special.BetaincInv.F64.TinyM
public import Mathri.Special.BetaincInv.F64.TinyG
import Mathri.Special.BetaincInv.F64.Pow2
import Mathri.Special.BetaincReg.F64.KerR
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincInv.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Numerics FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.BetaincReg.F64
open Mathri.Special.GammaInc.F64 (bnd)

set_option exponentiation.threshold 2000

/-- What is known of the numerator `m` and of `A₁ = A Z`. -/
def TnOk (A B p Z : ℝ) (m : Pair) : Prop :=
  1 / 8 ≤ val m.1 ∧ 1 / 8 ≤ (A - (A + B) * p) * Z ∨ val m.1 ≤ -(1 / 8) ∧ (A - (A + B) * p) * Z ≤ -(1 / 8) ∨
    ∃ δ : ℝ, Dw 16 m ((A - (A + B) * p) * Z + δ) ∧ |δ| ≤ 1 / 2 ^ 850 ∧
      ((A - (A + B) * p) * Z = 0 ∧ δ = 0 ∨ 1 / 2 ^ 220 ≤ |(A - (A + B) * p) * Z| ∨ A = B * p)

/-- The sign and the size of a pair whose value is far from 0. -/
private theorem far {m : Pair} {X δ : ℝ} (h : Dw 16 m (X + δ)) (hδ : |δ| ≤ 1 / 2 ^ 850) :
    (1 / 4 ≤ X → 1 / 8 ≤ val m.1) ∧ (X ≤ -(1 / 4) → val m.1 ≤ -(1 / 8)) := by
  have e := abs_le.1 h.err
  have s := h.sh
  have d := abs_le.1 (hδ.trans (by norm_num : (1 : ℝ) / 2 ^ 850 ≤ 1 / 100))
  constructor <;> intro hX
  · rw [abs_of_pos (by linarith only [hX, d.1] : 0 < X + δ)] at e
    have k := e.1
    by_contra c
    have c := not_le.1 c
    rcases le_total 0 (val m.1) with c0 | c0
    · rw [abs_of_nonneg c0] at s; linarith only [(abs_le.1 s).2, k, c, hX, d.1]
    · rw [abs_of_nonpos c0] at s; linarith only [(abs_le.1 s).2, k, c0, hX, d.1]
  · rw [abs_of_neg (by linarith only [hX, d.2] : X + δ < 0)] at e
    have k := e.2
    by_contra c
    have c := not_le.1 c
    rcases le_total 0 (val m.1) with c0 | c0
    · rw [abs_of_nonneg c0] at s; linarith only [(abs_le.1 s).1, k, c0, hX, d.2]
    · rw [abs_of_nonpos c0] at s; linarith only [(abs_le.1 s).1, k, c, hX, d.2]

/-- The scaled factor: `B₀ w` in `[1, 2)` with `w` the inverse of the power of two below `B₀ = 2^200 B`. -/
private theorem norm1 (f : Bool) {A : Binary64} (fA : Fin64 A) (A0 : 0 < val A) (A1 : val A ≤ 1 / 2 ^ 100) :
    ∃ e : ℤ, -874 ≤ e ∧ e ≤ 100 ∧ Fin64 (A * (d64 0x4c70000000000000)) ∧ val (A * (d64 0x4c70000000000000)) = val A * 2 ^ (200 : ℤ) ∧
      Fin64 ((d64 0x3ff0000000000000) / (pw2T f (A * (d64 0x4c70000000000000)))) ∧
      val ((d64 0x3ff0000000000000) / (pw2T f (A * (d64 0x4c70000000000000)))) = 2 ^ (-e) ∧
      1 ≤ val A * 2 ^ (200 : ℤ) * 2 ^ (-e) ∧ val A * 2 ^ (200 : ℤ) * 2 ^ (-e) < 2 := by
  obtain ⟨fc, vc⟩ := of_decodes (w := 0x4c70000000000000) (q := 2 ^ 200) (by decide +kernel)
  obtain ⟨f1, v1⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  push_cast at vc v1
  have lo := ge_least fA A0
  have p2 : (0 : ℝ) < 2 ^ (200 : ℤ) := by positivity
  obtain ⟨g, vg⟩ := mul_up fA fc vc (by
    rw [abs_of_pos A0]; exact (mul_le_mul_of_nonneg_right A1 (by positivity)).trans (by norm_num))
  rw [← zpow_natCast] at vg
  have vg : val (A * (d64 0x4c70000000000000)) = val A * 2 ^ (200 : ℤ) := vg
  have l1 : (2 : ℝ) ^ (-874 : ℤ) ≤ val A * 2 ^ (200 : ℤ) := by
    have := mul_le_mul_of_nonneg_right lo p2.le
    rwa [← zpow_add₀ (by norm_num)] at this
  have l2 : val A * 2 ^ (200 : ℤ) ≤ 2 ^ (100 : ℤ) := (mul_le_mul_of_nonneg_right A1 p2.le).trans (by norm_num)
  obtain ⟨e, fe, ve, e1, e2, -, -⟩ := pw2_spec f g (by rw [vg]; exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) l1)
  rw [vg] at e1 e2
  have h1 : -874 < e + 1 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (l1.trans_lt e2)
  have h2 : e ≤ 100 := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (e1.trans l2)
  obtain ⟨fd, vd⟩ := div_p2 (d := 0) f1 fe (by rw [v1, zpow_zero]) ve (by omega) (by omega)
  rw [zero_sub] at vd
  have i : (2 : ℝ) ^ e * 2 ^ (-e) = 1 := by rw [← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero]
  have n0 : (0 : ℝ) < 2 ^ (-e) := by positivity
  refine ⟨e, by omega, h2, g, vg, fd, vd, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right e1 n0.le; rwa [i] at this
  · have := mul_lt_mul_of_pos_right e2 n0
    rwa [zpow_add_one₀ (by norm_num), mul_right_comm ((2 : ℝ) ^ e), i, one_mul] at this

/-- The factors as the program cuts them: `a₂ = min(a₃, 4)`, `p₁ = max(min(p₃, 4), 1/16)`. -/
private theorem cut {a p : Binary64} (fa : Fin64 a) (fp : Fin64 p) :
    (∃ a2 : Binary64, (if (decide (a < (d64 0x4010000000000000))) = true then a else (d64 0x4010000000000000)) = a2 ∧ Fin64 a2 ∧ val a2 = min (val a) 4) ∧
    ∃ p1 : Binary64, (bnd (if (decide (p < (d64 0x4010000000000000))) = true then p else (d64 0x4010000000000000)) fun p2 =>
      if (decide ((d64 0x3fb0000000000000) < p2)) = true then p2 else (d64 0x3fb0000000000000)) = p1 ∧ Fin64 p1 ∧ val p1 = max (min (val p) 4) (1 / 16) := by
  obtain ⟨f4, v4⟩ := of_decodes (w := 0x4010000000000000) (q := 4) (by decide +kernel)
  obtain ⟨f5, v5⟩ := of_decodes (w := 0x3fb0000000000000) (q := 1 / 16) (by decide +kernel)
  push_cast at v4 v5
  have M : ∀ {a : Binary64}, Fin64 a → ∃ a2 : Binary64, (if (decide (a < (d64 0x4010000000000000))) = true then a else (d64 0x4010000000000000)) = a2 ∧
      Fin64 a2 ∧ val a2 = min (val a) 4 := fun {a} fa => by
    refine ⟨_, rfl, ?_⟩
    by_cases c : val a < 4
    · rw [ite_eq_left (decide_eq_true ((lt_iff fa f4).2 (by rw [v4]; exact c)))]; exact ⟨fa, (min_eq_left c.le).symm⟩
    · rw [ite_eq_right (by rw [decide_eq_true_eq, lt_iff fa f4, v4]; exact c)]; exact ⟨f4, by rw [v4, min_eq_right (not_lt.1 c)]⟩
  refine ⟨M fa, ?_⟩
  obtain ⟨p2, e2, g2, v2⟩ := M fp
  refine ⟨_, rfl, ?_⟩
  rw [e2]
  unfold bnd
  beta_reduce
  rw [← v2]
  by_cases c : 1 / 16 < val p2
  · rw [ite_eq_left (decide_eq_true ((lt_iff f5 g2).2 (by rw [v5]; exact c)))]; exact ⟨g2, (max_eq_left c.le).symm⟩
  · rw [ite_eq_right (by rw [decide_eq_true_eq, lt_iff f5 g2, v5]; exact c)]; exact ⟨f5, by rw [v5, max_eq_right (not_lt.1 c)]⟩

/-- The cases: where a factor is cut the sum is far from 0, and so is `M`. -/
private theorem cases3 {A1 b1 a3 q p p3 : ℝ} (A0 : 1 ≤ A1) (A2 : A1 < 2) (b0 : 1 ≤ b1) (b2 : b1 < 2) (a0 : 0 < a3) (q0 : 0 < q) (hp : p ≤ 1 / 2)
    (h : A1 * p = a3 * q) (h3 : p3 = q ∨ q ≤ 1 / 16 ∧ p3 ≤ 1 / 16) :
    1 / 4 ≤ A1 - (b1 + min a3 4) * max (min p3 4) (1 / 16) ∧ 1 / 8 ≤ A1 - b1 * q - A1 * p ∨
      A1 - (b1 + min a3 4) * max (min p3 4) (1 / 16) ≤ -(1 / 4) ∧ A1 - b1 * q - A1 * p ≤ -(1 / 8) ∨
      min a3 4 = a3 ∧ max (min p3 4) (1 / 16) = q ∧ 1 / 16 ≤ q := by
  have Ap : A1 * p ≤ A1 / 2 := by have := mul_le_mul_of_nonneg_left hp (by linarith only [A0] : 0 ≤ A1); linarith only [this]
  have bq := mul_le_mul_of_nonneg_right b2.le q0.le
  have bq' := mul_le_mul_of_nonneg_right b0 q0.le
  have aq := mul_pos a0 q0
  have m4 : min a3 4 ≤ 4 := min_le_right _ _
  have m0 : 0 ≤ min a3 4 := le_min a0.le (by norm_num)
  by_cases c : q ≤ 1 / 16
  · left
    have e : max (min p3 4) (1 / 16) = 1 / 16 := max_eq_right ((min_le_left _ _).trans (by
      rcases h3 with h3 | h3
      · rw [h3]; exact c
      · exact h3.2))
    rw [e]
    constructor <;> linarith only [A0, b2, m4, bq, c, Ap]
  have c := not_le.1 c
  have e3 : p3 = q := h3.resolve_right fun h => absurd h.1 (not_le.2 c)
  rw [e3]
  by_cases d : 4 ≤ q
  · right; left
    rw [min_eq_right d, max_eq_left (by norm_num)]
    constructor <;> linarith only [A2, b0, m0, bq', d, aq, h]
  have d := not_le.1 d
  rw [min_eq_left d.le, max_eq_left c.le]
  by_cases g : a3 ≤ 4
  · exact .inr (.inr ⟨min_eq_left g, rfl, c.le⟩)
  · left
    have g := not_le.1 g
    rw [min_eq_right g.le]
    have := mul_le_mul_of_nonneg_right g.le q0.le
    constructor <;> linarith only [this, h, Ap, bq, A0]

/-- **The numerator** of the program. -/
theorem tnM_spec (f : Bool) {A B p : Binary64} (fA : Fin64 A) (fB : Fin64 B) (fp : Fin64 p) (A0 : 0 < val A) (A1 : val A ≤ 1 / 2 ^ 100) (B0 : 0 < val B)
    (B1 : val B ≤ 1 / 2 ^ 100) (p0 : 0 < val p) (p1 : val p ≤ 1 / 2) :
    ∃ (m : Pair) (a : Binary64) (Z : ℝ), tnMT f A B p = (m.1, m.2, a, d64 0x0, ()) ∧ Fin64 m.1 ∧ Fin64 m.2 ∧ Nm m ∧ Fin64 a ∧ 0 < Z ∧ val a = val A * Z ∧ 1 ≤ val a ∧
      val a < 2 ∧ |val m.1| ≤ 100 ∧ TnOk (val A) (val B) (val p) Z m := by
  obtain ⟨e, e0, e1, g1, v1, g2, v2, n1, n2⟩ := norm1 f fA A0 A1
  obtain ⟨d, d0, d1, h1, w1, h2, w2, o1, o2⟩ := norm1 f fB B0 B1
  have z2 : (0 : ℝ) < 2 ^ (200 : ℤ) := by positivity
  have ex : ∀ i j : ℤ, (2 : ℝ) ^ i * 2 ^ j = 2 ^ (i + j) := fun i j => (zpow_add₀ (by norm_num) i j).symm
  -- `A₁` and `b₁`
  obtain ⟨fa, va⟩ := mul_p2 g1 g2 v2 (grid_shift (onGrid_val g1) (by
    rw [v1, abs_of_pos (by linarith only [n1])]; exact le_trans (by norm_num) n1)) (by rw [v1, abs_of_pos (by linarith only [n1])]; exact n2.le.trans (by norm_num))
  obtain ⟨fb, vb⟩ := mul_p2 h1 h2 w2 (grid_shift (onGrid_val h1) (by
    rw [w1, abs_of_pos (by linarith only [o1])]; exact le_trans (by norm_num) o1)) (by rw [w1, abs_of_pos (by linarith only [o1])]; exact o2.le.trans (by norm_num))
  -- `a₃`
  have a3e : val A * 2 ^ (200 : ℤ) * 2 ^ (-d) = val A * 2 ^ (200 : ℤ) * 2 ^ (-e) * 2 ^ (e - d) := by
    rw [mul_assoc _ ((2 : ℝ) ^ (-e)), ex, show -e + (e - d) = -d by ring]
  have k0 : (0 : ℝ) < 2 ^ (e - d) := by positivity
  have a30 : 0 < val A * 2 ^ (200 : ℤ) * 2 ^ (-d) := by positivity
  obtain ⟨f3, v3⟩ := mul_p2 g1 h2 w2 (grid_shift (onGrid_val g1) (by
    rw [v1, abs_of_pos a30, a3e]
    exact (zpow_le_zpow_right₀ (by norm_num) (by omega : (-1020 : ℤ) ≤ e - d)).trans (le_mul_of_one_le_left k0.le n1))) (by
    rw [v1, abs_of_pos a30, a3e]
    refine (mul_le_mul n2.le (zpow_le_zpow_right₀ (by norm_num) (by omega : e - d ≤ 974)) k0.le (by norm_num)).trans (by norm_num))
  -- `p₃`
  obtain ⟨fq, vq⟩ := div_p2 g2 h2 v2 w2 (by omega) (by omega)
  rw [show -e - -d = d - e by ring] at vq
  have q0 : 0 < val p * 2 ^ (d - e) := by positivity
  have q9 : val p * 2 ^ (d - e) ≤ 2 ^ (1000 : ℕ) := by
    refine (mul_le_mul p1 (zpow_le_zpow_right₀ (by norm_num) (by omega : d - e ≤ 974)) (by positivity) (by norm_num)).trans (by norm_num)
  have P : ∃ p3 : Binary64, p * ((d64 0x3ff0000000000000) / (pw2T f (A * (d64 0x4c70000000000000))) / ((d64 0x3ff0000000000000) / (pw2T f (B * (d64 0x4c70000000000000))))) = p3 ∧
      Fin64 p3 ∧ (val p3 = val p * 2 ^ (d - e) ∨ val p * 2 ^ (d - e) ≤ 1 / 16 ∧ val p3 ≤ 1 / 16) := by
    refine ⟨_, rfl, ?_⟩
    by_cases c : (2 : ℝ) ^ (-1020 : ℤ) ≤ val p * 2 ^ (d - e)
    · obtain ⟨i, vi⟩ := mul_p2 fp fq vq (grid_shift (onGrid_val fp) (by rw [abs_of_pos q0]; exact c)) (by rw [abs_of_pos q0]; exact q9)
      exact ⟨i, .inl vi⟩
    · have c := (not_le.1 c).le.trans (by norm_num : (2 : ℝ) ^ (-1020 : ℤ) ≤ 1 / 32)
      obtain ⟨i, -, r⟩ := op_mul fp fq (by rw [vq, abs_of_pos q0]; exact q9)
      rw [vq, abs_of_pos q0] at r
      have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 100 := by norm_num
      exact ⟨i, .inr ⟨by linarith only [c], by linarith only [(abs_le.1 r).2, c, t]⟩⟩
  obtain ⟨p3, ep, f4, hp3⟩ := P
  obtain ⟨⟨a2, ea, fa2, va2⟩, p', ep', fp', vp'⟩ := cut f3 f4
  have E : tnMT f A B p = ((tnCore f (A * (d64 0x4c70000000000000) * ((d64 0x3ff0000000000000) / (pw2T f (A * (d64 0x4c70000000000000)))))
      (B * (d64 0x4c70000000000000) * ((d64 0x3ff0000000000000) / (pw2T f (B * (d64 0x4c70000000000000))))) a2 p').1,
      (tnCore f (A * (d64 0x4c70000000000000) * ((d64 0x3ff0000000000000) / (pw2T f (A * (d64 0x4c70000000000000)))))
      (B * (d64 0x4c70000000000000) * ((d64 0x3ff0000000000000) / (pw2T f (B * (d64 0x4c70000000000000))))) a2 p').2,
      A * (d64 0x4c70000000000000) * ((d64 0x3ff0000000000000) / (pw2T f (A * (d64 0x4c70000000000000)))), d64 0x0, ()) := by
    rw [← ep', ← ea, ← ep]; rfl
  rw [v1] at va v3
  rw [w1] at vb
  rw [E]
  generalize A * (d64 0x4c70000000000000) * ((d64 0x3ff0000000000000) / (pw2T f (A * (d64 0x4c70000000000000)))) = a1 at *
  generalize B * (d64 0x4c70000000000000) * ((d64 0x3ff0000000000000) / (pw2T f (B * (d64 0x4c70000000000000)))) = b1 at *
  generalize A * (d64 0x4c70000000000000) * ((d64 0x3ff0000000000000) / (pw2T f (B * (d64 0x4c70000000000000)))) = a3 at *
  clear E ep ep' ea g1 g2 h1 h2 v1 v2 w1 w2 fq vq
  rw [← va] at n1 n2 a3e
  rw [← vb] at o1 o2
  rw [← v3] at a3e a30
  have hq : val a1 * val p = val a3 * (val p * 2 ^ (d - e)) := by
    rw [a3e, show val a1 * 2 ^ (e - d) * (val p * 2 ^ (d - e)) = val a1 * val p * (2 ^ (e - d) * 2 ^ (d - e)) by ring, ex,
      show e - d + (d - e) = 0 by ring, zpow_zero, mul_one]
  have hb : val b1 * (val p * 2 ^ (d - e)) = val B * val p * (2 ^ (200 : ℤ) * 2 ^ (-e)) := by
    rw [vb, show val B * 2 ^ (200 : ℤ) * 2 ^ (-d) * (val p * 2 ^ (d - e)) = val B * val p * 2 ^ (200 : ℤ) * (2 ^ (-d) * 2 ^ (d - e)) by ring, ex,
      show -d + (d - e) = -e by ring]; ring
  have ha : val a1 = val A * (2 ^ (200 : ℤ) * 2 ^ (-e)) := by rw [va]; ring
  have Z0 : (0 : ℝ) < 2 ^ (200 : ℤ) * 2 ^ (-e) := by positivity
  generalize (2 : ℝ) ^ (200 : ℤ) * 2 ^ (-e) = Z at *
  generalize hQ : val p * 2 ^ (d - e) = q at *
  have hM : (val A - (val A + val B) * val p) * Z = val a1 - val b1 * q - val a1 * val p := by rw [hb, ha]; ring
  have C := cases3 n1 n2 o1 o2 a30 q0 p1 hq hp3
  rw [← va2, ← vp'] at C
  obtain ⟨δ, D, N, δ0, δ1⟩ := tnCore_spec f fa fb fa2 fp' n1 n2.le o1 o2.le (by rw [va2]; exact le_min a30.le (by norm_num)) (by rw [va2]; exact min_le_right _ _)
    (by rw [vp']; exact le_max_right _ _) (by rw [vp']; exact max_le (min_le_right _ _) (by norm_num))
  have hs : |val (tnCore f a1 b1 a2 p').1| ≤ 100 := by
    have a2n : 0 ≤ val a2 := by rw [va2]; exact le_min a30.le (by norm_num)
    have a24 : val a2 ≤ 4 := by rw [va2]; exact min_le_right _ _
    have p14 : val p' ≤ 4 := by rw [vp']; exact max_le (min_le_right _ _) (by norm_num)
    have p10 : 0 ≤ val p' := by rw [vp']; exact le_trans (by norm_num) (le_max_right _ _)
    have h1 := mul_le_mul (by linarith only [o2, a24] : val b1 + val a2 ≤ 6) p14 p10 (by norm_num)
    have h0 := mul_nonneg (by linarith only [o1, a2n] : 0 ≤ val b1 + val a2) p10
    have d := abs_le.1 (δ0.trans (by norm_num : (1 : ℝ) / 2 ^ 850 ≤ 1))
    have x : |val a1 - (val b1 + val a2) * val p' + δ| ≤ 30 := by rw [abs_le]; constructor <;> linarith only [h1, h0, d.1, d.2, n1, n2]
    have e := D.err
    have sh := D.sh
    have k := abs_sub_abs_le_abs_sub (val (tnCore f a1 b1 a2 p').1) (-val (tnCore f a1 b1 a2 p').2)
    rw [abs_neg, sub_neg_eq_add] at k
    have k2 := abs_sub_abs_le_abs_sub (val (tnCore f a1 b1 a2 p').1 + val (tnCore f a1 b1 a2 p').2) (val a1 - (val b1 + val a2) * val p' + δ)
    linarith only [e, sh, k, k2, x, abs_nonneg (val (tnCore f a1 b1 a2 p').1)]
  refine ⟨_, a1, Z, rfl, D.fh, D.fl, N, fa, Z0, ha, n1, n2, hs, ?_⟩
  obtain ⟨F1, F2⟩ := far D δ0
  unfold TnOk
  rw [hM]
  rcases C with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2, c3⟩
  · exact .inl ⟨F1 c1, c2⟩
  · exact .inr (.inl ⟨F2 c1, c2⟩)
  · right; right
    have eX : val a1 - (val b1 + val a2) * val p' = val a1 - val b1 * q - val a1 * val p := by
      rw [c1, c2, hq]; ring
    rw [eX] at D
    refine ⟨δ, D, δ0, ?_⟩
    have gq : OnGrid q := by rw [← c2]; exact onGrid_val fp'
    rcases grain (onGrid_val fa) (onGrid_val fb) gq (onGrid_val fp) n1 n2.le o1 c3 p0 with ⟨r1, r2⟩ | r | r
    · refine .inl ⟨r1, δ1.resolve_right fun ⟨s1, s2⟩ => ?_⟩
      have q4 : q ≤ 4 := by rw [← c2, vp']; exact max_le (min_le_right _ _) (by norm_num)
      have a3l : 1 / 2 ^ 740 ≤ val a2 := by
        have h := mul_le_mul_of_nonneg_left q4 a30.le
        have h' : val a2 = val a3 := c1
        rw [hq] at r2
        rw [h']
        exact le_trans (by norm_num : (1 : ℝ) / 2 ^ 740 ≤ 1 / 2 ^ 112 / 4) (by linarith only [h, r2])
      obtain ⟨t0, t1, T⟩ := t2s_x fb fa2 (by rw [abs_of_pos (by linarith only [o1])]; exact o2.le.trans (by norm_num))
        (by rw [va2, abs_of_nonneg (le_min a30.le (by norm_num))]; exact (min_le_right _ _).trans (by norm_num))
      have ts := T.sum
      have tr := T.err
      have h0 : 1 / 2 ≤ |val (t2s b1 a2).1| := by
        have h := abs_sub_abs_le_abs_sub (val (t2s b1 a2).1 + val (t2s b1 a2).2) (val (t2s b1 a2).2)
        have p2 : (0 : ℝ) < val a2 := lt_of_lt_of_le (by positivity) a3l
        rw [add_sub_cancel_right, ts, abs_of_pos (by linarith only [o1, p2] : 0 < val b1 + val a2)] at h
        linarith only [h, tr, o1, p2, abs_nonneg (val (t2s b1 a2).1)]
      rcases err_ge (onGrid_val fb) (onGrid_val fa2) (onGrid_val t0) o1 a3l h0 ts with u | u
      · exact s1 u
      · exact absurd (u.trans s2) (not_le.2 (by norm_num))
    · exact .inr (.inl r)
    · refine .inr (.inr ?_)
      rw [ha, hb] at r
      exact mul_right_cancel₀ Z0.ne' r

end Mathri.Special.BetaincInv.F64
