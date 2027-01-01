/-
The comparison by the difference (`abvI_ok`): its sign is that of `P - I_z(a, b)`, but for an error that is a relative error `κ` of `z`.
-/
module

public import Mathri.Special.BetaincInv.F64.Asm
import Mathri.Special.BetaincInv.F64.Dif
import Mathri.Special.BetaincInv.F64.FwdD
import Mathri.Special.BetaincInv.CmpR
import Mathri.F64.Word
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincInv.F64

set_option exponentiation.threshold 2000

open Mathri.F64 Mathri.Special.F64 FloatLib.Numerics FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.BetaincReg Mathri.Special.BetaincReg.F64 Mathri.Special.BetaincInv

/-- What the sign of the computed difference says of the exact one. -/
private theorem sign_of {D q p F V E : ℝ} (q0 : 0 < q) (V0 : 0 ≤ V) (h1 : |F - V| ≤ E)
    (h : |D * q - (p - F)| ≤ 5 / 2 / 2 ^ 53 * |p - F| + 1 / 2 ^ 98 * (p + |F|) + 1 / 2 ^ 1900) :
    (0 ≤ D → V - (E * (1 + 1 / 2 ^ 96) + 1 / 2 ^ 96 * V + 1 / 2 ^ 1890) ≤ p) ∧ (D ≤ 0 → p ≤ V + (E * (1 + 1 / 2 ^ 96) + 1 / 2 ^ 96 * V + 1 / 2 ^ 1890)) := by
  have h1' := abs_le.1 h1
  have h' := abs_le.1 h
  have E0 := (abs_nonneg _).trans h1
  have t : (1 : ℝ) / 2 ^ 1900 * 1024 = 1 / 2 ^ 1890 := by norm_num
  have t0 : (0 : ℝ) < 1 / 2 ^ 1900 := by positivity
  have aF : |F| ≤ V + E := abs_le.2 ⟨by linarith only [h1'.1, V0], by linarith only [h1'.2]⟩
  refine ⟨fun d => ?_, fun d => ?_⟩
  · have m := mul_nonneg d q0.le
    rcases le_or_gt F p with c | c
    · linarith only [c, h1'.1, E0, V0, t0, t]
    · rw [abs_of_neg (by linarith only [c] : p - F < 0)] at h'
      have : p ≤ |F| := c.le.trans (le_abs_self F)
      linarith only [h'.2, m, this, aF, h1'.1, t0, t, E0, V0]
  · have m := mul_nonneg (neg_nonneg.2 d) q0.le
    rcases le_or_gt p F with c | c
    · linarith only [c, h1'.2, E0, V0, t0, t]
    · rw [abs_of_pos (by linarith only [c] : 0 < p - F)] at h'
      linarith only [h'.1, m, le_abs_self F, aF, h1'.2, t0, t, E0, V0]

/-- **The root against `z`** from the value of `P` against `I` with the error of the kernels. -/
private theorem root_of {a b z V E I P x y : ℝ} (a0 : 0 < a) (b0 : 0 < b) (a1 : a ≤ 2 ^ 300) (b1 : b ≤ 2 ^ 300) (z0 : 0 < z) (z1 : z ≤ 1 / 2)
    (hI : I = betainc a b z) (r : Root a b P x) (n : Nx (1 / 2 ^ 60) x y) (V0 : 0 ≤ V) (H : FwD a b z V E I) {E' : ℝ}
    (hE : E' = E * (1 + 1 / 2 ^ 96) + 1 / 2 ^ 96 * V + 1 / 2 ^ 1890) (big : 1 / 2 ^ 1100 ≤ dn a b z) :
    (I - E' ≤ P → z * (1 - κ) ≤ y) ∧ (P ≤ I + E' → y ≤ z * (1 + κ)) := by
  have hz1 : z < 1 := by linarith only [z1]
  have w0 : 0 < 1 - z := by linarith only [z1]
  have w1 : 1 - z ≤ 1 := by linarith only [z0]
  have E0 := H.e0
  have E1 : 0 ≤ E' := by rw [hE]; positivity
  have s1 := H.sl
  have s2 := H.tn
  have sI := slope_I a0 b0 z0 hz1
  have sJ := slope_J a0 b0 z0 hz1
  rw [← hI] at sI sJ
  have I0 : 0 ≤ I := by rw [hI]; exact betainc_nonneg a0 b0 z0.le hz1.le
  have I1 : I ≤ 1 := by rw [hI]; exact betainc_le_one a0 b0 z0.le hz1.le
  have t1 : (1 : ℝ) / 2 ^ 1479 ≤ 1 / 2 ^ 70 * (1 / 2 ^ 1400) := by norm_num
  have t2 : (1 : ℝ) / 2 ^ 1890 ≤ 1 / 2 ^ 70 * (1 / 2 ^ 1400) := by norm_num
  have t3 : (1 : ℝ) / 2 ^ 1400 ≤ 1 / 2 ^ 70 * (1 / 2 ^ 1100) := by norm_num
  have t4 : (1 : ℝ) / 2 ^ 1100 = 2 ^ 300 * (1 / 2 ^ 1400) := by norm_num
  have t0 : (0 : ℝ) < 1 / 2 ^ 1400 := by positivity
  have p300 : (0 : ℝ) < 2 ^ 300 := by positivity
  have low : ∀ {c u : ℝ}, 0 ≤ u → c ≤ 2 ^ 300 → dn a b z ≤ c * u → 1 / 2 ^ 1400 ≤ u := fun {c u} u0 hc h => by
    have := (big.trans h).trans (mul_le_mul_of_nonneg_right hc u0)
    rw [t4] at this
    exact le_of_mul_le_mul_left this p300
  have lI := low I0 a1 sI
  have lJ := low (by linarith only [I1]) b1 sJ
  have k : E' * (1 - z) * (1 + 1 / 2 ^ 11) ≤ 698 / 100 / 2 ^ 53 * dn a b z := by
    have e : E' * (1 - z) = E * (1 - z) * (1 + 1 / 2 ^ 96) + 1 / 2 ^ 96 * (V * (1 - z)) + 1 / 2 ^ 1890 * (1 - z) := by rw [hE]; ring
    have m := mul_le_mul_of_nonneg_left w1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 1890)
    rw [e]
    linarith only [s1, s2, m, t1, t2, t3, t0, big]
  have hi : E' ≤ 1 / 2 ^ 12 * I := by rw [hE]; linarith only [H.hi, H.vi, t1, t2, lI, I0, t0]
  have hj : E' ≤ 1 / 2 ^ 12 * (1 - I) := by rw [hE]; linarith only [H.hj, H.vj, t1, t2, lJ, I1, t0]
  have nx := abs_le.1 n.1
  have x0 := r.1
  have kk : (698 / 100 / 2 ^ 53 : ℝ) ≤ 1 / 2 ^ 40 := by norm_num
  rw [hI] at hi hj ⊢
  unfold κ
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have g := root_ge a0 b0 z0 hz1 r E1 hi (by linarith only [z1]) kk k h
    have g2 := mul_le_mul_of_nonneg_right g (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2 ^ 60)
    linarith only [g2, nx.1, z0]
  · have g := root_le a0 b0 z0 hz1 r E1 hj (by linarith only [z1]) kk k h
    linarith only [g, nx.2, z0]

theorem abvIT_eq (f : Bool) (a b z ph pl qh ql : Binary64) {D rh : Binary64} {k : BitVec 64} {c : Bool} (h : difT f a b z ph pl qh ql = (D, rh, k, c, ())) :
    abvIT f a b z ph pl qh ql = if c = true then -D else D := by
  unfold abvIT
  dsimp only [Mathri.Special.GammaInc.F64.bnd]
  rw [h]

/-- **The comparison by the difference.** -/
theorem abvI_ok (f : Bool) {a b ph pl qh ql z : Binary64} {P x y : ℝ} (G : Giv a b ph pl qh ql P x y) (fz : Fin64 z) (z0 : 0 < val z) (z1 : val z ≤ 1 / 2)
    (br : 1 < val a ∨ 1 < val (z * (a + b))) :
    Fin64 (abvIT f a b z ph pl qh ql) ∧ (0 ≤ val (abvIT f a b z ph pl qh ql) → val z * (1 - κ) ≤ y) ∧ (val (abvIT f a b z ph pl qh ql) ≤ 0 → y ≤ val z * (1 + κ)) := by
  obtain ⟨h, l, k, c, E, e, W, H⟩ := fwd_dn f G.fa G.fb fz G.dom z0 z1 br
  obtain ⟨D, rh, k', K, K', e2, -, -, -, fD, -, h1, -, h3⟩ := difT_ok f G.pq e W
  have a0 := G.dom.a0
  have b0 := G.dom.b0
  have hz1 : val z < 1 := by linarith only [z1]
  have a1 := (le_max_left _ _).trans G.dom.hi
  have b1 := (le_max_right _ _).trans G.dom.hi
  rw [abvIT_eq f a b z ph pl qh ql e2]
  obtain ⟨I, hI⟩ : ∃ I, I = betainc (val a) (val b) (val z) := ⟨_, rfl⟩
  rw [← hI] at h1 H
  have I0 : 0 ≤ I := by rw [hI]; exact betainc_nonneg a0 b0 z0.le hz1.le
  have I1 : I ≤ 1 := by rw [hI]; exact betainc_le_one a0 b0 z0.le hz1.le
  have V0 : 0 ≤ sdV c I := by unfold sdV; split_ifs <;> linarith only [I0, I1]
  have pc : 1 / 2 ^ 1075 ≤ sdV c P := by unfold sdV; split_ifs; exacts [G.pq.q0, G.pq.p0]
  have q0 : (0 : ℝ) < 2 ^ K' := zpow_pos (by norm_num) _
  obtain ⟨s1, s2⟩ := sign_of q0 V0 h1 h3
  have fR : Fin64 (if c = true then -D else D) := by split_ifs; exacts [neg_fin fD, fD]
  refine ⟨fR, ?_⟩
  obtain ⟨E', hE⟩ : ∃ E', E' = E * (1 + 1 / 2 ^ 96) + 1 / 2 ^ 96 * sdV c I + 1 / 2 ^ 1890 := ⟨_, rfl⟩
  rw [← hE] at s1 s2
  rcases le_or_gt (1 / 2 ^ 1100) (dn (val a) (val b) (val z)) with big | sm
  · obtain ⟨g1, g2⟩ := root_of a0 b0 a1 b1 z0 z1 hI G.rt G.nx V0 H hE big
    cases c with
    | false =>
      simp only [sdV, Bool.false_eq_true, ite_false] at s1 s2 ⊢
      exact ⟨fun d => g1 (s1 d), fun d => g2 (s2 d)⟩
    | true =>
      simp only [sdV, ite_true, val_neg fD] at s1 s2 ⊢
      exact ⟨fun d => g1 (by linarith only [s2 (by linarith only [d])]), fun d => g2 (by linarith only [s1 (by linarith only [d])])⟩
  · -- a value far below that of `P`
    have w2 : 1 / 2 ≤ 1 - val z := by linarith only [z1]
    have t1 : (1 : ℝ) / 2 ^ 1100 * 2 ^ 20 ≤ 1 / 2 ^ 1080 := by norm_num
    have t2 : (1 : ℝ) / 2 ^ 1479 ≤ 1 / 2 ^ 1100 := by norm_num
    have t3 : (1 : ℝ) / 2 ^ 1890 ≤ 1 / 2 ^ 1100 := by norm_num
    have t4 : (1 : ℝ) / 2 ^ 1080 * 32 = 1 / 2 ^ 1075 := by norm_num
    have t0 : (0 : ℝ) < 1 / 2 ^ 1100 := by positivity
    have V2 : sdV c I ≤ 34 * (1 / 2 ^ 1100) := by
      have := mul_le_mul_of_nonneg_left w2 V0
      linarith only [this, H.tn, sm, t2]
    have E2 : E ≤ 34 * (1 / 2 ^ 1100) := by
      have := mul_le_mul_of_nonneg_left w2 H.e0
      linarith only [this, H.sl, sm, t2]
    have no : ¬ val D ≤ 0 := fun d => by
      have := s2 d
      rw [hE] at this
      linarith only [this, pc, V2, E2, t0, t1, t3, t4]
    have gt : sdV c I < sdV c P := by linarith only [V2, pc, t0, t1, t4]
    have nx := abs_le.1 G.nx.1
    have x0 := G.rt.1
    have L := G.rt.lt a0 b0 z0 hz1
    rw [← hI] at L
    unfold κ
    cases c with
    | false =>
      simp only [sdV, Bool.false_eq_true, ite_false] at gt ⊢
      have := L.2.2 gt
      exact ⟨fun _ => by linarith only [this, nx.1, z0, x0], fun d => absurd d no⟩
    | true =>
      simp only [sdV, ite_true, val_neg fD] at gt ⊢
      have := L.1.2 (by linarith only [gt])
      exact ⟨fun d => absurd (by linarith only [d]) no, fun _ => by linarith only [this, nx.2, z0, x0]⟩

end Mathri.Special.BetaincInv.F64
