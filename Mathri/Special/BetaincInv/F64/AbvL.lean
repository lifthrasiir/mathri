/-
The comparison by the logarithms (`abvL_ok`), and with `AbvI` the comparison of every point (`ab_ok`).
-/
module

public import Mathri.Special.BetaincInv.F64.AbvI
public import Mathri.Special.BetaincInv.F64.ResF
import Mathri.Special.BetaincInv.LogR
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincInv.F64

set_option exponentiation.threshold 2000

open Mathri.F64 Mathri.Special.F64 FloatLib.Numerics FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.BetaincReg Mathri.Special.BetaincReg.F64 Mathri.Special.GammaInc.F64 Mathri.Special.BetaincInv

/-- From the sign of the residual to the logarithms. -/
private theorem sgn {R t e δ : ℝ} (h : |R - t| ≤ e + 1 / 2 ^ 48 * |t|) (hδ : e * (1 + 1 / 2 ^ 47) ≤ δ) : (0 ≤ R → -δ ≤ t) ∧ (R ≤ 0 → t ≤ δ) := by
  have h' := abs_le.1 h
  rcases abs_cases t with ⟨c, d⟩ | ⟨c, d⟩ <;> rw [c] at h' <;> exact ⟨fun r => by linarith only [h'.1, h'.2, r, d, hδ], fun r => by linarith only [h'.1, h'.2, r, d, hδ]⟩

/-- **The comparison by the logarithms.** -/
theorem abvL_ok (f : Bool) {a b ph pl qh ql z : Binary64} {P x y : ℝ} (G : Giv a b ph pl qh ql P x y) (fz : Fin64 z) (z0 : 0 < val z) (z1 : val z ≤ 1 / 2)
    (a1 : val a ≤ 1) (hr : val z * (val a + val b) ≤ 1 + 1 / 2 ^ 30) :
    Fin64 (abvLT f a b z ph pl qh ql) ∧ (0 ≤ val (abvLT f a b z ph pl qh ql) → val z * (1 - κ) ≤ y) ∧ (val (abvLT f a b z ph pl qh ql) ≤ 0 → y ≤ val z * (1 + κ)) := by
  have A0 := G.dom.a0
  have B0 := G.dom.b0
  have P0 : 0 < P := lt_of_lt_of_le (by positivity) G.pq.p0
  have hz1 : val z < 1 := by linarith only [z1]
  unfold abvLT
  generalize hp : preT f a b ph pl qh ql = p
  obtain ⟨R0, R1, l0, l1, _⟩ := p
  obtain ⟨u, E, g1, -, -, td, g3, E0, hE, -⟩ := res_ok f G fz z0 z1 a1 hr hp
  show Fin64 (lresT f a b z R0 R1 l0 l1).1 ∧ (0 ≤ val (lresT f a b z R0 R1 l0 l1).1 → _) ∧ (val (lresT f a b z R0 R1 l0 l1).1 ≤ 0 → _)
  refine ⟨g1, ?_⟩
  generalize val (lresT f a b z R0 R1 l0 l1).1 = R at g3 ⊢
  have sg := sgn (δ := E * (1 + 1 / 2 ^ 47)) g3 le_rfl
  have qp : 0 < qr (val a) (val b) (val z) := div_pos (mul_pos A0 (betainc_pos A0 B0 z0 hz1.le)) (dn_pos A0 B0 z0 hz1)
  have q1 := (qr_bd A0 B0 z0 (by linarith only [z1]) (by linarith only [hr, z1])).1
  have δ0 : 0 ≤ E * (1 + 1 / 2 ^ 47) := by positivity
  have δ1 : E * (1 + 1 / 2 ^ 47) ≤ 1 / 2 ^ 13 := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul q1 (show 1 / 2 ≤ 1 - val z by linarith only [z1]) (by norm_num) qp.le) E0
    linarith only [this, hE]
  have hk : qr (val a) (val b) (val z) * (1 - val z) * (E * (1 + 1 / 2 ^ 47)) * (1 + 1 / 2 ^ 10) ≤ 698 / 100 / 2 ^ 53 := by linarith only [hE]
  have bz : val b * val z ≤ 1 + 1 / 2 ^ 20 := by linarith only [hr, mul_pos A0 z0]
  have x0 := G.rt.1
  have nx := abs_le.1 G.nx.1
  constructor
  · intro r
    have t := mul_le_mul_of_nonneg_left (sg.1 r) A0.le
    rw [td] at t
    have := log_ge A0 B0 z0 hz1 G.rt (z1.trans (by norm_num)) a1 δ0 δ1 (by norm_num) hk P0 (by linarith only [t])
    unfold κ; linarith only [this, nx.1, z0, x0, show (0 : ℝ) < 1 by norm_num]
  · intro r
    have t := mul_le_mul_of_nonneg_left (sg.2 r) A0.le
    rw [td] at t
    have := log_le A0 B0 z0 hz1 G.rt (z1.trans (by norm_num)) a1 δ0 δ1 (by norm_num) hk bz P0 (by linarith only [t])
    unfold κ; linarith only [this, nx.2, z0, x0]

/-- **The comparison** of every point. -/
theorem ab_ok (f : Bool) {a b ph pl qh ql : Binary64} {P x y : ℝ} (G : Giv a b ph pl qh ql P x y) : AbvOk f a b ph pl qh ql y := by
  intro z fz z0 z1
  have A0 := G.dom.a0
  have B0 := G.dom.b0
  obtain ⟨o1, o2⟩ : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = 1 := by
    obtain ⟨f, v⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel); exact ⟨f, by push_cast at v; exact v⟩
  have big : (2 : ℝ) ^ 300 * 8 ≤ 2 ^ 1000 := by norm_num
  have a9 := (le_max_left _ _).trans G.dom.hi
  have b9 := (le_max_right _ _).trans G.dom.hi
  have p3 : (0 : ℝ) < 2 ^ 300 := by positivity
  have ab0 : 0 < val a + val b := by linarith only [A0, B0]
  obtain ⟨f1, -, e1⟩ := op_add G.fa G.fb (by rw [abs_of_pos ab0]; linarith only [a9, b9, big, p3])
  rw [abs_of_pos ab0] at e1
  have e1' := abs_le.1 e1
  have η : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 ∧ (1 : ℝ) ≤ 2 ^ 300 := by constructor <;> norm_num
  have zs := mul_le_mul_of_nonneg_left e1'.1 z0.le
  have zb := mul_le_mul_of_nonneg_left e1'.2 z0.le
  have zab : val z * (val a + val b) ≤ 2 ^ 300 := by
    have := mul_le_mul z1 (show val a + val b ≤ 2 ^ 300 * 2 by linarith only [a9, b9]) ab0.le (by norm_num); linarith only [this]
  have zz := mul_pos z0 ab0
  obtain ⟨f2, -, e2⟩ := op_mul fz f1 (abs_le.2 ⟨by linarith only [zs, zz, η, z1, z0, big, p3], by linarith only [zb, zab, η, z1, z0, big, p3]⟩)
  have go : ∀ {c : Bool}, (1 < val a ∨ 1 < val (z * (a + b)) → c = false) → (val a ≤ 1 → val (z * (a + b)) ≤ 1 → c = true) →
      ∀ {r : Binary64}, r = (if c = true then abvLT f a b z ph pl qh ql else abvIT f a b z ph pl qh ql) →
      Fin64 r ∧ (0 ≤ val r → val z * (1 - κ) ≤ y) ∧ (val r ≤ 0 → y ≤ val z * (1 + κ)) := fun {c} h1 h2 {r} hr => by
    rcases lt_or_ge 1 (val a) with k | k
    · rw [h1 (.inl k)] at hr; simp only [Bool.false_eq_true, ite_false] at hr; rw [hr]; exact abvI_ok f G fz z0 z1 (.inl k)
    · rcases lt_or_ge 1 (val (z * (a + b))) with l | l
      · rw [h1 (.inr l)] at hr; simp only [Bool.false_eq_true, ite_false] at hr; rw [hr]; exact abvI_ok f G fz z0 z1 (.inr l)
      · rw [h2 k l] at hr; simp only [ite_true] at hr; rw [hr]
        refine abvL_ok f G fz z0 z1 k ?_
        have e2' := (abs_le.1 e2).1
        have : val z * val (a + b) ≤ 1 + 1 / 2 ^ 40 := by
          rcases abs_cases (val z * val (a + b)) with ⟨h, k'⟩ | ⟨h, k'⟩
          · rw [h] at e2'; linarith only [e2', l, η]
          · linarith only [k', show (0 : ℝ) < 1 / 2 ^ 40 by positivity]
        linarith only [this, zs, zz, η, z1, z0]
  refine go (c := (if (if (decide ((d64 0x3ff0000000000000) < a)) = true then false else true) = true then (if (decide ((d64 0x3ff0000000000000) < z * (a + b))) = true
    then false else true) else false)) ?_ ?_ rfl
  · intro h
    rcases h with h | h
    · rw [decide_eq_true (by rw [lt_iff o1 G.fa, o2]; exact h)]; rfl
    · rw [decide_eq_true (p := d64 0x3ff0000000000000 < z * (a + b)) (by rw [lt_iff o1 f2, o2]; exact h)]; cases decide (d64 0x3ff0000000000000 < a) <;> rfl
  · intro h1 h2
    rw [decide_eq_false (by rw [lt_iff o1 G.fa, o2]; exact not_lt.2 h1), decide_eq_false (by rw [lt_iff o1 f2, o2]; exact not_lt.2 h2)]; rfl

end Mathri.Special.BetaincInv.F64
