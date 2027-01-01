/-
The step from `I` or `1 - I` itself (`istep_ok`).
-/
module

public import Mathri.Special.BetaincInv.F64.Asm
import Mathri.Special.BetaincInv.F64.LstepF
import Mathri.Special.BetaincInv.F64.IstepN
import Mathri.Special.BetaincInv.F64.IstepR
import Mathri.Special.BetaincInv.F64.IstepS
import Mathri.Special.BetaincInv.F64.DensG
import Mathri.Special.BetaincInv.F64.Dif
import Mathri.Special.BetaincInv.F64.FwdD
import Mathri.Special.BetaincInv.F64.Side
import Mathri.Special.BetaincReg.F64.LowD
import Mathri.Special.GammaIncInv.F64.StepOk
import Mathlib.Tactic

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincInv.F64

open Mathri.F64 Mathri.Special.F64 FloatLib.Numerics FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.BetaincReg Mathri.Special.BetaincReg.F64 Mathri.Special.GammaInc.F64 Mathri.Special.BetaincInv
open Mathri.Special.GammaIncInv.F64 (absD absD_val)

/-- The check, in its parts. -/
private theorem chk_all {c1 c2 c3 c4 c5 c6 c7 c8 c9 : Bool}
    (h : (if (if c1 = true then false else true) = true then (if c2 = true then (if c3 = true then (if c4 = true then (if c5 = true then (if c6 = true then
      (if c7 = true then (if c8 = true then c9 else false) else false) else false) else false) else false) else false) else false) else false) = true) :
    c1 = false ∧ c2 = true ∧ c3 = true ∧ c4 = true ∧ c5 = true ∧ c6 = true ∧ c7 = true ∧ c8 = true ∧ c9 = true := by
  revert h; cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> cases c5 <;> cases c6 <;> cases c7 <;> cases c8 <;> cases c9 <;> decide

private theorem cE : Fin64 (d64 0xc08b800000000000) ∧ val (d64 0xc08b800000000000) = -880 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0xc08b800000000000) (q := -880) (by decide +kernel)
  exact ⟨f, by push_cast at v; exact v⟩

private theorem cd : Fin64 (d64 0x0710000000000000) ∧ val (d64 0x0710000000000000) = 1 / 2 ^ 910 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x0710000000000000) (q := 1 / 2 ^ 910) (by decide +kernel)
  exact ⟨f, by push_cast at v; exact v⟩

/-- **The step.** -/
theorem istep_ok (f : Bool) {a b ph pl qh ql z : Binary64} {P x y : ℝ} (G : Giv a b ph pl qh ql P x y) (fz : Fin64 z) (z0 : 1 / 2 ^ 1000 ≤ val z)
    (br : 1 < val a ∨ decide (d64 0x3ff0000000000000 < z * (a + b)) = true) (hc : (istepT f a b z ph pl qh ql).2.1 = true) :
    StepTo z (istepT f a b z ph pl qh ql).1 y := by
  have fa := G.fa
  have fb := G.fb
  have A0 := G.dom.a0
  have B0 := G.dom.b0
  have am := (le_max_left _ _).trans G.dom.hi
  have bm := (le_max_right _ _).trans G.dom.hi
  have p0 : 0 < val z := lt_of_lt_of_le (by positivity) z0
  obtain ⟨o1, o2⟩ := one_num
  obtain ⟨h1, h2⟩ := half_num
  unfold istepT at hc ⊢
  simp only [bnd] at hc ⊢
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := chk_all hc
  clear hc
  have z1 : val z ≤ 1 / 2 := by
    have := of_decide_eq_false k1
    rw [lt_iff h1 fz, h2] at this; exact not_lt.1 this
  have hz1 : val z < 1 := by linarith only [z1]
  -- the branch
  obtain ⟨fq, eq⟩ := zab_near fa fb fz A0 B0 am bm p0 hz1.le
  have br' : 1 < val a ∨ 1 < val (z * (a + b)) := br.imp id fun h => by
    have := (lt_iff o1 fq).1 (of_decide_eq_true h)
    rwa [o2] at this
  have bg : 1 < val a ∨ 9 / 10 ≤ val z * (val a + val b) := br'.imp id fun h => by
    have := (abs_le.1 eq).2
    have t : (1 : ℝ) / 2 ^ 1075 ≤ 1 / 2 ^ 10 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    linarith only [this, h, t]
  have mx : 9 / 10 ≤ max (val a) (val b) := by
    rcases bg with h | h
    · exact le_trans (by linarith only [h]) (le_max_left _ _)
    · have i := le_max_left (val a) (val b)
      have j := le_max_right (val a) (val b)
      have k := mul_le_mul_of_nonneg_right z1 (by positivity : 0 ≤ val a + val b)
      linarith only [i, j, k, h]
  have lo : 1 / 2 ^ 149 ≤ min (val a) (val b) := by
    refine le_trans ?_ G.dom.mn
    have := pow_le_pow_left₀ (by norm_num) (le_min mx (by norm_num : (9 : ℝ) / 10 ≤ 1)) 2
    rw [le_div_iff₀ (by positivity)]
    exact le_trans (by norm_num) this
  -- the sizes
  obtain ⟨⟨a2, b2⟩, ⟨fn, n1⟩, ⟨fs, s0, s1⟩, m1, hS, en, mM⟩ := scl_ok fa fb fz A0 B0 am bm p0 z1 k5 k6 rfl rfl bg rfl rfl rfl
  -- the difference and the density
  obtain ⟨h, l, k, c, E, hf, W, F⟩ := fwd_dn f fa fb fz G.dom p0 z1 br'
  obtain ⟨D, rh, k', K, K', hd, c1, c2, c3, fD, -, ev, -, eD⟩ := difT_ok f G.pq hf W
  obtain ⟨κ, s, g, X, hx, κb, κ1, Δ, s50, fg, eg, fX, eX⟩ := dens_ok f fa fb fz (lo.trans (min_le_left _ _)) a2 (lo.trans (min_le_right _ _)) b2 z0 z1 hS
  rw [hx] at k2
  rw [hd, hx] at k3 k4 k7 k8 k9 ⊢
  dsimp only at k2 k3 k4 k7 k8 k9 ⊢
  have fe := fin_absD (of_decide_eq_true k7)
  have m0 : 0 ≤ max |val a - (val a + val b) * val z| √((val a + val b) * (val z * (1 - val z))) := (abs_nonneg _).trans (le_max_left _ _)
  obtain ⟨e1, ne, y1, y2⟩ := chk3_ok fe fn fs s0 s1 n1 m0 mM rfl k7 k8 k9
  obtain ⟨ft, et⟩ := t3_ok fe fn e1 n1 ne
  -- the density in the scale of the difference
  obtain ⟨fd, ed⟩ := dnh_ok f c1 c2 c3 κb κ1 s50 fg eg fX eX (by
    have := (lt_iff cE.1 fX).1 (of_decide_eq_true k2); rwa [cE.2] at this) (of_decide_eq_true k3) (fun fd => by
    have := (lt_iff cd.1 fd).1 (of_decide_eq_true k4); rwa [cd.2] at this)
  have d0 := (lt_iff cd.1 fd).1 (of_decide_eq_true k4)
  rw [cd.2] at d0
  rw [← Δ] at ed
  generalize g * scD _ _ = d at *
  obtain ⟨e, he⟩ : ∃ e, e = (if c = true then -(D / d) else D / d) := ⟨_, rfl⟩
  rw [← he] at fe e1 ne y1 y2 ft et ⊢
  have fe0 : Fin64 (D / d) := by
    rw [he] at fe
    cases c
    · exact fe
    · unfold Fin64 at fe ⊢; rwa [ite_eq_left rfl, ExecFloat.Binary.isFinite_neg] at fe
  have d9 : 0 < val d := lt_trans (by positivity) d0
  have K0 : (0 : ℝ) < 2 ^ K' := by positivity
  have q := u_eta (val D / val d)
  rw [← div_val fd fe0] at q
  obtain ⟨g1, g2⟩ := step_all (v := (val h + val l) * 2 ^ K) (R := val D * 2 ^ K') (d := val d * 2 ^ K') (e0 := val (D / d)) (e := val e) c A0 B0 p0 z1 G.rt
    (by cases c; exacts [G.pq.p0, G.pq.q0]) F.e0 F.sl F.tn F.hi F.hj F.vi F.vj ev eD ed (by
      rw [mul_div_mul_right _ _ K0.ne']
      have t : (1 : ℝ) / 2 ^ 1075 ≤ 1 / 2 ^ 1000 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
      linarith only [q, t]) (by rw [he]; cases c; exacts [rfl, val_neg fe0]) e1 rfl m1 y1 y2 en et
  exact step_end f fz ft z0 z1 G.nx (g1.trans (by norm_num)) g2

end Mathri.Special.BetaincInv.F64
