/-
The binary64 `lgamma`'s middle path (`Mathri.Lgamma.lgMid`) on `-17.5 < x < 8.5`, `|x| ≥ 2^-56`,
`x` not `1`, `2` or a pole: within one ulp of `log |Γ(x)|`, with FMA and without (`lgMid_spec`). In the
zero cell of its index, the cell (`zHit_spec`); outside, `|log |Γ(x)|| ≥ 1/64` (`zMiss`,
`lower_real`, `lower_grid`) and the general path (`lgMidG_spec`).
-/
module

public import Mathri.Lgamma.F64.MidFn
public import Mathri.Log2.F64.Spec
import Mathri.Lgamma.F64.MidG
import Mathri.Lgamma.F64.Cert.Low
import Mathri.Tgamma.F64.Red
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Lgamma

open Mathri.IR Mathri.F64 Mathri.Tgamma Mathri.Lgamma.F64.Data FloatLib.Floats
open Mathri.Log2 (L64Words L64Inst)
open Mathri.Erf (dq isFinW erfTab decodes_dq)

set_option exponentiation.threshold 2000

/-- The table's columns `ch` and `ρ`: finite, `|ch| ≤ 32`, `ρ = -1` where no cell is. -/
private theorem zco_ok : (List.range 64).all (fun i =>
    isFinW (erfTab (ZTb.getD 0 []) (BitVec.ofNat 32 i)) &&
    decide (|dq (erfTab (ZTb.getD 0 []) (BitVec.ofNat 32 i))| ≤ 32) &&
    isFinW (erfTab (ZTb.getD 2 []) (BitVec.ofNat 32 i)) && decide (ZI.getD i 30 ≤ 30) &&
    (ZI.getD i 30 != 30 || erfTab (ZTb.getD 2 []) (BitVec.ofNat 32 i) == 0xbff0000000000000)) =
      true := by
  decide +kernel

private theorem zco {i : ℕ} (hi : i < 64) :
    Fin64 (zCo 0 (BitVec.ofNat 32 i)) ∧ |val (zCo 0 (BitVec.ofNat 32 i))| ≤ 32 ∧
      Fin64 (zCo 2 (BitVec.ofNat 32 i)) ∧ ZI.getD i 30 ≤ 30 ∧
      (ZI.getD i 30 = 30 → val (zCo 2 (BitVec.ofNat 32 i)) = -1) := by
  have h := List.all_eq_true.1 zco_ok i (List.mem_range.2 hi)
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
  obtain ⟨f0, v0⟩ := of_decodes (decodes_dq h0)
  obtain ⟨f2, -⟩ := of_decodes (decodes_dq h2)
  refine ⟨f0, by unfold zCo; rw [v0]; exact_mod_cast h1, f2, h3, fun h30 => ?_⟩
  rcases h4 with h4 | h4
  · exact absurd h30 h4
  · unfold zCo; rw [h4]
    have := of_decodes (w := 0xbff0000000000000) (q := -1) (by decide +kernel)
    rw [this.2]; norm_num

private theorem ltd {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b) :
    decide (a < b) = true ↔ val a < val b := by
  rw [decide_eq_true_iff]; exact lt_iff ha hb

private theorem ite_t {α : Type} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]

private theorem ite_f {α : Type} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) :
    (if c then a else b) = b := by simp [h]

/-- **The middle path.** -/
theorem lgMid_spec (nf : Bool) {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {x : Binary64} (fx : Fin64 x)
    (hx0 : 1 / 2 ^ 56 ≤ |val x|) (h1 : -35 / 2 < val x) (h2 : val x < 17 / 2)
    (hpole : ∀ j : ℤ, j ≤ 0 → val x ≠ j) (h12 : val x ≠ 1 ∧ val x ≠ 2) :
    Fin64 (lgMid nf L x) ∧ |val (lgMid nf L x) - lgam (val x)| ≤ ulp (lgam (val x)) := by
  have hxb : |val x| ≤ 2 ^ 51 := by rw [abs_le]; constructor <;> linarith only [h1, h2]
  have hx64 : |val x| ≤ 64 := by rw [abs_le]; constructor <;> linarith only [h1, h2]
  obtain ⟨n, hn, fs, vs, fr, vr⟩ := tg_rint fx hxb
  change Fin64 (tgR x) at fr
  change val (tgR x) = n at vr
  have hn' := abs_le.1 hn
  have hn1 : -17 ≤ n := by
    have : (-18 : ℝ) < n := by linarith only [h1, hn'.2]
    have : (-18 : ℤ) < n := by exact_mod_cast this
    omega
  have hn2 : n ≤ 8 := by
    have : (n : ℝ) < 9 := by linarith only [h2, hn'.1]
    have : n < 9 := by exact_mod_cast this
    omega
  have hidx : lgMidI x = BitVec.ofNat 32 (zIdx (val x) n) := by
    unfold lgMidI zIdx
    rw [lgZIdx_eq fs vs hn1 hn2]
    by_cases hlt : val x < n
    · rw [(ltd fx fr).2 (by rw [vr]; exact hlt), ite_t hlt]; rfl
    · have : decide (x < tgR x) = false := by
        rw [decide_eq_false_iff_not]; intro h; exact hlt (by rw [← vr]; exact (lt_iff fx fr).1 h)
      rw [this, ite_f hlt]; rfl
  have hi64 : zIdx (val x) n < 64 := by unfold zIdx; split_ifs <;> omega
  obtain ⟨f0, b0, f2, hZ, e2⟩ := zco hi64
  have fd : Fin64 (x - zCo 0 (BitVec.ofNat 32 (zIdx (val x) n))) := sub_fin fx f0 (by
    have := abs_sub (val x) (val (zCo 0 (BitVec.ofNat 32 (zIdx (val x) n))))
    have : (96 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
    linarith)
  obtain ⟨fa, va⟩ := absX_spec fd
  unfold lgMid
  rw [hidx]
  by_cases ht : val (zCo 2 (BitVec.ofNat 32 (zIdx (val x) n))) <
      |val (x - zCo 0 (BitVec.ofNat 32 (zIdx (val x) n)))|
  · rw [ite_t ((ltd f2 fa).2 (by rw [va]; exact ht))]
    have hmiss := zMiss fx hx64 hn hn1 hn2 (not_le.2 ht)
    have hz : (zT : ℝ) = 1 / 64 := by unfold zT; norm_num
    have hlow : 1 / 64 ≤ |lgam (val x)| := by
      rw [← hz]
      rcases lt_or_ge (-16) (val x) with h16 | h16
      · exact lower_real F64.Cert.Low.ok h16 (by linarith only [h2])
          (fun m h => hpole (-m) (by omega) (by push_cast; exact h)) hmiss
      · have h16' : val x < -16 := lt_of_le_of_ne h16 (by
          intro h; exact hpole (-16) (by norm_num) (by rw [h]; norm_num))
        obtain ⟨N, hN⟩ := exists_int_of_le (onGrid_val fx) 4 (by
          rw [abs_of_neg (by linarith only [h16'])]; norm_num; linarith only [h16'])
        exact lower_grid (N := N) (by rw [hN]; norm_num) h1 h16'
          (by intro h; exact hpole (-17) (by norm_num) (by rw [h]; norm_num))
    exact lgMidG_spec nf hL fx hx0 h1 h2 hpole hlow
  · rw [ite_f (fun h => ht (by rw [← va]; exact (ltd f2 fa).1 h))]
    have hj : ZI.getD (zIdx (val x) n) 30 < 30 := by
      rcases lt_or_eq_of_le hZ with h | h
      · exact h
      · exfalso; apply ht; rw [e2 h]
        exact lt_of_lt_of_le (by norm_num) (abs_nonneg _)
    exact zHit_spec nf hi64 hj fx hx64 (not_lt.1 ht) h12

end Mathri.Lgamma
