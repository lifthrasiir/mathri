/-
The binary64 `atan` kernel and the double-double `π/2 - (H + L)` as `ap64Mul_spec` takes them:

* `ap64_ker`: on `qh + ql` within `2^-62` relative of `r`, the kernel's `(H, L)` is within
  `18·2^-60·arctan r` of `arctan r`, with `|L| ≤ arctan r/16`;
* `ap64Comb_spec`: `(u, f) = ap64Comb ch cl (H, L)` is within `3·2^-59` of `Ch + Cl - (H + L)`
  (the steps of `Mathri.Atan.a64CombSub_spec` without the last rounding).
-/
module

public import Mathri.Atanpi.F64.Fn
public import Mathri.Atan.F64.SpecKer
import Mathri.Atan.F64.Comb
import Mathri.Atan.F64.SpecReal
import Mathri.F64.Exact
import Mathri.F64.Split

@[expose] public section

namespace Mathri.Atanpi

open Mathri.Atan Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange _root_.Real

/-- **The kernel**, as `ap64Mul_spec` takes it. -/
theorem ap64_ker {W : A64Words} (hK : A64KerOK W) {qh ql : Binary64} (fqh : Fin64 qh)
    (fql : Fin64 ql) (h0 : 1 / 2 ^ 56 ≤ val qh) (h1 : val qh ≤ 1) (hl : |val ql| ≤ val qh / 2 ^ 50)
    {r : ℝ} (hr : 0 < r) (hQr : |val qh + val ql - r| ≤ r / 2 ^ 62) :
    Fin64 (a64Ker W qh ql).1 ∧ Fin64 (a64Ker W qh ql).2 ∧ 0 ≤ val (a64Ker W qh ql).1 ∧
      val (a64Ker W qh ql).1 ≤ 4 / 5 ∧ |val (a64Ker W qh ql).2| ≤ arctan r / 16 ∧
      |val (a64Ker W qh ql).1 + val (a64Ker W qh ql).2 - arctan r| ≤ 18 / 2 ^ 60 * arctan r ∧
      r / 3 ≤ arctan r ∧ arctan r ≤ 4 / 5 := by
  obtain ⟨fH, fL, hH0, hH1, hL, hE⟩ := hK qh ql fqh fql h0 h1 hl
  set Q := val qh + val ql with hQ
  have hl' := abs_le.1 hl
  have hQr' := abs_le.1 hQr
  have hQ0 : 0 ≤ Q := by linarith only [hl'.1, h0]
  have hQ1 : Q ≤ 1 + 1 / 2 ^ 50 := by linarith only [hl'.2, h1]
  have hr1 : r ≤ 1 + 1 / 2 ^ 49 := by linarith only [hQr'.1, hQ1, hr]
  have hr2 : r ^ 2 ≤ 2 := by
    have := pow_le_pow_left₀ hr.le hr1 2; linarith only [this]
  have hT : r / 3 ≤ arctan r := by
    refine le_trans ?_ (Mathri.Real.div_one_add_sq_le_arctan hr.le)
    exact div_le_div_of_nonneg_left hr.le (by positivity) (by linarith only [hr2])
  have hT0 : 0 ≤ arctan r := arctan_nonneg.2 hr.le
  have hlip := sp64_atan_lip hQ0 hr.le
  have hlip' := abs_le.1 hlip
  have hE' := abs_le.1 hE
  have hTQ : arctan Q ≤ arctan r + r / 2 ^ 62 := by linarith only [hlip'.2, hQr]
  refine ⟨fH, fL, hH0, hH1, ?_, ?_, hT, ?_⟩
  · have hq : val qh ≤ r * (1 + 1 / 2 ^ 48) := by linarith only [hQr'.2, hl'.1, h1, hr]
    have : val qh / 2 ^ 6 ≤ arctan r / 16 := by linarith only [hq, hT, hr]
    linarith only [hL, this]
  · rw [abs_le]; constructor <;> linarith only [hE'.1, hE'.2, hlip'.1, hlip'.2, hQr, hT, hTQ, hT0]
  · have := sp64_atan_le_four_fifths hr1; linarith only [this]

/-- The tail `u + ((e + c))` once `e = ch - H - u` exactly (as `Mathri.Atan.Comb`'s). -/
private theorem comb_tail' {S E C F X Y : ℝ} (hE : |E| ≤ 1 / 2 ^ 49)
    (hX : |X| ≤ 1 / 2 ^ 52 + 1 / 2 ^ 6)
    (hC : |C - X| ≤ |X| / 2 ^ 53 + 1 / 2 ^ 200) (hF : |F - (E + C)| ≤ |E + C| / 2 ^ 53 + 1 / 2 ^ 200)
    (hY : Y = S + E) :
    |S + F - (Y + X)| ≤ 3 / 2 ^ 59 ∧ |E + C| ≤ 1 / 2 ^ 6 + 1 / 2 ^ 48 := by
  have c := abs_le.1 hC
  have x := abs_le.1 hX
  have e := abs_le.1 hE
  have bEC : |E + C| ≤ 1 / 2 ^ 6 + 1 / 2 ^ 48 :=
    abs_le.2 ⟨by linarith only [c, x, e, hX], by linarith only [c, x, e, hX]⟩
  have f := abs_le.1 hF
  refine ⟨abs_le.2 ⟨?_, ?_⟩, bEC⟩
  · linarith only [f, c, hX, bEC, hY]
  · linarith only [f, c, hX, bEC, hY]

set_option maxRecDepth 4000 in
/-- **`Ch + Cl - (H + L)` as a double-double.** -/
theorem ap64Comb_spec {ch cl : Nat} {k : Binary64 × Binary64} (fch : Fin64 (d64 ch))
    (fcl : Fin64 (d64 cl)) (fH : Fin64 k.1) (fL : Fin64 k.2) (hch0 : 3 / 2 ≤ val (d64 ch))
    (hch1 : val (d64 ch) ≤ 4) (hcl : |val (d64 cl)| ≤ 1 / 2 ^ 52) (hH0 : 0 ≤ val k.1)
    (hH1 : val k.1 ≤ 4 / 5) (hL : |val k.2| ≤ 1 / 2 ^ 6) :
    Fin64 (ap64Comb ch cl k).1 ∧ Fin64 (ap64Comb ch cl k).2 ∧
      |val (ap64Comb ch cl k).1 + val (ap64Comb ch cl k).2 -
        (val (d64 ch) + val (d64 cl) - (val k.1 + val k.2))| ≤ 3 / 2 ^ 59 ∧
      1 / 2 ≤ val (ap64Comb ch cl k).1 ∧ val (ap64Comb ch cl k).1 ≤ 4 + 1 / 2 ^ 40 ∧
      |val (ap64Comb ch cl k).2| ≤ 1 / 2 ^ 6 + 1 / 2 ^ 47 := by
  rcases k with ⟨H, L⟩
  dsimp only at fH fL hH0 hH1 hL ⊢
  unfold ap64Comb
  dsimp only
  set c := d64 ch
  have hd : 0 < val c - val H := by linarith only [hch0, hH1]
  obtain ⟨fs, vs⟩ := sub_ok fch fH (by rw [abs_of_pos hd]; linarith only [hch1, hH0])
  have hS := rn_err (val c - val H)
  rw [← vs, abs_of_pos hd] at hS
  have hS' := abs_le.1 hS
  obtain ⟨f1, v1⟩ := comb_sub_ex fch fs (by linarith only [hch0])
    (by linarith only [hS', hch0, hH1, hch1])
    (abs_le.2 ⟨by linarith only [hS', hH0, hH1, hch1], by linarith only [hS', hH0, hH1, hch1]⟩)
  have hg : OnGrid (val (c - (c - H)) - val H) := by
    rw [v1, vs]
    have := add_err_onGrid (onGrid_val fch) (onGrid_neg (onGrid_val fH))
    rw [← sub_eq_add_neg] at this
    convert this using 1; ring
  obtain ⟨f2, v2⟩ := sub_ex f1 fH hg (by
    rw [v1]; refine abs_le.2 ⟨?_, ?_⟩ <;> linarith only [hS', hH0, hH1, hch1])
  rw [v1] at v2
  have hE : |val (c - (c - H) - H)| ≤ 1 / 2 ^ 49 := by
    rw [v2]; refine abs_le.2 ⟨?_, ?_⟩ <;> linarith only [hS', hH0, hH1, hch1]
  have hX : |val (d64 cl) - val L| ≤ 1 / 2 ^ 52 + 1 / 2 ^ 6 :=
    abs_le.2 ⟨by linarith only [abs_le.1 hcl, abs_le.1 hL], by linarith only [abs_le.1 hcl, abs_le.1 hL]⟩
  obtain ⟨fc, vc⟩ := sub_ok fcl fL (by linarith only [hX])
  have hC := rn_err (val (d64 cl) - val L)
  rw [← vc] at hC
  have hC' := abs_le.1 hC
  have bEC : |val (c - (c - H) - H) + val (d64 cl - L)| ≤ 1 :=
    abs_le.2 ⟨by linarith only [hC', hX, abs_le.1 hX, abs_le.1 hE],
      by linarith only [hC', hX, abs_le.1 hX, abs_le.1 hE]⟩
  obtain ⟨ff, vf⟩ := add_ok f2 fc (by linarith only [bEC])
  have hF := rn_err (val (c - (c - H) - H) + val (d64 cl - L))
  rw [← vf] at hF
  obtain ⟨herr, hEC⟩ := comb_tail' hE hX hC hF (show val c - val H = val (c - H) + _ by rw [v2]; ring)
  have hF' := abs_le.1 hF
  refine ⟨fs, ff, ?_, ?_, ?_, ?_⟩
  · convert herr using 2; ring
  · linarith only [hS', hch0, hH1]
  · linarith only [hS', hch1, hH0]
  · rw [abs_le]; constructor <;> linarith only [hF'.1, hF'.2, hEC, abs_le.1 hEC]

end Mathri.Atanpi
