/-
The combinations of the binary64 `atan`, `asin`, `acos` fast path: `C ∓ (H + L)` for
`C = ch + cl` (`π/2` or `π`) and the core's `(H, L)`, kept as a double-double `(s, l)`:

    s = ch ∓ H,  e = (ch - s) ∓ H,  l = e + (cl ∓ L)

`ch - s` is exact and `e` is the rounding error of `s` (as in `Mathri.Atan.a64CombSub_spec`), so
`s + e = ch ∓ H`; the two roundings of `cl ∓ L` and `e + …` cost `|L|/2^52 + 2^-100`
(`a64Comb2Sub_spec`, `a64Comb2Add_spec`).
-/
module

public import Mathri.Atan.F64.CR.Fast
import Mathri.Atan.F64.Comb
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The tail `l = RN(e + RN(X))` once `e = ch ∓ H - s` exactly. -/
private theorem comb2_tail {E C F X L : ℝ} (hE : |E| ≤ 1 / 2 ^ 50) (hL : |L| ≤ 1 / 2 ^ 13)
    (hX : |X| ≤ 1 / 2 ^ 52 + |L|)
    (hC : |C - X| ≤ |X| / 2 ^ 53 + 1 / 2 ^ 200) (hF : |F - (E + C)| ≤ |E + C| / 2 ^ 53 + 1 / 2 ^ 200) :
    |F - (E + X)| ≤ |L| / 2 ^ 52 + 1 / 2 ^ 100 ∧ |F| ≤ |L| + 1 / 2 ^ 48 := by
  have c := abs_le.1 hC
  have x := abs_le.1 hX
  have e := abs_le.1 hE
  have l0 := abs_nonneg L
  have bEC : |E + C| ≤ 1 / 2 ^ 50 + (1 / 2 ^ 52 + |L|) * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 200 :=
    abs_le.2 ⟨by linarith only [c, x, e, hX, l0], by linarith only [c, x, e, hX, l0]⟩
  have f := abs_le.1 hF
  refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩
  · linarith only [f, c, hX, bEC, hL, l0]
  · linarith only [f, c, hX, bEC, hL, l0]
  · linarith only [f, c, x, e, hX, bEC, hL, l0]
  · linarith only [f, c, x, e, hX, bEC, hL, l0]

set_option maxRecDepth 4000 in
/-- **`(Ch + Cl) - (H + L)` as `(s, l)`**. -/
theorem a64Comb2Sub_spec {ch cl : Binary64} {k : Binary64 × Binary64} (fch : Fin64 ch)
    (fcl : Fin64 cl) (fH : Fin64 k.1) (fL : Fin64 k.2) (hch0 : 3 / 2 ≤ val ch) (hch1 : val ch ≤ 4)
    (hcl : |val cl| ≤ 1 / 2 ^ 52) (hH0 : 0 ≤ val k.1) (hH1 : val k.1 ≤ 4 / 5)
    (hL : |val k.2| ≤ 1 / 2 ^ 13) :
    Fin64 (a64Comb2Sub ch cl k).1 ∧ Fin64 (a64Comb2Sub ch cl k).2 ∧
      |val (a64Comb2Sub ch cl k).2| ≤ |val k.2| + 1 / 2 ^ 48 ∧
      |val (a64Comb2Sub ch cl k).1 + val (a64Comb2Sub ch cl k).2 -
        (val ch + val cl - (val k.1 + val k.2))| ≤ |val k.2| / 2 ^ 52 + 1 / 2 ^ 100 := by
  rcases k with ⟨H, L⟩
  dsimp only at fH fL hH0 hH1 hL ⊢
  unfold a64Comb2Sub
  dsimp only
  have hd : 0 < val ch - val H := by linarith only [hch0, hH1]
  obtain ⟨fs, vs⟩ := sub_ok fch fH (by rw [abs_of_pos hd]; linarith only [hch1, hH0])
  have hS := rn_err (val ch - val H)
  rw [← vs, abs_of_pos hd] at hS
  have hS' := abs_le.1 hS
  obtain ⟨f1, v1⟩ := comb_sub_ex fch fs (by linarith only [hch0])
    (by linarith only [hS', hch0, hH1, hch1])
    (abs_le.2 ⟨by linarith only [hS', hH0, hH1, hch1], by linarith only [hS', hH0, hH1, hch1]⟩)
  have hg : OnGrid (val (ch - (ch - H)) - val H) := by
    rw [v1, vs]
    have := add_err_onGrid (onGrid_val fch) (onGrid_neg (onGrid_val fH))
    rw [← sub_eq_add_neg] at this
    convert this using 1; ring
  obtain ⟨f2, v2⟩ := sub_ex f1 fH hg (by
    rw [v1]; refine abs_le.2 ⟨?_, ?_⟩ <;> linarith only [hS', hH0, hH1, hch1])
  rw [v1] at v2
  have hE : |val (ch - (ch - H) - H)| ≤ 1 / 2 ^ 50 := by
    rw [v2]; refine abs_le.2 ⟨?_, ?_⟩ <;> linarith only [hS', hH0, hH1, hch1]
  have hX : |val cl - val L| ≤ 1 / 2 ^ 52 + |val L| :=
    abs_le.2 ⟨by linarith only [abs_le.1 hcl, neg_abs_le (val L), le_abs_self (val L)],
      by linarith only [abs_le.1 hcl, neg_abs_le (val L), le_abs_self (val L)]⟩
  obtain ⟨fc, vc⟩ := sub_ok fcl fL (by linarith only [hX, hL])
  have hC := rn_err (val cl - val L)
  rw [← vc] at hC
  have hC' := abs_le.1 hC
  have bEC : |val (ch - (ch - H) - H) + val (cl - L)| ≤ 1 :=
    abs_le.2 ⟨by linarith only [hC', hX, abs_le.1 hX, abs_le.1 hE, hL],
      by linarith only [hC', hX, abs_le.1 hX, abs_le.1 hE, hL]⟩
  obtain ⟨ff, vf⟩ := add_ok f2 fc (by linarith only [bEC])
  have hF := rn_err (val (ch - (ch - H) - H) + val (cl - L))
  rw [← vf] at hF
  obtain ⟨herr, hl⟩ := comb2_tail hE hL hX hC hF
  refine ⟨fs, ff, hl, ?_⟩
  have e : val (ch - H) + val (ch - (ch - H) - H + (cl - L)) - (val ch + val cl - (val H + val L)) =
      val (ch - (ch - H) - H + (cl - L)) - (val (ch - (ch - H) - H) + (val cl - val L)) := by
    rw [v2]; ring
  rw [e]; exact herr

set_option maxRecDepth 4000 in
/-- **`(Ch + Cl) + (H + L)` as `(s, l)`**. -/
theorem a64Comb2Add_spec {ch cl : Binary64} {k : Binary64 × Binary64} (fch : Fin64 ch)
    (fcl : Fin64 cl) (fH : Fin64 k.1) (fL : Fin64 k.2) (hch0 : 3 / 2 ≤ val ch) (hch1 : val ch ≤ 4)
    (hcl : |val cl| ≤ 1 / 2 ^ 52) (hH0 : 0 ≤ val k.1) (hH1 : val k.1 ≤ 4 / 5)
    (hL : |val k.2| ≤ 1 / 2 ^ 13) :
    Fin64 (a64Comb2Add ch cl k).1 ∧ Fin64 (a64Comb2Add ch cl k).2 ∧
      |val (a64Comb2Add ch cl k).2| ≤ |val k.2| + 1 / 2 ^ 48 ∧
      |val (a64Comb2Add ch cl k).1 + val (a64Comb2Add ch cl k).2 -
        (val ch + val cl + (val k.1 + val k.2))| ≤ |val k.2| / 2 ^ 52 + 1 / 2 ^ 100 := by
  rcases k with ⟨H, L⟩
  dsimp only at fH fL hH0 hH1 hL ⊢
  unfold a64Comb2Add
  dsimp only
  have hd : 0 < val ch + val H := by linarith only [hch0, hH0]
  obtain ⟨fs, vs⟩ := add_ok fch fH (by rw [abs_of_pos hd]; linarith only [hch1, hH1])
  have hS := rn_err (val ch + val H)
  rw [← vs, abs_of_pos hd] at hS
  have hS' := abs_le.1 hS
  obtain ⟨f1, v1⟩ := comb_sub_ex fch fs (by linarith only [hch0])
    (by linarith only [hS', hch0, hH0, hch1, hH1])
    (abs_le.2 ⟨by linarith only [hS', hH0, hH1, hch1], by linarith only [hS', hH0, hH1, hch1]⟩)
  have hg : OnGrid (val (ch - (ch + H)) + val H) := by
    rw [v1, vs]
    have := add_err_onGrid (onGrid_val fch) (onGrid_val fH)
    convert this using 1; ring
  obtain ⟨f2, v2⟩ := add_ex f1 fH hg (by
    rw [v1]; refine abs_le.2 ⟨?_, ?_⟩ <;> linarith only [hS', hH0, hH1, hch1])
  rw [v1] at v2
  have hE : |val (ch - (ch + H) + H)| ≤ 1 / 2 ^ 50 := by
    rw [v2]; refine abs_le.2 ⟨?_, ?_⟩ <;> linarith only [hS', hH0, hH1, hch1]
  have hX : |val cl + val L| ≤ 1 / 2 ^ 52 + |val L| :=
    abs_le.2 ⟨by linarith only [abs_le.1 hcl, neg_abs_le (val L), le_abs_self (val L)],
      by linarith only [abs_le.1 hcl, neg_abs_le (val L), le_abs_self (val L)]⟩
  obtain ⟨fc, vc⟩ := add_ok fcl fL (by linarith only [hX, hL])
  have hC := rn_err (val cl + val L)
  rw [← vc] at hC
  have hC' := abs_le.1 hC
  have bEC : |val (ch - (ch + H) + H) + val (cl + L)| ≤ 1 :=
    abs_le.2 ⟨by linarith only [hC', hX, abs_le.1 hX, abs_le.1 hE, hL],
      by linarith only [hC', hX, abs_le.1 hX, abs_le.1 hE, hL]⟩
  obtain ⟨ff, vf⟩ := add_ok f2 fc (by linarith only [bEC])
  have hF := rn_err (val (ch - (ch + H) + H) + val (cl + L))
  rw [← vf] at hF
  obtain ⟨herr, hl⟩ := comb2_tail hE hL hX hC hF
  refine ⟨fs, ff, hl, ?_⟩
  have e : val (ch + H) + val (ch - (ch + H) + H + (cl + L)) - (val ch + val cl + (val H + val L)) =
      val (ch - (ch + H) + H + (cl + L)) - (val (ch - (ch + H) + H) + (val cl + val L)) := by
    rw [v2]; ring
  rw [e]; exact herr

end Mathri.Atan
