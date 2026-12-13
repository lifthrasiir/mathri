/-
The last steps of the binary64 `atan`, `asin` and `acos`: `C ∓ (H + L)` for
`C = ch + cl` (`π/2` or `π`) and the core's `(H, L)`, rounded once at the end:

    s = ch ∓ H,  e = (ch - s) ∓ H,  z = s + (e + (cl ∓ L))

`ch - s` is exact (both are multiples of `2^-53` within `1` of each other) and `e` is the
rounding error of `s`, so `s + e = ch ∓ H`; the two roundings of `cl ∓ L` and `e + …` cost
`2^-58` in all. `a64Sum_spec`: `H + L`, rounded once.
-/
module

public import Mathri.Atan.F64.RedEFT
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `ch - s` is exact for `ch ≥ 1/2`, `s ≥ 1/2` within `7/8` of each other. -/
theorem comb_sub_ex {ch s : Binary64} (fch : Fin64 ch) (fs : Fin64 s) (hch : 1 / 2 ≤ val ch)
    (hs : 1 / 2 ≤ val s) (hd : |val ch - val s| ≤ 7 / 8) :
    Fin64 (ch - s) ∧ val (ch - s) = val ch - val s := by
  have m1 := NoFma.isMul_half (onGrid_val fch) (by rw [abs_of_pos (by linarith only [hch])]; exact hch)
  have m2 := NoFma.isMul_half (onGrid_val fs) (by rw [abs_of_pos (by linarith only [hs])]; exact hs)
  exact sub_ex fch fs (NoFma.onGrid_isMul (by norm_num) (m1.sub m2) hd (by norm_num))
    (by linarith only [hd])

/-- The tail `s + ((e + c))` once `e = ch ∓ H - s` exactly: `c = RN(cl ∓ L)`, `f = RN(e + c)`. -/
private theorem comb_tail {S E C F X Y : ℝ} (hE : |E| ≤ 1 / 2 ^ 49)
    (hX : |X| ≤ 1 / 2 ^ 52 + 1 / 2 ^ 6)
    (hC : |C - X| ≤ |X| / 2 ^ 53 + 1 / 2 ^ 200) (hF : |F - (E + C)| ≤ |E + C| / 2 ^ 53 + 1 / 2 ^ 200)
    (hY : Y = S + E) :
    |S + F - (Y + X)| ≤ 3 / 2 ^ 59 ∧ |E + C| ≤ 1 / 2 ^ 5 := by
  have c := abs_le.1 hC
  have x := abs_le.1 hX
  have e := abs_le.1 hE
  have bEC : |E + C| ≤ 1 / 2 ^ 6 + 1 / 2 ^ 48 :=
    abs_le.2 ⟨by linarith only [c, x, e, hX], by linarith only [c, x, e, hX]⟩
  have f := abs_le.1 hF
  refine ⟨abs_le.2 ⟨?_, ?_⟩, by linarith only [bEC]⟩
  · linarith only [f, c, hX, bEC, hY]
  · linarith only [f, c, hX, bEC, hY]

set_option maxRecDepth 4000 in
theorem a64CombSub_spec {ch cl : Binary64} {k : Binary64 × Binary64} (fch : Fin64 ch)
    (fcl : Fin64 cl) (fH : Fin64 k.1) (fL : Fin64 k.2) (hch0 : 3 / 2 ≤ val ch) (hch1 : val ch ≤ 4)
    (hcl : |val cl| ≤ 1 / 2 ^ 52) (hH0 : 0 ≤ val k.1) (hH1 : val k.1 ≤ 4 / 5)
    (hL : |val k.2| ≤ 1 / 2 ^ 6) :
    Fin64 (a64CombSub ch cl k) ∧ ∃ v : ℝ, val (a64CombSub ch cl k) = Model.roundAt fmt v ∧
      |v - (val ch + val cl - (val k.1 + val k.2))| ≤ 3 / 2 ^ 59 := by
  rcases k with ⟨H, L⟩
  dsimp only at fH fL hH0 hH1 hL ⊢
  unfold a64CombSub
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
  have hE : |val (ch - (ch - H) - H)| ≤ 1 / 2 ^ 49 := by
    rw [v2]; refine abs_le.2 ⟨?_, ?_⟩ <;> linarith only [hS', hH0, hH1, hch1]
  have hX : |val cl - val L| ≤ 1 / 2 ^ 52 + 1 / 2 ^ 6 :=
    abs_le.2 ⟨by linarith only [abs_le.1 hcl, abs_le.1 hL], by linarith only [abs_le.1 hcl, abs_le.1 hL]⟩
  obtain ⟨fc, vc⟩ := sub_ok fcl fL (by linarith only [hX])
  have hC := rn_err (val cl - val L)
  rw [← vc] at hC
  have hC' := abs_le.1 hC
  have bEC : |val (ch - (ch - H) - H) + val (cl - L)| ≤ 1 :=
    abs_le.2 ⟨by linarith only [hC', hX, abs_le.1 hX, abs_le.1 hE],
      by linarith only [hC', hX, abs_le.1 hX, abs_le.1 hE]⟩
  obtain ⟨ff, vf⟩ := add_ok f2 fc (by linarith only [bEC])
  have hF := rn_err (val (ch - (ch - H) - H) + val (cl - L))
  rw [← vf] at hF
  obtain ⟨herr, hEC⟩ := comb_tail hE hX hC hF (show val ch - val H = val (ch - H) + _ by rw [v2]; ring)
  have hF' := abs_le.1 hF
  have hEC' := abs_le.1 hEC
  obtain ⟨fz, vz⟩ := add_ok fs ff (by
    refine abs_le.2 ⟨?_, ?_⟩ <;> linarith only [hS', hF', hEC, hEC', hH0, hH1, hch1, hch0])
  refine ⟨fz, _, vz, ?_⟩
  convert herr using 2; ring

set_option maxRecDepth 4000 in
theorem a64CombAdd_spec {ch cl : Binary64} {k : Binary64 × Binary64} (fch : Fin64 ch)
    (fcl : Fin64 cl) (fH : Fin64 k.1) (fL : Fin64 k.2) (hch0 : 3 / 2 ≤ val ch) (hch1 : val ch ≤ 4)
    (hcl : |val cl| ≤ 1 / 2 ^ 52) (hH0 : 0 ≤ val k.1) (hH1 : val k.1 ≤ 4 / 5)
    (hL : |val k.2| ≤ 1 / 2 ^ 6) :
    Fin64 (a64CombAdd ch cl k) ∧ ∃ v : ℝ, val (a64CombAdd ch cl k) = Model.roundAt fmt v ∧
      |v - (val ch + val cl + (val k.1 + val k.2))| ≤ 3 / 2 ^ 59 := by
  rcases k with ⟨H, L⟩
  dsimp only at fH fL hH0 hH1 hL ⊢
  unfold a64CombAdd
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
  have hE : |val (ch - (ch + H) + H)| ≤ 1 / 2 ^ 49 := by
    rw [v2]; refine abs_le.2 ⟨?_, ?_⟩ <;> linarith only [hS', hH0, hH1, hch1]
  have hX : |val cl + val L| ≤ 1 / 2 ^ 52 + 1 / 2 ^ 6 :=
    abs_le.2 ⟨by linarith only [abs_le.1 hcl, abs_le.1 hL], by linarith only [abs_le.1 hcl, abs_le.1 hL]⟩
  obtain ⟨fc, vc⟩ := add_ok fcl fL (by linarith only [hX])
  have hC := rn_err (val cl + val L)
  rw [← vc] at hC
  have hC' := abs_le.1 hC
  have bEC : |val (ch - (ch + H) + H) + val (cl + L)| ≤ 1 :=
    abs_le.2 ⟨by linarith only [hC', hX, abs_le.1 hX, abs_le.1 hE],
      by linarith only [hC', hX, abs_le.1 hX, abs_le.1 hE]⟩
  obtain ⟨ff, vf⟩ := add_ok f2 fc (by linarith only [bEC])
  have hF := rn_err (val (ch - (ch + H) + H) + val (cl + L))
  rw [← vf] at hF
  obtain ⟨herr, hEC⟩ := comb_tail hE hX hC hF (show val ch + val H = val (ch + H) + _ by rw [v2]; ring)
  have hF' := abs_le.1 hF
  have hEC' := abs_le.1 hEC
  obtain ⟨fz, vz⟩ := add_ok fs ff (by
    refine abs_le.2 ⟨?_, ?_⟩ <;> linarith only [hS', hF', hEC, hEC', hH0, hH1, hch1, hch0])
  refine ⟨fz, _, vz, ?_⟩
  convert herr using 2; ring

/-- `H + L`, rounded once. -/
theorem a64Sum_spec {k : Binary64 × Binary64} (fH : Fin64 k.1) (fL : Fin64 k.2)
    (h : |val k.1 + val k.2| ≤ 2) :
    Fin64 (a64Sum k) ∧ val (a64Sum k) = Model.roundAt fmt (val k.1 + val k.2) :=
  add_ok fH fL (h.trans (by norm_num))

end Mathri.Atan
