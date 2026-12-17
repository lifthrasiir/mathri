/-
Ziv's rounding test of the binary64 `expm1` (`Mathri.Expm1.emZiv`): as `Mathri.Sinh.ziv_e`, with
`|h|` up to `2^60` (the exp path keeps `2^-ie - T` unscaled, up to `2^55`): when the two roundings
`RN(h + RN(l - w))` and `RN(h + RN(l + w))` agree, they are `RN(y)` (`emZiv_spec`).
-/
module

public import Mathri.Expm1.F64.Fn
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.Exp2.F64.CR.Fast

@[expose] public section

namespace Mathri.Expm1

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

theorem le_2_1023'' {v : ℝ} (h : |v| ≤ 2 ^ 62) : |v| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (le_of_eq_of_le (by norm_num : (2 : ℝ) ^ 62 = 2 ^ (62 : ℤ))
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))

set_option maxHeartbeats 1000000 in
/-- **Ziv's rounding test**: `RN(h + RN(l - e))` and `RN(h + RN(l + e))` bracket `RN(y)`. -/
theorem zivE {h l e : Binary64} {y δ : ℝ} (fh : Fin64 h) (fl : Fin64 l) (fe : Fin64 e)
    (hy : |val h + val l - y| ≤ δ) (he0 : 0 ≤ val e) (he1 : val e ≤ 1) (hl : |val l| ≤ 2 ^ 50)
    (hH : |val h| ≤ 2 ^ 60) (hm : δ + (|val l| + val e) / 2 ^ 53 + 1 / 2 ^ 200 ≤ val e)
    (heq : val (h + (l - e)) = val (h + (l + e))) :
    Fin64 (h + (l - e)) ∧ val (h + (l - e)) = Model.roundAt fmt y := by
  have hu := u_val
  have hη := η_le
  set H := val h with hHd
  set L := val l with hLd
  set ev := val e with hev
  obtain ⟨hyb1, hyb2⟩ := abs_le.1 hy
  have f1 : Fin64 (l - e) := sub_fin fl fe (le_2_1023'' (by
    have := abs_sub L ev; rw [abs_of_nonneg he0] at this; linarith only [this, hl, he1]))
  have f2 : Fin64 (l + e) := add_fin fl fe (le_2_1023'' (by
    have := abs_add_le L ev; rw [abs_of_nonneg he0] at this; linarith only [this, hl, he1]))
  have e1 : |val (l - e) - (L - ev)| ≤ u * |L - ev| + η := by
    rw [sub_val f1]; exact roundAt_err _
  have e2 : |val (l + e) - (L + ev)| ≤ u * |L + ev| + η := by
    rw [add_val f2]; exact roundAt_err _
  rw [hu] at e1 e2
  have a1 := abs_sub L ev
  have a2 := abs_add_le L ev
  rw [abs_of_nonneg he0] at a1 a2
  have b1 : |val (l - e)| ≤ 2 ^ 52 := by
    have := abs_sub_abs_le_abs_sub (val (l - e)) (L - ev)
    linarith only [this, e1, a1, hl, he1, hη]
  have b2 : |val (l + e)| ≤ 2 ^ 52 := by
    have := abs_sub_abs_le_abs_sub (val (l + e)) (L + ev)
    linarith only [this, e2, a2, hl, he1, hη]
  have g1 : Fin64 (h + (l - e)) := add_fin fh f1 (le_2_1023'' (by
    have := abs_add_le H (val (l - e)); linarith only [this, b1, hH]))
  have g2 : Fin64 (h + (l + e)) := add_fin fh f2 (le_2_1023'' (by
    have := abs_add_le H (val (l + e)); linarith only [this, b2, hH]))
  refine ⟨g1, ?_⟩
  obtain ⟨h1b1, h1b2⟩ := abs_le.1 e1
  obtain ⟨h2b1, h2b2⟩ := abs_le.1 e2
  have c1 : H + val (l - e) ≤ y := by
    linarith only [h1b2, a1, hyb2, hm, hη, he0, abs_nonneg (L - ev)]
  have c2 : y ≤ H + val (l + e) := by
    linarith only [h2b1, a2, hyb1, hm, hη, he0, abs_nonneg (L + ev)]
  have m1 := Model.roundAt_mono fmt c1
  have m2 := Model.roundAt_mono fmt c2
  rw [← add_val g1] at m1
  rw [← add_val g2, ← heq] at m2
  exact le_antisymm m1 m2

/-- **The test in the program**: the accurate path, or `fin` of `RN(y)`. -/
theorem emZiv_spec {fin : Binary64 → Binary64} {acc : BitVec 64 → Binary64} {u : BitVec 64}
    {h l e : Binary64} {y δ : ℝ} (fh : Fin64 h) (fl : Fin64 l) (fe : Fin64 e)
    (hy : |val h + val l - y| ≤ δ) (he0 : 0 ≤ val e) (he1 : val e ≤ 1) (hl : |val l| ≤ 2 ^ 50)
    (hH : |val h| ≤ 2 ^ 60) (hm : δ + (|val l| + val e) / 2 ^ 53 + 1 / 2 ^ 200 ≤ val e) :
    emZiv fin acc u h l e = acc u ∨
      ∃ lb : Binary64, Fin64 lb ∧ val lb = Model.roundAt fmt y ∧ emZiv fin acc u h l e = fin lb := by
  unfold emZiv
  simp only
  split_ifs with hb
  · exact Or.inl rfl
  · have heq := Mathri.Exp2.eq_of_xor hb
    obtain ⟨g, v⟩ := zivE fh fl fe hy he0 he1 hl hH hm (by rw [heq])
    exact Or.inr ⟨_, g, v, rfl⟩

end Mathri.Expm1
