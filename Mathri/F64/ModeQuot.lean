/-
A quotient with a faithful last rounding in the directed modes, from one FMA (docs/rerf.md): where `q = RM(V)` and
`r` is near `V - q` and no larger, `RM(q + 2·r)` is within an ulp of every `v` near `V`
(`Mathri.F64.fixQ_faithful`), as `Mathri.F64.fixR_faithful` for the residual rounded first.
-/
module

public import Mathri.F64.ModeFix
public import Mathri.F64.ModeDD
import Mathri.F64.TinyStep
import Mathri.F64.Exact
import Mathri.F64.Err

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Floats.Formats.Flocq
open FloatLib.Numerics
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- Down, and toward zero on the nonnegative reals: no larger than the real. -/
private theorem le_self {m : Mode} (hm : m = .down ∨ m = .towardZero) {z : ℝ} (hz : 0 ≤ z) :
    Model.roundAt fmt z m ≤ z := by
  rcases hm with rfl | rfl
  · exact (round_floor_point (β := binaryRadix) (fexp := Model.fexpOf fmt) z).2.1
  · exact ((round_trunc_point (β := binaryRadix) (fexp := Model.fexpOf fmt) z).1 hz).2.1

private theorem self_le (z : ℝ) : z ≤ Model.roundAt fmt z .up :=
  (round_ceil_point (β := binaryRadix) (fexp := Model.fexpOf fmt) z).2.1

/-- Half the distance of two near grid points is on the grid. -/
private theorem half_grid {G q : ℝ} (hG : OnGrid G) (hq : OnGrid q) (q0 : (2 : ℝ) ^ (-900 : ℤ) ≤ q)
    (h : |G - q| ≤ q / 4) : OnGrid ((G - q) / 2) := by
  have p := two_zpow_pos (-900)
  obtain ⟨h1, h2⟩ := abs_le.1 h
  by_cases e : G = q
  · rw [e, sub_self, zero_div]; exact onGrid_zero
  have g1 : OnGrid (G - q) := by
    have := sterbenz hG hq (by linarith only [h2, q0, p]) (by linarith only [h1, q0, p])
    rw [← this]; exact onGrid_roundAt _
  have d := grid_dist hq hG (by linarith only [q0, p]) e
  rw [abs_of_pos (by linarith only [q0, p] : 0 < q)] at d
  refine onGrid_half g1 (le_trans ?_ d)
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ q0
  rw [show (2 : ℝ) ^ 53 = 2 ^ (53 : ℤ) by norm_cast, ← zpow_add₀ (by norm_num)]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- `RM(q + 2·r)` is the same with `r` rounded first. -/
private theorem twice_round {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {q r : ℝ} (hq : OnGrid q)
    (q0 : (2 : ℝ) ^ (-900 : ℤ) ≤ q) (hs : m = .up ∧ r ≤ 0 ∨ m ≠ .up ∧ 0 ≤ r) (hr : |r| ≤ q / 2 ^ 20) :
    Model.roundAt fmt (q + 2 * Model.roundAt fmt r m) m = Model.roundAt fmt (q + 2 * r) m := by
  have p := two_zpow_pos (-900)
  have qp : 0 < q := p.trans_le q0
  obtain ⟨r1, r2⟩ := abs_le.1 hr
  have hη : 2 * η ≤ q / 2 ^ 100 := by
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) ((zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-974 : ℤ) ≤ -900)).trans q0)
    unfold η; rw [show (2 : ℝ) ^ 100 = 2 ^ (100 : ℤ) by norm_cast]
    rw [show 2 * (2 : ℝ) ^ (-1075 : ℤ) = 2 ^ (-1074 : ℤ) by
      rw [show (-1074 : ℤ) = 1 + -1075 by norm_num, zpow_add₀ (by norm_num), zpow_one], ← zpow_add₀ (by norm_num)]
    norm_num
  -- `G = RM(q + 2·r)`, near `q`
  set G := Model.roundAt fmt (q + 2 * r) m with hG
  have gG : OnGrid G := onGrid_roundAtM m _
  have eG := roundAtM_err m (q + 2 * r)
  rw [← hG, u_eq, abs_of_pos (show 0 < q + 2 * r by linarith only [r1, qp])] at eG
  have hGq : OnGrid ((G - q) / 2) := by
    refine half_grid gG hq q0 ?_
    obtain ⟨e1, e2⟩ := abs_le.1 eG
    rw [abs_le]; constructor <;> linarith only [e1, e2, r1, r2, hη, qp]
  have key := roundAtM_of_onGrid m hGq
  rcases hs with ⟨rfl, r0⟩ | ⟨hu, r0⟩
  · have a1 : q + 2 * r ≤ G := self_le _
    have a2 := Model.roundAt_mono fmt (show r ≤ (G - q) / 2 by linarith only [a1]) .up
    rw [key] at a2
    refine le_antisymm ?_ (Model.roundAt_mono fmt (by linarith only [self_le r]) .up)
    have a3 := Model.roundAt_mono fmt (show q + 2 * Model.roundAt fmt r .up ≤ G by linarith only [a2]) .up
    rwa [roundAtM_of_onGrid .up gG] at a3
  · have hm' : m = .down ∨ m = .towardZero := by
      rcases hm with h | h | h
      · exact .inl h
      · exact absurd h hu
      · exact .inr h
    have a1 : G ≤ q + 2 * r := le_self hm' (by linarith only [r0, qp])
    have a2 := Model.roundAt_mono fmt (show (G - q) / 2 ≤ r by linarith only [a1]) m
    rw [key] at a2
    refine le_antisymm (Model.roundAt_mono fmt (by linarith only [le_self hm' r0]) m) ?_
    have a3 := Model.roundAt_mono fmt (show G ≤ q + 2 * Model.roundAt fmt r m by linarith only [a2]) m
    rwa [roundAtM_of_onGrid m gG] at a3

/-- **The corrected quotient is faithful**: `q = RM(V)`, and `r` the residual `V - q` times a factor in
`[1 - 2^-20, 1]`. -/
theorem fixQ_faithful {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {V v F : ℝ}
    (hV0 : (2 : ℝ) ^ (-890 : ℤ) ≤ V) (F0 : 1 - 1 / 2 ^ 20 ≤ F) (F1 : F ≤ 1) (hv0 : (2 : ℝ) ^ (-1000 : ℤ) ≤ |v|)
    (hv : |V - v| ≤ 15 / 16 * (1 / 2 ^ 54) * |v|) :
    |Model.roundAt fmt (Model.roundAt fmt V m + 2 * ((V - Model.roundAt fmt V m) * F)) m - v| ≤ ulp v := by
  have p := two_zpow_pos (-890)
  have Vp : 0 < V := p.trans_le hV0
  have F0' : 0 ≤ F := le_trans (by norm_num) F0
  have hη : 2 * η ≤ V / 2 ^ 100 := by
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) ((zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-974 : ℤ) ≤ -890)).trans hV0)
    unfold η; rw [show (2 : ℝ) ^ 100 = 2 ^ (100 : ℤ) by norm_cast]
    rw [show 2 * (2 : ℝ) ^ (-1075 : ℤ) = 2 ^ (-1074 : ℤ) by
      rw [show (-1074 : ℤ) = 1 + -1075 by norm_num, zpow_add₀ (by norm_num), zpow_one], ← zpow_add₀ (by norm_num)]
    norm_num
  set q := Model.roundAt fmt V m with hqd
  have gq : OnGrid q := onGrid_roundAtM m _
  have eq := roundAtM_err m V
  rw [← hqd, u_eq, abs_of_pos Vp] at eq
  obtain ⟨e1, e2⟩ := abs_le.1 eq
  have q0 : (2 : ℝ) ^ (-900 : ℤ) ≤ q := by
    have : (2 : ℝ) ^ (-900 : ℤ) = 2 ^ (-890 : ℤ) / 2 ^ 10 := by
      rw [show (-900 : ℤ) = -890 + -10 by norm_num, zpow_add₀ (by norm_num)]; norm_num
    rw [this]
    generalize (2 : ℝ) ^ (-890 : ℤ) = T at hV0
    linarith only [e1, hη, hV0, Vp]
  have qp : 0 < q := (two_zpow_pos _).trans_le q0
  set ρ := V - q with hρ
  have aρ : |ρ| ≤ V / 2 ^ 51 := by
    rw [hρ, abs_sub_comm]; linarith only [eq, hη, Vp]
  have ar : |ρ * F| ≤ |ρ| := by
    rw [abs_mul, abs_of_nonneg F0']; exact mul_le_of_le_one_right (abs_nonneg _) F1
  have side : m = .up ∧ ρ * F ≤ 0 ∨ m ≠ .up ∧ 0 ≤ ρ * F := by
    rcases hm with rfl | rfl | rfl
    · exact .inr ⟨by simp, mul_nonneg (sub_nonneg.2 (le_self (.inl rfl) Vp.le)) F0'⟩
    · exact .inl ⟨rfl, mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (self_le V)) F0'⟩
    · exact .inr ⟨by simp, mul_nonneg (sub_nonneg.2 (le_self (.inr rfl) Vp.le)) F0'⟩
  rw [← twice_round hm gq q0 side (ar.trans (aρ.trans (by linarith only [e1, hη, Vp])))]
  set s := Model.roundAt fmt (ρ * F) m with hs
  have gs : OnGrid s := onGrid_roundAtM m _
  have es := roundAtM_err m (ρ * F)
  rw [← hs, u_eq] at es
  -- `s` is between `0` and the residual
  have sq : Model.roundAt fmt (q + s) m = q := by
    have a := roundAtM_of_onGrid m gq
    have c := roundAtM_of_onGrid m onGrid_zero
    rcases side with ⟨hu, h0⟩ | ⟨hu, h0⟩
    · subst hu
      have s0 : s ≤ 0 := by have := Model.roundAt_mono fmt h0 .up; rwa [c] at this
      have s1 : ρ ≤ s := le_trans (by
        have : ρ ≤ 0 := sub_nonpos.2 (self_le V)
        have := mul_le_mul_of_nonpos_left F1 this
        linarith only [this]) (self_le (ρ * F))
      refine le_antisymm ?_ ?_
      · have := Model.roundAt_mono fmt (show q + s ≤ q by linarith only [s0]) .up; rwa [a] at this
      · have := Model.roundAt_mono fmt (show V ≤ q + s by linarith only [s1, hρ]) .up; rwa [← hqd] at this
    · have hm' : m = .down ∨ m = .towardZero := by
        rcases hm with h | h | h
        · exact .inl h
        · exact absurd h hu
        · exact .inr h
      have s0 : 0 ≤ s := by have := Model.roundAt_mono fmt h0 m; rwa [c] at this
      have s1 : s ≤ ρ := (le_self hm' h0).trans (by
        have : 0 ≤ ρ := sub_nonneg.2 (le_self hm' Vp.le)
        exact mul_le_of_le_one_right this F1)
      refine le_antisymm ?_ ?_
      · have := Model.roundAt_mono fmt (show q + s ≤ V by linarith only [s1, hρ]) m; rwa [← hqd] at this
      · have := Model.roundAt_mono fmt (show q ≤ q + s by linarith only [s0]) m; rwa [a] at this
  have ef : fixR m (q + s) = Model.roundAt fmt (q + 2 * s) m := by
    unfold fixR
    rw [sq, add_sub_cancel_left, roundAtM_of_onGrid m gs]
  rw [← ef]
  refine fixR_faithful hm hv0 ?_
  have t1 := abs_sub_le (q + s) V v
  have e3 : q + s - V = (s - ρ * F) - ρ * (1 - F) := by rw [hρ]; ring
  have t2 : |q + s - V| ≤ V / 2 ^ 70 := by
    rw [e3]
    refine (abs_sub _ _).trans ?_
    have t3 : |ρ * (1 - F)| ≤ |ρ| * (1 / 2 ^ 20) := by
      rw [abs_mul, abs_of_nonneg (by linarith only [F1] : 0 ≤ 1 - F)]
      exact mul_le_mul_of_nonneg_left (by linarith only [F0]) (abs_nonneg _)
    linarith only [t3, es, ar, aρ, hη, Vp]
  have hVv : V ≤ 2 * |v| := by
    have a := abs_sub_abs_le_abs_sub V v
    rw [abs_of_pos Vp] at a
    linarith only [a, hv, abs_nonneg v]
  linarith only [t1, t2, hv, hVv, abs_nonneg v]

end Mathri.F64
