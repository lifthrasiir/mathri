/-
`1 - a² = (1 - a)(1 + a)` as a double-double for `1/2 ≤ a < 1`, without FMA (`a64WHi`, the
binary64 `asin_p0` and `acos_p0` from `1/√2` up):

    d = 1 - a,  u = 1 + a,  ut = a - (u - 1),  (p, e) = prod(d, u),
    w0 = e + d·ut,  (wh, wl) = Fast2Sum(p, w0)

`d` and `u - 1` are exact (Sterbenz), `ut = 1 + a - u` is the rounding error of `u`, so
`d·(u + ut) = 1 - a²`; `p + e` is `d·u` within `2^-73`, and `wh + wl = p + w0` is `1 - a²` within
about `2^-72` relative (stated `2^-67`).
-/
module

public import Mathri.Atan.F64.RedEFT
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Atan

variable {fm : Bool}

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 4000 in
/-- `d = 1 - a`, `u = RN(1 + a)` and `ut = a - (u - 1) = 1 + a - u`, exactly. -/
private theorem whi_du {a : Binary64} (fa : Fin64 a) (ha0 : 1 / 2 ≤ val a) (ha1 : val a < 1) :
    Fin64 (d64 wOne64 - a) ∧ Fin64 (d64 wOne64 + a) ∧ Fin64 (a - (d64 wOne64 + a - d64 wOne64)) ∧
    val (d64 wOne64 - a) = 1 - val a ∧ 1 / 2 ^ 53 ≤ val (d64 wOne64 - a) ∧
    val (d64 wOne64 + a) = Model.roundAt fmt (1 + val a) ∧
    val (a - (d64 wOne64 + a - d64 wOne64)) = 1 + val a - val (d64 wOne64 + a) := by
  obtain ⟨f1, v1⟩ := wOne64_spec
  obtain ⟨fd, vd⟩ := sub_sterb f1 fa (by rw [v1]; linarith only [ha0])
    (by rw [v1]; linarith only [ha1]) (by rw [v1]; norm_num)
  rw [v1] at vd
  have hD : 1 / 2 ^ 53 ≤ val (d64 wOne64 - a) := by
    have hm : NoFma.IsMul (-53) (1 - val a) :=
      (NoFma.IsMul.one (by norm_num)).sub (NoFma.isMul_half (onGrid_val fa) (by
        rw [abs_of_pos (by linarith only [ha0])]; exact ha0))
    rcases hm.ge with h | h
    · linarith only [h, ha1]
    · rw [vd]; rw [abs_of_pos (by linarith only [ha1])] at h
      norm_num at h ⊢; exact h
  have hp : 0 < 1 + val a := by linarith only [ha0]
  obtain ⟨fu, vu⟩ := add_ok f1 fa (by rw [v1, abs_of_pos hp]; linarith only [ha1])
  rw [v1] at vu
  have hU := rn_err (1 + val a)
  rw [← vu, abs_of_pos hp] at hU
  have hU' := abs_le.1 hU
  have hU2 : val (d64 wOne64 + a) ≤ 2 := by
    rw [vu]; exact rn_le (by simpa using onGrid_int 2 (by norm_num)) (by linarith only [ha1])
  obtain ⟨fu1, vu1⟩ := sub_sterb fu f1 (by rw [v1]; linarith only [hU2])
    (by rw [v1]; linarith only [hU', ha0]) (by linarith only [hU2])
  rw [v1] at vu1
  have hg : OnGrid (val a - val (d64 wOne64 + a - d64 wOne64)) := by
    rw [vu1, vu]
    have := add_err_onGrid onGrid_one (onGrid_val fa)
    convert this using 1; ring
  obtain ⟨fut, vut⟩ := sub_ex fa fu1 hg (by
    rw [vu1]; refine abs_le.2 ⟨?_, ?_⟩ <;> linarith only [hU', ha0, ha1])
  refine ⟨fd, fu, fut, vd, hD, vu, ?_⟩
  rw [vut, vu1]; ring

set_option maxRecDepth 4000 in
/-- `a64WHi` on `d`, `u`, `ut` as given by `whi_du` and `(p, e) = prod(d, u)`. -/
private theorem whi_core {a d u ut p e : Binary64} (ha0 : 1 / 2 ≤ val a) (ha1 : val a < 1)
    (fd : Fin64 d) (fut : Fin64 ut) (fp : Fin64 p) (fe : Fin64 e) (vd : val d = 1 - val a)
    (hD : 1 / 2 ^ 53 ≤ val d) (vu : val u = Model.roundAt fmt (1 + val a))
    (vut : val ut = 1 + val a - val u)
    (hP : |val d * val u - val p| ≤ 1 / 2 ^ 23 * (val d * val u))
    (hE : |val e - (val d * val u - val p)| ≤ 1 / 2 ^ 73 * (val d * val u) + 1 / 2 ^ 190) :
    Fin64 (a64F2S p (e + d * ut)).1 ∧ Fin64 (a64F2S p (e + d * ut)).2 ∧ 1 / 2 ^ 54 ≤ val (a64F2S p (e + d * ut)).1 ∧
    val (a64F2S p (e + d * ut)).1 ≤ 1 ∧ |val (a64F2S p (e + d * ut)).2| ≤ val (a64F2S p (e + d * ut)).1 / 2 ^ 52 ∧
    |val (a64F2S p (e + d * ut)).1 + val (a64F2S p (e + d * ut)).2 - (1 - val a ^ 2)| ≤ (1 - val a ^ 2) / 2 ^ 67 := by
  have hp : 0 < 1 + val a := by linarith only [ha0]
  have hU := rn_err (1 + val a)
  rw [← vu, abs_of_pos hp] at hU
  have hU' := abs_le.1 hU
  have hUT : |val ut| ≤ 1 / 2 ^ 51 :=
    abs_le.2 ⟨by linarith only [vut, hU', ha1], by linarith only [vut, hU', ha1]⟩
  have hDp : 0 < val d := by linarith only [hD]
  have hDU0 : 7 / 5 * val d ≤ val d * val u := by
    have := mul_le_mul_of_nonneg_left (show 7 / 5 ≤ val u by linarith only [hU', ha0]) hDp.le
    linarith only [this]
  have hDU1 : val d * val u ≤ (2 + 1 / 2 ^ 50) * val d := by
    have := mul_le_mul_of_nonneg_left (show val u ≤ 2 + 1 / 2 ^ 50 by linarith only [hU', ha1]) hDp.le
    linarith only [this]
  have hDUT : |val d * val ut| ≤ val d / 2 ^ 51 := by
    rw [abs_mul, abs_of_pos hDp]
    calc val d * |val ut| ≤ val d * (1 / 2 ^ 51) := mul_le_mul_of_nonneg_left hUT hDp.le
      _ = val d / 2 ^ 51 := by ring
  have hD1 : val d ≤ 1 / 2 := by linarith only [vd, ha0]
  have hP' := abs_le.1 hP
  have hE' := abs_le.1 hE
  have hDUT' := abs_le.1 hDUT
  obtain ⟨fm, vm⟩ := mul_ok fd fut (by linarith only [hDUT, hD1])
  have hM := rn_err (val d * val ut)
  rw [← vm] at hM
  have hM' := abs_le.1 hM
  have bEM : |val e + val (d * ut)| ≤ val d / 2 ^ 21 :=
    abs_le.2 ⟨by linarith only [hP', hE', hM', hDUT, hDUT', hDU1, hD],
      by linarith only [hP', hE', hM', hDUT, hDUT', hDU1, hD]⟩
  have bEM' := abs_le.1 bEM
  obtain ⟨fw, vw⟩ := add_ok fe fm (by linarith only [bEM, hD1])
  have hW := rn_err (val e + val (d * ut))
  rw [← vw] at hW
  have hW' := abs_le.1 hW
  generalize e + d * ut = w at fw vw hW hW' ⊢
  obtain ⟨fwh, fwl, vwh, vsum⟩ := f2s_spec fp fw (by linarith only [hP', hDU0, hD])
    (by linarith only [hP', hDU1, hD1]) (abs_le.2 ⟨by linarith only [hW', bEM, bEM', hP', hDU0, hD],
      by linarith only [hW', bEM, bEM', hP', hDU0, hD]⟩)
  generalize (a64F2S p w).1 = wh at fwh vwh vsum ⊢
  generalize (a64F2S p w).2 = wl at fwl vsum ⊢
  have key : 1 - val a ^ 2 = val d * val u + val d * val ut := by rw [vd, vut]; ring
  have hA2 : 1 / 4 ≤ val a ^ 2 := by
    have := mul_le_mul ha0 ha0 (by norm_num) (by linarith only [ha0])
    rw [sq]; linarith only [this]
  have hS0 : val d ≤ val p + val w := by
    linarith only [hP', hW', bEM, bEM', hDU0, hD]
  have hS1 : val p + val w ≤ 1 := by
    linarith only [hP', hW', bEM, bEM', hE', hM', hDUT, hDU1, hD1, key, hA2]
  have hR := rn_err (val p + val w)
  rw [← vwh, abs_of_pos (show (0 : ℝ) < val p + val w by linarith only [hS0, hD])] at hR
  have hR' := abs_le.1 hR
  have hwl : val wl = val p + val w - val wh := by linarith only [vsum]
  refine ⟨fwh, fwl, ?_, ?_, ?_, ?_⟩
  · rw [vwh]; exact rn_ge (onGrid_pow 54 (by norm_num)) (by linarith only [hS0, hD])
  · rw [vwh]; exact rn_le onGrid_one hS1
  · rw [hwl]; refine abs_le.2 ⟨?_, ?_⟩ <;> linarith only [hR', hS0, hD]
  · rw [vsum, key]
    refine abs_le.2 ⟨?_, ?_⟩ <;>
      linarith only [hE', hW', bEM, hM', hDUT, hDU0, hDU1, hDUT', hD]

set_option maxRecDepth 4000 in
theorem a64WHi_spec67 {a : Binary64} (fa : Fin64 a) (ha0 : 1 / 2 ≤ val a) (ha1 : val a < 1) :
    Fin64 (a64WHi fm a).1 ∧ Fin64 (a64WHi fm a).2 ∧ 1 / 2 ^ 54 ≤ val (a64WHi fm a).1 ∧
    val (a64WHi fm a).1 ≤ 1 ∧ |val (a64WHi fm a).2| ≤ val (a64WHi fm a).1 / 2 ^ 52 ∧
    |val (a64WHi fm a).1 + val (a64WHi fm a).2 - (1 - val a ^ 2)| ≤ (1 - val a ^ 2) / 2 ^ 67 := by
  obtain ⟨fd, fu, fut, vd, hD, vu, vut⟩ := whi_du fa ha0 ha1
  have hp : 0 < 1 + val a := by linarith only [ha0]
  have hU := rn_err (1 + val a)
  rw [← vu, abs_of_pos hp] at hU
  have hU' := abs_le.1 hU
  have hDp : 0 < val (d64 wOne64 - a) := by linarith only [hD]
  have hUp : 0 < val (d64 wOne64 + a) := by linarith only [hU', ha0]
  obtain ⟨fp, fe, hP, hE⟩ := prodF_spec fm fd fu
    (by rw [abs_of_pos hDp]; linarith only [hD]) (by rw [abs_of_pos hDp]; linarith only [vd, ha0])
    (Or.inr (by rw [abs_of_pos hUp]; linarith only [hU', ha0]))
    (by rw [abs_of_pos hUp]; linarith only [hU', ha1])
  rw [abs_of_pos hDp, abs_of_pos hUp] at hP hE
  exact whi_core ha0 ha1 fd fut fp fe vd hD vu vut hP hE

/-- `a64WHi_spec67` with the bound `2^-65` of the `p0` programs. -/
theorem a64WHi_spec {a : Binary64} (fa : Fin64 a) (ha0 : 1 / 2 ≤ val a) (ha1 : val a < 1) :
    Fin64 (a64WHi fm a).1 ∧ Fin64 (a64WHi fm a).2 ∧ 1 / 2 ^ 54 ≤ val (a64WHi fm a).1 ∧
    val (a64WHi fm a).1 ≤ 1 ∧ |val (a64WHi fm a).2| ≤ val (a64WHi fm a).1 / 2 ^ 52 ∧
    |val (a64WHi fm a).1 + val (a64WHi fm a).2 - (1 - val a ^ 2)| ≤ (1 - val a ^ 2) / 2 ^ 65 := by
  obtain ⟨h1, h2, h3, h4, h5, he⟩ := a64WHi_spec67 (fm := fm) fa ha0 ha1
  exact ⟨h1, h2, h3, h4, h5, a64_le65 he⟩

end Mathri.Atan
