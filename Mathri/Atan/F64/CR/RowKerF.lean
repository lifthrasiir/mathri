/-
The kernel of the two-stage binary64 `asin`, `acos`, `asinpi`, `acospi` (`Mathri.Atan.rkKer`) as a
binary64 program (`rkKer_spec`): the index and `t` of `Mathri.Atan.rr_index`, `rr_t`, the polynomial
(`rk_poly`), the exact Fast2Sum of `C` and `m·c₀` (`rk_f2s`) and the sum (`rk_sum`).
-/
module

public import Mathri.Atan.F64.CR.RowInst
import Mathri.Atan.F64.CR.RowKerR
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.FastSum

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- Half of a binary64 value `C ≥ 1/4` is one. -/
private theorem rk_half {C : ℝ} (hC : OnGrid C) (h : 1 / 4 ≤ C) : OnGrid (C / 2) := by
  obtain ⟨n, e, hn, hn1, he⟩ := hC
  have hem : -1073 ≤ e := by
    by_contra hc
    have h1 : (2 : ℝ) ^ e ≤ 2 ^ (-1074 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : |(n : ℝ)| < 2 ^ 53 := by rw [← Int.cast_abs]; exact_mod_cast hn1
    have h3 : C ≤ 2 ^ 53 * 2 ^ (-1074 : ℤ) := by
      rw [hn]
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_of_pos (two_zpow_pos e)]
      exact mul_le_mul h2.le h1 (two_zpow_pos e).le (by positivity)
    have h4 : (2 : ℝ) ^ 53 * 2 ^ (-1074 : ℤ) ≤ 2 ^ (-3 : ℤ) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h5 : (2 : ℝ) ^ (-3 : ℤ) = 1 / 8 := by norm_num
    have h6 := h3.trans h4
    rw [h5] at h6
    linarith only [h, h6]
  refine ⟨n, e - 1, ?_, hn1, by omega⟩
  rw [hn, zpow_sub₀ (by norm_num), zpow_one]; ring

/-- **Fast2Sum** of `C ≥ 1/4` and `|p| ≤ C`, or of `0` and any `p`. -/
theorem rk_f2s {C p : Binary64} (fC : Fin64 C) (fp : Fin64 p) (hC1 : val C ≤ 4)
    (hp1 : |val p| ≤ 2) (h : val C = 0 ∨ (1 / 4 ≤ val C ∧ |val p| ≤ val C)) :
    Fin64 (C + p) ∧ Fin64 ((C - (C + p)) + p) ∧
      val (C + p) + val ((C - (C + p)) + p) = val C + val p ∧
      |val ((C - (C + p)) + p)| ≤ 1 / 2 ^ 50 ∧
      (val C = 0 → val ((C - (C + p)) + p) = 0) := by
  have hC0 : 0 ≤ val C := by rcases h with h | h <;> linarith only [h]
  have hCa : |val C| ≤ 4 := by rw [abs_of_nonneg hC0]; exact hC1
  have hab := abs_add_le (val C) (val p)
  obtain ⟨fs, vs⟩ := add_ok fC fp (by linarith only [hab, hCa, hp1])
  have hr := rn_err (val C + val p)
  rw [← vs] at hr
  have hS : |val (C + p)| ≤ 9 := by have := abs_le_of_sub hr; linarith only [this, hab, hCa, hp1]
  have hg : OnGrid (val C - val (C + p)) := by
    rcases h with h0 | ⟨hq, h⟩
    · rw [vs, h0, zero_add, roundAt_of_onGrid (onGrid_val fp), zero_sub]
      exact onGrid_neg (onGrid_val fp)
    obtain ⟨p1, p2⟩ := abs_le.1 h
    rcases le_total (val p) (-(val C / 2)) with hb | hb
    · -- the sum is exact
      have hx := sterbenz (onGrid_val fC) (onGrid_neg (onGrid_val fp))
        (by linarith only [hb]) (by linarith only [p1, hC0])
      rw [sub_neg_eq_add] at hx
      rw [vs, hx, show val C - (val C + val p) = -val p by ring]
      exact onGrid_neg (onGrid_val fp)
    · have h1 : val C / 2 ≤ val (C + p) := by
        rw [vs]; exact rn_ge (rk_half (onGrid_val fC) hq) (by linarith only [hb])
      have h2 : val (C + p) ≤ 2 * val C := by
        rw [vs]; exact rn_le (onGrid_two_mul (onGrid_val fC)) (by linarith only [p2])
      have hx := sterbenz (onGrid_val fC) (onGrid_val fs) (by linarith only [h1]) h2
      rw [← hx]; exact onGrid_roundAt _
  obtain ⟨fd, vd⟩ := sub_ex fC fs hg (by
    have := abs_sub (val C) (val (C + p)); linarith only [this, hCa, hS])
  have e : val (C - (C + p)) + val p = val C + val p - val (C + p) := by rw [vd]; ring
  obtain ⟨fe, ve⟩ := add_ex fd fp (by
    rw [e, vs]; exact add_err_onGrid (onGrid_val fC) (onGrid_val fp))
    (by rw [e, abs_sub_comm]; linarith only [hr, hab, hCa, hp1])
  rw [e] at ve
  refine ⟨fs, fe, by rw [ve]; ring, by
    rw [ve, abs_sub_comm]; linarith only [hr, hab, hCa, hp1], fun h0 => ?_⟩
  rw [ve, vs, h0, zero_add, roundAt_of_onGrid (onGrid_val fp), sub_self]

set_option maxHeartbeats 1000000 in
/-- **The kernel.** `W = u·v = z²`, `m + ml` close to `M`; either `ml = 0`, or `t` is exact. The
constant `C + Cl` is `0`, or `ω = 1`. -/
theorem rkKer_spec {W : RkW} {κ : ℝ} (hI : RkInst W κ) {u v m ml C Cl : Binary64} {z M Cs ω : ℝ}
    (fu : Fin64 u) (fv : Fin64 v) (fm : Fin64 m) (fml : Fin64 ml) (fC : Fin64 C) (fCl : Fin64 Cl)
    (hz0 : 0 < z) (hz1 : z ≤ 1 / 2) (hW : val u * val v = z * z) (hM1 : |M| ≤ 1)
    (hm : |val m + val ml - M| ≤ |M| / 2 ^ 100 + 1 / 2 ^ 190)
    (hml : |val ml| ≤ |M| * (1001 / 1000 / 2 ^ 53) + 1 / 2 ^ 190)
    (hδ : val ml = 0 ∨ ∀ (zj : Binary64) (j : ℕ), Fin64 zj → val zj = -(j / 128) →
      |val u * val v - j / 128| ≤ 1 / 2 ^ 8 →
      val (ExecFloat.Binary.fma u v zj) = val u * val v - j / 128)
    (hC1 : val C ≤ 4) (hC : |val C + val Cl - Cs| ≤ ω / 2 ^ 90) (hCl : |val Cl| ≤ ω / 2 ^ 50)
    (hω : (ω = 0 ∧ val C = 0) ∨ (ω = 1 ∧ 5 / 4 * κ * |M| + 1 / 2 ^ 50 ≤ val C ∧ 1 / 4 ≤ val C)) :
    Fin64 (rkKer W.T u v m ml C Cl).1 ∧ Fin64 (rkKer W.T u v m ml C Cl).2 ∧
      |val (rkKer W.T u v m ml C Cl).1 + val (rkKer W.T u v m ml C Cl).2 -
        (Cs + M * (κ * (Real.arcsin z / z)))| ≤
        κ * |M| * (1395 / 1000 / 2 ^ 61) + ω / 2 ^ 88 + 1 / 2 ^ 180 ∧
      |val (rkKer W.T u v m ml C Cl).2| ≤ κ * |M| / 2 ^ 9 + ω / 2 ^ 46 + 1 / 2 ^ 180 := by
  have hw0 : 0 ≤ z * z := mul_self_nonneg z
  have hw1 : z * z ≤ 1 / 4 := by nlinarith only [hz0, hz1]
  obtain ⟨j, hj, hd, fz, vz, hT⟩ := rr_index fu fv (by rw [hW]; exact hw0) (by rw [hW]; exact hw1)
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, q, d, hf, hE, h0, h0', h1, h4, h5, h6, h7, h8, h9, hq, hd',
    h3⟩ := hI.row j hj
  have hκ0 := hI.κ0
  have hκ1 := hI.κ1
  have row : ∀ i, i < 8 → Fin64 (rkC W.T (ExecFloat.Binary.fma u v (d64 wM45)) i) ∧
      val (rkC W.T (ExecFloat.Binary.fma u v (d64 wM45)) i) =
        [c0, c1, c2, c3, c4, c5, c6, c7].getD i 0 := fun i hi => by
    unfold rkC; rw [hT W.T i hI.len hi]; exact hf i hi
  unfold rkKer
  dsimp only
  obtain ⟨ft, bt, et⟩ := rr_t fu fv fz vz hd
  have htx : val ml = 0 ∨ val (ExecFloat.Binary.fma u v
      (d64 wM45 - ExecFloat.Binary.fma u v (d64 wM45))) = val u * val v - j / 128 :=
    hδ.imp id fun h => h _ j fz vz hd
  generalize ExecFloat.Binary.fma u v (d64 wM45 - ExecFloat.Binary.fma u v (d64 wM45)) = t at *
  generalize ExecFloat.Binary.fma u v (d64 wM45) = s0 at *
  unfold rkFl rkSum
  dsimp only
  obtain ⟨g0, v0⟩ := row 0 (by norm_num)
  obtain ⟨g1, v1⟩ := row 1 (by norm_num)
  obtain ⟨g2, v2⟩ := row 2 (by norm_num)
  obtain ⟨g3, v3⟩ := row 3 (by norm_num)
  obtain ⟨g4, v4⟩ := row 4 (by norm_num)
  obtain ⟨g5, v5⟩ := row 5 (by norm_num)
  obtain ⟨g6, v6⟩ := row 6 (by norm_num)
  obtain ⟨g7, v7⟩ := row 7 (by norm_num)
  change val _ = c0 at v0; change val _ = c1 at v1; change val _ = c2 at v2
  change val _ = c3 at v3; change val _ = c4 at v4; change val _ = c5 at v5
  change val _ = c6 at v6; change val _ = c7 at v7
  clear row hT hf
  generalize rkC W.T s0 0 = C0 at *; generalize rkC W.T s0 1 = C1 at *
  generalize rkC W.T s0 2 = C2 at *; generalize rkC W.T s0 3 = C3 at *
  generalize rkC W.T s0 4 = C4 at *; generalize rkC W.T s0 5 = C5 at *
  generalize rkC W.T s0 6 = C6 at *; generalize rkC W.T s0 7 = C7 at *
  subst v0 v1 v2 v3 v4 v5 v6 v7
  -- the sizes
  have q1 : q ≤ 1 := by linarith only [hq, hκ1]
  have b2 : |val C2| ≤ 1 := by
    have := abs_nonneg (val C3); linarith only [this, h8, q1]
  have b1 : |val C1| ≤ 1 := h1.trans (by norm_num)
  have bt' : |val t| ≤ 1 := bt.trans (by norm_num)
  -- the polynomial
  obtain ⟨f2, e2, r2⟩ := rn_mul ft ft bt' bt' (by norm_num)
  obtain ⟨f76, e76, r76⟩ := rn_fma ft g7 g6 bt' (h7.trans q1) (h6.trans q1) (by norm_num)
  obtain ⟨f54, e54, r54⟩ := rn_fma ft g5 g4 bt' (h5.trans q1) (h4.trans q1) (by norm_num)
  obtain ⟨fX, eX, rX⟩ := rn_fma f2 f76 f54 r2 r76 r54 (by norm_num)
  obtain ⟨fY, eY, rY⟩ := rn_fma ft g3 g2 bt' h3 b2 (by norm_num)
  obtain ⟨fP, eP, rP⟩ := rn_fma f2 fX fY r2 rX rY (by norm_num)
  obtain ⟨ffl, efl, rfl'⟩ := rn_fma ft fP g1 bt' rP b1 (by norm_num)
  have hV := hE z (val u * val v - j / 128) hz0 hz1 hd (by rw [hW]; ring)
  obtain ⟨δ1, δ2, d1, d2, d12, dt, dm⟩ : ∃ δ1 δ2 : ℝ, 0 ≤ δ1 ∧ 0 ≤ δ2 ∧ δ1 + δ2 ≤ 1 ∧
      |val t - (val u * val v - j / 128)| ≤ δ1 / 2 ^ 61 + 1 / 2 ^ 190 ∧
      |val ml| ≤ δ2 * (|M| * (1001 / 1000 / 2 ^ 53)) + 1 / 2 ^ 190 := by
    rcases htx with h | h
    · exact ⟨1, 0, by norm_num, le_rfl, by norm_num, et, by rw [h, abs_zero]; positivity⟩
    · exact ⟨0, 1, le_rfl, by norm_num, by norm_num, by rw [h, sub_self, abs_zero]; positivity,
        by rw [one_mul]; exact hml⟩
  obtain ⟨hp, hfl⟩ := rk_poly hκ0 hκ1 hq hd' h1 h4 h5 h6 h7 h8 h9 bt hd dt hV e2 e76 e54 eX eY eP efl
  clear e2 e76 e54 eX eY eP efl hE hV h4 h5 h6 h7 h8 h9 f76 f54 fX fY fP r2 r76 r54 rX rY
  generalize ExecFloat.Binary.fma t _ C1 = fl at *
  -- the sum
  have c0a : |val C0| ≤ 1078 / 1000 * κ := by rw [abs_of_nonneg h0]; exact h0'
  have c01 : val C0 ≤ 1078 / 1000 := by linarith only [h0', hκ1]
  have bml : |val ml| ≤ 1 / 2 ^ 50 := by linarith only [hml, hM1]
  have bmM : |val m| ≤ |M| + 1 / 2 ^ 51 := by
    have h1 := abs_add_le (val m + val ml - M) (M - val ml)
    rw [show val m + val ml - M + (M - val ml) = val m by ring] at h1
    have h2 := abs_sub M (val ml)
    linarith only [h1, h2, hm, hml, hM1]
  have bm : |val m| ≤ 2 := by linarith only [bmM, hM1]
  have c0b : |val C0| ≤ 2 := by linarith only [c0a, hκ1]
  obtain ⟨fph, eph, rph⟩ := rn_mul fm g0 bm c0b (by norm_num)
  have hph : |val (m * C0)| ≤ 5 / 4 * κ * |M| + 1 / 2 ^ 50 := by
    have k1 := pm bmM c0a
    have k2 := abs_le_of_sub (weaken_η eph)
    have k3 : 0 ≤ κ * |M| := mul_nonneg (by linarith only [hκ0]) (abs_nonneg M)
    linarith only [k1, k2, k3, hκ1]
  have hph4 : |val (m * C0)| ≤ 2 := by
    have : κ * |M| ≤ 1 * 1 := mul_le_mul hκ1 hM1 (abs_nonneg _) (by norm_num)
    linarith only [hph, this]
  obtain ⟨fpl, epl, rpl⟩ := rn_fma fm g0 (neg_fin fph) (C := 2) bm c0b
    (by rw [val_neg fph, abs_neg]; exact hph4) (by norm_num)
  rw [val_neg fph, ← sub_eq_add_neg] at epl
  have hω01 : 0 ≤ ω ∧ ω ≤ 1 := by
    rcases hω with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> norm_num
  obtain ⟨fs, fe, hse, he, he0⟩ := rk_f2s fC fph hC1 hph4
    (hω.imp (·.2) fun h => ⟨h.2.2, hph.trans h.2.1⟩)
  have heω : |val (C - (C + m * C0) + m * C0)| ≤ ω / 2 ^ 50 := by
    rcases hω with ⟨h, h'⟩ | ⟨h, -⟩
    · rw [he0 h', h, abs_zero, zero_div]
    · rw [h]; exact he
  have bCl : |val Cl| ≤ 1 := by linarith only [hCl, hω01.2]
  obtain ⟨f1, e1, r1⟩ := rn_add fCl fe bCl (he.trans (by norm_num : (1 : ℝ) / 2 ^ 50 ≤ 1))
    (by norm_num)
  obtain ⟨f3, e3, r3⟩ := rn_fma fml g0 fpl (bml.trans (by norm_num : (1 : ℝ) / 2 ^ 50 ≤ 1)) c0b rpl
    (by norm_num)
  obtain ⟨fg, eg, rg⟩ := rn_add f1 f3 r1 r3 (by norm_num)
  obtain ⟨fL, eL, -⟩ := rn_fma fm ffl fg bm (B := 1) (by linarith only [hfl, hκ1]) rg (by norm_num)
  obtain ⟨hR, hLb⟩ := rk_sum hκ0 hκ1 h0 c01 d1 d2 d12 hω01.1 hp hfl hm dm hC hCl heω hse eph epl e1 e3
    eg eL
  exact ⟨fs, fL, hR, hLb⟩

end Mathri.Atan
