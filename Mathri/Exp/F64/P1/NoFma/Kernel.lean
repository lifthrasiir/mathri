/-
The fast path of the binary64 `exp_p1` without FMA (`Mathri.Exp.efP1nFast`) against `e^x`: within
`2` ulp on finite `|x| < 700` (`efP1nFast_spec`), under the obligations of an instance
(`Ef64P1nInst`): `p0`'s (for the coefficients), the reduction's and `exp2_p1`'s table.

* `efP1nP_round`: Estrin's scheme without FMA with `c1 = 1` (`Mathri.Exp2.nfEstrin_round`) is within
  `2^-60` of `z·(1 + z/2 + c3·z² + c4·z³)`, as `exp_p1`'s FMA scheme, and the reduction's
  `2^-63 + 2^-72` moves `e^z` by at most `2^-60` (`efP1_exp_near`): `p` is within `3·2^-56` of
  `e^zt - 1`.
* The last step is `exp2_p1`'s without FMA (`Mathri.Exp2.p1nFin`): 2 ulp.
-/
module

public import Mathri.Exp.F64.P1.NoFma.Red
public import Mathri.Exp.F64.P1.Kernel
public import Mathri.Exp2.F64.P1.NoFma.Kernel
import Mathri.F64.Bits
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Exp

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The obligations of an instance: `p0`'s (only its coefficients are read here), the reduction's
and the table's. -/
structure Ef64P1nInst (V : Ef64P1Words) (inv : ℚ) (N : ℕ) (l2l : ℚ) : Prop where
  p0 : ∃ inv0 : ℚ, ∃ M0 : ℕ, ∃ l2l0 c3 c4 : ℚ, Ef64Inst V.E inv0 M0 l2l0 c3 c4
  red : Ef64P1nRedInst V inv N l2l
  tab : p1TabOK V.T = true

set_option maxHeartbeats 1000000 in
/-- **The polynomial**: `p = z + z²·((C2 + z·C3) + z²·C4)` against `e^zt - 1`. -/
private theorem efP1nP_round {E : E64eWords} {inv0 : ℚ} {M0 : ℕ} {l2l0 c3 c4 : ℚ}
    (hI : Ef64Inst E inv0 M0 l2l0 c3 c4) {z : Binary64} (hzf : Fin64 z)
    (hz : |val z| ≤ 13541 / 10 ^ 7) {zt : ℝ} (hzt : |zt| ≤ 13540 / 10 ^ 7)
    (hd : |val z - zt| ≤ 1 / 2 ^ 63 + 1 / 2 ^ 72) :
    Fin64 (efP1nP E z) ∧ |val (efP1nP E z) - (Real.exp zt - 1)| ≤ 3 / 2 ^ 56 := by
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨d2, d3⟩, d4⟩ := hdec
  obtain ⟨f2, v2⟩ := of_decodes d2
  obtain ⟨f3, v3⟩ := of_decodes d3
  obtain ⟨f4, v4⟩ := of_decodes d4
  push_cast at v2
  have r3 : |(c3 : ℝ) - 1 / 6| ≤ 1 / 2 ^ 50 := by
    have := (Rat.cast_le (K := ℝ)).2 hI.c3; push_cast at this; exact this
  have r4 : |(c4 : ℝ) - 1 / 24| ≤ 1 / 2 ^ 50 := by
    have := (Rat.cast_le (K := ℝ)).2 hI.c4; push_cast at this; exact this
  have a3 : |(c3 : ℝ)| ≤ 1 / 5 := by have := abs_le_of_sub r3; norm_num at this ⊢; linarith only [this]
  have a4 : |(c4 : ℝ)| ≤ 1 / 20 := by have := abs_le_of_sub r4; norm_num at this ⊢; linarith only [this]
  have b2 : |val (d64 E.wC2)| ≤ 1 / 2 := by rw [v2]; norm_num
  have b3 : |val (d64 E.wC3)| ≤ 1 / 5 := by rw [v3]; exact a3
  have b4 : |val (d64 E.wC4)| ≤ 1 / 20 := by rw [v4]; exact a4
  have em : |val z - val z * 1| ≤ u * |val z * 1| + η := by
    rw [mul_one, sub_self, abs_zero]; positivity
  obtain ⟨gp, hR⟩ := nfEstrin_round hzf hzf f2 f3 f4 (hz.trans (by norm_num)) (by norm_num) b2 b3
    b4 em (hz.trans (by norm_num))
  rw [v2, v3, v4] at hR
  have hA := efP1Approx hz r3 r4
  have hN := efP1_exp_near hzt hd
  refine ⟨gp, ?_⟩
  have e : val (efP1nP E z) - (Real.exp zt - 1) =
      (val (efP1nP E z) - val z * (1 + 1 / 2 * val z + c3 * val z ^ 2 + c4 * val z ^ 3)) +
        (val z * (1 + 1 / 2 * val z + c3 * val z ^ 2 + c4 * val z ^ 3) - (Real.exp (val z) - 1)) +
        (Real.exp (val z) - Real.exp zt) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  have hR' : |val (efP1nP E z) - val z * (1 + 1 / 2 * val z + c3 * val z ^ 2 + c4 * val z ^ 3)| ≤
      1 / 2 ^ 60 := hR
  linarith only [hR', hA, hN]

set_option maxHeartbeats 1000000 in
/-- **The fast path without FMA** is within 2 ulp of `e^x` on finite `|x| < 700`. -/
theorem efP1nFast_spec {V : Ef64P1Words} {inv : ℚ} {N : ℕ} {l2l : ℚ}
    (hI : Ef64P1nInst V inv N l2l) {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 700) :
    Fin64 (efP1nFast V x) ∧
      |val (efP1nFast V x) - Real.exp (val x)| ≤ 2 * ulp (Real.exp (val x)) := by
  obtain ⟨inv0, M0, l2l0, c3, c4, hI0⟩ := hI.p0
  obtain ⟨n, hn1, hn2, hzf, hzd, hzt, hmod⟩ := efP1n_red hI.red hx hxa
  set s := x * d64 V.wInv + d64 wSH52 with hsd
  obtain ⟨k, j, hj, hn, hk1, hk2, ft, vt, h1, h2, h0, hTj⟩ :=
    p1T_spec hI.tab _ (toNatBits_lt64 s) n hn1 hn2 hmod
  set z := efP1nZ V x with hzd'
  set L := Real.log 2 with hLd
  have hL0 : 0 < L := Mathri.Real.log2_pos
  have hL1 : 6931 / 10000 < L := by have := Real.log_two_gt_d9; linarith only [this]
  set zt := val x - n * L / 256 with hztd
  have hz : |val z| ≤ 13541 / 10 ^ 7 := by
    have := abs_le_of_sub hzd; linarith only [this, hzt]
  obtain ⟨fp, hp⟩ := efP1nP_round hI0 hzf hz hzt hzd
  -- R = zt/log 2
  set R := zt / L with hRd
  have hRL : R * L = zt := by rw [hRd]; field_simp
  have h2R : (2 : ℝ) ^ R = Real.exp zt := by rw [Mathri.Real.two_rpow_eq, hRL]
  have hR : |R| ≤ 1 / 400 := by
    rw [hRd, abs_div, abs_of_pos hL0, div_le_iff₀ hL0]
    linarith only [hzt, hL1]
  rw [← h2R] at hp
  obtain ⟨fy, hy⟩ := p1nFin (by omega) (by omega) hj ft vt h1 h2 h0 hTj fp hR hp
  have hxe : (k : ℝ) + (j : ℝ) / 256 + R = val x / L := by
    have : (n : ℝ) = 256 * k + j := by rw [hn]; push_cast; ring
    rw [hRd, hztd, this]; field_simp; ring
  rw [hxe, ← Mathri.Real.exp_eq_two_rpow] at hy
  exact ⟨fy, hy⟩

end Mathri.Exp
