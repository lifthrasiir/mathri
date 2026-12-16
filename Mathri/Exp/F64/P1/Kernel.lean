/-
The fast path of the binary64 `exp_p1` (`Mathri.Exp.efP1Fast`) against `e^x`: within `2` ulp on
finite `|x| < 700` (`efP1Fast_spec`), under the obligations of an instance (`Ef64P1Inst`): `p0`'s
(for the coefficients), the reduction's constants and `exp2_p1`'s table.

* `efP1Q_round`: `p = RN(z·q)`, `q = fma(z, fma(z, fma(z, C4, C3), C2), 1)`, is within `2^-60` of
  `z·(1 + z/2 + c3·z² + c4·z³)` (`efP1Q_real`), that within `44·2^-60` of `e^z - 1` (`efP1Approx`:
  the degree-5 Taylor term `z^5/120 ≤ 2^-54.55` dominates) and `e^z` within `2^-60` of `e^zt` for
  the exact reduced argument `zt = x - n·log 2/256`: `p` is within `3·2^-56` of `e^zt - 1`.
* With `R = zt/log 2`, `e^x = 2^(k + j/256 + R)` and `e^zt = 2^R`, `exp2_p1`'s last step
  (`Mathri.Exp2.p1Fin`) gives 2 ulp.
-/
module

public import Mathri.Exp.F64.P1.Red
public import Mathri.Exp.F64.Kernel
public import Mathri.Exp2.F64.P1.Kernel
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Exp

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The obligations of an instance: `p0`'s (only its coefficients are read here), the reduction's
and the table's. -/
structure Ef64P1Inst (V : Ef64P1Words) (inv : ℚ) (M : ℕ) (l2l c3 c4 : ℚ) : Prop where
  p0 : ∃ inv0 : ℚ, ∃ M0 : ℕ, ∃ l2l0 : ℚ, Ef64Inst V.E inv0 M0 l2l0 c3 c4
  red : Ef64P1RedInst V inv M l2l
  tab : p1TabOK V.T = true

/-! ## The polynomial -/

/-- The rounding error of `p = z·q`, `q = fma(z, fma(z, fma(z, C4, C3), 1/2), 1)`, on real
numbers: each hypothesis is one operation. -/
private theorem efP1Q_real {z c3 c4 a b q p : ℝ} (hz : |z| ≤ 13541 / 10 ^ 7)
    (h3 : |c3| ≤ 1 / 5) (h4 : |c4| ≤ 1 / 20)
    (ea : |a - (z * c4 + c3)| ≤ 1 / 9007199254740992 * |z * c4 + c3| + 1 / 2 ^ 200)
    (eb : |b - (z * a + 1 / 2)| ≤ 1 / 9007199254740992 * |z * a + 1 / 2| + 1 / 2 ^ 200)
    (eq : |q - (z * b + 1)| ≤ 1 / 9007199254740992 * |z * b + 1| + 1 / 2 ^ 200)
    (ep : |p - z * q| ≤ 1 / 9007199254740992 * |z * q| + 1 / 2 ^ 200) :
    |p - z * (1 + 1 / 2 * z + c3 * z ^ 2 + c4 * z ^ 3)| ≤ 1 / 2 ^ 60 := by
  -- a
  have hA : |z * c4 + c3| ≤ 13541 / 10 ^ 7 * (1 / 20) + 1 / 5 :=
    (abs_add_le _ _).trans (add_le_add (pm hz h4) h3)
  have ea' : |a - (z * c4 + c3)| ≤ 1 / 2 ^ 55 := by
    have := mul_le_mul_of_nonneg_left hA (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
    linarith only [ea, this]
  have ha : |a| ≤ 1 / 4 := by have := abs_le_of_sub ea'; linarith only [this, hA]
  -- b
  have hB : |z * a + 1 / 2| ≤ 13541 / 10 ^ 7 * (1 / 4) + 1 / 2 :=
    (abs_add_le _ _).trans (add_le_add (pm hz ha) (by norm_num))
  have eb' : |b - (z * a + 1 / 2)| ≤ 1 / 2 ^ 53 := by
    have := mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
    linarith only [eb, this]
  have hb : |b| ≤ 51 / 100 := by have := abs_le_of_sub eb'; linarith only [this, hB]
  -- q
  have hQ : |z * b + 1| ≤ 13541 / 10 ^ 7 * (51 / 100) + 1 :=
    (abs_add_le _ _).trans (add_le_add (pm hz hb) (by norm_num))
  have eq' : |q - (z * b + 1)| ≤ 1001 / 1000 / 2 ^ 53 := by
    have := mul_le_mul_of_nonneg_left hQ (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
    linarith only [eq, this]
  have hq : |q| ≤ 1001 / 1000 := by have := abs_le_of_sub eq'; linarith only [this, hQ]
  -- p
  have hP : |z * q| ≤ 13541 / 10 ^ 7 * (1001 / 1000) := pm hz hq
  have ep' : |p - z * q| ≤ 136 / 100000 / 2 ^ 53 := by
    have := mul_le_mul_of_nonneg_left hP (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
    linarith only [ep, this]
  -- the chain
  have m1 := pm hz ea'
  have eB : |b - (z * (z * c4 + c3) + 1 / 2)| ≤ 1 / 2 ^ 53 + 13541 / 10 ^ 7 * (1 / 2 ^ 55) := by
    have e : b - (z * (z * c4 + c3) + 1 / 2) = (b - (z * a + 1 / 2)) + z * (a - (z * c4 + c3)) := by
      ring
    rw [e]; exact (abs_add_le _ _).trans (add_le_add eb' m1)
  have m2 := pm hz eB
  have eQ : |q - (z * (z * (z * c4 + c3) + 1 / 2) + 1)| ≤
      1001 / 1000 / 2 ^ 53 + 13541 / 10 ^ 7 * (1 / 2 ^ 53 + 13541 / 10 ^ 7 * (1 / 2 ^ 55)) := by
    have e : q - (z * (z * (z * c4 + c3) + 1 / 2) + 1) =
        (q - (z * b + 1)) + z * (b - (z * (z * c4 + c3) + 1 / 2)) := by ring
    rw [e]; exact (abs_add_le _ _).trans (add_le_add eq' m2)
  have m3 := pm hz eQ
  have e : p - z * (1 + 1 / 2 * z + c3 * z ^ 2 + c4 * z ^ 3) =
      (p - z * q) + z * (q - (z * (z * (z * c4 + c3) + 1 / 2) + 1)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith only [ep', m3]

/-- **The approximation**: `z·(1 + z/2 + c3·z² + c4·z³)` against `e^z - 1`. -/
theorem efP1Approx {z c3 c4 : ℝ} (hz : |z| ≤ 13541 / 10 ^ 7) (h3 : |c3 - 1 / 6| ≤ 1 / 2 ^ 50)
    (h4 : |c4 - 1 / 24| ≤ 1 / 2 ^ 50) :
    |z * (1 + 1 / 2 * z + c3 * z ^ 2 + c4 * z ^ 3) - (Real.exp z - 1)| ≤ 44 / 2 ^ 60 := by
  have hT := Mathri.Real.exp_taylor5 (t := z) (hz.trans (by norm_num))
  have p3 : |z| ^ 3 ≤ (13541 / 10 ^ 7) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hz 3
  have p4 : |z| ^ 4 ≤ (13541 / 10 ^ 7) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) hz 4
  have p5 : |z| ^ 5 ≤ (13541 / 10 ^ 7) ^ 5 := pow_le_pow_left₀ (abs_nonneg _) hz 5
  have p6 : |z| ^ 6 ≤ (13541 / 10 ^ 7) ^ 6 := pow_le_pow_left₀ (abs_nonneg _) hz 6
  have t3 : |z ^ 3 * (c3 - 1 / 6)| ≤ (13541 / 10 ^ 7) ^ 3 * (1 / 2 ^ 50) := by
    rw [abs_mul, abs_pow]; exact mul_le_mul p3 h3 (abs_nonneg _) (by positivity)
  have t4 : |z ^ 4 * (c4 - 1 / 24)| ≤ (13541 / 10 ^ 7) ^ 4 * (1 / 2 ^ 50) := by
    rw [abs_mul, abs_pow]; exact mul_le_mul p4 h4 (abs_nonneg _) (by positivity)
  have t5 : |z ^ 5 / 120| ≤ (13541 / 10 ^ 7) ^ 5 / 120 := by
    rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 120)]; linarith only [p5]
  have t6 : |z| ^ 6 * (7 / 4320) ≤ (13541 / 10 ^ 7) ^ 6 * (7 / 4320) := by linarith only [p6]
  have e : z * (1 + 1 / 2 * z + c3 * z ^ 2 + c4 * z ^ 3) - (Real.exp z - 1) =
      z ^ 3 * (c3 - 1 / 6) + z ^ 4 * (c4 - 1 / 24) - z ^ 5 / 120 -
        (Real.exp z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 + z ^ 5 / 120)) := by ring
  rw [e]
  have a1 := abs_sub (z ^ 3 * (c3 - 1 / 6) + z ^ 4 * (c4 - 1 / 24) - z ^ 5 / 120)
    (Real.exp z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 + z ^ 5 / 120))
  have a2 := abs_sub (z ^ 3 * (c3 - 1 / 6) + z ^ 4 * (c4 - 1 / 24)) (z ^ 5 / 120)
  have a3 := abs_add_le (z ^ 3 * (c3 - 1 / 6)) (z ^ 4 * (c4 - 1 / 24))
  have hn : (13541 / 10 ^ 7 : ℝ) ^ 3 * (1 / 2 ^ 50) + (13541 / 10 ^ 7) ^ 4 * (1 / 2 ^ 50) +
      (13541 / 10 ^ 7) ^ 5 / 120 + (13541 / 10 ^ 7) ^ 6 * (7 / 4320) ≤ 44 / 2 ^ 60 := by norm_num
  linarith only [a1, a2, a3, t3, t4, t5, t6, hT, hn]

/-- `e^z` against `e^zt` for `z` within `2^-63 + 2^-72` of a small `zt`. -/
theorem efP1_exp_near {z zt : ℝ} (hzt : |zt| ≤ 13540 / 10 ^ 7)
    (hd : |z - zt| ≤ 1 / 2 ^ 63 + 1 / 2 ^ 72) : |Real.exp z - Real.exp zt| ≤ 1 / 2 ^ 60 := by
  have h1 := Real.abs_exp_sub_one_le (x := zt) (hzt.trans (by norm_num))
  have hE : Real.exp zt ≤ 2 := by linarith only [(abs_le.1 h1).2, hzt]
  have h2 := Real.abs_exp_sub_one_le (x := z - zt) (hd.trans (by norm_num))
  have e : Real.exp z - Real.exp zt = Real.exp zt * (Real.exp (z - zt) - 1) := by
    rw [mul_sub, ← Real.exp_add]; ring_nf
  rw [e, abs_mul, abs_of_pos (Real.exp_pos _)]
  have := mul_le_mul hE h2 (abs_nonneg _) (by norm_num)
  linarith only [this, hd]

set_option maxHeartbeats 1000000 in
/-- **The polynomial**: `p = z·q` against `e^zt - 1`. -/
private theorem efP1Q_round {E : E64eWords} {inv0 : ℚ} {M0 : ℕ} {l2l0 c3 c4 : ℚ}
    (hI : Ef64Inst E inv0 M0 l2l0 c3 c4) {z : Binary64} (hzf : Fin64 z)
    (hz : |val z| ≤ 13541 / 10 ^ 7) {zt : ℝ} (hzt : |zt| ≤ 13540 / 10 ^ 7)
    (hd : |val z - zt| ≤ 1 / 2 ^ 63 + 1 / 2 ^ 97) :
    Fin64 (z * efP1Q E z) ∧ |val (z * efP1Q E z) - (Real.exp zt - 1)| ≤ 3 / 2 ^ 56 := by
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨d2, d3⟩, d4⟩ := hdec
  obtain ⟨f2, v2⟩ := of_decodes d2
  obtain ⟨f3, v3⟩ := of_decodes d3
  obtain ⟨f4, v4⟩ := of_decodes d4
  obtain ⟨f1, v1⟩ := wOne64_spec
  push_cast at v2
  have r3 : |(c3 : ℝ) - 1 / 6| ≤ 1 / 2 ^ 50 := by
    have := (Rat.cast_le (K := ℝ)).2 hI.c3; push_cast at this; exact this
  have r4 : |(c4 : ℝ) - 1 / 24| ≤ 1 / 2 ^ 50 := by
    have := (Rat.cast_le (K := ℝ)).2 hI.c4; push_cast at this; exact this
  have a3 : |(c3 : ℝ)| ≤ 1 / 5 := by have := abs_le_of_sub r3; norm_num at this ⊢; linarith only [this]
  have a4 : |(c4 : ℝ)| ≤ 1 / 20 := by have := abs_le_of_sub r4; norm_num at this ⊢; linarith only [this]
  have b1 : |val (d64 wOne64)| ≤ 1 := by rw [v1]; norm_num
  have b2 : |val (d64 E.wC2)| ≤ 1 / 2 := by rw [v2]; norm_num
  have b3 : |val (d64 E.wC3)| ≤ 1 / 5 := by rw [v3]; exact a3
  have b4 : |val (d64 E.wC4)| ≤ 1 / 20 := by rw [v4]; exact a4
  have hz1 : |val z| ≤ 1 := hz.trans (by norm_num)
  obtain ⟨ga, ea, aa⟩ := rn_fma hzf f4 f3 hz1 b4 b3 (by norm_num)
  obtain ⟨gb, eb, ab⟩ := rn_fma hzf ga f2 hz1 aa b2 (by norm_num)
  obtain ⟨gq, eq, aq⟩ := rn_fma hzf gb f1 hz1 ab b1 (by norm_num)
  obtain ⟨gp, ep, -⟩ := rn_mul hzf gq hz1 aq (by norm_num)
  rw [v4, v3] at ea; rw [v2] at eb; rw [v1] at eq
  have hR : |val (z * efP1Q E z) -
      val z * (1 + 1 / 2 * val z + c3 * val z ^ 2 + c4 * val z ^ 3)| ≤ 1 / 2 ^ 60 :=
    efP1Q_real hz a3 a4 (weaken_η ea) (weaken_η eb) (weaken_η eq) (weaken_η ep)
  have hA := efP1Approx hz r3 r4
  have hN := efP1_exp_near hzt (hd.trans (by norm_num))
  refine ⟨gp, ?_⟩
  have e : val (z * efP1Q E z) - (Real.exp zt - 1) =
      (val (z * efP1Q E z) - val z * (1 + 1 / 2 * val z + c3 * val z ^ 2 + c4 * val z ^ 3)) +
        (val z * (1 + 1 / 2 * val z + c3 * val z ^ 2 + c4 * val z ^ 3) - (Real.exp (val z) - 1)) +
        (Real.exp (val z) - Real.exp zt) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  linarith only [hR, hA, hN]

/-! ## The fast path -/

set_option maxHeartbeats 1000000 in
/-- **The fast path** is within 2 ulp of `e^x` on finite `|x| < 700`. -/
theorem efP1Fast_spec {V : Ef64P1Words} {inv : ℚ} {M : ℕ} {l2l c3 c4 : ℚ}
    (hI : Ef64P1Inst V inv M l2l c3 c4) {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 700) :
    Fin64 (efP1Fast V x) ∧
      |val (efP1Fast V x) - Real.exp (val x)| ≤ 2 * ulp (Real.exp (val x)) := by
  obtain ⟨inv0, M0, l2l0, hI0⟩ := hI.p0
  obtain ⟨n, hn1, hn2, hzf, hzd, hzt, hmod⟩ := efP1_red hI.red hx hxa
  set s := ExecFloat.Binary.fma x (d64 V.wInv) (d64 wSH52) with hsd
  obtain ⟨k, j, hj, hn, hk1, hk2, ft, vt, h1, h2, h0, hTj⟩ :=
    p1T_spec hI.tab _ (toNatBits_lt64 s) n hn1 hn2 hmod
  set z := efP1Z V x s with hzd'
  set L := Real.log 2 with hLd
  have hL0 : 0 < L := Mathri.Real.log2_pos
  have hL1 : 6931 / 10000 < L := by have := Real.log_two_gt_d9; linarith only [this]
  set zt := val x - n * L / 256 with hztd
  have hz : |val z| ≤ 13541 / 10 ^ 7 := by
    have := abs_le_of_sub hzd; linarith only [this, hzt]
  obtain ⟨fp, hp⟩ := efP1Q_round hI0 hzf hz hzt hzd
  -- R = zt/log 2
  set R := zt / L with hRd
  have hRL : R * L = zt := by rw [hRd]; field_simp
  have h2R : (2 : ℝ) ^ R = Real.exp zt := by rw [Mathri.Real.two_rpow_eq, hRL]
  have hR : |R| ≤ 1 / 400 := by
    rw [hRd, abs_div, abs_of_pos hL0, div_le_iff₀ hL0]
    linarith only [hzt, hL1]
  rw [← h2R] at hp
  obtain ⟨fy, hy⟩ := p1Fin (by omega) (by omega) hj ft vt h1 h2 h0 hTj fp hR hp
  have hxe : (k : ℝ) + (j : ℝ) / 256 + R = val x / L := by
    have : (n : ℝ) = 256 * k + j := by rw [hn]; push_cast; ring
    rw [hRd, hztd, this]; field_simp; ring
  rw [hxe, ← Mathri.Real.exp_eq_two_rpow] at hy
  exact ⟨fy, hy⟩

end Mathri.Exp
