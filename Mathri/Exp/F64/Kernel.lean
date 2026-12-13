/-
The fast kernel of the binary64 `exp` (`Mathri.Exp.efKer64`) against `e^x = 2^(x/log 2)`: for a
finite binary64 `x` with `-1075·log 2 < x < 1024·log 2`, the kernel keeps the promise of `exp2`'s
kernels (`Mathri.Exp2.E64KerOK`) on `x/log 2` (`efKer64_spec`), under the obligations of an instance
(`Ef64Inst`): those of `exp2`'s tables, of the reduction's constants, and the coefficients
`C2 = 1/2`, `C3 ≈ 1/6` and `C4 ≈ 1/24` within `2^-50`.
-/
module

public import Mathri.Exp.F64.Red
import Mathri.Exp.F64.Err
public import Mathri.Exp2.F64.Kernel
public import Mathri.Exp2.F64.Spec
import Mathri.Exp2.F64.Err
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Exp

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The obligations of an instance. Of `exp2`'s instance only the tables are read. -/
structure Ef64Inst (E : E64eWords) (inv : ℚ) (M : ℕ) (l2l c3 c4 : ℚ) : Prop where
  base : ∃ a1 a2 a3 a4 : ℚ, E64Inst E.W a1 a2 a3 a4
  red : Ef64RedInst E inv M l2l
  dec : (decodes E.wC2 (1 / 2) && decodes E.wC3 c3 && decodes E.wC4 c4) = true
  c3 : |c3 - 1 / 6| ≤ 1 / 2 ^ 50
  c4 : |c4 - 1 / 24| ≤ 1 / 2 ^ 50

set_option maxHeartbeats 1000000 in
/-- The polynomial `q = z·(C2 + z·(C3 + z·C4))`: finite, within `2^-66` of the exact one, and that
within `3·2^-68` of `e^zt - 1` for `zt` within `2^-67 + 2^-72` of `z`. -/
theorem ef64Poly {E : E64eWords} {c3 c4 : ℚ}
    (hdec : (decodes E.wC2 (1 / 2) && decodes E.wC3 c3 && decodes E.wC4 c4) = true)
    (hc3 : |c3 - 1 / 6| ≤ 1 / 2 ^ 50) (hc4 : |c4 - 1 / 24| ≤ 1 / 2 ^ 50)
    {z : Binary64} (hzf : Fin64 z) (hz : |val z| ≤ 7 / 81920) {zt : ℝ}
    (hzz : |val z - zt| ≤ 1 / 2 ^ 67 + 1 / 2 ^ 72) (hzt : |zt| ≤ 1 / 8192) :
    Fin64 (z * (d64 E.wC2 + z * (d64 E.wC3 + z * d64 E.wC4))) ∧
      |val (z * (d64 E.wC2 + z * (d64 E.wC3 + z * d64 E.wC4))) -
        (1 / 2 * val z + c3 * val z ^ 2 + c4 * val z ^ 3)| ≤ 1 / 2 ^ 66 ∧
      |1 / 2 * val z + (c3 : ℝ) * val z ^ 2 + c4 * val z ^ 3| ≤ 1 / 20000 ∧
      |val z * (1 + (1 / 2 * val z + c3 * val z ^ 2 + c4 * val z ^ 3)) - (Real.exp zt - 1)| ≤
        3 / 2 ^ 68 := by
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨d2, d3⟩, d4⟩ := hdec
  obtain ⟨f2, v2⟩ := of_decodes d2
  obtain ⟨f3, v3⟩ := of_decodes d3
  obtain ⟨f4, v4⟩ := of_decodes d4
  push_cast at v2
  have r3 : |(c3 : ℝ) - 1 / 6| ≤ 1 / 2 ^ 50 := by
    have := (Rat.cast_le (K := ℝ)).2 hc3; push_cast at this; exact this
  have r4 : |(c4 : ℝ) - 1 / 24| ≤ 1 / 2 ^ 50 := by
    have := (Rat.cast_le (K := ℝ)).2 hc4; push_cast at this; exact this
  have b2 : |val (d64 E.wC2)| ≤ 1 / 2 := by rw [v2]; norm_num
  have b3 : |val (d64 E.wC3)| ≤ 17 / 100 := by
    rw [v3]; have := abs_le_of_sub r3; norm_num at this ⊢; linarith only [this]
  have b4 : |val (d64 E.wC4)| ≤ 1 / 20 := by
    rw [v4]; have := abs_le_of_sub r4; norm_num at this ⊢; linarith only [this]
  have hz1 : |val z| ≤ 1 := by linarith only [hz]
  obtain ⟨g4, e4, a4⟩ := rn_mul hzf f4 hz1 b4 (by norm_num)
  obtain ⟨g3, e3, a3⟩ := rn_add f3 g4 b3 a4 (by norm_num)
  obtain ⟨g2, e2, a2⟩ := rn_mul hzf g3 hz1 a3 (by norm_num)
  obtain ⟨g1, e1, a1⟩ := rn_add f2 g2 b2 a2 (by norm_num)
  obtain ⟨g0, e0, -⟩ := rn_mul hzf g1 hz1 a1 (by norm_num)
  have b3' := b3; have b4' := b4
  rw [v3] at b3'; rw [v4] at b4'
  rw [v4] at e4; rw [v3] at e3; rw [v2] at e1 b2
  obtain ⟨hs, hsa⟩ := ef64P_real hz b2 b3' b4' (weaken_η e4) (weaken_η e3) (weaken_η e2)
    (weaken_η e1) (weaken_η e0)
  exact ⟨g0, hs, hsa, ef64_hE hzz hzt (ef64Approx hz r3 r4)⟩

set_option maxHeartbeats 1000000 in
/-- The last operations: `tz = th·z`, `m = fma(tz, q, tz)`, `fl = m + tl`, and the kernel's error. -/
private theorem ef64Fl {th tl z q : Binary64} {T sex Ez : ℝ} (fth : Fin64 th) (ftl : Fin64 tl)
    (fz : Fin64 z) (fq : Fin64 q) (h1 : 1 ≤ val th) (h2 : val th ≤ 2)
    (htl : |val tl| ≤ (1 + 2 * val th) / 2 ^ 53 + 1 / 2 ^ 100)
    (hH : |val th + val tl - T| ≤ 1 / 2 ^ 70) (hz : |val z| ≤ 7 / 81920)
    (hss : |val q - sex| ≤ 1 / 2 ^ 66) (hsa : |sex| ≤ 1 / 20000)
    (hE : |val z * (1 + sex) - Ez| ≤ 3 / 2 ^ 68) :
    Fin64 (ExecFloat.Binary.fma (th * z) q (th * z) + tl) ∧
      |val th + val (ExecFloat.Binary.fma (th * z) q (th * z) + tl) - T * (1 + Ez)| ≤
        44 / 2 ^ 69 * (T * (1 + Ez)) ∧
      |val (ExecFloat.Binary.fma (th * z) q (th * z) + tl)| ≤ T * (1 + Ez) / 2 ^ 12 := by
  have htha : |val th| ≤ 2 := by
    rw [abs_of_pos (show (0 : ℝ) < val th by linarith only [h1])]; exact h2
  have hz1 : |val z| ≤ 1 := by linarith only [hz]
  have hqa : |val q| ≤ 1 := by
    have := abs_le_of_sub hss; linarith only [this, hsa]
  have htla : |val tl| ≤ 1 := by linarith only [htl, h2]
  obtain ⟨g1, e1, a1⟩ := rn_mul fth fz htha hz1 (by norm_num)
  replace a1 : |val (th * z)| ≤ 5 := a1.trans (by norm_num)
  have hthz : |val th * val z| ≤ 1 / 4096 :=
    (pm htha hz).trans (by norm_num)
  have e1' : |val (th * z) - val th * val z| ≤ 1 / 2 ^ 66 + 1 / 2 ^ 200 := by
    rw [mul_val g1]; exact rnd_m12 hthz
  have hm : |val (th * z) * val q + val (th * z)| ≤ 5 * 2 + 5 := by
    refine (abs_add_le _ _).trans ?_
    have := pm a1 hqa; linarith only [this, a1]
  have g2 : Fin64 (ExecFloat.Binary.fma (th * z) q (th * z)) := fma_fin g1 fq g1 (hm.trans (by
    rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]; norm_num))
  have hm' : val (th * z) * val q + val (th * z) = val (th * z) * (1 + val q) := by ring
  have v2 : val (ExecFloat.Binary.fma (th * z) q (th * z)) =
      Model.roundAt fmt (val (th * z) * (1 + val q)) := by rw [fma_val g2, hm']
  have e2 : |val (ExecFloat.Binary.fma (th * z) q (th * z)) - val (th * z) * (1 + val q)| ≤
      1 / 9007199254740992 * |val (th * z) * (1 + val q)| + 1 / 2 ^ 200 := by
    rw [v2]; exact weaken_η (roundAt_err _)
  have e2' : |val (th * z) * (1 + val q)| ≤ 1 / 8192 →
      |val (ExecFloat.Binary.fma (th * z) q (th * z)) - val (th * z) * (1 + val q)| ≤
        1 / 2 ^ 67 + 1 / 2 ^ 200 := fun h => by rw [v2]; exact rnd_m13 h
  have a2 : |val (ExecFloat.Binary.fma (th * z) q (th * z))| ≤ 30 := by
    have := abs_le_of_sub e2
    have h3 : |val (th * z) * (1 + val q)| ≤ 5 * 2 := pm a1 ((abs_add_le _ _).trans (by
      rw [abs_one]; linarith only [hqa]))
    linarith only [this, h3]
  obtain ⟨g3, e3, -⟩ := rn_add g2 ftl a2 htla (by norm_num)
  have e3' : |val (ExecFloat.Binary.fma (th * z) q (th * z)) + val tl| ≤ 1 / 8192 →
      |val (ExecFloat.Binary.fma (th * z) q (th * z) + tl) -
        (val (ExecFloat.Binary.fma (th * z) q (th * z)) + val tl)| ≤ 1 / 2 ^ 67 + 1 / 2 ^ 200 :=
    fun h => by rw [add_val g3]; exact rnd_m13 h
  obtain ⟨r1, r2⟩ := ef64Main_real h1 htl hH hz hss hsa hE (weaken_η e1) e1' (e2.trans (by norm_num))
    (fun h => (e2' (by linarith only [h])).trans (by norm_num))
    (weaken_η e3) e3'
  exact ⟨g3, r1, r2⟩

set_option maxHeartbeats 1000000 in
/-- **The kernel** keeps the promise of `exp2`'s kernels on `x/log 2`. -/
theorem efKer64_spec {E : E64eWords} {inv : ℚ} {M : ℕ} {l2l c3 c4 : ℚ}
    (hI : Ef64Inst E inv M l2l c3 c4) {x : Binary64} (hx : Fin64 x)
    (hlo : -1075 * Real.log 2 < val x) (hhi : val x < 1024 * Real.log 2) :
    E64KerOK (val x / Real.log 2) (efKer64 E x) := by
  obtain ⟨a1, a2, a3, a4, hB⟩ := hI.base
  obtain ⟨k, hk1, hk2, hzf, hzz, hzt, hkY, hmod⟩ := ef64_red hI.red hx hlo hhi
  obtain ⟨ie, i0, i1, hi0, hi1, hk, hx0, hx1, hsc⟩ :=
    e64_bits _ (toNatBits_lt64 (x * d64 E.wInv + d64 wSH52)) k hk1 hk2 hmod
  obtain ⟨hl0, -, -⟩ := e64Tab_spec (by norm_num) hB.tab0
  obtain ⟨hl0', -, -⟩ := e64Tab_spec (by norm_num) hB.tab1
  obtain ⟨-, hl1, -⟩ := e64Tab_spec (by norm_num) hB.tab0
  obtain ⟨-, hl1', -⟩ := e64Tab_spec (by norm_num) hB.tab1
  set kd := x * d64 E.wInv + d64 wSH52 - d64 wSH52 with hkdd
  set z := ExecFloat.Binary.fma (-kd) (d64 E.wL2L) (ExecFloat.Binary.fma (-kd) (d64 E.wL2H) x)
    with hzd
  set sb := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (x * d64 E.wInv + d64 wSH52)) with hsbd
  have t0 : tabF E.W.T0h (sb >>> 6) = tabW E.W.T0h i0 := by unfold tabF; rw [hl0, hx0]
  have t0' : tabF E.W.T0l (sb >>> 6) = tabW E.W.T0l i0 := by unfold tabF; rw [hl1, hx0]
  have t1 : tabF E.W.T1h sb = tabW E.W.T1h i1 := by unfold tabF; rw [hl0', hx1]
  have t1' : tabF E.W.T1l sb = tabW E.W.T1l i1 := by unfold tabF; rw [hl1', hx1]
  set th := tabW E.W.T0h i0 * tabW E.W.T1h i1 with hthd
  set tl := e64TlF (tabW E.W.T0h i0) (tabW E.W.T0l i0) (tabW E.W.T1h i1) (tabW E.W.T1l i1)
    with htld
  set q := z * (d64 E.wC2 + z * (d64 E.wC3 + z * d64 E.wC4)) with hqd
  have hK : efKer64 E x = (th, ExecFloat.Binary.fma (th * z) q (th * z) + tl, sb) := by
    simp only [efKer64]; rw [t0, t0', t1, t1']
  rw [hK]
  obtain ⟨fth, ftl, h1, h2, htl, hH⟩ := e64Tab_prod hB hi0 hi1
  set zt := val x - k * Real.log 2 / 4096 with hztd
  have hz : |val z| ≤ 7 / 81920 := by
    have := abs_le_of_sub hzz; linarith only [this, hzt]
  have hzt' : |zt| ≤ 1 / 8192 := by linarith only [hzt]
  obtain ⟨fq, hss, hsa, hE⟩ := ef64Poly hI.dec hI.c3 hI.c4 hzf hz (hzz.trans (by norm_num)) hzt'
  obtain ⟨ffl, hfl, hfla⟩ := ef64Fl fth ftl hzf fq h1 h2 htl (hH.trans (by norm_num)) hz hss hsa hE
  -- `x/log 2 - ie = i0/64 + i1/4096 + zt/log 2`
  have hL0 : 0 < Real.log 2 := Mathri.Real.log2_pos
  have hkr : (k : ℝ) = 4096 * ie + 64 * i0 + i1 := by rw [hk]; push_cast; ring
  have hX : val x / Real.log 2 - ie = (i0 : ℝ) / 64 + (i1 : ℝ) / 4096 + zt / Real.log 2 := by
    rw [hztd, hkr]; field_simp; ring
  have h2X : (2 : ℝ) ^ (val x / Real.log 2 - ie) =
      (2 : ℝ) ^ ((i0 : ℝ) / 64) * (2 : ℝ) ^ ((i1 : ℝ) / 4096) * (1 + (Real.exp zt - 1)) := by
    rw [hX, Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_add, Mathri.Real.exp_eq_two_rpow zt]
    ring
  have hi0r : (i0 : ℝ) ≤ 63 := by exact_mod_cast (show i0 ≤ 63 by omega)
  have hi1r : (i1 : ℝ) ≤ 63 := by exact_mod_cast (show i1 ≤ 63 by omega)
  have hi0p : (0 : ℝ) ≤ i0 := Nat.cast_nonneg _
  have hi1p : (0 : ℝ) ≤ i1 := Nat.cast_nonneg _
  obtain ⟨hk3, hk4⟩ := abs_le.1 hkY
  refine ⟨ie, ?_, ?_, hsc, fth, ffl, ?_, ?_⟩
  · linarith only [hk3, hkr, hi0r, hi1r]
  · linarith only [hk4, hkr, hi0p, hi1p]
  · rw [h2X]; exact hfl
  · rw [h2X]; exact hfla

end Mathri.Exp
