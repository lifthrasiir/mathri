/-
The fast kernel of the binary64 `exp10` (`Mathri.Exp10.e10Ker64`) against
`10^x = 2^(x·log2 10)`: for a finite binary64 `x` with `-1075 < x·log2 10 < 1024`, the kernel keeps
the promise of `exp2`'s kernels (`Mathri.Exp2.E64KerOK`) on `x·log2 10` (`e10Ker64_spec`), under the
obligations of an instance (`E10Inst64`): those of `exp2`'s tables, of the reduction's constants
(`E10RedInst64`), and the coefficients `c1 … c4` within `2^-52`, `2^-50`, `2^-50` and `2^-48` of
`log^i 10/i!`, checked against both ends of the enclosure of `log 10`.
-/
module

public import Mathri.Exp10.F64.Red
public import Mathri.Exp2.F64.Kernel
public import Mathri.Exp2.F64.Spec
import Mathri.Exp10.F64.Err
import Mathri.Exp2.F64.Err
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Exp10

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp (wSH52)

set_option exponentiation.threshold 2000

/-- The obligations of an instance. Of `exp2`'s instance only the tables are read. -/
structure E10Inst64 (E : E10Words) (inv : ℚ) (M : ℕ) (l2l c1 c2 c3 c4 : ℚ) : Prop where
  base : ∃ a1 a2 a3 a4 : ℚ, E64Inst E.W a1 a2 a3 a4
  red : E10RedInst64 E inv M l2l
  dec : (decodes E.wC1 c1 && decodes E.wC2 c2 && decodes E.wC3 c3 && decodes E.wC4 c4) = true
  c1 : ln10Hi - 1 / 2 ^ 52 ≤ c1 ∧ c1 ≤ ln10Lo + 1 / 2 ^ 52
  c2 : ln10Hi ^ 2 / 2 - 1 / 2 ^ 50 ≤ c2 ∧ c2 ≤ ln10Lo ^ 2 / 2 + 1 / 2 ^ 50
  c3 : ln10Hi ^ 3 / 6 - 1 / 2 ^ 50 ≤ c3 ∧ c3 ≤ ln10Lo ^ 3 / 6 + 1 / 2 ^ 50
  c4 : ln10Hi ^ 4 / 24 - 1 / 2 ^ 48 ≤ c4 ∧ c4 ≤ ln10Lo ^ 4 / 24 + 1 / 2 ^ 48

/-- A rational within `ε` of both `a^n/d` and `b^n/d` is within `ε` of `L^n/d` for `a ≤ L ≤ b`. -/
private theorem coeff_near {a b L c e : ℝ} {n : ℕ} {d : ℝ} (ha : 0 ≤ a) (hd : 0 < d)
    (hL1 : a ≤ L) (hL2 : L ≤ b) (h1 : b ^ n / d - e ≤ c) (h2 : c ≤ a ^ n / d + e) :
    |c - L ^ n / d| ≤ e := by
  have p1 : a ^ n ≤ L ^ n := pow_le_pow_left₀ ha hL1 n
  have p2 : L ^ n ≤ b ^ n := pow_le_pow_left₀ (ha.trans hL1) hL2 n
  have q1 : a ^ n / d ≤ L ^ n / d := div_le_div_of_nonneg_right p1 hd.le
  have q2 : L ^ n / d ≤ b ^ n / d := div_le_div_of_nonneg_right p2 hd.le
  rw [abs_le]; constructor
  · linarith only [h1, q2]
  · linarith only [h2, q1]

/-- The coefficients against `log 10`. -/
theorem e10_coeffs {c1 c2 c3 c4 : ℚ}
    (h1 : ln10Hi - 1 / 2 ^ 52 ≤ c1 ∧ c1 ≤ ln10Lo + 1 / 2 ^ 52)
    (h2 : ln10Hi ^ 2 / 2 - 1 / 2 ^ 50 ≤ c2 ∧ c2 ≤ ln10Lo ^ 2 / 2 + 1 / 2 ^ 50)
    (h3 : ln10Hi ^ 3 / 6 - 1 / 2 ^ 50 ≤ c3 ∧ c3 ≤ ln10Lo ^ 3 / 6 + 1 / 2 ^ 50)
    (h4 : ln10Hi ^ 4 / 24 - 1 / 2 ^ 48 ≤ c4 ∧ c4 ≤ ln10Lo ^ 4 / 24 + 1 / 2 ^ 48) :
    |(c1 : ℝ) - Real.log 10| ≤ 1 / 2 ^ 52 ∧
      |(c2 : ℝ) - Real.log 10 ^ 2 / 2| ≤ 1 / 2 ^ 50 ∧
      |(c3 : ℝ) - Real.log 10 ^ 3 / 6| ≤ 1 / 2 ^ 50 ∧
      |(c4 : ℝ) - Real.log 10 ^ 4 / 24| ≤ 1 / 2 ^ 48 := by
  obtain ⟨t1, t2⟩ := ln10_mem
  have ha : (0 : ℝ) ≤ ln10Lo := by unfold ln10Lo; norm_num
  have cast2 {q : ℚ} {a b : ℚ} (h : a ≤ q ∧ q ≤ b) : (a : ℝ) ≤ q ∧ (q : ℝ) ≤ b :=
    ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  obtain ⟨r1, r1'⟩ := cast2 h1
  obtain ⟨r2, r2'⟩ := cast2 h2
  obtain ⟨r3, r3'⟩ := cast2 h3
  obtain ⟨r4, r4'⟩ := cast2 h4
  push_cast at r1 r1' r2 r2' r3 r3' r4 r4'
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := coeff_near (n := 1) (d := 1) ha one_pos t1 t2 (by simpa using r1) (by simpa using r1')
    simpa using this
  · exact coeff_near ha (by norm_num) t1 t2 r2 r2'
  · exact coeff_near ha (by norm_num) t1 t2 r3 r3'
  · exact coeff_near ha (by norm_num) t1 t2 r4 r4'

set_option maxHeartbeats 1000000 in
/-- The polynomial `p = C1 + z·(C2 + z·(C3 + z·C4))`: finite, within `2.56·10^-16` of the exact one,
and `z` times that within `1.66·10^-20` of `10^zt - 1` for `zt` within `2^-68 + 2^-72` of `z`. -/
theorem e10Poly64 {E : E10Words} {c1 c2 c3 c4 : ℚ}
    (hdec : (decodes E.wC1 c1 && decodes E.wC2 c2 && decodes E.wC3 c3 && decodes E.wC4 c4) = true)
    (hc : |(c1 : ℝ) - Real.log 10| ≤ 1 / 2 ^ 52 ∧
      |(c2 : ℝ) - Real.log 10 ^ 2 / 2| ≤ 1 / 2 ^ 50 ∧
      |(c3 : ℝ) - Real.log 10 ^ 3 / 6| ≤ 1 / 2 ^ 50 ∧
      |(c4 : ℝ) - Real.log 10 ^ 4 / 24| ≤ 1 / 2 ^ 48)
    {z : Binary64} (hzf : Fin64 z) (hz : |val z| ≤ 3675 / 10 ^ 8) {zt : ℝ}
    (hzz : |val z - zt| ≤ 1 / 2 ^ 68 + 1 / 2 ^ 72) (hzt : |zt| ≤ 3675 / 10 ^ 8) :
    Fin64 (d64 E.wC1 + z * (d64 E.wC2 + z * (d64 E.wC3 + z * d64 E.wC4))) ∧
      |val (d64 E.wC1 + z * (d64 E.wC2 + z * (d64 E.wC3 + z * d64 E.wC4))) -
        (c1 + c2 * val z + c3 * val z ^ 2 + c4 * val z ^ 3)| ≤ 256 / 10 ^ 18 ∧
      |(c1 : ℝ) + c2 * val z + c3 * val z ^ 2 + c4 * val z ^ 3| ≤ 23027 / 10000 ∧
      |val z * (c1 + c2 * val z + c3 * val z ^ 2 + c4 * val z ^ 3) -
        ((10 : ℝ) ^ zt - 1)| ≤ 166 / 10 ^ 22 := by
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨⟨d1, d2⟩, d3⟩, d4⟩ := hdec
  obtain ⟨f1, v1⟩ := of_decodes d1
  obtain ⟨f2, v2⟩ := of_decodes d2
  obtain ⟨f3, v3⟩ := of_decodes d3
  obtain ⟨f4, v4⟩ := of_decodes d4
  obtain ⟨k1, k2, k3, k4⟩ := hc
  obtain ⟨t1, t2⟩ := ln10_mem
  have hL0 := log10_pos
  have hLh : Real.log 10 ≤ 230259 / 100000 := by
    have : (ln10Hi : ℝ) ≤ 230259 / 100000 := by unfold ln10Hi; norm_num
    linarith only [t2, this]
  have hLl : 23025 / 10000 ≤ Real.log 10 := by
    have : (23025 / 10000 : ℝ) ≤ ln10Lo := by unfold ln10Lo; norm_num
    linarith only [t1, this]
  have hL2 : Real.log 10 ^ 2 / 2 ≤ 265097 / 100000 := by
    have := pow_le_pow_left₀ hL0.le hLh 2; norm_num at this ⊢; linarith only [this]
  have hL3 : Real.log 10 ^ 3 / 6 ≤ 203472 / 100000 := by
    have := pow_le_pow_left₀ hL0.le hLh 3; norm_num at this ⊢; linarith only [this]
  have hL4 : Real.log 10 ^ 4 / 24 ≤ 117129 / 100000 := by
    have := pow_le_pow_left₀ hL0.le hLh 4; norm_num at this ⊢; linarith only [this]
  have p2 : 0 ≤ Real.log 10 ^ 2 / 2 := by positivity
  have p3 : 0 ≤ Real.log 10 ^ 3 / 6 := by positivity
  have p4 : 0 ≤ Real.log 10 ^ 4 / 24 := by positivity
  have b1 : |val (d64 E.wC1)| ≤ 23026 / 10000 := by
    rw [v1, abs_le]; have := abs_le.1 k1
    constructor <;> linarith only [this.1, this.2, hLh, hLl]
  have b2 : |val (d64 E.wC2)| ≤ 2651 / 1000 := by
    rw [v2, abs_le]; have := abs_le.1 k2
    constructor <;> linarith only [this.1, this.2, hL2, p2]
  have b3 : |val (d64 E.wC3)| ≤ 2035 / 1000 := by
    rw [v3, abs_le]; have := abs_le.1 k3
    constructor <;> linarith only [this.1, this.2, hL3, p3]
  have b4 : |val (d64 E.wC4)| ≤ 1172 / 1000 := by
    rw [v4, abs_le]; have := abs_le.1 k4
    constructor <;> linarith only [this.1, this.2, hL4, p4]
  have hz1 : |val z| ≤ 1 := by linarith only [hz]
  obtain ⟨g4, e4, a4⟩ := rn_mul hzf f4 hz1 b4 (by norm_num)
  obtain ⟨g3, e3, a3⟩ := rn_add f3 g4 b3 a4 (by norm_num)
  obtain ⟨g2, e2, a2⟩ := rn_mul hzf g3 hz1 a3 (by norm_num)
  obtain ⟨g1, e1, a1⟩ := rn_add f2 g2 b2 a2 (by norm_num)
  obtain ⟨g0, e0, a0⟩ := rn_mul hzf g1 hz1 a1 (by norm_num)
  obtain ⟨gp, ep, -⟩ := rn_add f1 g0 b1 a0 (by norm_num)
  rw [v4] at e4 b4; rw [v3] at e3 b3; rw [v2] at e1 b2; rw [v1] at ep b1
  obtain ⟨hs, hsa⟩ := e10P_real hz b1 b2 b3 b4 (weaken_η e4) (weaken_η e3) (weaken_η e2)
    (weaken_η e1) (weaken_η e0) (weaken_η ep)
  have hLh' : Real.log 10 ≤ 23026 / 10000 := by linarith only [hLh]
  have hA := e10Approx hz (by rw [abs_of_pos hL0]; exact hLh') k1 k2 k3 k4
  have hE := e10_hE hzz hzt hL0 hLh' hA
  have e10 : (10 : ℝ) ^ zt = Real.exp (zt * Real.log 10) := by
    rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
  rw [e10]
  exact ⟨gp, hs, hsa, hE⟩

set_option maxHeartbeats 1000000 in
/-- The last operations: `tz = th·z`, `fl = fma(tz, p, tl)`, and the kernel's error. -/
private theorem e10Fl {th tl z p : Binary64} {T Pex Ez : ℝ} (fth : Fin64 th) (ftl : Fin64 tl)
    (fz : Fin64 z) (fp : Fin64 p) (h1 : 1 ≤ val th) (h2 : val th ≤ 2)
    (htl : |val tl| ≤ (1 + 2 * val th) / 2 ^ 53 + 1 / 2 ^ 100)
    (hH : |val th + val tl - T| ≤ 1 / 2 ^ 70) (hz : |val z| ≤ 3675 / 10 ^ 8)
    (hpp : |val p - Pex| ≤ 256 / 10 ^ 18) (hPa : |Pex| ≤ 23027 / 10000)
    (hE : |val z * Pex - Ez| ≤ 166 / 10 ^ 22) :
    Fin64 (ExecFloat.Binary.fma (th * z) p tl) ∧
      |val th + val (ExecFloat.Binary.fma (th * z) p tl) - T * (1 + Ez)| ≤
        44 / 2 ^ 69 * (T * (1 + Ez)) ∧
      |val (ExecFloat.Binary.fma (th * z) p tl)| ≤ T * (1 + Ez) / 2 ^ 12 := by
  have htha : |val th| ≤ 2 := by
    rw [abs_of_pos (show (0 : ℝ) < val th by linarith only [h1])]; exact h2
  have hz1 : |val z| ≤ 1 := by linarith only [hz]
  have hpa : |val p| ≤ 3 := by
    have := abs_le_of_sub hpp; linarith only [this, hPa]
  have htla : |val tl| ≤ 1 := by linarith only [htl, h2]
  obtain ⟨g1, e1, a1⟩ := rn_mul fth fz htha hz1 (by norm_num)
  have hm : |val (th * z) * val p + val tl| ≤ 5 * 3 + 1 := by
    refine (abs_add_le _ _).trans ?_
    have := pm a1 hpa; linarith only [this, htla]
  have g2 : Fin64 (ExecFloat.Binary.fma (th * z) p tl) := fma_fin g1 fp ftl (hm.trans (by
    rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]; norm_num))
  have e2 : |val (ExecFloat.Binary.fma (th * z) p tl) - (val (th * z) * val p + val tl)| ≤
      u * |val (th * z) * val p + val tl| + η := by
    rw [fma_val g2]; exact roundAt_err _
  obtain ⟨r1, r2⟩ := e10Main_real h1 htl hH hz hpp hPa hE (weaken_η e1) (weaken_η e2)
  exact ⟨g2, r1, r2⟩

set_option maxHeartbeats 1000000 in
/-- **The kernel** keeps the promise of `exp2`'s kernels on `x·log2 10`. -/
theorem e10Ker64_spec {E : E10Words} {inv : ℚ} {M : ℕ} {l2l c1 c2 c3 c4 : ℚ}
    (hI : E10Inst64 E inv M l2l c1 c2 c3 c4) {x : Binary64} (hx : Fin64 x)
    (hlo : -1075 < val x * (Real.log 10 / Real.log 2))
    (hhi : val x * (Real.log 10 / Real.log 2) < 1024) :
    E64KerOK (val x * (Real.log 10 / Real.log 2)) (e10Ker64 E x) := by
  obtain ⟨a1, a2, a3, a4, hB⟩ := hI.base
  obtain ⟨k, hk1, hk2, hzf, hzz, hzt, hkY, hmod⟩ := e10_red64 hI.red hx hlo hhi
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
  set p := d64 E.wC1 + z * (d64 E.wC2 + z * (d64 E.wC3 + z * d64 E.wC4)) with hpd
  have hK : e10Ker64 E x = (th, ExecFloat.Binary.fma (th * z) p tl, sb) := by
    simp only [e10Ker64]; rw [t0, t0', t1, t1']
  rw [hK]
  obtain ⟨fth, ftl, h1, h2, htl, hH⟩ := e64Tab_prod hB hi0 hi1
  set zt := val x - k * (Real.log 2 / Real.log 10) / 4096 with hztd
  have hz : |val z| ≤ 3675 / 10 ^ 8 := by
    have := abs_le_of_sub hzz; linarith only [this, hzt]
  have hzt' : |zt| ≤ 3675 / 10 ^ 8 := by linarith only [hzt]
  obtain ⟨fp, hpp, hPa, hE⟩ := e10Poly64 hI.dec (e10_coeffs hI.c1 hI.c2 hI.c3 hI.c4) hzf hz
    (hzz.trans (by norm_num)) hzt'
  obtain ⟨ffl, hfl, hfla⟩ := e10Fl fth ftl hzf fp h1 h2 htl (hH.trans (by norm_num)) hz hpp hPa hE
  -- `x·log2 10 - ie = i0/64 + i1/4096 + zt·log2 10`, and `2^(zt·log2 10) = 10^zt`
  have hL0 : 0 < Real.log 2 := Mathri.Real.log2_pos
  have hT0 : 0 < Real.log 10 := log10_pos
  have hkr : (k : ℝ) = 4096 * ie + 64 * i0 + i1 := by rw [hk]; push_cast; ring
  have hX : val x * (Real.log 10 / Real.log 2) - ie =
      (i0 : ℝ) / 64 + (i1 : ℝ) / 4096 + zt * (Real.log 10 / Real.log 2) := by
    rw [hztd, hkr]; field_simp; ring
  have h2X : (2 : ℝ) ^ (val x * (Real.log 10 / Real.log 2) - ie) =
      (2 : ℝ) ^ ((i0 : ℝ) / 64) * (2 : ℝ) ^ ((i1 : ℝ) / 4096) * (1 + ((10 : ℝ) ^ zt - 1)) := by
    rw [hX, Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_add, ← exp10_eq_two_rpow zt]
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

end Mathri.Exp10
