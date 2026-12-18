/-
The kernel of `exp10_cr`'s fast path in the caller's mode (`Mathri.Exp10.a10Ker`): for a finite
binary64 `x` with `|x| < 307` and any mode `m`, the kernel returns `(th, fl, sb)` with `sb`
encoding `ie` in `[-1022, 1021]`, `1 ≤ th ≤ 2`, `|fl| ≤ th/2^12` and `th + fl` within
`27·th/2^66` of `10^x/2^ie = 2^(x·log2 10 - ie)` (`a10Ker_spec`).
-/
module

public import Mathri.Exp10.F64.CR.AnyFn
public import Mathri.Exp10.F64.Kernel
public import Mathri.F64.Directed
import Mathri.Exp.F64.CR.AnyKer
import Mathri.Exp10.F64.CR.AnyRed
import Mathri.Exp10.F64.CR.AnyErr
import Mathri.Exp2.F64.AnyMode.Poly
import Mathri.F64.Bits
import Mathri.F64.Err
public import Mathri.F64.Mode
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp10

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open Mathri.Exp (acTT acTab_prod acS acSB acZ)

set_option exponentiation.threshold 2000

set_option maxHeartbeats 1000000 in
/-- `log 10` and the coefficients' magnitudes. -/
private theorem a10_coeffs {c1 c2 c3 c4 : ℚ} (r1 : |(c1 : ℝ) - Real.log 10| ≤ 1 / 2 ^ 52)
    (r2 : |(c2 : ℝ) - Real.log 10 ^ 2 / 2| ≤ 1 / 2 ^ 50)
    (r3 : |(c3 : ℝ) - Real.log 10 ^ 3 / 6| ≤ 1 / 2 ^ 50)
    (r4 : |(c4 : ℝ) - Real.log 10 ^ 4 / 24| ≤ 1 / 2 ^ 48) :
    0 < Real.log 10 ∧ Real.log 10 ≤ 23026 / 10000 ∧ |Real.log 10| ≤ 23026 / 10000 ∧
      |(c1 : ℝ)| ≤ 23026 / 10000 ∧ |(c2 : ℝ)| ≤ 2651 / 1000 ∧ |(c3 : ℝ)| ≤ 2035 / 1000 ∧
      |(c4 : ℝ)| ≤ 1172 / 1000 := by
  obtain ⟨t1l, t2l⟩ := ln10_mem
  have hLlo : (23025 / 10000 : ℝ) ≤ Real.log 10 := by
    have : (23025 / 10000 : ℝ) ≤ ln10Lo := by unfold ln10Lo; norm_num
    linarith only [this, t1l]
  have hLhi : Real.log 10 ≤ 23026 / 10000 := by
    have : (ln10Hi : ℝ) ≤ 23026 / 10000 := by unfold ln10Hi; norm_num
    linarith only [this, t2l]
  have hL0 : 0 < Real.log 10 := log10_pos
  have hLa : |Real.log 10| ≤ 23026 / 10000 := by rw [abs_of_pos hL0]; exact hLhi
  -- coefficient magnitudes
  have hL2 : Real.log 10 ^ 2 ≤ (23026 / 10000) ^ 2 := pow_le_pow_left₀ hL0.le hLhi 2
  have hL3 : Real.log 10 ^ 3 ≤ (23026 / 10000) ^ 3 := pow_le_pow_left₀ hL0.le hLhi 3
  have hL4 : Real.log 10 ^ 4 ≤ (23026 / 10000) ^ 4 := pow_le_pow_left₀ hL0.le hLhi 4
  have hL2' : (23025 / 10000) ^ 2 ≤ Real.log 10 ^ 2 := pow_le_pow_left₀ (by norm_num) hLlo 2
  have hL3' : (23025 / 10000) ^ 3 ≤ Real.log 10 ^ 3 := pow_le_pow_left₀ (by norm_num) hLlo 3
  have hL4' : (23025 / 10000) ^ 4 ≤ Real.log 10 ^ 4 := pow_le_pow_left₀ (by norm_num) hLlo 4
  have hLhi' : Real.log 10 ≤ 230259 / 100000 := by
    have : (ln10Hi : ℝ) ≤ 230259 / 100000 := by unfold ln10Hi; norm_num
    linarith only [this, t2l]
  have q1 : |(c1 : ℝ)| ≤ 23026 / 10000 := by
    have := abs_le.1 r1; rw [abs_le]; constructor <;> norm_num at this ⊢ <;>
      linarith only [this.1, this.2, hLlo, hLhi']
  have q2 : |(c2 : ℝ)| ≤ 2651 / 1000 := by
    have := abs_le.1 r2; rw [abs_le]; constructor <;> norm_num at this hL2 hL2' ⊢ <;>
      linarith only [this.1, this.2, hL2, hL2']
  have q3 : |(c3 : ℝ)| ≤ 2035 / 1000 := by
    have := abs_le.1 r3; rw [abs_le]; constructor <;> norm_num at this hL3 hL3' ⊢ <;>
      linarith only [this.1, this.2, hL3, hL3']
  have q4 : |(c4 : ℝ)| ≤ 1172 / 1000 := by
    have := abs_le.1 r4; rw [abs_le]; constructor <;> norm_num at this hL4 hL4' ⊢ <;>
      linarith only [this.1, this.2, hL4, hL4']
  exact ⟨hL0, hLhi, hLa, q1, q2, q3, q4⟩

set_option maxHeartbeats 1000000 in
/-- **The kernel in any mode.** -/
theorem a10Ker_spec {E : E10Words} {inv : ℚ} {M : ℕ} {l2l c1 c2 c3 c4 : ℚ}
    (hI : E10Inst64 E inv M l2l c1 c2 c3 c4) (m : Mode) {x : Binary64} (hx : Fin64 x)
    (hxa : |val x| < 307) :
    ∃ ie : ℤ, -1022 ≤ ie ∧ ie ≤ 1021 ∧
      ((a10Ker E m x).2.2 >>> 12) <<< 52 = BitVec.ofInt 64 (ie * 2 ^ 52) ∧
      Fin64 (a10Ker E m x).1 ∧ Fin64 (a10Ker E m x).2.1 ∧
      1 ≤ val (a10Ker E m x).1 ∧ val (a10Ker E m x).1 ≤ 2 ∧
      |val (a10Ker E m x).2.1| ≤ val (a10Ker E m x).1 / 2 ^ 12 ∧
      |val (a10Ker E m x).1 + val (a10Ker E m x).2.1 -
          (2 : ℝ) ^ (val x * (Real.log 10 / Real.log 2) - ie)| ≤
        27 * val (a10Ker E m x).1 / 2 ^ 66 := by
  obtain ⟨a1, a2, a3, a4, hB⟩ := hI.base
  obtain ⟨k, hk1, hk2, hmod, hzf, hzz, hzt⟩ := a10Red_spec hI.red m hx hxa
  obtain ⟨ie, i0, i1, hi0, hi1, hk, hx0, hx1, hsc⟩ :=
    e64_bits _ (toNatBits_lt64 (acS (a10E E) m x)) k hk1 hk2 hmod
  obtain ⟨hl0, -, -⟩ := e64Tab_spec (by norm_num) hB.tab0
  obtain ⟨hl0', -, -⟩ := e64Tab_spec (by norm_num) hB.tab1
  obtain ⟨-, hl1, -⟩ := e64Tab_spec (by norm_num) hB.tab0
  obtain ⟨-, hl1', -⟩ := e64Tab_spec (by norm_num) hB.tab1
  have t0 : tabF E.W.T0h (acSB (a10E E) m x >>> 6) = tabW E.W.T0h i0 := by
    unfold tabF acSB; rw [hl0, hx0]
  have t0' : tabF E.W.T0l (acSB (a10E E) m x >>> 6) = tabW E.W.T0l i0 := by
    unfold tabF acSB; rw [hl1, hx0]
  have t1 : tabF E.W.T1h (acSB (a10E E) m x) = tabW E.W.T1h i1 := by
    unfold tabF acSB; rw [hl0', hx1]
  have t1' : tabF E.W.T1l (acSB (a10E E) m x) = tabW E.W.T1l i1 := by
    unfold tabF acSB; rw [hl1', hx1]
  set tt := acTT m (tabW E.W.T0h i0) (tabW E.W.T0l i0) (tabW E.W.T1h i1) (tabW E.W.T1l i1)
    with httd
  set z := acZ (a10E E) m x with hzd
  have hK : a10Ker E m x = (tt.1, a10Fl m tt.1 tt.2 z (a10P E m z), acSB (a10E E) m x) := by
    simp only [a10Ker]; rw [t0, t0', t1, t1']
  rw [hK]
  obtain ⟨fth, ftl, h1, h2, htl, hH⟩ := acTab_prod hB m hi0 hi1
  rw [← httd] at fth ftl h1 h2 htl hH
  set th := tt.1
  set tl := tt.2
  set zt := val x - k * (Real.log 2 / Real.log 10) / 4096 with hztd
  have hz : |val z| ≤ 1 / 13590 := by
    have := abs_le_of_sub hzz; linarith only [this, hzt]
  -- the polynomial
  obtain ⟨r1, r2, r3, r4⟩ := e10_coeffs hI.c1 hI.c2 hI.c3 hI.c4
  obtain ⟨hL0, hLhi, hLa, q1, q2, q3, q4⟩ := a10_coeffs r1 r2 r3 r4
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨⟨d1, d2⟩, d3⟩, d4⟩ := hdec
  obtain ⟨f1, v1⟩ := of_decodes d1
  obtain ⟨f2, v2⟩ := of_decodes d2
  obtain ⟨f3, v3⟩ := of_decodes d3
  obtain ⟨f4, v4⟩ := of_decodes d4
  have b1 : |val (d64 E.wC1)| ≤ 3 := by rw [v1]; linarith only [q1]
  have b2 : |val (d64 E.wC2)| ≤ 3 := by rw [v2]; linarith only [q2]
  have b3 : |val (d64 E.wC3)| ≤ 3 := by rw [v3]; linarith only [q3]
  have b4 : |val (d64 E.wC4)| ≤ 3 := by rw [v4]; linarith only [q4]
  have hz1 : |val z| ≤ 1 := by linarith only [hz]
  obtain ⟨g4, e4, a4'⟩ := rm_fma m hzf f4 f3 hz1 b4 b3 (by norm_num)
  obtain ⟨g2, e2, a2'⟩ := rm_fma m hzf g4 f2 hz1 a4' b2 (by norm_num)
  obtain ⟨gp, ep, -⟩ := rm_fma m hzf g2 f1 hz1 a2' b1 (by norm_num)
  have a2b : |val (ExecFloat.Binary.fma z (ExecFloat.Binary.fma z (d64 E.wC4) (d64 E.wC3) m)
      (d64 E.wC2) m)| ≤ 2 * (1 * (2 * (1 * 3 + 3) + 1) + 3) + 1 := a2'
  rw [v4, v3] at e4
  rw [v2] at e2
  rw [v1] at ep
  have hpd : a10P E m z = ExecFloat.Binary.fma z (ExecFloat.Binary.fma z
      (ExecFloat.Binary.fma z (d64 E.wC4) (d64 E.wC3) m) (d64 E.wC2) m) (d64 E.wC1) m := rfl
  rw [← hpd] at gp ep
  obtain ⟨hPP, hPa⟩ := a10P_real hz q1 q2 q3 q4 (weakM e4) (weakM e2) (weakM ep)
  have hE := a10Approx hz hLa r1 r2 r3 r4
  -- the last operations
  have htha : |val th| ≤ 2 := by rw [abs_of_pos (by linarith only [h1])]; exact h2
  have hPb : |val (a10P E m z)| ≤ 3 := by
    have := abs_le_of_sub hPP; linarith only [this, hPa]
  have htla : |val tl| ≤ 1 := by
    have : (2 + val th) / 2 ^ 52 + 1 / 2 ^ 98 ≤ 1 := by
      rw [div_add_div _ _ (by norm_num) (by norm_num), div_le_one (by norm_num)]
      linarith only [h2]
    linarith only [htl, this]
  obtain ⟨gtz, etz, atz⟩ := rm_mul m fth hzf htha hz1 (by norm_num)
  obtain ⟨gfl, efl, -⟩ := rm_fma m gtz gp ftl atz hPb htla (by norm_num)
  have hfl : a10Fl m th tl z (a10P E m z) = ExecFloat.Binary.fma
      (ExecFloat.Binary.mul th z m) (a10P E m z) tl m := rfl
  rw [← hfl] at gfl efl
  have hzt' : |zt| ≤ 1 / 13600 := hzt
  obtain ⟨hm1, hm2⟩ := a10Main_real h1 htl hH hz hzz hzt' hL0 hLhi hPP hPa hE (weakM etz)
    (weakM efl)
  -- `x·log2 10 - ie = i0/64 + i1/4096 + zt·log2 10`, and `2^(zt·log2 10) = e^(zt·log 10)`
  have hL20 : 0 < Real.log 2 := Mathri.Real.log2_pos
  have hkr : (k : ℝ) = 4096 * ie + 64 * i0 + i1 := by rw [hk]; push_cast; ring
  have hX : val x * (Real.log 10 / Real.log 2) - ie =
      (i0 : ℝ) / 64 + (i1 : ℝ) / 4096 + zt * (Real.log 10 / Real.log 2) := by
    rw [hztd, hkr]; field_simp; ring
  have h2X : (2 : ℝ) ^ (val x * (Real.log 10 / Real.log 2) - ie) =
      (2 : ℝ) ^ ((i0 : ℝ) / 64) * (2 : ℝ) ^ ((i1 : ℝ) / 4096) * Real.exp (zt * Real.log 10) := by
    have e10 : (10 : ℝ) ^ zt = Real.exp (zt * Real.log 10) := by
      rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
    rw [hX, Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_add, ← exp10_eq_two_rpow zt, e10]
  have hi0r : (i0 : ℝ) ≤ 63 := by exact_mod_cast (show i0 ≤ 63 by omega)
  have hi1r : (i1 : ℝ) ≤ 63 := by exact_mod_cast (show i1 ≤ 63 by omega)
  have hi0p : (0 : ℝ) ≤ i0 := Nat.cast_nonneg _
  have hi1p : (0 : ℝ) ≤ i1 := Nat.cast_nonneg _
  obtain ⟨g1, g2'⟩ := log2_10_mem
  have hzt2 : |zt * (Real.log 10 / Real.log 2)| ≤ 1 / 4000 := by
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < Real.log 10 / Real.log 2 by linarith only [g1])]
    have := mul_le_mul hzt' g2'.le (by linarith only [g1]) (by norm_num)
    linarith only [this]
  obtain ⟨hz3, hz4⟩ := abs_le.1 hzt2
  have hXa : |val x * (Real.log 10 / Real.log 2)| ≤ 10199 / 10 := by
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < Real.log 10 / Real.log 2 by linarith only [g1])]
    have := mul_le_mul hxa.le g2'.le (by linarith only [g1]) (by norm_num)
    linarith only [this]
  obtain ⟨hXa1, hXa2⟩ := abs_le.1 hXa
  refine ⟨ie, ?_, ?_, hsc, fth, gfl, h1, h2, hm2, ?_⟩
  · have : (-1023 : ℝ) < ie := by linarith only [hX, hXa1, hi0r, hi1r, hz4]
    have : (-1023 : ℤ) < ie := by exact_mod_cast this
    omega
  · have : (ie : ℝ) < 1022 := by linarith only [hX, hXa2, hi0p, hi1p, hz3]
    have : ie < (1022 : ℤ) := by exact_mod_cast this
    omega
  · rw [h2X]; exact hm1

end Mathri.Exp10
