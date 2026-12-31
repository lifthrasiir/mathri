/-
The binary64 `asinh` program of every mode (`Mathri.Asinh.asmF`) is faithful in round-down,
round-up and round-toward-zero on `|x| < 2^25` (`asm_spec`): `x` below `2^-26`, and above,
`log(th + tl)` faithful against `log(a + √(1 + a²)) = asinh a` (`Mathri.Asinh.lnDDM_spec` on
`asmT_spec`), with the sign of `x` put back (`Mathri.F64.sp64_odd`).
-/
module

public import Mathri.Asinh.F64.AnyMode.AsinhFn
import Mathri.Asinh.F64.AnyMode.AsinhErr
import Mathri.Asinh.F64.AnyMode.AsinhSpec
import Mathri.Asinh.F64.AnyMode.LnDD
import Mathri.Asinh.F64.Core
import Mathri.Asinh.F64.Spec
import Mathri.Atan.F64.SpecWord
import Mathri.Exp2.F64.AnyMode.Poly
import Mathri.F64.Mode
import Mathri.F64.ModeDD
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Exp2 Mathri.Atan FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem b1023'' {x : ℝ} (h : |x| ≤ 2 ^ 200) : |x| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (by norm_num)

private theorem w52'' : (1 : ℝ) / 4503599627370496 = 1 / 2 ^ 52 := by norm_num

set_option maxHeartbeats 1000000 in
/-- **The reduction** in the mode `m`: `th + tl` within `T/2^94` of `T = a + √(1 + a²)`. -/
theorem asmT_spec (m : Mode) {a : Binary64} (fa : Fin64 a) (ha0 : 1 / 2 ^ 26 ≤ val a)
    (ha1 : val a ≤ 2 ^ 25) :
    Fin64 (asmT m a).1 ∧ Fin64 (asmT m a).2 ∧
      |val (asmT m a).2| ≤ val (asmT m a).1 / 2 ^ 47 ∧
      |val (asmT m a).1 + val (asmT m a).2 - (val a + √(1 + val a ^ 2))| ≤
        (val a + √(1 + val a ^ 2)) / 2 ^ 94 := by
  obtain ⟨fr, frl, hRA, hRq, hnew, hrl⟩ := asmR_spec m fa ha0 ha1
  rw [asmT_eq]
  set A := val a with hAd
  set R := val (asmR m a).1 with hRd
  set q := √(1 + A ^ 2) with hqd
  have hA : 0 < A := lt_of_lt_of_le (by norm_num) ha0
  have hq1 : 1 ≤ q := Real.one_le_sqrt.2 (by nlinarith only [hA])
  have hqA : q ≤ 1 + A := by
    rw [hqd, Real.sqrt_le_left (by linarith only [hA])]; nlinarith only [hA]
  obtain ⟨r1, r2⟩ := abs_le.1 hRq
  have hR26 : R ≤ 2 ^ 26 := by linarith only [r2, hqA, ha1, hq1]
  have hR0 : 0 < R := by linarith only [hRA, hA]
  -- `th`, `th - r`
  obtain ⟨fth, vth⟩ := addM_spec m fr fa (b1023'' (by
    rw [abs_of_pos (by linarith only [hR0, hA])]; linarith only [hR26, ha1]))
  have eth := weakM (show |val (ExecFloat.Binary.add (asmR m a).1 a m) - (R + A)| ≤
    2 * u * |R + A| + 2 * η by rw [vth]; exact roundAtM_err m _)
  rw [w52''] at eth
  have g := onGrid_neg (f2s_first_onGrid m (onGrid_val fr) (onGrid_val fa)
    (by rw [abs_of_pos hA, abs_of_pos hR0]; exact hRA)
    (by rw [abs_of_pos hR0]; exact le_trans (by norm_num) (ha0.trans hRA)))
  rw [← vth, neg_sub] at g
  have bth : |val (ExecFloat.Binary.add (asmR m a).1 a m)| ≤ 2 ^ 28 := by
    have := abs_le_of_sub eth
    rw [abs_of_pos (by linarith only [hR0, hA] : (0 : ℝ) < R + A)] at this
    linarith only [this, hR26, ha1]
  obtain ⟨fd, vd⟩ := subM_exact m fth fr (b1023'' (by
    have := abs_sub (val (ExecFloat.Binary.add (asmR m a).1 a m)) R
    rw [abs_of_pos hR0] at this; linarith only [this, bth, hR26])) g
  -- `tl0`, `tl`
  have bd : |A - (val (ExecFloat.Binary.add (asmR m a).1 a m) - R)| ≤ 2 ^ 30 := by
    have k1 := abs_sub A (val (ExecFloat.Binary.add (asmR m a).1 a m) - R)
    have k2 := abs_sub (val (ExecFloat.Binary.add (asmR m a).1 a m)) R
    rw [abs_of_pos hA] at k1; rw [abs_of_pos hR0] at k2
    linarith only [k1, k2, bth, hR26, ha1]
  obtain ⟨ft0, et0⟩ := subM_err m fa fd (b1023'' (by rw [vd]; exact bd.trans (by norm_num)))
  have et0' := weakM et0
  rw [w52'', vd] at et0'
  have bt0 : |val (ExecFloat.Binary.sub a
      (ExecFloat.Binary.sub (ExecFloat.Binary.add (asmR m a).1 a m) (asmR m a).1 m) m)| ≤ 2 ^ 31 :=
    by have := abs_le_of_sub et0'; linarith only [this, bd]
  have brl : |val (asmR m a).2| ≤ 1 := by linarith only [hrl, hq1, hqA, ha1]
  obtain ⟨ftl, etl⟩ := addM_err m ft0 frl (b1023'' (by
    have := abs_add_le (val (ExecFloat.Binary.sub a
      (ExecFloat.Binary.sub (ExecFloat.Binary.add (asmR m a).1 a m) (asmR m a).1 m) m))
      (val (asmR m a).2)
    linarith only [this, bt0, brl]))
  have etl' := weakM etl
  rw [w52''] at etl'
  obtain ⟨k1, k2, -⟩ := asm_t hA.le hq1 hRq hnew hrl eth et0' etl' le_rfl
  exact ⟨fth, ftl, k2, k1⟩

set_option maxHeartbeats 1000000 in
/-- **`asinh a`** in a directed mode, on a finite `2^-26 ≤ a ≤ 2^25`. -/
theorem asmSum_spec (quick : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true)
    (htab2 : l2mLhOK W.R W.Lh W.Ll = true) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) {a : Binary64} (fa : Fin64 a)
    (ha0 : 1 / 2 ^ 26 ≤ val a) (ha1 : val a ≤ 2 ^ 25) :
    Fin64 (asmSum quick m W a) ∧
      |val (asmSum quick m W a) - Real.arsinh (val a)| ≤ 2 ^ lnGrade quick * ulp (Real.arsinh (val a)) := by
  obtain ⟨fth, ftl, htl, ht⟩ := asmT_spec m fa ha0 ha1
  set A := val a
  set th := val (asmT m a).1
  set tl := val (asmT m a).2
  set T := A + √(1 + A ^ 2) with hTd
  have hA : 0 < A := lt_of_lt_of_le (by norm_num) ha0
  have hq1 : 1 ≤ √(1 + A ^ 2) := Real.one_le_sqrt.2 (by nlinarith only [hA])
  have hT1 : 1 + 1 / 2 ^ 26 ≤ T := by linarith only [hq1, ha0]
  obtain ⟨t1, t2⟩ := abs_le.1 ht
  obtain ⟨l1, l2⟩ := abs_le.1 htl
  have hth : 1 + 1 / 2 ^ 26 - 1 / 2 ^ 45 ≤ th := by
    by_contra h
    push Not at h
    have : th / 2 ^ 47 ≤ (1 + 1 / 2 ^ 26) / 2 ^ 47 := by
      apply div_le_div_of_nonneg_right _ (by norm_num); linarith only [h]
    have : T / 2 ^ 94 ≤ T / 2 ^ 60 :=
      div_le_div_of_nonneg_left (by linarith only [hT1]) (by norm_num) (by norm_num)
    linarith only [t1, l2, h, hT1, ‹th / 2 ^ 47 ≤ _›, this]
  have hLq : 1 / 2 ^ 27 ≤ Real.log th := by
    have k := Real.one_sub_inv_le_log_of_pos (lt_of_lt_of_le (by norm_num) hth)
    have : th⁻¹ ≤ (1 + 1 / 2 ^ 26 - 1 / 2 ^ 45)⁻¹ := inv_anti₀ (by norm_num) hth
    have e : (1 + 1 / 2 ^ 26 - 1 / 2 ^ 45 : ℝ)⁻¹ ≤ 1 - 1 / 2 ^ 27 := by norm_num
    linarith only [k, this, e]
  have hT90 : |th + tl - T| ≤ T / 2 ^ 90 := ht.trans
    (div_le_div_of_nonneg_left (by linarith only [hT1]) (by norm_num) (by norm_num))
  obtain ⟨fy, ey⟩ := lnDDM_sum quick hI hP htab2 hm fth ftl (by linarith only [hth]) htl hLq hT90
  exact ⟨fy, ey⟩

/-- **`asinh a`** in a directed mode, on a finite `2^-26 ≤ a ≤ 2^25`. -/
theorem asmK_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true)
    (htab2 : l2mLhOK W.R W.Lh W.Ll = true) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) {a : Binary64} (fa : Fin64 a)
    (ha0 : 1 / 2 ^ 26 ≤ val a) (ha1 : val a ≤ 2 ^ 25) :
    Fin64 (asmK m W a) ∧ |val (asmK m W a) - Real.arsinh (val a)| ≤ ulp (Real.arsinh (val a)) := by
  simpa only [asmSum, asmK, lnAddM, lnGrade, Bool.false_eq_true, ↓reduceIte, zpow_zero, one_mul] using
    asmSum_spec false hI hP htab2 hm fa ha0 ha1

set_option maxRecDepth 8000 in
/-- **Faithful in round-down, round-up and round-toward-zero** on `|x| < 2^25`. -/
theorem asm_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true)
    (htab2 : l2mLhOK W.R W.Lh W.Ll = true) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64} (hx : Fin64 x)
    (hw : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4180000000000000) :
    Fin64 (asmF m W x) ∧
      |val (asmF m W x) - Real.arsinh (val x)| ≤ ulp (Real.arsinh (val x)) := by
  unfold asmF
  rw [sp64_absW]
  split_ifs with h2
  · have := sp64_abs_le_of hx (c := 0x3e50000000000000) (by norm_num) h2
    rw [sp64_wa_as, max_eq_left (by norm_num)] at this
    have k := rel_ulp64 (asinh_tiny_real this)
    rw [zpow_zero, one_mul] at k
    exact ⟨hx, k⟩
  · have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    obtain ⟨fa, ta, va, -⟩ := sp64_abs hx hn
    rw [sp64_absW] at fa ta va
    have hk := asmK_spec hI hP htab2 hm fa
      (by rw [va, ← sp64_wa_as]; exact sp64_le (by norm_num) (by omega))
      (by rw [va, ← wa_big]; exact sp64_le hn hw.le)
    rw [va] at hk
    have := sp64_odd Real.arsinh_neg hx hn hk.1 hk.2
    rw [zpow_zero, one_mul] at this
    exact this

end Mathri.Asinh
