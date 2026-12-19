/-
The binary64 `acosh` program of every mode (`Mathri.Asinh.acmF`) in round-down, round-up and
round-toward-zero, on `|x| < 2^25`: faithful on `x ≥ 1` (`acm_spec`): `+0` at `1`, and above,
`log(th + tl)` faithful against `log(x + √(x² - 1)) = acosh x` (`Mathri.Asinh.lnDDM_spec` on
`acmT_spec`); a NaN below `1` (`acm_nan`).
-/
module

public import Mathri.Asinh.F64.AnyMode.AcoshFn
import Mathri.Asinh.F64.AnyMode.AcoshErr
import Mathri.Asinh.F64.AnyMode.AcoshSpec
import Mathri.Asinh.F64.AnyMode.LnDD
import Mathri.Asinh.F64.AcoshRedSpec
import Mathri.Asinh.F64.AcoshSpec
import Mathri.Asinh.F64.RedSpec
import Mathri.Asinh.F64.Shell
import Mathri.Asinh.F64.Spec
import Mathri.Exp2.F64.AnyMode.Poly
import Mathri.F64.Mode
import Mathri.F64.ModeDD
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Exp2 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem b1023'' {x : ℝ} (h : |x| ≤ 2 ^ 200) : |x| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (by norm_num)

private theorem w52'' : (1 : ℝ) / 4503599627370496 = 1 / 2 ^ 52 := by norm_num

set_option maxHeartbeats 1000000 in
/-- **The reduction** in the mode `m`: `th + tl` within `T/2^94` of `T = x + √(x² - 1)`. -/
theorem acmT_spec (m : Mode) {x : Binary64} (fx : Fin64 x) (hx0 : 1 + 1 / 2 ^ 52 ≤ val x)
    (hx1 : val x ≤ 2 ^ 25) :
    Fin64 (acmT m x).1 ∧ Fin64 (acmT m x).2 ∧
      |val (acmT m x).2| ≤ val (acmT m x).1 / 2 ^ 47 ∧
      |val (acmT m x).1 + val (acmT m x).2 - (val x + √(val x ^ 2 - 1))| ≤
        (val x + √(val x ^ 2 - 1)) / 2 ^ 94 := by
  obtain ⟨f1, v1⟩ := w1_spec
  set X := val x with hXd
  have hX1 : 1 ≤ X := by linarith only [hx0]
  obtain ⟨fu, vu⟩ := subM_exact m fx f1 (b1023'' (by
    rw [v1, abs_of_nonneg (by linarith only [hX1])]; linarith only [hx1]))
    (by rw [v1]; exact sub1_exact fx hX1 (by linarith only [hx1]))
  rw [v1] at vu
  obtain ⟨fr, frl, hRX, hRq, hnew, hrl⟩ := acmU_spec m fu (by rw [vu]; linarith only [hx0])
    (by rw [vu]; linarith only [hx1]) (by rw [vu, sub_add_cancel]; exact onGrid_val fx)
  rw [vu, sub_add_cancel] at hRX
  have eq : √(2 * val (ExecFloat.Binary.sub x (d64 wOne64) m) +
      val (ExecFloat.Binary.sub x (d64 wOne64) m) ^ 2) = √(X ^ 2 - 1) := by
    rw [vu]; congr 1; ring
  rw [eq] at hRq hnew hrl
  unfold acmT
  rw [acmR_eq]
  dsimp only
  set R := val (acmU m (ExecFloat.Binary.sub x (d64 wOne64) m)).1 with hRd
  set q := √(X ^ 2 - 1) with hqd
  have hq : 1 / 2 ^ 26 ≤ q := by
    rw [hqd]; apply Real.le_sqrt_of_sq_le
    nlinarith only [hx0]
  have hq0 : 0 < q := lt_of_lt_of_le (by norm_num) hq
  obtain ⟨r1, r2⟩ := abs_le.1 hRq
  have hR0 : 0 < R := by linarith only [r1, hq0]
  -- `th`, `th - x`
  obtain ⟨fth, vth⟩ := addM_spec m fx fr (b1023'' (by
    rw [abs_of_pos (by linarith only [hR0, hX1])]; linarith only [hRX, hx1]))
  have eth := weakM (show |val (ExecFloat.Binary.add x
      (acmU m (ExecFloat.Binary.sub x (d64 wOne64) m)).1 m) - (X + R)| ≤
    2 * u * |X + R| + 2 * η by rw [vth]; exact roundAtM_err m _)
  rw [w52''] at eth
  have g := onGrid_neg (f2s_first_onGrid m (onGrid_val fx) (onGrid_val fr)
    (by rw [abs_of_pos hR0, abs_of_pos (by linarith only [hX1])]; exact hRX)
    (by rw [abs_of_pos (by linarith only [hX1])]; exact le_trans (by norm_num) hX1))
  rw [← vth, neg_sub] at g
  have bth : |val (ExecFloat.Binary.add x (acmU m (ExecFloat.Binary.sub x (d64 wOne64) m)).1 m)|
      ≤ 2 ^ 28 := by
    have := abs_le_of_sub eth
    rw [abs_of_pos (by linarith only [hR0, hX1] : (0 : ℝ) < X + R)] at this
    linarith only [this, hRX, hx1]
  obtain ⟨fd, vd⟩ := subM_exact m fth fx (b1023'' (by
    have := abs_sub (val (ExecFloat.Binary.add x
      (acmU m (ExecFloat.Binary.sub x (d64 wOne64) m)).1 m)) X
    rw [abs_of_pos (by linarith only [hX1] : (0 : ℝ) < X)] at this
    linarith only [this, bth, hx1])) g
  -- `tl0`, `tl`
  have bd : |R - (val (ExecFloat.Binary.add x
      (acmU m (ExecFloat.Binary.sub x (d64 wOne64) m)).1 m) - X)| ≤ 2 ^ 30 := by
    have k1 := abs_sub R (val (ExecFloat.Binary.add x
      (acmU m (ExecFloat.Binary.sub x (d64 wOne64) m)).1 m) - X)
    have k2 := abs_sub (val (ExecFloat.Binary.add x
      (acmU m (ExecFloat.Binary.sub x (d64 wOne64) m)).1 m)) X
    rw [abs_of_pos hR0] at k1; rw [abs_of_pos (by linarith only [hX1] : (0 : ℝ) < X)] at k2
    linarith only [k1, k2, bth, hRX, hx1]
  obtain ⟨ft0, et0⟩ := subM_err m fr fd (b1023'' (by rw [vd]; exact bd.trans (by norm_num)))
  have et0' := weakM et0
  rw [w52'', vd] at et0'
  have bt0 : |val (ExecFloat.Binary.sub (acmU m (ExecFloat.Binary.sub x (d64 wOne64) m)).1
      (ExecFloat.Binary.sub (ExecFloat.Binary.add x
        (acmU m (ExecFloat.Binary.sub x (d64 wOne64) m)).1 m) x m) m)| ≤ 2 ^ 31 :=
    by have := abs_le_of_sub et0'; linarith only [this, bd]
  have hqx : q ≤ X := by
    rw [hqd, Real.sqrt_le_left (by linarith only [hX1])]; linarith only []
  have brl : |val (acmU m (ExecFloat.Binary.sub x (d64 wOne64) m)).2| ≤ 1 := by
    linarith only [hrl, hqx, hx1]
  obtain ⟨ftl, etl⟩ := addM_err m ft0 frl (b1023'' (by
    have := abs_add_le (val (ExecFloat.Binary.sub (acmU m (ExecFloat.Binary.sub x (d64 wOne64) m)).1
      (ExecFloat.Binary.sub (ExecFloat.Binary.add x
        (acmU m (ExecFloat.Binary.sub x (d64 wOne64) m)).1 m) x m) m))
      (val (acmU m (ExecFloat.Binary.sub x (d64 wOne64) m)).2)
    linarith only [this, bt0, brl]))
  have etl' := weakM etl
  rw [w52''] at etl'
  obtain ⟨k1, k2⟩ := acm_t hX1 hq0 hRq hnew hrl eth et0' etl' le_rfl
  exact ⟨fth, ftl, k2, k1⟩

set_option maxHeartbeats 1000000 in
/-- **`acosh x`** in a directed mode, on a finite `1 + 2^-52 ≤ x ≤ 2^25`. -/
theorem acmK_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true)
    (htab2 : l2mLhOK W.R W.Lh W.Ll = true) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64} (fx : Fin64 x)
    (hx0 : 1 + 1 / 2 ^ 52 ≤ val x) (hx1 : val x ≤ 2 ^ 25) :
    Fin64 (acmK m W x) ∧ |val (acmK m W x) - Real.arcosh (val x)| ≤ ulp (Real.arcosh (val x)) := by
  obtain ⟨fth, ftl, htl, ht⟩ := acmT_spec m fx hx0 hx1
  set X := val x
  set th := val (acmT m x).1
  set tl := val (acmT m x).2
  set T := X + √(X ^ 2 - 1) with hTd
  have hq : 1 / 2 ^ 26 ≤ √(X ^ 2 - 1) := by
    apply Real.le_sqrt_of_sq_le; nlinarith only [hx0]
  have hT1 : 1 + 1 / 2 ^ 26 ≤ T := by linarith only [hq, hx0]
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
  exact lnDDM_spec hI hP htab2 hm fth ftl (by linarith only [hth]) htl hLq hT90

set_option maxRecDepth 8000 in
/-- **Faithful in round-down, round-up and round-toward-zero** on `1 ≤ x < 2^25`. -/
theorem acm_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true)
    (htab2 : l2mLhOK W.R W.Lh W.Ll = true) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64} (hx : Fin64 x)
    (h1 : 1 ≤ val x) (hw : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4180000000000000) :
    Fin64 (acmF m W x) ∧
      |val (acmF m W x) - Real.arcosh (val x)| ≤ ulp (Real.arcosh (val x)) := by
  have hw64 := toNatBits_lt64 x
  have hp : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
    by_contra hc
    have := (val_word_sign x hx).2.1 (by omega); linarith only [this, h1]
  have hm' : ExecFloat.Binary.toNatBits x % 2 ^ 63 = ExecFloat.Binary.toNatBits x :=
    Nat.mod_eq_of_lt hp
  rw [hm'] at hw
  have hlo : 0x3ff0000000000000 ≤ ExecFloat.Binary.toNatBits x := by
    by_contra hc
    have := (word_cmp hx (c := 0x3ff0000000000000) (by norm_num)).1 (by omega)
    rw [wa_one, abs_of_nonneg (by linarith only [h1])] at this
    linarith only [this, h1]
  unfold acmF
  rw [sp64_bits]
  by_cases h2 : ExecFloat.Binary.toNatBits x < 0x3ff0000000000001
  · -- `x = 1`: `+0`
    rw [ite_eq_left h2, ite_eq_right (by omega)]
    have he : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x3ff0000000000000 := by omega
    have hv := (word_cmp hx (c := 0x3ff0000000000000) (by norm_num)).2.1 he
    rw [wa_one, abs_of_nonneg (by linarith only [h1])] at hv
    obtain ⟨f0, v0⟩ := sp64_zero64
    refine ⟨f0, ?_⟩
    show |val (d64 Mathri.F64.wZero64) - _| ≤ _
    rw [v0, hv, Real.arcosh_zero, sub_zero, abs_zero]
    have := ulp_ge 0
    rw [abs_zero, mul_zero] at this
    exact this
  · rw [ite_eq_right h2, wBig_toNat, ite_eq_left hw]
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    have va : val x = wordAbs (ExecFloat.Binary.toNatBits x) := by
      rw [sp64_val_sign hx hn, ite_eq_left hp, one_mul, hm']
    exact acmK_spec hI hP htab2 hm hx
      (by rw [va, ← wa_one1]; exact sp64_le (by norm_num) (by omega))
      (by rw [va, ← wa_big]; exact sp64_le (by omega) hw.le)

set_option maxRecDepth 8000 in
/-- **A NaN below `1`**, on `|x| < 2^25`. -/
theorem acm_nan (m : Mode) (W : L64Words) {x : Binary64} (hx : Fin64 x) (h1 : val x < 1)
    (hw : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4180000000000000) :
    ExecFloat.Binary.isNaN (acmF m W x) = true := by
  have hw64 := toNatBits_lt64 x
  unfold acmF
  rw [sp64_bits]
  by_cases hp : ExecFloat.Binary.toNatBits x < 2 ^ 63
  · have hm' : ExecFloat.Binary.toNatBits x % 2 ^ 63 = ExecFloat.Binary.toNatBits x :=
      Nat.mod_eq_of_lt hp
    have h0 := (val_word_sign x hx).1 hp
    have h2 : ExecFloat.Binary.toNatBits x < 0x3ff0000000000000 := by
      by_contra h2
      exact absurd (acosh_one_le hx h0 (by omega)) (not_le.2 h1)
    rw [ite_eq_left (by omega), ite_eq_left h2]; decide
  · rw [ite_eq_right (by omega), wBig_toNat, ite_eq_right (by omega)]; decide

end Mathri.Asinh
