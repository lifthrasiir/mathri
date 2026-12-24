/-
**The words of `pow`'s double-double mid path** (`Mathri.Pow.AccMid`): where it decides, `paMidW`
(`paMidWN`) is `RN(x^y)` (`paMid_spec`, `paMidN_spec`) and `paMidInW` (`paMidInWN`) encloses it
(`paMidIn_spec`, `paMidInN_spec`), on the words the core passes (`x'`'s word `pcWW ax`, `y`'s
significand and top bits).

`paMidX_spec` bounds the last steps: `x'` and `a` against `x` (`Mathri.Log2.l64AccW_eq`), `ddLog2`'s
error, the double-double product by `y` (`ddMul_spec`), and the Fast2Sum and width
(`Mathri.Rootn.mid_core`); `ddRound_spec` does the rest. Without FMA, Dekker's product is exact
since `|y| ≥ 2^-60` and `|log2 x| ≥ 2^-53` for `x ≠ 1`.
-/
module

public import Mathri.Pow.F64.CR.AccMid
public import Mathri.Pow.F64.CR.AccCall
public import Mathri.Exp2.F64.Dd.Spec
public import Mathri.Exp2.F64.Dd.NoFma.Spec
public import Mathri.Log2.F64.Spec
import Mathri.F64.Dd.Mul
import Mathri.Log2.F64.Dd.Spec
import Mathri.Log2.F64.Dd.NoFma.Spec
import Mathri.Rootn.F64.CR.AccMidErr
import Mathri.Exp2.F64.IN.Fast
import Mathri.Rootn.F64.CR.AccMidNFErr
import Mathri.Rootn.F64.CR.AccMidNFZero
import Mathri.Log2.F64.Red
import Mathri.Log2.F64.CR.AccSpec
import Mathri.F64.EFT
import Mathri.F64.Word
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.Pow.F64.P0.Spec
import Mathri.IR.LinNoFail

@[expose] public section

namespace Mathri.Pow

open Mathri.IR Mathri.F64 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2 (L64Words L64Inst w1024 w1076 l2TabOKG l64Pre l64AccW DdWords ddLog2 ddLog2N
  ddLog2N_spec ddLog2_spec ddQOK)
open Mathri.Exp2 (E64Words E64Inst absF ddRoundInN_spec ddRoundInW ddRoundInWN ddRoundIn_spec
  ddRoundN_spec ddRoundW ddRoundWN ddRound_range ddRound_spec wDd1022)
open Mathri.Rootn (w2m98 w2m94 w2m93 wLn2u mid_core mid_coreN abs_logb2_ne_one)

set_option exponentiation.threshold 2000
set_option maxRecDepth 8000

/-- The words of the mid path's inputs: `y`'s significand and its top bits. -/
private theorem pa_y (y : Binary64) :
    paMidY ((word64 y &&& 0xfffffffffffff#64) ||| 0x10000000000000#64) (word64 y >>> 52) = y := by
  have e : ((word64 y >>> 52) <<< 52) |||
      (((word64 y &&& 0xfffffffffffff#64) ||| 0x10000000000000#64) &&& 0xfffffffffffff#64) =
      word64 y := by
    apply BitVec.eq_of_toNat_eq
    have hw := (word64 y).isLt
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_and,
      BitVec.toNat_or, BitVec.toNat_and, show (0xfffffffffffff#64).toNat = 2 ^ 52 - 1 from rfl,
      show (0x10000000000000#64).toNat = 2 ^ 52 from rfl, Nat.shiftRight_eq_div_pow,
      Nat.shiftLeft_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
    generalize (word64 y).toNat = w at hw ⊢
    have hm : w % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by norm_num)
    have h1 : (w % 2 ^ 52 ||| 2 ^ 52) % 2 ^ 52 = w % 2 ^ 52 := by
      rw [Nat.or_mod_two_pow]; simp
    rw [h1, Nat.mod_eq_of_lt (show w / 2 ^ 52 * 2 ^ 52 < 2 ^ 64 by omega), Nat.mul_comm,
      ← Nat.two_pow_add_eq_or_of_lt hm]
    exact Nat.div_add_mod w (2 ^ 52)
  unfold paMidY
  rw [e]
  unfold ofW64
  rw [show (word64 y).toNat = ExecFloat.Binary.toNatBits y from ux_toNatD y,
    ExecFloat.Binary.ofNatBits_toNatBits]

/-- **The geometry of the mid path's inputs**, where it runs: `x'` and `a` with
`log2 x = log2 x' + 1024 - a`, `2^-60 ≤ |y| ≤ 2^13`, and `x ≠ 1`. -/
private theorem pa_geom {ax : BitVec 64} {y : Binary64} (hx : Fin64 (ofW64 ax))
    (hpos : 0 < val (ofW64 ax)) (fy : Fin64 y)
    (hok : paMidOK (pcWW ax) (word64 y >>> 52) = true) :
    Fin64 (paMidH (pcWW ax)) ∧ (2 : ℝ)⁻¹ ^ 1022 ≤ val (paMidH (pcWW ax)) ∧
      (paMidA (pcWW ax) = d64 w1024 ∨ paMidA (pcWW ax) = d64 w1076) ∧
      Real.logb 2 (val (paMidH (pcWW ax))) + 1024 - val (paMidA (pcWW ax)) =
        Real.logb 2 (val (ofW64 ax)) ∧
      1 / 2 ^ 60 ≤ |val y| ∧ |val y| ≤ 2 ^ 13 ∧ val (ofW64 ax) ≠ 1 := by
  unfold paMidOK at hok
  rw [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hok
  obtain ⟨hE, hW⟩ := hok
  have hx63 : ExecFloat.Binary.toNatBits (ofW64 ax) < 2 ^ 63 := by
    by_contra h
    have := (val_word_sign _ hx).2.1 (by omega); linarith only [this, hpos]
  obtain ⟨f1, hlo, -, -⟩ := Mathri.Log2.l64Pre_spec hx hpos hx63
  obtain ⟨sc, hsc, hW', hlog⟩ := Mathri.Log2.l64AccW_eq hx hpos
  set x' := (l64Pre (ofW64 ax)).1 with hx'
  have hx'pos : 0 < val x' := lt_of_lt_of_le (two_zpow_pos _) hlo
  have hx'63 : ExecFloat.Binary.toNatBits x' < 2 ^ 63 := by
    by_contra h
    have := (val_word_sign _ f1).2.1 (by omega); linarith only [this, hx'pos]
  have hWn : (pcWW ax).toNat = ExecFloat.Binary.toNatBits x' + sc * 2 ^ 63 := by
    rw [pcWW_toNat, hW']
  have hH : paMidH (pcWW ax) = x' := by
    unfold paMidH ofW64
    have e : (pcWW ax &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x' := by
      rw [BitVec.toNat_and, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, hWn]
      omega
    rw [e, ExecFloat.Binary.ofNatBits_toNatBits]
  obtain ⟨f1024, v1024⟩ := of_decodes (w := w1024) (q := 1024) (by decide +kernel)
  obtain ⟨f1076, v1076⟩ := of_decodes (w := w1076) (q := 1076) (by decide +kernel)
  have v1 : val (d64 w1024) = 1024 := v1024.trans (by norm_num)
  have v2 : val (d64 w1076) = 1076 := v1076.trans (by norm_num)
  have hA : (paMidA (pcWW ax) = d64 w1024 ∨ paMidA (pcWW ax) = d64 w1076) ∧
      val (paMidA (pcWW ax)) = 1024 + 52 * sc := by
    unfold paMidA
    have h63 : (0x8000000000000000#64).toNat = 2 ^ 63 := rfl
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hsc with h | h
    · rw [h] at hWn
      rw [ite_eq_left (decide_eq_true (by rw [h63, hWn]; omega)), h]
      exact ⟨Or.inl rfl, by rw [v1]; norm_num⟩
    · rw [h] at hWn
      rw [ite_eq_right (by rw [decide_eq_true_iff, h63, hWn]; omega), h]
      exact ⟨Or.inr rfl, by rw [v2]; norm_num⟩
  have hn : (2 : ℝ)⁻¹ ^ 1022 ≤ val x' := by
    rw [show (2 : ℝ)⁻¹ ^ 1022 = 2 ^ (-1022 : ℤ) by rw [zpow_neg, inv_pow]; norm_cast]
    exact hlo
  have hlg : Real.logb 2 (val x') + 1024 - val (paMidA (pcWW ax)) =
      Real.logb 2 (val (ofW64 ax)) := by
    rw [hA.2, hlog]; ring
  have h1 : val (ofW64 ax) ≠ 1 := by
    intro h
    have hc := word_cmp hx (c := 0x3ff0000000000000) (by norm_num)
    have e1 : wordAbs 0x3ff0000000000000 = 1 := by unfold wordAbs; norm_num
    rw [e1, h, abs_one] at hc
    have hw : ExecFloat.Binary.toNatBits (ofW64 ax) % 2 ^ 63 = 0x3ff0000000000000 := by
      rcases lt_trichotomy (ExecFloat.Binary.toNatBits (ofW64 ax) % 2 ^ 63) 0x3ff0000000000000
        with c | c | c
      · exact absurd (hc.1 c) (lt_irrefl _)
      · exact c
      · exact absurd (hc.2.2 c) (lt_irrefl _)
    have hax : ax = 0x3ff0000000000000#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [toNatBits_ofW64] at hw hx63
      rw [show (0x3ff0000000000000#64).toNat = 0x3ff0000000000000 from rfl]
      omega
    apply hW
    rw [hax]
    have c : ¬ (0x3ff0000000000000#64).toNat < Mathri.Log2.wMinN.toNat := by decide
    unfold pcWW pcX
    simp only [c, decide_false, Bool.false_eq_true, ite_false, BitVec.or_zero, word64_ofW64]
  have hbe : 963 ≤ ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048 ∧
      ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048 < 1036 := by
    have e : (((word64 y >>> 52) &&& 0x7ff#64)).toNat =
        ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048 := by
      rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, show (word64 y).toNat =
        ExecFloat.Binary.toNatBits y from ux_toNatD y, Nat.shiftRight_eq_div_pow,
        show (0x7ff#64).toNat = 2 ^ 11 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    rw [BitVec.toNat_sub, e, show (963#64).toNat = 963 from rfl,
      show (73#64).toNat = 73 from rfl] at hE
    have : ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048 < 2048 := Nat.mod_lt _ (by norm_num)
    omega
  have hy1 : 1 / 2 ^ 60 ≤ |val y| := by
    have hc := word_cmp fy (c := 963 * 2 ^ 52) (by norm_num)
    have e1 : wordAbs (963 * 2 ^ 52) = 1 / 2 ^ 60 := by unfold wordAbs; norm_num
    rw [e1] at hc
    have : 963 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits y % 2 ^ 63 := by omega
    rcases Nat.lt_or_eq_of_le this with c | c
    · exact (hc.2.2 c).le
    · exact (hc.2.1 c.symm).ge
  have hy2 : |val y| ≤ 2 ^ 13 := by
    have hc := word_cmp fy (c := 1036 * 2 ^ 52) (by norm_num)
    have e1 : wordAbs (1036 * 2 ^ 52) = 2 ^ 13 := by unfold wordAbs; norm_num
    rw [e1] at hc
    exact (hc.1 (by omega)).le
  exact ⟨hH ▸ f1, hH ▸ hn, hA.1, by rw [hH]; exact hlg, hy1, hy2, h1⟩

/-- **The bounds of the last steps** from `ddLog2`'s: the width's term `T ≈ 2^-94·|y|`, and what
`mid_core` asks of the head `ph = RN(y·Lh)` and the tail `pl2`. -/
private theorem pa_bounds {y Lh Ll pl2 : Binary64} {L : ℝ} (fy : Fin64 y)
    (hy1 : 1 / 2 ^ 60 ≤ |val y|) (hy2 : |val y| ≤ 2 ^ 13) (hL : |L| ≤ 1100)
    (hg21 : |val Ll| ≤ |val Lh| / 2 ^ 52)
    (hge : |val Lh + val Ll - L| ≤ |L| / 2 ^ 100 + 1 / 2 ^ 94)
    (hee : |val (y * Lh) + val pl2 - val y * (val Lh + val Ll)| ≤
      |val y * val Lh| / 2 ^ 103 + 8 * η) :
    Fin64 (d64 w2m94 * absF y) ∧
      |val (d64 w2m94 * absF y) - |val y| / 2 ^ 94| ≤ u * (|val y| / 2 ^ 94) + η ∧
      |val y * val Lh| ≤ 2 ^ 50 ∧ 1 / 2 ^ 160 ≤ |val y| / 2 ^ 94 ∧
      |val y| / 2 ^ 94 ≤ 1 / 2 ^ 81 ∧
      |val (y * Lh) + val pl2 - val y * L| ≤
        |val y * L| / 2 ^ 100 + |val y| / 2 ^ 94 + |val y * val Lh| / 2 ^ 103 + 8 * η ∧
      |val y * L| ≤ |val y * val Lh| * (1 + 1 / 2 ^ 40) + 2 * (|val y| / 2 ^ 94) := by
  have hN0 : 0 < |val y| := lt_of_lt_of_le (by positivity) hy1
  have hsm : |val Lh + val Ll| ≤ |L| + (|L| / 2 ^ 100 + 1 / 2 ^ 94) := by
    have := abs_sub_abs_le_abs_sub (val Lh + val Ll) L
    linarith only [this, hge]
  have hlh : |val Lh| ≤ |val Ll| + |val Lh + val Ll| := by
    have := abs_sub (val Lh + val Ll) (val Ll)
    rw [add_sub_cancel_right] at this
    linarith only [this]
  have hLh2 : |val Lh| ≤ 2000 := by
    have h2 : |L| / 2 ^ 100 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact hL.trans (by norm_num)
    have h3 : (1 : ℝ) / 2 ^ 94 ≤ 1 := by norm_num
    linarith only [hlh, hg21, hsm, hL, h2, h3, abs_nonneg (val Lh)]
  set c : ℝ := |val y| / 2 ^ 94 with hcd
  have hc1 : c ≤ 1 / 2 ^ 81 := by
    rw [hcd]; exact (div_le_div_of_nonneg_right hy2 (by positivity)).trans (by norm_num)
  have hc0 : 1 / 2 ^ 160 ≤ c := by
    rw [hcd]
    refine le_trans ?_ (div_le_div_of_nonneg_right hy1 (by positivity))
    norm_num
  have hcpos : 0 ≤ c := le_trans (by positivity) hc0
  obtain ⟨f94, v94⟩ := of_decodes (w := w2m94) (q := 1 / 2 ^ 94) (by decide +kernel)
  have v94' : val (d64 w2m94) = 1 / 2 ^ 94 := v94.trans (by push_cast; ring)
  have f94' : Fin64 (d64 w2m94) := f94
  obtain ⟨fa, va⟩ := Mathri.Exp2.absF_spec fy
  generalize absF y = A at fa va ⊢
  generalize d64 w2m94 = w at f94' v94' ⊢
  have hprod : val w * val A = c := by rw [v94', va, hcd]; ring
  have fT : Fin64 (w * A) := mul_fin f94' fa (by
    rw [hprod, abs_of_nonneg hcpos]
    exact hc1.trans (le_trans (by norm_num : (1 : ℝ) / 2 ^ 81 ≤ 1)
      (one_le_zpow₀ (by norm_num) (by norm_num))))
  have hT : |val (w * A) - c| ≤ u * c + η := by
    have h := roundAt_err c
    rw [abs_of_nonneg hcpos] at h
    rw [mul_val fT, hprod]
    exact h
  set Z := val y * val Lh with hZd
  have aZ : |Z| = |val y| * |val Lh| := by rw [hZd, abs_mul]
  have hZb : |Z| ≤ 2 ^ 50 := by
    rw [aZ]
    exact (mul_le_mul hy2 hLh2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have aX : |val y * L| = |val y| * |L| := abs_mul _ _
  have hd : |val y * (val Lh + val Ll) - val y * L| ≤ |val y * L| / 2 ^ 100 + c := by
    have e : val y * (val Lh + val Ll) - val y * L = val y * (val Lh + val Ll - L) := by ring
    have e' : |val y * L| / 2 ^ 100 + c = |val y| * (|L| / 2 ^ 100 + 1 / 2 ^ 94) := by
      rw [aX, hcd]; ring
    rw [e, e', abs_mul]
    exact mul_le_mul_of_nonneg_left hge hN0.le
  have hX : |val (y * Lh) + val pl2 - val y * L| ≤
      |val y * L| / 2 ^ 100 + c + |Z| / 2 ^ 103 + 8 * η := by
    have := abs_sub_le (val (y * Lh) + val pl2) (val y * (val Lh + val Ll)) (val y * L)
    linarith only [this, hee, hd]
  have hXZ : |val y * L| ≤ |Z| * (1 + 1 / 2 ^ 40) + 2 * c := by
    have h2 : |val y * (val Lh + val Ll)| ≤ |Z| * (1 + 1 / 2 ^ 52) := by
      rw [abs_mul, aZ, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hN0.le
      have := abs_add_le (val Lh) (val Ll)
      linarith only [this, hg21]
    have h3 := abs_sub_abs_le_abs_sub (val y * L) (val y * (val Lh + val Ll))
    rw [abs_sub_comm] at h3
    have h4 : |val y * L| / 2 ^ 100 ≤ |val y * L| / 2 ^ 60 :=
      div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by norm_num)
    have z0 := abs_nonneg Z
    linarith only [h2, h3, h4, hd, z0, hcpos]
  exact ⟨fT, hT, hZb, hc0, hc1, hX, hXZ⟩

/-- `|Lh| ≤ 2000`, for the product's hypothesis. -/
private theorem pa_head {Lh Ll : Binary64} {L : ℝ} (hL : |L| ≤ 1100)
    (hg21 : |val Ll| ≤ |val Lh| / 2 ^ 52)
    (hge : |val Lh + val Ll - L| ≤ |L| / 2 ^ 100 + 1 / 2 ^ 94) : |val Lh| ≤ 2000 := by
  have hsm : |val Lh + val Ll| ≤ |L| + (|L| / 2 ^ 100 + 1 / 2 ^ 94) := by
    have := abs_sub_abs_le_abs_sub (val Lh + val Ll) L
    linarith only [this, hge]
  have hlh : |val Lh| ≤ |val Ll| + |val Lh + val Ll| := by
    have := abs_sub (val Lh + val Ll) (val Ll)
    rw [add_sub_cancel_right] at this
    linarith only [this]
  have h2 : |L| / 2 ^ 100 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact hL.trans (by norm_num)
  have h3 : (1 : ℝ) / 2 ^ 94 ≤ 1 := by norm_num
  linarith only [hlh, hg21, hsm, hL, h2, h3, abs_nonneg (val Lh)]

/-- The words the core passes for `y`. -/
abbrev paMidYw (y : Binary64) : BitVec 64 :=
  (word64 y &&& 0xfffffffffffff#64) ||| 0x10000000000000#64

/-- **`X = y·log2 x` of the mid path**: within a `dX` whose width `w` covers, once
`|Xh| ≤ 1100`. -/
theorem paMidX_spec {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {d : ℕ}
    (htab : l2TabOKG 42 (1 / 2 ^ 43) (1 / 2 ^ 96) d L.R L.Lh L.Ll = true)
    {Q : DdWords} (hQ : ddQOK Q = true) {ax : BitVec 64} {y : Binary64} (hx : Fin64 (ofW64 ax))
    (hpos : 0 < val (ofW64 ax)) (fy : Fin64 y)
    (hok : paMidOK (pcWW ax) (word64 y >>> 52) = true) :
    let X := paMidX L Q (pcWW ax) (paMidYw y) (word64 y >>> 52)
    Fin64 X.1 ∧ Fin64 X.2.1 ∧ Fin64 X.2.2 ∧ |val X.2.1| ≤ |val X.1| / 2 ^ 52 ∧
      (|val X.1| ≤ 1100 → ∃ dX : ℝ, dX ≤ 1 / 2 ^ 80 ∧
        |val X.1 + val X.2.1 - val y * Real.logb 2 (val (ofW64 ax))| ≤ dX ∧
        Real.log 2 * dX * (1 + 1 / 2 ^ 20) + 1 / 2 ^ 93 ≤ val X.2.2) := by
  intro X
  obtain ⟨fH, hn, hA, hlog, hy1, hy2, -⟩ := pa_geom hx hpos fy hok
  obtain ⟨f0, v0⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  have v0' : val (d64 0) = 0 := v0.trans (by norm_num)
  have f0' : Fin64 (d64 0) := f0
  have h0 : |val (d64 0)| ≤ val (paMidH (pcWW ax)) / 2 ^ 53 := by
    rw [v0', abs_zero]
    exact div_nonneg (le_trans (by positivity) hn) (by positivity)
  have hlg := ddLog2_spec hI htab hQ fH f0' hn h0 hA
  have ey : Real.logb 2 (val (paMidH (pcWW ax)) + val (d64 0)) + 1024 -
      val (paMidA (pcWW ax)) = Real.logb 2 (val (ofW64 ax)) := by
    rw [v0', add_zero]; exact hlog
  simp only [ey] at hlg
  obtain ⟨fg1, fg2, hg21, hge⟩ := hlg
  set Lg := ddLog2 L Q (paMidH (pcWW ax)) (d64 0) (paMidA (pcWW ax)) with hLg
  have hyL : |Real.logb 2 (val (ofW64 ax))| ≤ 1100 :=
    (Mathri.Log2.abs_logb2_le64 hx hpos).trans (by norm_num)
  have hLh2 := pa_head hyL hg21 hge
  obtain ⟨fq, fl, eq1, el, ee⟩ := ddMul_spec fg1 fg2 fy (N := |val y|) rfl hy2 hLh2 hg21
  obtain ⟨fT, hT, hZb, hc0, hc1, hX, hXZ⟩ := pa_bounds fy hy1 hy2 hyL hg21 hge ee
  have := mid_core fq fl fT hZb eq1 el hX hXZ hc0 hc1 hT
  have eX : X = (y * Lg.1 + ExecFloat.Binary.fma y Lg.2 (ExecFloat.Binary.fma y Lg.1
        (-(y * Lg.1))),
      ExecFloat.Binary.fma y Lg.2 (ExecFloat.Binary.fma y Lg.1 (-(y * Lg.1))) -
        (y * Lg.1 + ExecFloat.Binary.fma y Lg.2 (ExecFloat.Binary.fma y Lg.1
          (-(y * Lg.1))) - y * Lg.1),
      ExecFloat.Binary.fma (absF (y * Lg.1 + ExecFloat.Binary.fma y Lg.2
          (ExecFloat.Binary.fma y Lg.1 (-(y * Lg.1))))) (d64 w2m98) (d64 w2m94 * absF y) *
        d64 wLn2u + d64 w2m93) := by
    show paMidX L Q (pcWW ax) (paMidYw y) (word64 y >>> 52) = _
    unfold paMidX paMidYw
    simp only [pa_y, ← hLg]
  rw [eX]
  exact this

/-- **`X = y·log2 x` of the FMA-free mid path**: `paMidX_spec` for `paMidXN`. -/
theorem paMidXN_spec {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {d : ℕ}
    (htab : l2TabOKG 42 (1 / 2 ^ 43) (1 / 2 ^ 96) d L.R L.Lh L.Ll = true)
    {Q : DdWords} (hQ : ddQOK Q = true) {ax : BitVec 64} {y : Binary64} (hx : Fin64 (ofW64 ax))
    (hpos : 0 < val (ofW64 ax)) (fy : Fin64 y)
    (hok : paMidOK (pcWW ax) (word64 y >>> 52) = true) :
    let X := paMidXN L Q (pcWW ax) (paMidYw y) (word64 y >>> 52)
    Fin64 X.1 ∧ Fin64 X.2.1 ∧ Fin64 X.2.2 ∧ |val X.2.1| ≤ |val X.1| / 2 ^ 52 ∧
      (|val X.1| ≤ 1100 → ∃ dX : ℝ, dX ≤ 1 / 2 ^ 80 ∧
        |val X.1 + val X.2.1 - val y * Real.logb 2 (val (ofW64 ax))| ≤ dX ∧
        Real.log 2 * dX * (1 + 1 / 2 ^ 20) + 1 / 2 ^ 93 ≤ val X.2.2) := by
  intro X
  obtain ⟨fH, hn, hA, hlog, hy1, hy2, hx1⟩ := pa_geom hx hpos fy hok
  obtain ⟨f0, v0⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  have v0' : val (d64 0) = 0 := v0.trans (by norm_num)
  have f0' : Fin64 (d64 0) := f0
  have h0 : |val (d64 0)| ≤ val (paMidH (pcWW ax)) / 2 ^ 53 := by
    rw [v0', abs_zero]
    exact div_nonneg (le_trans (by positivity) hn) (by positivity)
  have hlg := ddLog2N_spec hI htab hQ fH f0' hn h0 hA
  have ey : Real.logb 2 (val (paMidH (pcWW ax)) + val (d64 0)) + 1024 -
      val (paMidA (pcWW ax)) = Real.logb 2 (val (ofW64 ax)) := by
    rw [v0', add_zero]; exact hlog
  simp only [ey] at hlg
  obtain ⟨fg1, fg2, hg21, hge⟩ := hlg
  set Lg := ddLog2N L Q (paMidH (pcWW ax)) (d64 0) (paMidA (pcWW ax)) with hLg
  set l := Real.logb 2 (val (ofW64 ax)) with hl
  have hyL : |l| ≤ 1100 := (Mathri.Log2.abs_logb2_le64 hx hpos).trans (by norm_num)
  have hLh2 := pa_head hyL hg21 hge
  have hl0 : 1 / 2 ^ 53 ≤ |l| := abs_logb2_ne_one hx hpos hx1
  have hLh0 : 1 / 2 ^ 60 ≤ |val Lg.1| := by
    have h1 := abs_sub_abs_le_abs_sub l (val Lg.1 + val Lg.2)
    rw [abs_sub_comm] at h1
    have h2 : |l| / 2 ^ 100 ≤ |l| / 2 := div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num)
      (by norm_num)
    have h3 := abs_add_le (val Lg.1) (val Lg.2)
    have h4 : |val Lg.2| ≤ |val Lg.1| := by
      refine hg21.trans (div_le_self (abs_nonneg _) (by norm_num))
    have h5 : (1 : ℝ) / 2 ^ 53 / 2 - 1 / 2 ^ 94 ≥ 2 / 2 ^ 60 := by norm_num
    linarith only [h1, h2, h3, h4, h5, hl0, hge]
  have h484 : (2 : ℝ) ^ (-484 : ℤ) ≤ 1 / 2 ^ 60 := by
    rw [show (1 : ℝ) / 2 ^ 60 = 2 ^ (-60 : ℤ) by rw [zpow_neg, one_div]; norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h500 : ∀ {v : ℝ}, v ≤ 2 ^ 13 → v ≤ 2 ^ (500 : ℤ) := fun h => h.trans (by norm_num)
  have h500' : ∀ {v : ℝ}, v ≤ 2000 → v ≤ 2 ^ (500 : ℤ) := fun h => h.trans (by norm_num)
  have hab : |val y * val Lg.1| ≤ 2 ^ (1000 : ℤ) := by
    rw [abs_mul]
    exact (mul_le_mul hy2 hLh2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨-, fpl, vpl⟩ := dkP_spec fy fg1 (h484.trans hy1) (h500 hy2) (h484.trans hLh0)
    (h500' hLh2) hab
  obtain ⟨fq, fl, eq1, el, ee⟩ := ddMulN_spec fg1 fg2 fy (fun _ => ⟨fpl, vpl⟩) (N := |val y|) rfl
    hy2 hLh2 hg21
  obtain ⟨fT, hT, hZb, hc0, hc1, hX, hXZ⟩ := pa_bounds fy hy1 hy2 hyL hg21 hge ee
  have := mid_coreN fq fl fT hZb eq1 el hX hXZ hc0 hc1 hT
  obtain ⟨pl2, hpl2⟩ : ∃ p : Binary64, p = y * Lg.2 + dkP y Lg.1 (y * Lg.1) := ⟨_, rfl⟩
  rw [← hpl2] at this
  have eX : X = (y * Lg.1 + pl2, pl2 - (y * Lg.1 + pl2 - y * Lg.1),
      (absF (y * Lg.1 + pl2) * d64 w2m98 + d64 w2m94 * absF y) * d64 wLn2u + d64 w2m93) := by
    show paMidXN L Q (pcWW ax) (paMidYw y) (word64 y >>> 52) = _
    rw [hpl2]
    unfold paMidXN paMidYw
    simp only [pa_y, ← hLg]
  rw [eX]
  exact this

/-- `2^X = x^y` for `X = y·log2 x`. -/
private theorem pa_rpow {a y : ℝ} (ha : 0 < a) : (2 : ℝ) ^ (y * Real.logb 2 a) = a ^ y :=
  (pd_rpow ha).symm

section
variable {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {d : ℕ}
    (htab : l2TabOKG 42 (1 / 2 ^ 43) (1 / 2 ^ 96) d L.R L.Lh L.Ll = true)
    {E : E64Words} {e1 e2 e3 e4 : ℚ} (hE : E64Inst E e1 e2 e3 e4) {Q : DdWords}
    (hQ : ddQOK Q = true) {ax : BitVec 64} {y : Binary64} (hx : Fin64 (ofW64 ax))
    (hpos : 0 < val (ofW64 ax)) (fy : Fin64 y)
include hI htab hE hQ hx hpos fy

/-- **The mid path's `cr` word is `RN(x^y)`** where it is not `wUnd`. -/
theorem paMid_spec (hne : paMidW L E Q (pcWW ax) (paMidYw y) (word64 y >>> 52) ≠ wUnd) :
    RN64 (ofW64 (paMidW L E Q (pcWW ax) (paMidYw y) (word64 y >>> 52)))
      (val (ofW64 ax) ^ val y) := by
  unfold paMidW at hne ⊢
  split_ifs at hne ⊢ with hok
  swap
  · exact absurd rfl hne
  obtain ⟨fXh, fXl, fw, hXl, hd⟩ := paMidX_spec hI htab hQ hx hpos fy hok
  set X := paMidX L Q (pcWW ax) (paMidYw y) (word64 y >>> 52)
  have hr : (decide (d64 wM1021 < X.1) && decide (X.1 < d64 wDd1022)) = true := by
    by_contra h
    apply hne
    unfold ddRoundW
    rw [ite_eq_right h]
  obtain ⟨r1, r2⟩ := ddRound_range fXh hr
  obtain ⟨dX, hdX, hXd, hw⟩ := hd (abs_le.2 ⟨by linarith only [r1], by linarith only [r2]⟩)
  have h := ddRound_spec hE hQ fXh fXl fw hXl hdX hXd hw hne
  rwa [pa_rpow hpos] at h

/-- **The mid path's `_in` word encloses `x^y`** where it is not `wUnd`. -/
theorem paMidIn_spec (hne : paMidInW L E Q (pcWW ax) (paMidYw y) (word64 y >>> 52) ≠ wUnd) :
    (paMidInW L E Q (pcWW ax) (paMidYw y) (word64 y >>> 52)).toNat < 2 ^ 63 ∧
      InN64 (paMidInW L E Q (pcWW ax) (paMidYw y) (word64 y >>> 52)).toNat
        (val (ofW64 ax) ^ val y) := by
  unfold paMidInW at hne ⊢
  split_ifs at hne ⊢ with hok
  swap
  · exact absurd rfl hne
  obtain ⟨fXh, fXl, fw, hXl, hd⟩ := paMidX_spec hI htab hQ hx hpos fy hok
  set X := paMidX L Q (pcWW ax) (paMidYw y) (word64 y >>> 52)
  have hr : (decide (d64 wM1021 < X.1) && decide (X.1 < d64 wDd1022)) = true := by
    by_contra h
    apply hne
    unfold ddRoundInW
    rw [ite_eq_right h]
  obtain ⟨r1, r2⟩ := ddRound_range fXh hr
  obtain ⟨dX, hdX, hXd, hw⟩ := hd (abs_le.2 ⟨by linarith only [r1], by linarith only [r2]⟩)
  have h := ddRoundIn_spec hE hQ fXh fXl fw hXl hdX hXd hw hne
  rwa [pa_rpow hpos] at h

/-- `paMid_spec` without FMA. -/
theorem paMidN_spec (hne : paMidWN L E Q (pcWW ax) (paMidYw y) (word64 y >>> 52) ≠ wUnd) :
    RN64 (ofW64 (paMidWN L E Q (pcWW ax) (paMidYw y) (word64 y >>> 52)))
      (val (ofW64 ax) ^ val y) := by
  unfold paMidWN at hne ⊢
  split_ifs at hne ⊢ with hok
  swap
  · exact absurd rfl hne
  obtain ⟨fXh, fXl, fw, hXl, hd⟩ := paMidXN_spec hI htab hQ hx hpos fy hok
  set X := paMidXN L Q (pcWW ax) (paMidYw y) (word64 y >>> 52)
  have hr : (decide (d64 wM1021 < X.1) && decide (X.1 < d64 wDd1022)) = true := by
    by_contra h
    apply hne
    rw [Bool.and_eq_true, not_and] at h
    unfold ddRoundWN
    by_cases h1 : decide (d64 wM1021 < X.1) = true
    · rw [ite_eq_left h1, ite_eq_right (h h1)]
    · rw [ite_eq_right h1]
  obtain ⟨r1, r2⟩ := ddRound_range fXh hr
  obtain ⟨dX, hdX, hXd, hw⟩ := hd (abs_le.2 ⟨by linarith only [r1], by linarith only [r2]⟩)
  have h := ddRoundN_spec hE hQ fXh fXl fw hXl hdX hXd hw hne
  rwa [pa_rpow hpos] at h

/-- `paMidIn_spec` without FMA. -/
theorem paMidInN_spec (hne : paMidInWN L E Q (pcWW ax) (paMidYw y) (word64 y >>> 52) ≠ wUnd) :
    (paMidInWN L E Q (pcWW ax) (paMidYw y) (word64 y >>> 52)).toNat < 2 ^ 63 ∧
      InN64 (paMidInWN L E Q (pcWW ax) (paMidYw y) (word64 y >>> 52)).toNat
        (val (ofW64 ax) ^ val y) := by
  unfold paMidInWN at hne ⊢
  split_ifs at hne ⊢ with hok
  swap
  · exact absurd rfl hne
  obtain ⟨fXh, fXl, fw, hXl, hd⟩ := paMidXN_spec hI htab hQ hx hpos fy hok
  set X := paMidXN L Q (pcWW ax) (paMidYw y) (word64 y >>> 52)
  have hr : (decide (d64 wM1021 < X.1) && decide (X.1 < d64 wDd1022)) = true := by
    by_contra h
    apply hne
    rw [Bool.and_eq_true, not_and] at h
    unfold ddRoundInWN
    by_cases h1 : decide (d64 wM1021 < X.1) = true
    · rw [ite_eq_left h1, ite_eq_right (h h1)]
    · rw [ite_eq_right h1]
  obtain ⟨r1, r2⟩ := ddRound_range fXh hr
  obtain ⟨dX, hdX, hXd, hw⟩ := hd (abs_le.2 ⟨by linarith only [r1], by linarith only [r2]⟩)
  have h := ddRoundInN_spec hE hQ fXh fXl fw hXl hdX hXd hw hne
  rwa [pa_rpow hpos] at h

end

/-- `pow`'s accurate path: the double-double mid path (without FMA for `nf`), with the integer path
`paAccIR D` (the C function `pow_accurate_int`) behind it. -/
def paAccMid (nf : Bool) (L : L64Words) (E : E64Words) (Q : DdWords) (D : PAccData) :
    Exp [.u64, .u64, .u64] .u64 :=
  if nf then paMidAccIR "pow_mid_nofma" "pow_accurate_int" (paMidNIR L E Q)
    (paAccIR D [.u64, .u64, .u64])
  else paMidAccIR "pow_mid" "pow_accurate_int" (paMidIR L E Q) (paAccIR D [.u64, .u64, .u64])

/-- `paAccMid` never fails. -/
theorem paAccMid_nf (pool : ℕ → Binary32) (nf : Bool) (L : L64Words) (E : E64Words) (Q : DdWords)
    (D : PAccData) (ρ : Env [.u64, .u64, .u64]) : (paAccMid nf L E Q D).failsP pool ρ = false := by
  have h : ∀ ρ, (paAccIR D [.u64, .u64, .u64]).failsP pool ρ = false := fun ρ =>
    Exp.failsP_of_hasFail _ _ (Mathri.IR.Lin.compile_nf _ (fun _ _ h => h) _ _ _) ρ
  cases nf
  · exact paMidAccIR_fails _ _ pool (fun ρ => match ρ with
        | .cons W (.cons Y (.cons Ew .nil)) => paMidIR_fails L E Q pool W Y Ew) h _
  · exact paMidAccIR_fails _ _ pool (fun ρ => match ρ with
        | .cons W (.cons Y (.cons Ew .nil)) => paMidNIR_fails L E Q pool W Y Ew) h _

/-- **`paAccMid` is the integer path unless the mid path rounds `x^y`.** -/
theorem paAccMid_ref (pool : ℕ → Binary32) (nf : Bool) {L : L64Words}
    {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {d : ℕ}
    (htab : l2TabOKG 42 (1 / 2 ^ 43) (1 / 2 ^ 96) d L.R L.Lh L.Ll = true)
    {E : E64Words} {e1 e2 e3 e4 : ℚ} (hE : E64Inst E e1 e2 e3 e4) {Q : DdWords}
    (hQ : ddQOK Q = true) (D : PAccData) : PaRef pool D (paAccMid nf L E Q D) := by
  intro ax y hx hpos fy
  unfold pcAccF paAccMid
  cases nf
  · simp only [Bool.false_eq_true, ite_false, paMidAccIR_eval, paMidIR_eval]
    split_ifs with h
    · exact Or.inl rfl
    · exact Or.inr ⟨h, paMid_spec hI htab hE hQ hx hpos fy h⟩
  · simp only [ite_true, paMidAccIR_eval, paMidNIR_eval]
    split_ifs with h
    · exact Or.inl rfl
    · exact Or.inr ⟨h, paMidN_spec hI htab hE hQ hx hpos fy h⟩

end Mathri.Pow
