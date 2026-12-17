/-
**The accurate path of the correctly rounded binary64 `exp10m1` keeps its promise on
`0 < |x| < 1/32`** (axiom `Mathri.TMD.exp10m1_tmd`): the word of `x·2^512` (exact) decodes to
`M·2^(E - 1075)` with `461 ≤ E ≤ 1529`, so `Zr = 2^128·|x|·log 10` (`as_word`); `N·2^(ie' - 2176)`
lies within `2^-124·y` below `y = |10^x - 1|` (`asN_spec`), and rounding it half up at the grid
(`Mathri.Exp2.a64Out_spec`) gives `RN(y)` by the axiom (`Mathri.Exp2.rn_of_halfUp`); the sign bit
of `x` gives that of the result.
-/
module

public import Mathri.Exp10m1.F64.CR.AccSN
public import Mathri.Exp10m1.F64.CR.LinAcc
public import Mathri.Exp10m1.F64.CR.TMD
public import Mathri.Exp10m1.Spec
public import Mathri.Expm1.F64.Fn
import Mathri.Exp2.F64.CR.AccOut
import Mathri.F64.Scale
import Mathri.F64.Bits
import Mathri.F64.FixOut
import Mathri.F64.Ops
import Mathri.F64.Sign
import Mathri.F64.EndsS

@[expose] public section

namespace Mathri.Exp10m1

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Atan (arcE arcM)
open Mathri.IR.Lin (ow)

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

private theorem v512 : Fin64 (ExecFloat.Binary.ofNatBits w2p512 : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits w2p512 : Binary64) = 2 ^ 512 := by
  have h := val_ofNatBits_normal false 1535 0 (by norm_num) (by norm_num) (by norm_num)
  rw [show (if false = true then 2 ^ 63 else 0) + 1535 * 2 ^ 52 + 0 = w2p512 by rfl] at h
  refine ⟨h.1, ?_⟩
  rw [h.2]; norm_num

/-- **The scaled word**: for a finite `x` with `0 < |x| < 1/32`, the word `w` of `x·2^512`
has `461 ≤ E ≤ 1529` and `2^128·|x|·log 10 = Zr`. -/
theorem as_word {x : Binary64} (hx : Fin64 x) (h0 : val x ≠ 0) (h1 : |val x| < 1 / 32) :
    461 ≤ arcE (wS (ExecFloat.Binary.toNatBits x)) ∧ arcE (wS (ExecFloat.Binary.toNatBits x)) ≤ 1529 ∧
      zr (wS (ExecFloat.Binary.toNatBits x)) = |val x| * Real.log 10 * 2 ^ 128 := by
  obtain ⟨fc, vc⟩ := v512
  set y : Binary64 := ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x) * ExecFloat.Binary.ofNatBits w2p512
    with hyd
  have hyx : y = x * ExecFloat.Binary.ofNatBits w2p512 := by rw [hyd, ExecFloat.Binary.ofNatBits_toNatBits]
  have hw : wS (ExecFloat.Binary.toNatBits x) = ExecFloat.Binary.toNatBits y := rfl
  -- `|x| ≥ 2^-1074` and `x·2^512` exact
  obtain ⟨m, e, hme, hm, he⟩ := onGrid_val hx
  have hm0 : m ≠ 0 := by rintro rfl; apply h0; rw [hme]; simp
  have hxa : (2 : ℝ) ^ (-1074 : ℤ) ≤ |val x| := by
    rw [hme, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ e)]
    have : (1 : ℝ) ≤ |(m : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hm0
    have h2 : (2 : ℝ) ^ (-1074 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) he
    nlinarith only [this, h2, (by positivity : (0 : ℝ) < 2 ^ e)]
  have hbig : |val x * val (ExecFloat.Binary.ofNatBits w2p512 : Binary64)| ≤ 2 ^ (1023 : ℤ) := by
    rw [vc, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 512)]
    have : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 := by norm_num
    rw [this]; nlinarith only [h1]
  have fy : Fin64 y := by rw [hyx]; exact mul_fin hx fc hbig
  have hg : OnGrid (val x * val (ExecFloat.Binary.ofNatBits w2p512 : Binary64)) := by
    refine ⟨m, e + 512, ?_, hm, by omega⟩
    rw [vc, hme, zpow_add₀ (by norm_num)]; norm_num; ring
  have vy : val y = val x * 2 ^ 512 := by rw [hyx, mul_exact (hyx ▸ fy) hg, vc]
  have hay : |val y| = |val x| * 2 ^ 512 := by rw [vy, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 512)]
  -- decode
  set w := ExecFloat.Binary.toNatBits y with hwd
  have hn : 2 ^ 52 ≤ w % 2 ^ 63 := by
    by_contra h
    have h1 := abs_val_lt_of_word (x := y) (by omega)
    have h2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val y| := by
      rw [hay]
      have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-1074 : ℤ) * 2 ^ 512 := by
        rw [show (2 : ℝ) ^ 512 = 2 ^ (512 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      nlinarith only [this, hxa]
    linarith only [h1, h2]
  have hv := val_word fy hn
  rw [← hwd] at hv
  have habs : |val y| = wordAbs (w % 2 ^ 63) := by
    rw [hv, abs_mul, abs_of_pos (wordAbs_pos _)]; split_ifs <;> simp
  have hwa : wordAbs (w % 2 ^ 63) = (arcM w : ℝ) * 2 ^ ((arcE w : ℤ) - 1075) := by
    unfold wordAbs arcM arcE
    rw [Nat.mod_mod_of_dvd _ (by norm_num)]
  have hEw : (w % 2 ^ 63 / 2 ^ 52 : ℕ) = arcE w := rfl
  obtain ⟨b1, b2⟩ := wordAbs_bounds (w % 2 ^ 63)
  rw [hEw, ← habs, hay] at b1 b2
  rw [hw]
  refine ⟨?_, ?_, ?_⟩
  · by_contra h
    have : (2 : ℝ) ^ ((arcE w : ℤ) - 1022) ≤ 2 ^ (-1074 : ℤ) * 2 ^ 512 := by
      rw [show (2 : ℝ) ^ 512 = 2 ^ (512 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith only [this, b2, hxa,
      mul_le_mul_of_nonneg_right hxa (by positivity : (0 : ℝ) ≤ 2 ^ 512)]
  · by_contra h
    have : (2 : ℝ) ^ (507 : ℤ) ≤ 2 ^ ((arcE w : ℤ) - 1023) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h3 : |val x| * 2 ^ 512 < 2 ^ (507 : ℤ) := by
      rw [show (2 : ℝ) ^ (507 : ℤ) = 1 / 32 * 2 ^ 512 by norm_num]
      exact mul_lt_mul_of_pos_right h1 (by positivity)
    linarith only [this, b1, h3]
  · unfold zr
    have e : (arcM w : ℝ) * Real.log 10 * 2 ^ ((arcE w : ℤ) - 1459) =
        (arcM w : ℝ) * 2 ^ ((arcE w : ℤ) - 1075) * Real.log 10 * 2 ^ (-384 : ℤ) := by
      rw [show (arcE w : ℤ) - 1459 = ((arcE w : ℤ) - 1075) + (-384) by ring, zpow_add₀ (by norm_num)]
      ring
    rw [e, ← hwa, ← habs, hay]
    rw [show (2 : ℝ) ^ (-384 : ℤ) = 1 / 2 ^ 384 by norm_num]
    ring

set_option maxRecDepth 100000 in
/-- **The output word**, for `N ∈ [2^128, 2^129)` and `s` within `2^-124·s` above `N·2^(ie' - 2176)`:
finite, below `2^63`, of value `RN(s)` when `s ± 2^-118·s` round alike. -/
theorem as_out {N ie' : ℕ} {s : ℝ} (hN1 : 2 ^ 128 ≤ N) (hN2 : N < 2 ^ 129) (h1 : 975 ≤ ie')
    (h2 : ie' ≤ 2044)
    (hz1 : s - s / 2 ^ 124 ≤ (N : ℝ) * 2 ^ ((ie' : ℤ) - 2176)) (hz2 : (N : ℝ) * 2 ^ ((ie' : ℤ) - 2176) ≤ s)
    (htmd : Model.roundAt fmt (s - s / 2 ^ 118) = Model.roundAt fmt (s + s / 2 ^ 118)) :
    a64Out (N % 2 ^ 128) ie' < 2 ^ 63 ∧ Fin64 (ExecFloat.Binary.ofNatBits (a64Out (N % 2 ^ 128) ie') : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (a64Out (N % 2 ^ 128) ie') : Binary64) = Model.roundAt fmt s := by
  have hR : N % 2 ^ 128 < 2 ^ 128 := Nat.mod_lt _ (by positivity)
  have hNR : 2 ^ 128 + N % 2 ^ 128 = N := by omega
  obtain ⟨-, hfin, hval, hk1, hQ53, he, hcase⟩ :=
    a64Out_spec (ie' := ie') hR (by omega) (by omega) (fun h => absurd h (by omega))
  have hlt : a64Out (N % 2 ^ 128) ie' < 2 ^ 63 := by
    have h := a64Out_le (R := N % 2 ^ 128) ie' hR
    have h3 : (ie' - 1026) * 2 ^ 52 ≤ 1018 * 2 ^ 52 := Nat.mul_le_mul_right _ (by omega)
    omega
  refine ⟨hlt, hfin, ?_⟩
  rw [hval]
  set k : ℕ := if 1026 ≤ ie' then 76 else 1102 - ie'
  have hek : (k : ℤ) + ((ie' : ℤ) - 2048) - 128 - k = (ie' : ℤ) - 2176 := by ring
  have hNc : (N : ℝ) * 2 ^ ((ie' : ℤ) - 2176) =
      ((2 ^ 128 + N % 2 ^ 128 : ℕ) : ℝ) * 2 ^ ((k : ℤ) + ((ie' : ℤ) - 2048) - 128 - k) := by rw [hek, hNR]
  have hc0 : (0 : ℝ) < 2 ^ ((ie' : ℤ) - 2176) := by positivity
  have hN0 : (2 : ℝ) ^ 128 ≤ N := by exact_mod_cast hN1
  have hN3 : (N : ℝ) < 2 ^ 129 := by exact_mod_cast hN2
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hz2
  -- `s < 2^(ie' - 2046)`
  have hsl : s < 2 ^ ((ie' : ℤ) - 2046) := by
    have a : (N : ℝ) * 2 ^ ((ie' : ℤ) - 2176) < 2 ^ ((ie' : ℤ) - 2047) := by
      rw [show (ie' : ℤ) - 2047 = 129 + ((ie' : ℤ) - 2176) by ring, zpow_add₀ (by norm_num)]
      exact mul_lt_mul_of_pos_right (by exact_mod_cast hN3) hc0
    have b : (2 : ℝ) ^ ((ie' : ℤ) - 2046) = 2 * 2 ^ ((ie' : ℤ) - 2047) := by
      rw [show (ie' : ℤ) - 2046 = 1 + ((ie' : ℤ) - 2047) by ring, zpow_add₀ (by norm_num)]; norm_num
    have c : s / 2 ^ 124 ≤ s / 2 := div_le_div_of_nonneg_left hs0.le (by norm_num) (by norm_num)
    linarith only [hz1, a, b, c, hs0]
  symm
  refine rn_of_halfUp (N := 2 ^ 128 + N % 2 ^ 128) (k := k) (s := s) hs0 hk1 (by rwa [← hNc])
    (by rwa [← hNc]) rfl hQ53 he ?_ ?_ htmd
  · rcases hcase with h | h
    · right
      rw [← hNc, h, show (ie' : ℤ) - 2048 - 52 + 52 = 128 + ((ie' : ℤ) - 2176) by ring, zpow_add₀ (by norm_num)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN1) hc0.le
    · exact Or.inl h.1
  · rcases hcase with h | h
    · rw [h, show (ie' : ℤ) - 2048 - 52 + 54 = (ie' : ℤ) - 2046 by ring]; exact hsl
    · rw [h.1]
      refine hsl.trans_le (zpow_le_zpow_right₀ (by norm_num) ?_)
      have := h.2; omega

set_option maxRecDepth 100000 in
/-- **The accurate path on `0 < |x| < 1/32`.** -/
theorem accPath_S (I : ℕ) (D : A64Data) {x : Binary64} (hx : Fin64 x) (h0 : val x ≠ 0)
    (ha : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fa0000000000000) :
    Fin64 (accF I D (Mathri.Expm1.wordOf x)) ∧
      val (accF I D (Mathri.Expm1.wordOf x)) = Model.roundAt fmt (e10m1 (val x)) := by
  set W := ExecFloat.Binary.toNatBits x with hWd
  have hW := toNatBits_lt64 x
  have h1 : |val x| < 1 / 32 := by
    have := (word_cmp hx (c := 0x3fa0000000000000) (by norm_num)).1 ha
    rwa [show wordAbs 0x3fa0000000000000 = 1 / 32 by unfold wordAbs; norm_num] at this
  obtain ⟨hE1, hE2, hzr⟩ := as_word hx h0 h1
  set w := wS W with hwd
  set ng := decide (2 ^ 63 ≤ W) with hng
  obtain ⟨g1, g2⟩ := ln10_mem'
  have hax : 0 < |val x| := abs_pos.2 h0
  have hz : zr w ≤ 29 / 400 * 2 ^ 128 := by
    rw [hzr]
    have : |val x| * Real.log 10 ≤ 29 / 400 := by nlinarith only [h1, g2, hax, g1]
    nlinarith only [this]
  obtain ⟨t1, t2, n1, n2⟩ := asN_spec (ng := ng) hE2 hz
  have hok : ASOK ng w := ⟨toNatBits_lt64 _, hE1, hE2, t1, t2⟩
  have hev : accF I D (Mathri.Expm1.wordOf x) = ExecFloat.Binary.ofNatBits (asW ng w) := accF_S I D hW ha hok
  rw [hev]
  -- the sign, and `y = |10^x - 1|`
  have hvs := val_word_sign x hx
  have hsg : (if ng then -1 else 1) * (zr w / 2 ^ 128) = val x * Real.log 10 := by
    rw [hzr, mul_div_assoc, div_self (by positivity), mul_one]
    by_cases hs : W < 2 ^ 63
    · have hd : ng = false := by rw [hng]; simp; omega
      rw [hd, abs_of_nonneg (hvs.1 hs)]; simp
    · have hd : ng = true := by rw [hng]; simp; omega
      rw [hd, abs_of_nonpos (hvs.2.1 (by omega))]; simp
  have hE10 : Real.exp (val x * Real.log 10) = (10 : ℝ) ^ val x := by
    rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
  rw [hsg, hE10] at n1 n2
  set Y := (10 : ℝ) ^ val x - 1 with hYd
  set y := |Y| with hyd
  -- the axiom on `y`
  have hlo : -(285971887188207 / 2 ^ 44 : ℝ) < val x := by
    have := neg_abs_le (val x); linarith only [this, h1]
  have hhi : (10 : ℝ) ^ val x - 1 < 2 ^ 1024 := by
    have : (10 : ℝ) ^ val x ≤ 10 ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [le_abs_self (val x), h1])
    rw [Real.rpow_one] at this; linarith only [this]
  have h16 : W ≠ 0x4030000000000000 := by omega
  have htmd := Mathri.TMD.exp10m1_tmd x hx h0 hlo hhi h16
  unfold Mathri.TMD.exp10m1B at htmd
  rw [← hYd, ← hyd] at htmd
  have hY0 : Y ≠ 0 := by
    rw [hYd, sub_ne_zero]
    rcases lt_or_gt_of_ne h0 with h' | h'
    · exact (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) h').ne
    · exact (Real.one_lt_rpow (by norm_num) h').ne'
  have hy0 : 0 < y := abs_pos.2 hY0
  have htmd' : Model.roundAt fmt (y - y / 2 ^ 118) = Model.roundAt fmt (y + y / 2 ^ 118) := by
    rcases le_or_gt 0 Y with hp | hn
    · rw [hyd, abs_of_nonneg hp]; rw [hyd, abs_of_nonneg hp] at htmd; exact htmd
    · rw [hyd, abs_of_neg hn]; rw [hyd, abs_of_neg hn] at htmd
      rw [show -Y - -Y / 2 ^ 118 = -(Y + -Y / 2 ^ 118) by ring,
        show -Y + -Y / 2 ^ 118 = -(Y - -Y / 2 ^ 118) by ring,
        Model.roundAt_neg_nearest, Model.roundAt_neg_nearest, htmd]
  -- the output
  have hB : asB ng w ≤ 1 := by unfold asB; omega
  have hN : 2 ^ 128 ≤ asN ng w ∧ asN ng w < 2 ^ 129 := by
    unfold asN; unfold asB at hB ⊢
    split_ifs with h <;> omega
  have hNe : (asN ng w : ℝ) * 2 ^ asB ng w * 2 ^ ((arcE w : ℤ) - 1662) =
      (asN ng w : ℝ) * 2 ^ (((arcE w + 514 + asB ng w : ℕ) : ℤ) - 2176) := by
    rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 2; push_cast; ring
  rw [hNe] at n1 n2
  obtain ⟨olt, ofin, oval⟩ := as_out hN.1 hN.2 (by omega) (by omega) n1 n2 htmd'
  unfold asW
  by_cases hs : W < 2 ^ 63
  · have hd : ng = false := by rw [hng]; simp; omega
    rw [hd]; rw [hd] at oval ofin
    simp only [Bool.false_eq_true, ite_false, add_zero]
    refine ⟨ofin, ?_⟩
    rw [oval, hyd, abs_of_nonneg]
    · rfl
    · have hp : 0 ≤ val x := hvs.1 hs
      have : (1 : ℝ) ≤ 10 ^ val x := Real.one_le_rpow (by norm_num) hp
      rw [hYd]; linarith only [this]
  · have hd : ng = true := by rw [hng]; simp; omega
    rw [hd]; rw [hd] at oval ofin olt
    simp only [ite_true]
    obtain ⟨nf, nv⟩ := neg_word (w := a64Out (asN true w % 2 ^ 128) (arcE w + 514 + asB true w) + 2 ^ 63)
      (by omega) (by omega)
    rw [Nat.add_sub_cancel] at nf nv
    have f2 := nf.2 ofin
    refine ⟨f2, ?_⟩
    rw [nv f2, oval, hyd]
    have hn : val x ≤ 0 := hvs.2.1 (by omega)
    have : (10 : ℝ) ^ val x ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) hn
    rw [abs_of_nonpos (by rw [hYd]; linarith only [this]), Model.roundAt_neg_nearest, neg_neg]
    rfl

end Mathri.Exp10m1
