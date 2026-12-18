/-
The kernel of `exp_cr`'s fast path in the caller's mode (`Mathri.Exp.acKer`): for a finite binary64
`x` with `|x| < 708` and any mode `m`, the kernel returns `(th, fl, sb)` with `sb` encoding the
exponent `ie` in `[-1022, 1021]`, `1 ≤ th ≤ 2`, `|fl| ≤ th/2^12` and `th + fl` within `13·th/2^65` of
`e^x/2^ie = 2^(x/log 2 - ie)` (`acKer_spec`).
-/
module

public import Mathri.Exp.F64.CR.AnyFn
public import Mathri.Exp.F64.Kernel
import Mathri.Exp.F64.CR.AnyRed
import Mathri.Exp.F64.CR.AnyErr
import Mathri.Exp2.F64.AnyMode.Poly
import Mathri.F64.Bits
import Mathri.F64.Err
public import Mathri.F64.Mode
import Mathri.Real.Exp
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

set_option maxHeartbeats 1000000 in
/-- **The table product in any mode**: `th` in `[1, 2]`, `|tl| ≤ (2 + th)/2^52 + 2^-98`, and
`th + tl` within `2^-96` of `2^(i0/64)·2^(i1/4096)`. -/
theorem acTab_prod {W : E64Words} {c1 c2 c3 c4 : ℚ} (hI : E64Inst W c1 c2 c3 c4) (m : Mode)
    {i0 i1 : ℕ} (hi0 : i0 < 64) (hi1 : i1 < 64) :
    Fin64 (acTT m (tabW W.T0h i0) (tabW W.T0l i0) (tabW W.T1h i1) (tabW W.T1l i1)).1 ∧
      Fin64 (acTT m (tabW W.T0h i0) (tabW W.T0l i0) (tabW W.T1h i1) (tabW W.T1l i1)).2 ∧
      1 ≤ val (acTT m (tabW W.T0h i0) (tabW W.T0l i0) (tabW W.T1h i1) (tabW W.T1l i1)).1 ∧
      val (acTT m (tabW W.T0h i0) (tabW W.T0l i0) (tabW W.T1h i1) (tabW W.T1l i1)).1 ≤ 2 ∧
      |val (acTT m (tabW W.T0h i0) (tabW W.T0l i0) (tabW W.T1h i1) (tabW W.T1l i1)).2| ≤
        (2 + val (acTT m (tabW W.T0h i0) (tabW W.T0l i0) (tabW W.T1h i1) (tabW W.T1l i1)).1) /
          2 ^ 52 + 1 / 2 ^ 98 ∧
      |val (acTT m (tabW W.T0h i0) (tabW W.T0l i0) (tabW W.T1h i1) (tabW W.T1l i1)).1 +
        val (acTT m (tabW W.T0h i0) (tabW W.T0l i0) (tabW W.T1h i1) (tabW W.T1l i1)).2 -
        (2 : ℝ) ^ ((i0 : ℝ) / 64) * (2 : ℝ) ^ ((i1 : ℝ) / 4096)| ≤ 1 / 2 ^ 96 := by
  obtain ⟨-, -, hT0⟩ := e64Tab_spec (by norm_num) hI.tab0
  obtain ⟨-, -, hT1⟩ := e64Tab_spec (by norm_num) hI.tab1
  obtain ⟨fa, fal, ha1, ha2, hal, hA⟩ := hT0 i0 hi0
  obtain ⟨fb, fbl, hb1, hb2, hbl, hB⟩ := hT1 i1 hi1
  push_cast at ha2 hb2 hA hB
  set t0h := tabW W.T0h i0
  set t0l := tabW W.T0l i0
  set t1h := tabW W.T1h i1
  set t1l := tabW W.T1l i1
  set a := val t0h with had
  set al := val t0l with hald
  set b := val t1h with hbd
  set bl := val t1l with hbld
  have hab : a * b ≤ 19785 / 10000 * (101072 / 100000) :=
    mul_le_mul ha2 hb2 (by linarith only [hb1]) (by norm_num)
  have hab1 : 1 ≤ a * b := by nlinarith only [ha1, hb1]
  have haa : |a| ≤ 2 := by rw [abs_of_pos (by linarith only [ha1])]; linarith only [ha2]
  have hba : |b| ≤ 2 := by rw [abs_of_pos (by linarith only [hb1])]; linarith only [hb2]
  have hala : |al| ≤ 1 := hal.trans (by linarith only [ha2])
  have hbla : |bl| ≤ 1 := hbl.trans (by linarith only [hb2])
  -- th
  obtain ⟨fth, eth0, -⟩ := rm_mul m fa fb haa hba (by norm_num)
  have hth : acTT m t0h t0l t1h t1l = (ExecFloat.Binary.mul t0h t1h m, (acTT m t0h t0l t1h t1l).2) :=
    rfl
  set th := ExecFloat.Binary.mul t0h t1h m with hthd
  have habA : |a * b| ≤ 2 ^ (1023 : ℤ) := by
    rw [abs_of_pos (by linarith only [hab1])]; exact hab.trans (by norm_num)
  obtain ⟨-, vth⟩ := mulM_spec m fa fb habA
  have g1 : OnGrid (1 : ℝ) := by simpa using onGrid_int 1 (by norm_num)
  have g2 : OnGrid (2 : ℝ) := by simpa using onGrid_int 2 (by norm_num)
  obtain ⟨hth1, hth2⟩ := roundAtM_between m g1 g2 hab1 (by linarith only [hab])
  rw [← vth] at hth1 hth2
  have eth : |val th - a * b| ≤ 1 / 2 ^ 51 := by
    have := weakM eth0
    rw [abs_of_pos (by linarith only [hab1] : (0 : ℝ) < a * b)] at this
    linarith only [this, hab]
  have htha : |val th| ≤ 2 := by rw [abs_of_pos (by linarith only [hth1])]; exact hth2
  -- tl
  have hnth : |val (-th)| ≤ 2 := by rw [val_neg fth, abs_neg]; exact htha
  obtain ⟨fe1, ee1, ae1⟩ := rm_fma m fa fb (neg_fin fth) haa hba hnth (by norm_num)
  rw [val_neg fth] at ee1
  obtain ⟨fm1, em1, am1⟩ := rm_mul m fa fbl haa hbla (by norm_num)
  obtain ⟨fm2, em2, am2⟩ := rm_mul m fal fb hala hba (by norm_num)
  obtain ⟨fmm, emm, amm⟩ := rm_add m fm1 fm2 am1 am2 (by norm_num)
  obtain ⟨ftl, etl, -⟩ := rm_add m fe1 fmm ae1 amm (by norm_num)
  have hTT : (acTT m t0h t0l t1h t1l).2 = ExecFloat.Binary.add
      (ExecFloat.Binary.fma t0h t1h (-th) m)
      (ExecFloat.Binary.add (ExecFloat.Binary.mul t0h t1l m) (ExecFloat.Binary.mul t0l t1h m) m)
      m := rfl
  rw [hth, hTT]
  obtain ⟨r1, r2⟩ := acTl_real ha1 ha2 hb1 hb2 hal hbl eth (weakM ee1) (weakM em1)
    (weakM em2) (weakM emm) (weakM etl)
  refine ⟨fth, ftl, hth1, hth2, r1, ?_⟩
  -- against `T0·T1`
  have hAp : 0 ≤ a + al := by have := (abs_le.1 hal).1; linarith only [this, ha1]
  have hBp : 0 ≤ b + bl := by have := (abs_le.1 hbl).1; linarith only [this, hb1]
  have hA2 : a + al ≤ 2 := by have := (abs_le.1 hal).2; linarith only [this, ha2]
  have hB2 : b + bl ≤ 2 := by have := (abs_le.1 hbl).2; linarith only [this, hb2]
  have := e64TT hAp hA2 hBp hB2 hA hB
  have e : val th + val (ExecFloat.Binary.add (ExecFloat.Binary.fma t0h t1h (-th) m)
      (ExecFloat.Binary.add (ExecFloat.Binary.mul t0h t1l m) (ExecFloat.Binary.mul t0l t1h m) m)
      m) - (2 : ℝ) ^ ((i0 : ℝ) / 64) * (2 : ℝ) ^ ((i1 : ℝ) / 4096) =
      (val th + val (ExecFloat.Binary.add (ExecFloat.Binary.fma t0h t1h (-th) m)
      (ExecFloat.Binary.add (ExecFloat.Binary.mul t0h t1l m) (ExecFloat.Binary.mul t0l t1h m) m)
      m) - (a + al) * (b + bl)) + ((a + al) * (b + bl) -
        (2 : ℝ) ^ ((i0 : ℝ) / 64) * (2 : ℝ) ^ ((i1 : ℝ) / 4096)) := by ring
  rw [e]; refine (abs_add_le _ _).trans ?_
  linarith only [r2, this]

set_option maxHeartbeats 1000000 in
/-- **The kernel in any mode**: as `Mathri.Exp2.E64KerOK` on `x/log 2`, with `th` in `[1, 2]`,
`ie` in `[-1022, 1021]` and the error `13·th/2^65`. -/
theorem acKer_spec {E : E64eWords} {inv : ℚ} {M : ℕ} {l2l c3 c4 : ℚ}
    (hI : Ef64Inst E inv M l2l c3 c4) (m : Mode) {x : Binary64} (hx : Fin64 x)
    (hxa : |val x| < 708) :
    ∃ ie : ℤ, -1022 ≤ ie ∧ ie ≤ 1021 ∧
      ((acKer E m x).2.2 >>> 12) <<< 52 = BitVec.ofInt 64 (ie * 2 ^ 52) ∧
      Fin64 (acKer E m x).1 ∧ Fin64 (acKer E m x).2.1 ∧
      1 ≤ val (acKer E m x).1 ∧ val (acKer E m x).1 ≤ 2 ∧
      |val (acKer E m x).2.1| ≤ val (acKer E m x).1 / 2 ^ 12 ∧
      |val (acKer E m x).1 + val (acKer E m x).2.1 - (2 : ℝ) ^ (val x / Real.log 2 - ie)| ≤
        13 * val (acKer E m x).1 / 2 ^ 65 := by
  obtain ⟨a1, a2, a3, a4, hB⟩ := hI.base
  obtain ⟨k, hk1, hk2, hmod, hzf, hzz, hzt⟩ := acRed_spec hI.red m hx hxa
  obtain ⟨ie, i0, i1, hi0, hi1, hk, hx0, hx1, hsc⟩ :=
    e64_bits _ (toNatBits_lt64 (acS E m x)) k hk1 hk2 hmod
  obtain ⟨hl0, -, -⟩ := e64Tab_spec (by norm_num) hB.tab0
  obtain ⟨hl0', -, -⟩ := e64Tab_spec (by norm_num) hB.tab1
  obtain ⟨-, hl1, -⟩ := e64Tab_spec (by norm_num) hB.tab0
  obtain ⟨-, hl1', -⟩ := e64Tab_spec (by norm_num) hB.tab1
  have t0 : tabF E.W.T0h (acSB E m x >>> 6) = tabW E.W.T0h i0 := by
    unfold tabF acSB; rw [hl0, hx0]
  have t0' : tabF E.W.T0l (acSB E m x >>> 6) = tabW E.W.T0l i0 := by
    unfold tabF acSB; rw [hl1, hx0]
  have t1 : tabF E.W.T1h (acSB E m x) = tabW E.W.T1h i1 := by unfold tabF acSB; rw [hl0', hx1]
  have t1' : tabF E.W.T1l (acSB E m x) = tabW E.W.T1l i1 := by unfold tabF acSB; rw [hl1', hx1]
  set tt := acTT m (tabW E.W.T0h i0) (tabW E.W.T0l i0) (tabW E.W.T1h i1) (tabW E.W.T1l i1)
    with httd
  set z := acZ E m x with hzd
  have hK : acKer E m x = (tt.1, acFl m tt.1 tt.2 z (acQ E m z), acSB E m x) := by
    simp only [acKer]; rw [t0, t0', t1, t1']
  rw [hK]
  obtain ⟨fth, ftl, h1, h2, htl, hH⟩ := acTab_prod hB m hi0 hi1
  rw [← httd] at fth ftl h1 h2 htl hH
  set th := tt.1
  set tl := tt.2
  set zt := val x - k * Real.log 2 / 4096 with hztd
  have hz : |val z| ≤ 1 / 5899 := by
    have := abs_le_of_sub hzz; linarith only [this, hzt]
  -- the polynomial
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
  have b2 : |val (d64 E.wC2)| ≤ 1 := by rw [v2]; norm_num
  have b3 : |val (d64 E.wC3)| ≤ 1 := by
    rw [v3]; have := abs_le_of_sub r3; norm_num at this ⊢; linarith only [this]
  have b4 : |val (d64 E.wC4)| ≤ 1 := by
    rw [v4]; have := abs_le_of_sub r4; norm_num at this ⊢; linarith only [this]
  have hz1 : |val z| ≤ 1 := by linarith only [hz]
  obtain ⟨g1, e1, a1'⟩ := rm_fma m hzf f4 f3 hz1 b4 b3 (by norm_num)
  obtain ⟨g2, e2, -⟩ := rm_fma m hzf g1 f2 hz1 (a1'.trans (by norm_num : 2 * (1 * 1 + 1) + 1 ≤ (5 : ℝ)))
    b2 (by norm_num)
  have a2' : |val (ExecFloat.Binary.fma z (ExecFloat.Binary.fma z (d64 E.wC4) (d64 E.wC3) m)
      (d64 E.wC2) m)| ≤ 13 := by
    obtain ⟨-, -, h⟩ := rm_fma m hzf g1 f2 hz1
      (a1'.trans (by norm_num : 2 * (1 * 1 + 1) + 1 ≤ (5 : ℝ))) b2 (by norm_num)
    linarith only [h]
  obtain ⟨gq, eq, aq⟩ := rm_mul m hzf g2 hz1 a2' (by norm_num)
  rw [v4, v3] at e1
  rw [v2] at e2
  have hq : acQ E m z = ExecFloat.Binary.mul z (ExecFloat.Binary.fma z
      (ExecFloat.Binary.fma z (d64 E.wC4) (d64 E.wC3) m) (d64 E.wC2) m) m := rfl
  rw [← hq] at gq eq aq
  obtain ⟨hqq, hqa⟩ := acQ_real hz r3 r4 (weakM e1) (weakM e2) (weakM eq)
  have hE := acApprox hz hzz r3 r4
  -- the last operations
  have htha : |val th| ≤ 2 := by rw [abs_of_pos (by linarith only [h1])]; exact h2
  have hqb : |val (acQ E m z)| ≤ 1 := by
    have := abs_le_of_sub hqq; linarith only [this, hqa]
  have htla : |val tl| ≤ 1 := by
    have : (2 + val th) / 2 ^ 52 + 1 / 2 ^ 98 ≤ 1 := by
      rw [div_add_div _ _ (by norm_num) (by norm_num), div_le_one (by norm_num)]
      linarith only [h2]
    linarith only [htl, this]
  obtain ⟨gtz, etz, atz⟩ := rm_mul m fth hzf htha hz1 (by norm_num)
  obtain ⟨gw, ew, aw⟩ := rm_fma m gtz gq gtz atz hqb atz (by norm_num)
  obtain ⟨gfl, efl, -⟩ := rm_add m gw ftl aw htla (by norm_num)
  have hfl : acFl m th tl z (acQ E m z) = ExecFloat.Binary.add (ExecFloat.Binary.fma
      (ExecFloat.Binary.mul th z m) (acQ E m z) (ExecFloat.Binary.mul th z m) m) tl m := rfl
  rw [← hfl] at gfl efl
  obtain ⟨hm1, hm2⟩ := acMain_real h1 htl hH hz hqq hqa hE (weakM etz) (weakM ew) (weakM efl)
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
  -- `ie` against `x/log 2`
  have hzt' : |zt / Real.log 2| ≤ 1 / 4000 := by
    rw [abs_div, abs_of_pos hL0, div_le_iff₀ hL0]
    have := Real.log_two_gt_d9
    linarith only [hzt, this]
  obtain ⟨hz3, hz4⟩ := abs_le.1 hzt'
  have hXe : val x / Real.log 2 = ie + (i0 : ℝ) / 64 + (i1 : ℝ) / 4096 + zt / Real.log 2 := by
    linarith only [hX]
  have hXa : |val x / Real.log 2| ≤ 10215 / 10 := by
    rw [abs_div, abs_of_pos hL0, div_le_iff₀ hL0]
    have := Real.log_two_gt_d9
    linarith only [hxa, this]
  obtain ⟨hXa1, hXa2⟩ := abs_le.1 hXa
  refine ⟨ie, ?_, ?_, hsc, fth, gfl, h1, h2, hm2, ?_⟩
  · have : (-1023 : ℝ) < ie := by linarith only [hXe, hXa1, hi0r, hi1r, hz4]
    have : (-1023 : ℤ) < ie := by exact_mod_cast this
    omega
  · have : (ie : ℝ) < 1022 := by linarith only [hXe, hXa2, hi0p, hi1p, hz3]
    have : ie < (1022 : ℤ) := by exact_mod_cast this
    omega
  · rw [h2X]; exact hm1

end Mathri.Exp
