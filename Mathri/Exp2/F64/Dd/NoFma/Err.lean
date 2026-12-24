/-
**`ddExp2N`'s error** (`Mathri.Exp2.ddExp2N_err`): `ddExp2_err`'s proof with the FMA-free pieces
of `Mathri.Exp2.F64.Dd.NoFma.Parts` and `Mathri.Exp2.F64.Dd.NoFma.Series`; `ddExp2`'s bound.
-/
module

public import Mathri.Exp2.F64.Dd.NoFma
public import Mathri.Exp2.F64.Table
import Mathri.Exp2.F64.Dd.Coef
import Mathri.Exp2.F64.Dd.Parts
import Mathri.Exp2.F64.Dd.NoFma.Parts
import Mathri.Exp2.F64.Dd.Series
import Mathri.Exp2.F64.Dd.NoFma.Series
import Mathri.F64.TwoProd
import Mathri.Exp2.F64.Red
import Mathri.Exp2.F64.Err
import Mathri.F64.TwoSum
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.F64.FastSum
import Mathri.F64.Bits
import Mathri.Real.Exp2

public section

namespace Mathri.Exp2


open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp2.DdExp
open Mathri.Log2 (DdWords ddQOK)

set_option exponentiation.threshold 2000

attribute [local irreducible] ExecFloat.Binary.add ExecFloat.Binary.sub ExecFloat.Binary.mul
  ExecFloat.Binary.fma ExecFloat.Binary.ofNatBits dkP ddStepN tabF

/-! ## The whole -/

/-- **`ddExp2N`'s error, its exponent `K` and `K`'s range**: `ddExp2_err`'s conclusion. -/
theorem ddExp2N_err {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4)
    {Q : DdWords} (hQ : ddQOK Q = true) {Xh Xl : Binary64} (fXh : Fin64 Xh) (fXl : Fin64 Xl)
    (hlo : -1021 < val Xh) (hhi : val Xh < 1022) (hXl : |val Xl| ≤ |val Xh| / 2 ^ 52) :
    ∃ K : ℤ, (((ddExp2N E Q Xh Xl).2.2 >>> 12) <<< 52) = BitVec.ofInt 64 (K * 2 ^ 52) ∧
      Fin64 (ddExp2N E Q Xh Xl).1 ∧ Fin64 (ddExp2N E Q Xh Xl).2.1 ∧
      1 / 2 ≤ val (ddExp2N E Q Xh Xl).1 ∧ val (ddExp2N E Q Xh Xl).1 ≤ 2 ∧
      |val (ddExp2N E Q Xh Xl).2.1| ≤ val (ddExp2N E Q Xh Xl).1 / 2 ^ 50 ∧
      |(val (ddExp2N E Q Xh Xl).1 + val (ddExp2N E Q Xh Xl).2.1) * 2 ^ K -
          (2 : ℝ) ^ (val Xh + val Xl)| ≤
        (2 : ℝ) ^ (val Xh + val Xl) * (127 / 128) / 2 ^ 93 ∧
      val Xh - 1 + 1 / 8192 ≤ K ∧ K ≤ val Xh + 1 / 8192 := by

  have L1 : Real.log 2 ≤ 6931472 / 10000000 := by
    have := Real.log_two_lt_d9; linarith only [this]
  -- the reduction
  obtain ⟨k, hk1, hk2, hzf, hzv, hkX, hmod⟩ :=
    e64_red fXh (by linarith only [hlo]) (by linarith only [hhi])
  obtain ⟨ie, i0, i1, hi0, hi1, hk, hx0, hx1, hsc⟩ :=
    e64_bits _ (toNatBits_lt64 (Xh + d64 wSH64)) k hk1 hk2 hmod
  obtain ⟨hl0, -, -⟩ := e64Tab_spec (by norm_num) hE.tab0
  obtain ⟨hl0', -, -⟩ := e64Tab_spec (by norm_num) hE.tab1
  obtain ⟨-, hl1, -⟩ := e64Tab_spec (by norm_num) hE.tab0
  obtain ⟨-, hl1', -⟩ := e64Tab_spec (by norm_num) hE.tab1
  obtain ⟨rh0, hrh0d⟩ : ∃ z, z = Xh - (Xh + d64 wSH64 - d64 wSH64) := ⟨_, rfl⟩
  rw [← hrh0d] at hzf
  rw [← hrh0d] at hzv
  obtain ⟨sb, hsbd⟩ : ∃ z, z = word64 (Xh + d64 wSH64) := ⟨_, rfl⟩
  have t0 : tabF E.T0h (sb >>> 6) = tabW E.T0h i0 := by
    unfold tabF; rw [hl0, hsbd]; unfold word64; rw [hx0]
  have t0' : tabF E.T0l (sb >>> 6) = tabW E.T0l i0 := by
    unfold tabF; rw [hl1, hsbd]; unfold word64; rw [hx0]
  have t1 : tabF E.T1h sb = tabW E.T1h i1 := by
    unfold tabF; rw [hl0', hsbd]; unfold word64; rw [hx1]
  have t1' : tabF E.T1l sb = tabW E.T1l i1 := by
    unfold tabF; rw [hl1', hsbd]; unfold word64; rw [hx1]
  have arh0 : |val rh0| ≤ 1 / 8192 := by rw [hzv]; exact hkX
  have aXl : |val Xl| ≤ 1 / 2 ^ 42 := by
    have : |val Xh| ≤ 1022 := abs_le.2 ⟨by linarith only [hlo], by linarith only [hhi]⟩
    linarith only [this, hXl]
  -- TwoSum
  have s0 : |val rh0 + val Xl| ≤ 1 / 8192 + 1 / 2 ^ 42 := abs_le_add arh0 aXl
  obtain ⟨frh, erh, arh⟩ := add_b hzf fXl s0 (by norm_num)
  obtain ⟨rh, hrhd⟩ : ∃ z, z = rh0 + Xl := ⟨_, rfl⟩
  rw [← hrhd] at frh
  rw [← hrhd] at erh
  rw [← hrhd] at arh
  have arh' : |val rh| ≤ 1 / 8192 + 1 / 2 ^ 41 := arh.trans (by norm_num)
  have s1 : |val rh - val rh0| ≤ 1 / 4096 + 1 / 2 ^ 40 :=
    (abs_sub _ _).trans ((add_le_add arh' arh0).trans (by norm_num))
  obtain ⟨fbb, -, abb⟩ := sub_b frh hzf s1 (by norm_num)
  obtain ⟨bb, hbbd⟩ : ∃ z, z = rh - rh0 := ⟨_, rfl⟩
  rw [← hbbd] at fbb
  rw [← hbbd] at abb
  have abb' : |val bb| ≤ 1 / 2048 := abb.trans (by norm_num)
  have s2 : |val rh - val bb| ≤ 1 / 1024 :=
    (abs_sub _ _).trans ((add_le_add arh' abb').trans (by norm_num))
  obtain ⟨fc1, -, ac1⟩ := sub_b frh fbb s2 (by norm_num)
  have ac1' : |val (rh - bb)| ≤ 1 / 512 := ac1.trans (by norm_num)
  have s3 : |val rh0 - val (rh - bb)| ≤ 1 / 256 :=
    (abs_sub _ _).trans ((add_le_add arh0 ac1').trans (by norm_num))
  obtain ⟨fc2, -, ac2⟩ := sub_b hzf fc1 s3 (by norm_num)
  have s4 : |val Xl - val bb| ≤ 1 / 1024 :=
    (abs_sub _ _).trans ((add_le_add aXl abb').trans (by norm_num))
  obtain ⟨fc3, -, ac3⟩ := sub_b fXl fbb s4 (by norm_num)
  have s5 : |val (rh0 - (rh - bb)) + val (Xl - bb)| ≤ 1 / 64 :=
    (abs_le_add ac2 ac3).trans (by norm_num)
  obtain ⟨frl, -, -⟩ := add_b fc2 fc3 s5 (by norm_num)
  obtain ⟨rl, hrld⟩ : ∃ z, z = (rh0 - (rh - bb)) + (Xl - bb) := ⟨_, rfl⟩
  rw [← hrld] at frl
  have vrl : val rl = val rh0 + val Xl - val rh := by
    rw [hrld, hbbd, hrhd]
    exact twoSum_fin hzf fXl (hrhd ▸ frh) (by rw [← hrhd, ← hbbd]; exact fbb)
      (by rw [← hrhd, ← hbbd]; exact fc1) (by rw [← hrhd, ← hbbd]; exact fc2)
      (by rw [← hrhd, ← hbbd]; exact fc3) (by rw [← hrhd, ← hbbd, ← hrld]; exact frl)
  have arl : |val rl| ≤ 1 / 2 ^ 64 := by
    have e : val rl = -(val rh - (val rh0 + val Xl)) := by rw [vrl]; ring
    rw [e, abs_neg]; exact erh.trans (by norm_num)
  have ar : |val rh| ≤ 1 / 8000 := arh'.trans (by norm_num)
  obtain ⟨oh, ol2, foh, fol2, boh, aol2, eN', heq⟩ := series_errN hQ frh frl arh' arl
  set A := (2 : ℝ) ^ val rh * (2 : ℝ) ^ val rl with hAd
  have A1 : 999 / 1000 ≤ A := by
    have e : A = (2 : ℝ) ^ (val rh0 + val Xl) := by
      rw [hAd, ← Mathri.Real.two_rpow_add, vrl]; congr 1; ring
    have h1 := Mathri.Real.two_rpow_le (show (-(1 / 2 ^ 12) : ℝ) ≤ val rh0 + val Xl by
      have := (abs_le.1 s0).1; linarith only [this])
    have h2 : (999 / 1000 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2 ^ 12) : ℝ) := by
      rw [Mathri.Real.two_rpow_eq]
      refine le_trans ?_ (Real.add_one_le_exp _)
      linarith only [L1]
    rw [e]; exact h2.trans h1
  -- the table and the product
  have tab := table_errN hE hi0 hi1
  simp only at tab
  obtain ⟨th, hthd⟩ : ∃ z, z = tabW E.T0h i0 * tabW E.T1h i1 := ⟨_, rfl⟩
  rw [← hthd] at tab
  obtain ⟨tl, htld⟩ : ∃ z, z = dkP (tabW E.T0h i0) (tabW E.T1h i1) th +
      (tabW E.T0h i0 * tabW E.T1l i1 + tabW E.T0l i0 * tabW E.T1h i1) := ⟨_, rfl⟩
  rw [← htld] at tab
  obtain ⟨fth, ftl, th1, th2, htl, hT⟩ := tab
  set T := (2 : ℝ) ^ ((i0 : ℝ) / 64) * (2 : ℝ) ^ ((i1 : ℝ) / 4096) with hTd
  have T1 : 1 ≤ T := by
    have a := Mathri.Real.two_rpow_le (show (0 : ℝ) ≤ (i0 : ℝ) / 64 by positivity)
    have b := Mathri.Real.two_rpow_le (show (0 : ℝ) ≤ (i1 : ℝ) / 4096 by positivity)
    rw [Real.rpow_zero] at a b
    have := mul_le_mul a b zero_le_one (zero_le_one.trans a)
    rw [one_mul] at this; exact this
  have athv : |val th| ≤ 19998 / 10000 := by
    rw [abs_of_pos (by linarith only [th1])]; exact th2
  have aoh : |val oh| ≤ 10001 / 10000 := by
    have e : val oh = (val oh - 1) + 1 := by ring
    rw [e]; refine (abs_le_add boh (le_of_eq abs_one)).trans ?_; norm_num
  have prod := prod_errN fth ftl foh fol2 th1 th2 htl boh aol2
  simp only at prod
  obtain ⟨Rh, hRhd⟩ : ∃ z, z = th * oh := ⟨_, rfl⟩
  rw [← hRhd] at prod
  obtain ⟨Rl, hRld⟩ : ∃ z, z = dkP th oh Rh + (th * ol2 + tl * oh) := ⟨_, rfl⟩
  rw [← hRld] at prod
  obtain ⟨fRh, fRl, Rhlo, Rhhi, aRl, eR⟩ := prod
  -- against `T·A`
  have eTA : |val Rh + val Rl - T * A| ≤ T * A * (127 / 128) / 2 ^ 93 := by
    have T0 : 0 ≤ T := by linarith only [T1]
    have A0 : 0 ≤ A := by linarith only [A1]
    have athtl : |val th + val tl| ≤ T * (1 + 4 / 2 ^ 100) := by
      have e : val th + val tl = (val th + val tl - T) + T := by ring
      rw [e]
      refine (abs_le_add hT (le_of_eq (abs_of_nonneg T0))).trans ?_
      linarith only [T0]
    have x1 := abs_le_mul athtl eN'
    have x2 := abs_le_mul hT (le_of_eq (abs_of_nonneg A0))
    have e : val Rh + val Rl - T * A =
        (val Rh + val Rl - (val th + val tl) * (val oh + val ol2)) +
        (val th + val tl) * (val oh + val ol2 - A) + (val th + val tl - T) * A := by ring
    rw [e]
    refine (abs_add_le _ _).trans (((add_le_add (abs_add_le _ _) le_rfl)).trans ?_)
    have n : (1 + 4 / 2 ^ 100) * ((955 / 1000) / 2 ^ 93) + 1 / 2 ^ 100 ≤
        (999 / 1000) * ((127 / 128) / 2 ^ 93 - (31 / 10) / 2 ^ 100 : ℝ) := by norm_num
    have n2 : (999 / 1000) * ((127 / 128) / 2 ^ 93 - (31 / 10) / 2 ^ 100 : ℝ) ≤
        A * ((127 / 128) / 2 ^ 93 - (31 / 10) / 2 ^ 100) :=
      mul_le_mul_of_nonneg_right A1 (by norm_num)
    have n3 := mul_le_mul_of_nonneg_left (n.trans n2) T0
    have n4 : (1 / 2 ^ 100 : ℝ) ≤ T * (1 / 2 ^ 100) :=
      le_mul_of_one_le_left (by norm_num) T1
    linarith only [eR, x1, x2, n3, n4]
  -- assemble
  have hK : ddExp2N E Q Xh Xl = (Rh, Rl, sb) := by
    rw [heq E Xh Xl (by rw [hrhd, hrh0d]) (by rw [hrld, hbbd, hrh0d])]
    simp only [← hsbd, t0, t0', t1, t1', ← hthd]
    rw [hRld, hRhd, htld, hthd]
  rw [hK]
  dsimp only
  have hkr : (k : ℝ) = 4096 * ie + 64 * i0 + i1 := by rw [hk]; push_cast; ring
  have h2X : (2 : ℝ) ^ (val Xh + val Xl) = T * A * 2 ^ ie := by
    have e : val Xh + val Xl =
        (i0 : ℝ) / 64 + (i1 : ℝ) / 4096 + (val rh + val rl) + ie := by
      rw [vrl, hzv, hkr]; ring
    rw [e, Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_add,
      Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_int]
  have hi0r : (i0 : ℝ) ≤ 63 := by exact_mod_cast (show i0 ≤ 63 by omega)
  have hi1r : (i1 : ℝ) ≤ 63 := by exact_mod_cast (show i1 ≤ 63 by omega)
  have hi0p : (0 : ℝ) ≤ i0 := Nat.cast_nonneg _
  have hi1p : (0 : ℝ) ≤ i1 := Nat.cast_nonneg _
  obtain ⟨hk3, hk4⟩ := abs_le.1 hkX
  refine ⟨ie, by rw [hsbd]; exact hsc, fRh, fRl, Rhlo, Rhhi, aRl, ?_, ?_, ?_⟩
  · have e2 : (0 : ℝ) < 2 ^ ie := two_zpow_pos ie
    rw [h2X, show (val Rh + val Rl) * 2 ^ ie - T * A * 2 ^ ie =
      (val Rh + val Rl - T * A) * 2 ^ ie by ring, abs_mul, abs_of_pos e2]
    have := mul_le_mul_of_nonneg_right eTA e2.le
    linarith only [this]
  · linarith only [hk4, hkr, hi0r, hi1r]
  · linarith only [hk3, hkr, hi0p, hi1p]

end Mathri.Exp2
