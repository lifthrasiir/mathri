/-
A cheaper end of the programs of every mode of `exp2`, `exp` and `exp10` with FMA for `p1`: in place of the
correction that makes them faithful, `fma(t, q - B, t)`, with `B = 56·2^-60` above the error of `t + t·q`
(`53·2^-60`, relatively). The value that is rounded is then never above the exact one, so that its rounding
stays within one ulp *of the exact value* even where that lies just below a power of two, and the whole within 2
ulp (`bias_of`).
-/
module

public import Mathri.Exp.F64.AnyMode.Fn
public import Mathri.Exp10.F64.AnyMode.Fn
public import Mathri.Exp2.F64.AnyMode.Inst
import Mathri.Exp.F64.AnyMode.Kernel
import Mathri.Exp10.F64.AnyMode.Kernel
import Mathri.Exp2.F64.AnyMode.Kernel
import Mathri.Exp2.F64.AnyMode.Poly
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F64.Mode
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp2.Bias

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The word of `B = 7·2^-57`. -/
def wB : Nat := 0x3c8c000000000000

/-- `fma(t, q - B, t)` in the mode `m`. -/
noncomputable def biasM (m : Mode) (t q : Binary64) : Binary64 :=
  ExecFloat.Binary.fma t (ExecFloat.Binary.sub q (d64 wB) m) t m

/-- The end as a program, on `q` (variable 0) and `t` (variable 4). -/
def biasIR {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "B is above the error of t + t*q: what is rounded does not exceed the value.") <|
    .fma64 (v# 4) (.sub64 (v# 0) (.f64 wB)) (v# 4)

/-- **A rounding in any mode** is within an ulp. -/
theorem roundAtM_ulp (m : Mode) (z : ℝ) : |Model.roundAt fmt z m - z| ≤ ulp z := by
  obtain ⟨c, hc, hu, hz, -⟩ := ulp_spec z
  have hq : (0 : ℝ) < 2 ^ c := two_zpow_pos c
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, z = Z * 2 ^ c := ⟨z / 2 ^ c, by field_simp⟩
  have hZa : |Z| < 2 ^ 53 := by
    rw [hZ, abs_mul, abs_of_pos hq, zpow_add₀ (by norm_num), mul_comm] at hz
    have := lt_of_mul_lt_mul_left hz hq.le
    norm_num at this ⊢; exact this
  obtain ⟨Z1, Z2⟩ := abs_lt.1 hZa
  have a0 : ((⌊Z⌋ : ℤ) : ℝ) ≤ Z := Int.floor_le _
  have b0 : Z < (⌊Z⌋ : ℤ) + 1 := Int.lt_floor_add_one _
  have l0 : -2 ^ 53 ≤ ⌊Z⌋ := Int.le_floor.2 (by push_cast; linarith only [Z1])
  have u0 : ⌊Z⌋ < 2 ^ 53 := Int.floor_lt.2 (by push_cast; linarith only [Z2])
  obtain ⟨s0, s1⟩ := roundAtM_between m (z := z)
    (onGrid_of_int_le ⌊Z⌋ c (abs_le.2 ⟨l0, u0.le⟩) hc)
    (onGrid_of_int_le (⌊Z⌋ + 1) c (abs_le.2 ⟨by omega, by omega⟩) hc)
    (by rw [hZ]; exact mul_le_mul_of_nonneg_right a0 hq.le)
    (by rw [hZ]; push_cast; exact mul_le_mul_of_nonneg_right b0.le hq.le)
  rw [hu]
  push_cast at s1
  have e : z = Z * 2 ^ c := hZ
  have h1 := mul_le_mul_of_nonneg_right a0 hq.le
  have h2 := mul_le_mul_of_nonneg_right b0.le hq.le
  rw [abs_le]; constructor <;> linarith only [s0, s1, e, h1, h2]

/-- **The end is within 2 ulp** when `V = t + t·q` is within `53·2^-60` of `v`. -/
theorem bias_of (m : Mode) {t q : Binary64} (ft : Fin64 t) (fq : Fin64 q)
    (ht1 : (2 : ℝ) ^ (-1000 : ℤ) ≤ val t) (ht2 : val t ≤ 2 ^ (1001 : ℤ)) (hq : |val q| ≤ 1 / 499) {v : ℝ}
    (hv : 0 < v) (hV : |val t * val q + val t - v| ≤ 53 / 2 ^ 60 * v) :
    Fin64 (biasM m t q) ∧ |val (biasM m t q) - v| ≤ 2 ^ (1 : ℤ) * ulp v := by
  have ht0 : 0 < val t := lt_of_lt_of_le (two_zpow_pos _) ht1
  obtain ⟨fB, vB⟩ : Fin64 (d64 wB) ∧ val (d64 wB) = 7 / 2 ^ 57 := by
    have := of_decodes (w := wB) (q := 7 / 2 ^ 57) (by decide +kernel)
    push_cast at this; exact this
  obtain ⟨fp, ep⟩ := subM_err m fq fB (by
    rw [vB]
    refine (abs_sub _ _).trans ?_
    have h1 : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
    have h2 : |(7 : ℝ) / 2 ^ 57| ≤ 1 / 2 := by norm_num [abs_le]
    linarith only [h1, h2, hq])
  have ep' := weakM ep
  rw [vB] at ep'
  set p := ExecFloat.Binary.sub q (d64 wB) m with hp
  have hqB : |val q - 7 / 2 ^ 57| ≤ 1 / 498 := by
    refine (abs_sub _ _).trans ?_
    have h2 : |(7 : ℝ) / 2 ^ 57| ≤ 1 / 10 ^ 8 := by norm_num [abs_le]
    linarith only [hq, h2]
  have ed : |val p - (val q - 7 / 2 ^ 57)| ≤ 6 / 10 / 2 ^ 60 := by
    norm_num at ep' hqB ⊢; linarith only [ep', hqB]
  obtain ⟨d1, d2⟩ := abs_le.1 ed
  obtain ⟨q1, q2⟩ := abs_le.1 hq
  obtain ⟨V1, V2⟩ := abs_le.1 hV
  -- `t` against `v`
  have tq1 := mul_le_mul_of_nonneg_left q1 ht0.le
  have tq2 := mul_le_mul_of_nonneg_left q2 ht0.le
  have tv1 : 997 / 1000 * v ≤ val t := by norm_num at V1 V2 tq2 ⊢; linarith only [V1, V2, tq2, hv]
  have tv2 : val t ≤ 1003 / 1000 * v := by norm_num at V1 V2 tq1 ⊢; linarith only [V1, V2, tq1, hv]
  -- what is rounded
  have td1 := mul_le_mul_of_nonneg_left d1 ht0.le
  have td2 := mul_le_mul_of_nonneg_left d2 ht0.le
  have U2 : val t * val p + val t ≤ v := by norm_num at V2 td2 ⊢; linarith only [V2, td2, tv1, hv]
  have U1 : v - 112 / 2 ^ 60 * v ≤ val t * val p + val t := by
    norm_num at V1 td1 ⊢; linarith only [V1, td1, tv2, hv]
  have U0 : 0 < val t * val p + val t := by norm_num at U1 ⊢; linarith only [U1, hv]
  have big : |val t * val p + val t| ≤ 2 ^ (1023 : ℤ) := by
    rw [abs_of_pos U0]
    have h1 : val t * val p + val t ≤ 2 * 2 ^ (1001 : ℤ) := by linarith only [U2, tv1, ht2, ht0]
    refine h1.trans ?_
    rw [show (1023 : ℤ) = 1001 + 22 by norm_num, zpow_add₀ (by norm_num), mul_comm]
    exact mul_le_mul_of_nonneg_left (by norm_num) (two_zpow_pos _).le
  obtain ⟨fy, vy⟩ : Fin64 (biasM m t q) ∧ val (biasM m t q) = Model.roundAt fmt (val t * val p + val t) m := by
    unfold biasM
    rw [← hp]
    unfold Fin64 val ExecFloat.Binary.isFinite ExecFloat.Binary.toReal at *
    rw [ExecFloat.Binary.toModel_fma]
    exact Model.fma_finite_roundAt fmt_ieee ft fp ft (big.trans big_le_posMax)
  refine ⟨fy, ?_⟩
  have hr := roundAtM_ulp m (val t * val p + val t)
  rw [← vy] at hr
  have hm : ulp (val t * val p + val t) ≤ ulp v :=
    Model.ulpAt_mono fmt (by rw [abs_of_pos U0, abs_of_pos hv]; exact U2)
  obtain ⟨r1, r2⟩ := abs_le.1 (hr.trans hm)
  have hul := ulp_ge v
  rw [abs_of_pos hv] at hul
  rw [zpow_one, abs_le]
  have e53 : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
  rw [e53] at hul
  norm_num at hul U1
  constructor <;> linarith only [r1, r2, hul, U1, U2, hv]

/-! ## The three programs -/

/-- `2^x`. -/
def exp2Fn (W : E64Words) (T : List (BitVec 64)) (name : String) : Fn1D :=
  ⟨name, anyHeadIR T
    (.note (.rem "P = (2^r - 1)/r by Estrin, q = tr + r*P, so that t + t*q approximates 2^x.") <|
      .let_ "r2" (.mul64 (v# 4) (v# 4))
    (.let_ "P" (.fma64 (v# 0) (.fma64 (v# 5) (.f64 W.wC4) (.f64 W.wC3)) (.fma64 (v# 5) (.f64 W.wC2) (.f64 W.wC1)))
    (.let_ "q" (.fma64 (v# 6) (v# 0) (v# 2)) biasIR)))⟩

theorem exp2Fn_runM (W : E64Words) (T : List (BitVec 64)) (name : String) (m : Mode) (x : Binary64) :
    (exp2Fn W T name).runM m x = biasM m (anyTQ W T m x).1 (anyTQ W T m x).2 := by
  unfold exp2Fn biasIR biasM anyTQ anyR anySB anyTF anyTrF anyPF Fn1D.runM anyHeadIR tab512IR
  simp only [Exp.evalM, Env.pushT, Env.get]
  rfl

open Mathri.Exp in
/-- `e^x`. -/
def expFn (T : List (BitVec 64)) (name : String) : Fn1D :=
  ⟨name, .note (.rem "e^x for |x| < 690 in any rounding mode: s = 1.5*2^43 + n/512.") <|
    .let_ "s" (.fma64 (v# 0) (.f64 wInvLn2) (.f64 wSH43))
    (.let_ "k" (.sub64 (v# 0) (.f64 wSH43))
    (.note (.rem "z = x - n*log(2)/512, with the constant in two parts.") <|
      .let_ "z" (.fma64 (v# 0) (.f64 wNL2L) (.fma64 (v# 0) (.f64 wNL2H) (v# 2)))
    (expIdxIR T
    (.note (.rem "Polynomial: q is about e^z - 1 plus the table's tail tr.") <|
      .let_ "z2" (.mul64 (v# 4) (v# 4))
    (.let_ "P" (.fma64 (v# 0) (.fma64 (v# 5) (.f64 wE5) (.f64 wE4)) (.fma64 (v# 5) (.f64 wE3) (.f64 wE2)))
    (.let_ "q" (.fma64 (v# 1) (v# 0) (.add64 (v# 6) (v# 2))) biasIR))))))⟩

open Mathri.Exp in
theorem expFn_runM (T : List (BitVec 64)) (name : String) (m : Mode) (x : Binary64) :
    (expFn T name).runM m x = biasM m (expTQ false T m x).1 (expTQ false T m x).2 := by
  unfold expFn biasIR biasM expTQ expSB expZ expK expS anyTF anyTrF expQF Fn1D.runM expIdxIR tab512IR
  simp only [Exp.evalM, Env.pushT, Env.get, Bool.false_eq_true, ↓reduceIte, d64]
  rfl

open Mathri.Exp10 in
/-- `10^x`. -/
def exp10Fn (T : List (BitVec 64)) (name : String) : Fn1D :=
  ⟨name, .note (.rem "10^x for |x| < 300 in any rounding mode: s = 1.5*2^43 + n/512.") <|
    .let_ "s" (.fma64 (v# 0) (.f64 wLg10) (.f64 wSH43))
    (.let_ "k" (.sub64 (v# 0) (.f64 wSH43))
    (.note (.rem "z = x - n*log10(2)/512, with the constant in two parts.") <|
      .let_ "z" (.fma64 (v# 0) (.f64 wNL10L) (.fma64 (v# 0) (.f64 wNL10H) (v# 2)))
    (e10IdxIR T
    (.note (.rem "Polynomial: q is about 10^z - 1 plus the table's tail tr.") <|
      .let_ "z2" (.mul64 (v# 4) (v# 4))
    (.let_ "P" (.fma64 (v# 0) (.fma64 (v# 5) (.f64 wT5) (.f64 wT4)) (.fma64 (v# 5) (.f64 wT3) (.f64 wT2)))
    (.let_ "q" (.fma64 (v# 1) (v# 0) (.fma64 (v# 6) (.f64 wT1) (v# 2))) biasIR))))))⟩

open Mathri.Exp10 in
theorem exp10Fn_runM (T : List (BitVec 64)) (name : String) (m : Mode) (x : Binary64) :
    (exp10Fn T name).runM m x = biasM m (e10TQ false T m x).1 (e10TQ false T m x).2 := by
  unfold exp10Fn biasIR biasM e10TQ e10SB e10Z e10K e10S anyTF anyTrF e10QF Fn1D.runM e10IdxIR tab512IR
  simp only [Exp.evalM, Env.pushT, Env.get, Bool.false_eq_true, ↓reduceIte, d64]
  rfl

/-- `mathri_exp2_p1` in the directed modes, within 2 ulp on `|x| < 1000`. -/
def exp2P1 (name : String) : Fn1D := exp2Fn F64.Data.W F64.AnyMode.Data.T512 name

theorem exp2P1_spec (name : String) (m : Mode) {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 1000) :
    Fin64 ((exp2P1 name).runM m x) ∧
      |val ((exp2P1 name).runM m x) - (2 : ℝ) ^ val x| ≤ 2 ^ (1 : ℤ) * ulp ((2 : ℝ) ^ val x) := by
  obtain ⟨ft, fq, ht1, ht2, hq, -, hV⟩ := anyTQ_spec F64.AnyMode.Inst.inst m false hx hxa
  simp only [Bool.false_eq_true, ↓reduceIte] at ft fq ht1 ht2 hq hV
  unfold exp2P1; rw [exp2Fn_runM]
  exact bias_of m ft fq ht1 ht2 hq (Mathri.Real.two_rpow_pos _) hV

/-- `mathri_exp_p1` in the directed modes, within 2 ulp on `|x| < 690`. -/
def expP1 (name : String) : Fn1D := expFn F64.AnyMode.Data.T512 name

theorem expP1_spec (name : String) (m : Mode) {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 690) :
    Fin64 ((expP1 name).runM m x) ∧
      |val ((expP1 name).runM m x) - Real.exp (val x)| ≤ 2 ^ (1 : ℤ) * ulp (Real.exp (val x)) := by
  obtain ⟨ft, fq, ht1, ht2, hq, -, hV⟩ := Mathri.Exp.expTQ_spec F64.AnyMode.Data.tab512OK false m hx hxa
  unfold expP1; rw [expFn_runM]
  exact bias_of m ft fq ht1 ht2 hq (Real.exp_pos _) hV

/-- `mathri_exp10_p1` in the directed modes, within 2 ulp on `|x| < 300`. -/
def exp10P1 (name : String) : Fn1D := exp10Fn F64.AnyMode.Data.T512 name

theorem exp10P1_spec (name : String) (m : Mode) {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 300) :
    Fin64 ((exp10P1 name).runM m x) ∧
      |val ((exp10P1 name).runM m x) - (10 : ℝ) ^ val x| ≤ 2 ^ (1 : ℤ) * ulp ((10 : ℝ) ^ val x) := by
  obtain ⟨ft, fq, ht1, ht2, hq, -, hV⟩ := Mathri.Exp10.e10TQ_spec F64.AnyMode.Data.tab512OK false m hx hxa
  unfold exp10P1; rw [exp10Fn_runM]
  exact bias_of m ft fq ht1 ht2 hq (Real.rpow_pos_of_pos (by norm_num) _) hV

end Mathri.Exp2.Bias
