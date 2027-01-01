/-
The scalar `p7`, `p16` and `p20` of `exp10f` with FMA in every rounding mode, with no guard and no other program outside
round-to-nearest: one test on `|x|`, then a binary32 kernel (`Mathri.FastM.tab32Fn`), on `|x| < 37.5`:

    p7:   te + te·R, the table of `2^(j/256)` and one linear term   (`Mathri.FastM.linMul_spec`, `lin32_close`)
    p16:  te alone                                                 (`te32_close`)
    p20:  Schraudolph's trick                                      (`Mathri.Exp2.schM_spec`)

The other inputs run the program `Mathri.Exp10.F32.P0.GenDirScalar.dirFn`, which keeps `p0`'s promise in every
mode and has the family's ends; it rests on the axiom `Mathri.TMD.exp10f_cell`, the kernels on none.
-/
module

public import Mathri.Exp10.F32.P0.GenDirScalar
public import Mathri.Exp2.F32.AnyMode.Tab32
public import Mathri.Exp2.F32.AnyMode.SchAny
public import Mathri.Exp2.F32.AnyMode.TabAny
import Mathri.Promise
import Mathri.Exp10.F32.P0.AnySpec
import Mathri.F32.Decode
import Mathri.Real.Exp2
import Mathri.Exp10.Real

@[expose] public section

namespace Mathri.Exp10.F32.AnyMode.Inst

open Mathri.IR Mathri.FastM Mathri.Exp10 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The test: `2^-26 ≤ |x| < 37.5`. -/
def wLo : ℕ := 0x32800000
def wHi : ℕ := 0x42160000

/-- `log2 10` in binary32. -/
def wC : ℕ := 0x40549a78
private theorem wC_dec : F32.Fin32 (f32w wC) ∧ F32.val (f32w wC) = 1741647 / 524288 := by
  obtain ⟨h1, h2⟩ := F32.of_decodes (w := wC) (q := 1741647 / 524288) (by decide +kernel)
  exact ⟨h1, h2.trans (by push_cast; norm_num)⟩
/-- `-log10 2` in binary32. -/
def wL : ℕ := 0xbe9a209b
private theorem wL_dec : F32.Fin32 (f32w wL) ∧ F32.val (f32w wL) = -10100891 / 33554432 := by
  obtain ⟨h1, h2⟩ := F32.of_decodes (w := wL) (q := -10100891 / 33554432) (by decide +kernel)
  exact ⟨h1, h2.trans (by push_cast; norm_num)⟩
/-- `log 10` in binary32. -/
def wT : ℕ := 0x40135d8e
private theorem wT_dec : F32.Fin32 (f32w wT) ∧ F32.val (f32w wT) = 4828871 / 2097152 := by
  obtain ⟨h1, h2⟩ := F32.of_decodes (w := wT) (q := 4828871 / 2097152) (by decide +kernel)
  exact ⟨h1, h2.trans (by push_cast; norm_num)⟩

/-- The kernel of `p7` in the mode `m`. -/
noncomputable def kLin (m : Mode) (x : Binary32) : Binary32 :=
  ExecFloat.Binary.fma (ExecFloat.Binary.mul (te32F (redFS m 8 wC x))
    (ExecFloat.Binary.fma (redD m (redFS m 8 wC x)) (f32w wL) x m) m) (f32w wT) (te32F (redFS m 8 wC x)) m

/-- The kernel of `p16`. -/
noncomputable def kTab (m : Mode) (x : Binary32) : Binary32 := te32F (redFS m 8 wC x)

def linIR : Exp [.u32, .f32] .f32 :=
  .note (.rem "s = fma(x, log2(10), 1.5*2^15) = 1.5*2^15 + k/256;") <|
  .note (.rem "r = x - k/256*log10(2); te = 2^(k/256) from a table by the bits of s; te + te*r*log(10).") <|
  .let_ "s" (.fma (v# 1) (.f32 wC) (.f32 (wBig 8)))
  (.let_ "r" (.fma (.sub (v# 0) (.f32 (wBig 8))) (.f32 wL) (v# 2))
  (.let_ "te" (te32IR (v# 1))
    (.fma (.mul (v# 0) (v# 1)) (.f32 wT) (v# 0))))

def tabIR : Exp [.u32, .f32] .f32 :=
  .note (.rem "s = fma(x, log2(10), 1.5*2^15) = 1.5*2^15 + k/256;") <|
  .note (.rem "the result is 2^(k/256) from a table by the bits of s.") <|
  .let_ "s" (.fma (v# 1) (.f32 wC) (.f32 (wBig 8))) (te32IR (v# 0))

theorem linIR_evalM (m : Mode) (ux : BitVec 32) (x : Binary32) :
    linIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = kLin m x := rfl

theorem tabIR_evalM (m : Mode) (ux : BitVec 32) (x : Binary32) :
    tabIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = kTab m x := rfl

private theorem ln2_b : 69314718 / 10 ^ 8 ≤ Real.log 2 ∧ Real.log 2 ≤ 69314719 / 10 ^ 8 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  constructor <;> norm_num at h1 h2 ⊢ <;> linarith only [h1, h2]

private theorem split {k : ℤ} {X : ℝ} :
    (2 : ℝ) ^ ((k : ℝ) / 256) * Real.exp (X * Real.log 10 - k / 256 * Real.log 2) = (10 : ℝ) ^ X := by
  rw [Mathri.Real.two_rpow_eq, ← Real.exp_add, Real.rpow_def_of_pos (by norm_num)]; congr 1; ring

private theorem ln10_b' : 2302585092 / 10 ^ 9 ≤ Real.log 10 ∧ Real.log 10 ≤ 2302585093 / 10 ^ 9 := by
  obtain ⟨h1, h2⟩ := ln10_mem
  have n1 : (2302585092 / 10 ^ 9 : ℝ) ≤ (ln10Lo : ℚ) := by unfold ln10Lo; push_cast; norm_num
  have n2 : ((ln10Hi : ℚ) : ℝ) ≤ 2302585093 / 10 ^ 9 := by unfold ln10Hi; push_cast; norm_num
  exact ⟨n1.trans h1, h2.trans n2⟩

private theorem ln10_b : 23025850 / 10 ^ 7 ≤ Real.log 10 ∧ Real.log 10 ≤ 23025851 / 10 ^ 7 :=
  ⟨le_trans (by norm_num) ln10_b'.1, ln10_b'.2.trans (by norm_num)⟩

private theorem log10_2_b : -(35 / 10 ^ 9) ≤ Real.log 2 - 10100891 / 33554432 * Real.log 10 ∧
    Real.log 2 - 10100891 / 33554432 * Real.log 10 ≤ 35 / 10 ^ 9 := by
  obtain ⟨h1', h2'⟩ := ln10_b'
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  constructor <;> (norm_num at l1 l2 h1' h2' ⊢; linarith only [l1, l2, h1', h2'])

private theorem V_eq {x : ℝ} : (10 : ℝ) ^ x = (2 : ℝ) ^ (x * (Real.log 10 / Real.log 2)) := exp10_eq_two_rpow x

private theorem C_close {x : ℝ} (h : |x| < 75 / 2) :
    |x * (1741647 / 524288) - x * (Real.log 10 / Real.log 2)| ≤ 4 / 10 ^ 6 := by
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  obtain ⟨t1, t2⟩ := ln10_b'
  have hl : 0 < Real.log 2 := by norm_num at l1; linarith only [l1]
  have hc : |(1741647 / 524288 : ℝ) - Real.log 10 / Real.log 2| ≤ 1 / 10 ^ 7 := by
    have e : (1741647 / 524288 : ℝ) - Real.log 10 / Real.log 2 =
        (1741647 / 524288 * Real.log 2 - Real.log 10) / Real.log 2 := by field_simp
    rw [e, abs_div, abs_of_pos hl, div_le_iff₀ hl, abs_le]
    constructor <;> (norm_num at l1 l2 t1 t2 ⊢; linarith only [l1, l2, t1, t2])
  rw [← mul_sub, abs_mul]
  exact (mul_le_mul h.le hc (abs_nonneg _) (by norm_num)).trans (by norm_num)

private theorem R_le {x : Binary32} {k : ℤ} (h : |F32.val x| < 75 / 2)
    (hd : |F32.val x * F32.val (f32w wC) - k / 256| ≤ 1 / 256) :
    |F32.val x * Real.log 10 - k / 256 * Real.log 2| ≤ 272 / 10 ^ 5 := by
  obtain ⟨l1, l2⟩ := ln2_b
  have hl : 0 < Real.log 2 := by linarith only [l1]
  have hc := C_close h
  rw [wC_dec.2] at hd
  have e : F32.val x * Real.log 10 - k / 256 * Real.log 2 =
      (F32.val x * (Real.log 10 / Real.log 2) - k / 256) * Real.log 2 := by field_simp
  have h3 := abs_sub_le (F32.val x * (Real.log 10 / Real.log 2)) (F32.val x * (1741647 / 524288)) (k / 256)
  rw [abs_sub_comm (F32.val x * (Real.log 10 / Real.log 2)) (F32.val x * (1741647 / 524288))] at h3
  rw [e, abs_mul, abs_of_pos hl]
  refine (mul_le_mul (h3.trans (add_le_add hc hd)) l2 hl.le (by norm_num)).trans (by norm_num)

private theorem prod_le {x : Binary32} (h : |F32.val x| < 75 / 2) : |F32.val x * F32.val (f32w wC)| ≤ (12458 / 100) := by
  rw [wC_dec.2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < (1741647 / 524288))]
  norm_num; linarith only [h]

private theorem k_le {X : ℝ} {k : ℤ} (h : |X| ≤ (12458 / 100)) (hd : |X - k / 256| ≤ 1 / 256) : |k| ≤ 32200 := by
  obtain ⟨a, b⟩ := abs_le.1 hd
  obtain ⟨c, d⟩ := abs_le.1 h
  have a1 : (k : ℝ) ≤ 32200 := by norm_num at a d ⊢; linarith only [a, d]
  have a2 : (-32200 : ℝ) ≤ k := by norm_num at b c ⊢; linarith only [b, c]
  rw [abs_le]
  exact ⟨by exact_mod_cast a2, by exact_mod_cast a1⟩

theorem kTab_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h : |F32.val x| < 75 / 2) :
    F32.Fin32 (kTab m x) ∧ |F32.val (kTab m x) - (10 : ℝ) ^ F32.val x| ≤ 2 ^ (16 : ℤ) * F32.ulp ((10 : ℝ) ^ F32.val x) := by
  have hX := prod_le h
  obtain ⟨k, hb, hd, -, -⟩ := redFma_any m hx wC_dec.1 (hX.trans (by norm_num))
  have hk' := abs_le.1 (k_le hX hd)
  obtain ⟨tf, t1, -, te⟩ := te32_spec hb (by omega) (by omega)
  have hc := te32_close (Mathri.Real.two_rpow_pos _) te (R_le h hd)
  rw [split] at hc
  exact ⟨tf, close_ulp (exp10_pos _) hc (by norm_num)⟩

theorem kLin_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h : |F32.val x| < 75 / 2) :
    F32.Fin32 (kLin m x) ∧ |F32.val (kLin m x) - (10 : ℝ) ^ F32.val x| ≤ 2 ^ (7 : ℤ) * F32.ulp ((10 : ℝ) ^ F32.val x) := by
  have hX := prod_le h
  obtain ⟨k, hb, hd, df, dv⟩ := redFma_any m hx wC_dec.1 (hX.trans (by norm_num))
  have hk := k_le hX hd
  have hk' := abs_le.1 hk
  obtain ⟨tf, t1, t2, te⟩ := te32_spec hb (by omega) (by omega)
  have hR := R_le h hd
  obtain ⟨cf, cv⟩ := wL_dec
  obtain ⟨uf, uv⟩ := wT_dec
  obtain ⟨T1, T2⟩ := ln10_b
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  have hkr : |(k : ℝ) / 256| ≤ 126 := by
    have : |(k : ℝ)| ≤ 32200 := by rw [← Int.cast_abs]; exact_mod_cast hk
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 256), div_le_iff₀ (by norm_num)]
    linarith only [this]
  set z : ℝ := (k : ℝ) / 256 * (-10100891 / 33554432) + F32.val x with hzd
  -- `z·log 10` against `R`
  have hl : |Real.log 2 - 10100891 / 33554432 * Real.log 10| ≤ 35 / 10 ^ 9 := by
    obtain ⟨L1, L2⟩ := log10_2_b
    exact abs_le.2 ⟨L1, L2⟩
  have hz : |z * Real.log 10 - (F32.val x * Real.log 10 - k / 256 * Real.log 2)| ≤ 442 / 10 ^ 8 := by
    rw [show z * Real.log 10 - (F32.val x * Real.log 10 - k / 256 * Real.log 2) =
      k / 256 * (Real.log 2 - 10100891 / 33554432 * Real.log 10) by rw [hzd]; ring, abs_mul]
    exact (mul_le_mul hkr hl (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hzT : |z * Real.log 10| ≤ 273 / 10 ^ 5 := by
    have h3 := abs_add_le (z * Real.log 10 - (F32.val x * Real.log 10 - k / 256 * Real.log 2))
      (F32.val x * Real.log 10 - k / 256 * Real.log 2)
    rw [sub_add_cancel] at h3
    norm_num at h3 hz hR ⊢; linarith only [h3, hz, hR]
  have hzb : |z| ≤ 1 / 800 := by
    rw [abs_mul, abs_of_pos (show 0 < Real.log 10 by linarith only [T1])] at hzT
    have := mul_le_mul_of_nonneg_left T1 (abs_nonneg z)
    norm_num at this hzT ⊢; linarith only [this, hzT]
  obtain ⟨rf, rv⟩ := fmaM32_spec m df cf hx (by rw [dv, cv]; exact hzb.trans (by norm_num))
  rw [dv, cv] at rv
  have hr := round32_err m z
  rw [← rv] at hr
  set r := ExecFloat.Binary.fma (redD m (redFS m 8 wC x)) (f32w wL) x m
  have hr' : |F32.val r - z| ≤ 1 / 10 ^ 9 := by norm_num at hr hzb ⊢; linarith only [hr, hzb]
  have hrs : |F32.val r| ≤ 1 / 200 := by
    have h3 := abs_add_le (F32.val r - z) z
    rw [sub_add_cancel] at h3
    norm_num at h3 hr' hzb ⊢; linarith only [h3, hr', hzb]
  have hrR : |F32.val r * F32.val (f32w wT) - (F32.val x * Real.log 10 - k / 256 * Real.log 2)| ≤ 45 / 10 ^ 7 := by
    rw [uv]
    have hT : |(4828871 / 2097152 : ℝ) - Real.log 10| ≤ 2 / 10 ^ 7 := by
      rw [abs_le]; constructor <;> (norm_num at T1 T2 ⊢; linarith only [T1, T2])
    have hT3 : |Real.log 10| ≤ 3 := abs_le.2 ⟨by linarith only [T1], by linarith only [T2]⟩
    have e : F32.val r * (4828871 / 2097152) - (F32.val x * Real.log 10 - k / 256 * Real.log 2) =
        F32.val r * (4828871 / 2097152 - Real.log 10) + (F32.val r - z) * Real.log 10 +
          (z * Real.log 10 - (F32.val x * Real.log 10 - k / 256 * Real.log 2)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) hz).trans ?_)
    rw [abs_mul, abs_mul]
    refine (add_le_add_left (add_le_add (mul_le_mul hrs hT (abs_nonneg _) (by norm_num))
      (mul_le_mul hr' hT3 (abs_nonneg _) (by norm_num))) _).trans (by norm_num)
  obtain ⟨yf, ye⟩ := linMul_spec m tf t1 t2 rf uf (by norm_num) hR hrs
    (by rw [uv]; norm_num [abs_le]) hrR
  have hc := lin32_close (lt_of_lt_of_le (by positivity) t1) (Mathri.Real.two_rpow_pos _) te hR
    (by norm_num) ye
  rw [split] at hc
  exact ⟨yf, close_ulp (exp10_pos _) hc (by norm_num)⟩

/-- The multiplier of `p20`. -/
def wSch : ℕ := 0x44549a78

theorem kSch_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h : |F32.val x| < 75 / 2) :
    F32.Fin32 (Mathri.Exp2.schM m wSch x) ∧ |F32.val (Mathri.Exp2.schM m wSch x) - (10 : ℝ) ^ F32.val x| ≤
      2 ^ (20 : ℤ) * F32.ulp ((10 : ℝ) ^ F32.val x) := by
  obtain ⟨af, av⟩ := F32.of_decodes (w := wSch) (q := 1741647 / 2048) (by decide +kernel)
  replace av : F32.val (f32w wSch) = (1741647 / 524288) * 256 := av.trans (by norm_num)
  have hX := prod_le h
  rw [wC_dec.2] at hX
  obtain ⟨yf, ye⟩ := Mathri.Exp2.schM_spec m af hx (by
    rw [av, ← mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 256)]
    norm_num at hX ⊢; linarith only [hX])
    (z := F32.val x * (Real.log 10 / Real.log 2)) (by
      rw [av, ← mul_assoc, mul_div_cancel_right₀ _ (by norm_num)]
      exact (C_close h).trans (by norm_num))
  rw [← V_eq] at ye
  exact ⟨yf, close_ulp (exp10_pos _) ye (by norm_num)⟩

/-- One kernel in front of the program of the ends. -/
theorem fn_spec (m : Mode) {ker : Exp [.u32, .f32] .f32} {K : Binary32 → Binary32} {p : ℤ}
    (hK : ∀ ux x, ker.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = K x)
    (hp : 0 ≤ p) (h : ∀ x : Binary32, F32.Fin32 x → |F32.val x| < 75 / 2 → F32.Fin32 (K x) ∧
      |F32.val (K x) - (10 : ℝ) ^ F32.val x| ≤ 2 ^ p * F32.ulp ((10 : ℝ) ^ F32.val x)) (name : String) :
    Exp10Spec32 ((tab32Fn wLo wHi ker P0.GenDirScalar.dirFn "exp10f_rest_scalar" name).runM m) p := by
  have hs := P0.GenDirScalar.spec m
  refine exp10Spec32_of_cases (g := P0.GenDirScalar.dirFn.runM m)
    ⟨fun x hx hl => F32.close_mono (hs.1 x hx hl) hp, hs.2⟩ fun x => ?_
  refine (tab32Fn_cases m (by decide) (by decide) (by decide) hK _ _ name x).imp id ?_
  rintro ⟨hx, hb, e⟩
  rw [show F32.wordAbs32 wHi = 75 / 2 by unfold wHi F32.wordAbs32; norm_num] at hb
  rw [e]
  exact ⟨hx, hb.trans (by norm_num), h x hx hb⟩

theorem of_any {f : Fn1} {p : ℤ} (h : Exp10Spec32 (f.runM .nearest) p) : Exp10Spec32 f.run p :=
  (funext f.runM_nearest : f.runM .nearest = f.run) ▸ h

def fnLin : Fn1 := tab32Fn wLo wHi linIR P0.GenDirScalar.dirFn "exp10f_rest_scalar" "mathri_exp10f_p7_scalar"
def fnTab : Fn1 := tab32Fn wLo wHi tabIR P0.GenDirScalar.dirFn "exp10f_rest_scalar" "mathri_exp10f_p16_scalar"
def fnSch : Fn1 :=
  tab32Fn wLo wHi (Mathri.Exp2.schIR wSch) P0.GenDirScalar.dirFn "exp10f_rest_scalar" "mathri_exp10f_p20_scalar"

theorem p7_any (m : Mode) : Exp10Spec32 (fnLin.runM m) 7 :=
  fn_spec m (linIR_evalM m) (by norm_num) (fun _ hx h => kLin_spec m hx h) _
theorem p16_any (m : Mode) : Exp10Spec32 (fnTab.runM m) 16 :=
  fn_spec m (tabIR_evalM m) (by norm_num) (fun _ hx h => kTab_spec m hx h) _
theorem p20_any (m : Mode) : Exp10Spec32 (fnSch.runM m) 20 :=
  fn_spec m (Mathri.Exp2.schIR_evalM m wSch) (by norm_num) (fun _ hx h => kSch_spec m hx h) _

def p7 : CertifiedExp10f := ⟨fnLin, 7, "Mathri.Exp10.F32.AnyMode.Inst.p7", of_any (p7_any .nearest)⟩
def p16 : CertifiedExp10f := ⟨fnTab, 16, "Mathri.Exp10.F32.AnyMode.Inst.p16", of_any (p16_any .nearest)⟩
def p20 : CertifiedExp10f := ⟨fnSch, 20, "Mathri.Exp10.F32.AnyMode.Inst.p20", of_any (p20_any .nearest)⟩

end Mathri.Exp10.F32.AnyMode.Inst
