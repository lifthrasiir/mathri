/-
The scalar `p6`, `p16` and `p20` of `expf` with FMA in every rounding mode, with no guard and no other program outside
round-to-nearest: one test on `|x|`, then a binary32 kernel (`Mathri.FastM.tab32Fn`), on `|x| < 87`:

    p6:   te + te·R, the table of `2^(j/256)` and one linear term   (`Mathri.FastM.linFma_spec`, `lin32_close`)
    p16:  te alone                                                 (`te32_close`)
    p20:  Schraudolph's trick                                      (`Mathri.Exp2.schM_spec`)

The other inputs run the program `Mathri.Exp.F32.P0.GenDirScalar.dirFn`, which keeps `p0`'s promise in every
mode and has the family's ends; it rests on the axiom `Mathri.TMD.expf_cell`, the kernels on none.
-/
module

public import Mathri.Exp.F32.P0.GenDirScalar
public import Mathri.Exp2.F32.AnyMode.Tab32
public import Mathri.Exp2.F32.AnyMode.SchAny
public import Mathri.Exp2.F32.AnyMode.TabAny
import Mathri.Promise
import Mathri.Exp.F32.P0.AnySpec
import Mathri.F32.Decode
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp.F32.AnyMode.Inst

open Mathri.IR Mathri.FastM Mathri.Exp FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The test: `2^-26 ≤ |x| < 87`. -/
def wLo : ℕ := 0x32800000
def wHi : ℕ := 0x42ae0000

/-- `1/log 2` in binary32. -/
def wC : ℕ := 0x3fb8aa3b
private theorem wC_dec : F32.Fin32 (f32w wC) ∧ F32.val (f32w wC) = 12102203 / 8388608 := by
  obtain ⟨h1, h2⟩ := F32.of_decodes (w := wC) (q := 12102203 / 8388608) (by decide +kernel)
  exact ⟨h1, h2.trans (by push_cast; norm_num)⟩
/-- `-log 2` in binary32. -/
def wL : ℕ := 0xbf317218
private theorem wL_dec : F32.Fin32 (f32w wL) ∧ F32.val (f32w wL) = -1453635 / 2097152 := by
  obtain ⟨h1, h2⟩ := F32.of_decodes (w := wL) (q := -1453635 / 2097152) (by decide +kernel)
  exact ⟨h1, h2.trans (by push_cast; norm_num)⟩

/-- The kernel of `p6` in the mode `m`. -/
noncomputable def kLin (m : Mode) (x : Binary32) : Binary32 :=
  ExecFloat.Binary.fma (te32F (redFS m 8 wC x))
    (ExecFloat.Binary.fma (redD m (redFS m 8 wC x)) (f32w wL) x m) (te32F (redFS m 8 wC x)) m

/-- The kernel of `p16`. -/
noncomputable def kTab (m : Mode) (x : Binary32) : Binary32 := te32F (redFS m 8 wC x)

def linIR : Exp [.u32, .f32] .f32 :=
  .note (.rem "s = fma(x, log2(e), 1.5*2^15) = 1.5*2^15 + k/256;") <|
  .note (.rem "r = x - k/256*log(2); te = 2^(k/256) from a table by the bits of s; te + te*r.") <|
  .let_ "s" (.fma (v# 1) (.f32 wC) (.f32 (wBig 8)))
  (.let_ "r" (.fma (.sub (v# 0) (.f32 (wBig 8))) (.f32 wL) (v# 2))
  (.let_ "te" (te32IR (v# 1))
    (.fma (v# 0) (v# 1) (v# 0))))

def tabIR : Exp [.u32, .f32] .f32 :=
  .note (.rem "s = fma(x, log2(e), 1.5*2^15) = 1.5*2^15 + k/256;") <|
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
    (2 : ℝ) ^ ((k : ℝ) / 256) * Real.exp (X - k / 256 * Real.log 2) = Real.exp X := by
  rw [Mathri.Real.two_rpow_eq, ← Real.exp_add]; congr 1; ring

private theorem C_close {x : ℝ} (h : |x| < 87) :
    |x * (12102203 / 8388608) - x / Real.log 2| ≤ 3 / 10 ^ 6 := by
  obtain ⟨l1, l2⟩ := ln2_b
  have hl : 0 < Real.log 2 := by linarith only [l1]
  have hc : |(12102203 / 8388608 : ℝ) * Real.log 2 - 1| ≤ 2 / 10 ^ 8 := by
    have h1 := Real.log_two_gt_d9
    have h2 := Real.log_two_lt_d9
    rw [abs_le]; constructor <;> (norm_num at h1 h2 ⊢; linarith only [h1, h2])
  have e : x * (12102203 / 8388608) - x / Real.log 2 =
      x * ((12102203 / 8388608) * Real.log 2 - 1) / Real.log 2 := by field_simp
  rw [e, abs_div, abs_mul, abs_of_pos hl, div_le_iff₀ hl]
  have := mul_le_mul h.le hc (abs_nonneg _) (by norm_num)
  norm_num at this l1 ⊢; linarith only [this, l1]

private theorem V_eq {x : ℝ} : Real.exp x = (2 : ℝ) ^ (x / Real.log 2) := Mathri.Real.exp_eq_two_rpow x

private theorem R_le {x : Binary32} {k : ℤ} (h : |F32.val x| < 87)
    (hd : |F32.val x * F32.val (f32w wC) - k / 256| ≤ 1 / 256) :
    |F32.val x - k / 256 * Real.log 2| ≤ 272 / 10 ^ 5 := by
  obtain ⟨l1, l2⟩ := ln2_b
  have hl : 0 < Real.log 2 := by linarith only [l1]
  have hc := C_close h
  rw [wC_dec.2] at hd
  have e : F32.val x - k / 256 * Real.log 2 = (F32.val x / Real.log 2 - k / 256) * Real.log 2 := by field_simp
  have h3 := abs_sub_le (F32.val x / Real.log 2) (F32.val x * (12102203 / 8388608)) (k / 256)
  rw [abs_sub_comm (F32.val x / Real.log 2) (F32.val x * (12102203 / 8388608))] at h3
  rw [e, abs_mul, abs_of_pos hl]
  refine (mul_le_mul (h3.trans (add_le_add hc hd)) l2 hl.le (by norm_num)).trans (by norm_num)

private theorem prod_le {x : Binary32} (h : |F32.val x| < 87) : |F32.val x * F32.val (f32w wC)| ≤ (12552 / 100) := by
  rw [wC_dec.2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < (12102203 / 8388608))]
  norm_num; linarith only [h]

private theorem k_le {X : ℝ} {k : ℤ} (h : |X| ≤ (12552 / 100)) (hd : |X - k / 256| ≤ 1 / 256) : |k| ≤ 32200 := by
  obtain ⟨a, b⟩ := abs_le.1 hd
  obtain ⟨c, d⟩ := abs_le.1 h
  have a1 : (k : ℝ) ≤ 32200 := by norm_num at a d ⊢; linarith only [a, d]
  have a2 : (-32200 : ℝ) ≤ k := by norm_num at b c ⊢; linarith only [b, c]
  rw [abs_le]
  exact ⟨by exact_mod_cast a2, by exact_mod_cast a1⟩

theorem kTab_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h : |F32.val x| < 87) :
    F32.Fin32 (kTab m x) ∧ |F32.val (kTab m x) - Real.exp (F32.val x)| ≤ 2 ^ (16 : ℤ) * F32.ulp (Real.exp (F32.val x)) := by
  have hX := prod_le h
  obtain ⟨k, hb, hd, -, -⟩ := redFma_any m hx wC_dec.1 (hX.trans (by norm_num))
  have hk' := abs_le.1 (k_le hX hd)
  obtain ⟨tf, t1, -, te⟩ := te32_spec hb (by omega) (by omega)
  have hc := te32_close (Mathri.Real.two_rpow_pos _) te (R_le h hd)
  rw [split] at hc
  exact ⟨tf, close_ulp (Real.exp_pos _) hc (by norm_num)⟩

theorem kLin_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h : |F32.val x| < 87) :
    F32.Fin32 (kLin m x) ∧ |F32.val (kLin m x) - Real.exp (F32.val x)| ≤ 2 ^ (6 : ℤ) * F32.ulp (Real.exp (F32.val x)) := by
  have hX := prod_le h
  obtain ⟨k, hb, hd, df, dv⟩ := redFma_any m hx wC_dec.1 (hX.trans (by norm_num))
  have hk := k_le hX hd
  have hk' := abs_le.1 hk
  obtain ⟨tf, t1, t2, te⟩ := te32_spec hb (by omega) (by omega)
  have hR := R_le h hd
  obtain ⟨cf, cv⟩ := wL_dec
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  have hkr : |(k : ℝ) / 256| ≤ 126 := by
    have : |(k : ℝ)| ≤ 32200 := by rw [← Int.cast_abs]; exact_mod_cast hk
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 256), div_le_iff₀ (by norm_num)]
    linarith only [this]
  have hz : |((k : ℝ) / 256 * (-1453635 / 2097152) + F32.val x) - (F32.val x - k / 256 * Real.log 2)| ≤ 3 / 10 ^ 7 := by
    rw [show ((k : ℝ) / 256 * (-1453635 / 2097152) + F32.val x) - (F32.val x - k / 256 * Real.log 2) =
      k / 256 * (Real.log 2 - 1453635 / 2097152) by ring, abs_mul]
    have hl : |Real.log 2 - 1453635 / 2097152| ≤ 22 / 10 ^ 10 := by
      rw [abs_le]; constructor <;> (norm_num at h1 h2 ⊢; linarith only [h1, h2])
    exact (mul_le_mul hkr hl (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hzb : |(k : ℝ) / 256 * (-1453635 / 2097152) + F32.val x| ≤ 273 / 10 ^ 5 := by
    have h3 := abs_add_le (((k : ℝ) / 256 * (-1453635 / 2097152) + F32.val x) - (F32.val x - k / 256 * Real.log 2))
      (F32.val x - k / 256 * Real.log 2)
    rw [sub_add_cancel] at h3
    norm_num at h3 hz hR ⊢; linarith only [h3, hz, hR]
  obtain ⟨rf, rv⟩ := fmaM32_spec m df cf hx (by rw [dv, cv]; exact hzb.trans (by norm_num))
  rw [dv, cv] at rv
  have hr := round32_err m ((k : ℝ) / 256 * (-1453635 / 2097152) + F32.val x)
  rw [← rv] at hr
  obtain ⟨yf, ye⟩ := linFma_spec m tf t1 t2 rf (e1 := 4 / 10 ^ 7) (by norm_num) hR (by
    refine (abs_sub_le _ ((k : ℝ) / 256 * (-1453635 / 2097152) + F32.val x) _).trans ?_
    norm_num at hr hzb hz ⊢; linarith only [hr, hzb, hz])
  have hc := lin32_close (lt_of_lt_of_le (by positivity) t1) (Mathri.Real.two_rpow_pos _) te hR
    (by norm_num) ye
  rw [split] at hc
  exact ⟨yf, close_ulp (Real.exp_pos _) hc (by norm_num)⟩

/-- The multiplier of `p20`. -/
def wSch : ℕ := 0x43b8aa3b

theorem kSch_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h : |F32.val x| < 87) :
    F32.Fin32 (Mathri.Exp2.schM m wSch x) ∧ |F32.val (Mathri.Exp2.schM m wSch x) - Real.exp (F32.val x)| ≤
      2 ^ (20 : ℤ) * F32.ulp (Real.exp (F32.val x)) := by
  obtain ⟨af, av⟩ := F32.of_decodes (w := wSch) (q := 12102203 / 32768) (by decide +kernel)
  replace av : F32.val (f32w wSch) = (12102203 / 8388608) * 256 := av.trans (by norm_num)
  have hX := prod_le h
  rw [wC_dec.2] at hX
  obtain ⟨yf, ye⟩ := Mathri.Exp2.schM_spec m af hx (by
    rw [av, ← mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 256)]
    norm_num at hX ⊢; linarith only [hX])
    (z := F32.val x / Real.log 2) (by
      rw [av, ← mul_assoc, mul_div_cancel_right₀ _ (by norm_num)]
      exact (C_close h).trans (by norm_num))
  rw [← V_eq] at ye
  exact ⟨yf, close_ulp (Real.exp_pos _) ye (by norm_num)⟩

/-- One kernel in front of the program of the ends. -/
theorem fn_spec (m : Mode) {ker : Exp [.u32, .f32] .f32} {K : Binary32 → Binary32} {p : ℤ}
    (hK : ∀ ux x, ker.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = K x)
    (hp : 0 ≤ p) (h : ∀ x : Binary32, F32.Fin32 x → |F32.val x| < 87 → F32.Fin32 (K x) ∧
      |F32.val (K x) - Real.exp (F32.val x)| ≤ 2 ^ p * F32.ulp (Real.exp (F32.val x))) (name : String) :
    ExpSpec32 ((tab32Fn wLo wHi ker P0.GenDirScalar.dirFn "expf_rest_scalar" name).runM m) p := by
  have hs := P0.GenDirScalar.spec m
  refine expSpec32_of_cases (g := P0.GenDirScalar.dirFn.runM m)
    ⟨fun x hx hl => F32.close_mono (hs.1 x hx hl) hp, hs.2⟩ fun x => ?_
  refine (tab32Fn_cases m (by decide) (by decide) (by decide) hK _ _ name x).imp id ?_
  rintro ⟨hx, hb, e⟩
  rw [show F32.wordAbs32 wHi = 87 by unfold wHi F32.wordAbs32; norm_num] at hb
  rw [e]
  exact ⟨hx, hb.trans (by norm_num), h x hx hb⟩

theorem of_any {f : Fn1} {p : ℤ} (h : ExpSpec32 (f.runM .nearest) p) : ExpSpec32 f.run p :=
  (funext f.runM_nearest : f.runM .nearest = f.run) ▸ h

def fnLin : Fn1 := tab32Fn wLo wHi linIR P0.GenDirScalar.dirFn "expf_rest_scalar" "mathri_expf_p6_scalar"
def fnTab : Fn1 := tab32Fn wLo wHi tabIR P0.GenDirScalar.dirFn "expf_rest_scalar" "mathri_expf_p16_scalar"
def fnSch : Fn1 :=
  tab32Fn wLo wHi (Mathri.Exp2.schIR wSch) P0.GenDirScalar.dirFn "expf_rest_scalar" "mathri_expf_p20_scalar"

theorem p6_any (m : Mode) : ExpSpec32 (fnLin.runM m) 6 :=
  fn_spec m (linIR_evalM m) (by norm_num) (fun _ hx h => kLin_spec m hx h) _
theorem p16_any (m : Mode) : ExpSpec32 (fnTab.runM m) 16 :=
  fn_spec m (tabIR_evalM m) (by norm_num) (fun _ hx h => kTab_spec m hx h) _
theorem p20_any (m : Mode) : ExpSpec32 (fnSch.runM m) 20 :=
  fn_spec m (Mathri.Exp2.schIR_evalM m wSch) (by norm_num) (fun _ hx h => kSch_spec m hx h) _

def p6 : CertifiedExpf := ⟨fnLin, 6, "Mathri.Exp.F32.AnyMode.Inst.p6", of_any (p6_any .nearest)⟩
def p16 : CertifiedExpf := ⟨fnTab, 16, "Mathri.Exp.F32.AnyMode.Inst.p16", of_any (p16_any .nearest)⟩
def p20 : CertifiedExpf := ⟨fnSch, 20, "Mathri.Exp.F32.AnyMode.Inst.p20", of_any (p20_any .nearest)⟩

end Mathri.Exp.F32.AnyMode.Inst
