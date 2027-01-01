/-
The scalar `p6`, `p16` and `p20` of `exp2f` with FMA in every rounding mode, with no guard and no other program outside
round-to-nearest: one test on `|x|`, then a binary32 kernel (`Mathri.FastM.tab32Fn`), on `|x| < 125`:

    p6:   te + te·R, the table of `2^(j/256)` and one linear term   (`Mathri.FastM.linMul_spec`, `lin32_close`)
    p16:  te alone                                                 (`te32_close`)
    p20:  Schraudolph's trick                                      (`Mathri.Exp2.schM_spec`)

The other inputs run the program `Mathri.Exp2.F32.P0.GenDirScalar.dirFn`, which keeps `p0`'s promise in every
mode and has the family's ends; it rests on the axiom `Mathri.TMD.exp2f_cell`, the kernels on none.
-/
module

public import Mathri.Exp2.F32.P0.GenDirScalar
public import Mathri.Exp2.F32.AnyMode.Tab32
public import Mathri.Exp2.F32.AnyMode.SchAny
public import Mathri.Exp2.F32.AnyMode.TabAny
import Mathri.Promise
import Mathri.Exp2.F32.P0.AnySpec
import Mathri.F32.Decode
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp2.F32.AnyMode.Inst

open Mathri.IR Mathri.FastM Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The test: `2^-26 ≤ |x| < 125`. -/
def wLo : ℕ := 0x32800000
def wHi : ℕ := 0x42fa0000

/-- `log 2` in binary32. -/
def wC : ℕ := 0x3f317218
private theorem wC_dec : F32.Fin32 (f32w wC) ∧ F32.val (f32w wC) = 1453635 / 2097152 := by
  obtain ⟨h1, h2⟩ := F32.of_decodes (w := wC) (q := 1453635 / 2097152) (by decide +kernel)
  exact ⟨h1, h2.trans (by push_cast; norm_num)⟩

/-- The kernel of `p6` in the mode `m`. -/
noncomputable def kLin (m : Mode) (x : Binary32) : Binary32 :=
  ExecFloat.Binary.fma (ExecFloat.Binary.mul (te32F (redS m 8 x)) (redR m 8 x) m) (f32w wC)
    (te32F (redS m 8 x)) m

/-- The kernel of `p16`. -/
noncomputable def kTab (m : Mode) (x : Binary32) : Binary32 := te32F (redS m 8 x)

def linIR : Exp [.u32, .f32] .f32 :=
  .note (.rem "s = 1.5*2^15 + x is 1.5*2^15 + k/256;") <|
  .note (.rem "r = x - k/256; te = 2^(k/256) from a table by the bits of s; te + te*r*log(2).") <|
  .let_ "s" (.add (v# 1) (.f32 (wBig 8)))
  (.let_ "r" (.sub (v# 2) (.sub (v# 0) (.f32 (wBig 8))))
  (.let_ "te" (te32IR (v# 1))
    (.fma (.mul (v# 0) (v# 1)) (.f32 wC) (v# 0))))

def tabIR : Exp [.u32, .f32] .f32 :=
  .note (.rem "s = 1.5*2^15 + x is 1.5*2^15 + k/256;") <|
  .note (.rem "the result is 2^(k/256) from a table by the bits of s.") <|
  .let_ "s" (.add (v# 1) (.f32 (wBig 8))) (te32IR (v# 0))

theorem linIR_evalM (m : Mode) (ux : BitVec 32) (x : Binary32) :
    linIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = kLin m x := rfl

theorem tabIR_evalM (m : Mode) (ux : BitVec 32) (x : Binary32) :
    tabIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = kTab m x := rfl

private theorem ln2_b : 69314718 / 10 ^ 8 ≤ Real.log 2 ∧ Real.log 2 ≤ 69314719 / 10 ^ 8 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  constructor <;> norm_num at h1 h2 ⊢ <;> linarith only [h1, h2]

private theorem split {k : ℤ} {X : ℝ} :
    (2 : ℝ) ^ ((k : ℝ) / 256) * Real.exp ((X - k / 256) * Real.log 2) = (2 : ℝ) ^ X := by
  rw [← Mathri.Real.two_rpow_eq, ← Mathri.Real.two_rpow_add]; congr 1; ring

private theorem R_le {d : ℝ} (h : |d| ≤ 1 / 256) : |d * Real.log 2| ≤ 272 / 10 ^ 5 := by
  obtain ⟨l1, l2⟩ := ln2_b
  have hl : |Real.log 2| ≤ 69314719 / 10 ^ 8 := abs_le.2 ⟨by linarith only [l1], l2⟩
  rw [abs_mul]
  exact (mul_le_mul h hl (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem kTab_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h : |F32.val x| < 125) :
    F32.Fin32 (kTab m x) ∧ |F32.val (kTab m x) - (2 : ℝ) ^ F32.val x| ≤
      2 ^ (16 : ℤ) * F32.ulp ((2 : ℝ) ^ F32.val x) := by
  obtain ⟨k, hk, hd, hb, -, -⟩ := redAdd_any m hx h.le
  have hk' := abs_le.1 hk
  obtain ⟨tf, t1, -, te⟩ := te32_spec hb (by omega) (by omega)
  have hc := te32_close (Mathri.Real.two_rpow_pos _) te (R_le hd)
  rw [split] at hc
  exact ⟨tf, close_ulp (Mathri.Real.two_rpow_pos _) hc (by norm_num)⟩

theorem kLin_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h : |F32.val x| < 125) :
    F32.Fin32 (kLin m x) ∧ |F32.val (kLin m x) - (2 : ℝ) ^ F32.val x| ≤
      2 ^ (6 : ℤ) * F32.ulp ((2 : ℝ) ^ F32.val x) := by
  obtain ⟨k, hk, hd, hb, rf, rv⟩ := redAdd_any m hx h.le
  have hk' := abs_le.1 hk
  obtain ⟨tf, t1, t2, te⟩ := te32_spec hb (by omega) (by omega)
  obtain ⟨cf, cv⟩ := wC_dec
  obtain ⟨l1, l2⟩ := ln2_b
  have hr := round32_err m (F32.val x - k / 256)
  rw [← rv] at hr
  have hr' : |F32.val (redR m 8 x) - (F32.val x - k / 256)| ≤ 1 / 10 ^ 9 := by
    norm_num at hr hd ⊢; linarith only [hr, hd]
  have hrs : |F32.val (redR m 8 x)| ≤ 1 / 200 := by
    have h3 := abs_add_le (F32.val (redR m 8 x) - (F32.val x - k / 256)) (F32.val x - k / 256)
    rw [sub_add_cancel] at h3
    norm_num at hr' hd h3 ⊢; linarith only [hr', hd, h3]
  have hcl : |(1453635 / 2097152 : ℝ) - Real.log 2| ≤ 2 / 10 ^ 8 := by
    rw [abs_le]; constructor <;> (norm_num at l1 l2 ⊢; linarith only [l1, l2])
  have hrR : |F32.val (redR m 8 x) * F32.val (f32w wC) - (F32.val x - k / 256) * Real.log 2| ≤ 1 / 10 ^ 7 := by
    rw [cv]
    have e : F32.val (redR m 8 x) * (1453635 / 2097152) - (F32.val x - k / 256) * Real.log 2 =
        F32.val (redR m 8 x) * (1453635 / 2097152 - Real.log 2) +
          (F32.val (redR m 8 x) - (F32.val x - k / 256)) * Real.log 2 := by ring
    have hl : |Real.log 2| ≤ 1 := abs_le.2 ⟨by linarith only [l1], by linarith only [l2]⟩
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    refine (add_le_add (mul_le_mul hrs hcl (abs_nonneg _) (by norm_num))
      (mul_le_mul hr' hl (abs_nonneg _) (by norm_num))).trans (by norm_num)
  obtain ⟨yf, ye⟩ := linMul_spec m tf t1 t2 rf cf (by norm_num) (R_le hd) hrs
    (by rw [cv]; norm_num [abs_le]) hrR
  have hc := lin32_close (lt_of_lt_of_le (by positivity) t1) (Mathri.Real.two_rpow_pos _) te (R_le hd)
    (by norm_num) ye
  rw [split] at hc
  exact ⟨yf, close_ulp (Mathri.Real.two_rpow_pos _) hc (by norm_num)⟩

/-- The multiplier `256` of `p20`. -/
def wSch : ℕ := 0x43800000

theorem kSch_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h : |F32.val x| < 125) :
    F32.Fin32 (Mathri.Exp2.schM m wSch x) ∧ |F32.val (Mathri.Exp2.schM m wSch x) - (2 : ℝ) ^ F32.val x| ≤
      2 ^ (20 : ℤ) * F32.ulp ((2 : ℝ) ^ F32.val x) := by
  obtain ⟨af, av⟩ := F32.of_decodes (w := wSch) (q := 256) (by decide +kernel)
  replace av : F32.val (f32w wSch) = 256 := av.trans (by norm_num)
  obtain ⟨yf, ye⟩ := Mathri.Exp2.schM_spec m af hx (by
    rw [av, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 256)]; linarith only [h])
    (z := F32.val x) (by rw [av, mul_div_cancel_right₀ _ (by norm_num), sub_self, abs_zero]; norm_num)
  exact ⟨yf, close_ulp (Mathri.Real.two_rpow_pos _) ye (by norm_num)⟩

/-- One kernel in front of the program of the ends. -/
theorem fn_spec (m : Mode) {ker : Exp [.u32, .f32] .f32} {K : Binary32 → Binary32} {p : ℤ}
    (hK : ∀ ux x, ker.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = K x)
    (hp : 0 ≤ p) (h : ∀ x : Binary32, F32.Fin32 x → |F32.val x| < 125 → F32.Fin32 (K x) ∧
      |F32.val (K x) - (2 : ℝ) ^ F32.val x| ≤ 2 ^ p * F32.ulp ((2 : ℝ) ^ F32.val x)) (name : String) :
    Exp2Spec32 ((tab32Fn wLo wHi ker P0.GenDirScalar.dirFn "exp2f_rest_scalar" name).runM m) p := by
  have hs := P0.GenDirScalar.spec m
  refine exp2Spec32_of_cases (g := P0.GenDirScalar.dirFn.runM m)
    ⟨fun x hx hl => F32.close_mono (hs.1 x hx hl) hp, hs.2⟩ fun x => ?_
  refine (tab32Fn_cases m (by decide) (by decide) (by decide) hK _ _ name x).imp id ?_
  rintro ⟨hx, hb, e⟩
  rw [show F32.wordAbs32 wHi = 125 by unfold wHi F32.wordAbs32; norm_num] at hb
  rw [e]
  exact ⟨hx, hb.trans (by norm_num), h x hx hb⟩

theorem of_any {f : Fn1} {p : ℤ} (h : Exp2Spec32 (f.runM .nearest) p) : Exp2Spec32 f.run p :=
  (funext f.runM_nearest : f.runM .nearest = f.run) ▸ h

def fnLin : Fn1 := tab32Fn wLo wHi linIR P0.GenDirScalar.dirFn "exp2f_rest_scalar" "mathri_exp2f_p6_scalar"
def fnTab : Fn1 := tab32Fn wLo wHi tabIR P0.GenDirScalar.dirFn "exp2f_rest_scalar" "mathri_exp2f_p16_scalar"
def fnSch : Fn1 :=
  tab32Fn wLo wHi (Mathri.Exp2.schIR wSch) P0.GenDirScalar.dirFn "exp2f_rest_scalar" "mathri_exp2f_p20_scalar"

theorem p6_any (m : Mode) : Exp2Spec32 (fnLin.runM m) 6 :=
  fn_spec m (linIR_evalM m) (by norm_num) (fun _ hx h => kLin_spec m hx h) _
theorem p16_any (m : Mode) : Exp2Spec32 (fnTab.runM m) 16 :=
  fn_spec m (tabIR_evalM m) (by norm_num) (fun _ hx h => kTab_spec m hx h) _
theorem p20_any (m : Mode) : Exp2Spec32 (fnSch.runM m) 20 :=
  fn_spec m (Mathri.Exp2.schIR_evalM m wSch) (by norm_num) (fun _ hx h => kSch_spec m hx h) _

def p6 : CertifiedExp2f := ⟨fnLin, 6, "Mathri.Exp2.F32.AnyMode.Inst.p6", of_any (p6_any .nearest)⟩
def p16 : CertifiedExp2f := ⟨fnTab, 16, "Mathri.Exp2.F32.AnyMode.Inst.p16", of_any (p16_any .nearest)⟩
def p20 : CertifiedExp2f := ⟨fnSch, 20, "Mathri.Exp2.F32.AnyMode.Inst.p20", of_any (p20_any .nearest)⟩

end Mathri.Exp2.F32.AnyMode.Inst
