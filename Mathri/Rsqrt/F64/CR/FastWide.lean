/-
The kernel of the SPMD versions of `mathri_rsqrt_cr` with FMA, and of `mathri_rsqrt_in` in the directed modes, in any
rounding mode, on `2^-1022 ≤ x < 2^1020`. That of `CR/Fast.lean` takes the error of the root from `s² - x`, which
underflows for small `x`; this one takes it from `s·p - 1`:

    t  = 1/x                     s  = √x                  p  = s·t
    e  = (s·p - 1) + (t·x - 1)   pe = s·t - p             one FMA for each term
    tl = pe - p·e                1/√x ≈ p + tl/2

`p + tl/2` is within `2^-99.8/√x` (`wide_err`). It has one operation less, but a longer chain of them (four cycles on
the M4), so the scalar code keeps the other; of the lanes of an SPMD version on inputs of every magnitude almost none leaves
the range, where a 30th leaves the other's.
-/
module

public import Mathri.Rsqrt.F64.CR.FastMode
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Mode
import Mathri.F64.ModeDD

@[expose] public section

namespace Mathri.Rsqrt.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The model -/

/-- `s·p - 1`. -/
def wD (m : Mode) (x : Binary64) : Binary64 := ExecFloat.Binary.fma (mS m x) (mP m x) (d64 wNegOne) m
/-- `e = (s·p - 1) + (t·x - 1)`. -/
def wE (m : Mode) (x : Binary64) : Binary64 := ExecFloat.Binary.add (wD m x) (mTa m x) m
/-- `tl = pe - p·e`. -/
def wTl (m : Mode) (x : Binary64) : Binary64 := ExecFloat.Binary.fma (-mP m x) (wE m x) (mPe m x) m
/-- `p + tl/2`. -/
def wOut (m : Mode) (x : Binary64) : Binary64 := ExecFloat.Binary.fma (d64 wHalf) (wTl m x) (mP m x) m

/-- The word test of the range `[2^-1022, 2^1020)`. -/
def wRange (x : Binary64) : Prop :=
  (bits64 x - 0x0010000000000000#64).toNat < (0x7fa0000000000000#64).toNat

instance (x : Binary64) : Decidable (wRange x) := inferInstanceAs (Decidable (_ < _))

theorem wRange_spec {x : Binary64} (h : wRange x) : InRange x := by
  have hw := toNatBits_lt64 x
  unfold wRange at h
  have hb : (bits64 x).toNat = ExecFloat.Binary.toNatBits x := by
    rw [bits64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
  rw [BitVec.toNat_sub, hb, show (0x0010000000000000#64).toNat = 2 ^ 52 from rfl,
    show (0x7fa0000000000000#64).toNat = 2042 * 2 ^ 52 from rfl] at h
  exact inRange_of_word (by omega) (by omega)

/-- The lets of the kernel on `x` below its word `w`, down to `tl` and `p`. -/
def wideLetsIR {Γ : List Ty} {τ : Ty}
    (tail : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .u64 :: .f64 :: Γ) τ) :
    Exp (.u64 :: .f64 :: Γ) τ :=
  -- t: [t, w, x]
  .let_ "t" (.div64 (.f64 wOne64) (v# 1))
  -- s: [s, t, w, x]
  (.let_ "s" (.sqrt64 (v# 2))
  -- p: [p, s, t, w, x]
  (.let_ "p" (.mul64 (v# 0) (v# 1))
  -- e: [e, p, s, t, w, x]
  (.note (.rem "Correction tl/2, tl = pe - p*e, with e = (s*p - 1) + (t*x - 1), pe = s*t - p") <|
   .let_ "e" (.add64 (.fma64 (v# 1) (v# 0) (.f64 wNegOne)) (.fma64 (v# 2) (v# 4) (.f64 wNegOne)))
  -- tl: [tl, e, p, s, t, w, x]
  (.let_ "tl" (.fma64 (.neg64 (v# 1)) (v# 0) (.fma64 (v# 2) (v# 3) (.neg64 (v# 1)))) tail))))

/-! ## The error -/

/-- **The error of the kernel** in any mode. -/
theorem wide_err (m : Mode) {x : Binary64} (R : InRange x) :
    Fin64 (mP m x) ∧ Fin64 (wTl m x) ∧
      |val (mP m x) + val (wTl m x) / 2 - rsqrtR (val x)| ≤ 18 / 2 ^ 104 * rsqrtR (val x) ∧
      |val (wTl m x) / 2| ≤ 32 / 10 / 2 ^ 52 * rsqrtR (val x) ∧
      |val (mP m x) - rsqrtR (val x)| ≤ 32 / 10 / 2 ^ 52 * rsqrtR (val x) := by
  unfold rsqrtR
  have hX0 : 0 < val x := (two_zpow_pos _).trans_le R.lo
  have fx := R.fin
  obtain ⟨ha0, haX, a2, y2, α, β, γ, bα, bβ, bγ, fs, ft, fp, fpe, hα, hβ, gt, hst, hPa, vpe, hP, hpe⟩ :=
    p_specM m fx R.lo R.hi rfl
  generalize Real.sqrt (val x) = a at *
  have hV : 2 * u = V := by norm_num [u, V]
  have hη : 2 * η ≤ 1 / 2 ^ 200 := by norm_num [η]
  have b8 : ∀ {z : ℝ}, |z| ≤ V → |z| ≤ 1 / 8 := fun h => h.trans (by norm_num [V])
  have hy0 : 0 < 1 / a := by positivity
  have hP2 : |val (mP m x) * a| ≤ 2 := by
    rw [abs_mul, abs_of_pos ha0]
    have := mul_le_mul_of_nonneg_right hP ha0.le
    rwa [mul_assoc, one_div_mul_cancel ha0.ne', mul_one] at this
  obtain ⟨fn, vn⟩ : Fin64 (d64 wNegOne) ∧ val (d64 wNegOne) = -1 := by
    have := of_decodes (w := wNegOne) (q := -1) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  -- `s·p - 1`
  have esp : val (mS m x) * val (mP m x) + val (d64 wNegOne) = (1 + α) * (val (mP m x) * a) - 1 := by
    rw [hα, vn]; ring
  have hα' := abs_le.1 (b8 bα)
  have bD : |(1 + α) * (val (mP m x) * a) - 1| ≤ 4 := by
    have := abs_le.1 (pm (abs_le.2 ⟨by linarith only [hα'.1], by linarith only [hα'.2]⟩ : |1 + α| ≤ 9 / 8) hP2)
    rw [abs_le]; constructor <;> linarith only [this.1, this.2]
  obtain ⟨fd, vd⟩ := fmaM_val m fs fp fn (by rw [esp]; exact bD.trans (by norm_num))
  rw [esp] at vd
  change Fin64 (wD m x) at fd
  change val (wD m x) = _ at vd
  have ed := roundAtM_err m ((1 + α) * (val (mP m x) * a) - 1)
  rw [← vd, hV] at ed
  replace ed := ed.trans (add_le_add_right hη _)
  have bd : |val (wD m x)| ≤ 9 := by
    have := abs_le_of_sub ed
    have v1 : V * |(1 + α) * (val (mP m x) * a) - 1| ≤ 1 * 4 :=
      mul_le_mul (by norm_num [V]) bD (abs_nonneg _) (by norm_num)
    have : (1 : ℝ) / 2 ^ 200 ≤ 1 := by norm_num
    linarith only [‹|val (wD m x)| ≤ _›, v1, this, bD]
  -- `t·x - 1`
  have eta' : val (mT m x) * val x + val (d64 wNegOne) = val (mT m x) * val x - 1 := by rw [vn]; ring
  have hta : val (mT m x) * val x - 1 = β := by rw [hβ]; field_simp; ring
  obtain ⟨fta, vta⟩ := fmaM_val m ft fx fn (by rw [eta', hta]; exact (b8 bβ).trans (by norm_num))
  rw [eta', roundAtM_of_onGrid m gt, hta] at vta
  change Fin64 (mTa m x) at fta
  change val (mTa m x) = _ at vta
  -- `e`
  have be0 : |val (wD m x) + β| ≤ 10 := (abs_add_le _ _).trans (by linarith only [bd, b8 bβ])
  obtain ⟨fe, ve⟩ := addM_spec m fd fta (by rw [vta]; exact be0.trans (by norm_num))
  rw [vta] at ve
  change Fin64 (wE m x) at fe
  change val (wE m x) = _ at ve
  have ee := roundAtM_err m (val (wD m x) + β)
  rw [← ve, hV] at ee
  replace ee := ee.trans (add_le_add_right hη _)
  have be : |val (wE m x)| ≤ 21 := by
    have h := abs_le_of_sub ee
    have v1 : V * |val (wD m x) + β| ≤ 1 * 10 := mul_le_mul (by norm_num [V]) be0 (abs_nonneg _) (by norm_num)
    have : (1 : ℝ) / 2 ^ 200 ≤ 1 := by norm_num
    linarith only [h, v1, this, be0]
  -- `tl`
  have ez : val (-mP m x) * val (wE m x) + val (mPe m x) =
      val (mS m x) * val (mT m x) - val (mP m x) - val (mP m x) * val (wE m x) := by rw [val_neg fp, vpe]; ring
  obtain ⟨ftl, vtl⟩ := fmaM_val m (neg_fin fp) fe fpe (by
    have e := abs_le.1 (pm hP be)
    have f := abs_le.1 hpe
    have big : 64 * (2 : ℝ) ^ (511 : ℤ) ≤ 2 ^ (1023 : ℤ) := by norm_num
    rw [ez, ← vpe, abs_le]; constructor <;> linarith only [e.1, e.2, f.1, f.2, hy0, y2, big])
  change Fin64 (wTl m x) at ftl
  change val (wTl m x) = _ at vtl
  rw [ez] at vtl
  have etl := roundAtM_err m (val (mS m x) * val (mT m x) - val (mP m x) - val (mP m x) * val (wE m x))
  rw [← vtl, hV] at etl
  have hza : (val (mS m x) * val (mT m x) - val (mP m x) - val (mP m x) * val (wE m x)) * a =
      (1 + α) * (1 + β) - val (mP m x) * a - val (mP m x) * a * val (wE m x) := by
    rw [hst]; field_simp
  have hηa : 2 * η * a ≤ 1 / 2 ^ 200 := by
    refine (mul_le_mul_of_nonneg_left a2 (by norm_num [η])).trans ?_; norm_num [η]
  have hT : |val (wTl m x) * a - ((1 + α) * (1 + β) - val (mP m x) * a - val (mP m x) * a * val (wE m x))| ≤
      V * |(1 + α) * (1 + β) - val (mP m x) * a - val (mP m x) * a * val (wE m x)| + 1 / 2 ^ 200 := by
    rw [← hza, ← sub_mul, abs_mul, abs_mul, abs_of_pos ha0]
    refine (mul_le_mul_of_nonneg_right etl ha0.le).trans ?_
    rw [add_mul, mul_assoc]
    exact add_le_add_right hηa _
  obtain ⟨n1, n2, n3⟩ := wide_norm bα bβ bγ hPa ed ee hT
  have hya : a⁻¹ * a = 1 := inv_mul_cancel₀ ha0.ne'
  have conv : ∀ {v c : ℝ}, |v * a| ≤ c → |v| ≤ c * a⁻¹ := fun {v c} h => by
    rw [abs_mul, abs_of_pos ha0] at h
    rwa [← div_eq_mul_inv, le_div_iff₀ ha0]
  exact ⟨fp, ftl, conv (by rwa [sub_mul, add_mul, hya, div_mul_eq_mul_div]),
    conv (by rwa [div_mul_eq_mul_div]), conv (by rwa [sub_mul, hya])⟩

private theorem wHalf_val : Fin64 (d64 wHalf) ∧ val (d64 wHalf) = 1 / 2 := by
  have := of_decodes (w := wHalf) (q := 1 / 2) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- **The kernel rounds correctly in every mode** when its test passes. -/
theorem wide_rm (m : Mode) {x : Binary64} (hr : wRange x) (hc : mOk x (wTl m x)) :
    Fin64 (wOut m x) ∧ IsRound m (rsqrtR (val x)) (wOut m x) := by
  have R := wRange_spec hr
  obtain ⟨fp, ft, e1, e2, e3⟩ := wide_err m R
  refine rm_of_err m (k := 1) R zero_le_one le_rfl fp ft (by rw [zpow_one]; ring) e1 e2 e3 hc fun h => ?_
  obtain ⟨fh, vh⟩ := wHalf_val
  have e : val (d64 wHalf) * val (wTl m x) + val (mP m x) = val (mP m x) + val (wTl m x) / 2 := by rw [vh]; ring
  obtain ⟨f, v⟩ := fmaM_val m fh ft fp (by rw [e]; exact h)
  exact ⟨f, by rw [← e]; exact v⟩

/-! ## The program -/

/-- The model in the mode `m`. -/
noncomputable def rsWideF (m : Mode) (x : Binary64) : Binary64 :=
  if wRange x then
    if mOk x (wTl m x) then wOut m x else rsF m x
  else rsF m x

/-- The program. -/
def wideFn : Fn1D := ⟨"mathri_rsqrt_cr_wide",
  -- w: [w, x]
  .note (.rem "Fast path for 2^-1022 <= x < 2^1020 in every rounding mode; else the integer program") <|
  .let_ "w" (.bits64 (v# 0))
  (.ite (.expect (.ult (.isub (v# 0) (.word 0x0010000000000000#64)) (.word 0x7fa0000000000000#64)) true)
    (.note (.rem "rsqrt(x) = sqrt(x)*(1/x): t = 1/x, s = sqrt(x), p = s*t") <|
     wideLetsIR
    (.note (.rem "tl near a multiple of 2^48 (rounding boundary) or tiny: cold call, else p + tl/2") <|
     .ite (.expect (mOkIR (v# 5) (v# 0)) true) (.fma64 (.f64 wHalf) (v# 0) (v# 2)) (slowIR (v# 6))))
    (slowIR (v# 1)))⟩

private theorem slow_evalM (m : Mode) (x : Binary64) :
    rsIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = rsF m x := fn_runM m x

theorem wideFn_runM (m : Mode) (x : Binary64) : wideFn.runM m x = rsWideF m x := by
  unfold wideFn Fn1D.runM wideLetsIR mOkIR slowIR rsWideF
  simp only [Exp.evalM, Env.get, Env.pushT, decide_eq_true_eq]
  exact if_congr Iff.rfl (if_congr Iff.rfl rfl (slow_evalM m x)) (slow_evalM m x)

end Mathri.Rsqrt.F64
