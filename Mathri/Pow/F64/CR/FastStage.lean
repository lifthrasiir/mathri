/-
**The fast path of `pow_cr` as a `Mathri.Pow.F64.Stage`**, which `Mathri.Pow.F64.CR.LnInst` puts in
front of the double-double stage. Where the flag of `Mathri.Pow.F64.Fs.fsRun` is `0`, `T + T·(q - e)`
and `T + T·(q + e)` lie on both sides of `x^y` and have the same rounding, which is then that of `x^y`,
and of `T + T·q` between them (`fsRun_spec`).
-/
module

public import Mathri.Pow.F64.CR.Stage
public import Mathri.Pow.F64.CR.FastFn
public import Mathri.Pow.F64.CR.FastKer
public import Mathri.Pow.F64.CR.DdTable
public import Mathri.Exp2.F64.P0.Table
import Mathri.Pow.F64.CR.DdRed
import Mathri.Pow.F64.CR.DdStage
import Mathri.Pow.F64.CR.FastExp
import Mathri.Pow.F64.Core
import Mathri.F64.Abs
import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Pow.F64.Fs

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp2 (p0TabOK)
open Mathri.Pow.F64.Dd (ddTabOK ddExpOK ddIn_spec ddIn rpow_lt_ovf)

set_option exponentiation.threshold 2000

/-! ## The test -/

theorem fse_spec {tl : Binary64} (ft : Fin64 tl) (ht : |val tl| < 1 / 64) :
    Fin64 (fse tl) ∧ 8 / 2 ^ 53 * |val tl| * (1 - 1 / 2 ^ 50) + 2 / 2 ^ 62 * (1 - 1 / 2 ^ 50) ≤ val (fse tl) ∧
      val (fse tl) ≤ 1 / 2 ^ 55 := by
  have h1 : Fin64 (d64 wW1) ∧ val (d64 wW1) = 1 / 2 ^ 50 := by
    have := of_decodes (w := wW1) (q := 1 / 2 ^ 50) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have h2 : Fin64 (d64 wW2) ∧ val (d64 wW2) = 1 / 2 ^ 61 := by
    have := of_decodes (w := wW2) (q := 1 / 2 ^ 61) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have t0 := abs_nonneg (val tl)
  obtain ⟨f, e, -⟩ := rn_fma (abs_fin ft) h1.1 h2.1 (A := 1) (B := 1) (C := 1)
    (by rw [val_abs ft, abs_abs]; linarith only [ht])
    (by rw [h1.2, abs_of_pos (by positivity)]; norm_num)
    (by rw [h2.2, abs_of_pos (by positivity)]; norm_num) (by norm_num)
  have e := weaken_η e
  rw [val_abs ft, h1.2, h2.2, abs_of_nonneg (show 0 ≤ |val tl| * (1 / 2 ^ 50) + 1 / 2 ^ 61 by positivity)] at e
  exact ⟨f, by unfold fse; linarith only [(abs_le.1 e).1, t0], by unfold fse; linarith only [(abs_le.1 e).2, ht]⟩

/-- `T + T·s`, rounded. -/
private theorem end_val {T s : Binary64} (fT : Fin64 T) (fs : Fin64 s) (t0 : 0 < val T)
    (t1 : val T ≤ 2 ^ (1022 : ℤ)) (hs : |val s| ≤ 1 / 2) :
    Fin64 (ExecFloat.Binary.fma T s T) ∧
      val (ExecFloat.Binary.fma T s T) = Model.roundAt fmt (val T * val s + val T) := by
  have f := fma_fin fT fs fT (by
    have a := abs_add_le (val T * val s) (val T)
    have b := pm (abs_of_pos t0).le hs
    rw [abs_of_pos t0] at a
    have c : (2 : ℝ) ^ (1023 : ℤ) = 2 * 2 ^ (1022 : ℤ) := by
      rw [show (1023 : ℤ) = 1 + 1022 by norm_num, zpow_add₀ (by norm_num), zpow_one]
    rw [c]; linarith only [a, b, t0, t1])
  exact ⟨f, fma_val f⟩

private theorem test {T q e : Binary64} {V κ : ℝ} (fT : Fin64 T) (fq : Fin64 q) (fe : Fin64 e)
    (t0 : 0 < val T) (t1 : val T ≤ 2 ^ (1022 : ℤ)) (q1 : |val q| ≤ 15 / 10000) (e1 : 0 ≤ val e)
    (e2 : val e ≤ 1 / 2 ^ 55) (hκ : κ + 1 / 2 ^ 63 ≤ val e)
    (hV : |V - val T * (1 + val q)| ≤ val T * κ)
    (heq : ExecFloat.Binary.fma T (q - e) T = ExecFloat.Binary.fma T (q + e) T) :
    Fin64 (ExecFloat.Binary.fma T q T) ∧ val (ExecFloat.Binary.fma T q T) = Model.roundAt fmt V := by
  obtain ⟨a1, a2⟩ := abs_le.1 q1
  have b1 : |val q - val e| ≤ 1 / 2 ^ 9 := by rw [abs_le]; constructor <;> linarith only [a1, a2, e1, e2]
  have b2 : |val q + val e| ≤ 1 / 2 ^ 9 := by rw [abs_le]; constructor <;> linarith only [a1, a2, e1, e2]
  have big : (1 : ℝ) / 2 ^ 9 ≤ 2 ^ (1023 : ℤ) := by norm_num
  have fm := sub_fin fq fe (b1.trans big)
  have fp := add_fin fq fe (b2.trans big)
  have vm := sub_val fm
  have vp := add_val fp
  have rm := abs_le.1 (rn_small b1)
  have rp := abs_le.1 (rn_small b2)
  rw [← vm] at rm; rw [← vp] at rp
  -- `q - e ≤ q ≤ q + e` after rounding
  have m1 : val (q - e) ≤ val q := by
    have := Model.roundAt_mono fmt (by linarith only [e1] : val q - val e ≤ val q)
    rwa [← vm, roundAt_of_onGrid (onGrid_val fq)] at this
  have m2 : val q ≤ val (q + e) := by
    have := Model.roundAt_mono fmt (by linarith only [e1] : val q ≤ val q + val e)
    rwa [← vp, roundAt_of_onGrid (onGrid_val fq)] at this
  obtain ⟨f0, v0⟩ := end_val fT fq t0 t1 (q1.trans (by norm_num))
  obtain ⟨f1, v1⟩ := end_val fT fm t0 t1 (abs_le.2 ⟨by linarith only [rm.1, a1, e2], by linarith only [m1, a2]⟩)
  obtain ⟨f2, v2⟩ := end_val fT fp t0 t1 (abs_le.2 ⟨by linarith only [m2, a1], by linarith only [rp.2, a2, e2]⟩)
  have w1 := mul_le_mul_of_nonneg_left m1 t0.le
  have w2 := mul_le_mul_of_nonneg_left m2 t0.le
  have w3 := mul_le_mul_of_nonneg_left (by linarith only [rm.2, hκ] : val (q - e) ≤ val q - κ) t0.le
  have w4 := mul_le_mul_of_nonneg_left (by linarith only [rp.1, hκ] : val q + κ ≤ val (q + e)) t0.le
  obtain ⟨h1, h2⟩ := abs_le.1 hV
  have x1 := Model.roundAt_mono fmt (by linarith only [w3, h1] : val T * val (q - e) + val T ≤ V)
  have x2 := Model.roundAt_mono fmt (by linarith only [w4, h2] : V ≤ val T * val (q + e) + val T)
  have x3 := Model.roundAt_mono fmt (by linarith only [w1] : val T * val (q - e) + val T ≤ val T * val q + val T)
  have x4 := Model.roundAt_mono fmt (by linarith only [w2] : val T * val q + val T ≤ val T * val (q + e) + val T)
  rw [← v1, heq, v2] at x1 x3
  exact ⟨f0, by rw [v0]; exact (le_antisymm x4 x3).trans (le_antisymm x1 x2)⟩

/-- **The end of the correctly rounded programs**: where the flag is `0`, the value is `RN(2^X)`. -/
theorem fsEnd_spec {T q tl : Binary64} {X : ℝ} (ft : Fin64 tl) (ht : |val tl| < 1 / 64)
    (K : Ker X (78 / 10 / 2 ^ 53 * |val tl| + 149 / 100 / 2 ^ 62 + 1 / 2 ^ 88) T q)
    (h : (fsEnd T q (fse tl)).2 = 0#64) :
    Fin64 (fsEnd T q (fse tl)).1 ∧
      val (fsEnd T q (fse tl)).1 = Model.roundAt fmt ((2 : ℝ) ^ X) := by
  unfold fsEnd at h ⊢
  simp only at h ⊢
  have h1 := congrArg BitVec.toNat (ite_zero h)
  obtain ⟨fe, e2, e3⟩ := fse_spec ft ht
  have tl0 := abs_nonneg (val tl)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _),
    Nat.mod_eq_of_lt (toNatBits_lt64 _)] at h1
  have hw : ExecFloat.Binary.fma T (q - fse tl) T = ExecFloat.Binary.fma T (q + fse tl) T := by
    rw [← ExecFloat.Binary.ofNatBits_toNatBits (ExecFloat.Binary.fma T (q - fse tl) T), h1,
      ExecFloat.Binary.ofNatBits_toNatBits]
  exact test K.fT K.fq fe K.t0 K.t1 K.q1 (le_trans (by positivity) e2) e3
    (by linarith only [e2, tl0, ht]) K.hV hw

/-! ## The stage -/

/-- **The fast path.** Where the flag is `0`, the value is `RN(2^(y·log2 x))`. -/
theorem fsRun_spec {T E : List (BitVec 64)} (hT : ddTabOK T = true) (hE : p0TabOK E = true)
    (hE' : ddExpOK E = true) {x y : Binary64} (fx : Fin64 x) (hx : (2 : ℝ) ^ (-1022 : ℤ) ≤ val x)
    (hx1 : val x ≠ 1) (fy : Fin64 y) (y1 : 1 / 2 ^ 70 ≤ |val y|) (y2 : |val y| ≤ 2 ^ 64)
    (h : (fsRun T (fsExp E) x y).2 = 0#64) :
    Fin64 (fsRun T (fsExp E) x y).1 ∧
      val (fsRun T (fsExp E) x y).1 = Model.roundAt fmt ((2 : ℝ) ^ (val y * Real.logb 2 (val x))) ∧
      |val y * Real.logb 2 (val x)| ≤ 1013 := by
  have hL : Real.logb 2 (val x) ≠ 0 :=
    Real.logb_ne_zero_of_pos_of_ne_one (by norm_num) (lt_of_lt_of_le (two_zpow_pos _) hx) hx1
  have H := inL_of_in hL (ddIn_spec hT fx hx)
  unfold fsRun at h ⊢
  simp only at h ⊢
  generalize (ddIn T x).1 = r at *
  generalize (ddIn T x).2.1 = s0 at *
  generalize (ddIn T x).2.2 = ll at *
  by_cases hr : fsRange (y * fsSh r s0) (fsTl y (fsSh r s0) (fsLo r s0 ll)) = true
  swap
  · rw [ite_eq_right hr] at h; exact absurd h (by decide)
  rw [ite_eq_left hr] at h ⊢
  obtain ⟨⟨fP, a1⟩, ft, a2⟩ := fsRangeW_spec (a := BitVec.ofNat 64 0x408fa00000000000)
    (b := 0x3f90000000000000#64) (by decide) (by decide) (by decide) (by decide) hr
  rw [show wordAbs (BitVec.ofNat 64 0x408fa00000000000).toNat = 1012 by
    change wordAbs 0x408fa00000000000 = 1012; unfold wordAbs; norm_num] at a1
  rw [show wordAbs (0x3f90000000000000#64).toNat = 1 / 64 by
    change wordAbs 0x3f90000000000000 = 1 / 64; unfold wordAbs; norm_num] at a2
  clear hr
  have hX : |val y * Real.logb 2 (val x) - val y * Real.logb 2 (val x)| ≤ 1 / 2 ^ 90 := by
    rw [sub_self, abs_zero]; positivity
  have K := fk_spec hE hE' H fy y1 y2 hX fP (a1.trans (by norm_num)) a2
  have xb := fk_X H fy y1 y2 hX (a1.trans (by norm_num)) a2
  unfold fsE at h ⊢
  obtain ⟨r1, r2⟩ := fsEnd_spec ft a2 K h
  exact ⟨r1, r2, by linarith only [xb, a1]⟩

/-- **The fast path**, on the table `T` of the logarithm and the table `E` of `exp2_p0`. -/
def stage {T E : List (BitVec 64)} (hT : ddTabOK T = true) (hE : p0TabOK E = true)
    (hE' : ddExpOK E = true) : Stage where
  ir := fsIR T (fsExp E)
  run := fsRun T (fsExp E)
  eval x y ρ := fsIR_eval T (fsExp E) x y ρ
  noFail := rfl
  sound x y fx hx hx1 fy y1 y2 h := by
    have hpow : powR (val x) (val y) = (2 : ℝ) ^ (val y * Real.logb 2 (val x)) :=
      pd_rpow (lt_of_lt_of_le (two_zpow_pos _) hx)
    obtain ⟨f, v, hX⟩ := fsRun_spec hT hE hE' fx hx hx1 fy y1 y2 h
    rw [hpow]
    exact ⟨rpow_lt_ovf hX, f, v⟩

end Mathri.Pow.F64.Fs
