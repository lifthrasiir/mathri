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

/-- What the product `T·q` rounds without FMA, relatively to `T ≥ 2^-1003`. -/
noncomputable def xE (nf : Bool) : ℝ := if nf then 1 / 2 ^ 62 else 0

theorem width {tl : Binary64} {a b : Nat} {A B : ℝ} (nf : Bool) (ft : Fin64 tl) (ht : |val tl| < 1 / 64)
    (ha : Fin64 (d64 a) ∧ val (d64 a) = A) (hb : Fin64 (d64 b) ∧ val (d64 b) = B) (A0 : 0 ≤ A) (A1 : A ≤ 1 / 2 ^ 49)
    (B0 : 0 ≤ B) (B1 : B ≤ 1 / 2 ^ 59) :
    Fin64 (ma nf (ExecFloat.Binary.abs tl) (d64 a) (d64 b)) ∧
      |val (ma nf (ExecFloat.Binary.abs tl) (d64 a) (d64 b)) - (|val tl| * A + B)| ≤ 1 / 2 ^ 106 := by
  have t0 := abs_nonneg (val tl)
  obtain ⟨f, e⟩ := ma_err nf (abs_fin ft) ha.1 hb.1 (A := 1) (B := 1) (C := 1)
    (by rw [val_abs ft, abs_abs]; linarith only [ht]) (by rw [ha.2, abs_of_nonneg A0]; linarith only [A1])
    (by rw [hb.2, abs_of_nonneg B0]; linarith only [B1]) (by norm_num)
  have m0 := mul_nonneg t0 A0
  have m1 := mul_le_mul ht.le A1 A0 (by norm_num)
  have x := xtr_le nf (le_refl |val (ExecFloat.Binary.abs tl) * val (d64 a)|)
  rw [val_abs ft, ha.2, hb.2, abs_of_nonneg (add_nonneg m0 B0)] at e
  rw [val_abs ft, ha.2, abs_of_nonneg m0] at x
  rw [abs_of_nonneg m0] at e
  exact ⟨f, by linarith only [e, x, m1, B1]⟩

theorem fse_spec (nf : Bool) {tl : Binary64} (ft : Fin64 tl) (ht : |val tl| < 1 / 64) :
    Fin64 (fse nf tl) ∧ kE nf |val tl| + 1 / 2 ^ 88 + 1 / 2 ^ 63 + xE nf ≤ val (fse nf tl) ∧
      val (fse nf tl) ≤ 1 / 2 ^ 55 := by
  have t0 := abs_nonneg (val tl)
  cases nf
  · obtain ⟨f, e⟩ := width false ft ht (a := wW1 false) (b := wW2 false) (A := 1 / 2 ^ 50) (B := 1 / 2 ^ 61)
      (by have := of_decodes (w := wW1 false) (q := 1 / 2 ^ 50) (by decide +kernel)
          exact ⟨this.1, by rw [this.2]; norm_num⟩)
      (by have := of_decodes (w := wW2 false) (q := 1 / 2 ^ 61) (by decide +kernel)
          exact ⟨this.1, by rw [this.2]; norm_num⟩) (by positivity) (by norm_num) (by positivity) (by norm_num)
    obtain ⟨e1, e2⟩ := abs_le.1 e
    refine ⟨f, ?_, by unfold fse; linarith only [e2, ht]⟩
    rw [kE, xE, ite_eq_right (by decide), ite_eq_right (by decide)]; unfold fse; linarith only [e1, t0]
  · obtain ⟨f, e⟩ := width true ft ht (a := wW1 true) (b := wW2 true) (A := 21 / 2 / 2 ^ 53) (B := 1 / 2 ^ 60)
      (by have := of_decodes (w := wW1 true) (q := 21 / 2 / 2 ^ 53) (by decide +kernel)
          exact ⟨this.1, by rw [this.2]; norm_num⟩)
      (by have := of_decodes (w := wW2 true) (q := 1 / 2 ^ 60) (by decide +kernel)
          exact ⟨this.1, by rw [this.2]; norm_num⟩) (by positivity) (by norm_num) (by positivity) (by norm_num)
    obtain ⟨e1, e2⟩ := abs_le.1 e
    refine ⟨f, ?_, by unfold fse; linarith only [e2, ht]⟩
    rw [kE, xE, ite_eq_left rfl, ite_eq_left rfl]; unfold fse; linarith only [e1, t0]

/-- `T·s` as `ma nf T s T` adds it. -/
noncomputable def pTs (nf : Bool) (x : ℝ) : ℝ := if nf then Model.roundAt fmt x else x

theorem pTs_mono (nf : Bool) {x y : ℝ} (h : x ≤ y) : pTs nf x ≤ pTs nf y := by
  unfold pTs; split_ifs
  · exact Model.roundAt_mono fmt h
  · exact h

/-- `T + T·s`, rounded once or twice. -/
theorem ma_tq (nf : Bool) {T s : Binary64} (fT : Fin64 T) (fs : Fin64 s) (t0 : 0 < val T)
    (t1 : val T ≤ 2 ^ (1022 : ℤ)) (hs : |val s| ≤ 16 / 10000) (lo : nf = true → (2 : ℝ) ^ (-1003 : ℤ) ≤ val T) :
    Fin64 (ma nf T s T) ∧ val (ma nf T s T) = Model.roundAt fmt (pTs nf (val T * val s) + val T) ∧
      |pTs nf (val T * val s) - val T * val s| ≤ val T * xE nf := by
  have m := pm (abs_of_pos t0).le hs
  have c : (2 : ℝ) ^ (1023 : ℤ) = 2 * 2 ^ (1022 : ℤ) := by
    rw [show (1023 : ℤ) = 1 + 1022 by norm_num, zpow_add₀ (by norm_num), zpow_one]
  have key : |pTs nf (val T * val s) - val T * val s| ≤ val T * xE nf := by
    cases nf
    · rw [pTs, xE, ite_eq_right (by decide), ite_eq_right (by decide), sub_self, abs_zero, mul_zero]
    · have hη : η ≤ val T / 2 ^ 72 := by
        have h1 : η = 2 ^ (-1003 : ℤ) / 2 ^ 72 := by unfold η; norm_num
        rw [h1]; exact div_le_div_of_nonneg_right (lo rfl) (by positivity)
      have e := roundAt_err (val T * val s)
      rw [u_val] at e
      rw [pTs, xE, ite_eq_left rfl, ite_eq_left rfl]
      linarith only [e, m, hη, t0]
  have x1 : xE nf ≤ 1 / 2 ^ 62 := by unfold xE; split_ifs; exacts [le_rfl, by positivity]
  have x2 := mul_le_mul_of_nonneg_left x1 t0.le
  have a := abs_add_le (pTs nf (val T * val s)) (val T)
  have b := abs_le_of_sub key
  rw [abs_of_pos t0] at a
  have f : |pTs nf (val T * val s) + val T| ≤ 2 ^ (1023 : ℤ) := by
    rw [c]; linarith only [a, b, m, x2, t0, t1]
  refine ⟨?_, ?_, key⟩
  · cases nf
    · exact fma_fin fT fs fT f
    · have fp := mul_fin fT fs (m.trans (by rw [c]; linarith only [t0, t1]))
      refine add_fin fp fT ?_
      rw [mul_val fp]; exact f
  · cases nf
    · exact fma_val (fma_fin fT fs fT f)
    · have fp := mul_fin fT fs (m.trans (by rw [c]; linarith only [t0, t1]))
      have fa : Fin64 (T * s + T) := add_fin fp fT (by rw [mul_val fp]; exact f)
      change val (T * s + T) = _
      rw [add_val fa, mul_val fp]; rfl

private theorem test (nf : Bool) {T q e : Binary64} {V κ : ℝ} (fT : Fin64 T) (fq : Fin64 q) (fe : Fin64 e)
    (t0 : 0 < val T) (t1 : val T ≤ 2 ^ (1022 : ℤ)) (lo : nf = true → (2 : ℝ) ^ (-1003 : ℤ) ≤ val T)
    (q1 : |val q| ≤ 15 / 10000) (e1 : 0 ≤ val e)
    (e2 : val e ≤ 1 / 2 ^ 55) (hκ : κ + 1 / 2 ^ 63 + xE nf ≤ val e)
    (hV : |V - val T * (1 + val q)| ≤ val T * κ) (heq : ma nf T (q - e) T = ma nf T (q + e) T) :
    (Fin64 (ma nf T q T) ∧ val (ma nf T q T) = Model.roundAt fmt V) ∧
      Fin64 (ma nf T (q + e) T) ∧ val (ma nf T (q + e) T) = Model.roundAt fmt V := by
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
  obtain ⟨f0, v0, -⟩ := ma_tq nf fT fq t0 t1 (q1.trans (by norm_num)) lo
  obtain ⟨f1, v1, d1⟩ := ma_tq nf fT fm t0 t1 (abs_le.2 ⟨by linarith only [rm.1, a1, e2], by linarith only [m1, a2]⟩) lo
  obtain ⟨f2, v2, d2⟩ := ma_tq nf fT fp t0 t1 (abs_le.2 ⟨by linarith only [m2, a1], by linarith only [rp.2, a2, e2]⟩) lo
  have w1 := pTs_mono nf (mul_le_mul_of_nonneg_left m1 t0.le)
  have w2 := pTs_mono nf (mul_le_mul_of_nonneg_left m2 t0.le)
  have w3 := mul_le_mul_of_nonneg_left (by linarith only [rm.2, hκ] : val (q - e) ≤ val q - κ - xE nf) t0.le
  have w4 := mul_le_mul_of_nonneg_left (by linarith only [rp.1, hκ] : val q + κ + xE nf ≤ val (q + e)) t0.le
  have d1 := (abs_le.1 d1).2
  have d2 := (abs_le.1 d2).1
  obtain ⟨h1, h2⟩ := abs_le.1 hV
  have x1 := Model.roundAt_mono fmt (by linarith only [w3, h1, d1] : pTs nf (val T * val (q - e)) + val T ≤ V)
  have x2 := Model.roundAt_mono fmt (by linarith only [w4, h2, d2] : V ≤ pTs nf (val T * val (q + e)) + val T)
  have x3 := Model.roundAt_mono fmt (add_le_add_left w1 (val T))
  have x4 := Model.roundAt_mono fmt (add_le_add_left w2 (val T))
  rw [← v1, heq, v2] at x1 x3
  exact ⟨⟨f0, by rw [v0]; exact (le_antisymm x4 x3).trans (le_antisymm x1 x2)⟩, f2, by
    rw [v2]; exact le_antisymm x1 x2⟩

/-- **The end of the correctly rounded programs**: where the flag is `0`, the value is `RN(2^X)`. -/
theorem fsEnd_spec (nf : Bool) {T q tl : Binary64} {X : ℝ} (ft : Fin64 tl) (ht : |val tl| < 1 / 64)
    (K : Ker X (kE nf |val tl| + 1 / 2 ^ 88) T q) (lo : nf = true → (2 : ℝ) ^ (-1003 : ℤ) ≤ val T)
    (h : (fsEnd nf T q (fse nf tl)).2 = 0#64) :
    Fin64 (fsEnd nf T q (fse nf tl)).1 ∧
      val (fsEnd nf T q (fse nf tl)).1 = Model.roundAt fmt ((2 : ℝ) ^ X) := by
  unfold fsEnd at h ⊢
  simp only at h ⊢
  have h1 := congrArg BitVec.toNat (ite_zero h)
  obtain ⟨fe, e2, e3⟩ := fse_spec nf ft ht
  have k0 : 0 ≤ kE nf |val tl| := by unfold kE; split_ifs <;> positivity
  have x0 : 0 ≤ xE nf := by unfold xE; split_ifs <;> positivity
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _),
    Nat.mod_eq_of_lt (toNatBits_lt64 _)] at h1
  have hw : ma nf T (q - fse nf tl) T = ma nf T (q + fse nf tl) T := by
    rw [← ExecFloat.Binary.ofNatBits_toNatBits (ma nf T (q - fse nf tl) T), h1,
      ExecFloat.Binary.ofNatBits_toNatBits]
  have t := test nf K.fT K.fq fe K.t0 K.t1 lo K.q1 (le_trans (by positivity) e2) e3 e2 K.hV hw
  cases nf
  · exact t.1
  · exact t.2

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
  by_cases hr : fsRange (y * fsSh r s0) (fsTl false y (fsSh r s0) (fsLo false r s0 ll)) = true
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
  have K := fk_spec false hE hE' H fy y1 y2 hX fP (a1.trans (by norm_num)) a2
  have xb := fk_X false H fy y1 y2 hX (a1.trans (by norm_num)) a2
  unfold fsE at h ⊢
  obtain ⟨r1, r2⟩ := fsEnd_spec false ft a2 K (fun h => absurd h (by decide)) h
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
