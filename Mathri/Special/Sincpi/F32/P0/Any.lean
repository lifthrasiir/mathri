/-
`mathri_sincpif_p0_any` (`anyFn`): `sincpif` within an ulp in every rounding mode, without FMA and
with no axiom, which `mathri_sincpif_p0` runs outside round-to-nearest: `1` below `|x| < 2^-16`, then
`sin(pi a)/RN(pi a)` with `a = |x|`, the sine in binary64 from the reduction and the FMA-free kernel
of `mathri_sinpif_p0` (`Mathri.Pi.pfValGM`), rounded to nearest on its words.
-/
module

public import Mathri.Special.Sincpi.Promise
public import Mathri.Special.Sincpi.F32.P0.Gen
public import Mathri.Pi.F32.P0.Fn
public import Mathri.Pi.F32.Inst
public import Mathri.Registry.Base
public import Mathri.Sin.F32.CR.Gen
public import Mathri.Special.F32.AnyRnd
import Mathri.Pi.F32.AnyMode.Red
import Mathri.Pi.F32.P0.KerSpec
import Mathri.Special.Sinc.Real
import Mathri.Special.Real.RelErr
import Mathri.F64.ModeDiv
import Mathri.Sin.F32.CR.Tiny
import Mathri.F32.Class
import Mathri.F64.Class
import Mathri.F64.Bits
import Mathri.F32.Decode

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Sincpi.F32.P0.Any

open Mathri.IR Mathri.Sin Mathri.Pi Mathri.F64 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.F32 (rndW_faithful)

/-- The reduction of `pfFnG`, then the sine in binary64 over `pi a`, and `g` of that quotient: context
`[ax, ux, x]`. -/
def quotWith {t : Ty} (W : CRWords)
    (g : Exp [.u32, .f64, .f64, .f64, .f64, .f64, .u32, .u32, .f32] .f64 →
      Exp [.u32, .f64, .f64, .f64, .f64, .f64, .u32, .u32, .f32] t) : Exp [.u32, .u32, .f32] t :=
  .note (.rem "Reduction of a = |x|: t = 128*a - K, K an integer, as in sinpif.") <|
  .let_ "y" (.mul64 (.ext (.abs (v# 2))) (.f64 w128))
  (.let_ "kf" (.add64 (v# 0) (.f64 wC))
  (.let_ "d" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wC)))
  (.let_ "kfp" (pfKfIR (v# 1) (v# 0))
  (.let_ "t" (.sub64 (v# 3) (.sub64 (v# 0) (.f64 wC)))
  (.let_ "i" (.trunc (.bits64 (v# 1)))
    (.note (.rem "sinc(pi x) = sin(pi a)/(pi a), all in binary64.") <|
    g (.div64 (pfValIRG KerImpl.plain W .sin)
      (.mul64 (.ext (.abs (v# 8))) (.f64 0x400921fb54442d18)))))))))

/-- The quotient rounded to nearest on its words. -/
def mainIR (W : CRWords) : Exp [.u32, .u32, .f32] .f32 := quotWith W F32.rndWIR

/-- The program, `[x]`. -/
def anyIR : Exp [.f32] .f32 :=
  .let_ "ux" (.bits (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
    (.ite (.ult (v# 0) (.word 0x4b800000#32))
      (.note (.rem "|x| < 2^-16 gives 1.") <|
      .ite (.ult (v# 0) (.word 0x37800000#32)) (.f32 0x3f800000) (mainIR Mathri.Sin.F32.CR.Gen.W))
      (.note (.rem "\nFrom 2^24 on x is an integer: 0, at infinity too; a NaN stays one.") <|
      .ite (.ult (v# 0) (.word 0x7f800001#32)) (.ofBits (.word 0#32))
        (.ofBits (.word 0x7fc00000#32)))))

def anyFn : Fn1 := ⟨"mathri_sincpif_p0_any", anyIR⟩

/-- The sine of the program. -/
noncomputable def sinV (m : Mode) (a : Binary32) : Binary64 :=
  pfValGM m (KerImpl.plain.F m) Mathri.Sin.F32.CR.Gen.W .sin (pfRedM m a).1 (pfIdx (pfRedM m a).2)

/-- The main path at `a = |x|`. -/
noncomputable def mainF (m : Mode) (a : Binary32) : Binary32 :=
  F32.rndWF (ExecFloat.Binary.div (sinV m a)
    (mul64M m (extM m a) (ExecFloat.Binary.ofNatBits 0x400921fb54442d18)) m)

/-- The program in the mode `m`. -/
noncomputable def anyF (m : Mode) (x : Binary32) : Binary32 :=
  if (F32.wordOf x &&& 0x7fffffff#32).toNat < (0x4b800000#32).toNat then
    if (F32.wordOf x &&& 0x7fffffff#32).toNat < (0x37800000#32).toNat then
      ExecFloat.Binary.ofNatBits 0x3f800000
    else mainF m (ExecFloat.Binary.abs x)
  else if (F32.wordOf x &&& 0x7fffffff#32).toNat < (0x7f800001#32).toNat then
    ExecFloat.Binary.ofNatBits (0#32).toNat
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-- The quotient of the program, in the mode `m`, at `a = |x|`. -/
noncomputable def quotM (m : Mode) (a : Binary32) : Binary64 :=
  ExecFloat.Binary.div (sinV m a) (mul64M m (extM m a) (ExecFloat.Binary.ofNatBits 0x400921fb54442d18)) m

theorem quotWith_evalM (m : Mode) (ax ux : BitVec 32) (x : Binary32) :
    (quotWith Mathri.Sin.F32.CR.Gen.W id).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons ax (.cons ux (.cons x .nil))) = quotM m (ExecFloat.Binary.abs x) := by
  simp only [quotWith, id, pfKfIR, pfValIRG, pfCleanIR, Exp.evalM, Env.get, KerImpl.evalM,
    F32.rnTestIR_evalM, decide_eq_true_eq]
  unfold quotM sinV pfValGM pfClean pfRedM
  by_cases hm : m = .nearest
  · subst hm; rfl
  · simp only [hm, decide_false, Bool.not_false, ite_true, ite_false]; rfl

private theorem mainIR_evalM (m : Mode) (ax ux : BitVec 32) (x : Binary32) :
    (mainIR Mathri.Sin.F32.CR.Gen.W).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons ax (.cons ux (.cons x .nil))) = mainF m (ExecFloat.Binary.abs x) := by
  simp only [mainIR, quotWith, pfKfIR, pfValIRG, pfCleanIR, Exp.evalM, Env.get,
    KerImpl.evalM, F32.rndWIR_evalM, F32.rnTestIR_evalM, decide_eq_true_eq]
  unfold mainF sinV pfValGM pfClean pfRedM
  by_cases hm : m = .nearest
  · subst hm; rfl
  · simp only [hm, decide_false, Bool.not_false, ite_true, ite_false]; rfl

theorem anyFn_runM (m : Mode) (x : Binary32) : anyFn.runM m x = anyF m x := by
  unfold anyFn Fn1.runM anyIR anyF F32.wordOf
  simp only [Exp.evalM, Env.get, mainIR_evalM, decide_eq_true_eq]

/-! ## The promise -/

set_option maxRecDepth 100000 in
private theorem zero_mode (m : Mode) :
    ([0, 2 ^ 63].all fun z => [0#32, 128#32].all fun i =>
      ExecFloat.Binary.toNatBits (pfValGM m (KerImpl.plain.F m) Mathri.Sin.F32.CR.Gen.W .sin
        (ExecFloat.Binary.ofNatBits z) i) == 0) = true := by
  cases m <;> float_decide [pfValGM, pfClean, kerAt, KerImpl.plain, crKFM, Mathri.Sin.F32.CR.Gen.W]

/-- The sine of the program within `2^-39` of `sin(pi a)`, and `+0` at the integers. -/
theorem sinV_spec (m : Mode) {a : Binary32} (ha : F32.Fin32 a) (h0 : 0 ≤ F32.val a)
    (h24 : F32.val a < 2 ^ 24) :
    Fin64 (sinV m a) ∧ |val (sinV m a) - Real.sin (Real.pi * F32.val a)| ≤
      1 / 2 ^ 39 * |Real.sin (Real.pi * F32.val a)| + 1 / 2 ^ 189 ∧
      ∀ n : ℤ, F32.val a = n → val (sinV m a) = 0 := by
  obtain ⟨K, -, hidx, hft, htv, hT⟩ := pfRedM_spec m ha h0 h24
  obtain ⟨f, e⟩ := pfKerGM_spec (pfKerOK_plain m) Mathri.Pi.F32.Inst.inst hidx hft htv hT
  have c : Fin64 (sinV m a) ∧ val (sinV m a) = val (kerAt (KerImpl.plain.F m) Mathri.Sin.F32.CR.Gen.W
      (pfRedM m a).1 (pfIdx (pfRedM m a).2)) := by
    simp only [sinV, pfValGM, pfClean]
    split_ifs with h
    · obtain ⟨fz, ez⟩ := zero_of_magword (show ExecFloat.Binary.toNatBits
        (ExecFloat.Binary.ofNatBits 0 : Binary64) % 2 ^ 63 = 0 by decide)
      obtain ⟨-, ek⟩ := zero_of_magword (x := kerAt (KerImpl.plain.F m) Mathri.Sin.F32.CR.Gen.W
        (pfRedM m a).1 (pfIdx (pfRedM m a).2)) (by
          have := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _),
            show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl] at this
          rw [this, Nat.mod_self])
      exact ⟨fz, by rw [ez, ek]⟩
    · exact ⟨f, rfl⟩
  refine ⟨c.1, by rw [c.2]; exact e, fun n hn => ?_⟩
  -- the reduction is exact at an integer
  have hK : K = 128 * n := by
    have h : |((128 * n - K : ℤ) : ℝ)| ≤ 1 / 2 := by push_cast; rw [← hn]; exact hT
    have h1 : |(128 * n - K : ℤ)| < 1 := by
      have : |((128 * n - K : ℤ) : ℝ)| < 1 := h.trans_lt (by norm_num)
      exact_mod_cast this
    have := Int.abs_lt_one_iff.1 h1
    omega
  have ht0 : val (pfRedM m a).1 = 0 := by rw [htv, hn, hK]; push_cast; ring
  have hsn : ∀ (t : Binary64) (i j : BitVec 32), i.toNat % 256 = j.toNat % 256 →
      pfValGM m (KerImpl.plain.F m) Mathri.Sin.F32.CR.Gen.W .sin t i =
      pfValGM m (KerImpl.plain.F m) Mathri.Sin.F32.CR.Gen.W .sin t j := by
    intro t i j h
    simp only [pfValGM, kerAt, Mathri.Pi.F32.Inst.sn, Mathri.Pi.F32.Inst.cs, h]
  have hj : (pfIdx (pfRedM m a).2).toNat % 256 = (0#32).toNat % 256 ∨
      (pfIdx (pfRedM m a).2).toNat % 256 = (128#32).toNat % 256 := by
    rw [hidx, hK, show (0#32).toNat = 0 from rfl, show (128#32).toNat = 128 from rfl]; omega
  have key : ∀ z ∈ [0, 2 ^ 63], ∀ i ∈ [0#32, 128#32], val (pfValGM m (KerImpl.plain.F m)
      Mathri.Sin.F32.CR.Gen.W .sin (ExecFloat.Binary.ofNatBits z) i) = 0 := by
    intro z hz i hi
    have h := beq_iff_eq.1 (List.all_eq_true.1 (List.all_eq_true.1 (zero_mode m) z hz) i hi)
    exact (zero_of_magword (by rw [h]; norm_num)).2
  unfold sinV
  rcases eq_zero_word hft ht0 with et | et <;> rcases hj with ei | ei <;>
    rw [et, hsn _ _ _ ei] <;> exact key _ (by simp) _ (by simp)

/-- The denominator `pi a` in binary64. -/
theorem den_spec (m : Mode) {a : Binary32} (ha : F32.Fin32 a) (hlo : 1 / 2 ^ 16 ≤ F32.val a)
    (h24 : F32.val a < 2 ^ 24) :
    Fin64 (mul64M m (extM m a) (ExecFloat.Binary.ofNatBits 0x400921fb54442d18)) ∧
      |val (mul64M m (extM m a) (ExecFloat.Binary.ofNatBits 0x400921fb54442d18)) -
        Real.pi * F32.val a| ≤ 1 / 2 ^ 48 * |Real.pi * F32.val a| := by
  have h0 : 0 ≤ F32.val a := le_trans (by positivity) hlo
  obtain ⟨fX, eX⟩ := extM_spec m ha
  obtain ⟨fp, ep⟩ := of_decodes (w := 0x400921fb54442d18) (q := 884279719003555 / 281474976710656)
    (by decide +kernel)
  push_cast at ep
  set v := F32.val a with hv
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  have hpi := Real.pi_pos
  have hp3 := Real.pi_gt_three
  set P := val (ExecFloat.Binary.ofNatBits 0x400921fb54442d18 : Binary64)
  have hP : |P - Real.pi| ≤ 1 / 2 ^ 50 := by
    rw [ep, abs_le]; constructor <;> norm_num at p1 p2 ⊢ <;> linarith only [p1, p2]
  have hP4 : |P| ≤ 4 := by rw [ep]; norm_num [abs_le]
  have hvP : |v * P| ≤ 2 ^ 26 := by
    rw [abs_mul, abs_of_nonneg h0]
    exact (mul_le_mul h24.le hP4 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨fD, hD⟩ := mulM_err m fX fp (by
    rw [eX]
    exact (hvP.trans (by norm_num : (2 : ℝ) ^ 26 ≤ 2 ^ (26 : ℤ))).trans
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  rw [eX] at hD
  set D := mul64M m (extM m a) (ExecFloat.Binary.ofNatBits 0x400921fb54442d18)
  have hπv : 1 / 2 ^ 16 ≤ Real.pi * v := by
    have := mul_le_mul (le_trans (by norm_num : (1 : ℝ) ≤ 3) hp3.le) hlo (by positivity) hpi.le
    linarith only [this]
  have habs : |Real.pi * v| = Real.pi * v := abs_of_nonneg (le_trans (by positivity) hπv)
  refine ⟨fD, ?_⟩
  have h1 : |v * P - Real.pi * v| ≤ v * (1 / 2 ^ 50) := by
    rw [show v * P - Real.pi * v = v * (P - Real.pi) by ring, abs_mul, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left hP h0
  have h2 : |v * P| ≤ v * 4 := by
    rw [abs_mul, abs_of_nonneg h0]; exact mul_le_mul_of_nonneg_left hP4 h0
  have h3 : 3 * v ≤ Real.pi * v := mul_le_mul_of_nonneg_right hp3.le h0
  have h4 : 2 * η ≤ 1 / 2 ^ 500 := by
    unfold η
    have : (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ (-501 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [show (1 : ℝ) / 2 ^ 500 = 2 * 2 ^ (-501 : ℤ) by norm_num]
    linarith only [this]
  have h5 : (1 : ℝ) / 2 ^ 500 ≤ 1 / 2 ^ 60 * v := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hlo (by positivity))
    norm_num
  have h6 := abs_sub_le (val D) (v * P) (Real.pi * v)
  have u2 : 2 * u = 1 / 2 ^ 52 := by unfold u; norm_num
  rw [u2] at hD
  rw [habs]
  linarith only [h1, h2, h3, h4, h5, h6, hD, h0]

/-- Off the integers the sine is at least `2^-39`. -/
theorem sin_dist {a : Binary32} (ha : F32.Fin32 a) (hlo : 1 / 2 ^ 16 ≤ F32.val a)
    (hint : ¬ ∃ n : ℤ, F32.val a = n) : 1 / 2 ^ 39 ≤ |Real.sin (Real.pi * F32.val a)| := by
  have h0 : 0 ≤ F32.val a := le_trans (by positivity) hlo
  set v := F32.val a with hv
  have hpi := Real.pi_pos
  have habs : |Real.pi * v| = Real.pi * v := abs_of_nonneg (mul_nonneg hpi.le h0)
  have h := abs_sin_ge_of_dist (x := Real.pi * v) (δ := Real.pi * (1 / 2 ^ 39))
    (by
      rw [habs]
      exact mul_le_mul_of_nonneg_left (le_trans (by norm_num) hlo) hpi.le) (by
      intro k _
      obtain ⟨n, hn⟩ := F32.exists_int_of_le (F32.onGrid_val ha) (-16) (by
        rw [← hv, abs_of_nonneg h0]; exact le_trans (by norm_num) hlo)
      have e : v - k = ((n - k * 2 ^ 39 : ℤ) : ℝ) * (1 / 2 ^ 39) := by
        rw [hv, hn]; push_cast; norm_num; ring
      have hne : (n - k * 2 ^ 39 : ℤ) ≠ 0 := by
        intro h
        rw [h, Int.cast_zero, zero_mul, sub_eq_zero] at e
        exact hint ⟨k, e⟩
      rw [show Real.pi * v - k * Real.pi = Real.pi * (v - k) by ring, abs_mul, abs_of_pos hpi]
      refine mul_le_mul_of_nonneg_left ?_ hpi.le
      rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 39)]
      have h1 : (1 : ℝ) ≤ |((n - k * 2 ^ 39 : ℤ) : ℝ)| := by
        exact_mod_cast Int.one_le_abs hne
      exact le_mul_of_one_le_left (by positivity) h1)
  have : (1 : ℝ) / 2 ^ 39 ≤ 2 / Real.pi * (Real.pi * (1 / 2 ^ 39)) := by
    rw [show 2 / Real.pi * (Real.pi * (1 / 2 ^ 39)) = 1 / 2 ^ 38 by field_simp]
    norm_num
  linarith only [h, this]

/-- **The main path**, `2^-16 ≤ a < 2^24`. -/
private theorem main_core (m : Mode) {a : Binary32} (ha : F32.Fin32 a) (hlo : 1 / 2 ^ 16 ≤ F32.val a)
    (h24 : F32.val a < 2 ^ 24) :
    (F32.Fin32 (mainF m a) ∧ |F32.val (mainF m a) - sincpiR (F32.val a)| ≤
        F32.ulp (sincpiR (F32.val a))) ∧ ∀ n : ℤ, F32.val a = n → F32.val (mainF m a) = 0 := by
  have h0 : 0 ≤ F32.val a := le_trans (by positivity) hlo
  obtain ⟨fS, hS, hz⟩ := sinV_spec m ha h0 h24
  obtain ⟨fX, eX⟩ := extM_spec m ha
  obtain ⟨fp, ep⟩ := of_decodes (w := 0x400921fb54442d18) (q := 884279719003555 / 281474976710656)
    (by decide +kernel)
  push_cast at ep
  obtain ⟨fD, hDd⟩ := den_spec m ha hlo h24
  set v := F32.val a with hv
  have p2 := Real.pi_lt_d20
  have hpi := Real.pi_pos
  have hp3 := Real.pi_gt_three
  set D := mul64M m (extM m a) (ExecFloat.Binary.ofNatBits 0x400921fb54442d18)
  have big : ∀ z : ℝ, |z| ≤ 2 ^ 100 → |z| ≤ 2 ^ (1023 : ℤ) := fun z h =>
    h.trans (le_trans (by norm_num : (2 : ℝ) ^ 100 ≤ 2 ^ (100 : ℤ))
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have hπv : 1 / 2 ^ 16 ≤ Real.pi * v := by
    have := mul_le_mul (le_trans (by norm_num : (1 : ℝ) ≤ 3) hp3.le) hlo (by positivity) hpi.le
    linarith only [this]
  have habs : |Real.pi * v| = Real.pi * v := abs_of_nonneg (le_trans (by positivity) hπv)
  have hsin : |val (sinV m a) - Real.sin (Real.pi * v)| ≤
      1 / 2 ^ 48 * 2 ^ 9 * |Real.sin (Real.pi * v)| + 1 / 2 ^ 189 := by
    rw [show (1 : ℝ) / 2 ^ 48 * 2 ^ 9 = 1 / 2 ^ 39 by norm_num]; exact hS
  obtain ⟨hD0, hq⟩ := Mathri.Real.quot_err (α := 1 / 2 ^ 39) (β := 1 / 2 ^ 189) (δ := 1 / 2 ^ 16)
    (by positivity) (by norm_num) (by positivity) (by positivity) (by rw [habs]; exact hπv) hS
    (hDd.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)))
  have hdef : sincpiR v = Real.sin (Real.pi * v) / (Real.pi * v) :=
    Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero (by
      intro h; rw [h] at hlo; norm_num at hlo))
  have hv1 : |sincpiR v| ≤ 1 := Real.abs_sinc_le_one _
  rw [← hdef] at hq
  set F := sincpiR v with hF
  set q := val (sinV m a) / val D with hqd
  have e1 : 2 * (1 / 2 ^ 189 : ℝ) / (1 / 2 ^ 16) = 1 / 2 ^ 172 := by norm_num
  rw [e1] at hq
  have hq2 : |q| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub q F
    have h1 : 3 * (1 / 2 ^ 39) * |F| ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left hv1 (by positivity : (0 : ℝ) ≤ 3 * (1 / 2 ^ 39))
      linarith only [this]
    have h2 : (1 : ℝ) / 2 ^ 172 ≤ 1 / 2 := by norm_num
    linarith only [this, hq, h1, h2, hv1]
  obtain ⟨fq, hfq⟩ := divM_err m fS fD hD0 (big _ (hq2.trans (by norm_num)))
  set Q := ExecFloat.Binary.div (sinV m a) D m
  refine ⟨?_, fun n hn => ?_⟩
  · show F32.Fin32 (F32.rndWF Q) ∧ |F32.val (F32.rndWF Q) - F| ≤ F32.ulp F
    by_cases hint : ∃ n : ℤ, v = n
    · obtain ⟨n, hn⟩ := hint
      have hF0 : F = 0 := by
        rw [hdef, hn, mul_comm, Real.sin_int_mul_pi, zero_div]
      have hq0 : q = 0 := by rw [hqd, hz n hn, zero_div]
      have hQ : val Q = 0 := by
        have h2 := hfq
        rw [← hqd, hq0, sub_zero, abs_zero, mul_zero, zero_add] at h2
        have := (divM_spec m fS fD hD0 (big _ (hq2.trans (by norm_num)))).2
        rw [← hqd, hq0] at this
        rw [this]; exact roundAtM_of_onGrid m onGrid_zero
      refine rndW_faithful fq (by rw [hF0, abs_zero]; positivity) ?_
      rw [hQ, hF0, sub_zero, abs_zero, mul_zero]
    · have hdist : 1 / 2 ^ 39 ≤ |Real.sin (Real.pi * v)| := sin_dist ha hlo hint
      have hFlo : 1 / 2 ^ 66 ≤ |F| := by
        have hb : Real.pi * v ≤ 2 ^ 26 := by
          have := mul_le_mul (show Real.pi ≤ 4 by linarith only [p2]) h24.le h0 (by norm_num)
          exact this.trans (by norm_num)
        rw [hdef, abs_div, habs, le_div_iff₀ (lt_of_lt_of_le (by positivity) hπv)]
        refine le_trans (mul_le_mul_of_nonneg_left hb (by positivity)) (le_trans ?_ hdist)
        norm_num
      refine rndW_faithful fq (hv1.trans (by norm_num)) ?_
      have u2 : 2 * u = 1 / 2 ^ 52 := by unfold u; norm_num
      rw [u2, ← hqd] at hfq
      have h3 := abs_sub_le (val Q) q F
      have h4 : 2 * η ≤ 1 / 2 ^ 200 := by
        unfold η
        have : (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ (-201 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        rw [show (1 : ℝ) / 2 ^ 200 = 2 * 2 ^ (-201 : ℤ) by norm_num]
        linarith only [this]
      have h5 : |q| ≤ 2 * |F| := by
        have := abs_sub_abs_le_abs_sub q F
        have h1 : 3 * (1 / 2 ^ 39) * |F| ≤ 1 / 2 * |F| :=
          mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
        have h2 : (1 : ℝ) / 2 ^ 172 ≤ 1 / 2 * |F| := by
          refine le_trans ?_ (mul_le_mul_of_nonneg_left hFlo (by norm_num))
          norm_num
        linarith only [this, hq, h1, h2]
      have h6 : (1 : ℝ) / 2 ^ 172 + 1 / 2 ^ 200 ≤ 1 / 2 ^ 30 * |F| := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left hFlo (by positivity))
        norm_num
      have h7 := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
      have h0F := abs_nonneg F
      linarith only [h3, h4, h6, h7, hfq, hq, h0F]
  · have hq0 : q = 0 := by rw [hqd, hz n hn, zero_div]
    have hQ : val Q = 0 := by
      have := (divM_spec m fS fD hD0 (big _ (hq2.trans (by norm_num)))).2
      rw [← hqd, hq0] at this
      rw [this]; exact roundAtM_of_onGrid m onGrid_zero
    obtain ⟨-, w⟩ := F32.rndWF_spec fq (by rw [hQ, abs_zero, F32.posMax_eq]; positivity)
    show F32.val (F32.rndWF Q) = 0
    rw [hQ, F32.roundAt_of_onGrid F32.onGrid_zero, sub_zero, sub_zero, abs_zero] at w
    exact abs_nonpos_iff.1 w

/-! ## The registrations -/

theorem anyFn_spec (m : Mode) : SincpiSpec32 (anyFn.runM m) 0 := by
  rw [show anyFn.runM m = anyF m from funext (anyFn_runM m)]
  have word : ∀ (x : Binary32), F32.Fin32 x → ∀ t : ℕ, 2 ^ 23 ≤ t →
      ((F32.wordOf x &&& 0x7fffffff#32).toNat < t → |F32.val x| < F32.wordAbs32 t) ∧
      (¬ (F32.wordOf x &&& 0x7fffffff#32).toNat < t → F32.wordAbs32 t ≤ |F32.val x|) := by
    intro x hx t ht
    rw [F32.ax_toNat]
    obtain ⟨h1, h2, h3⟩ := F32.word_cmp32 hx (c := t) ht
    refine ⟨h1, fun h => ?_⟩
    rcases lt_or_eq_of_le (not_lt.1 h) with h' | h'
    · exact (h3 h').le
    · exact (h2 h'.symm).ge
  have e1 : F32.wordAbs32 (0x37800000#32).toNat = 1 / 2 ^ 16 := thr
  have e2 : F32.wordAbs32 (0x4b800000#32).toNat = 2 ^ 24 := by
    rw [show (0x4b800000#32).toNat = 0x4b800000 from rfl, F32.wordAbs32]; norm_num
  have small : ∀ x : Binary32, F32.Fin32 x → |F32.val x| < 1 / 2 ^ 16 →
      anyF m x = ExecFloat.Binary.ofNatBits 0x3f800000 := by
    intro x hx h
    obtain ⟨-, a2⟩ := word x hx (0x37800000#32).toNat (by decide)
    obtain ⟨-, b2⟩ := word x hx (0x4b800000#32).toNat (by decide)
    rw [e1] at a2; rw [e2] at b2
    unfold anyF
    rw [ite_eq_left, ite_eq_left]
    · by_contra hc; exact absurd (a2 hc) (not_le.2 h)
    · by_contra hc
      exact absurd (b2 hc) (not_le.2 (h.trans (by norm_num)))
  have big : ∀ x : Binary32, F32.Fin32 x → 1 / 2 ^ 16 ≤ |F32.val x| → |F32.val x| < 2 ^ 24 →
      anyF m x = mainF m (ExecFloat.Binary.abs x) := by
    intro x hx h h'
    obtain ⟨a1, -⟩ := word x hx (0x37800000#32).toNat (by decide)
    obtain ⟨-, b2⟩ := word x hx (0x4b800000#32).toNat (by decide)
    rw [e1] at a1; rw [e2] at b2
    unfold anyF
    rw [ite_eq_left, ite_eq_right]
    · exact fun hc => absurd (a1 hc) (not_lt.2 h)
    · by_contra hc
      exact absurd (b2 hc) (not_le.2 h')
  have abs : ∀ x : Binary32, F32.Fin32 x → F32.Fin32 (ExecFloat.Binary.abs x) ∧
      F32.val (ExecFloat.Binary.abs x) = |F32.val x| ∧
      sincpiR (F32.val (ExecFloat.Binary.abs x)) = sincpiR (F32.val x) := by
    intro x hx
    refine ⟨F32.abs_fin hx, F32.val_abs hx, ?_⟩
    rw [F32.val_abs hx]
    rcases abs_choice (F32.val x) with e | e <;> rw [e]
    simp only [sincpiR, mul_neg, Real.sinc_neg]
  have large : ∀ x : Binary32, F32.Fin32 x → 2 ^ 24 ≤ |F32.val x| →
      F32.Fin32 (anyF m x) ∧ F32.val (anyF m x) = 0 := by
    intro x hx h
    obtain ⟨b1, -⟩ := word x hx (0x4b800000#32).toNat (by decide)
    rw [e2] at b1
    have h2 : (F32.wordOf x &&& 0x7fffffff#32).toNat < (0x7f800001#32).toNat := by
      have := F32.ax_toNat x
      have hf := (F32.fin_iff_word x).1 hx
      rw [this, show (0x7f800001#32).toNat = 255 * 2 ^ 23 + 1 from rfl]
      omega
    unfold anyF
    rw [ite_eq_right (fun hc => absurd (b1 hc) (not_lt.2 h)), ite_eq_left h2]
    obtain ⟨f, e⟩ := F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
    exact ⟨f, by rw [show (0#32).toNat = 0 from rfl, e, Rat.cast_zero]⟩
  refine ⟨fun x hx => ?_, fun x hx h0 => ?_, ?_, ?_, fun x hx n hn hv => ?_, fun x hx => ?_⟩
  · rw [zpow_zero, one_mul]
    rcases lt_or_ge |F32.val x| (1 / 2 ^ 16) with h | h
    · rw [small x hx h]
      have h5 : |Real.pi * F32.val x| ≤ 13 / 4 * (1 / 2 ^ 16) := by
        rw [abs_mul, abs_of_pos Real.pi_pos]
        have := Real.pi_lt_d2
        exact mul_le_mul (by linarith only [this]) h.le (abs_nonneg _) (by norm_num)
      have := one_p0 (v := sincpiR (F32.val x)) ((Sinc.sinc_small (h5.trans (by norm_num))).trans (by
        rw [← sq_abs]
        have := mul_self_le_mul_self (abs_nonneg _) h5
        norm_num at this ⊢
        linarith only [this]))
      rw [zpow_zero, one_mul] at this
      exact this
    · rcases lt_or_ge |F32.val x| (2 ^ 24) with h' | h'
      · rw [big x hx h h']
        obtain ⟨fa, va, sa⟩ := abs x hx
        rw [← sa]
        exact (main_core m fa (va ▸ h) (va ▸ h')).1
      · obtain ⟨f, e⟩ := large x hx h'
        refine ⟨f, ?_⟩
        have : sincpiR (F32.val x) = 0 := by
          obtain ⟨k, hk⟩ := F32.exists_int_of_le (F32.onGrid_val hx) 24 (by exact_mod_cast h')
          have hk' : F32.val x = ((k * 2 : ℤ) : ℝ) := by rw [hk]; push_cast; norm_num
          have h0 : F32.val x ≠ 0 := by
            intro c; rw [c, abs_zero] at h'; norm_num at h'
          rw [sincpiR, Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero h0), hk', mul_comm,
            Real.sin_int_mul_pi, zero_div]
        rw [e, this, sub_zero, abs_zero]
        obtain ⟨c, -, hu, -, -⟩ := F32.ulp_spec 0
        rw [hu]; positivity
  · exact small x hx (by rw [h0, abs_zero]; positivity)
  · have h : F32.wordOf F32.inf32 &&& 0x7fffffff#32 = 0x7f800000#32 := by decide
    unfold anyF
    rw [h, ite_eq_right (by decide), ite_eq_left (by decide)]
    decide
  · have h : F32.wordOf F32.ninf32 &&& 0x7fffffff#32 = 0x7f800000#32 := by decide
    unfold anyF
    rw [h, ite_eq_right (by decide), ite_eq_left (by decide)]
    decide
  · have h1 : (1 : ℝ) ≤ |F32.val x| := by
      rw [hv]; exact_mod_cast Int.one_le_abs hn
    rcases lt_or_ge |F32.val x| (2 ^ 24) with h' | h'
    · rw [big x hx (le_trans (by norm_num) h1) h']
      obtain ⟨fa, va, -⟩ := abs x hx
      refine (main_core m fa (va ▸ le_trans (by norm_num) h1) (va ▸ h')).2 |n| ?_
      rw [va, hv, Int.cast_abs]
    · exact (large x hx h').2
  · have h := F32.nan_ax hx
    rw [show (0x7f800001#32).toNat = 0x7f800001 from rfl] at h
    have e0 : (0x4b800000#32).toNat = 0x4b800000 := rfl
    have e3 : (0x7f800001#32).toNat = 0x7f800001 := rfl
    unfold anyF
    rw [ite_eq_right (by rw [e0]; omega), ite_eq_right (by rw [e3]; omega)]
    exact F32.nan32_isNaN

/-- `anyFn` as a `p0` program. -/
def certified : CertifiedSincpi32 where
  fn := anyFn
  p := 0
  theorem_ := "Mathri.Special.Sincpi.F32.P0.Any.certified"
  sound := (funext anyFn.runM_nearest : anyFn.runM .nearest = anyFn.run) ▸ anyFn_spec .nearest

open Mathri.Registry

/-- `mathri_sincpif_p0_any` keeps its promise in every mode. -/
def alt : AnyMode32 where
  F := sincpif
  onRun f a := match a with
    | .cr => SincpiSpec32CR f
    | .p n => SincpiSpec32 f n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofSincpif certified
  anyMode := anyFn_spec
  theorem_ := "Mathri.Special.Sincpi.F32.P0.Any.anyFn_spec"

/-- `p` run outside round-to-nearest as `anyFn`. -/
theorem sincpif_alt_any (p : CertifiedSincpi32) (hp : (0 : ℤ) = p.p) (m : Mode) :
    SincpiSpec32 (p.fn.runAlt anyFn m) p.p := by
  by_cases h : m = .nearest
  · rw [h, Fn1.runAlt_nearest]; exact p.sound
  · rw [Fn1.runAlt_ne _ _ h, ← hp]; exact anyFn_spec m

/-- The program of the FMA-free ladder. -/
def altP0NoFma : AltMode32 where
  F := sincpif
  onRun := alt.onRun
  promise_iff := alt.promise_iff
  impl := ofSincpif P0.Gen.noFma
  alt := alt
  anyMode := sincpif_alt_any P0.Gen.noFma rfl
  theorem_ := "Mathri.Special.Sincpi.F32.P0.Any.sincpif_alt_any"

end Mathri.Special.Sincpi.F32.P0.Any
