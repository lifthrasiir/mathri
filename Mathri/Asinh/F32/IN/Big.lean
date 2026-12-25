/-
The interval versions of `asinhf` and `acoshf` for `|x| ≥ 8`, in round-to-nearest: the kernel `LK` of
`logf_cr` (`Mathri.Log.F32.CR.LK`) in binary64, on `v = a + √(a² ± 1)`, and half its bracket:

    a = |x|,  v = a + √fma(a, a, ±1),  y = LK(v) + 2^-39        within 2^-38 of the function (`bigKer_spec`)

No axiom.
-/
module

public import Mathri.Log.F32.CR.LK.Fn
public import Mathri.Log.F32.CR.LK.Err
public import Mathri.F64.Word
import Mathri.Asinh.F64.Half
import Mathri.F64.Exact
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Asinh.Tab

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Log.LK (Words OK lkKerM lkKerIR lkKerIR_evalM lkKerM_spec)

set_option exponentiation.threshold 2000

/-- `2^-39`. -/
def wAt39 : Nat := 0x3d80000000000000

/-- `-1`. -/
def wBigM1 : Nat := 0xbff0000000000000

/-- `a + √(a² + σ)`, `c` the word of `σ = ±1`. -/
def bigArg (c : Nat) (a : Binary64) : Binary64 := a + ExecFloat.Binary.sqrt (ExecFloat.Binary.fma a a (f64w c))

/-- The kernel. -/
def bigKer (W : Words) (c : Nat) (a : Binary64) : Binary64 := lkKerM .nearest W (bigArg c a) + f64w wAt39

/-- The program, on `[a, …]`. -/
def bigKerIR (W : Words) (c : Nat) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .add64 (lkKerIR W (.add64 (v# 0) (.sqrt64 (.fma64 (v# 0) (v# 0) (.f64 c))))) (.f64 wAt39)

theorem bigKerIR_evalM (W : Words) (c : Nat) {Γ : List Ty} (a : Binary64) (ρ : Env Γ) :
    (bigKerIR W c).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) = bigKer W c a := by
  unfold bigKerIR
  rw [Exp.evalM, lkKerIR_evalM]; rfl

/-- The argument. -/
private theorem bigArg_spec {c : Nat} {σ : ℝ} (hc : Fin64 (f64w c) ∧ val (f64w c) = σ) (hσ : |σ| ≤ 1)
    {a : Binary64} (fa : Fin64 a) (h0 : 8 ≤ val a) (h1 : val a ≤ 2 ^ (128 : ℤ) - 2 ^ (104 : ℤ)) :
    Fin64 (bigArg c a) ∧ 1 ≤ val (bigArg c a) ∧ val (bigArg c a) < 2 ^ (129 : ℤ) ∧
      8 ≤ val a + √(val a * val a + σ) ∧
      |Real.log (val (bigArg c a)) - Real.log (val a + √(val a * val a + σ))| ≤ 1 / 2 ^ 48 := by
  obtain ⟨s1, s2⟩ := abs_le.1 hσ
  have hU0 := hU_pos
  have hU1 := hU_le
  have T1 : (2 : ℝ) ^ (104 : ℤ) = 2 ^ 104 := by norm_cast
  have T2 : (2 : ℝ) ^ (128 : ℤ) = 2 ^ 128 := by norm_cast
  have T3 : (2 : ℝ) ^ (129 : ℤ) = 2 ^ 129 := by norm_cast
  have T4 : (2 : ℝ) ^ 257 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ 257 = 2 ^ (257 : ℤ) by norm_cast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  rw [T1, T2] at h1
  have a0 : 0 < val a := by linarith only [h0]
  have hAA : 64 ≤ val a * val a := by
    have := mul_le_mul h0 h0 (by norm_num) a0.le; linarith only [this]
  have hA2 : val a * val a ≤ 2 ^ 128 * 2 ^ 128 := by
    have h2 : val a ≤ 2 ^ 128 := by linarith only [h1]
    exact mul_le_mul h2 h2 a0.le (by positivity)
  have hS : 0 < val a * val a + σ := by linarith only [hAA, s1]
  have fh : Fin64 (ExecFloat.Binary.fma a a (f64w c)) := fma_fin fa fa hc.1 (by
    rw [hc.2, abs_of_pos hS]; exact le_trans (by linarith only [hA2, s2]) T4)
  have vh := fma_val fh
  rw [hc.2] at vh
  have rh : Rel hU (val (ExecFloat.Binary.fma a a (f64w c))) (val a * val a + σ) := by
    rw [vh]; exact rel_round (rel_of_small (n := 1) (by norm_num) (.inr (by
      rw [abs_of_pos hS]; linarith only [hAA, s1])))
  have hh0 : 0 ≤ val (ExecFloat.Binary.fma a a (f64w c)) := by
    have h2 := (abs_le.1 rh).1
    rw [abs_of_pos hS] at h2
    have h3 := mul_le_mul_of_nonneg_right hU1 hS.le
    linarith only [h2, h3, hS]
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = √(val a * val a + σ) := ⟨_, rfl⟩
  have hqq : q * q = val a * val a + σ := by rw [hq]; exact Real.mul_self_sqrt hS.le
  have hq0 : 1 ≤ q := by rw [hq]; exact Real.one_le_sqrt.2 (by linarith only [hAA, s1])
  have hqA : q ≤ val a + 1 := by
    rw [hq, Real.sqrt_le_left (by linarith only [a0])]
    linarith only [s2, a0]
  have fr := sqrt_fin fh hh0
  have vr := sqrt_val fh hh0
  have hs1 := rel_sqrt hS hh0 (by linarith only [hU1]) rh
  rw [← hq] at hs1
  have hs0 : 1 / 2 ≤ √(val (ExecFloat.Binary.fma a a (f64w c))) := by
    have h2 := (abs_le.1 hs1).1
    rw [abs_of_pos (show 0 < q by linarith only [hq0])] at h2
    have h3 := mul_le_mul_of_nonneg_right (show 501 / 1000 * hU ≤ 1 / 2 by linarith only [hU1])
      (show 0 ≤ q by linarith only [hq0])
    linarith only [h2, h3, hq0]
  have rr : Rel (1502 / 1000 * hU) (val (ExecFloat.Binary.sqrt (ExecFloat.Binary.fma a a (f64w c)))) q := by
    have := Rel.trans' hU0 (by linarith only [hU1])
      (show Rel hU (val (ExecFloat.Binary.sqrt (ExecFloat.Binary.fma a a (f64w c)))) _ by
        rw [vr]; exact rel_round (rel_of_small (n := 1) (by norm_num) (.inr (by
          rw [abs_of_nonneg (Real.sqrt_nonneg _)]; linarith only [hs0])))) hs1
    rwa [show 1502 / 1000 * hU = 1001 / 1000 * hU + 501 / 1000 * hU by ring]
  unfold bigArg
  obtain ⟨r, hr⟩ : ∃ r : Binary64, r = ExecFloat.Binary.sqrt (ExecFloat.Binary.fma a a (f64w c)) := ⟨_, rfl⟩
  rw [← hr] at fr rr ⊢
  rw [← hq]
  have ur := rr
  rw [Rel, abs_of_pos (show 0 < q by linarith only [hq0])] at ur
  obtain ⟨u1, u2⟩ := abs_le.1 ur
  have u3 := mul_le_mul_of_nonneg_right (show 1502 / 1000 * hU ≤ 1 / 2 ^ 47 by unfold hU; norm_num)
    (show 0 ≤ q by linarith only [hq0])
  have hsum : 0 < val a + val r := by linarith only [u1, u3, hq0, a0]
  have fv : Fin64 (a + r) := add_fin fa fr (by
    rw [abs_of_pos hsum]; exact le_trans (by linarith only [u2, u3, hqA, h1]) T4)
  have vv := add_val fv
  have rv : Rel hU (val (a + r)) (val a + val r) := by
    rw [vv]; exact rel_round (rel_of_small (n := 1) (by norm_num) (.inr (by
      rw [abs_of_pos hsum]; linarith only [u1, u3, hq0, h0])))
  have rs : Rel (1502 / 1000 * hU) (val a + val r) (val a + q) := by
    rw [Rel, show val a + val r - (val a + q) = val r - q by ring,
      abs_of_pos (by linarith only [a0, hq0] : 0 < val a + q)]
    have h2 := mul_nonneg (show 0 ≤ 1502 / 1000 * hU by linarith only [hU0]) a0.le
    linarith only [ur, h2]
  have rt := Rel.trans' hU0 (by linarith only [hU1]) rv rs
  obtain ⟨p, l⟩ := rel_log (by linarith only [a0, hq0] : 0 < val a + q) (by linarith only [hU0])
    (by linarith only [hU1]) rt
  have ut := rt
  rw [Rel, abs_of_pos (by linarith only [a0, hq0] : 0 < val a + q)] at ut
  obtain ⟨t1, t2⟩ := abs_le.1 ut
  have t3 := mul_le_mul_of_nonneg_right
    (show 1001 / 1000 * hU + 1502 / 1000 * hU ≤ 1 / 2 ^ 50 by unfold hU; norm_num)
    (show 0 ≤ val a + q by linarith only [a0, hq0])
  refine ⟨fv, by linarith only [t1, t3, hq0, h0], ?_, by linarith only [hq0, h0], l.trans (by unfold hU; norm_num)⟩
  rw [T3]
  linarith only [t2, t3, hqA, h1]

/-- **The kernel** is within `2^-38` of the logarithm. -/
theorem bigKer_spec {W : Words} (hW : OK 1 W) {c : Nat} {σ : ℝ} (hc : Fin64 (f64w c) ∧ val (f64w c) = σ)
    (hσ : |σ| ≤ 1) {a : Binary64} (fa : Fin64 a) (h0 : 8 ≤ val a) (h1 : val a ≤ 2 ^ (128 : ℤ) - 2 ^ (104 : ℤ)) :
    Fin64 (bigKer W c a) ∧ 2 ≤ val (bigKer W c a) ∧ val (bigKer W c a) ≤ 200 ∧
      |val (bigKer W c a) - Real.log (val a + √(val a * val a + σ))| ≤ 1 / 2 ^ 38 := by
  obtain ⟨fv, v1, v2, v8, hl⟩ := bigArg_spec hc hσ fa h0 h1
  have a1 : (2 : ℝ) ^ (-150 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  obtain ⟨fr, hb, k1, k2⟩ := lkKerM_spec .nearest hW fv (a1.trans v1) v2
  unfold bigKer
  set r := lkKerM .nearest W (bigArg c a)
  set L := Real.log (val a + √(val a * val a + σ))
  have hL : 207 / 100 ≤ L := by
    have h2 := Real.log_le_log (by norm_num) v8
    have h3 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    linarith only [h2, h3, Real.log_two_gt_d9]
  obtain ⟨fc, vc⟩ := of_decodes (w := wAt39) (q := 1 / 2 ^ 39) (by decide +kernel)
  replace vc : val (f64w wAt39) = 1 / 2 ^ 39 := by push_cast at vc; exact vc
  obtain ⟨b1, b2⟩ := abs_le.1 hb
  obtain ⟨fs, vs⟩ := add_ok fr fc (by rw [vc, abs_le]; constructor <;> linarith only [b1, b2])
  have e := rn_err (val r + val (f64w wAt39))
  have hs : |val r + val (f64w wAt39)| ≤ 181 := by
    rw [vc, abs_le]; constructor <;> linarith only [b1, b2]
  rw [← vs, vc] at e
  rw [vc] at hs
  obtain ⟨e1, e2⟩ := abs_le.1 e
  obtain ⟨w1, w2⟩ := abs_le.1 hl
  rw [one_mul] at k1 k2
  refine ⟨fs, by linarith only [e1, e2, w1, w2, k1, k2, hs, hL], by linarith only [e2, hs, b2], ?_⟩
  rw [abs_le]; constructor <;> linarith only [e1, e2, w1, w2, k1, k2, hs]

end Mathri.Asinh.Tab
