/-
The shell shared by the binary64 `rsqrt` programs other than `_cr` (the `_pN` tiers): a kernel `k`
on the finite positive `x` (the words `1 ≤ w < 0x7ff0000000000000`), and the ends of
`Mathri.Rsqrt.F64.rsF` elsewhere (`rsShell64`, the program `rsOfKer64`). Its ends are those of
`rsF` (`rsShell64_ends`); `rsShell64_spec`: a kernel within `2^p` ulp of `1/√x` on every finite
`x > 0` gives the promise `RsqrtSpec64 _ p`.
-/
module

public import Mathri.Rsqrt.F64.CR.Fn
public import Mathri.Rsqrt.F64.Spec
import Mathri.Rsqrt.F64.CR.Spec
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Sign
import Mathri.F64.Special
import Mathri.F64.EndsX
import Mathri.F64.Ovf

@[expose] public section

namespace Mathri.Rsqrt.F64

open Mathri.F64 Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The model of an `rsqrt` program with the kernel `k` on the finite positive inputs. -/
noncomputable def rsShell64 (k : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  let w := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  if (w - 1#64).toNat < (0x7fefffffffffffff#64).toNat then k x
  else if w <<< 1 = 0#64 then
    ExecFloat.Binary.ofNatBits ((w &&& 0x8000000000000000#64) ||| 0x7ff0000000000000#64).toNat
  else if w = 0x7ff0000000000000#64 then ExecFloat.Binary.ofNatBits (0#64).toNat
  else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat

/-- The program: the kernel `ker` on `[w, x]` (`w` the word of `x`) on the finite positive
inputs, the ends of `mathri_rsqrt_cr` elsewhere. -/
def rsOfKer64 (ker : Exp [.u64, .f64] .f64) : Exp [.f64] .f64 :=
  -- w: [w, x]
  .let_ "w" (.bits64 (v# 0))
  (.ite (.ult (.isub (v# 0) (.word 1#64)) (.word 0x7fefffffffffffff#64))
    ker
    (.note (.rem "+-0 gives +-inf (divide by zero), +inf +0, x < 0 and NaN give NaN (invalid).") <|
    .ite (.eq (.shl (v# 0) 1) (.word 0#64))
      (.flag .divByZero (v# 1)
        (.ofBits64 (.or (.and (v# 0) (.word 0x8000000000000000#64)) (.word 0x7ff0000000000000#64))))
      (.ite (.eq (v# 0) (.word 0x7ff0000000000000#64))
        (.ofBits64 (.word 0#64))
        (.flag .invalid (v# 1) (.ofBits64 (.word 0x7ff8000000000000#64))))))

/-- **The program is its model** when the kernel is. -/
theorem rsOfKer64_runM (ker : Exp [.u64, .f64] .f64) (k : Mode → Binary64 → Binary64)
    (name : String)
    (h : ∀ (m : Mode) (x : Binary64),
      ker.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) = k m x)
    (m : Mode) (x : Binary64) :
    (⟨name, rsOfKer64 ker⟩ : Fn1D).runM m x = rsShell64 (k m) x := by
  unfold Fn1D.runM rsOfKer64 rsShell64
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, h]

/-- Off the finite positive words the shell is `rsF`, whatever the kernel. -/
theorem rsShell64_eq_rsF (k : Binary64 → Binary64) (m : Mode) {x : Binary64}
    (h : ¬ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) - 1#64).toNat <
      (0x7fefffffffffffff#64).toNat) : rsShell64 k x = rsF m x := by
  unfold rsShell64 rsF
  simp only [h, ite_false]

/-- The shell on a finite positive `x` runs the kernel. -/
theorem rsShell64_pos (k : Binary64 → Binary64) {x : Binary64} (hx : Fin64 x)
    (hpos : 0 < val x) : rsShell64 k x = k x := by
  have hw := toNatBits_lt64 x
  obtain ⟨-, h2, -, h4⟩ := val_word_sign x hx
  have hfw := sp64_fin_lt hx
  have hs : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
    by_contra h; linarith only [h2 (not_lt.1 h), hpos]
  have hz : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 0 := by
    intro h; linarith only [h4 h, hpos]
  have hc := (test_pos _ hw).2 ⟨by omega, by omega⟩
  unfold rsShell64
  simp only
  rw [ite_eq_left hc]

/-- **The ends** of `rsShell64`, whatever the kernel. -/
theorem rsShell64_ends (k : Binary64 → Binary64) : RsqrtEnds64 (rsShell64 k) := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := rsF_ends .nearest
  have hmain : ∀ x : Binary64,
      ¬ (1 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x7ff0000000000000) →
      ¬ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) - 1#64).toNat <
        (0x7fefffffffffffff#64).toNat :=
    fun x h h' => h ((test_pos _ (toNatBits_lt64 x)).1 h')
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rsShell64_eq_rsF k .nearest (by unfold zero64; decide)]; exact e1
  · rw [rsShell64_eq_rsF k .nearest (by unfold Mathri.Rsqrt.nzero64; decide)]; exact e2
  · rw [rsShell64_eq_rsF k .nearest (by unfold inf64; decide)]; exact e3
  · intro x hx hneg
    obtain ⟨h1, -, -, h4⟩ := val_word_sign x hx
    have hs : 2 ^ 63 ≤ ExecFloat.Binary.toNatBits x := by
      by_contra h; linarith only [h1 (not_le.1 h), hneg]
    rw [rsShell64_eq_rsF k .nearest (hmain x (by omega))]; exact e4 x hx hneg
  · rw [rsShell64_eq_rsF k .nearest (by unfold ninf64; decide)]; exact e5
  · intro x hx
    have hn := sp64_nan_word hx
    rw [rsShell64_eq_rsF k .nearest (hmain x (by have := toNatBits_lt64 x; omega))]; exact e6 x hx

set_option exponentiation.threshold 2000 in
/-- A finite `x > 0`: `2^-1074 ≤ x < 2^1024`. -/
theorem val_range {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) :
    (2 : ℝ) ^ (-1074 : ℤ) ≤ val x ∧ val x < 2 ^ (1024 : ℤ) := by
  have h1 := abs_ge_of_grid (onGrid_val hx) hpos.ne'
  have h2 := (abs_val_le_max hx).trans_lt max_lt_two_1024
  rw [abs_of_pos hpos] at h1 h2
  exact ⟨h1, by rw [show (2 : ℝ) ^ (1024 : ℤ) = 2 ^ 1024 by norm_num]; exact h2⟩

/-- **`1/√x` of a finite `x > 0`** lies in `[2^-512, 2^537]`. -/
theorem rsqrt_range {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) :
    (2 : ℝ) ^ (-512 : ℤ) ≤ rsqrtR (val x) ∧ rsqrtR (val x) ≤ 2 ^ (537 : ℤ) := by
  obtain ⟨hl, hh⟩ := val_range hx hpos
  have ha0 : 0 < Real.sqrt (val x) := Real.sqrt_pos.2 hpos
  have ha1 : (2 : ℝ) ^ (-537 : ℤ) ≤ Real.sqrt (val x) := by
    rw [Real.le_sqrt (by positivity) hpos.le]
    refine le_trans (le_of_eq (by rw [← zpow_natCast, ← zpow_mul]; norm_num)) hl
  have ha2 : Real.sqrt (val x) ≤ 2 ^ (512 : ℤ) := by
    rw [Real.sqrt_le_left (by positivity)]
    refine hh.le.trans (le_of_eq (by rw [← zpow_natCast, ← zpow_mul]; norm_num))
  rw [rsqrtR]
  constructor
  · calc (2 : ℝ) ^ (-512 : ℤ) = ((2 : ℝ) ^ (512 : ℤ))⁻¹ := by rw [zpow_neg]
      _ ≤ (Real.sqrt (val x))⁻¹ := inv_anti₀ ha0 ha2
  · calc (Real.sqrt (val x))⁻¹ ≤ (((2 : ℝ) ^ (-537 : ℤ)))⁻¹ := inv_anti₀ (two_zpow_pos _) ha1
      _ = 2 ^ (537 : ℤ) := by rw [← zpow_neg]; norm_num

/-- **A kernel within `2^p` ulp of `1/√x`** on every finite `x > 0` gives the promise. -/
theorem rsShell64_spec (k : Binary64 → Binary64) (p : ℤ)
    (h : ∀ x : Binary64, Fin64 x → 0 < val x →
      Fin64 (k x) ∧ |val (k x) - rsqrtR (val x)| ≤ 2 ^ p * ulp (rsqrtR (val x))) :
    RsqrtSpec64 (rsShell64 k) p :=
  ⟨fun x hx hpos => by rw [rsShell64_pos k hx hpos]; exact h x hx hpos, rsShell64_ends k⟩

end Mathri.Rsqrt.F64
