/-
The binary32 `exp` of `Mathri.Exp.F32.Fn` against its promises: `+∞` from `128·log 2` up, `+0`
from `-150·log 2` down, and between them `rnd(y)` with `y` the binary64 kernel (`efKer_spec`).

The thresholds are binary32 words around the irrational ends: `x < 0x1.62e43p6` is `x < 128·log 2`
(the binary32 below, `0x1.62e42ep6`, is below `(128 - 2^-17)·log 2`), and `x < -0x1.9fe368p6` is
`x ≤ -150·log 2` (that word is above `-150·log 2`, the one below it below).

Without exceptions it is faithful with no axiom (`efFn_faithful`): `y` is within `13·2^-55·e^x` of
`e^x`. With the hard cases of `Mathri.TMD.expf_tmd` as its exceptions it is correctly rounded
(`efFn_cr`).
-/
module

public import Mathri.Exp.F32.Kernel
public import Mathri.Exp.F32.CR.TMD
import Mathri.Exp2.F32.Spec
public import Mathri.Exp.Spec
import Mathri.F32.Decode
import Mathri.F32.Hard
import Mathri.F32.Word

@[expose] public section

namespace Mathri.Exp

set_option exponentiation.threshold 2000

open Mathri.IR Mathri.Sin Mathri.F64 Mathri.Exp2 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (lookup_mem round_eq_of_tmd32)
open Mathri.F32 (word32_toNat zero32)

/-! ## The ends of the range -/

theorem wHiE_spec : F32.Fin32 (ExecFloat.Binary.ofNatBits wHiE32 : Binary32) ∧
    F32.val (ExecFloat.Binary.ofNatBits wHiE32 : Binary32) = 11629080 / 2 ^ 17 := by
  have := Mathri.F32.of_decodes (w := wHiE32) (q := 11629080 / 2 ^ 17) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

theorem wLoE_spec : F32.Fin32 (ExecFloat.Binary.ofNatBits wLoE32 : Binary32) ∧
    F32.val (ExecFloat.Binary.ofNatBits wLoE32 : Binary32) = -13627828 / 2 ^ 17 := by
  have := Mathri.F32.of_decodes (w := wLoE32) (q := -13627828 / 2 ^ 17) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- A binary32 below `m·2^-17`, `2^23 < m`, is at most `(m - 1)·2^-17`. -/
private theorem f32_pred17 {x : Binary32} (hx : F32.Fin32 x) {m : ℤ} (hm : 2 ^ 23 < m)
    (h : F32.val x < m / 2 ^ 17) : F32.val x ≤ (m - 1) / 2 ^ 17 := by
  have hm' : (2 : ℝ) ^ 23 + 1 ≤ m := by exact_mod_cast hm
  by_cases h64 : (2 : ℝ) ^ (6 : ℤ) ≤ |F32.val x|
  · obtain ⟨n, hn⟩ := F32.exists_int_of_le (F32.onGrid_val hx) 6 h64
    have e : (2 : ℝ) ^ ((6 : ℤ) - 23) = 1 / 2 ^ 17 := by norm_num
    rw [hn, e] at h ⊢
    have : (n : ℝ) < m := by
      have := (mul_lt_mul_iff_of_pos_right (by positivity : (0 : ℝ) < 1 / 2 ^ 17)).1
        (h.trans_eq (by ring : (m : ℝ) / 2 ^ 17 = m * (1 / 2 ^ 17)))
      exact this
    have : (n : ℝ) ≤ m - 1 := by
      have : n < m := by exact_mod_cast this
      have : n ≤ m - 1 := by omega
      exact_mod_cast this
    rw [show (m - 1 : ℝ) / 2 ^ 17 = (m - 1) * (1 / 2 ^ 17) by ring]
    exact mul_le_mul_of_nonneg_right this (by norm_num)
  · push Not at h64
    have := (abs_lt.1 h64).2
    rw [le_div_iff₀ (by norm_num)]
    norm_num at this; linarith

/-- A binary32 below `-m·2^-17`, `2^23 ≤ m`, is at most `-(m + 1)·2^-17`. -/
theorem f32_succ17 {x : Binary32} (hx : F32.Fin32 x) {m : ℤ} (hm : 2 ^ 23 ≤ m)
    (h : F32.val x < -m / 2 ^ 17) : F32.val x ≤ -(m + 1) / 2 ^ 17 := by
  have hm' : (2 : ℝ) ^ 23 ≤ m := by exact_mod_cast hm
  have h64 : (2 : ℝ) ^ (6 : ℤ) ≤ |F32.val x| := by
    rw [abs_of_neg (by have : (0 : ℝ) ≤ m / 2 ^ 17 := by positivity
                       linarith [show -(m : ℝ) / 2 ^ 17 = -(m / 2 ^ 17) by ring])]
    have : (2 : ℝ) ^ (6 : ℤ) = 2 ^ 23 / 2 ^ 17 := by norm_num
    rw [this]
    have : (2 : ℝ) ^ 23 / 2 ^ 17 ≤ m / 2 ^ 17 := div_le_div_of_nonneg_right hm' (by norm_num)
    linarith [show -(m : ℝ) / 2 ^ 17 = -(m / 2 ^ 17) by ring]
  obtain ⟨n, hn⟩ := F32.exists_int_of_le (F32.onGrid_val hx) 6 h64
  have e : (2 : ℝ) ^ ((6 : ℤ) - 23) = 1 / 2 ^ 17 := by norm_num
  rw [hn, e] at h ⊢
  have : (n : ℝ) < -m := by
    have := (mul_lt_mul_iff_of_pos_right (by positivity : (0 : ℝ) < 1 / 2 ^ 17)).1
      (h.trans_eq (by ring : -(m : ℝ) / 2 ^ 17 = -m * (1 / 2 ^ 17)))
    exact this
  have : (n : ℝ) ≤ -(m + 1) := by
    have : n < -m := by exact_mod_cast this
    have : n ≤ -(m + 1) := by omega
    exact_mod_cast this
  rw [show -(m + 1 : ℝ) / 2 ^ 17 = -(m + 1) * (1 / 2 ^ 17) by ring]
  exact mul_le_mul_of_nonneg_right this (by norm_num)

theorem log2_lo : (Mathri.Real.ln2Lo : ℝ) ≤ Real.log 2 := Mathri.Real.ln2_mem.1
theorem log2_hi : Real.log 2 ≤ (Mathri.Real.ln2Hi : ℝ) := Mathri.Real.ln2_mem.2

/-- Below the upper threshold, `x/log 2 ≤ 128 - 2^-17`. -/
theorem ef_hi {x : Binary32} (hx : F32.Fin32 x)
    (h : F32.val x < F32.val (ExecFloat.Binary.ofNatBits wHiE32 : Binary32)) :
    F32.val x / Real.log 2 ≤ 128 - 1 / 2 ^ 17 := by
  rw [wHiE_spec.2] at h
  have h1 := f32_pred17 hx (m := 11629080) (by norm_num) (by push_cast; exact h)
  rw [div_le_iff₀ Mathri.Real.log2_pos]
  have := log2_lo
  have : (11629080 - 1 : ℝ) / 2 ^ 17 ≤ (128 - 1 / 2 ^ 17) * Mathri.Real.ln2Lo := by
    unfold Mathri.Real.ln2Lo; norm_num
  push_cast at h1
  nlinarith

/-- From the upper threshold up, `x ≥ 128·log 2` is all that matters: below it, `x` is below the
threshold. -/
theorem ef_hi' {x : Binary32} (hx : F32.Fin32 x) (h : 128 * Real.log 2 ≤ F32.val x) :
    F32.val (ExecFloat.Binary.ofNatBits wHiE32 : Binary32) ≤ F32.val x := by
  by_contra hc
  push Not at hc
  have := ef_hi hx hc
  rw [div_le_iff₀ Mathri.Real.log2_pos] at this
  have := Mathri.Real.log2_pos
  nlinarith

/-- Below the lower threshold, `x ≤ -150·log 2`. -/
theorem ef_lo {x : Binary32} (hx : F32.Fin32 x)
    (h : F32.val x < F32.val (ExecFloat.Binary.ofNatBits wLoE32 : Binary32)) :
    F32.val x ≤ -150 * Real.log 2 := by
  rw [wLoE_spec.2] at h
  have h1 := f32_succ17 hx (m := 13627828) (by norm_num) (by push_cast; linarith)
  have := log2_hi
  have : -150 * (Mathri.Real.ln2Hi : ℝ) ≥ -(13627828 + 1) / 2 ^ 17 := by
    unfold Mathri.Real.ln2Hi; norm_num
  push_cast at h1
  linarith

/-- From the lower threshold up, `x > -150·log 2`. -/
theorem ef_lo' {x : Binary32}
    (h : F32.val (ExecFloat.Binary.ofNatBits wLoE32 : Binary32) ≤ F32.val x) :
    -150 < F32.val x / Real.log 2 := by
  rw [wLoE_spec.2] at h
  rw [lt_div_iff₀ Mathri.Real.log2_pos]
  have := log2_lo
  have : (-13627828 : ℝ) / 2 ^ 17 > -150 * Mathri.Real.ln2Lo := by
    unfold Mathri.Real.ln2Lo; norm_num
  linarith

theorem wLo_lt_wHi : F32.val (ExecFloat.Binary.ofNatBits wLoE32 : Binary32) <
    F32.val (ExecFloat.Binary.ofNatBits wHiE32 : Binary32) := by
  rw [wLoE_spec.2, wHiE_spec.2]; norm_num

/-- `RN(e^x) = 0` from `x ≤ -150·log 2` down. -/
theorem roundAt_exp_tiny {X : ℝ} (h : X ≤ -150 * Real.log 2) :
    Model.roundAt F32.fmt (Real.exp X) = 0 := by
  rw [Mathri.Real.exp_eq_two_rpow]
  apply roundAt_two_rpow_tiny
  rw [div_le_iff₀ Mathri.Real.log2_pos]; exact h

/-! ## The main path -/

/-- The kernel's value, rounded to binary32, against `e^x`. -/
theorem efMain {E : EfWords} {c1 c2 c3 c4 c5 : ℚ} {n : ℕ} {il : ℚ}
    (hI : EfInst E c1 c2 c3 c4 c5 n il) {x : Binary32} (hx : F32.Fin32 x)
    (hlo : -150 < F32.val x / Real.log 2) (hhi : F32.val x / Real.log 2 ≤ 128 - 1 / 2 ^ 17) :
    F32.Fin32 (rndF (efKerF E x)) ∧
      F32.val (rndF (efKerF E x)) = Model.roundAt F32.fmt (val (efKerF E x)) ∧
      |val (efKerF E x) - Real.exp (F32.val x)| ≤ Mathri.TMD.expfB (F32.val x) := by
  obtain ⟨hf, hb⟩ := efKer_spec hI hx hlo (by linarith)
  have hr : |val (efKerF E x) - (2 : ℝ) ^ (F32.val x / Real.log 2)| ≤
      1 / 2 ^ 50 * (2 : ℝ) ^ (F32.val x / Real.log 2) := by
    rw [← Mathri.Real.exp_eq_two_rpow]
    exact hb.trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le)
  obtain ⟨f', v'⟩ := rnd_spec_max hf (e2_range hhi hr)
  exact ⟨f', v', hb⟩

private theorem ef_faithful_of {X y : ℝ} (hy : |y - Real.exp X| ≤ Mathri.TMD.expfB X) :
    |Model.roundAt F32.fmt y - Real.exp X| ≤ F32.ulp (Real.exp X) := by
  refine F32.faithful (hy.trans ?_)
  have h := F32.half_ulp_rel (Real.exp X)
  have h0 := Real.exp_pos X
  rw [abs_of_pos h0] at h
  unfold Mathri.TMD.expfB
  have : (13 : ℝ) / 2 ^ 55 ≤ 2 ^ (-25 : ℤ) := by norm_num
  nlinarith

/-! ## The whole function -/

/-- The ends and the non-finite inputs, for any exceptions. -/
private theorem efF_ends (E : EfWords) (ex : List (BitVec 32 × BitVec 32)) :
    ExpSpecEnds32 (efF E ex) := by
  obtain ⟨hHf, -⟩ := wHiE_spec
  obtain ⟨hLf, -⟩ := wLoE_spec
  obtain ⟨hn, hi, hni⟩ := e2FG_special wHiE32 wLoE32 (efKerF E) ex
  refine ⟨fun x hx h => e2FG_hi _ ex hHf hx (ef_hi' hx h), fun x hx h => ?_, hn, hi, hni⟩
  have h2 : F32.val x < F32.val (ExecFloat.Binary.ofNatBits wLoE32 : Binary32) := by
    by_contra hc
    push Not at hc
    have := ef_lo' hc
    rw [lt_div_iff₀ Mathri.Real.log2_pos] at this
    linarith
  exact e2FG_lo _ ex hHf hLf hx (h2.trans wLo_lt_wHi) h2

/-- Below `128·log 2`, below the upper threshold. -/
theorem ef_hi_of {x : Binary32} (h : F32.val x < 128 * Real.log 2) :
    F32.val x < F32.val (ExecFloat.Binary.ofNatBits wHiE32 : Binary32) := by
  rw [wHiE_spec.2]
  have := log2_hi
  have : 128 * (Mathri.Real.ln2Hi : ℝ) < 11629080 / 2 ^ 17 := by
    unfold Mathri.Real.ln2Hi; norm_num
  linarith

/-- **Faithful** without exceptions, with no axiom. -/
theorem efFn_faithful {E : EfWords} {c1 c2 c3 c4 c5 : ℚ} {n : ℕ} {il : ℚ}
    (hI : EfInst E c1 c2 c3 c4 c5 n il) (name : String) : ExpSpec32 (efFn E [] name).run 0 := by
  obtain ⟨hHf, -⟩ := wHiE_spec
  obtain ⟨hLf, -⟩ := wLoE_spec
  have hrun : (efFn E [] name).run = efF E [] := funext (efFn_run E [] name _)
  rw [hrun]
  refine ⟨?_, efF_ends E []⟩
  intro x hx hhi
  rw [zpow_zero, one_mul]
  have h1 := ef_hi_of hhi
  by_cases h2 : F32.val x < F32.val (ExecFloat.Binary.ofNatBits wLoE32 : Binary32)
  · rw [efF, e2FG_lo _ [] hHf hLf hx h1 h2]
    obtain ⟨hzf, hzv⟩ := Mathri.F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
    refine ⟨hzf, ?_⟩
    have h0 := Real.exp_pos (F32.val x)
    have := F32.faithful (z := Real.exp (F32.val x)) (s := Real.exp (F32.val x))
      (by rw [sub_self, abs_zero]; linarith [le_trans (by positivity) (F32.ulp_ge (Real.exp (F32.val x)))])
    rw [roundAt_exp_tiny (ef_lo hx h2)] at this
    rw [zero32, hzv]; push_cast; exact this
  · push Not at h2
    rw [efF, e2FG_main _ [] hHf hLf hx h1 h2, e2ExF]
    obtain ⟨f', v', hb⟩ := efMain hI hx (ef_lo' h2) (ef_hi hx h1)
    exact ⟨f', v' ▸ ef_faithful_of hb⟩

/-- The program on the hard cases. -/
def efHardOK (E : EfWords) (ex : List (BitVec 32 × BitVec 32)) (hard : List (ℕ × ℕ)) : Bool :=
  hard.all fun p =>
    ExecFloat.Binary.isFinite (ExecFloat.Binary.ofNatBits p.2 : Binary32) &&
    ExecFloat.Binary.toNatBits (efF E ex (ExecFloat.Binary.ofNatBits p.1)) == p.2

/-- **Correctly rounded** with the hard cases as exceptions, given the axiom. -/
theorem efFn_cr {E : EfWords} {c1 c2 c3 c4 c5 : ℚ} {n : ℕ} {il : ℚ}
    (hI : EfInst E c1 c2 c3 c4 c5 n il)
    (ex : List (BitVec 32 × BitVec 32)) (name : String) {H : ExHash} {hard : List (ℕ × ℕ)}
    (hex : ex.all (fun p => (hard.lookup p.1.toNat).isSome) = true)
    (htmd : Mathri.TMD.ExpfTMD hard) (hhard : efHardOK E ex hard = true) :
    ExpSpec32CR (efFn E ex name H).run := by
  obtain ⟨hHf, -⟩ := wHiE_spec
  obtain ⟨hLf, -⟩ := wLoE_spec
  have hrun : (efFn E ex name H).run = efF E ex := funext (efFn_run E ex name H)
  rw [hrun]
  refine ⟨?_, efF_ends E ex⟩
  intro x hx hhi
  have h1 := ef_hi_of hhi
  by_cases h2 : F32.val x < F32.val (ExecFloat.Binary.ofNatBits wLoE32 : Binary32)
  · rw [efF, e2FG_lo _ ex hHf hLf hx h1 h2]
    obtain ⟨hzf, hzv⟩ := Mathri.F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
    refine ⟨hzf, ?_⟩
    rw [zero32, hzv, roundAt_exp_tiny (ef_lo hx h2)]; push_cast; rfl
  push Not at h2
  have hlo := ef_lo' h2
  have hlo' : -150 * Real.log 2 < F32.val x := by
    have := (lt_div_iff₀ Mathri.Real.log2_pos).1 hlo; linarith
  have h := htmd x hx hlo' hhi
  cases hl : hard.lookup (ExecFloat.Binary.toNatBits x) with
  | none =>
    rw [hl] at h
    rw [efF, e2FG_main _ ex hHf hLf hx h1 h2, e2ExF_skip]
    · obtain ⟨f', v', hb⟩ := efMain hI hx hlo (ef_hi hx h1)
      have hB0 : 0 ≤ Mathri.TMD.expfB (F32.val x) := by
        unfold Mathri.TMD.expfB; have := Real.exp_pos (F32.val x); positivity
      exact ⟨f', v'.trans (round_eq_of_tmd32 hB0 h hb)⟩
    · intro p hp he
      have := List.all_eq_true.1 hex p hp
      rw [he, word32_toNat, hl] at this
      simp at this
  | some y =>
    rw [hl] at h
    have hm := List.all_eq_true.1 hhard _ (lookup_mem hl)
    simp only [Bool.and_eq_true, beq_iff_eq] at hm
    obtain ⟨hyf, hval⟩ := hm
    rw [ExecFloat.Binary.ofNatBits_toNatBits] at hval
    have e : efF E ex x = ExecFloat.Binary.ofNatBits y := by
      rw [← hval, ExecFloat.Binary.ofNatBits_toNatBits]
    rw [e]
    exact ⟨hyf, h.symm⟩

end Mathri.Exp
