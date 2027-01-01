/-
The kernel of `mathri_exp2f_cr` on the table of `2^(j/256)` (docs/exp2f.md), for `2^-8 ≤ |x| < 126`
and in any rounding mode:

    s = x + 1.5·2^15;  r = x - (s - 1.5·2^15)      in binary32, exact: k/256 within 1/256 of x
    te = 2^(k/256) from the table;  y = te·(1 + r·q(r))      `Mathri.FastM.tail8F`

It is within `3·2^-52·2^x` of `2^x`, and exact at the integers (`kF_spec`, `kF_int`), so that the axiom
`Mathri.TMD.exp2f_cell` (margin `2^-49·2^x`) decides every input it does not list; those it lists are
evaluated in each mode (`fast_spec`).
-/
module

public import Mathri.Exp2.F32.CR.CellKer
public import Mathri.Exp2.F32.CR.Tab256
public import Mathri.Exp2.F32.CR.Spec
import Mathri.F64.ModeRound
import Mathri.F32.Bits
import Mathri.F32.Class
import Mathri.F32.Special
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp2.Tab

open Mathri.IR Mathri.F64 Mathri.FastM FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (inf32 ninf32 zero32)

/-- The fast path: `2^-8 ≤ |x| < 126`. -/
def range : Range := ⟨0x3b800000, 0x42fc0000, 0⟩

/-- The kernel in the mode `m`. -/
noncomputable def kF (m : Mode) (x : Binary32) : Binary64 :=
  tail8F m C2 (teF T8 44 (redS m 8 x)) (extM m (redR m 8 x))

/-- The MathriIR of the kernel, in the context `[ux, x]`. -/
def kIR : Exp [.u32, .f32] .f64 :=
  .note (.rem "Reduction: s = x + 1.5*2^15 rounds x to a") <|
  .note (.rem "multiple k of 1/256; r = x - k/256 is exact.") <|
  .let_ "s" (.add (v# 1) (.f32 (wBig 8)))
  (.let_ "r" (.ext (.sub (v# 2) (.sub (v# 0) (.f32 (wBig 8)))))
  (.note (.rem "te = 2^(k/256) from the table, with k read from the bits of s.") <|
    .let_ "te" (teIR T8 44 (v# 1)) (tail8IR C2)))

theorem kIR_evalM (m : Mode) (ux : BitVec 32) (x : Binary32) :
    kIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = kF m x := (rfl)

/-- The reduction: `x = k/256 + r`. -/
theorem red (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hlo : 1 / 2 ^ 8 ≤ |F32.val x|)
    (hhi : |F32.val x| < 126) : ∃ k : ℤ, |k| ≤ 32512 ∧
      (ExecFloat.Binary.toNatBits (redS m 8 x) : ℤ) = wBig 8 + k ∧
      Fin64 (extM m (redR m 8 x)) ∧ val (extM m (redR m 8 x)) = F32.val x - k / (2 ^ 8 : ℕ) ∧
      |val (extM m (redR m 8 x))| ≤ 1 / 256 ∧ (∀ i : ℤ, F32.val x = i → k = 256 * i) := by
  have e8 : (2 : ℝ) ^ (-((8 : ℕ) : ℤ)) = 1 / 256 := by norm_num
  obtain ⟨k, -, hb, hrf, hrv, hra, hki⟩ := redAdd_spec m (b := 8) (by norm_num) hx
    (by rw [e8]; linarith only [hlo]) (by linarith only [hhi])
  obtain ⟨ef, ev⟩ := extM_spec m hrf
  rw [e8] at hrv hra
  have hrv' : F32.val (redR m 8 x) = F32.val x - k / (2 ^ 8 : ℕ) := by rw [hrv]; push_cast; ring
  refine ⟨k, ?_, hb, ef, ev.trans hrv', by rw [ev]; exact hra, fun i hi => ?_⟩
  · rw [hrv, abs_le] at hra
    have h1 := abs_lt.1 hhi
    have a1 : (k : ℝ) < 32513 := by linarith only [hra.1, h1.2]
    have a2 : (-32513 : ℝ) < k := by linarith only [hra.2, h1.1]
    have a1' : k < 32513 := by exact_mod_cast a1
    have a2' : -32513 < k := by exact_mod_cast a2
    rw [abs_le]; constructor <;> omega
  · have := hki (256 * i) (by rw [hi]; push_cast; ring)
    exact this

/-- The reduction in round-to-nearest, for any `|x| < 151`. -/
theorem red_near {x : Binary32} (hx : F32.Fin32 x) (hhi : |F32.val x| < 151) : ∃ k : ℤ, |k| ≤ 38912 ∧
      (ExecFloat.Binary.toNatBits (redS .nearest 8 x) : ℤ) = wBig 8 + k ∧
      Fin64 (extM .nearest (redR .nearest 8 x)) ∧
      val (extM .nearest (redR .nearest 8 x)) = F32.val x - k / (2 ^ 8 : ℕ) ∧
      |val (extM .nearest (redR .nearest 8 x))| ≤ 1 / 256 := by
  have e8 : (2 : ℝ) ^ (-((8 : ℕ) : ℤ)) = 1 / 256 := by norm_num
  obtain ⟨k, -, hb, hrf, hrv, hra⟩ := redAdd_near (b := 8) (by norm_num) hx (by linarith only [hhi])
  obtain ⟨ef, ev⟩ := extM_spec .nearest hrf
  rw [e8] at hrv hra
  have hrv' : F32.val (redR .nearest 8 x) = F32.val x - k / (2 ^ 8 : ℕ) := by rw [hrv]; push_cast; ring
  refine ⟨k, ?_, hb, ef, ev.trans hrv', by rw [ev]; exact hra⟩
  rw [hrv, abs_le] at hra
  have h1 := abs_lt.1 hhi
  have a1 : (k : ℝ) < 38912 := by linarith only [hra.1, h1.2]
  have a2 : (-38912 : ℝ) < k := by linarith only [hra.2, h1.1]
  have a1' : k < 38912 := by exact_mod_cast a1
  have a2' : -38912 < k := by exact_mod_cast a2
  rw [abs_le]; constructor <;> omega

/-- **The kernel in round-to-nearest**, for any `|x| < 151`. -/
theorem kF_near {x : Binary32} (hx : F32.Fin32 x) (hhi : |F32.val x| < 151) :
    Fin64 (kF .nearest x) ∧
      |val (kF .nearest x) - (2 : ℝ) ^ F32.val x| ≤ 3 / 2 ^ 52 * (2 : ℝ) ^ F32.val x := by
  obtain ⟨k, hk, hb, hrf, hrv, hra⟩ := red_near hx hhi
  have hk' := abs_le.1 hk
  obtain ⟨yf, ye⟩ := tail8_spec .nearest T8_ok (by norm_num) C2_ok C2_poly (by norm_num) ln2_near
    (by norm_num) ln2_R hb (by omega) (by omega) hrf (hra.trans (by norm_num))
  refine ⟨yf, ?_⟩
  have e : (2 : ℝ) ^ ((k : ℝ) / (2 ^ 8 : ℕ)) * Real.exp (Real.log 2 * val (extM .nearest (redR .nearest 8 x))) =
      (2 : ℝ) ^ F32.val x := by
    rw [mul_comm (Real.log 2), ← Mathri.Real.two_rpow_eq, ← Mathri.Real.two_rpow_add, hrv]
    congr 1; ring
  rw [e] at ye
  exact ye

/-- **The kernel**: within `3·2^-52·2^x` of `2^x`. -/
theorem kF_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hlo : 1 / 2 ^ 8 ≤ |F32.val x|)
    (hhi : |F32.val x| < 126) :
    Fin64 (kF m x) ∧ |val (kF m x) - (2 : ℝ) ^ F32.val x| ≤ 3 / 2 ^ 52 * (2 : ℝ) ^ F32.val x := by
  obtain ⟨k, hk, hb, hrf, hrv, hra, -⟩ := red m hx hlo hhi
  have hk' := abs_le.1 hk
  obtain ⟨yf, ye⟩ := tail8_spec m T8_ok (by norm_num) C2_ok C2_poly (by norm_num) ln2_near
    (by norm_num) ln2_R hb (by omega) (by omega) hrf (hra.trans (by norm_num))
  refine ⟨yf, ?_⟩
  have e : (2 : ℝ) ^ ((k : ℝ) / (2 ^ 8 : ℕ)) * Real.exp (Real.log 2 * val (extM m (redR m 8 x))) =
      (2 : ℝ) ^ F32.val x := by
    rw [mul_comm (Real.log 2), ← Mathri.Real.two_rpow_eq, ← Mathri.Real.two_rpow_add, hrv]
    congr 1; ring
  rw [e] at ye
  exact ye

/-- At an integer the kernel is exact. -/
theorem kF_int (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hlo : 1 / 2 ^ 8 ≤ |F32.val x|)
    (hhi : |F32.val x| < 126) {i : ℤ} (hi : F32.val x = i) :
    Fin64 (kF m x) ∧ val (kF m x) = (2 : ℝ) ^ F32.val x := by
  obtain ⟨k, hk, hb, hrf, hrv, -, hki⟩ := red m hx hlo hhi
  have hk' := abs_le.1 hk
  have hki := hki i hi
  have he : k / 2 ^ 8 = i := by norm_num; omega
  have hj : (k % 2 ^ 8).toNat = 0 := by norm_num; omega
  obtain ⟨tf, tv⟩ := te_spec T8_ok (.inr rfl) hb (by omega) (by omega)
  rw [hj, he, T8_zero, one_mul] at tv
  rw [show (52 : ℕ) - 8 = 44 from rfl] at tf tv
  have h0 : val (extM m (redR m 8 x)) = 0 := by rw [hrv, hi, hki]; push_cast; ring
  obtain ⟨yf, yv⟩ := tail8_zero m C2_ok tf (by
    rw [tv, abs_of_pos (by positivity)]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)) hrf h0
  exact ⟨yf, by unfold kF; rw [yv, tv, hi, Mathri.Real.two_rpow_int]⟩

/-- What the axiom says of the kernel, but for the integers. -/
theorem fast_cell (m : Mode) {near : List (ℕ × ℕ)} (hax : Mathri.TMD.Exp2fCell near) {x : Binary32}
    (hx : F32.Fin32 x) (hlo : 1 / 2 ^ 8 ≤ |F32.val x|) (hhi : |F32.val x| < 126) (hi : ¬ ∃ i : ℤ, F32.val x = i) :
    CellKer false near x ((2 : ℝ) ^ F32.val x) (kF m x) := by
  have hp := Mathri.Real.two_rpow_pos (F32.val x)
  obtain ⟨h1, h2⟩ := abs_lt.1 hhi
  have hv : (2 : ℝ) ^ F32.val x ≤ 2 ^ (126 : ℤ) := by
    rw [← Mathri.Real.two_rpow_int]; exact Mathri.Real.two_rpow_le (by push_cast; exact h2.le)
  obtain ⟨yf, ye⟩ := kF_spec m hx hlo hhi
  have hc := hax x hx (by linarith only [h1]) (by linarith only [h2])
    ((by norm_num : (1 : ℝ) / 2 ^ 26 ≤ 1 / 2 ^ 8).trans hlo) (fun k hk => hi ⟨k, hk⟩)
  refine ⟨1 / 2 ^ 49, 3 / 2 ^ 52,
    by simp only [Bool.false_and, Bool.false_eq_true, iff_false, not_lt]; exact hp.le, hp.ne', ?_,
    by norm_num, by norm_num, ?_, yf, ?_⟩
  · rw [abs_of_pos hp]; exact hv.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  · rw [abs_of_pos hp]; exact hc
  · rw [abs_of_pos hp]; exact ye

/-- **The fast path rounds correctly**, from the axiom and the checks of the listed inputs. -/
theorem fast_spec (m : Mode) {near : List (ℕ × ℕ)} {hard : List (ℕ × List ℕ)}
    (h : HardOK range false kF near hard) (hax : Mathri.TMD.Exp2fCell near) {x : Binary32}
    (hx : F32.Fin32 x) (hR : range.has (ExecFloat.Binary.toNatBits x) = true)
    (hlo : F32.wordAbs32 range.lo ≤ |F32.val x|) (hhi : |F32.val x| < F32.wordAbs32 range.hi) :
    F32.IsRound m ((2 : ℝ) ^ F32.val x) (rndM m (kF m x)) := by
  rw [show F32.wordAbs32 range.lo = 1 / 2 ^ 8 by unfold range F32.wordAbs32; norm_num] at hlo
  rw [show F32.wordAbs32 range.hi = 126 by unfold range F32.wordAbs32; norm_num] at hhi
  have hp := Mathri.Real.two_rpow_pos (F32.val x)
  obtain ⟨h1, h2⟩ := abs_lt.1 hhi
  have hv : (2 : ℝ) ^ F32.val x ≤ 2 ^ (126 : ℤ) := by
    rw [← Mathri.Real.two_rpow_int]; exact Mathri.Real.two_rpow_le (by push_cast; exact h2.le)
  by_cases hi : ∃ i : ℤ, F32.val x = i
  · obtain ⟨i, hi⟩ := hi
    obtain ⟨yf, yv⟩ := kF_int m hx hlo hhi hi
    refine rndM_isRound m yf (yv ▸ hp) ?_ hp (by rw [yv])
    rw [yv]; refine hv.trans ?_
    rw [F32.maxR, F32.posMax_eq]; norm_num
  · exact (fast_cell m hax hx hlo hhi hi).isRound h hR

/-- **The program**: the fast path in front of a program that keeps the promise in the mode `m`. -/
theorem fn_spec (m : Mode) {near : List (ℕ × ℕ)} {hard : List (ℕ × List ℕ)}
    (h : HardOK range false kF near hard) (hax : Mathri.TMD.Exp2fCell near) {slow : Fn1}
    (hs : Exp2Spec32RM m (slow.runM m)) (name : String) :
    Exp2Spec32RM m ((fastFn range kIR slow name).runM m) := by
  have hR : range.ok := by unfold Range.ok range; norm_num
  have hK := fun ux x => kIR_evalM m ux x
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · exact fastFn_spec hR hK (P := fun x y => F32.Fin32 x → F32.IsRound m ((2 : ℝ) ^ F32.val x) y)
      (fun x hx => hs.1 x hx) (fun x hx hr hlo hhi _ => fast_spec m h hax hx hr hlo hhi) x hx
  · rw [fastFn_nan hR hK slow name hx]; exact hs.2.1 x hx
  · rw [fastFn_off hR hK slow name (by decide)]; exact hs.2.2.1
  · rw [fastFn_off hR hK slow name (by decide)]; exact hs.2.2.2

end Mathri.Exp2.Tab
