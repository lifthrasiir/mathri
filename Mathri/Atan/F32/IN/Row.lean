/-
The binary32 `asinf_in` and `acosf_in` with a fast path: the binary64 kernel of `mathri_asinf_cr` and
`mathri_acosf_cr` (`Mathri.Atan.ArcRow.ker`), one polynomial for each cell and one square root, and the
neighbour test (`Mathri.F32.Nbr`):

    if 2^-6 ≤ |x| < 1
      y = the kernel                             within 2^-49·|f(x)| of f(x)
      w = a little less than half a binary32 unit of y
      [(float)(y - w), (float)(y + w)] if they are adjacent in one binade, else slow(x)
    else out(x)                                  `Mathri.Atan.F32.IN.Low`

`slow` is a whole interval version, called cold. The fast path rejects about one input in `2^22` and
needs no axiom.
-/
module

public import Mathri.Atan.F32.CR.ArcRow.Spec
public import Mathri.Atan.Spec
public import Mathri.F32.NbrIR
public import Mathri.IR.Cold
import Mathri.Atan.F32.CR.CellPoly.ArcTiny
import Mathri.F32.Bits
import Mathri.F32.Class
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Atan.ArcRow

open Mathri.IR Mathri.F64 FloatLib.Floats _root_.Real
open Mathri.F32 (wordOf nbrF32 nbrSel32 nbrF32IR nbrF32IR_eval nbrSel32_enclX nbr_enclX32)
open Mathri.Atan.Row (abs32 mag64)

/-- `24·2^52 + δ·2^53` for `δ = 2^-23`. -/
def wNbrA : BitVec 64 := 0x0180000040000000#64

/-- The Lean model. -/
def inF (T : List (BitVec 64)) (H : Option Nat) (slow out : Binary32 → Binary32 × Binary32)
    (x : Binary32) : Binary32 × Binary32 :=
  let aw := wordOf x &&& 0x7fffffff#32
  if (aw - 0x3c800000#32).toNat < (0x03000000#32).toNat then
    nbrSel32 (nbrF32 wNbrA (ker T H aw (word64 (extF x)))) (slow x)
  else out x

/-- The program, with `out` on `[aw, x]` off the fast path. -/
def inFn (T : List (BitVec 64)) (H : Option Nat) (slow : Fn1I) (out : Exp [.u32, .f32] (.tup [.f32, .f32]))
    (cold name : String) : Fn1I :=
  ⟨name, .note (.rem "The kernel of cr from 2^-6 on, then the two binary32 neighbours of its value y;
      where y is too close to one of them to tell, the slow path.") <|
   .let_ "aw" (.and (.bits (v# 0)) (.word 0x7fffffff#32))
    (.ite (.expect (.ult (.isub (v# 0) (.word 0x3c800000#32)) (.word 0x03000000#32)) true)
      (.let_ "ux64" (.bits64 (.ext (v# 1))) (.let_ "y" (kerIR T H)
        (nbrF32IR wNbrA .zero (slow.cold cold (v# 6)))))
      out)⟩

/-- **The program computes the model.** -/
theorem inFn_run {T : List (BitVec 64)} (hT : T.length = 1024) (H : Option Nat) (slow : Fn1I)
    {out : Exp [.u32, .f32] (.tup [.f32, .f32])} {outF : Binary32 → Binary32 × Binary32}
    (ho : ∀ x, out.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (wordOf x &&& 0x7fffffff#32) (.cons x .nil)) = ((outF x).1, (outF x).2, ()))
    (cold name : String) (x : Binary32) :
    (inFn T H slow out cold name).run x = inF T H slow.run outF x := by
  unfold inFn Fn1I.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  have ho' := ho x
  unfold wordOf at ho'
  unfold inF
  dsimp only
  split_ifs with h
  · rw [nbrF32IR_eval (z := slow.run x) wNbrA _ _ (fun a b c => rfl)]
    dsimp only [Env.get]
    rw [kerIR_eval hT]
    · rfl
    · generalize wordOf x &&& 0x7fffffff#32 = a at h ⊢
      bv_omega
  · rw [ho']

/-- Off the range of the fast path the result is `out`'s. -/
theorem inF_out (T : List (BitVec 64)) (H : Option ℕ) (slow out : Binary32 → Binary32 × Binary32)
    {x : Binary32} (h : ¬ (0x3c800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000)) : inF T H slow out x = out x := by
  unfold inF
  dsimp only
  rw [ite_eq_right (fun hc => h (by have := (range_iff _).1 hc; rwa [F32.ax_toNat] at this))]

/-- The ends of a kernel within `2^-49` of a value of an ordinary size. -/
theorem ends_encl {y : Binary64} {F : ℝ} (fy : Fin64 y) (h1 : 1 / 2 ^ 20 ≤ |F|) (h2 : |F| ≤ 4)
    (hy : |val y - F| ≤ 1 / 2 ^ 49 * |F|) (hn : F32.nbrOK32 (nbrF32 wNbrA y).1 (nbrF32 wNbrA y).2) :
    F32.EnclX (nbrF32 wNbrA y).1 (nbrF32 wNbrA y).2 F := by
  have t1 := abs_sub_abs_le_abs_sub (val y) F
  have t2 := abs_sub_abs_le_abs_sub F (val y)
  rw [abs_sub_comm F] at t2
  refine nbr_enclX32 (D := 2 ^ 30) (ε := 1 / 2 ^ 49 * (1 + 1 / 2 ^ 20)) (by decide) (by norm_num)
    (by norm_num) fy ?_ ?_ ?_ (by norm_num) hn
  · have : (2 : ℝ) ^ (-125 : ℤ) ≤ 1 / 2 ^ 21 := by
      rw [show (1 : ℝ) / 2 ^ 21 = 2 ^ (-21 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    refine this.trans ?_
    linarith only [t2, hy, h1]
  · have : (5 : ℝ) ≤ 3 * 2 ^ (126 : ℤ) := by
      have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℤ) ≤ 126)
      linarith only [this]
    linarith only [this, t1, hy, h2]
  · linarith only [hy, t2, h1]

section

variable {φ : Fam} (hφ : φ.OK 1) (hM : φ.M = 49) {T : List (BitVec 64)} {Xs : List Cert}
  (h : ∀ i < 96, rowOK φ T Xs i = true) (slow out : Binary32 → Binary32 × Binary32) {x : Binary32}
  (hr : 0x3c800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
    ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000)
include hφ hM h hr

/-- The kernel at an input of the fast path. -/
private theorem ker_fast (H : Option ℕ) :
    ∃ (aw : BitVec 32) (W : BitVec 64), inF T H slow out x = nbrSel32 (nbrF32 wNbrA (ker T H aw W)) (slow x) ∧
      (Fin64 (ker T none aw W) ∧
        |val (ker T none aw W) - arcsin (F32.val x)| ≤ 1 / 2 ^ 49 * |arcsin (F32.val x)|) ∧
      (Fin64 (ker T (some φ.H) aw W) ∧
        |val (ker T (some φ.H) aw W) - arccos (F32.val x)| ≤ 1 / 2 ^ 49 * |arccos (F32.val x)|) := by
  have hx := (fast_range hr).1
  obtain ⟨hv, hm, -⟩ := Row.word_ext hx rfl (by omega)
  have hs := fast_spec .nearest hx hr.1 hr.2 T H fun x => x
  have ew : (wordOf x &&& 0x7fffffff#32).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 := F32.ax_toNat x
  have hW : (word64 (extF x)).toNat = ExecFloat.Binary.toNatBits (extF x) := by
    rw [word64, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (toNatBits_lt64 _)
  have e : word64 (extF x) = word64Of (ExecFloat.Binary.toNatBits x) :=
    fast_word hx hr.1 hr.2
  have k := ker_acc hφ h (aw := wordOf x &&& 0x7fffffff#32) (by rw [ew]; exact hr.1)
    (by rw [ew]; exact hr.2) (W := word64 (extF x)) (by rw [ew, hW]; exact hm) (X := F32.val x)
    (by rw [ew, e]; exact hs.2.2)
  rw [hM] at k
  simp only [one_mul] at k
  refine ⟨_, _, ?_, k⟩
  unfold inF
  dsimp only
  rw [ite_eq_left ((range_iff _).2 (by rw [ew]; exact hr))]

/-- **The arcsine**, on the fast path. -/
theorem asin_encl (hs : F32.EnclX (slow x).1 (slow x).2 (arcsin (F32.val x))) :
    F32.EnclX (inF T none slow out x).1 (inF T none slow out x).2 (arcsin (F32.val x)) := by
  obtain ⟨aw, W, e, ⟨fy, hy⟩, -⟩ := ker_fast hφ hM h slow out hr none
  obtain ⟨-, -, x1, x2⟩ := fast_range hr
  rw [e]
  refine nbrSel32_enclX (ends_encl fy ?_ ?_ hy) hs
  · rw [abs_arcsin]
    have := Real.sin_le (Real.arcsin_nonneg.2 (abs_nonneg (F32.val x)))
    rw [Real.sin_arcsin (by linarith only [x1]) x2.le] at this
    exact le_trans (le_trans (by norm_num) x1) this
  · have h1 := Real.arcsin_le_pi_div_two (F32.val x)
    have h2 := Real.neg_pi_div_two_le_arcsin (F32.val x)
    have := Real.pi_le_four
    rw [abs_le]; constructor <;> linarith only [h1, h2, this]

/-- **The arccosine**, on the fast path. -/
theorem acos_encl (hs : F32.EnclX (slow x).1 (slow x).2 (arccos (F32.val x))) :
    F32.EnclX (inF T (some φ.H) slow out x).1 (inF T (some φ.H) slow out x).2 (arccos (F32.val x)) := by
  obtain ⟨aw, W, e, -, ⟨fy, hy⟩⟩ := ker_fast hφ hM h slow out hr (some φ.H)
  obtain ⟨hx, -, x1, x2⟩ := fast_range hr
  obtain ⟨hv, -, -⟩ := Row.word_ext hx rfl (by omega)
  obtain ⟨-, -, -, -, -, -, hu⟩ := arg_spec hr.1 hr.2
  rw [← hv] at hu
  rw [e]
  have h0 := Real.arccos_nonneg (F32.val x)
  refine nbrSel32_enclX (ends_encl fy ?_ ?_ hy) hs
  · rw [abs_of_nonneg h0]
    have c := Real.one_sub_sq_div_two_le_cos (x := arccos (F32.val x))
    rw [Real.cos_arccos (by linarith only [(abs_lt.1 x2).1]) (abs_lt.1 x2).2.le] at c
    refine le_of_sq_le_sq ?_ h0
    have := le_abs_self (F32.val x)
    norm_num at hu ⊢
    linarith only [c, hu, this]
  · rw [abs_of_nonneg h0]; exact (Real.arccos_le_pi _).trans Real.pi_le_four

end

/-- **`asinf_in` with the fast path**, given a slow path and a program off it that
enclose. -/
theorem asinIn_spec {φ : Fam} (hφ : φ.OK 1) (hM : φ.M = 49) {T : List (BitVec 64)} {Xs : List Cert}
    (h : ∀ i < 96, rowOK φ T Xs i = true) (hT : T.length = 1024) {slow : Fn1I} (hS : AsinSpec32In slow.run)
    {out : Exp [.u32, .f32] (.tup [.f32, .f32])} {outF : Binary32 → Binary32 × Binary32}
    (ho : ∀ x, out.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (wordOf x &&& 0x7fffffff#32) (.cons x .nil)) = ((outF x).1, (outF x).2, ()))
    (hO : AsinSpec32In outF) (cold name : String) : AsinSpec32In (inFn T none slow out cold name).run := by
  rw [show (inFn T none slow out cold name).run = inF T none slow.run outF from funext (inFn_run hT _ _ ho _ _)]
  have s0 := hS.1
  obtain ⟨s1, s2, s3⟩ := hO
  refine ⟨fun x hx h1 => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · by_cases hr : 0x3c800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000
    · exact asin_encl hφ hM h _ _ hr (s0 x hx h1)
    · rw [inF_out _ _ _ _ hr]; exact s1 x hx h1
  · rw [inF_out _ _ _ _ fun hr => hx (by obtain ⟨a, -, -, b⟩ := fast_range hr; exact ⟨a, b.le⟩)]
    exact s2 x hx
  · rw [inF_out _ _ _ _ fun hr => (fast_range hr).2.1 h0]; exact s3 x hx h0

/-- **`acosf_in` with the fast path**, given a slow path and a program off it that
enclose. -/
theorem acosIn_spec {φ : Fam} (hφ : φ.OK 1) (hM : φ.M = 49) {T : List (BitVec 64)} {Xs : List Cert}
    (h : ∀ i < 96, rowOK φ T Xs i = true) (hT : T.length = 1024) {slow : Fn1I} (hS : AcosSpec32In slow.run)
    {out : Exp [.u32, .f32] (.tup [.f32, .f32])} {outF : Binary32 → Binary32 × Binary32}
    (ho : ∀ x, out.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (wordOf x &&& 0x7fffffff#32) (.cons x .nil)) = ((outF x).1, (outF x).2, ()))
    (hO : AcosSpec32In outF) (cold name : String) : AcosSpec32In (inFn T (some φ.H) slow out cold name).run := by
  rw [show (inFn T (some φ.H) slow out cold name).run = inF T (some φ.H) slow.run outF from
    funext (inFn_run hT _ _ ho _ _)]
  have s0 := hS.1
  obtain ⟨s1, s2⟩ := hO
  refine ⟨fun x hx h1 => ?_, fun x hx => ?_⟩
  · by_cases hr : 0x3c800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000
    · exact acos_encl hφ hM h _ _ hr (s0 x hx h1)
    · rw [inF_out _ _ _ _ hr]; exact s1 x hx h1
  · rw [inF_out _ _ _ _ fun hr => hx (by obtain ⟨a, -, -, b⟩ := fast_range hr; exact ⟨a, b.le⟩)]
    exact s2 x hx

end Mathri.Atan.ArcRow
