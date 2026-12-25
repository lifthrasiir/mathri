/-
A binary32 interval program with a fast path in round-to-nearest: a kernel in binary64 of relative
error `2^-49` or less, as `_cr` has in front (`Mathri.FastM.fastFn`), and the binary32 neighbour test
(`Mathri.F32.nbrF32IR`):

    if the mode is to nearest and lo ≤ |x| < hi
      y = K(x);  w = a little less than half a binary32 unit of y
      [(float)(y - w), (float)(y + w)] if they are neighbours, else slow(x)
    else slow(x)

`slow` is an interval program for every rounding mode (`fastInFn_spec`). It is called cold where the
test fails, about one input in `2^23` besides the exact values, and is in place in the other modes: a
cold call there would run the SPMD versions lane by lane.
-/
module

public import Mathri.Exp2.F32.CR.FastM
public import Mathri.F32.NbrIR
public import Mathri.IR.Cold
public import Mathri.IR.ModeIn
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.FastM

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (nbrF32 nbrF32IR nbrSel32 nbrF32IR_eval nbrSel32_enclX nbr_enclX32)

set_option exponentiation.threshold 2000

/-- `24·2^52 + δ·2^53` for `δ = 2^-23`. -/
def wNbr32 : BitVec 64 := 0x0180000040000000#64

/-- The model in round-to-nearest. -/
def fastInF (R : Range) (K : Binary32 → Binary64) (slow : Binary32 → Binary32 × Binary32)
    (x : Binary32) : Binary32 × Binary32 :=
  if R.mag (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) then
    nbrSel32 (nbrF32 wNbr32 (K x)) (slow x)
  else slow x

/-- The program; the kernel `ker` in the context `[ux, x]`. The mask of the range is not used. -/
def fastInFn (R : Range) (ker : Exp [.u32, .f32] .f64) (slow : Fn1I) (slowName name : String) :
    Fn1I :=
  ⟨name, .ite .isRn
    (.let_ (.bits (v# 0))
      (.ite (.expect (.ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 R.lo)))
          (.word (BitVec.ofNat 32 (R.hi - R.lo)))) true)
        -- y: [y, ux, x]
        (.let_ ker (nbrF32IR wNbr32 .zero (slow.cold slowName (v# 5))))
        (slow.cold slowName (v# 1))))
    slow.body⟩

-- The linter misses that `rfl` closes the goals `simp_all` leaves.
set_option linter.unusedTactic false in
private theorem evalM_nearest' (pool : Nat → Binary32) {Γ : List Ty} {t : Ty} (e : Exp Γ t)
    (ρ : Env Γ) : e.evalM .nearest pool ρ = e.evalP pool ρ := by
  induction e with
  | _ => simp_all [Exp.evalM, Exp.evalP] <;> rfl

theorem fastInFn_run (R : Range) {ker : Exp [.u32, .f32] .f64} {K : Binary32 → Binary64}
    (hK : ∀ ux x, ker.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons ux (.cons x .nil)) = K x) (slow : Fn1I) (slowName name : String) (x : Binary32) :
    (fastInFn R ker slow slowName name).run x = fastInF R K slow.run x := by
  have hK' := fun ux x => (evalM_nearest' _ ker (.cons ux (.cons x .nil))).symm.trans (hK ux x)
  unfold fastInFn fastInF Range.mag Fn1I.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, ite_true]
  split_ifs
  · rw [nbrF32IR_eval (z := slow.run x) wNbr32 _ _ (fun a b c => rfl)]
    simp only [Env.get, hK']
    rfl
  · rfl

/-- In the other modes the program is `slow`. -/
theorem fastInFn_runM (R : Range) (ker : Exp [.u32, .f32] .f64) (slow : Fn1I)
    (slowName name : String) {m : Mode} (hm : m ≠ .nearest) :
    (fastInFn R ker slow slowName name).runM m = slow.runM m := by
  funext x
  simp only [Fn1I.runM, fastInFn, Fn1I.cold, Exp.evalM, hm, decide_false]; rfl

/-- `2^t` for `t ≥ -124.08`, in the form `fastIn_ker` takes. -/
theorem low125 {t : ℝ} (h : -(12408 / 100) ≤ t) : 101 / 100 * (2 : ℝ) ^ (-125 : ℤ) ≤ (2 : ℝ) ^ t := by
  have h1 : (2 : ℝ) ^ (((-125 : ℤ) : ℝ) + 1 / 2) ≤ 2 ^ t :=
    Mathri.Real.two_rpow_le (by push_cast; linarith only [h])
  rw [Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_int] at h1
  have h2 : 101 / 100 ≤ (2 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le (by norm_num)
  have h0 := two_zpow_pos (-125)
  nlinarith only [h1, h2, h0]

/-- The hypothesis of `fastInFn_spec` from a bound relative to the exact value. -/
theorem fastIn_ker {y : Binary64} {Y : ℝ} (fy : Fin64 y) (h : |val y - Y| ≤ 9 / 2 ^ 52 * Y)
    (h1 : 101 / 100 * (2 : ℝ) ^ (-125 : ℤ) ≤ Y) (h2 : Y ≤ 2 ^ (126 : ℤ)) :
    Fin64 y ∧ (2 : ℝ) ^ (-125 : ℤ) ≤ |val y| ∧ |val y| ≤ 3 * 2 ^ (126 : ℤ) ∧
      |val y - Y| ≤ 10 / 2 ^ 52 * |val y| := by
  have h0 : (0 : ℝ) < 2 ^ (-125 : ℤ) := two_zpow_pos _
  obtain ⟨a, b⟩ := abs_le.1 h
  generalize (2 : ℝ) ^ (-125 : ℤ) = p at h0 h1 ⊢
  have hY : 0 < Y := by linarith only [h0, h1]
  have hy : 0 < val y := by linarith only [a, hY]
  rw [abs_of_pos hy]
  exact ⟨fy, by linarith only [a, hY, h1], by linarith only [b, h2, hY],
    h.trans (by linarith only [a, hY])⟩

/-- **The program in every mode**: `slow`'s ends off the fast path and in the other modes, and in
round-to-nearest on the fast path a strict enclosure of `Y x`, for a kernel within `10·2^-52·|y|` of it
there. -/
theorem fastInFn_spec {R : Range} (hR : R.ok) {ker : Exp [.u32, .f32] .f64}
    {K : Binary32 → Binary64} (hK : ∀ ux x, ker.evalM .nearest
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = K x)
    {slow : Fn1I} {Y : Binary32 → ℝ}
    (hin : ∀ m x, F32.Fin32 x → F32.EnclX (slow.runM m x).1 (slow.runM m x).2 (Y x))
    (hfast : ∀ x : Binary32, F32.Fin32 x → F32.wordAbs32 R.lo ≤ |F32.val x| →
      |F32.val x| < F32.wordAbs32 R.hi → Fin64 (K x) ∧ (2 : ℝ) ^ (-125 : ℤ) ≤ |val (K x)| ∧
        |val (K x)| ≤ 3 * 2 ^ (126 : ℤ) ∧ |val (K x) - Y x| ≤ 10 / 2 ^ 52 * |val (K x)|)
    (slowName name : String) (m : Mode) :
    (∀ x, F32.Fin32 x → F32.EnclX ((fastInFn R ker slow slowName name).runM m x).1
      ((fastInFn R ker slow slowName name).runM m x).2 (Y x)) ∧
    (∀ x, ¬ F32.Fin32 x → (fastInFn R ker slow slowName name).runM m x = slow.runM m x) := by
  by_cases hm : m = .nearest
  · subst hm
    rw [Fn1I.runM_nearest]
    have hin' := hin .nearest
    rw [Fn1I.runM_nearest] at hin' ⊢
    obtain ⟨r1, r2, r3⟩ := hR
    have hmag : ∀ x : Binary32, R.mag (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) →
        R.lo ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 31 < R.hi := by
      intro x h
      unfold Range.mag at h
      rw [BitVec.toNat_sub, F32.word_abs_toNat _ (F32.bits32_lt x)] at h
      simp only [BitVec.toNat_ofNat] at h
      omega
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rw [fastInFn_run R hK]
      unfold fastInF
      split_ifs with h
      · obtain ⟨a, b⟩ := hmag x h
        obtain ⟨fy, y1, y2, hV⟩ := hfast x hx (by
          obtain ⟨-, c2, c3⟩ := F32.word_cmp32 hx r1
          rcases a.eq_or_lt with h | h
          · exact (c2 h.symm).ge
          · exact (c3 h).le) ((F32.word_cmp32 hx (r1.trans r2.le)).1 b)
        exact nbrSel32_enclX (nbr_enclX32 (D := 2 ^ 30) (by decide) (by norm_num) (by norm_num) fy y1 y2
          hV (by norm_num)) (hin' x hx)
      · exact hin' x hx
    · rw [fastInFn_run R hK]
      unfold fastInF
      rw [ite_eq_right (fun h => hx (F32.fin_of_magword ((hmag x h).2.trans_le r3)))]
  · rw [fastInFn_runM R ker slow slowName name hm]
    exact ⟨fun x hx => hin m x hx, fun x _ => rfl⟩

end Mathri.FastM
