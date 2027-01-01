/-
The table kernels of the binary32 exponentials in the caller's rounding mode, in front of a program that
keeps the family's promise in every mode (`slow`, printed in place):

    lo ≤ |x| < hi (words, one unsigned comparison):   the kernel
    otherwise:                                        slow(x)

`slow` has the ends of the family, so that the whole program needs neither a rounding-mode guard nor another
program outside round-to-nearest. `tabAnyFn` takes a binary64 kernel, rounded to binary32
(`Mathri.FastM.branchIR`), `tab32Fn` a binary32 one. `tabAnyFn_cases`, `tab32Fn_cases`: the result is that of
`slow`, or that of the kernel on an input of its range.
-/
module

public import Mathri.Exp2.F32.CR.FastM
import Mathri.F32.Word
import Mathri.F32.Class

@[expose] public section

namespace Mathri.FastM

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `slow` in place, as the C function `sname`, `x` in `v# 1`. -/
def restIR (slow : Fn1) (sname : String) : Exp [.u32, .f32] .f32 :=
  .call (ps := [.f32]) (params := ["x"]) sname .hot slow.body (.tcons (v# 1) .tnil)

/-- The program of a binary64 kernel. -/
def tabAnyFn (R : Range) (ker : Exp [.u32, .f32] .f64) (slow : Fn1) (sname name : String) : Fn1 :=
  ⟨name, .let_ "ux" (.bits (v# 0)) (branchIR R ker (restIR slow sname))⟩

/-- The program of a binary32 kernel. -/
def tab32Fn (lo hi : ℕ) (ker : Exp [.u32, .f32] .f32) (slow : Fn1) (sname name : String) : Fn1 :=
  ⟨name, .let_ "ux" (.bits (v# 0)) <|
    .note (.rem "One test on |x| for the kernel, which holds in every rounding mode.") <|
    .ite (.expect (.ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 lo)))
      (.word (BitVec.ofNat 32 (hi - lo)))) true) ker (restIR slow sname)⟩

/-- The program is the model of `fastFn`. -/
theorem tabAnyFn_runM (m : Mode) (R : Range) {ker : Exp [.u32, .f32] .f64} {K : Binary32 → Binary64}
    (hK : ∀ ux x, ker.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = K x)
    (slow : Fn1) (sname name : String) (x : Binary32) :
    (tabAnyFn R ker slow sname name).runM m x = fastF R K (slow.runM m) m x :=
  branchIR_evalM m R hK (restIR slow sname) x rfl

/-- It is `fastFn`, whose slow path is a cold call, lane by lane in SPMD code. -/
theorem tabAnyFn_eq (m : Mode) {R : Range} {ker : Exp [.u32, .f32] .f64} {K : Binary32 → Binary64}
    (hK : ∀ ux x, ker.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = K x)
    (slow : Fn1) (sname name name' : String) :
    (tabAnyFn R ker slow sname name).runM m = (fastFn R ker slow name').runM m :=
  funext fun x => (tabAnyFn_runM m R hK slow sname name x).trans (fastFn_runM m R hK slow name' x).symm

theorem tabAnyFn_cases (m : Mode) {R : Range} (hR : R.ok) {ker : Exp [.u32, .f32] .f64}
    {K : Binary32 → Binary64}
    (hK : ∀ ux x, ker.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = K x)
    (slow : Fn1) (sname name : String) (x : Binary32) :
    (tabAnyFn R ker slow sname name).runM m x = slow.runM m x ∨
      F32.Fin32 x ∧ R.has (ExecFloat.Binary.toNatBits x) = true ∧ F32.wordAbs32 R.lo ≤ |F32.val x| ∧
        |F32.val x| < F32.wordAbs32 R.hi ∧ (tabAnyFn R ker slow sname name).runM m x = rndM m (K x) := by
  have e : (tabAnyFn R ker slow sname name).runM m x = fastF R K (slow.runM m) m x :=
    tabAnyFn_runM m R hK slow sname name x
  rw [e]
  exact fastF_spec (m := m) hR (K := K) (slow := slow.runM m)
    (P := fun x y => y = slow.runM m x ∨ F32.Fin32 x ∧ R.has (ExecFloat.Binary.toNatBits x) = true ∧
      F32.wordAbs32 R.lo ≤ |F32.val x| ∧ |F32.val x| < F32.wordAbs32 R.hi ∧ y = rndM m (K x))
    (fun _ => .inl rfl) (fun _ h1 h2 h3 h4 => .inr ⟨h1, h2, h3, h4, rfl⟩) x

theorem tab32Fn_cases_lo (m : Mode) {lo hi : ℕ} (h1 : 2 ^ 23 ≤ lo) (h2 : lo < hi) (h3 : hi ≤ 0x7f800000)
    {ker : Exp [.u32, .f32] .f32} {K : Binary32 → Binary32}
    (hK : ∀ ux x, ker.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = K x)
    (slow : Fn1) (sname name : String) (x : Binary32) :
    (tab32Fn lo hi ker slow sname name).runM m x = slow.runM m x ∨
      F32.Fin32 x ∧ F32.wordAbs32 lo ≤ |F32.val x| ∧ |F32.val x| < F32.wordAbs32 hi ∧
        (tab32Fn lo hi ker slow sname name).runM m x = K x := by
  have hw := F32.bits32_lt x
  have e : (tab32Fn lo hi ker slow sname name).runM m x =
      if ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) - BitVec.ofNat 32 lo).toNat <
        (BitVec.ofNat 32 (hi - lo)).toNat then K x else slow.runM m x := by
    unfold tab32Fn restIR Fn1.runM
    simp only [Exp.evalM, Env.get, decide_eq_true_eq, hK]
    rfl
  rw [e]
  split_ifs with h
  · rw [BitVec.toNat_sub, F32.word_abs_toNat _ hw] at h
    simp only [BitVec.toNat_ofNat] at h
    have hx : F32.Fin32 x := F32.fin_of_magword (by omega)
    obtain ⟨-, c2, c3⟩ := F32.word_cmp32 hx h1
    have hl : F32.wordAbs32 lo ≤ |F32.val x| := by
      rcases (show lo ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 by omega).eq_or_lt with h' | h'
      · exact (c2 h'.symm).ge
      · exact (c3 h').le
    exact .inr ⟨hx, hl, (F32.word_cmp32 hx (h1.trans h2.le)).1 (by omega), rfl⟩
  · exact .inl rfl

theorem tab32Fn_cases (m : Mode) {lo hi : ℕ} (h1 : 2 ^ 23 ≤ lo) (h2 : lo < hi) (h3 : hi ≤ 0x7f800000)
    {ker : Exp [.u32, .f32] .f32} {K : Binary32 → Binary32}
    (hK : ∀ ux x, ker.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = K x)
    (slow : Fn1) (sname name : String) (x : Binary32) :
    (tab32Fn lo hi ker slow sname name).runM m x = slow.runM m x ∨
      F32.Fin32 x ∧ |F32.val x| < F32.wordAbs32 hi ∧
        (tab32Fn lo hi ker slow sname name).runM m x = K x :=
  (tab32Fn_cases_lo m h1 h2 h3 hK slow sname name x).imp id fun h => ⟨h.1, h.2.2⟩

end Mathri.FastM
