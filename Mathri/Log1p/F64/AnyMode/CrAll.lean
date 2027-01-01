/-
The fast path of the binary64 `mathri_log1p_cr`, `mathri_log2p1_cr` and `mathri_log10p1_cr` with FMA
in the directed modes on all normal results (`crAllFn`): the kernel of `Mathri.Log1p.AnyMode.lpFn` for
`2^-56 ≤ |x| < 2^1000`, and where it does not reach the arms of the program without FMA
(`Mathri.Log1p.AnyMode.NoFma.crFn`): `tinyCrIR` below, `bigIR` above. Half of the binary64 numbers
are below `2^-56`, and there the interval version costs two changes of the mode.
-/
module

public import Mathri.Log1p.F64.AnyMode.Main
public import Mathri.Log1p.F64.AnyMode.NoFma.Fn
public import Mathri.Log1p.F64.AnyMode.NoFma.Spec
import Mathri.Log1p.F64.AnyMode.NoFma.Main

@[expose] public section

namespace Mathri.Log1p.AnyMode

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Log1p.AnyMode.NoFma (LPN LPNOK AxLt tinyCrIR bigIR crEndIR crFn crFn_spec)

/-- `cr`: rounded in the mode, or NaN; `A` the kernel with FMA, `N` the arms without. -/
def crAllFn (A : LPArgs) (N : LPN) (name : String) : Fn1D :=
  ⟨name, .note (.rem "In the current rounding mode; NaN (undecided) on x <= -1 and where the test fails.") <|
    .ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wLpTiny))
      (tinyCrIR N)
      (.ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wLpSmall))
        (lpSmallIR A)
        (.ite (.expect (.ult (.bits64 (v# 0)) (.word 0xbff0000000000000#64)) true)
          (.ite (.expect (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wLpBig)) true)
            (lpBigIR A)
            (bigIR N id (crEndIR N)))
          (.ofBits64 (.word 0x7ff8000000000000#64))))⟩

private theorem ite_ax (m : Mode) (pool : Nat → Binary32) (x : Binary64) (w : BitVec 64) (a b : Exp [.f64] .f64) :
    (Exp.ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word w)) a b).evalM m pool
      (.cons x .nil) = if AxLt x w then a.evalM m pool (.cons x .nil) else b.evalM m pool (.cons x .nil) := by
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]; rfl

private theorem ite_axE (m : Mode) (pool : Nat → Binary32) (x : Binary64) (w : BitVec 64) (a b : Exp [.f64] .f64) :
    (Exp.ite (.expect (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word w)) true) a b).evalM m
      pool (.cons x .nil) = if AxLt x w then a.evalM m pool (.cons x .nil) else b.evalM m pool (.cons x .nil) := by
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]; rfl

private theorem ite_ux (m : Mode) (pool : Nat → Binary32) (x : Binary64) (w : BitVec 64) (a b : Exp [.f64] .f64) :
    (Exp.ite (.ult (.bits64 (v# 0)) (.word w)) a b).evalM m pool (.cons x .nil) =
      if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < w.toNat then a.evalM m pool (.cons x .nil)
        else b.evalM m pool (.cons x .nil) := by
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]

private theorem ite_uxE (m : Mode) (pool : Nat → Binary32) (x : Binary64) (w : BitVec 64) (a b : Exp [.f64] .f64) :
    (Exp.ite (.expect (.ult (.bits64 (v# 0)) (.word w)) true) a b).evalM m pool (.cons x .nil) =
      if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < w.toNat then a.evalM m pool (.cons x .nil)
        else b.evalM m pool (.cons x .nil) := by
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]

private theorem note_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} {t : Ty} (k : Note) (a : Exp Γ t)
    (ρ : Env Γ) : (Exp.note k a).evalM m pool ρ = a.evalM m pool ρ := by rw [Exp.evalM]

private theorem nan_evalM (m : Mode) (pool : Nat → Binary32) (ρ : Env [.f64]) :
    (Exp.ofBits64 (.word 0x7ff8000000000000#64) : Exp [.f64] .f64).evalM m pool ρ = altNaN64 := by
  simp only [Exp.evalM]; rfl

/-- In the kernel's range the program is `lpFn`, or undecided on `x ≤ -1`; elsewhere it is `crFn`. -/
private theorem crAll_run (A : LPArgs) (N : LPN) (m : Mode) (name : String) (x : Binary64) :
    (¬ AxLt x wLpTiny → AxLt x wLpBig → (crAllFn A N name).runM m x = altNaN64 ∨
      (crAllFn A N name).runM m x = (lpFn A name).runM m x) ∧
    ((AxLt x wLpTiny ∨ ¬ AxLt x wLpBig) →
      (crAllFn A N name).runM m x = (crFn N name).runM m x) := by
  have le : AxLt x wLpSmall → AxLt x wLpBig := fun h =>
    lt_trans (show _ < wLpSmall.toNat from h) (by decide +kernel)
  unfold Fn1D.runM crAllFn lpFn crFn
  dsimp only
  generalize (fun w => ExecFloat.Binary.ofNatBits w : Nat → Binary32) = pool
  rw [note_evalM, note_evalM, note_evalM, ite_ax, ite_ax, ite_ax, ite_ax, ite_ax, ite_ax, ite_uxE, ite_uxE, ite_ux,
    ite_axE, nan_evalM]
  constructor
  · intro h1 h2
    rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left h2]
    split_ifs
    · exact .inr rfl
    · exact .inr rfl
    exact .inl rfl
  · rintro (h | h)
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right (mt le h), ite_eq_right (mt le h), ite_eq_right h]

/-- **NaN or rounded in the mode**, on every finite `x` whose tiny arm is. -/
theorem crAllFn_spec {A : LPArgs} {N : LPN} {L : ℝ} (hA : LPOK A L) (hcr : A.cr = true) (hN : LPNOK N L) (m : Mode)
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) (name : String) {x : Binary64} (hx : Fin64 x)
    (ht : AxLt x wLpTiny → (tinyCrIR N).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
        altNaN64 ∨ IsRound m (Real.log (1 + val x) / L)
          ((tinyCrIR N).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil))) :
    (crAllFn A N name).runM m x = altNaN64 ∨
      IsRound m (Real.log (1 + val x) / L) ((crAllFn A N name).runM m x) := by
  obtain ⟨k1, k2⟩ := crAll_run A N m name x
  by_cases a : AxLt x wLpTiny
  · rw [k2 (.inl a)]; exact crFn_spec hN m name hx ht
  by_cases b : AxLt x wLpBig
  · rcases k1 a b with e | e
    · exact .inl e
    · rw [e, lpFn_runM]
      exact lpF_cr m hm hA hcr hx (lp_bound b).2 a
  · rw [k2 (.inr b)]; exact crFn_spec hN m name hx ht

end Mathri.Log1p.AnyMode
