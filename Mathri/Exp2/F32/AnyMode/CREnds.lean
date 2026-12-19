/-
A correctly rounded binary32 program inside the shell of the faithful programs of every mode
(`e2FGW`): the family's ends first, then the program (`e2IRGC`). A program correctly rounded in a
directed mode may differ from the family's ends (`MAX` for an overflow in round-down, the least
subnormal for an underflow in round-up); inside this shell it keeps the promise of `p0` of the
`exp` families in every mode, which makes it a fallback outside round-to-nearest
(`Mathri.AltMode32`) for programs of the same family (`e2FnGC`):

    |x| < fw (word):  body(x)                 far from the ends: one test on the hot path
    x finite:         x ≥ hi → +∞,  x < lo → +0,  otherwise body(x)
    x non-finite:     +∞ → +∞, -∞ → +0, NaN → NaN

The body is a C function of its own, printed once. `e2FnGC_runM`: the program in a mode `m`. `isRound_err_ulp`: a
rounding in any direction of `v ∈ [0, MAX]` is a finite binary32 within one ulp of it.
-/
module

public import Mathri.Exp2.F32.AnyMode.Fn
public import Mathri.F32.Directed
import Mathri.F32.RoundUlp

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The shell of `e2FGW` around a binary32 program `body` of `x`. -/
def e2IRGC (hi lo : Nat) (body : Exp [.f32] .f32) : Exp [.f32] .f32 :=
  .ite (.ult (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
    (.ite (.lt (v# 0) (.f32 hi))
      (.ite (.lt (v# 0) (.f32 lo)) (.flag .underflow (.f32 1) (.f32 0)) body)
      (.flag .overflow (.f32 0x7f000000) (.ofBits (.word 0x7f800000#32))))
    (.ite (.eq (.bits (v# 0)) (.word 0x7f800000#32))
      (.ofBits (.word 0x7f800000#32))
      (.ite (.eq (.bits (v# 0)) (.word 0xff800000#32)) (.f32 0)
        (.ofBits (.word 0x7fc00000#32))))

/-- The function `name` running `f`'s program (printed once, as the C function `fname`) on
`|x|` below the word `fw`, where the caller knows it keeps the family's ends, and inside the
shell elsewhere. -/
def e2FnGC (fw hi lo : Nat) (f : Fn1) (fname name : String) : Fn1 :=
  let c : Exp [.f32] .f32 := .call (ps := [.f32]) fname .hot f.body (.tcons (v# 0) .tnil)
  ⟨name, .ite (.ult (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 fw))) c
    (e2IRGC hi lo c)⟩

theorem e2FnGC_runM (m : Mode) (fw hi lo : Nat) (f : Fn1) (fname name : String) (x : Binary32) :
    (e2FnGC fw hi lo f fname name).runM m x =
      if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
          (BitVec.ofNat 32 fw).toNat
      then f.runM m x else e2FGW hi lo (f.runM m) x := by
  unfold e2FnGC Fn1.runM e2IRGC
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  rfl

/-- A rounding in any direction of `v ∈ [0, MAX]` is a finite binary32 within one ulp of `v`. -/
theorem isRound_err_ulp {m : Mode} {v : ℝ} {y : Binary32} (h : F32.IsRound m v y) (h0 : 0 ≤ v)
    (hv : v ≤ F32.maxR) : F32.Fin32 y ∧ |F32.val y - v| ≤ F32.ulp v := by
  have hM : Model.roundAt F32.fmt F32.maxR m = F32.maxR := by
    rw [F32.maxR, F32.posMax_eq]
    exact Model.roundAt_of_genericFormat F32.fmt
      ((F32.onGrid_iff _).2 ⟨16777215, 104, by norm_num, by norm_num, by norm_num⟩) _
  have hz : Model.roundAt F32.fmt (0 : ℝ) m = 0 :=
    Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 ⟨0, 0, by norm_num, by norm_num,
      by norm_num⟩) _
  have h1 : Model.roundAt F32.fmt v m ≤ F32.maxR := hM ▸ Model.roundAt_mono F32.fmt hv m
  have h2 : 0 ≤ Model.roundAt F32.fmt v m := hz ▸ Model.roundAt_mono F32.fmt h0 m
  unfold F32.IsRound at h
  rw [ite_eq_left (by rw [abs_of_nonneg h2]; exact h1)] at h
  obtain ⟨hf, hy, -⟩ := h
  exact ⟨hf, by rw [hy]; exact F32.roundAt_err_ulp m v⟩

end Mathri.Exp2
