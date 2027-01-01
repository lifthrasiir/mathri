/-
The two ends of the binary64 `atan`, `|x| < 2^-27` and `2^54 ≤ |x|`, where the result is `x` or `±RN(π/2)`, with no branch
between them (`endsIR`), in front of a program that takes the rest. On inputs of every magnitude almost all are there, and
which end an input is in is not predictable.
-/
module

public import Mathri.Atan.F64.Fn

@[expose] public section

namespace Mathri.Atan

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The ends, and `rest` for `2^-27 ≤ |x| < 2^54`. -/
def endsF (rest : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if (absW x - 0x3e40000000000000#64).toNat < (0x0510000000000000#64).toNat then rest x
  else if (absW x).toNat < (0x7ff0000000000001#64).toNat then
    if (absW x).toNat < (0x3e40000000000000#64).toNat then x else a64Sgn (d64 wPI2h) x
  else d64 wNaN64

/-- `endsF` on `[ax, ux, x]`, the words of `|x|` and `x`; with `fl` the small results raise the underflow flag. -/
def endsIR (fl : Bool) (rest : Exp [.u64, .u64, .f64] .f64) : Exp [.u64, .u64, .f64] .f64 :=
  .ite (.expect (.ult (.isub (v# 0) (.word 0x3e40000000000000#64)) (.word 0x0510000000000000#64)) false) rest
    (.ite (.expect (.ult (v# 0) (.word 0x7ff0000000000001#64)) true)
      (.note (.rem "|x| < 2^-27 gives x, |x| >= 2^54 gives +-pi/2.") <|
       .let_ "p" (a64SgnIR (.f64 wPI2h) (v# 1))
      (.let_ "e" (.ite (.ult (v# 1) (.word 0x3e40000000000000#64)) (v# 3) (v# 0))
        (if fl then .flag .underflow (v# 0) (v# 0) else v# 0)))
      (.ofBits64 (.word 0x7ff8000000000000#64)))

theorem endsIR_eval (fl : Bool) (rest : Exp [.u64, .u64, .f64] .f64) {g : Binary64 → Binary64} (x : Binary64)
    (h : rest.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons (absW x) (.cons (bits64 x) (.cons x .nil))) = g x) :
    (endsIR fl rest).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons (absW x) (.cons (bits64 x) (.cons x .nil))) =
      endsF g x := by
  unfold endsF
  rw [← h]
  cases fl <;> simp only [endsIR, a64SgnIR, Exp.evalP, Env.get, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte] <;> rfl

/-- On a program that has these values at the ends, `endsF` changes nothing. -/
theorem endsF_eq {g M : Binary64 → Binary64} (h : ∀ x, g x =
    if (absW x).toNat < 0x7ff0000000000001 then
      if (absW x).toNat < 0x4350000000000000 then
        if (absW x).toNat < 0x3e40000000000000 then x else M x
      else a64Sgn (d64 wPI2h) x
    else d64 wNaN64) : endsF g = g := by
  funext x
  unfold endsF
  have e1 : (0x0510000000000000#64).toNat = 0x0510000000000000 := rfl
  have e2 : (0x7ff0000000000001#64).toNat = 0x7ff0000000000001 := rfl
  have e3 : (0x3e40000000000000#64).toNat = 0x3e40000000000000 := rfl
  have hl := (absW x).isLt
  split_ifs with h1 h2 h3
  · rfl
  · rw [e2] at h2; rw [e3] at h3
    rw [h, ite_eq_left h2, ite_eq_left (h3.trans (by norm_num)), ite_eq_left h3]
  · rw [BitVec.toNat_sub, e1, e3] at h1
    rw [e2] at h2; rw [e3] at h3
    rw [h, ite_eq_left h2, ite_eq_right (by omega)]
  · rw [e2] at h2
    rw [h, ite_eq_right h2]

end Mathri.Atan
