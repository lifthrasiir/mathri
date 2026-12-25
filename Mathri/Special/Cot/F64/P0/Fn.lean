/-
The faithful binary64 `cot`, `csc` and `sec` (`Mathri.Special.Cot.Kind`), without FMA (`ndFn`):

    ax = bits(x) & 0x7fff…
    ax not finite                   NaN
    |x| ≤ 2^-1024, cot, csc         ±∞ (the pole at ±0, and the overflow)
    |x| < 2^-27                     1/x for cot, csc; 1 for sec
    |x| < 64                        the kernel after Cody–Waite (`Mathri.NoFma.nfCWF`)
    otherwise                       the kernel after Payne–Hanek on |x| (`nfPHR`), negated for x < 0
                                    where the function is odd
-/
module

public import Mathri.Special.Cot.F64.P0.Ker
public import Mathri.Sin.F64.NoFma.FnCW
public import Mathri.Cos.F64.NoFma

@[expose] public section

namespace Mathri.Special.Cot

open Mathri.Sin Mathri.Cos Mathri.NoFma Mathri.IR Mathri.F64 FloatLib.Floats

/-- `|x| < 2^-27`. -/
def tiny64 (k : Kind) (x : Binary64) (ax : BitVec 64) (neg : Bool) : Binary64 :=
  if k.odd = true then
    if ax.toNat < (0x0004000000000001#64).toNat then
      if neg = true then ExecFloat.Binary.ofNatBits (0xfff0000000000000#64).toNat
      else ExecFloat.Binary.ofNatBits (0x7ff0000000000000#64).toNat
    else ExecFloat.Binary.ofNatBits w1 / x
  else ExecFloat.Binary.ofNatBits w1

/-- The word whose sign the program reads: that of `x`, or of `|x|` for the even `sec`. -/
def signWord (k : Kind) (x : Binary64) : BitVec 64 :=
  if k.odd = true then BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  else BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64

/-- The model. -/
def ndG (k : Kind) (cw : Binary64 → Binary64 × Binary64 × Binary64)
    (ker : BitVec 32 → Binary64 → Binary64 → Binary64) (x : Binary64) : Binary64 :=
  let ax := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64
  let ux := signWord k x
  if ax.toNat < (0x7ff0000000000000#64).toNat then
    if ax.toNat < (0x3e40000000000000#64).toNat then
      tiny64 k x ax (!decide (ux.toNat < (0x8000000000000000#64).toNat))
    else if ax.toNat < (0x4050000000000000#64).toNat then
      ker ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (cw x).1)).setWidth 32) (cw x).2.1 (cw x).2.2
    else if ux.toNat < (0x8000000000000000#64).toNat then
      ker (nfPHR x).1 (nfPHR x).2.1 (nfPHR x).2.2
    else -ker (nfPHR x).1 (nfPHR x).2.1 (nfPHR x).2.2
  else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat

/-- `±∞` with the sign of the word at `ux`, in the context `[ax, ux, x]`. -/
def infIR : Exp [.u64, .u64, .f64] .f64 :=
  .ite (.ult (v# 1) (.word 0x8000000000000000#64)) (.ofBits64 (.word 0x7ff0000000000000#64))
    (.ofBits64 (.word 0xfff0000000000000#64))

/-- `|x| < 2^-27`, in the context `[ax, ux, x]`. -/
def tiny64IR (k : Kind) : Exp [.u64, .u64, .f64] .f64 :=
  if k.odd = true then
    .ite (.ult (v# 0) (.word 0x0004000000000001#64))
      (.ite (.eq (v# 0) (.word 0#64)) (.flag .divByZero (.ofBits (.word 0#32)) infIR)
        (.flag .overflow (.ofBits (.word 0#32)) infIR))
      (.div64 (.f64 w1) (v# 2))
  else .f64 w1

private theorem tiny64IR_eval (k : Kind) (ax ux : BitVec 64) (x : Binary64) :
    (tiny64IR k).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons ax (.cons ux (.cons x .nil))) =
      tiny64 k x ax (!decide (ux.toNat < (0x8000000000000000#64).toNat)) := by
  unfold tiny64IR tiny64 infIR
  by_cases h : k.odd = true
  · rw [ite_eq_left h, ite_eq_left h]
    simp only [Exp.evalP, Env.get, decide_eq_true_eq, ite_self]
    by_cases h2 : ux.toNat < (0x8000000000000000#64).toNat
    · simp only [h2, decide_true, Bool.not_true, ite_true, Bool.false_eq_true, ite_false]
    · simp only [h2, decide_false, Bool.not_false, ite_true, ite_false]
  · rw [ite_eq_right h, ite_eq_right h]
    simp only [Exp.evalP]

/-- The program, for a Cody–Waite program (with its kernel) and a kernel program. -/
def ndFn (k : Kind) (cwIR : Exp [.u64, .u64, .f64] .f64)
    (kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64) (name : String) : Fn1D :=
  ⟨name, .let_ "" (if k.odd = true then .bits64 (v# 0)
      else .and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))
    (.let_ "" (if k.odd = true then .and (v# 0) (.word 0x7fffffffffffffff#64) else v# 0)
      (.ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
        (.ite (.ult (v# 0) (.word 0x3e40000000000000#64)) (tiny64IR k)
          (.ite (.ult (v# 0) (.word 0x4050000000000000#64)) cwIR (nfPHIR kerIR)))
        (.flag .invalid (v# 2) (.ofBits64 (.word 0x7ff8000000000000#64)))))⟩

/-- **The program is the model.** -/
theorem ndFn_run (k : Kind) {cwIR : Exp [.u64, .u64, .f64] .f64}
    {kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64}
    {cw : Binary64 → Binary64 × Binary64 × Binary64} {ker : BitVec 32 → Binary64 → Binary64 → Binary64}
    (hc : D1CWIR cwIR cw ker) (hk : D1KerIR kerIR ker) (name : String) (x : Binary64) :
    (ndFn k cwIR kerIR name).run x = ndG k cw ker x := by
  unfold ndFn Fn1D.run Exp.eval ndG signWord
  dsimp only
  by_cases h : k.odd = true
  · simp only [h, ite_true, Exp.evalP, Env.get, tiny64IR_eval, nfPHIR_eval_ux hk, decide_eq_true_eq]
    rw [hc]
  · simp only [h, Bool.false_eq_true, ite_false, Exp.evalP, Env.get, tiny64IR_eval, nfPHIR_eval_ux hk,
      decide_eq_true_eq]
    rw [hc]

end Mathri.Special.Cot
