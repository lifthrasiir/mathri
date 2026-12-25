/-
The shell of `compoundnf_in` (`cmfGIW`, the program `cmfIRI`): the shell of `compoundnf`
(`Mathri.Compoundn.cmfG`) with both ends, the special values at both and the core's word of
`Mathri.Pow.InN` decoded by `Mathri.Pow.magE` (`(1 + x)^n` is positive).

It is the two shells of `compoundnf` around the lower and the upper end of the core's word
(`cmfGIW_eq`), so the special values of Annex F hold at both ends (`cmfGI_ends`), and on the
domain the ends enclose `(1 + x)^n` strictly (`cmfGI_dom`).
-/
module

public import Mathri.Compoundn.F32.Shell
public import Mathri.Pow.F32.IN.Fn
public import Mathri.Pow.F32.IN.Shell
import Mathri.F32.EndsX

@[expose] public section

namespace Mathri.Compoundn

open Mathri.IR Mathri.Pow FloatLib.Floats
open Mathri.F32 (wordOf Ends32 EnclX)

/-- `compoundnf_in(x, n)` around the core `mag x n`, as its program computes it. -/
def cmfGIW (mag : Binary32 → BitVec 64 → BitVec 32) (x : Binary32) (n : BitVec 64) : Ends32 :=
  let ux := wordOf x
  let nneg := decide ((0x7fffffffffffffff#64).toNat < n.toNat)
  if Mathri.Log2p1.lpDom ux then
    (if decide (ux &&& 0x7fffffff#32 = 0#32) then dupE (ofW32 0x3f800000#32)
    else if decide (n = 0#64) then dupE (ofW32 0x3f800000#32)
    else magE (mag x n) false)
  else if decide (n = 0#64) then
    (if decide ((ux - 0xbf800001#32).toNat < (0x40000000#32).toNat) then dupE (ofW32 0x7fc00000#32)
    else dupE (ofW32 0x3f800000#32))
  else if decide (ux = 0xbf800000#32) then
    (if nneg then dupE (ofW32 0x7f800000#32) else dupE (ofW32 0#32))
  else if decide (ux = 0x7f800000#32) then
    (if nneg then dupE (ofW32 0#32) else dupE (ofW32 0x7f800000#32))
  else dupE (ofW32 0x7fc00000#32)

/-- `compoundnf_in`, in the context `[n, x]`, around the core `mag`. -/
def cmfIRI (mag : ∀ {Γ : List Ty}, Exp Γ .f32 → Exp Γ .u64 → Exp Γ .u32) :
    Exp [.u64, .f32] (.tup [.f32, .f32]) :=
  -- ux: [n, x]
  .note (.rem "Interval compoundn: both ends of (1 + x)^n, with the special cases of C23") <|
  .note (.rem "(Annex F) at both.") <|
  .let_ "ux" (.bits (v# 1))
  -- [ux, n, x]
  (.note (.rem "-1 < x < +inf. x = +-0 or n = 0 gives [1, 1].") <|
   .ite (.ult (v# 0) (.iadd (.word 0x7f800000#32) (.shl (.shr (v# 0) 31) 30)))
    (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0#32))
      (dupIR (.ofBits (.word 0x3f800000#32)))
      (.ite (.eq (v# 1) (.word 0#64)) (dupIR (.ofBits (.word 0x3f800000#32)))
        (magPosIR (mag (v# 2) (v# 1)))))
    (.note (.rem "\nn = 0: 1, but NaN (invalid) for x < -1.") <|
     .ite (.eq (v# 1) (.word 0#64))
      (.ite (.ult (.isub (v# 0) (.word 0xbf800001#32)) (.word 0x40000000#32))
        (.flag .invalid (v# 2) (dupIR (.ofBits (.word 0x7fc00000#32))))
        (dupIR (.ofBits (.word 0x3f800000#32))))
      (.note (.rem "x = -1: +inf with divide-by-zero for n < 0, +0 for n > 0.") <|
       .ite (.eq (v# 0) (.word 0xbf800000#32))
        (.ite (.ult (.word 0x7fffffffffffffff#64) (v# 1))
          (.flag .divByZero (.f32 0) (dupIR (.ofBits (.word 0x7f800000#32))))
          (dupIR (.ofBits (.word 0#32))))
        (.note (.rem "x = +inf: +0 for n < 0, +inf for n > 0. Otherwise x < -1 or NaN: NaN") <|
         .note (.rem "(invalid unless x is NaN).") <|
         .ite (.eq (v# 0) (.word 0x7f800000#32))
          (.ite (.ult (.word 0x7fffffffffffffff#64) (v# 1)) (dupIR (.ofBits (.word 0#32)))
            (dupIR (.ofBits (.word 0x7f800000#32))))
          (.flag .invalid (v# 2) (dupIR (.ofBits (.word 0x7fc00000#32))))))))

theorem cmfIRI_eval {mag : ∀ {Γ : List Ty}, Exp Γ .f32 → Exp Γ .u64 → Exp Γ .u32}
    {magF : Binary32 → BitVec 64 → BitVec 32} (hm : CmMagOK mag magF) (x : Binary32)
    (n : BitVec 64) :
    (cmfIRI mag).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) =
      cmfGIW magF x n := by
  simp only [cmfIRI, dupIR, Exp.evalP, Env.get, hm, magPosIR_eval]
  rfl

/-- **The two shells**: `cmfGIW` is `cmfG` around the lower and the upper end of the core. -/
theorem cmfGIW_eq (mag : Binary32 → BitVec 64 → BitVec 32) (x : Binary32) (n : BitVec 64) :
    cmfGIW mag x n = (cmfG (fun x n => decLo (mag x n)) x n,
      cmfG (fun x n => decHi (mag x n)) x n, ()) := by
  simp only [cmfGIW, cmfG, magE, dupE, Bool.false_eq_true, ite_false]
  split_ifs <;> rfl

/-- **The special values of `compoundnf_in`** at both ends, around any core. -/
theorem cmfGI_ends (mag : Binary32 → BitVec 64 → BitVec 32) :
    CompoundnEnds32 (fun x n => (cmfGIW mag x n).1) ∧
      CompoundnEnds32 (fun x n => (cmfGIW mag x n).2.1) := by
  simp only [cmfGIW_eq]
  exact ⟨cmfG_ends _, cmfG_ends _⟩

/-- **`compoundnf_in` on the domain**, around a core whose word encloses `(1 + x)^n`. -/
theorem cmfGI_dom (mag : Binary32 → BitVec 64 → BitVec 32) {x : Binary32} {n : BitVec 64}
    (hd : CompoundnDom32 x n) (hmag : InN (mag x n).toNat ((1 + F32.val x) ^ n.toInt)) :
    EnclX (cmfGIW mag x n).1 (cmfGIW mag x n).2.1 ((1 + F32.val x) ^ n.toInt) := by
  simp only [cmfGIW_eq]
  rw [cmfG_dom _ hd, cmfG_dom _ hd]
  exact dec_enclX hmag

end Mathri.Compoundn
