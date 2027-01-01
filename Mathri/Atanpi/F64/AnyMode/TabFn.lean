/-
**The binary64 `atanpi_pN` in every rounding mode**: the table step of `atanpi_p0` (`Mathri.Atanpi.ap64W`)
with its last addition left open. With `t` the point of the table `Th + Tl ≈ arctan(t)/π` next to
`a = |x|`,

    z = (a - t)/(a·t + 1),  S = z·z,  Q = fma(S, fma(S, C5, C3), K),  (h, l) = (Th[j], fma(z, Q, Tl[j]))

and from `255` on `z = -1/a` and `(1/2, 0)` for the table. `l` is small against `h`, and so are all its
errors: `Mathri.F64.fixDD` of the pair is faithful. One product by `1/π` and the double-double of
`arctan` are saved against `Mathri.Atanpi.F64.AnyMode.atqF`, which still runs below the table; the two
ends are its own too.
-/
module

public import Mathri.Atanpi.F64.AnyMode.FlatFn
public import Mathri.Atanpi.F64.P0.ZFn

@[expose] public section

namespace Mathri.Atanpi.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Atan Mathri.Atanpi FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option maxRecDepth 20000

/-! ## The Lean models -/

/-- `(n/d)·Q + l` in the mode `m`. -/
noncomputable def atwL (m : Mode) (n d l : Binary64) : Binary64 :=
  let z := ExecFloat.Binary.div n d m
  let S := ExecFloat.Binary.mul z z m
  ExecFloat.Binary.fma z (ExecFloat.Binary.fma S
    (ExecFloat.Binary.fma S (d64 F64.CR.ZData.wC5) (d64 F64.CR.ZData.wC3) m) (d64 wIPh) m) l m

/-- The faithful value of `arctan(a)/π` from `2^-8·(1 + 2^-7)` on. -/
noncomputable def atwK (m : Mode) (Th Tl : List (BitVec 64)) (a : Binary64) : Binary64 :=
  if (bits64 a).toNat < wX255 then
    let t := d64 (a64TW a).toNat
    let j := (a64TW a - BitVec.ofNat 64 wT02) >>> 46
    fixDD m (a64Tab Th j) (atwL m (ExecFloat.Binary.sub a t m)
      (ExecFloat.Binary.fma a t (d64 wOne64) m) (a64Tab Tl j))
  else fixDD m (d64 wHalf64) (atwL m (d64 wMOneW) a (d64 wZero64))

/-- `atwK` at `|x|`, with the sign of `x`. -/
noncomputable def atwS (m : Mode) (Th Tl : List (BitVec 64)) (x : Binary64) : Binary64 :=
  a64Sgn (atwK m Th Tl (d64 (absW x).toNat)) x

/-- The faithful function. -/
noncomputable def atwF (m : Mode) (x : Binary64) : Binary64 :=
  if (bits64 x &&& 0x7fffffffffffffff#64).toNat < wTay2 then atqF m x
  else if (bits64 x &&& 0x7fffffffffffffff#64).toNat < wIvBig then
    atwS m F64.CR.ZData.Th F64.CR.ZData.Tl x
  else atqF m x

/-! ## The programs -/

/-- `atwS`, on `[x]`. -/
def atwIR (Th Tl : List (BitVec 64)) : Exp [.f64] .f64 :=
  .let_ "a" (.ofBits64 (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)))
  -- [tw, a, x]
  (.let_ "tw" (.note (.rem "atan(a)/pi = h + l, h = Th[j], l = z*Q(z^2) + Tl[j], z = (a - t)/(1 + a*t), t the table \
        point near a.")
      (.and (.iadd (.bits64 (v# 0)) (.word 0x200000000000#64)) (.word 0xffffc00000000000#64)))
  -- [t, tw, a, x]
  (.let_ "t" (.ofBits64 (v# 0))
  -- [j, t, tw, a, x]
  (.let_ "j" (.trunc (.shr (.isub (v# 1) (.word 0x3f70000000000000#64)) 46))
  -- [n0, j, t, tw, a, x], [d0, n0, j, t, tw, a, x]
  (.let_ "n0" (.sub64 (v# 3) (v# 1))
  (.let_ "d0" (.fma64 (v# 4) (v# 2) (.f64 wOne64))
  -- [n, d0, n0, j, t, tw, a, x], [d, n, d0, n0, j, t, tw, a, x]
  (.let_ "n" (.note (.rem "From 255 on: z = -1/a and 1/2 for the table.") <|
      .ite (.ult (.bits64 (v# 5)) (.word 0x406fe00000000000#64)) (v# 1) (.f64 wMOneW))
  (.let_ "d" (.ite (.ult (.bits64 (v# 6)) (.word 0x406fe00000000000#64)) (v# 1) (v# 6))
  -- [z, d, n, d0, n0, j, t, tw, a, x]
  (.let_ "z" (.div64 (v# 1) (v# 0))
  -- [S, z, …], [Q, S, z, d, n, d0, n0, j, t, tw, a, x]
  (.let_ "S" (.mul64 (v# 0) (v# 0))
  (.let_ "Q" (.fma64 (v# 0) (.fma64 (v# 0) (.f64 F64.CR.ZData.wC5) (.f64 F64.CR.ZData.wC3)) (.f64 wIPh))
  -- [h0, Q, …], [l0, h0, Q, …]
  (.let_ "h0" (.ofBits64 (.table "" Th (v# 7)))
  (.let_ "l0" (.ofBits64 (.table "" Tl (v# 8)))
  -- [tl, l0, h0, Q, S, z, d, n, d0, n0, j, t, tw, a, x]
  (.let_ "tl" (.ite (.ult (.bits64 (v# 12)) (.word 0x406fe00000000000#64)) (v# 0) (.f64 wZero64))
  -- [h, tl, l0, h0, Q, S, z, d, n, d0, n0, j, t, tw, a, x]
  (.let_ "h" (.ite (.ult (.bits64 (v# 13)) (.word 0x406fe00000000000#64)) (v# 2) (.f64 wHalf64))
  -- [l, h, tl, …]
  (.let_ "l" (.fma64 (v# 6) (v# 4) (v# 1))
  -- [y, l, h, tl, l0, h0, Q, S, z, d, n, d0, n0, j, t, tw, a, x]
  (.let_ "r" fixDDIR
  (amSgnIR (v# 0) (v# 17))))))))))))))))))

/-- The mid range: the table, or below it the double-double of `arctan x` times `1/π`. -/
def atwMidIR (Th Tl : List (BitVec 64)) : Exp [.f64] .f64 :=
  .ite (.expect (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))
      (.word 0x3f70200000000000#64)) false)
    (amHLCall (v# 0) (atpMid fixDDIR)) (atwIR Th Tl)

/-- The faithful program. -/
def atwFn (name : String) : Fn1D := ⟨name,
  atqIR 0x3e40000000000000#64 (truncMulIR wIvH) (atwMidIR F64.CR.ZData.Th F64.CR.ZData.Tl)⟩

/-- On tables given as variables, so that nothing unfolds them. -/
private theorem atwIR_evalM (m : Mode) (Th Tl : List (BitVec 64)) (x : Binary64) :
    (atwIR Th Tl).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      atwS m Th Tl x := by
  change Exp.evalM m _ (atwIR Th Tl) _ = a64Sgn (atwK m Th Tl (d64 (absW x).toNat)) x
  have e : (ExecFloat.Binary.ofNatBits (bits64 x &&& 0x7fffffffffffffff#64).toNat : Binary64) =
      d64 (absW x).toNat := rfl
  unfold atwIR
  simp only [Exp.evalM, Env.get, e]
  generalize d64 (absW x).toNat = a
  unfold atwK atwL
  by_cases h : (bits64 a).toNat < wX255
  · have h' : decide ((bits64 a).toNat < (0x406fe00000000000#64).toNat) = true := decide_eq_true h
    simp only [Exp.evalM, Env.get, fixDDIR_evalM, amSgnIR, h, h', ↓reduceIte]
    rfl
  · have h' : decide ((bits64 a).toNat < (0x406fe00000000000#64).toNat) = false :=
      decide_eq_false h
    simp only [Exp.evalM, Env.get, fixDDIR_evalM, amSgnIR, h, h', ↓reduceIte, Bool.false_eq_true]
    rfl

theorem atwFn_runM (name : String) (m : Mode) (x : Binary64) : (atwFn name).runM m x = atwF m x := by
  refine (atqIR_evalM _ (by decide) _ _ m x _ (truncMulIR_evalM ..)).trans ?_
  have mid : (atwMidIR F64.CR.ZData.Th F64.CR.ZData.Tl).evalM m
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      if (bits64 x &&& 0x7fffffffffffffff#64).toNat < wTay2 then
        fixDD m (atpHL m x).1 (atpHL m x).2
      else atwS m F64.CR.ZData.Th F64.CR.ZData.Tl x := by
    unfold atwMidIR
    simp only [Exp.evalM, Env.get, decide_eq_true_eq, atwIR_evalM]
    rw [atqMid_evalM _ m x (fixDD m) (by simp only [fixDDIR_evalM])]
    rfl
  rw [mid]
  unfold atwF atqF
  have o : (0x3e40000000000000#64).toNat < wTay2 := by decide
  have o' : wTay2 < wIvBig := by decide
  generalize (bits64 x &&& 0x7fffffffffffffff#64).toNat = w
  by_cases c : w < wTay2
  · simp only [c, c.trans o', ↓reduceIte]
  · have a : ¬ w < (0x3e40000000000000#64).toNat := fun h => c (h.trans o)
    simp only [c, a, ↓reduceIte]
    by_cases d : w < wIvBig <;> simp only [d, ↓reduceIte]

end Mathri.Atanpi.F64.AnyMode
