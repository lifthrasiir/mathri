/-
**The binary64 `atan` in every rounding mode without FMA**, on the kernel `Mathri.Atan.anfK`: as
`Mathri.Atan.F64.AnyMode.Fn`, with `|x|` held in `[2^-27, 2^80]` for the kernel, so that every finite `x`
is covered and no lane raises a flag for another. `anfFn` ends with `Mathri.F64.guardDD`, faithful; `anfCRFn`
with `Mathri.F64.zivDDN`, or `Mathri.F64.subStepM` below `2^-27`.
-/
module

public import Mathri.Atan.F64.AnyMode.Fn
public import Mathri.Atan.F64.AnyMode.NoFma.Kernel
public import Mathri.F64.ModeEnds
public import Mathri.F64.TinyStep
public import Mathri.Atan.F64.AnyMode.NoFma.Guard

@[expose] public section

namespace Mathri.Atan

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option maxRecDepth 20000

/-- `|x|` held in `[2^-27, 2^80]`, on its word. -/
def anfClamp (ax : BitVec 64) : BitVec 64 :=
  if ax.toNat < (0x3e40000000000000#64).toNat then 0x3e40000000000000#64
  else if ax.toNat < (0x44f0000000000000#64).toNat then ax else 0x44f0000000000000#64

/-- `(h, l)` close to `arctan a` for `a ≥ 255`, as `π/2 - arctan (1/a)`. -/
noncomputable def anfFar (m : Mode) (a : Binary64) : Binary64 × Binary64 :=
  let q := ExecFloat.Binary.div (d64 wOne64) a m
  let ql := ExecFloat.Binary.mul (anfE m (-q) a (d64 wOne64)) q m
  let t := anfK m q ql
  let h := ExecFloat.Binary.sub (d64 wPI2h) t.1 m
  (h, ExecFloat.Binary.add (ExecFloat.Binary.sub (d64 wPI2l) t.2 m)
    (ExecFloat.Binary.sub (ExecFloat.Binary.sub (d64 wPI2h) h m) t.1 m) m)

/-- `(h, l)` close to `arctan` of `|x|` held in `[2^-27, 2^80]`. -/
noncomputable def anfPos (m : Mode) (x : Binary64) : Binary64 × Binary64 :=
  let a := d64 (anfClamp (bits64 x &&& 0x7fffffffffffffff#64)).toNat
  if (bits64 a).toNat < wX255 then anfK m a (d64 wZero64) else anfFar m a

/-- `(h, l)` close to `arctan x`. -/
noncomputable def anfHL (m : Mode) (x : Binary64) : Binary64 × Binary64 :=
  let r := anfPos m x
  (a64Sgn r.1 x, a64Sgn r.2 x)

/-- The faithful function: `x` below `2^-27`. -/
noncomputable def anfF (m : Mode) (x : Binary64) : Binary64 :=
  if (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3e40000000000000#64).toNat then x
  else
    let hl := anfHL m x
    guardDD m hl.1 hl.2

/-- The rounded function, or NaN: below `2^-27` one step from `x` toward zero. -/
noncomputable def anfCR (m : Mode) (x : Binary64) : Binary64 :=
  let hl := anfHL m x
  if (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3e40000000000000#64).toNat then subStepM m false x
  else zivDDN m (ExecFloat.Binary.ofNatBits wAmE) hl.1 hl.2

/-! ## The programs -/

/-- `anfFar` on `[a, …]`. -/
def anfFarIR {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "arctan a = pi/2 - arctan(1/a), 1/a = q + ql.") <|
    .let_ "q" (.div64 (.f64 wOne64) (v# 0))
  (.let_ "mq" (.neg64 (v# 0))
  (.let_ "p" (.mul64 (v# 0) (v# 2))
  (.let_ "ql" (.mul64 (.add64 (.add64 (v# 0) (.f64 wOne64)) (dkPCall (v# 1) (v# 3) (v# 0))) (v# 2))
  (anfCall (v# 3) (v# 0)
    -- [tl, th, ql, p, mq, q, a]
    (.let_ "h" (.sub64 (.f64 wPI2h) (v# 1))
    (.tcons (v# 0) (.tcons (.add64 (.sub64 (.f64 wPI2l) (v# 1))
      (.sub64 (.sub64 (.f64 wPI2h) (v# 0)) (v# 2))) .tnil)))))))

theorem anfFarIR_evalM {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (a : Binary64) (ρ : Env Γ) :
    anfFarIR.evalM m pool (.cons a ρ) = ((anfFar m a).1, (anfFar m a).2, ()) := by
  simp only [anfFarIR, Exp.evalM, Env.get, anfCall_evalM, anfFar, anfE, dkPCall_evalM]

/-- `anfHL`, on `[x]`. -/
def anfHLIR : Exp [.f64] (.tup [.f64, .f64]) :=
  .note (.rem "In any rounding mode, without FMA: h + l ~ arctan of x, |x| held in [2^-27, 2^80].") <|
    .let_ "ax" (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))
  (.let_ "a" (.ofBits64 (.ite (.ult (v# 0) (.word 0x3e40000000000000#64)) (.word 0x3e40000000000000#64)
    (.ite (.ult (v# 0) (.word 0x44f0000000000000#64)) (v# 0) (.word 0x44f0000000000000#64))))
  (.unpack (ts := [.f64, .f64]) (names := ["ph", "pl"])
    (.ite (.expect (.ult (.bits64 (v# 0)) (.word 0x406fe00000000000#64)) true)
      (anfCall (v# 0) (.f64 wZero64) (.tcons (v# 1) (.tcons (v# 0) .tnil)))
      anfFarIR)
    -- [pl, ph, a, ax, x]
    (.note (.rem "arctan is odd: the sign of x on both parts.") <|
      .tcons (amSgnIR (v# 1) (v# 4)) (.tcons (amSgnIR (v# 0) (v# 4)) .tnil))))

theorem anfHLIR_evalM (m : Mode) (pool : Nat → Binary32) (x : Binary64) :
    anfHLIR.evalM m pool (.cons x .nil) = ((anfHL m x).1, (anfHL m x).2, ()) := by
  unfold anfHLIR anfHL anfPos
  have hc : ∀ ax : BitVec 64,
      (if decide (ax.toNat < (0x3e40000000000000#64).toNat) = true then 0x3e40000000000000#64
        else if decide (ax.toNat < (0x44f0000000000000#64).toNat) = true then ax
        else 0x44f0000000000000#64) = anfClamp ax := by
    intro ax
    simp only [anfClamp, decide_eq_true_eq]
  simp only [Exp.evalM, Env.get]
  rw [hc]
  generalize anfClamp (bits64 x &&& 0x7fffffffffffffff#64) = w
  by_cases h : (bits64 (d64 w.toNat)).toNat < wX255
  · have h' : decide ((bits64 (d64 w.toNat)).toNat < (0x406fe00000000000#64).toNat) = true :=
      decide_eq_true h
    simp only [Exp.evalM, Env.get, anfCall_evalM, amSgnIR, h, h', ↓reduceIte]
    rfl
  · have h' : decide ((bits64 (d64 w.toNat)).toNat < (0x406fe00000000000#64).toNat) = false :=
      decide_eq_false h
    simp only [Exp.evalM, anfFarIR_evalM, amSgnIR, h, h', ↓reduceIte, Bool.false_eq_true]
    rfl

/-- `(h, l)` by a call of `atan_hl_any_nf` on `x`, then `body` on `[l, h, …]`. -/
def anfHLCall {Γ : List Ty} {t : Ty} (x : Exp Γ .f64) (body : Exp (.f64 :: .f64 :: Γ) t) : Exp Γ t :=
  .unpack (ts := [.f64, .f64]) (names := ["h", "l"])
    (.call (ps := [.f64]) (params := ["x"]) "atan_hl_any_nf" .hot anfHLIR (.tcons x .tnil)) body

theorem anfHLCall_evalM {Γ : List Ty} {t : Ty} (x : Exp Γ .f64) (body : Exp (.f64 :: .f64 :: Γ) t)
    (m : Mode) (pool : Nat → Binary32) (ρ : Env Γ) :
    (anfHLCall x body).evalM m pool ρ =
      body.evalM m pool (.cons (anfHL m (x.evalM m pool ρ)).2
        (.cons (anfHL m (x.evalM m pool ρ)).1 ρ)) :=
  congrArg (fun p : Binary64 × Binary64 × Unit => body.evalM m pool (.cons p.2.1 (.cons p.1 ρ)))
    (anfHLIR_evalM m pool (x.evalM m pool ρ))

/-- The faithful program. -/
def anfFn (name : String) : Fn1D := ⟨name,
  .ite (.expect (.ult (.and (.bits64 (v# 0)) (.word (0x7fffffffffffffff#64)))
      (.word (0x3e40000000000000#64))) false)
    (.note (.rem "atan x rounds to x or its neighbour below 2^-27.") (v# 0))
    (anfHLCall (v# 0) guardDDIR)⟩

theorem anfFn_runM (name : String) (m : Mode) (x : Binary64) : (anfFn name).runM m x = anfF m x := by
  unfold anfFn Fn1D.runM anfF
  simp only [Exp.evalM, Env.get, anfHLCall_evalM, guardDDIR_evalM, decide_eq_true_eq]

/-- The rounded program. -/
def anfCRFn (name : String) : Fn1D := ⟨name,
  .let_ "ux" (.bits64 (v# 0))
  (anfHLCall (v# 1)
    (.ite (.ult (.and (.bits64 (v# 3)) (.word (0x7fffffffffffffff#64))) (.word (0x3e40000000000000#64)))
      (subStepIR false (v# 2) (v# 3))
      (zivDDNIR wAmE)))⟩

theorem anfCRFn_runM (name : String) (m : Mode) (x : Binary64) :
    (anfCRFn name).runM m x = anfCR m x := by
  unfold anfCRFn Fn1D.runM anfCR
  simp only [Exp.evalM, Env.get, anfHLCall_evalM, decide_eq_true_eq]
  split_ifs
  · exact subStepIR_evalM m _ false _ _ _ rfl
  · exact zivDDNIR_evalM ..

end Mathri.Atan
