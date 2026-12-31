/-
The binary64 `sin` and `cos` of every rounding mode without FMA, as MathriIR programs and their Lean models,
for all `2^-27 ≤ |x| < 2^1024`: the reduction (`Mathri.Sin.F64.AnyMode.NoFma.Red`) and the kernel of
`Mathri.Sin.F64.AnyMode.Kernel` without FMA at the table's row `i + off`, `off = 0` for `sin` and `64` for
`cos`, give `h + l`. `anNfFn` ends with `Mathri.F64.fixDD`, faithful: the directed modes of every `_pN`
(`Mathri.AltMode64`); `anNfCRFn` with `Mathri.F64.zivDDN`, rounded in the mode or NaN: a fast path of `_cr`
(`Mathri.AltDir64`), and below `2^-27` with one step off `x` or `1`
(`Mathri.F64.subStepM`, `Mathri.F64.oneStepM`); `sinInFnM` and `cosInFnM` make the interval versions of it.
-/
module

public import Mathri.Sin.F64.AnyMode.NoFma.Red
public import Mathri.Sin.F64.AnyMode.Fn
public import Mathri.F64.InShellM
public import Mathri.F64.TinyStep

@[expose] public section

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000

/-- `(h, l)` close to `sin(x + off·π/128)`. -/
noncomputable def anNfHL (ws : List (BitVec 64)) (m : Mode) (off : BitVec 32) (x : Binary64) : Binary64 × Binary64 :=
  anKer ws m false ((nfRedM m x).1 + off) (nfRedM m x).2.1 (nfRedM m x).2.2

/-- `anNfHL`, in the context `[ax, ux, x]`. -/
def anNfHLIR (ws : List (BitVec 64)) (off : BitVec 32) : Exp [.u64, .u64, .f64] (.tup [.f64, .f64]) :=
  .unpack (ts := [.u32, .f64, .f64]) (names := ["i", "rh", "rl"])
    (.call (ps := [.f64, .u64, .u64]) (params := ["x", "ux", "ax"]) "trig64_any_nf_red" .hot nfRedMIR
      (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil))))
    (.call (ps := [.u32, .f64, .f64]) (params := ["i", "rh", "rl"]) "trig64_any_nf_kernel" .hot
      (anKerIR ws false) (.tcons (.iadd (v# 2) (.word off)) (.tcons (v# 1) (.tcons (v# 0) .tnil))))

theorem anNfHLIR_evalM (ws : List (BitVec 64)) (off : BitVec 32) (m : Mode) (x : Binary64) :
    (anNfHLIR ws off).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) =
      ((anNfHL ws m off x).1, (anNfHL ws m off x).2, ()) := by
  have h := nfRedMIR_evalM m x
  simp only [anNfHLIR, env3, Exp.evalM, Env.get, Env.pushT, List.reverseAux]
  rw [h]
  simp only [anKerIR_evalM, anNfHL]

/-- The faithful function: `x`, or `1` for `cos`, below `2^-27`. -/
noncomputable def anNfF (ws : List (BitVec 64)) (cos : Bool) (m : Mode) (x : Binary64) : Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
      (0x3e40000000000000#64).toNat then
    if cos then ExecFloat.Binary.ofNatBits 0x3ff0000000000000 else x
  else fixDD m (anNfHL ws m (if cos then 64#32 else 0#32) x).1 (anNfHL ws m (if cos then 64#32 else 0#32) x).2

/-- The faithful program. -/
def anNfFn (ws : List (BitVec 64)) (cos : Bool) (name : String) : Fn1D := ⟨name,
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word (0x7fffffffffffffff#64)))
    (.ite (.expect (.ult (v# 0) (.word (0x3e40000000000000#64))) false)
      (.note (.rem (if cos then "cos x rounds to 1 or its neighbour below 2^-27." else
        "sin x rounds to x or its neighbour below 2^-27."))
        (if cos then .f64 0x3ff0000000000000 else (v# 2)))
      (.unpack (ts := [.f64, .f64]) (names := ["h", "l"])
        (anNfHLIR ws (if cos then 64#32 else 0#32)) fixDDIR)))⟩

theorem anNfFn_runM (ws : List (BitVec 64)) (cos : Bool) (name : String) (m : Mode) (x : Binary64) :
    (anNfFn ws cos name).runM m x = anNfF ws cos m x := by
  have h := anNfHLIR_evalM ws (if cos then 64#32 else 0#32) m x
  unfold env3 at h
  unfold anNfFn Fn1D.runM anNfF
  simp only [Exp.evalM, Env.get]
  rw [h]
  cases cos <;>
    simp only [Exp.evalM, Env.get, Env.pushT, decide_eq_true_eq, Bool.false_eq_true, ite_true, ite_false] <;>
    split_ifs <;> rfl

/-- The body of the rounded program around `hl`, the program of `(h, l)`. Abstract in `hl`, so that the kernel
does not unfold it in `anNfCRBody_evalM`. -/
def anNfCRBody (cos : Bool) (hl : Exp [.u64, .u64, .f64] (.tup [.f64, .f64])) : Exp [.f64] .f64 :=
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word (0x7fffffffffffffff#64)))
  (.let_ "tiny" (.ult (v# 0) (.word (0x3e40000000000000#64)))
    (.ite (.expect (v# 0) false)
      (.note (.rem (if cos then "cos x is just below 1." else "sin x is just below x in magnitude."))
        (if cos then oneStepIR false (v# 1) else subStepIR false (v# 2) (v# 3)))
      (.let_ "y" (.ite (v# 0) (.f64 0x3ff0000000000000) (v# 3))
      (.let_ "uy" (.bits64 (v# 0))
      (.let_ "ay" (.and (v# 0) (.word (0x7fffffffffffffff#64)))
        (.unpack (ts := [.f64, .f64]) (names := ["h", "l"])
          (.call (ps := [.f64, .u64, .u64]) (params := ["x", "ux", "ax"])
            (if cos then "cos_any_nf_hl" else "sin_any_nf_hl") .hot hl
            (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil))))
          (zivDDNIR wAnE))))))))

theorem anNfCRBody_evalM (cos : Bool) (hl : Exp [.u64, .u64, .f64] (.tup [.f64, .f64])) (m : Mode)
    (pool : Nat → Binary32) (x h l : Binary64) (e : hl.evalM m pool (env3 x) = (h, l, ())) :
    (anNfCRBody cos hl).evalM m pool (.cons x .nil) =
      if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
          (0x3e40000000000000#64).toNat then
        if cos then oneStepM m false else subStepM m false x
      else zivDDN m (ExecFloat.Binary.ofNatBits wAnE) h l := by
  unfold env3 at e
  unfold anNfCRBody
  by_cases ht : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
      (0x3e40000000000000#64).toNat
  · rw [ite_eq_left ht]
    cases cos <;> simp only [Exp.evalM, Env.get, decide_eq_true ht, ite_true, ite_false, Bool.false_eq_true]
    · exact subStepIR_evalM m _ false _ _ _ (by simp only [Exp.evalM, Env.get])
    · refine oneStepIR_evalM m _ false _ _ ?_
      simp only [Exp.evalM, Env.get]
      exact lt_trans ht (by decide)
  · rw [ite_eq_right ht]
    simp only [Exp.evalM, Env.get, Env.pushT, decide_eq_false ht, ite_false, Bool.false_eq_true]
    erw [e]
    exact zivDDNIR_evalM ..

/-- The rounded program: `sin` or `cos` rounded in the mode, or NaN. Below `2^-27` one step off `x` or `1`
(`Mathri.F64.subStepM`, `Mathri.F64.oneStepM`); the kernel runs on `1` there, where its products do not underflow. -/
def anNfCRFn (ws : List (BitVec 64)) (cos : Bool) (name : String) : Fn1D :=
  ⟨name, anNfCRBody cos (anNfHLIR ws (if cos then 64#32 else 0#32))⟩

theorem anNfCRFn_runM (ws : List (BitVec 64)) (cos : Bool) (name : String) (m : Mode) (x : Binary64) :
    (anNfCRFn ws cos name).runM m x =
      if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
          (0x3e40000000000000#64).toNat then
        if cos then oneStepM m false else subStepM m false x
      else zivDDN m (ExecFloat.Binary.ofNatBits wAnE)
        (anNfHL ws m (if cos then 64#32 else 0#32) x).1 (anNfHL ws m (if cos then 64#32 else 0#32) x).2 :=
  anNfCRBody_evalM cos _ m _ x _ _ (anNfHLIR_evalM ws _ m x)

end Mathri.Sin
