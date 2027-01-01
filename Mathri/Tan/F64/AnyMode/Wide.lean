/-
The binary64 `tan` with FMA in every rounding mode, for all `2^-27 ≤ |x| < 2^1024`, as MathriIR programs and
their Lean models: one reduction (`Mathri.Sin.wRedIR`: Cody–Waite below `2^29`, Payne–Hanek above) and the
kernel of the first stage of `mathri_tan_cr` (`Mathri.Tan.tqKerIR`), whose division does not wait for the
double-doubles, give `(q0, t)` close to `tan x` (`tanWQT`). Then

* `tanWFn` ends with `Mathri.F64.fixDD`, faithful: the directed modes of `_p0` (`Mathri.AltMode64`);
* `tanWNearFn` with one `fma`, within an ulp and a little (proved: four): those of `_pN`, `N ≥ 2`;
* `tanWCRFn` with `Mathri.F64.zivDD`, rounded in the mode or NaN (below `2^-27` one step off `x`): a fast path
  of `_cr` (`Mathri.AltDir64`).
-/
module

public import Mathri.Sin.F64.AnyMode.WideRed
public import Mathri.Tan.F64.AnyMode.Apx
public import Mathri.Tan.F64.AnyMode.QuickQuot
public import Mathri.Tan.F64.AnyMode.Side
public import Mathri.Tan.F64.CR.QuickFn
public import Mathri.Tan.F64.AnyMode.NoFma.Fn
public import Mathri.F64.TinyStepFma

@[expose] public section

namespace Mathri.Tan

open Mathri.IR Mathri.Sin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000

/-! ## The Lean models -/

/-- `tqKer` in the mode `m`: `(q0, rr, inv)` at the table's row `i mod 256`. -/
noncomputable def tqKerM (ws : List (BitVec 64)) (m : Mode) (i : BitVec 32) (rh rl r : Binary64) :
    Binary64 × Binary64 × Binary64 :=
  let sh : Binary64 := ExecFloat.Binary.ofNatBits (ws.getD ((i <<< 2).toNat % ws.length) 0).toNat
  let sl : Binary64 := ExecFloat.Binary.ofNatBits (ws.getD (((i <<< 2) + 1#32).toNat % ws.length) 0).toNat
  let ch : Binary64 := ExecFloat.Binary.ofNatBits (ws.getD (((i <<< 2) + 2#32).toNat % ws.length) 0).toNat
  let cl : Binary64 := ExecFloat.Binary.ofNatBits (ws.getD (((i <<< 2) + 3#32).toNat % ws.length) 0).toNat
  let vc := anPoly m true r rl
  let s := anSide m true sh sl ch cl rh vc.1 vc.2
  let c := anSide m true ch cl (-sh) (-sl) rh vc.1 vc.2
  tqMQ m (tqApxM m sh ch r) (tqApxM m ch (-sh) r) s.1 s.2 c.1 c.2

theorem tqKerIR_evalM (ws : List (BitVec 64)) (m : Mode) (i : BitVec 32) (rh rl r : Binary64) :
    (tqKerIR ws).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons r (.cons rl (.cons rh (.cons i .nil)))) =
      ((tqKerM ws m i rh rl r).1, (tqKerM ws m i rh rl r).2.1, (tqKerM ws m i rh rl r).2.2, ()) := by
  simp only [tqKerIR, Exp.evalM, Env.get, tqKerM, tqMQ, tqApxM, anSide, anPoly, maM, peM, ite_true]

/-- `(q0, rr, inv)`: `tan x ≈ q0 + rr·inv`. -/
noncomputable def tanWQ (vec : Bool) (ws : List (BitVec 64)) (m : Mode) (x : Binary64) : Binary64 × Binary64 × Binary64 :=
  tqKerM ws m (wRedM vec m x).1 (wRedM vec m x).2.1 (wRedM vec m x).2.2
    (ExecFloat.Binary.add (wRedM vec m x).2.1 (wRedM vec m x).2.2 m)

/-- `(q0, t)` close to `tan x`. -/
noncomputable def tanWQT (vec : Bool) (ws : List (BitVec 64)) (m : Mode) (x : Binary64) : Binary64 × Binary64 :=
  ((tanWQ vec ws m x).1, ExecFloat.Binary.mul (tanWQ vec ws m x).2.1 (tanWQ vec ws m x).2.2 m)

/-- The faithful function: `x` below `2^-27`. -/
noncomputable def tanWF (vec : Bool) (ws : List (BitVec 64)) (m : Mode) (x : Binary64) : Binary64 :=
  if alt64Cond wAnLo x then x else fixDD m (tanWQT vec ws m x).1 (tanWQT vec ws m x).2

/-- The function within four ulps: `x` below `2^-27`. -/
noncomputable def tanWNear (vec : Bool) (ws : List (BitVec 64)) (m : Mode) (x : Binary64) : Binary64 :=
  if alt64Cond wAnLo x then x
  else ExecFloat.Binary.fma (tanWQ vec ws m x).2.1 (tanWQ vec ws m x).2.2 (tanWQ vec ws m x).1 m

/-- The width of the rounding test, `896·2^-69 = 1.75·2^-60`. -/
def wTanWE : Nat := 0x3c3c000000000000

/-- The rounded function, or NaN. -/
noncomputable def tanWCR (vec : Bool) (ws : List (BitVec 64)) (m : Mode) (x : Binary64) : Binary64 :=
  if alt64Cond wAnLo x then fmaStepM m true x
  else
    let qt := tanWQT vec ws m (tanNfArg x)
    zivDD m (ExecFloat.Binary.ofNatBits wTanWE) qt.1 qt.2

/-! ## The programs -/

/-- `(q0, rr, inv)`, in the context `[ax, ux, x]`. -/
def tanWQIR (vec : Bool) (ws : List (BitVec 64)) : Exp [.u64, .u64, .f64] (.tup [.f64, .f64, .f64]) :=
  .unpack (ts := [.u32, .f64, .f64]) (names := ["i", "rh", "rl"])
    (.call (ps := [.f64, .u64, .u64]) (params := ["x", "ux", "ax"]) (wRedName vec) .hot (wRedIR vec)
      (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil))))
    -- [rl, rh, i, …]
    (.let_ "r" (.add64 (v# 1) (v# 0)) (tqCall ws (v# 3) (v# 2) (v# 1) (v# 0)))

theorem tanWQIR_evalM (vec : Bool) (ws : List (BitVec 64)) (m : Mode) (x : Binary64) :
    (tanWQIR vec ws).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) =
      ((tanWQ vec ws m x).1, (tanWQ vec ws m x).2.1, (tanWQ vec ws m x).2.2, ()) := by
  have h := wRedIR_evalM vec m x
  simp only [tanWQIR, tqCall, env3, Exp.evalM, Env.get, Env.pushT, List.reverseAux]
  rw [h]
  simp only [tqKerIR_evalM, tanWQ]

/-- `(q0, t)`, in the context `[ax, ux, x]`. -/
def tanWQTIR (vec : Bool) (ws : List (BitVec 64)) : Exp [.u64, .u64, .f64] (.tup [.f64, .f64]) :=
  .unpack (ts := [.f64, .f64, .f64]) (names := ["q0", "rr", "inv"]) (tanWQIR vec ws)
    (.tcons (v# 2) (.tcons (.mul64 (v# 1) (v# 0)) .tnil))

theorem tanWQTIR_evalM (vec : Bool) (ws : List (BitVec 64)) (m : Mode) (x : Binary64) :
    (tanWQTIR vec ws).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) =
      ((tanWQT vec ws m x).1, (tanWQT vec ws m x).2, ()) := by
  have h := tanWQIR_evalM vec ws m x
  unfold env3 at h ⊢
  simp only [tanWQTIR, Exp.evalM]
  rw [h]; rfl

/-- A program that returns `x` below `2^-27`. -/
def tanWShell (name : String) (body : Exp [.u64, .u64, .f64] .f64) : Fn1D := ⟨name,
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word (0x7fffffffffffffff#64)))
    (.ite (.expect (.ult (v# 0) (.word (0x3e40000000000000#64))) false)
      (.note (.rem "tan x rounds to x or its neighbour below 2^-27.") (v# 2)) body))⟩

/-- The faithful program. -/
def tanWFn (vec : Bool) (ws : List (BitVec 64)) (name : String) : Fn1D :=
  tanWShell name (.unpack (ts := [.f64, .f64]) (names := ["q", "t"]) (tanWQTIR vec ws) fixDDIR)

theorem tanWFn_runM (vec : Bool) (ws : List (BitVec 64)) (name : String) (m : Mode) (x : Binary64) :
    (tanWFn vec ws name).runM m x = tanWF vec ws m x := by
  have h := tanWQTIR_evalM vec ws m x
  unfold env3 at h
  unfold tanWFn tanWShell Fn1D.runM tanWF alt64Cond wAnLo
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  split_ifs with h1
  · rfl
  · rw [h]; exact fixDDIR_evalM ..

/-- The program within four ulps. -/
def tanWNearFn (vec : Bool) (ws : List (BitVec 64)) (name : String) : Fn1D :=
  tanWShell name (unpack3 (tanWQIR vec ws)
    (.note (.rem "One rounding of q0 + rr*inv: in a directed mode within an ulp and a little.")
      (.fma64 (v# 1) (v# 0) (v# 2))))

theorem tanWNearFn_runM (vec : Bool) (ws : List (BitVec 64)) (name : String) (m : Mode) (x : Binary64) :
    (tanWNearFn vec ws name).runM m x = tanWNear vec ws m x := by
  have h := tanWQIR_evalM vec ws m x
  unfold env3 at h
  unfold tanWNearFn tanWShell Fn1D.runM tanWNear alt64Cond wAnLo unpack3
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  split_ifs with h1
  · rfl
  · rw [h]; rfl

/-- The rounded program. -/
def tanWCRFn (vec : Bool) (ws : List (BitVec 64)) (name : String) : Fn1D := ⟨name,
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word (0x7fffffffffffffff#64)))
    (.ite (.expect (.ult (v# 0) (.word (0x3e40000000000000#64))) false)
      (.note (.rem "tan x is just beyond x away from zero below 2^-27.") (fmaStepIR true (.succ (.succ .zero))))
      (.note (.rem "The kernel runs on 1 where the step is taken: no underflow in a vector's other lanes.")
        (.let_ "y" (.ite (.expect (.ult (v# 0) (.word (0x3e40000000000000#64))) false) (.f64 0x3ff0000000000000) (v# 2))
        (.unpack (ts := [.f64, .f64]) (names := ["q", "t"])
          (.call (ps := [.f64, .u64, .u64]) (params := ["x", "ux", "ax"]) (if vec then "tan64_any_wide_qtv" else "tan64_any_wide_qt") .hot (tanWQTIR vec ws)
            (.tcons (v# 0) (.tcons (.bits64 (v# 0))
              (.tcons (.and (.bits64 (v# 0)) (.word (0x7fffffffffffffff#64))) .tnil))))
          (zivDDIR wTanWE))))))⟩

theorem tanWCRFn_runM (vec : Bool) (ws : List (BitVec 64)) (name : String) (m : Mode) (x : Binary64) :
    (tanWCRFn vec ws name).runM m x = tanWCR vec ws m x := by
  have h := tanWQTIR_evalM vec ws m (tanNfArg x)
  unfold env3 tanNfArg alt64Cond wAnLo at h
  unfold tanWCRFn Fn1D.runM tanWCR tanNfArg alt64Cond wAnLo
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  split_ifs at h ⊢ with h1
  · exact fmaStepIR_evalM ..
  · erw [h]; exact zivDDIR_evalM ..

end Mathri.Tan
