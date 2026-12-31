/-
The binary64 `tan` of every rounding mode without FMA, as MathriIR programs and their Lean models, for all
`2^-27 ≤ |x| < 2^1024`: one reduction of `Mathri.Sin.F64.AnyMode.NoFma.Red`, one evaluation of the
polynomials, two rows of the sine's table (`Mathri.Tan.anRow` without FMA), and the quotient of the two
double-doubles (`Mathri.F64.qtNf`): `(q, t)` close to `tan x`. `tanNfFn` ends with `Mathri.F64.fixDD`,
faithful: the directed modes of every `_pN` (`Mathri.AltMode64`); `tanNfCRFn` with `Mathri.F64.zivDDN`,
rounded in the mode or NaN (below `2^-27` one step off `x`): a fast path of `_cr`; `tanInFnM` makes the
interval version of `(q, t)`.
-/
module

public import Mathri.Sin.F64.AnyMode.NoFma.Fn
public import Mathri.Sin.F64.AnyMode.Spec
public import Mathri.Promise.Alt64
public import Mathri.Tan.F64.AnyMode.Side
public import Mathri.Tan.F64.AnyMode.Fn
public import Mathri.Tan.F64.AnyMode.NoFma.Acc
public import Mathri.F64.QuotNoFmaM
public import Mathri.F64.TinyStep
public import Mathri.F64.InShellM

@[expose] public section

namespace Mathri.Tan

open Mathri.IR Mathri.IR.Lin Mathri.Sin Mathri.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000

/-! ## The Lean models -/

/-- `(q, t)` close to `tan x`. -/
noncomputable def tanNfQT (ws : List (BitVec 64)) (m : Mode) (x : Binary64) : Binary64 × Binary64 :=
  qtNf m (anNfHL ws m 0#32 x).1 (anNfHL ws m 0#32 x).2 (anNfHL ws m 64#32 x).1 (anNfHL ws m 64#32 x).2

/-- The word after `2^-26`: up to `2^-26` the faithful program returns `x`. -/
def wTanNfTiny : BitVec 64 := 0x3e50000000000001#64

/-- The faithful function: `x` up to `2^-26`. -/
noncomputable def tanNfF (ws : List (BitVec 64)) (m : Mode) (x : Binary64) : Binary64 :=
  if alt64Cond wTanNfTiny x then x else fixDD m (tanNfQT ws m x).1 (tanNfQT ws m x).2

/-- `x`, or `1` below `2^-27`: what the kernel of `_cr` runs on, so that it raises no underflow on the
lanes of a vector that take the step. -/
def tanNfArg (x : Binary64) : Binary64 :=
  if alt64Cond wAnLo x then ExecFloat.Binary.ofNatBits 0x3ff0000000000000 else x

/-- The rounded function, or NaN. -/
noncomputable def tanNfCR (ws : List (BitVec 64)) (m : Mode) (x : Binary64) : Binary64 :=
  if alt64Cond wAnLo x then subStepM m true x
  else
    let qt := tanNfQT ws m (tanNfArg x)
    zivDDN m (ExecFloat.Binary.ofNatBits wTanE) qt.1 qt.2

/-! ## The programs -/

/-- `anPoly` without FMA, in the context `[rl, r]`: `(v, c)`. -/
def tanNfPolyIR : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "Polynomials without FMA: v ~ sin r - r + rl and c ~ cos r - 1.") <|
    .let_ "z" (.mul64 (v# 1) (v# 1))
  (.let_ "r3" (.mul64 (v# 2) (v# 0))
  (.let_ "z4" (.mul64 (v# 1) (v# 1))
  (.let_ "v" (maIR false (v# 1) (maIR false (v# 2) (maIR false (v# 2) (.f64 wS3) (.f64 wS2)) (.f64 wS1))
      (v# 3))
  (.let_ "c" (.mul64 (v# 3) (maIR false (v# 1) (.f64 wqC6) (maIR false (v# 3) (.f64 wqC4) (.f64 wNH))))
    (.tcons (v# 1) (.tcons (v# 0) .tnil))))))

theorem tanNfPolyIR_evalM (m : Mode) (pool : Nat → Binary32) (r rl : Binary64) :
    tanNfPolyIR.evalM m pool (.cons rl (.cons r .nil)) =
      ((anPoly m false r rl).1, (anPoly m false r rl).2, ()) := by
  simp only [tanNfPolyIR, Exp.evalM, maIR_evalM, Env.get, anPoly]

/-- `(q, t)`, in the context `[ax, ux, x]`. -/
def tanNfQTIR (ws : List (BitVec 64)) : Exp [.u64, .u64, .f64] (.tup [.f64, .f64]) :=
  .unpack (ts := [.u32, .f64, .f64]) (names := ["i", "rh", "rl"])
    (.call (ps := [.f64, .u64, .u64]) (params := ["x", "ux", "ax"]) "trig64_any_nf_red" .hot nfRedMIR
      (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil))))
    -- [rl, rh, i, …]
    (.let_ "r" (.add64 (v# 1) (v# 0))
    (.unpack (ts := [.f64, .f64]) (names := ["v", "c"])
      (.call (ps := [.f64, .f64]) (params := ["r", "rl"]) "tan64_any_nf_poly" .hot tanNfPolyIR
        (.tcons (v# 0) (.tcons (v# 1) .tnil)))
      -- [c, v, r, rl, rh, i, …]
      (anRowCall ws false (v# 5) (v# 4) (v# 1) (v# 0)
        -- [l1, h1, c, v, r, rl, rh, i, …]
        (anRowCall ws false (.iadd (v# 7) (.word (64#32))) (v# 6) (v# 3) (v# 2)
          -- [l2, h2, l1, h1, …]
          (qtNfCall (v# 3) (v# 2) (v# 1) (v# 0)
            (.tcons (v# 1) (.tcons (v# 0) .tnil)))))))

theorem tanNfQTIR_evalM (ws : List (BitVec 64)) (m : Mode) (x : Binary64) :
    (tanNfQTIR ws).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) =
      ((tanNfQT ws m x).1, (tanNfQT ws m x).2, ()) := by
  have h := nfRedMIR_evalM m x
  simp only [tanNfQTIR, env3, Exp.evalM, Env.get, Env.pushT, List.reverseAux]
  rw [h]
  simp only [tanNfPolyIR_evalM, anRowCall_evalM, qtNfCall_evalM, Exp.evalM, Env.get]
  simp only [tanNfQT, anNfHL, anKer_eq_anRow, BitVec.add_zero]

/-- The faithful program. -/
def tanNfFn (ws : List (BitVec 64)) (name : String) : Fn1D := ⟨name,
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word (0x7fffffffffffffff#64)))
    (.ite (.expect (.ult (v# 0) (.word (0x3e50000000000001#64))) false)
      (.note (.rem "tan x rounds to x or its neighbour up to 2^-26.") (v# 2))
      (.unpack (ts := [.f64, .f64]) (names := ["q", "t"]) (tanNfQTIR ws) fixDDIR)))⟩

theorem tanNfFn_runM (ws : List (BitVec 64)) (name : String) (m : Mode) (x : Binary64) :
    (tanNfFn ws name).runM m x = tanNfF ws m x := by
  have h := tanNfQTIR_evalM ws m x
  unfold env3 at h
  unfold tanNfFn Fn1D.runM tanNfF alt64Cond wTanNfTiny
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  split_ifs with h1
  · rfl
  · rw [h]; exact fixDDIR_evalM ..

/-- The rounded program. -/
def tanNfCRFn (ws : List (BitVec 64)) (name : String) : Fn1D := ⟨name,
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word (0x7fffffffffffffff#64)))
    (.ite (.expect (.ult (v# 0) (.word (0x3e40000000000000#64))) false)
      (.note (.rem "tan x is just beyond x away from zero below 2^-27.") (subStepIR true (v# 1) (v# 2)))
      (.note (.rem "The kernel runs on 1 where the step is taken: no underflow in a vector's other lanes.")
        (.let_ "y" (.ite (.ult (v# 0) (.word (0x3e40000000000000#64))) (.f64 0x3ff0000000000000) (v# 2))
        (.unpack (ts := [.f64, .f64]) (names := ["q", "t"])
          (.call (ps := [.f64, .u64, .u64]) (params := ["x", "ux", "ax"]) "tan64_any_nf_qt" .hot (tanNfQTIR ws)
            (.tcons (v# 0) (.tcons (.bits64 (v# 0))
              (.tcons (.and (.bits64 (v# 0)) (.word (0x7fffffffffffffff#64))) .tnil))))
          (zivDDNIR wTanE))))))⟩

theorem tanNfCRFn_runM (ws : List (BitVec 64)) (name : String) (m : Mode) (x : Binary64) :
    (tanNfCRFn ws name).runM m x = tanNfCR ws m x := by
  have h := tanNfQTIR_evalM ws m (tanNfArg x)
  unfold env3 tanNfArg alt64Cond wAnLo at h
  unfold tanNfCRFn Fn1D.runM tanNfCR tanNfArg alt64Cond wAnLo
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  split_ifs at h ⊢ with h1
  · exact subStepIR_evalM _ _ _ _ _ _ rfl
  · erw [h]; exact zivDDNIR_evalM ..

/-! ## The interval version -/

/-- The tiny and the special inputs. -/
def tanRestIR : Exp [.u64, .u64, .f64] (.tup [.f64, .f64]) :=
  .ite (.ult (v# 0) (.word (0x7ff0000000000000#64)))
    (.note (.rem "|x| < 2^-27: tan x is between x and the next double away from zero (zeros: both ends \
      are x).")
      (.let_ "x" (v# 2) (.let_ "e" (.bits64 (v# 0)) endsSIR)))
    nanEndsIR

/-- `tan_in` on a program `hl` of `q + t`, `wE` the word of the width of its test. -/
def tanInFnM (hl : Exp [.u64, .u64, .f64] (.tup [.f64, .f64])) (wE : Nat) (name : String) : Fn1DI :=
  ⟨name, inShellIR "tan_in: the two neighboring doubles around tan x, the lower one first. The float \
      operations may round in any mode." (midIR (BitVec.ofNat 64 (996 * 2 ^ 52)) (BitVec.ofNat 64 ((2047 - 996) * 2 ^ 52)))
    hl wE (truncEndsIR (.let_ "ux" (v# 7) (.let_ "hb" (.bits64 (v# 2)) (accTSCall _)))) tanRestIR⟩

end Mathri.Tan
