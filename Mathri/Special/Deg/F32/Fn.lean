/-
The binary32 `sind`, `cosd` and `tand` as MathriIR programs, on the tables and the kernel of
`sinf_cr`, as `sinpif` and the like (`Mathri.Pi.F32.Fn`):

    ux = bits(x); aw = the word of |x|, or from 2^39 on of a smaller binary32 equal modulo 360 (`dgW`)
    x not finite   → NaN
    otherwise      → on a, the binary32 of the word aw: the reduction t ≈ 32a/45 - K (`dgRed`), the
                     kernel at K (sind), K + 64 (cosd) or their quotient (tand), rounded to binary32;
                     the exceptions on aw; then for sind and tand the sign bit of x.

At `a = 180n` the kernel gives `+0` (sind) and `±1` (cosd); at `a = 180n + 90` it gives `±1` (sind)
and `+0` (cosd), so tand divides `+0` by `±1` or `±1` by `+0`: the values of `Mathri.Special.Deg.Spec`,
which `Mathri.Pi.pfZeroOK` checks by evaluation.
-/
module

public import Mathri.Special.Deg.F32.Red
public import Mathri.Special.Deg.F32.Wrap
public import Mathri.Pi.F32.Fn

@[expose] public section

namespace Mathri.Special.Deg

open Mathri.IR Mathri.Pi Mathri.Sin Mathri.Tan Mathri.Cos Mathri.F64 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

/-! ## The Lean model -/

/-- The positive path on `a`: the reduction, the value, the rounding, the exceptions. -/
def dgPos (W : CRWords) (fn : PiFn) (ex : List (BitVec 32 × BitVec 32)) (aw : BitVec 32)
    (a : Binary32) : Binary32 :=
  crCosExF ex aw (rndF (pfVal W fn (dgRed a).1 (pfIdx (dgRed a).2)))

/-- The whole function, with the exceptions `ex` (`(a, RN(f(a)))` as words). -/
def dgF (W : CRWords) (fn : PiFn) (ex : List (BitVec 32 × BitVec 32)) (x : Binary32) : Binary32 :=
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x7f800000#32).toNat then
    pfSign fn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
      (dgPos W fn ex (dgW (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32))
        (ExecFloat.Binary.ofNatBits
          (dgW (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32)).toNat))
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-! ## The program -/

/-- `dgW` of the word at variable 0. -/
def dgWIR {Γ : List Ty} : Exp (.u32 :: Γ) .u32 :=
  .let_ "" (.isub (v# 0) (.imul (.shr (.imul (.isub (.shr (v# 0) 23) (.word 154#32)) (.word 43#32)) 9)
    (.word 0x06000000#32)))
  (.ite (.ult (v# 1) (.word 0x53000000#32)) (v# 1) (v# 0))

theorem dgWIR_eval {Γ : List Ty} (pool : Nat → Binary32) (ax : BitVec 32) (ρ : Env Γ) :
    dgWIR.evalP pool (.cons ax ρ) = dgW ax := by
  simp only [dgWIR, Exp.evalP, Env.get, decide_eq_true_eq]; rfl

/-- `dgR` of the binary32 at variable 0. -/
def dgRIR {Γ : List Ty} : Exp (.f32 :: Γ) .f64 :=
  .let_ "" (.ext (v# 0))
  (.let_ "" (.sub64 (v# 0) (.mul64 (.sub64 (.add64 (.mul64 (v# 0) (.f64 wI360)) (.f64 wC)) (.f64 wC))
      (.f64 w360)))
    (.ite (.ult (.bits (v# 2)) (.word 0x4e800000#32)) (v# 1) (v# 0)))

theorem dgRIR_eval {Γ : List Ty} (a : Binary32) (ρ : Env Γ) :
    dgRIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) = dgR a := by
  simp only [dgRIR, Exp.evalP, Env.get, decide_eq_true_eq]; rfl

/-- The reduction of the binary32 at variable 0, passing `[y, kf, r, a, …]` to `k`. -/
def dgYIR {Γ : List Ty} {s : Ty} (k : Exp (.f64 :: .f64 :: .f64 :: .f32 :: Γ) s) : Exp (.f32 :: Γ) s :=
  .let_ "" dgRIR
  (.let_ "" (.add64 (.mul64 (v# 0) (.f64 wKD)) (.f64 wC))
  (.let_ "" (.sub64 (.mul64 (v# 1) (.f64 w32)) (.mul64 (.sub64 (v# 0) (.f64 wC)) (.f64 w45))) k))

theorem dgYIR_eval {Γ : List Ty} {s : Ty} (k : Exp (.f64 :: .f64 :: .f64 :: .f32 :: Γ) s)
    (a : Binary32) (ρ : Env Γ) :
    (dgYIR k).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) =
      k.evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons (dgY (dgR a)).1 (.cons (dgY (dgR a)).2 (.cons (dgR a) (.cons a ρ)))) := by
  simp only [dgYIR, Exp.evalP, Env.get, dgRIR_eval]; rfl

/-- The value before the final rounding, in the context `[aw, ux, x]`. -/
def dgValIR (W : CRWords) (fn : PiFn) : Exp [.u32, .u32, .f32] .f64 :=
  .let_ "" (.ofBits (v# 0))
  (dgYIR (.let_ "" (.div64 (v# 0) (.f64 w45)) (.let_ "" (.trunc (.bits64 (v# 2))) (pfValIR W fn))))

theorem dgValIR_eval (W : CRWords) (fn : PiFn) (aw ux : BitVec 32) (x : Binary32) :
    (dgValIR W fn).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons aw (.cons ux (.cons x .nil))) =
      pfVal W fn (dgRed (ExecFloat.Binary.ofNatBits aw.toNat)).1
        (pfIdx (dgRed (ExecFloat.Binary.ofNatBits aw.toNat)).2) := by
  simp only [dgValIR, Exp.evalP, Env.get, dgYIR_eval, pfValIR_eval]; rfl

/-- The whole program, with the exceptions `ex` (by the hash `H` where it serves). -/
def dgIR (W : CRWords) (fn : PiFn) (ex : List (BitVec 32 × BitVec 32)) (H : ExHash) :
    Exp [.f32] .f32 :=
  .let_ "" (.bits (v# 0))
  (.let_ "" (.let_ "" (.and (v# 0) (.word 0x7fffffff#32)) dgWIR)
    (.ite (.ult (.and (v# 1) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
      (pfSignIR fn (crCosExIR ex H (.rnd (dgValIR W fn))))
      (.flag .invalid (v# 2) (.ofBits (.word 0x7fc00000#32)))))

/-- The function an instance names. -/
def dgFn (W : CRWords) (fn : PiFn) (ex : List (BitVec 32 × BitVec 32)) (name : String)
    (H : ExHash := .empty) : Fn1 :=
  ⟨name, dgIR W fn ex H⟩

theorem dgFn_run (W : CRWords) (fn : PiFn) (ex : List (BitVec 32 × BitVec 32)) (name : String)
    (H : ExHash) (x : Binary32) : (dgFn W fn ex name H).run x = dgF W fn ex x := by
  cases fn <;>
  · unfold dgFn Fn1.run Exp.eval dgIR
    simp only [pfSignIR, Exp.evalP, Env.get, crCosExIR_eval, decide_eq_true_eq, dgWIR_eval,
      dgValIR_eval]
    unfold dgF dgPos pfSign
    rfl

end Mathri.Special.Deg
