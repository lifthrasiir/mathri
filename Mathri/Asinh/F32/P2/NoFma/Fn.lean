/-
The FMA-free binary32 `asinhf_p2`, `acoshf_p2` and `atanhf_p2` as MathriIR programs, and their Lean
models. They keep the binary64 arguments of `<f>_p0` (`Mathri.Asinh.F32.Fn`) and take `log(1 + u)`
from the FMA-free binary64 kernel of `logf_p0` (`Mathri.Log2.l2nKerF`, a binary32 argument) on
`s = RN32(1 + u)`, with a correction for what `s` loses:

    s = RN32(1 + u),  d = ((1 - s) + u)/s
    L(u) = K(s)·LN2 + d                 K: log2 on a binary32, LN2 = RN(log 2)

and on `a = |x|` (`x` itself for `acosh`), in binary64:

    asinhf, 2^-12 ≤ a < 2^30:          u = a + a²/(1 + √(1 + a²))      asinh a = log(1 + u)
    acoshf, 1 < x < 2^30:              t = x - 1, u = t + √(t·(t + 2))  acosh x = log(1 + u)
    atanhf, 2^-12 ≤ a < 1:             u = 2a/(1 - a)                   atanh a = log(1 + u)/2

then one rounding to binary32 and the sign of `x` back on the word. Every other input goes to a
fallback, `p0`. No FMA.
-/
module

public import Mathri.Asinh.F32.Fn
public import Mathri.Log.F32.Fn
public import Mathri.Log2.F32.P0.NoFma
public import Mathri.IR.Rename

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats
open Mathri.F32 (ofW sgnOr)

/-! ## The Lean model -/

/-- `L(u) ≈ log(1 + u)`. -/
def a2nL (W : L2Words) (q1 q2 q3 : Nat) (u : Binary64) : Binary64 :=
  let s := rndF (f64w wOne + u)
  let sd := extF s
  l2nKerF W q1 q2 q3 s * f64w Log.wLn2 + ((f64w wOne - sd) + u) / sd

/-- The fast path of `asinhf`. -/
def a2nAsinhFast (W : L2Words) (q1 q2 q3 : Nat) (x : Binary32) : Binary32 :=
  let a := ofW (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32)
  sgnOr (rndF (a2nL W q1 q2 q3
      (a + (a * a) / (f64w wOne + ExecFloat.Binary.sqrt (f64w wOne + a * a)))))
    (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))

/-- The fast path of `acoshf`. -/
def a2nAcoshFast (W : L2Words) (q1 q2 q3 : Nat) (x : Binary32) : Binary32 :=
  let t := extF x - f64w wOne
  rndF (a2nL W q1 q2 q3 (t + ExecFloat.Binary.sqrt (t * (t + f64w wTwo))))

/-- The fast path of `atanhf`. -/
def a2nAtanhFast (W : L2Words) (q1 q2 q3 : Nat) (x : Binary32) : Binary32 :=
  let a := ofW (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32)
  sgnOr (rndF (a2nL W q1 q2 q3 ((a + a) / (f64w wOne - a)) * f64w Sinh.wHalf))
    (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))

/-- The tests of the fast paths, on the word of `x`: `2^-12 ≤ |x| < 2^30`, `1 < x < 2^30`,
`2^-12 ≤ |x| < 1`. -/
def a2nAsinhCond (x : Binary32) : Prop :=
  ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) - 0x39800000#32).toNat <
    (0x15000000#32).toNat
def a2nAcoshCond (x : Binary32) : Prop :=
  (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - 0x3f800001#32).toNat < (0x0effffff#32).toNat
def a2nAtanhCond (x : Binary32) : Prop :=
  ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) - 0x39800000#32).toNat <
    (0x06000000#32).toNat

instance (x : Binary32) : Decidable (a2nAsinhCond x) := by unfold a2nAsinhCond; infer_instance
instance (x : Binary32) : Decidable (a2nAcoshCond x) := by unfold a2nAcoshCond; infer_instance
instance (x : Binary32) : Decidable (a2nAtanhCond x) := by unfold a2nAtanhCond; infer_instance

/-- The whole functions: the fast path, `slow` otherwise. -/
def a2nAsinhF (W : L2Words) (q1 q2 q3 : Nat) (slow : Binary32 → Binary32) (x : Binary32) :
    Binary32 :=
  if a2nAsinhCond x then a2nAsinhFast W q1 q2 q3 x else slow x
def a2nAcoshF (W : L2Words) (q1 q2 q3 : Nat) (slow : Binary32 → Binary32) (x : Binary32) :
    Binary32 :=
  if a2nAcoshCond x then a2nAcoshFast W q1 q2 q3 x else slow x
def a2nAtanhF (W : L2Words) (q1 q2 q3 : Nat) (slow : Binary32 → Binary32) (x : Binary32) :
    Binary32 :=
  if a2nAtanhCond x then a2nAtanhFast W q1 q2 q3 x else slow x

/-! ## The programs -/

/-- The context `[ux, x]` of the kernel of `logf_p0` under more bindings. -/
def a2nRen {Γ : List Ty} : Ren [.u32, .f32] (.u32 :: .f32 :: Γ) := fun v =>
  match v with
  | .zero => .zero
  | .succ .zero => .succ .zero

/-- `L(u)`, in a context `[u, …]`. -/
def a2nLIR (W : L2Words) (q1 q2 q3 : Nat) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- s: [u, …]
  .note (.rem "\nL(u) ~ log(1 + u) = log2(s)*log 2 + d, s = 1 + u rounded to float, d = ((1 -") <|
  .note (.rem "s) + u)/s corrects what s loses; k = log2 s from the float log2 kernel") <|
  .let_ "s" (.rnd (.add64 (.f64 wOne) (v# 0)))
  -- us: [s, u, …]
  (.let_ "us" (.bits (v# 0))
  -- k: [us, s, u, …]
  (.let_ "k" ((l2KerIRG W (l2nTailIR q1 q2 q3)).rename a2nRen)
  -- sd: [k, us, s, u, …]
  (.let_ "sd" (.ext (v# 2))
  -- [sd, k, us, s, u, …]
  (.add64 (.mul64 (v# 1) (.f64 Log.wLn2))
    (.div64 (.add64 (.sub64 (.f64 wOne) (v# 0)) (v# 4)) (v# 0))))))

/-- The fast path of `asinhf`, on `x`. -/
def a2nAsinhIR (W : L2Words) (q1 q2 q3 : Nat) : Exp [.f32] .f32 :=
  -- a: [x]
  .note (.rem "\nasinhf, a = |x|: arsinh a = log(1 + u), u = a + a^2/(1 + sqrt(1 + a^2))") <|
  .let_ "a" (.ext (.ofBits (.and (.bits (v# 0)) (.word 0x7fffffff#32))))
  -- a2: [a, x]
  (.let_ "a2" (.mul64 (v# 0) (v# 0))
  -- u: [a2, a, x]
  (.let_ "u" (.add64 (v# 1) (.div64 (v# 0)
      (.add64 (.f64 wOne) (.sqrt64 (.add64 (.f64 wOne) (v# 0))))))
  -- y: [u, a2, a, x]
  (.let_ "y" (a2nLIR W q1 q2 q3)
  -- [y, u, a2, a, x]
  (.note (.rem "round to float once, then put the sign of x back on the bits") <|
  .ofBits (.xor (.bits (.rnd (v# 0))) (.and (.bits (v# 4)) (.word 0x80000000#32)))))))

/-- The fast path of `acoshf`. -/
def a2nAcoshIR (W : L2Words) (q1 q2 q3 : Nat) : Exp [.f32] .f32 :=
  -- t: [x]
  .note (.rem "\nacoshf: arcosh x = log(1 + u), u = t + sqrt(t(t + 2)), t = x - 1") <|
  .let_ "t" (.sub64 (.ext (v# 0)) (.f64 wOne))
  -- u: [t, x]
  (.let_ "u" (.add64 (v# 0) (.sqrt64 (.mul64 (v# 0) (.add64 (v# 0) (.f64 wTwo)))))
  -- [u, t, x]
  (.rnd (a2nLIR W q1 q2 q3)))

/-- The fast path of `atanhf`. -/
def a2nAtanhIR (W : L2Words) (q1 q2 q3 : Nat) : Exp [.f32] .f32 :=
  -- a: [x]
  .note (.rem "\natanhf, a = |x|: artanh a = log(1 + u)/2, u = 2a/(1 - a)") <|
  .let_ "a" (.ext (.ofBits (.and (.bits (v# 0)) (.word 0x7fffffff#32))))
  -- u: [a, x]
  (.let_ "u" (.div64 (.add64 (v# 0) (v# 0)) (.sub64 (.f64 wOne) (v# 0)))
  -- y: [u, a, x]
  (.let_ "y" (.mul64 (a2nLIR W q1 q2 q3) (.f64 Sinh.wHalf))
  -- [y, u, a, x]
  (.ofBits (.xor (.bits (.rnd (v# 0))) (.and (.bits (v# 3)) (.word 0x80000000#32))))))

/-- The whole programs, around the program `slow` of the other inputs. -/
def a2nAsinhFn (W : L2Words) (q1 q2 q3 : Nat) (slow : Exp [.f32] .f32) (name : String) : Fn1 :=
  ⟨name, .ite (.ult (.isub (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word 0x39800000#32))
    (.word 0x15000000#32)) (a2nAsinhIR W q1 q2 q3) slow⟩
def a2nAcoshFn (W : L2Words) (q1 q2 q3 : Nat) (slow : Exp [.f32] .f32) (name : String) : Fn1 :=
  ⟨name, .ite (.ult (.isub (.bits (v# 0)) (.word 0x3f800001#32)) (.word 0x0effffff#32))
    (a2nAcoshIR W q1 q2 q3) slow⟩
def a2nAtanhFn (W : L2Words) (q1 q2 q3 : Nat) (slow : Exp [.f32] .f32) (name : String) : Fn1 :=
  ⟨name, .ite (.ult (.isub (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word 0x39800000#32))
    (.word 0x06000000#32)) (a2nAtanhIR W q1 q2 q3) slow⟩

/-! ## The programs compute the models -/

private theorem a2nLIR_eval (W : L2Words) (q1 q2 q3 : Nat) {Γ : List Ty} (u : Binary64)
    (ρ : Env Γ) :
    (a2nLIR W q1 q2 q3).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons u ρ) =
      a2nL W q1 q2 q3 u := by
  simp only [a2nLIR, Exp.evalP, Env.get]
  rw [Exp.rename_evalP _ _ a2nRen
    (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (rndF (f64w wOne + u))))
      (.cons (rndF (f64w wOne + u)) .nil)) _ (fun v => by
        rcases v with _ | (_ | v)
        · rfl
        · rfl
        · exact nomatch v),
    l2nKerIR_eval]
  rfl

private theorem a2nAsinhIR_eval (W : L2Words) (q1 q2 q3 : Nat) (x : Binary32) :
    (a2nAsinhIR W q1 q2 q3).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      a2nAsinhFast W q1 q2 q3 x := by
  simp only [a2nAsinhIR, Exp.evalP, Env.get, a2nLIR_eval]
  rfl

private theorem a2nAcoshIR_eval (W : L2Words) (q1 q2 q3 : Nat) (x : Binary32) :
    (a2nAcoshIR W q1 q2 q3).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      a2nAcoshFast W q1 q2 q3 x := by
  simp only [a2nAcoshIR, Exp.evalP, Env.get, a2nLIR_eval]
  rfl

private theorem a2nAtanhIR_eval (W : L2Words) (q1 q2 q3 : Nat) (x : Binary32) :
    (a2nAtanhIR W q1 q2 q3).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      a2nAtanhFast W q1 q2 q3 x := by
  simp only [a2nAtanhIR, Exp.evalP, Env.get, a2nLIR_eval]
  rfl

theorem a2nAsinhFn_run (W : L2Words) (q1 q2 q3 : Nat) {slow : Exp [.f32] .f32}
    {slowF : Binary32 → Binary32} (hs : ∀ x, slow.eval (.cons x .nil) = slowF x) (name : String)
    (x : Binary32) : (a2nAsinhFn W q1 q2 q3 slow name).run x = a2nAsinhF W q1 q2 q3 slowF x := by
  have h0 := hs x
  have h1 := a2nAsinhIR_eval W q1 q2 q3 x
  unfold Exp.eval at h0
  unfold a2nAsinhFn Fn1.run Exp.eval a2nAsinhF a2nAsinhCond
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, h0, h1]

theorem a2nAcoshFn_run (W : L2Words) (q1 q2 q3 : Nat) {slow : Exp [.f32] .f32}
    {slowF : Binary32 → Binary32} (hs : ∀ x, slow.eval (.cons x .nil) = slowF x) (name : String)
    (x : Binary32) : (a2nAcoshFn W q1 q2 q3 slow name).run x = a2nAcoshF W q1 q2 q3 slowF x := by
  have h0 := hs x
  have h1 := a2nAcoshIR_eval W q1 q2 q3 x
  unfold Exp.eval at h0
  unfold a2nAcoshFn Fn1.run Exp.eval a2nAcoshF a2nAcoshCond
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, h0, h1]

theorem a2nAtanhFn_run (W : L2Words) (q1 q2 q3 : Nat) {slow : Exp [.f32] .f32}
    {slowF : Binary32 → Binary32} (hs : ∀ x, slow.eval (.cons x .nil) = slowF x) (name : String)
    (x : Binary32) : (a2nAtanhFn W q1 q2 q3 slow name).run x = a2nAtanhF W q1 q2 q3 slowF x := by
  have h0 := hs x
  have h1 := a2nAtanhIR_eval W q1 q2 q3 x
  unfold Exp.eval at h0
  unfold a2nAtanhFn Fn1.run Exp.eval a2nAtanhF a2nAtanhCond
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, h0, h1]

end Mathri.Asinh
