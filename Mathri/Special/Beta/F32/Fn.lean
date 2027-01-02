/-
`betaf` from binary64 `tgamma`, `log`, `log1p` and `exp`, whose bodies the program calls (`btfFn`). With
`h ≥ l` the two arguments in binary64, `s = RN(h + l)` and `c(y) = (1/12 - 1/(360·y²))/y`:

    h < 80      rnd((tgamma(h)/tgamma(s))·tgamma(l))
    l < 80      rnd(tgamma(l)·exp(-L)),  L = ((h - 1/2)·log1p(l/h) + (l·log(s) - l)) + (c(s) - c(h))
    otherwise   +0

The second is Stirling's series of `Γ(h)/Γ(h + l)`. It has an FMA only where one of the four has.

`mathri_betaf_p0` runs it on the arguments that `Mathri.Special.Beta.F32.rowFn` does not take.
-/
module

public import Mathri.Special.Beta.Spec
public import Mathri.Special.F64.CallD
public import Mathri.F32.Word

@[expose] public section

namespace Mathri.Special.Beta.F32

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- `(1/12 - (1/360)/(y·y))/y`. -/
def corF (y : Binary64) : Binary64 :=
  (d64 0x3fb5555555555555 - d64 0x3f66c16c16c16c17 / (y * y)) / y

def corIR {Γ : List Ty} (Y : Var Γ .f64) : Exp Γ .f64 :=
  .div64 (.sub64 (.f64 0x3fb5555555555555) (.div64 (.f64 0x3f66c16c16c16c17) (.mul64 (.var Y) (.var Y)))) (.var Y)

/-- `L`, on `h`, `l` and `s`. -/
def bigF (lg lp : Binary64 → Binary64) (h l s : Binary64) : Binary64 :=
  ((h - d64 0x3fe0000000000000) * lp (l / h) + (l * lg s - l)) + (corF s - corF h)

/-- `L` in the context `[s, l, h, …]`. -/
def bigIR {Γ : List Ty} (nlg nlp : String) (lg lp : Fn1D) : Exp (.f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .add64 (.add64 (.mul64 (.sub64 (v# 2) (.f64 0x3fe0000000000000)) (callD nlp lp (.div64 (v# 1) (v# 2))))
      (.sub64 (.mul64 (v# 1) (callD nlg lg (v# 0))) (v# 1)))
    (.sub64 (corIR .zero) (corIR (.succ (.succ .zero))))

/-- The kernel on `h ≥ l`. -/
def kerF (tg ex lg lp : Binary64 → Binary64) (h l : Binary64) : Binary32 :=
  if h < d64 0x4054000000000000 then rndF (tg h / tg (h + l) * tg l)
  else if l < d64 0x4054000000000000 then rndF (tg l * ex (-bigF lg lp h l (h + l)))
  else F32.zero32

/-- The names of the C functions of `tgamma`, `exp`, `log` and `log1p`. -/
structure Names where
  tg : String
  ex : String
  lg : String
  lp : String

/-- The kernel in the context `[l, h, …]`. -/
def kerIR {Γ : List Ty} (n : Names) (tg ex lg lp : Fn1D) : Exp (.f64 :: .f64 :: Γ) .f32 :=
  .ite (.lt64 (v# 1) (.f64 0x4054000000000000))
    (.rnd (.mul64 (.div64 (callD n.tg tg (v# 1)) (callD n.tg tg (.add64 (v# 1) (v# 0)))) (callD n.tg tg (v# 0))))
    (.ite (.lt64 (v# 0) (.f64 0x4054000000000000))
      (.let_ "" (.add64 (v# 1) (v# 0))
        (.rnd (.mul64 (callD n.tg tg (v# 1)) (callD n.ex ex (.neg64 (bigIR n.lg n.lp lg lp))))))
      (.f32 0))

theorem kerIR_eval {Γ : List Ty} (n : Names) (tg ex lg lp : Fn1D) (h l : Binary64) (ρ : Env Γ) :
    (kerIR n tg ex lg lp).eval (.cons l (.cons h ρ)) = kerF tg.run ex.run lg.run lp.run h l := by
  unfold kerIR kerF
  simp only [Exp.eval, Exp.evalP, Env.get, decide_eq_true_eq]
  split_ifs <;> rfl

/-- NaN, negative or `-∞`, by the word. -/
def badW (u : BitVec 32) : Bool :=
  if u = 0x80000000#32 then false else decide ((0x7f800000#32).toNat < u.toNat)

def badIR {Γ : List Ty} (u : Var Γ .u32) : Exp Γ .bool :=
  .ite (.eq (.var u) (.word (0x80000000#32))) (.bconst false) (.ult (.word (0x7f800000#32)) (.var u))

/-- The arguments that are not finite and positive, on their words; `k` where both are. -/
def shF (ua ub : BitVec 32) (k : Binary32) : Binary32 :=
  if badW ua = true then ExecFloat.Binary.ofNatBits 0x7fc00000
  else if badW ub = true then ExecFloat.Binary.ofNatBits 0x7fc00000
  else if ua &&& 0x7fffffff#32 = 0#32 then
    (if ub = 0x7f800000#32 then ExecFloat.Binary.ofNatBits 0x7fc00000 else F32.inf32)
  else if ub &&& 0x7fffffff#32 = 0#32 then
    (if ua = 0x7f800000#32 then ExecFloat.Binary.ofNatBits 0x7fc00000 else F32.inf32)
  else if ua = 0x7f800000#32 then F32.zero32
  else if ub = 0x7f800000#32 then F32.zero32
  else k

/-- The kernel on `a` and `b`. -/
def ordF (tg ex lg lp : Binary64 → Binary64) (a b : Binary32) : Binary32 :=
  if extF a < extF b then kerF tg ex lg lp (extF b) (extF a) else kerF tg ex lg lp (extF a) (extF b)

/-- The kernel on `a` and `b`, in the context `[ub, ua, b, a]`. -/
def ordIR (n : Names) (tg ex lg lp : Fn1D) : Exp [.u32, .u32, .f32, .f32] .f32 :=
  .let_ "" (.ite (.lt64 (.ext (v# 3)) (.ext (v# 2))) (.ext (v# 2)) (.ext (v# 3)))
    (.let_ "" (.ite (.lt64 (.ext (v# 4)) (.ext (v# 3))) (.ext (v# 4)) (.ext (v# 3))) (kerIR n tg ex lg lp))

def nanIR {Γ : List Ty} : Exp Γ .f32 := .ofBits (.word (0x7fc00000#32))
def infIR {Γ : List Ty} : Exp Γ .f32 := .ofBits (.word (0x7f800000#32))

/-- The program. -/
def btfFn (name : String) (n : Names) (tg ex lg lp : Fn1D) : Fn2 :=
  ⟨name, .let_ "" (.bits (v# 1)) (.let_ "" (.bits (v# 1))
    (.ite (badIR (.succ .zero)) nanIR (.ite (badIR .zero) nanIR
      (.ite (.eq (.and (v# 1) (.word (0x7fffffff#32))) (.word (0#32)))
        (.ite (.eq (v# 0) (.word (0x7f800000#32))) nanIR infIR)
        (.ite (.eq (.and (v# 0) (.word (0x7fffffff#32))) (.word (0#32)))
          (.ite (.eq (v# 1) (.word (0x7f800000#32))) nanIR infIR)
          (.ite (.eq (v# 1) (.word (0x7f800000#32))) (.f32 0)
            (.ite (.eq (v# 0) (.word (0x7f800000#32))) (.f32 0) (ordIR n tg ex lg lp))))))))⟩

theorem ordIR_eval (n : Names) (tg ex lg lp : Fn1D) (a b : Binary32) (ua ub : BitVec 32) :
    (ordIR n tg ex lg lp).eval (.cons ub (.cons ua (.cons b (.cons a .nil)))) =
      ordF tg.run ex.run lg.run lp.run a b := by
  have e' := fun h l (ρ : Env [.u32, .u32, .f32, .f32]) => kerIR_eval n tg ex lg lp h l ρ
  simp only [Exp.eval] at e'
  unfold ordIR ordF
  simp only [Exp.eval, Exp.evalP, Env.get, decide_eq_true_eq, e']
  change kerF _ _ _ _ (if extF a < extF b then extF b else extF a) (if extF a < extF b then extF a else extF b) = _
  split_ifs <;> rfl

theorem btfFn_run (name : String) (n : Names) (tg ex lg lp : Fn1D) (a b : Binary32) :
    (btfFn name n tg ex lg lp).run a b =
      shF (F32.wordOf a) (F32.wordOf b) (ordF tg.run ex.run lg.run lp.run a b) := by
  have e := ordIR_eval n tg ex lg lp a b (F32.wordOf a) (F32.wordOf b)
  rw [← e]
  unfold Fn2.run btfFn shF badW badIR nanIR infIR F32.wordOf
  simp only [Exp.eval, Exp.evalP, Env.get, decide_eq_true_eq]
  split_ifs <;> rfl

end Mathri.Special.Beta.F32
