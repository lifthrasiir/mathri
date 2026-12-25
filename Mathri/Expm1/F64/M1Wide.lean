/-
The fast paths of the binary64 `b^x - 1` (`Mathri.Expm1.F64.M1Fn`) past the range where `t - 1` is
exact: `A = RN(t - 1)` with its error `e` by two-sum, up to `t = 2^1000`,

    A = t - 1;  e = (t - (A - (A - t))) + (-1 - (A - t))      A + e = t - 1 exactly
    pN:  A + (t·q + e)
    cr:  d = t·D;  A + (t·q + (e - d)), if it equals A + (t·q + (e + d)), else slow(x)
    in:  w = (half a unit of A) - t·D
         [A + (t·q + (e - w)), A + (t·q + (e + w))] if they are neighbours, else slow(x)

with `t·q + c` one FMA, or a product and a sum (`m1Mac`): the same models and proofs serve both. So a
vector whose inputs are spread over `±20` stays on the fast path, where the narrow one would run the
slow program as well. A negative `x` has a limit of
its own (`hn`): `cr` needs `t ≥ 2^-37`, below which the rounding of `e`, at the scale of `-1`, would pass
`D·t`, and past about `t = 2^-53` the neighbour test fails and `pN` returns `-1` at once (`m1NegFn`).

The proofs are in `Mathri.Expm1.F64.M1WideEnd`, `M1WideIn` and `M1WideRng`.
-/
module

public import Mathri.Expm1.F64.M1Fn
public import Mathri.F64.NbrIR

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats

/-! ## The models -/

/-- The word of `-1`. -/
def wM1 : Nat := 0xbff0000000000000
/-- The word of `2^-60`. -/
def wM60 : Nat := 0x3c30000000000000

/-- `53·2^52 + 16`: `nbrHalf` is then `2^i·(1 - 2^-49)`. -/
def wNbrMW : BitVec 64 := 0x0350000000000010#64

/-- `t·q + c`, with one rounding or two. -/
def m1Mac (fma : Bool) (t q c : Binary64) : Binary64 :=
  if fma then ExecFloat.Binary.fma t q c else t * q + c

/-- The error of `A = t - 1` (two-sum). -/
def m1E (t A : Binary64) : Binary64 := (t - (A - (A - t))) + (d64 wM1 - (A - t))

/-- The rounding of `t - 1 + t·q` when it passes the rounding test, else `z`. -/
def m1WCR (fma : Bool) (D : Nat) (t q z : Binary64) : Binary64 :=
  let A := t + d64 wM1
  let e := m1E t A
  let d := t * d64 D
  if BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (A + m1Mac fma t q (e - d))) =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (A + m1Mac fma t q (e + d)))
  then A + m1Mac fma t q (e - d) else z

/-- `t - 1 + t·q`. -/
def m1WP (fma : Bool) (t q : Binary64) : Binary64 :=
  (t + d64 wM1) + m1Mac fma t q (m1E t (t + d64 wM1))

/-- The ends of `t - 1 + t·q`. -/
def m1WIn (fma : Bool) (D : Nat) (t q : Binary64) : Binary64 × Binary64 :=
  let A := t + d64 wM1
  let e := m1E t A
  let w := nbrHalf wNbrMW A - t * d64 D
  (A + m1Mac fma t q (e - w), A + m1Mac fma t q (e + w))

/-- `fast` where the word of `|x|` is in `[lo, hi)`, or `[lo, hn)` for a negative `x`. -/
def m1Shell2F {α : Type} (lo hi hn : BitVec 64) (fast slow : Binary64 → α) (x : Binary64) : α :=
  if ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - lo).toNat <
      (if (0x7fffffffffffffff#64).toNat < (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat
        then hn - lo else hi - lo).toNat then fast x
  else slow x

/-! ## The programs -/

/-- `m1Shell2F` as a program: one limit, selected by the sign. -/
def m1Shell2IR {τ : Ty} (lo hi hn : BitVec 64) (fast slow : Exp [.f64] τ) : Exp [.f64] τ :=
  .ite (.ult (.isub (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word lo))
    (.ite (.ult (.word 0x7fffffffffffffff#64) (.bits64 (v# 0))) (.word (hn - lo)) (.word (hi - lo))))
    fast slow

/-- `t·q + c`. -/
def m1MacIR (fma : Bool) {Γ : List Ty} (t q c : Exp Γ .f64) : Exp Γ .f64 :=
  if fma then .fma64 t q c else .add64 (.mul64 t q) c

/-- `A`, `b = A - t` and `e`, then `c` on `[e, b, A, …]`. -/
def m1EIR {Γ : List Ty} {τ : Ty} (t : Var Γ .f64) (c : Exp (.f64 :: .f64 :: .f64 :: Γ) τ) : Exp Γ τ :=
  -- A: [A, …]
  .note (.rem "\nA + e = t - 1 exactly (two-sum).") <|
  .let_ "A" (.add64 (.var t) (.f64 wM1))
  -- b: [b, A, …]
  (.let_ "b" (.sub64 (v# 0) (.var t.succ))
  -- e: [e, b, A, …]
  (.let_ "e" (.add64 (.sub64 (.var t.succ.succ) (.sub64 (v# 1) (v# 0))) (.sub64 (.f64 wM1) (v# 0))) c))

/-- The fast path of the correctly rounded program. -/
def m1WCRIR (fma : Bool) (K : M1Ker) (D : Nat) (slow : Fn1D) (slowName : String) : Exp [.f64] .f64 :=
  (K.ir (m1EIR K.t
    -- d: [d, e, b, A, …]
    (.note (.rem "\nRounding test: the result if e - d and e + d give the same double") <|
      .note (.rem "A + (t*q + e -+ d), d a bound of the error; else the slower program (cold).") <|
      .let_ "d" (.mul64 (.var K.t.succ.succ.succ) (.f64 D))
    -- y: [y, d, e, b, A, …]
    (.let_ "y" (.add64 (v# 3) (m1MacIR fma (.var K.t.succ.succ.succ.succ) (.var K.q.succ.succ.succ.succ)
        (.sub64 (v# 1) (v# 0))))
      (.ite (.eq (.bits64 (v# 0)) (.bits64 (.add64 (v# 4)
          (m1MacIR fma (.var K.t.succ.succ.succ.succ.succ) (.var K.q.succ.succ.succ.succ.succ)
            (.add64 (v# 2) (v# 1)))))) (v# 0)
        (slow.cold slowName (.var K.x.succ.succ.succ.succ.succ)))))))

/-- Correctly rounded, given a correctly rounded `slow`: on `[lo, hi)`, or `[lo, hn)` for a negative `x`. -/
def m1WCRFn (fma : Bool) (K : M1Ker) (lo hi hn : BitVec 64) (D : Nat) (slow : Fn1D)
    (slowName name : String) : Fn1D :=
  ⟨name, m1Shell2IR lo hi hn (m1WCRIR fma K D slow slowName) slow.body⟩

/-- The kernel's result, with no test. -/
def m1WPFn (fma : Bool) (K : M1Ker) (lo hi hn : BitVec 64) (slow : Fn1D) (name : String) : Fn1D :=
  ⟨name, m1Shell2IR lo hi hn
    (K.ir (m1EIR K.t
      (.note (.rem "\nA + (t*q + e); no test.") <|
        .add64 (v# 2) (m1MacIR fma (.var K.t.succ.succ.succ) (.var K.q.succ.succ.succ) (v# 0)))))
    slow.body⟩

/-- The two ends, with the neighbour test. -/
def m1WInFn (fma : Bool) (K : M1Ker) (lo hi hn : BitVec 64) (D : Nat) (slow : Fn1DI)
    (slowName name : String) : Fn1DI :=
  ⟨name, m1Shell2IR lo hi hn
    (K.ir (m1EIR K.t
      -- w: [w, e, b, A, …]
      (.note (.rem "\nThe ends A + (t*q + e -+ w), w = just below half an ulp of A, less a bound") <|
        .note (.rem "of the error. Where they are not neighbours: the slower program (cold).") <|
        .let_ "w" (.sub64 (Mathri.F64.nbrHalfIR wNbrMW (v# 2)) (.mul64 (.var K.t.succ.succ.succ) (.f64 D)))
      -- lo: [lo, w, e, b, A, …]
      (.let_ "lo" (.add64 (v# 3) (m1MacIR fma (.var K.t.succ.succ.succ.succ) (.var K.q.succ.succ.succ.succ)
          (.sub64 (v# 1) (v# 0))))
      -- hi: [hi, lo, w, e, b, A, …]
      (.let_ "hi" (.add64 (v# 4) (m1MacIR fma (.var K.t.succ.succ.succ.succ.succ)
          (.var K.q.succ.succ.succ.succ.succ) (.add64 (v# 2) (v# 1))))
        (Mathri.F64.nbrEndSIR (slow.cold slowName (.var K.x.succ.succ.succ.succ.succ.succ))))))))
    slow.body⟩

theorem m1MacIR_eval (fma : Bool) {Γ : List Ty} (t q c : Exp Γ .f64) (ρ : Env Γ) :
    (m1MacIR fma t q c).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      m1Mac fma (t.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
        (q.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
        (c.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) := by
  cases fma <;> rfl

/-- `-1`, inexact, below `-Hn` (its word `wn`), where `-1` is faithful, and at `-∞`; `slow` elsewhere. By the
word of `x`: a floating-point comparison would raise invalid on NaN. -/
def m1NegFn (wn : Nat) (slow : Fn1D) : Fn1D :=
  ⟨slow.name, .note (.rem "Far below 0 the result is -1 (inexact).") <|
  .ite (.ult (.isub (.bits64 (v# 0)) (.word (BitVec.ofNat 64 (wn + 1))))
    (.word (BitVec.ofNat 64 (0xfff0000000000000 - wn)))) (.add64 (.f64 wM1) (.f64 wM60)) slow.body⟩

section run
variable (K : M1Ker) (lo hi : BitVec 64) (D : Nat) (slowName name : String) (x : Binary64)

theorem m1WCRFn_run (fma : Bool) (hn : BitVec 64) (slow : Fn1D) :
    (m1WCRFn fma K lo hi hn D slow slowName name).run x =
      m1Shell2F lo hi hn (fun x => m1WCR fma D (K.T x) (K.Q x) (slow.run x)) slow.run x := by
  unfold m1WCRFn m1WCRIR m1Shell2IR m1EIR m1Shell2F Fn1D.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, K.ir_eval, m1MacIR_eval, Fn1D.cold_eval, K.x_get]
  rfl

theorem m1WPFn_run (fma : Bool) (hn : BitVec 64) (slow : Fn1D) :
    (m1WPFn fma K lo hi hn slow name).run x =
      m1Shell2F lo hi hn (fun x => m1WP fma (K.T x) (K.Q x)) slow.run x := by
  unfold m1WPFn m1Shell2IR m1EIR m1Shell2F Fn1D.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, K.ir_eval, m1MacIR_eval]
  rfl

theorem m1WInFn_run (fma : Bool) (hn : BitVec 64) (slow : Fn1DI) :
    (m1WInFn fma K lo hi hn D slow slowName name).run x =
      m1Shell2F lo hi hn (fun x => nbrSelS (m1WIn fma D (K.T x) (K.Q x)) (slow.run x)) slow.run x := by
  unfold m1WInFn m1Shell2IR m1EIR m1Shell2F Fn1DI.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, K.ir_eval, Mathri.F64.nbrEndSIR,
    Mathri.F64.nbrHalfIR, m1MacIR_eval, Fn1DI.cold_eval, K.x_get]
  unfold nbrSelS m1WIn nbrOKS m1E nbrHalf M1Ker.T M1Ker.Q
  dsimp only
  generalize (if (0x7fffffffffffffff#64).toNat < (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat
    then hn - lo else hi - lo) = sp
  split_ifs <;> rfl

theorem m1NegFn_run (wn : Nat) (slow : Fn1D) :
    (m1NegFn wn slow).run x =
      if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) - BitVec.ofNat 64 (wn + 1)).toNat <
        (BitVec.ofNat 64 (0xfff0000000000000 - wn)).toNat then d64 wM1 + d64 wM60 else slow.run x := by
  unfold m1NegFn Fn1D.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]

end run

end Mathri.Expm1
