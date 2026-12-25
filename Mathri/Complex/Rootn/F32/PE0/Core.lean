/-
The program of `crootnf_pe0` (`fn`) and what it computes (`body_eval`): `mainV` before the last
rounding on finite arguments, `specialV` at an infinity or a NaN.
-/
module

public import Mathri.Complex.Rootn.Promise
public import Mathri.Complex.Sqrt.F32.PE0.Fn
public import Mathri.Complex.Rootn.F32.Polar

@[expose] public section

namespace Mathri.Complex.Rootn.F32.PE0

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val zero64 rndF extF cvt64F)

/-! ## The program -/

/-- `n < 0`. -/
def negN {Γ : List Ty} (n : Exp Γ .u64) : Exp Γ .bool := .ult (.word 0x7fffffffffffffff#64) n

/-- Both parts from the real part and the magnitude of the imaginary one, whose sign is that of
`y·n`. -/
def finE {Γ : List Ty} (y : Exp Γ .f32) (n : Exp Γ .u64) (re im : Exp Γ .f64) :
    Exp Γ (.tup [.f32, .f32]) :=
  pairE (.rnd re)
    (.rnd (.ite (negN n) (.neg64 (sgXE y (abs64E im))) (sgXE y (abs64E im))))

/-- Both parts for a finite `z ≠ 0` and `n ∉ {0, 1, 2}`: `x = v# 2`, `y = v# 1`, `n = v# 0`. -/
def mainE (h a : Fn2D) (l e s c : Fn1D) : Exp [.u64, .f32, .f32] (.tup [.f32, .f32]) :=
  .let_ "xd" (.ext (v# 2)) (.let_ "ay" (abs64E (.ext (v# 2)))
    (.ite (.eq (v# 2) (.word 0xffffffffffffffff#64))
      (.note (.rem "n = -1: the parts of 1/z = conj(z)/|z|^2") <|
      .let_ "h2" (.add64 (.mul64 (v# 1) (v# 1)) (.mul64 (v# 0) (v# 0)))
        (finE (v# 4) (v# 3) (.div64 (v# 2) (v# 0)) (.div64 (v# 1) (v# 0))))
    (.ite (.eq (v# 2) (.word 0xfffffffffffffffe#64))
      (.note (.rem "n = -2: 1/sqrt(z) = conj(sqrt(z))/|z|") <|
      .let_ "h" (call2 h (v# 1) (v# 0)) (.unpack (names := ["p", "q"]) (partsE h (v# 2) (v# 1))
        (finE (v# 6) (v# 5) (.div64 (v# 1) (v# 2)) (.div64 (v# 0) (v# 2)))))
      (.note (.rem "modulus exp(log|z|/n), angle atan2(|y|, x)/|n|") <|
      .let_ "N" (.cvt64 (v# 2))
        (.let_ "r" (call1 e (.div64 (call1 l (call2 h (v# 2) (v# 1))) (v# 0)))
          (.let_ "t" (.div64 (call2 a (v# 2) (v# 3)) (abs64E (v# 1)))
            (finE (v# 6) (v# 5) (.mul64 (v# 1) (call1 c (v# 0)))
              (.mul64 (v# 1) (call1 s (v# 0))))))))))

/-- Both parts at `±0 ± i0`. -/
def zeroE : Exp [.u64, .f32, .f32] (.tup [.f32, .f32]) :=
  .note (.rem "+-0 +- i0: infinity and divide-by-zero for n < 0, else zero") <|
  .ite (negN (v# 0)) (pairE (.flag .divByZero (v# 2) (.f32 0x7f800000)) (.neg (v# 1)))
    (pairE (.f32 0) (v# 1))

/-- One part is infinite. -/
def anyInfE {Γ : List Ty} (x y : Exp Γ .f32) : Exp Γ .bool :=
  .ite (isInfE x) (.bconst true) (isInfE y)

/-- Both parts where `x` or `y` is infinite or NaN and `n ∉ {0, 1, 2}`. -/
def specialE : Exp [.u64, .f32, .f32] (.tup [.f32, .f32]) :=
  .ite (anyInfE (v# 2) (v# 1))
    (.note (.rem "an infinite part: a signed zero for n < 0, else an infinite modulus") <|
    .ite (negN (v# 0))
      (pairE (.ite (.eq (v# 0) (.word 0xffffffffffffffff#64)) (sgE (v# 2) (.f32 0)) (.f32 0))
        (.neg (sgE (v# 1) (.f32 0))))
      (pairE (.f32 0x7f800000)
        (.ite (isInfE (v# 1))
          (.ite (isFinE (v# 2)) (v# 1) (.ite (isInfE (v# 2)) (v# 1) (.sub (v# 2) (v# 1))))
          (.ite (isFinE (v# 1))
            (.ite (isNInfE (v# 2)) (sgE (v# 1) (.f32 0x7f800000)) (sgE (v# 1) (.f32 0)))
            (.sub (v# 1) (v# 1))))))
    (.note (.rem "a NaN and no infinity: NaN in both parts") <|
    pairE (.sub (v# 2) (v# 1)) (.sub (v# 2) (v# 1)))

/-- `crootnf` on the certified real functions. -/
def fn (h : Hypot.CertifiedHypotCR) (a : Atan2.CertifiedAtan2CR)
    (l : _root_.Mathri.Log.CertifiedLogCR) (e : _root_.Mathri.Exp.CertifiedExpCR)
    (s : Sin.CertifiedSin64CR) (c : Cos.CertifiedCos64CR) : Fn3NI where
  name := "mathri_crootnf_pe0"
  body := .note (.rem "n = 1: z itself; n = 0: NaN; n = 2: csqrtf") <|
    .ite (.eq (v# 0) (.word 1#64)) (pairE (v# 2) (v# 1))
    (.ite (.eq (v# 0) (.word 0#64)) (pairE (nanE (v# 2)) (nanE (v# 2)))
    (.ite (.eq (v# 0) (.word 2#64))
      (.call (ps := [.f32, .f32]) "crootnf_sqrt" .dontCare (Sqrt.F32.PE0.fn h).body
        (.tcons (v# 2) (.tcons (v# 1) .tnil)) (params := ["x", "y"]))
    (.ite (bothFinE (v# 2) (v# 1))
      (.ite (.ite (isZeroE (v# 2)) (isZeroE (v# 1)) (.bconst false)) zeroE
        (mainE h.fn a.fn l.fn e.fn s.fn c.fn))
      (.call (ps := [.f32, .f32, .u64]) "crootnf_special" .cold specialE
        (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil))) (params := ["x", "y", "n"])))))

/-! ## What it computes -/

/-- `m` with the sign of `y·n`. -/
def sgN (y : Binary32) (n : BitVec 64) (m : Binary64) : Binary64 :=
  if n.toInt < 0 then -(sgX y m) else sgX y m

abbrev env0 (x y : Binary32) (n : BitVec 64) : Env [.u64, .f32, .f32] :=
  .cons n (.cons y (.cons x .nil))

theorem negN_iff {Γ : List Ty} (n : Exp Γ .u64) (ρ : Env Γ) :
    (negN n).eval ρ = true ↔ (n.eval ρ : BitVec 64).toInt < 0 := by
  refine decide_eq_true_iff.trans ?_
  change 0x7fffffffffffffff < (n.eval ρ : BitVec 64).toNat ↔ _
  have := (n.eval ρ : BitVec 64).isLt
  rw [BitVec.toInt_eq_toNat_cond]
  split_ifs <;> omega

theorem finE_eval {Γ : List Ty} (y : Exp Γ .f32) (n : Exp Γ .u64) (re im : Exp Γ .f64)
    (ρ : Env Γ) : (finE y n re im).eval ρ =
      (rndF (re.eval ρ), rndF (sgN (y.eval ρ) (n.eval ρ) (abs64F (im.eval ρ))), ()) := by
  refine congrArg (fun a => (rndF (re.eval ρ), rndF a, ())) ?_
  exact ite_ev (negN_iff n ρ) (congrArg Neg.neg (sgXE_eval y (abs64E im) ρ))
    (sgXE_eval y (abs64E im) ρ)

section

variable (h : Hypot.CertifiedHypotCR) (a : Atan2.CertifiedAtan2CR)
  (l : _root_.Mathri.Log.CertifiedLogCR) (e : _root_.Mathri.Exp.CertifiedExpCR)
  (s : Sin.CertifiedSin64CR) (c : Cos.CertifiedCos64CR)

/-- The real part and the magnitude of the imaginary part of `mainE`, before the last rounding. -/
def mainV (x y : Binary32) (n : BitVec 64) : Binary64 × Binary64 :=
  let X := extF x
  let Y := abs64F (extF y)
  if n = 0xffffffffffffffff#64 then (X / (X * X + Y * Y), Y / (X * X + Y * Y))
  else if n = 0xfffffffffffffffe#64 then
    (partRe h.fn X Y / h.fn.run X Y, partIm h.fn X Y / h.fn.run X Y)
  else
    let r := e.fn.run (l.fn.run (h.fn.run X Y) / cvt64F n)
    let t := a.fn.run Y X / nabs n
    (r * c.fn.run t, r * s.fn.run t)

/-- The rounding of `mainV`. -/
def roundV (y : Binary32) (n : BitVec 64) (v : Binary64 × Binary64) : Binary32 × Binary32 × Unit :=
  (rndF v.1, rndF (sgN y n (abs64F v.2)), ())

theorem main_eval (x y : Binary32) (n : BitVec 64) :
    (mainE h.fn a.fn l.fn e.fn s.fn c.fn).eval (env0 x y n) =
      roundV y n (mainV h a l e s c x y n) := by
  unfold mainV
  rw [apply_ite (roundV y n), apply_ite (roundV y n)]
  refine ite_ev decide_eq_true_iff ?_ (ite_ev decide_eq_true_iff ?_ ?_)
  · exact finE_eval (v# 4) (v# 3) (.div64 (v# 2) (v# 0)) (.div64 (v# 1) (v# 0)) _
  · exact finE_eval (v# 6) (v# 5) (.div64 (v# 1) (v# 2)) (.div64 (v# 0) (v# 2)) _
  · exact finE_eval (v# 6) (v# 5) (.mul64 (v# 1) (call1 c.fn (v# 0)))
      (.mul64 (v# 1) (call1 s.fn (v# 0))) _

open Classical in
/-- The results at an infinity or a NaN. -/
noncomputable def specialV (x y : Binary32) (n : BitVec 64) : Binary32 × Binary32 × Unit :=
  if Inf32 x ∨ Inf32 y then
    if n.toInt < 0 then
      (if n = 0xffffffffffffffff#64 then sg32 x F32.zero32 else F32.zero32, -sg32 y F32.zero32, ())
    else (F32.inf32, if Inf32 y then (if F32.Fin32 x then y else if Inf32 x then y else x - y)
      else if F32.Fin32 y then (if x = F32.ninf32 then sg32 y F32.inf32 else sg32 y F32.zero32)
      else y - y, ())
  else (x - y, x - y, ())

open Classical in
theorem special_eval (x y : Binary32) (n : BitVec 64) :
    specialE.eval (env0 x y n) = specialV x y n := by
  have hi : (anyInfE (v# 2) (v# 1)).eval (env0 x y n) = true ↔ Inf32 x ∨ Inf32 y := by
    have h1 := isInf_ev (v# 2) (env0 x y n)
    have h2 := isInf_ev (v# 1) (env0 x y n)
    by_cases k : Inf32 x
    · exact iff_of_true (ite_t (h1.2 k)) (.inl k)
    · refine (Iff.of_eq (congrArg (· = true) (ite_f (fun k' => k (h1.1 k'))))).trans (h2.trans ?_)
      exact ⟨.inr, fun k' => k'.resolve_left k⟩
  unfold specialV
  refine ite_ev hi (ite_ev (negN_iff (v# 0) (env0 x y n)) ?_ ?_) rfl
  · exact congrArg₂ (fun a b => (a, -b, ())) (ite_ev decide_eq_true_iff
      (sgE_eval (v# 2) (.f32 0) (env0 x y n)) rfl) (sgE_eval (v# 1) (.f32 0) (env0 x y n))
  · refine congrArg (fun a => (F32.inf32, a, ())) (ite_ev (isInf_ev (v# 1) (env0 x y n))
      (ite_ev (isFinE_iff (env0 x y n) (v# 2)) rfl (ite_ev (isInf_ev (v# 2) (env0 x y n)) rfl rfl))
      (ite_ev (isFinE_iff (env0 x y n) (v# 1)) (ite_ev (isNInfE_iff (env0 x y n) (v# 2))
        (sgE_eval (v# 1) (.f32 0x7f800000) (env0 x y n)) (sgE_eval (v# 1) (.f32 0) (env0 x y n)))
        rfl))

/-- A zero. -/
def Zero (x : Binary32) : Prop := F32.Fin32 x ∧ F32.val x = 0

theorem zero_iff (x y : Binary32) (n : BitVec 64) :
    (Exp.ite (isZeroE (v# 2)) (isZeroE (v# 1)) (.bconst false)).eval (env0 x y n) = true ↔
      Zero x ∧ Zero y := by
  have h1 := isZeroE_iff (env0 x y n) (v# 2)
  have h2 := isZeroE_iff (env0 x y n) (v# 1)
  by_cases k : Zero x
  · refine (Iff.of_eq (congrArg (· = true) (ite_t (h1.2 k)))).trans (h2.trans ?_)
    exact ⟨fun k' => ⟨k, k'⟩, And.right⟩
  · refine iff_of_false (fun k' => Bool.false_ne_true ((ite_f (fun k'' => k (h1.1 k''))).symm.trans k'))
      (fun k' => k k'.1)

open Classical in
/-- The arms of the program. -/
theorem body_eval (x y : Binary32) (n : BitVec 64) :
    (fn h a l e s c).body.eval (env0 x y n) =
      if n = 1#64 then (x, y, ()) else if n = 0#64 then
        (ExecFloat.Binary.ofNatBits 0x7fc00000, ExecFloat.Binary.ofNatBits 0x7fc00000, ())
      else if n = 2#64 then (Sqrt.F32.PE0.fn h).body.eval (.cons y (.cons x .nil))
      else if F32.Fin32 x ∧ F32.Fin32 y then
        if Zero x ∧ Zero y then
          if n.toInt < 0 then (F32.inf32, -y, ()) else (F32.zero32, y, ())
        else roundV y n (mainV h a l e s c x y n)
      else specialV x y n := by
  refine ite_ev decide_eq_true_iff rfl (ite_ev decide_eq_true_iff rfl
    (ite_ev decide_eq_true_iff rfl (ite_ev (bothFinE_iff (v# 2) (v# 1) (env0 x y n))
      (ite_ev (zero_iff x y n) (ite_ev (negN_iff (v# 0) (env0 x y n)) rfl rfl)
        (main_eval h a l e s c x y n)) (special_eval x y n))))

end

end Mathri.Complex.Rootn.F32.PE0
