/-
`expm1`, `exp2m1` and `exp10m1` with FMA in the caller's rounding mode on every finite `x`: the programs of
`Mathri.Expm1.F64.AnyMode.Fn` and `Mathri.Expm1.F64.AnyMode.Base` in a shell for inputs of every magnitude
(`wideFn`), which tests the word `a` of `|x|`:

    P ≤ a < D         the exp path, the common case
    S ≤ a < P         the polynomial path
    D ≤ a < T         next to overflow (`x < 0`: far below `-40`)
    a < S or T ≤ a    the ends, without a branch between the two: most `x` of a log-uniform vector

The ends of the faithful programs: `x` or `x·λ` (`mulFix`), `-1`, `+∞`; those of the correctly rounding ones add two
selected constants in the mode.
-/
module

public import Mathri.Expm1.F64.AnyMode.Base
public import Mathri.Expm1.F64.AnyMode.NoFma.Ends
public import Mathri.F64.Quick
import Mathri.F64.Bits
import Mathri.F64.Abs

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The shell. -/
def wideFn (S P D T : ℕ) (big near top ends : Exp [.f64] .f64) (name : String) : Fn1D :=
  ⟨name, .ite (.expect (rangeE P D) true) big (.ite (rangeE S T) (.ite (smallE P) near top) ends)⟩

theorem wideFn_runM {S P D T : ℕ} (hSP : S ≤ P) (hPD : P < D) (hDT : D < T) (hT : T < 2 ^ 63)
    (big near top ends : Exp [.f64] .f64) (name : String) (m : Mode) (x : Binary64) :
    let a := ExecFloat.Binary.toNatBits x % 2 ^ 63
    let pool : ℕ → Binary32 := fun w => ExecFloat.Binary.ofNatBits w
    (wideFn S P D T big near top ends name).runM m x =
      if a < S ∨ T ≤ a then ends.evalM m pool (.cons x .nil)
      else if a < P then near.evalM m pool (.cons x .nil)
      else if a < D then big.evalM m pool (.cons x .nil)
      else top.evalM m pool (.cons x .nil) := by
  intro a pool
  have h1 := rangeE_iff m pool x hPD (hDT.trans hT)
  have h2 := rangeE_iff m pool x ((hSP.trans_lt hPD).trans hDT) hT
  have h3 := smallE_iff m pool x ((hPD.trans hDT).trans hT)
  change _ ↔ P ≤ a ∧ a < D at h1
  change _ ↔ S ≤ a ∧ a < T at h2
  change _ ↔ a < P at h3
  unfold wideFn Fn1D.runM
  simp only [Exp.evalM]
  change (if (rangeE P D).evalM m pool (.cons x .nil) = true then _ else
    if (rangeE S T).evalM m pool (.cons x .nil) = true then
      if (smallE P).evalM m pool (.cons x .nil) = true then _ else _ else _) = _
  simp only [h1, h2, h3]
  clear h1 h2 h3
  by_cases e : a < S ∨ T ≤ a
  · rw [ite_eq_left e, ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [ite_eq_right e]
  by_cases p : a < P
  · rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left p]
  rw [ite_eq_right p]
  by_cases d : a < D
  · rw [ite_eq_left d, ite_eq_left (by omega), ite_eq_right p]
  · rw [ite_eq_right d, ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right p]

/-! ## Next to overflow -/

/-- Far below `-40`, as on the rest of the far path; otherwise `k`. -/
def topIR (k : Exp [.f64] .f64) : Exp [.f64] .f64 :=
  .ite (.ult (.word 0x7fffffffffffffff#64) (.bits64 (v# 0))) bxFarNfIR k

theorem topIR_evalM (m : Mode) (pool : ℕ → Binary32) (x : Binary64) (k : Exp [.f64] .f64) :
    (topIR k).evalM m pool (.cons x .nil) =
      if 2 ^ 63 ≤ ExecFloat.Binary.toNatBits x then emNfFar m else k.evalM m pool (.cons x .nil) := by
  simp only [topIR, Exp.evalM, Env.get, bxFarNfIR_evalM, decide_eq_true_eq, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (toNatBits_lt64 x)]
  refine if_congr ?_ rfl rfl
  omega

/-- `b^x = (b^(x/2))^2`. -/
def sqTopIR (kerIR : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) (.tup [.f64, .f64, .u64])) : Exp [.f64] .f64 :=
  .note (.rem "Next to overflow: b^x = (b^(x/2))^2.") <|
    .let_ "h" (.mul64 (v# 0) (.f64 wHalfE)) (.unpack (names := ["th", "fl", "sb"]) kerIR emNfSqIR)

theorem sqTopIR_evalM {ker : BaseKer}
    {kerIR : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) (.tup [.f64, .f64, .u64])}
    (hk : KerEval ker kerIR) (m : Mode) (pool : ℕ → Binary32) (x : Binary64) :
    (sqTopIR kerIR).evalM m pool (.cons x .nil) =
      let r := ker m (ExecFloat.Binary.mul x (d64 wHalfE) m)
      emNfSq m r.1 r.2.1 r.2.2 := by
  simp only [sqTopIR, d64, Exp.evalM, Env.get, hk m, Env.pushT, List.reverseAux, emNfSqIR_evalM]

def nanIR {Γ : List Ty} : Exp Γ .f64 := .ofBits64 (.word 0x7ff8000000000000#64)

/-! ## The faithful ends -/

/-- `y + 2e` for `y = x·c` and its error `e`. -/
noncomputable def mulFix (m : Mode) (c x : Binary64) : Binary64 :=
  let y := ExecFloat.Binary.mul x c m
  ExecFloat.Binary.fma (ExecFloat.Binary.fma x c (-y) m) (d64 0x4000000000000000) y m

/-- `y + 2e` for `y = x·c + 2x` and its error `e`. -/
noncomputable def mulFix2 (m : Mode) (c x : Binary64) : Binary64 :=
  let t := ExecFloat.Binary.add x x m
  let y := ExecFloat.Binary.fma x c t m
  ExecFloat.Binary.fma (ExecFloat.Binary.fma x c (ExecFloat.Binary.sub t y m) m) (d64 0x4000000000000000) y m

/-- `mulFix` on `x` (variable 0). -/
def mulFixIR (w : ℕ) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "y + 2*e with e the error of y = x*log(b): within an ulp in every rounding mode.") <|
  .let_ "y" (.mul64 (v# 0) (.f64 w)) <|
  .let_ "e" (.fma64 (v# 1) (.f64 w) (.neg64 (v# 0))) <|
  .fma64 (v# 0) (.f64 0x4000000000000000) (v# 1)

/-- `mulFix2` on `x` (variable 0). -/
def mulFix2IR (w : ℕ) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "y + 2*e with e the error of y = x*(log(b) - 2) + 2*x: within an ulp in every rounding mode.") <|
  .let_ "t" (.add64 (v# 0) (v# 0)) <|
  .let_ "y" (.fma64 (v# 1) (.f64 w) (v# 0)) <|
  .let_ "e" (.fma64 (v# 2) (.f64 w) (.sub64 (v# 1) (v# 0))) <|
  .fma64 (v# 0) (.f64 0x4000000000000000) (v# 1)

/-- The ends, `tiny` the value below `S` on `x` or `0` (variable 0). -/
def endsPIR (S : ℕ) (tiny : Exp [.f64, .f64] .f64) : Exp [.f64] .f64 :=
  let over : Exp [.f64] .bool := .ult (.isub (.bits64 (v# 0)) (.word 0x3ff0000000000000#64))
    (.word 0x4000000000000000#64)
  .flag .overflow (.ite over (.f64 0x7fe0000000000000) (.f64 0)) <|
    .let_ "a" (.ite (smallE S) (v# 0) (.f64 0)) <|
    .let_ "r" tiny <|
    .let_ "far" (.ite (.ult (.bits64 (v# 2)) (.word 0x8000000000000000#64))
      (.ofBits64 (.word 0x7ff0000000000000#64)) (.f64 wMOne)) <|
    .ite (.ult (.and (.bits64 (v# 3)) (.word 0x7fffffffffffffff#64)) (.word (.ofNat 64 S))) (v# 1) (v# 0)

theorem endsPIR_evalM {S : ℕ} (hS : S < 2 ^ 63) (tiny : Exp [.f64, .f64] .f64) (m : Mode)
    (pool : ℕ → Binary32) (x : Binary64) :
    (endsPIR S tiny).evalM m pool (.cons x .nil) =
      if ExecFloat.Binary.toNatBits x % 2 ^ 63 < S then tiny.evalM m pool (.cons x (.cons x .nil))
      else if ExecFloat.Binary.toNatBits x < 2 ^ 63 then inf64 else d64 wMOne := by
  have hv : S < 2 ^ 64 := by omega
  by_cases h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < S <;>
    simp only [endsPIR, Exp.evalM, Env.get, smallE, axE, h, decide_eq_true_eq, BitVec.toNat_ofNat,
      word64_abs_toNat, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt (toNatBits_lt64 x), ite_true, ite_false,
      show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl, inf64, d64]

/-- The word of `2^-960`. Below it the error of the product is no binary64, in general. -/
def wLowB : ℕ := 0x03f0000000000000

/-- The ends of a base for `p = 0`, with the integer path and the scaled product below `2^-960`. -/
def bxEndsPIR (B : BaseW) (S : ℕ) (tiny : Exp [.f64, .f64] .f64) : Exp [.f64] .f64 :=
  .ite (.expect (smallE wLowB) false) (bxTinyIR B) (endsPIR S tiny)

/-- The faithful program of a base. -/
def bxWidePFn (B : BaseNfW) (kerIR : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) (.tup [.f64, .f64, .u64]))
    (ends : Exp [.f64] .f64) (name : String) : Fn1D :=
  wideFn wTinyB.toNat B.aPoly.toNat B.wSq.toNat (B.wTop.toNat + 1) (bxBigIR B.toBaseW kerIR armFixIR)
    (bxArmIR B.toBaseW bxFixIR) (topIR (sqTopIR kerIR)) ends name

/-! ## The correctly rounding ends -/

/-- `h + t` below `S` (`h` on `[far, x]`), `-1 + t` far below 0, and `2^1023 + 2^1023`, which overflows, far above, in the mode. -/
def farCRIR (S t : ℕ) {Γ : List Ty} (h : Exp (.f64 :: .f64 :: Γ) .f64) : Exp (.f64 :: Γ) .f64 :=
  .let_ "far" (.ite (.ult (.bits64 (v# 0)) (.word 0x8000000000000000#64)) (.f64 0x7fe0000000000000) (.f64 wMOne)) <|
  .let_ "h" (.ite (.ult (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) (.word (.ofNat 64 S))) h (v# 0)) <|
  .let_ "t" (.ite (.ult (.isub (.bits64 (v# 2)) (.word (.ofNat 64 S))) (.word (.ofNat 64 (2 ^ 63 - S))))
    (.f64 0x7fe0000000000000) (.f64 t)) <|
  .add64 (v# 1) (v# 0)

/-- The overflow of the mode. -/
noncomputable def overAdd (m : Mode) : Binary64 :=
  ExecFloat.Binary.add (d64 0x7fe0000000000000) (d64 0x7fe0000000000000) m

theorem farCRIR_evalM {S t : ℕ} (hS : S < 2 ^ 63) {Γ : List Ty} (h : Exp (.f64 :: .f64 :: Γ) .f64) (m : Mode)
    (pool : ℕ → Binary32) (x : Binary64) (ρ : Env Γ) :
    (farCRIR S t h).evalM m pool (.cons x ρ) =
      if ExecFloat.Binary.toNatBits x % 2 ^ 63 < S then
        ExecFloat.Binary.add (h.evalM m pool (.cons (if ExecFloat.Binary.toNatBits x < 2 ^ 63 then
          d64 0x7fe0000000000000 else d64 wMOne) (.cons x ρ))) (d64 t) m
      else if ExecFloat.Binary.toNatBits x < 2 ^ 63 then overAdd m
      else ExecFloat.Binary.add (d64 wMOne) (d64 t) m := by
  have hw := toNatBits_lt64 x
  have e1 : (BitVec.ofNat 64 S).toNat = S := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have e2 : (BitVec.ofNat 64 (2 ^ 63 - S)).toNat = 2 ^ 63 - S := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have e3 : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) - BitVec.ofNat 64 S).toNat < 2 ^ 63 - S ↔
      S ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
    rw [BitVec.toNat_sub, e1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
    omega
  simp only [farCRIR, overAdd, d64, Exp.evalM, Env.get, decide_eq_true_eq, word64_abs_toNat, e1, e2, e3,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, show (0x8000000000000000 % 2 ^ 64 : ℕ) = 2 ^ 63 from rfl]
  have c : (S ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 2 ^ 63) ↔
      ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < S ∧ ExecFloat.Binary.toNatBits x < 2 ^ 63 := by omega
  rw [if_congr c rfl rfl]
  by_cases a : ExecFloat.Binary.toNatBits x % 2 ^ 63 < S <;>
    by_cases b : ExecFloat.Binary.toNatBits x < 2 ^ 63 <;>
    simp only [a, b, not_true, not_false_eq_true, and_true, and_false, ite_true, ite_false]

/-- The ends of `expm1`: below `S`, `x + 2^-1074`. -/
def emEndsCRIR (S : ℕ) : Exp [.f64] .f64 :=
  .note (.rem "x, -1 or 2^1023 plus 2^-1074 or 2^1023, in the mode: rounds as the value does.") <|
  farCRIR S wTinyStep (v# 1)

/-- The product with a base's logarithm on `x` or `0` (variable 0): rounded in the mode, or NaN. -/
def mulCRIR (B : BaseW) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "x*log(b) in double-double, scaled by 2^540; the error is below |x| times the result.") <|
    .let_ "X" (.mul64 (v# 0) (.f64 wUp540)) <|
    .let_ "yh" (.mul64 (v# 0) (.f64 B.wH)) <|
    .let_ "yl" (.fma64 (v# 1) (.f64 B.wL) (.fma64 (v# 1) (.f64 B.wH) (.neg64 (v# 0)))) <|
    .let_ "k" (.add64 (.mul64 (.ofBits64 (.and (.bits64 (v# 3)) (.word 0x7fffffffffffffff#64)))
      (.f64 wEight)) (.f64 wP97)) <|
    .let_ "s" (v# 2) <|
    .let_ "l" (v# 2) <|
    .let_ "wd" (.mul64 (.ofBits64 (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))) (v# 2)) <|
      zwIR (.mul64 (v# 1) (.f64 wDn540))

theorem mulCRIR_evalM (B : BaseW) (m : Mode) (pool : ℕ → Binary32) {Γ : List Ty} (x : Binary64) (ρ : Env Γ) :
    (mulCRIR B).evalM m pool (.cons x ρ) =
      zwF m (bxH B m (ExecFloat.Binary.mul x (d64 wUp540) m))
        (bxL B m (ExecFloat.Binary.mul x (d64 wUp540) m)) (bxTinyW B m x)
        (fun y => ExecFloat.Binary.mul y (d64 wDn540) m) := by
  simp only [mulCRIR, zwIR, zwF, bxTinyW, Exp.evalM, Env.get, decide_eq_true_eq]
  rfl

/-- The ends of a base. -/
def bxEndsCRIR (B : BaseW) (S : ℕ) : Exp [.f64] .f64 :=
  .let_ "a" (.ite (smallE S) (v# 0) (.f64 0)) <|
  .let_ "r" (mulCRIR B) <|
  .let_ "far" (.note (.rem "-1 + 2^-97 or 2^1023 + 2^1023, in the mode: rounds as the value does.") <|
    .let_ "x" (v# 2) (farCRIR S wP97 (.f64 0x3ff0000000000000))) <|
  .ite (.ult (.and (.bits64 (v# 3)) (.word 0x7fffffffffffffff#64)) (.word (.ofNat 64 S))) (v# 1) (v# 0)

theorem bxEndsCRIR_evalM {S : ℕ} (hS : S < 2 ^ 63) (B : BaseW) (m : Mode) (pool : ℕ → Binary32)
    (x : Binary64) :
    (bxEndsCRIR B S).evalM m pool (.cons x .nil) =
      if ExecFloat.Binary.toNatBits x % 2 ^ 63 < S then (mulCRIR B (Γ := [.f64])).evalM m pool (.cons x (.cons x .nil))
      else if ExecFloat.Binary.toNatBits x < 2 ^ 63 then overAdd m
      else ExecFloat.Binary.add (d64 wMOne) (d64 wP97) m := by
  have h3 := smallE_iff m pool x hS
  have e1 : (BitVec.ofNat 64 S).toNat = S := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  by_cases a : ExecFloat.Binary.toNatBits x % 2 ^ 63 < S
  · simp only [bxEndsCRIR, Exp.evalM, Env.get, h3, a, ite_true, word64_abs_toNat, e1, decide_true]
  · simp only [bxEndsCRIR, Exp.evalM, Env.get, h3, a, ite_false, word64_abs_toNat, e1, decide_false,
      Bool.false_eq_true, farCRIR_evalM hS]

/-- The correctly rounding program of a base, NaN between `B.wSq` and the overflow from `T`. -/
def bxWideCRFn (B : BaseNfW) (kerIR : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) (.tup [.f64, .f64, .u64])) (T : ℕ)
    (name : String) : Fn1D :=
  wideFn wTinyB.toNat B.aPoly.toNat B.wSq.toNat T (bxBigIR B.toBaseW kerIR armZwIR)
    (bxArmIR B.toBaseW bxZwIR) (topIR nanIR) (bxEndsCRIR B.toBaseW wTinyB.toNat) name

end Mathri.Expm1
