/-
The binary64 `k0`, `k1`, `k2` (`kFn`) and `k0e`, `k1e` (`keFn`) as MathriIR programs, in round-to-nearest, with FMA (`b`) or
without; `T` the table of `n`, `W` that of the logarithm (docs/besselk.md):

    x < 1/64 (K₂: 1)   the series, with log x, as a pair (`near0`, `near1`, `near2`)
    x < 32             8·e^x·K_n(x) from the row of x (`mainP`)
    x ≥ 32             8·√x·e^x·K_n(x) from the row of 1/x, over √x (`mainP`)
    then               the sum of the pair where it is the result, else times e^x or e^(-x) (`expTimes`)
    K₁                 1/x below 2^-60 and 0 from 745 on, by selections
    out of line        x ≤ 0, x < 2^-1022 (K₂: 2^-449), x ≥ 745 without the scale (but for K₁), infinities, NaN
-/
module

public import Mathri.Special.BesselK.F64.Near
public import Mathri.Special.BesselI.F64.Rows
public import Mathri.Special.BesselIn.F64.Fn

@[expose] public section

namespace Mathri.Special.BesselK.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Exp2 Mathri.Special.F64 Mathri.Special.F64.LogRow Mathri.Special.Beta.F64
  Mathri.Special.BesselI.F64 FloatLib.Floats
open Mathri.Special.Expint.F64 (nm bw ofW wInf wSgn wOne)
open Mathri.Log2 (L64Words)
open Mathri.Special.Shi.F64 (rowCall rowCall_eval)
open Mathri.Special.BesselIn.F64 (w58 w500 wm500 farVIR farVIR_eval)

/-- The words of `32`, `745`, `2^-60`, `2^-29`, `2^-512`. -/
def w32 : BitVec 64 := 0x4040000000000000#64
def wMx : BitVec 64 := 0x4087480000000000#64
def w60 : BitVec 64 := 0x3c30000000000000#64
def w29 : BitVec 64 := 0x3e20000000000000#64
def w512 : BitVec 64 := 0x1ff0000000000000#64

/-- Where the main paths start, `2^-1022` or `2^-449`; where the rows do, `1/64` or 1. -/
def wLo (n : ℕ) : BitVec 64 := if n = 2 then 0x23e0000000000000#64 else 0x0010000000000000#64
def wN (n : ℕ) : BitVec 64 := if n = 2 then 0x3ff0000000000000#64 else 0x3f90000000000000#64

/-- The rows: the word of the first, their number. -/
def bs (n : ℕ) : ℕ := if n = 2 then 16368 else 16272
def nr (n : ℕ) : ℕ := if n = 2 then 80 else 176

/-- `2^64`, `2^-67`, `1/8`, `2^-253`; `2^54`, `2^400`, `2^800`; `gK + 54·log 2`. -/
def c64 : ℕ := 0x43f0000000000000
def wm67 : ℕ := 0x3bc0000000000000
def w8th : ℕ := 0x3fc0000000000000
def wm253 : ℕ := 0x3020000000000000
def w54 : ℕ := 0x4350000000000000
def w400 : ℕ := 0x58f0000000000000
def w800 : ℕ := 0x71f0000000000000
def wG54 : ℕ := 0x4042c5df5f2d4af1

/-! ## The models -/

/-- `8·e^x·K_n(x)` as a pair, from the rows. -/
def mainP (b : Bool) (T : List (BitVec 64)) (n : ℕ) (u : BitVec 64) (x : Binary64) : Binary64 × Binary64 :=
  if u.toNat < w32.toNat then dirP b T (ixY 48 (BitVec.ofNat 32 (bs n)) x) x
  else farV b T (nr n) x (d64 wOne / x) (d64 wOne / x)

/-- `K_n(x)` near 0 as a pair. -/
def nearK (b : Bool) (W : L64Words) (n : ℕ) (x : Binary64) : Binary64 × Binary64 :=
  if n = 0 then near0 b W x else if n = 1 then near1 b W x else near2 b W x

/-- `K_n(x)` below the main path, `x > 0`. -/
def lowK (b : Bool) (W : L64Words) (n : ℕ) (u : BitVec 64) (x : Binary64) : Binary64 :=
  if n = 0 then d64 wG54 - (lnPair b W (x * d64 w54)).2 - (lnPair b W (x * d64 w54)).1
  else if n = 1 then d64 wOne / (x * d64 w54) * d64 w54
  else if u.toNat < w512.toNat then ofW wInf
  else ((sq2 b (x * d64 w400)).1 + (sq2 b (x * d64 w400)).2) * d64 w800

/-- What is not on the main path. -/
def coldK (b : Bool) (W : L64Words) (n : ℕ) (x : Binary64) : Binary64 :=
  let u := bw x
  if u &&& 0x7fffffffffffffff#64 = 0#64 then ofW wInf
  else if wInf.toNat < u.toNat then ofW 0x7ff8000000000000#64
  else if u = wInf then d64 0
  else if u.toNat < wMx.toNat then lowK b W n u x
  else d64 0

/-- Where the main paths of `k0`, `k1`, `k2` start. -/
def wLoK (n : ℕ) : BitVec 64 := if n = 1 then w60 else wLo n

/-- 0 where `K₁` is `1/x` (below `2^-60`) or 0 (from 745 on), else 1. -/
def side1 (u : BitVec 64) : BitVec 64 :=
  if (u - wLo 1).toNat < (w60 - wLo 1).toNat then 0#64 else if (u - wMx).toNat < (wInf - wMx + 1#64).toNat then 0#64 else 1#64

/-- `k1` outside `[2^-60, 745)`. -/
def edge1 (b : Bool) (W : L64Words) (x : Binary64) : Binary64 :=
  let u := bw x
  if side1 u = 0#64 then if (u - wLo 1).toNat < (w60 - wLo 1).toNat then d64 wOne / x else d64 0
  else coldK b W 1 x

/-- `k0`, `k1`, `k2`. -/
def kM (b : Bool) (T : List (BitVec 64)) (W : L64Words) (K : Ker64) (n : ℕ) (x : Binary64) : Binary64 :=
  let u := bw x
  if (u - wLoK n).toNat < (wMx - wLoK n).toNat then
    if u.toNat < (wN n).toNat then (nearK b W n x).1 + (nearK b W n x).2
    else expTimes b K (d64 c64) ((mainP b T n u x).1 * d64 wm67) ((mainP b T n u x).2 * d64 wm67) (-x)
  else if n = 1 then edge1 b W x
  else coldK b W n x

/-- `e^x·K_n(x)` for `x ≥ 32`: `A = x·2^-500` for large `x`, and `1/x` is as good as 0 from `2^58` on. -/
def farKE (b : Bool) (T : List (BitVec 64)) (n : ℕ) (u : BitVec 64) (x : Binary64) : Binary64 :=
  let A := if u.toNat < w500.toNat then x else x * d64 wm500
  let r := d64 wOne / A
  let P := farV b T (nr n) A r (if u.toNat < w58.toNat then r else d64 0)
  (P.1 + P.2) * (if u.toNat < w500.toNat then d64 w8th else d64 wm253)

/-- `e^x·K_n(x)` near 0. -/
def nearKE (b : Bool) (W : L64Words) (K : Ker64) (n : ℕ) (u : BitVec 64) (x : Binary64) : Binary64 :=
  let P := nearK b W n x
  let s := P.1 + P.2
  let e := P.1 - s + P.2
  let v := expTimes b K (d64 wOne) s e x
  if n = 1 then
    let t := if u.toNat < w60.toNat then d64 0 else P.2 + d64 wOne
    if u.toNat < w29.toNat then P.1 + t else v
  else v

/-- `k0e`, `k1e`. -/
def keM (b : Bool) (T : List (BitVec 64)) (W : L64Words) (K : Ker64) (n : ℕ) (x : Binary64) : Binary64 :=
  let u := bw x
  if (u - wLo n).toNat < (wInf - wLo n).toNat then
    if u.toNat < (wN n).toNat then nearKE b W K n u x
    else if u.toNat < w32.toNat then
      ((dirP b T (ixY 48 (BitVec.ofNat 32 (bs n)) x) x).1 + (dirP b T (ixY 48 (BitVec.ofNat 32 (bs n)) x) x).2) * d64 w8th
    else farKE b T n u x
  else coldK b W n x

/-! ## The programs -/

section
variable {Γ : List Ty}

/-- The row of `x`, on `[u, x, …]`. -/
def rowXIR (pre : String) (b : Bool) (T : List (BitVec 64)) (n : ℕ) : Exp (.u64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  .let_ "r" (ixYIR 48 (BitVec.ofNat 32 (bs n)) (v# 1)) (rowCall pre b T (v# 2) (v# 0))

/-- `nearK`, on `[u, x, …]`. -/
def nearKIR (b : Bool) (W : L64Words) (n : ℕ) : Exp (.u64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  .let_ "z" (v# 1) (if n = 0 then near0IR b W else if n = 1 then near1IR b W else near2IR b W)

/-- What `expTimes` takes, on `[u, x, …]`. -/
def argKIR (pre : String) (b : Bool) (T : List (BitVec 64)) (n : ℕ) : Exp (.u64 :: .f64 :: Γ) (.tup [.f64, .f64, .f64, .f64]) :=
  .unpack (names := ["p", "q"])
    (.ite (.ult (v# 0) (.word w32))
      (.note (.rem "x < 32: 8*exp(x)*K(x) from the row of x.") <| rowXIR pre b T n)
      (.note (.rem "x >= 32: 8*sqrt(x)*exp(x)*K(x) from the row of 1/x.") <|
       .let_ "rx" (.div64 (.f64 wOne) (v# 1)) <|
       .let_ "A" (v# 2) (.let_ "r1" (v# 1) (.let_ "t" (v# 0) (farVIR pre b T (nr n)))))) <|
  .note (.rem "Times exp(-x), with 2^64 of the scale taken from p + q, as exp(-x) is subnormal first.") <|
  -- [q, p, u, x, …]
  .tcons (.f64 c64) (.tcons (.mul64 (v# 1) (.f64 wm67)) (.tcons (.mul64 (v# 0) (.f64 wm67)) (.tcons (.neg64 (v# 3)) .tnil)))

/-- `nearKE` from the pair, on `[l, p, u, x, …]`. -/
def sumKEIR (b : Bool) (KI : Ker64IR) (n : ℕ) : Exp (.f64 :: .f64 :: .u64 :: .f64 :: Γ) .f64 :=
  .note (.rem "The pair with a small tail (Fast2Sum), times exp(x).") <|
  .let_ "s" (.add64 (v# 1) (v# 0)) <|
  .let_ "e" (.add64 (.sub64 (v# 2) (v# 0)) (v# 1)) <|
  -- [e, s, l, p, u, x, …]
  .let_ "v" (.unpack (names := ["c", "h", "g", "y"]) (.tcons (.f64 wOne) (.tcons (v# 1) (.tcons (v# 0) (.tcons (v# 5) .tnil))))
    (expTimesIR b KI)) <|
  if n = 1 then
    .note (.rem "exp(x)*K1(x) = 1/x + 1 for x < 2^-29.") <|
    -- [v, e, s, l, p, u, x, …]
    .let_ "t" (.ite (.ult (v# 5) (.word w60)) (.f64 0) (.add64 (v# 3) (.f64 wOne))) <|
    .let_ "w" (.add64 (v# 5) (v# 0)) <|
    .ite (.ult (v# 7) (.word w29)) (v# 0) (v# 2)
  else v# 0

/-- The sum of the pair without its scale, on `[q, p, t, ra, A, as, u, x, …]`. -/
def farKOutIR : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .u64 :: .f64 :: Γ) .f64 :=
  .let_ "c" (.ite (.ult (v# 6) (.word w500)) (.f64 w8th) (.f64 wm253)) <|
  .mul64 (.add64 (v# 2) (v# 1)) (v# 0)

/-- `farKE`, on `[u, x, …]`. -/
def farKEIR (pre : String) (b : Bool) (T : List (BitVec 64)) (n : ℕ) : Exp (.u64 :: .f64 :: Γ) .f64 :=
  .note (.rem "x >= 32: 8*sqrt(x)*exp(x)*K(x) from the row of 1/x, which is as good as 0 from 2^58 on; 2^-500 keeps the") <|
  .note (.rem "residuals of large x in range.") <|
  .let_ "as" (.mul64 (v# 1) (.f64 wm500)) <|
  .let_ "A" (.ite (.ult (v# 1) (.word w500)) (v# 2) (v# 0)) <|
  .let_ "ra" (.div64 (.f64 wOne) (v# 0)) <|
  .let_ "t" (.ite (.ult (v# 3) (.word w58)) (v# 0) (.f64 0)) <|
  -- [t, ra, A, as, u, x, …]
  .unpack (names := ["p", "q"]) (farVIR pre b T (nr n)) farKOutIR

/-- `lowK`, on `[u, x, …]`. -/
def lowKIR (b : Bool) (W : L64Words) (n : ℕ) : Exp (.u64 :: .f64 :: Γ) .f64 :=
  if n = 0 then
    .note (.rem "Subnormal x: K0(x) = 54*log(2) + log(2) - gamma - log(2^54*x).") <|
    .unpack (names := ["lh", "ll"]) (.let_ "X" (.mul64 (v# 1) (.f64 w54)) (lnPairIR b W)) <|
    .sub64 (.sub64 (.f64 wG54) (v# 0)) (v# 1)
  else if n = 1 then
    .note (.rem "Subnormal x: 1/x, which may overflow.") <|
    .mul64 (.div64 (.f64 wOne) (.mul64 (v# 1) (.f64 w54))) (.f64 w54)
  else
    .note (.rem "2/x^2 is beyond 2^1024 for x < 2^-512.") <|
    .ite (.ult (v# 0) (.word w512)) (.flag .overflow (.f64 0x7fe0000000000000) (.ofBits64 (.word wInf))) <|
    .unpack (names := ["p", "l"]) (.let_ "X" (.mul64 (v# 1) (.f64 w400)) (sq2IR b)) <|
    .mul64 (.add64 (v# 1) (v# 0)) (.f64 w800)

end

/-- `coldK`. -/
def coldKFn (b : Bool) (W : L64Words) (n : ℕ) (name : String) : Fn1D := ⟨name,
  .let_ "u" (.bits64 (v# 0)) <|
  .note (.rem "+-0") <|
  .ite (.eq (.and (v# 0) (.word 0x7fffffffffffffff#64)) (.word 0#64)) (.flag .divByZero (.f64 0) (.ofBits64 (.word wInf))) <|
  .note (.rem "x < 0, where K is not real, and NaN") <|
  .ite (.ult (.word wInf) (v# 0)) (.flag .invalid (v# 1) (.ofBits64 (.word 0x7ff8000000000000#64))) <|
  .ite (.eq (v# 0) (.word wInf)) (.f64 0) <|
  .ite (.ult (v# 0) (.word wMx)) (lowKIR b W n) <|
  .note (.rem "Below 2^-1074.") <|
  .flag .underflow (.f64 1) (.f64 0)⟩

/-- `edge1`, on `[u, x]`. -/
def edge1IR (b : Bool) (W : L64Words) (cold : String) : Exp [.u64, .f64] .f64 :=
  .note (.rem "K1(x) = 1/x for x < 2^-60, and 0 from 745 on, where it is below 2^-1074.") <|
  .flag .underflow (.ofBits64 (.ite (.ult (.isub (v# 0) (.word wMx)) (.word (wInf - wMx))) (.word 0x3ff0000000000000#64) (.word 0#64))) <|
  .let_ "side" (.ite (.ult (.isub (v# 0) (.word (wLo 1))) (.word (w60 - wLo 1))) (.word 0#64)
    (.ite (.ult (.isub (v# 0) (.word wMx)) (.word (wInf - wMx + 1#64))) (.word 0#64) (.word 1#64))) <|
  .ite (.expect (.eq (v# 0) (.word 0#64)) true)
    (.let_ "zero" (.f64 0) <|
     .let_ "r" (.div64 (.f64 wOne) (v# 3)) <|
     .ite (.ult (.isub (v# 3) (.word (wLo 1))) (.word (w60 - wLo 1))) (v# 0) (v# 1))
    ((coldKFn b W 1 cold).cold cold (v# 2))

/-- `k0`, `k1`, `k2`. -/
def kFn (pre : String) (b : Bool) (T : List (BitVec 64)) (W : L64Words) (KI : Ker64IR) (n : ℕ) (name : String) : Fn1D := ⟨name,
  .let_ "u" (.bits64 (v# 0)) <|
  .ite (.expect (.ult (.isub (v# 0) (.word (wLoK n))) (.word (wMx - wLoK n))) true)
    (.ite (.ult (v# 0) (.word (wN n)))
      (.unpack (names := ["p", "l"]) (nearKIR b W n) (.add64 (v# 1) (v# 0)))
      (.unpack (names := ["c", "p", "q", "y"]) (argKIR pre b T n) (expTimesIR b KI)))
    (if n = 1 then edge1IR b W (nm b (pre ++ "_cold")) else (coldKFn b W n (nm b (pre ++ "_cold"))).cold (nm b (pre ++ "_cold")) (v# 1))⟩

/-- `k0e`, `k1e`. -/
def keFn (pre : String) (b : Bool) (T : List (BitVec 64)) (W : L64Words) (KI : Ker64IR) (n : ℕ) (name : String) : Fn1D := ⟨name,
  .let_ "u" (.bits64 (v# 0)) <|
  .ite (.expect (.ult (.isub (v# 0) (.word (wLo n))) (.word (wInf - wLo n))) true)
    (.ite (.ult (v# 0) (.word (wN n)))
      (.unpack (names := ["p", "l"]) (nearKIR b W n) (sumKEIR b KI n)) <|
     .ite (.ult (v# 0) (.word w32))
      (.note (.rem "x < 32: 8*exp(x)*K(x) from the row of x.") <|
       .unpack (names := ["p", "q"]) (rowXIR pre b T n) (.mul64 (.add64 (v# 1) (v# 0)) (.f64 w8th)))
      (farKEIR pre b T n))
    ((coldKFn b W n (nm b (pre ++ "_cold"))).cold (nm b (pre ++ "_cold")) (v# 1))⟩

/-! ## They are the models -/

section
variable {Γ : List Ty}

private theorem rowXIR_eval (pre : String) (b : Bool) (T : List (BitVec 64)) (n : ℕ) (u : BitVec 64) (x : Binary64) (ρ : Env Γ) :
    (rowXIR pre b T n).evalP rwPool (.cons (t := .u64) u (.cons x ρ)) =
      ((dirP b T (ixY 48 (BitVec.ofNat 32 (bs n)) x) x).1, (dirP b T (ixY 48 (BitVec.ofNat 32 (bs n)) x) x).2, ()) := by
  unfold rowXIR; rw [let_eval, rowCall_eval]; rfl

private theorem nearKIR_eval (b : Bool) (W : L64Words) (n : ℕ) (u : BitVec 64) (x : Binary64) (ρ : Env Γ) :
    (nearKIR b W n).evalP rwPool (.cons (t := .u64) u (.cons x ρ)) = ((nearK b W n x).1, (nearK b W n x).2, ()) := by
  unfold nearKIR nearK
  rw [let_eval]
  split_ifs
  · exact near0IR_eval b W _ x _
  · exact near1IR_eval b W _ x _
  · exact near2IR_eval b W _ x _

private theorem argKIR_eval (pre : String) (b : Bool) (T : List (BitVec 64)) (n : ℕ) (u : BitVec 64) (x : Binary64) (ρ : Env Γ) :
    (argKIR pre b T n).evalP rwPool (.cons (t := .u64) u (.cons x ρ)) =
      (d64 c64, (mainP b T n u x).1 * d64 wm67, (mainP b T n u x).2 * d64 wm67, -x, ()) := by
  have hP : (Exp.ite (.ult (v# 0) (.word w32))
      (.note (.rem "x < 32: 8*exp(x)*K(x) from the row of x.") <| rowXIR pre b T n)
      (.note (.rem "x >= 32: 8*sqrt(x)*exp(x)*K(x) from the row of 1/x.") <|
       .let_ "rx" (.div64 (.f64 wOne) (v# 1)) <|
       .let_ "A" (v# 2) (.let_ "r1" (v# 1) (.let_ "t" (v# 0) (farVIR pre b T (nr n))))) :
        Exp (.u64 :: .f64 :: Γ) (.tup [.f64, .f64])).evalP rwPool (.cons (t := .u64) u (.cons x ρ)) =
      ((mainP b T n u x).1, (mainP b T n u x).2, ()) := by
    have h : ∀ {P Q : Binary64 × Binary64}, (if u.toNat < w32.toNat then (P.1, P.2, ()) else (Q.1, Q.2, ())) =
        ((if u.toNat < w32.toNat then P else Q).1, (if u.toNat < w32.toNat then P else Q).2, ()) := by intros; split_ifs <;> rfl
    unfold mainP
    rw [← h]
    refine ite_eval rfl ?_ ?_
    · rw [note_eval]; exact rowXIR_eval pre b T n u x ρ
    · rw [note_eval, let_eval, let_eval, let_eval, let_eval]
      erw [farVIR_eval]; rfl
  unfold argKIR
  rw [unpack_eval, hP]; rfl

private theorem sumKEIR_eval (b : Bool) {KI : Ker64IR} {K : Ker64} (hK : Ker64IR.Eval KI K) (W : L64Words) (n : ℕ) (u : BitVec 64)
    (x : Binary64) (ρ : Env Γ) :
    (sumKEIR b KI n).evalP rwPool (.cons (nearK b W n x).2 (.cons (nearK b W n x).1 (.cons (t := .u64) u (.cons x ρ)))) =
      nearKE b W K n u x := by
  unfold sumKEIR nearKE
  dsimp only
  generalize nearK b W n x = P
  have hv : ∀ e s : Binary64, (Exp.unpack (names := ["c", "h", "g", "y"]) (.tcons (.f64 wOne) (.tcons (v# 1) (.tcons (v# 0) (.tcons (v# 5) .tnil))))
      (expTimesIR b KI) : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .u64 :: .f64 :: Γ) .f64).evalP rwPool
        (.cons e (.cons s (.cons P.2 (.cons P.1 (.cons (t := .u64) u (.cons x ρ)))))) = expTimes b K (d64 wOne) s e x :=
    fun e s => expTimesIR_eval b hK rwPool _ _ _ _ _
  rw [note_eval, let_eval, let_eval, let_eval, hv]
  by_cases h1 : n = 1
  · simp only [h1, ite_true]
    rw [note_eval, let_eval, let_eval, ite_eval (c := .ult (v# 5) (.word w60)) rfl rfl rfl]
    exact ite_eval rfl rfl rfl
  · simp only [h1, ite_false]; rfl

private theorem farKOutIR_eval (q p t ra A as x : Binary64) (u : BitVec 64) (ρ : Env Γ) :
    farKOutIR.evalP rwPool (.cons q (.cons p (.cons t (.cons ra (.cons A (.cons as (.cons (t := .u64) u (.cons x ρ)))))))) =
      (p + q) * (if u.toNat < w500.toNat then d64 w8th else d64 wm253) := by
  unfold farKOutIR
  rw [let_eval]
  exact congrArg (fun z : Binary64 => (p + q) * z) (ite_eval rfl rfl rfl)

private theorem farKEIR_eval (pre : String) (b : Bool) (T : List (BitVec 64)) (n : ℕ) (x : Binary64) (u : BitVec 64) (ρ : Env Γ) :
    (farKEIR pre b T n).evalP rwPool (.cons (t := .u64) u (.cons x ρ)) = farKE b T n u x := by
  have hA : ∀ s : Binary64, (Exp.ite (.ult (v# 1) (.word w500)) (v# 2) (v# 0) : Exp (.f64 :: .u64 :: .f64 :: Γ) .f64).evalP rwPool
      (.cons s (.cons (t := .u64) u (.cons x ρ))) = if u.toNat < w500.toNat then x else s := fun s => ite_eval rfl rfl rfl
  have hu : ∀ r A s : Binary64, (Exp.ite (.ult (v# 3) (.word w58)) (v# 0) (.f64 0) :
      Exp (.f64 :: .f64 :: .f64 :: .u64 :: .f64 :: Γ) .f64).evalP rwPool
      (.cons r (.cons A (.cons s (.cons (t := .u64) u (.cons x ρ))))) = if u.toNat < w58.toNat then r else d64 0 :=
    fun r A s => ite_eval rfl rfl rfl
  unfold farKEIR farKE
  rw [note_eval, note_eval, let_eval, let_eval, hA, let_eval, let_eval, hu]
  show farKOutIR.evalP rwPool (Env.pushT ((farVIR pre b T (nr n)).evalP rwPool _) _) = _
  rw [farVIR_eval]
  exact farKOutIR_eval _ _ _ _ _ _ _ _ _

private theorem lowKIR_eval (b : Bool) (W : L64Words) (n : ℕ) (u : BitVec 64) (x : Binary64) (ρ : Env Γ) :
    (lowKIR b W n).evalP rwPool (.cons (t := .u64) u (.cons x ρ)) = lowK b W n u x := by
  unfold lowKIR lowK
  by_cases h0 : n = 0
  · simp only [h0, ite_true]
    rw [note_eval, unpack_eval, let_eval]
    erw [lnPairIR_eval]; rfl
  by_cases h1 : n = 1
  · simp only [h1, one_ne_zero, ite_true, ite_false]; rfl
  · simp only [h0, h1, ite_false]
    rw [note_eval]
    refine ite_eval rfl rfl ?_
    rw [unpack_eval, let_eval]
    erw [sq2IR_eval]; rfl

end

private theorem ite_eq_eval {Γ : List Ty} {t : Ty} (a c : Exp Γ .u64) (p q : Exp Γ t) (ρ : Env Γ) :
    (Exp.ite (.eq a c) p q).evalP rwPool ρ = if a.evalP rwPool ρ = c.evalP rwPool ρ then p.evalP rwPool ρ else q.evalP rwPool ρ := by
  simp only [Exp.evalP, decide_eq_true_eq]

theorem coldKFn_run (b : Bool) (W : L64Words) (n : ℕ) (name : String) (x : Binary64) : (coldKFn b W n name).run x = coldK b W n x := by
  unfold coldKFn coldK Fn1D.run Exp.eval
  dsimp only
  rw [let_eval, note_eval, ite_eq_eval, note_eval]
  refine if_congr Iff.rfl rfl ?_
  refine ite_eval rfl rfl ?_
  rw [ite_eq_eval]
  refine if_congr Iff.rfl rfl ?_
  exact ite_eval rfl (lowKIR_eval b W n _ x _) rfl

private theorem run_mk (nm : String) (e : Exp [.f64] .f64) (x : Binary64) : (⟨nm, e⟩ : Fn1D).run x = e.evalP rwPool (.cons x .nil) := rfl

private theorem unp2 {Γ : List Ty} {t : Ty} (a : Exp Γ (.tup [.f64, .f64])) (B : Exp (.f64 :: .f64 :: Γ) t) (nm : List String) (ρ : Env Γ)
    {p q : Binary64} (h : a.evalP rwPool ρ = (p, q, ())) :
    (Exp.unpack (ts := [.f64, .f64]) a B nm).evalP rwPool ρ = B.evalP rwPool (.cons q (.cons p ρ)) := by
  show B.evalP rwPool (Env.pushT (a.evalP rwPool ρ) ρ) = _
  rw [h]; rfl

private theorem unp4 {Γ : List Ty} {t : Ty} (a : Exp Γ (.tup [.f64, .f64, .f64, .f64])) (B : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) t)
    (nm : List String) (ρ : Env Γ) {c p q y : Binary64} (h : a.evalP rwPool ρ = (c, p, q, y, ())) :
    (Exp.unpack (ts := [.f64, .f64, .f64, .f64]) a B nm).evalP rwPool ρ =
      B.evalP rwPool (.cons y (.cons q (.cons p (.cons c ρ)))) := by
  show B.evalP rwPool (Env.pushT (a.evalP rwPool ρ) ρ) = _
  rw [h]; rfl

private theorem bits_eval {Γ : List Ty} (x : Binary64) (ρ : Env Γ) :
    (Exp.bits64 (v# 0) : Exp (.f64 :: Γ) .u64).evalP rwPool (.cons x ρ) = bw x := rfl

/-- The first choice of the programs, whatever its bounds. -/
private theorem dom_eval {Γ : List Ty} {t : Ty} (A B : BitVec 64) (p q : Exp (.u64 :: Γ) t) (u : BitVec 64) (ρ : Env Γ) {p' q' : t.denote}
    (hp : p.evalP rwPool (.cons (t := .u64) u ρ) = p') (hq : q.evalP rwPool (.cons (t := .u64) u ρ) = q') :
    (Exp.ite (.expect (.ult (.isub (v# 0) (.word A)) (.word B)) true) p q).evalP rwPool (.cons (t := .u64) u ρ) =
      if (u - A).toNat < B.toNat then p' else q' := ite_eval rfl hp hq

private theorem edge1IR_eval (b : Bool) (W : L64Words) (cold : String) (x : Binary64) :
    (edge1IR b W cold).evalP rwPool (.cons (t := .u64) (bw x) (.cons x .nil)) = edge1 b W x := by
  have hs : (Exp.ite (.ult (.isub (v# 0) (.word (wLo 1))) (.word (w60 - wLo 1))) (.word 0#64)
      (.ite (.ult (.isub (v# 0) (.word wMx)) (.word (wInf - wMx + 1#64))) (.word 0#64) (.word 1#64)) : Exp [.u64, .f64] .u64).evalP rwPool
        (.cons (t := .u64) (bw x) (.cons x .nil)) = side1 (bw x) := ite_eval rfl rfl (ite_eval rfl rfl rfl)
  unfold edge1IR edge1
  dsimp only
  rw [note_eval, Exp.evalP, let_eval, hs]
  show (if decide (side1 (bw x) = 0#64) = true then _ else _) = _
  simp only [decide_eq_true_eq]
  refine if_congr Iff.rfl ?_ (coldKFn_run b W 1 _ x)
  rw [let_eval, let_eval]
  exact ite_eval rfl rfl rfl

theorem kFn_run (pre : String) (b : Bool) (T : List (BitVec 64)) (W : L64Words) {KI : Ker64IR} {K : Ker64} (hK : Ker64IR.Eval KI K) (n : ℕ)
    (name : String) (x : Binary64) : (kFn pre b T W KI n name).run x = kM b T W K n x := by
  delta kFn kM
  rw [run_mk, let_eval, bits_eval]
  refine dom_eval _ _ _ _ _ _ ?_ ?_
  rotate_left
  · by_cases h1 : n = 1
    · simp only [h1, ite_true]; exact edge1IR_eval b W _ x
    · simp only [h1, ite_false]; exact coldKFn_run b W n _ x
  refine ite_eval rfl ?_ ?_
  · exact (unp2 _ _ _ _ (nearKIR_eval b W n _ _ _)).trans rfl
  · exact (unp4 _ _ _ _ (argKIR_eval pre b T n _ _ _)).trans (expTimesIR_eval b hK rwPool _ _ _ _ _)

theorem keFn_run (pre : String) (b : Bool) (T : List (BitVec 64)) (W : L64Words) {KI : Ker64IR} {K : Ker64} (hK : Ker64IR.Eval KI K) (n : ℕ)
    (name : String) (x : Binary64) : (keFn pre b T W KI n name).run x = keM b T W K n x := by
  delta keFn keM
  rw [run_mk, let_eval, bits_eval]
  refine dom_eval _ _ _ _ _ _ ?_ (coldKFn_run b W n _ x)
  refine ite_eval rfl ?_ (ite_eval rfl ?_ (farKEIR_eval pre b T n _ _ _))
  · exact (unp2 _ _ _ _ (nearKIR_eval b W n _ _ _)).trans (sumKEIR_eval b hK W n _ _ _)
  · rw [note_eval]; exact (unp2 _ _ _ _ (rowXIR_eval pre b T n _ _ _)).trans rfl

end Mathri.Special.BesselK.F64
