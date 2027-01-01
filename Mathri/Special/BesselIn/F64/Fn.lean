/-
The binary64 `i0`, `i1`, `i2` (`iFn`) and `i0e`, `i1e` (`ieFn`) as MathriIR programs, in round-to-nearest, with FMA (`b`) or
without; `a = |x|`, `T` the table of `n` (docs/besselin.md):

    a < 31        e^(-a)·I_n(a)/a^n from the row of 3 + a, the powers of a on the pair (`nearP`)
    a ≥ 31        √a·e^(-a)·I_n(a) from the row of 1/a, over √a (`farV`)
    then          the sum of the pair for the scaled functions, else times e^a (`expTimesL`)
    the ends      the first term of the series next to 0, ∞ from 716 on (0 with the scale), NaN: by selections, without a branch
-/
module

public import Mathri.Special.BesselI.F64.Far
public import Mathri.Special.BesselI.F64.Rows
public import Mathri.Special.Shi.F64.Body
public import Mathri.IR.Cold

@[expose] public section

namespace Mathri.Special.BesselIn.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Exp2 Mathri.Special.F64 Mathri.Special.F64.LogRow Mathri.Special.Beta.F64
  Mathri.Special.BesselI.F64 FloatLib.Floats
open Mathri.Special.Expint.F64 (bw ofW wInf wSgn wLh wLl wCp nm wOne)
open Mathri.Special.Shi.F64 (rowCall rowCall_eval rowUnpack_eval)

/-- The words of `31`, `716`, `2^-30`, `2^-55`, `2^58`, `2^500`. -/
def w31 : BitVec 64 := 0x403f000000000000#64
def wOv : BitVec 64 := 0x4086600000000000#64
def wT : BitVec 64 := 0x3e10000000000000#64
def wTe : BitVec 64 := 0x3c80000000000000#64
def w58 : BitVec 64 := 0x4390000000000000#64
def w500 : BitVec 64 := 0x5f30000000000000#64

/-- NaN, 1 and the largest finite number. -/
def wNaN : BitVec 64 := 0x7ff8000000000000#64
def wOneB : BitVec 64 := 0x3ff0000000000000#64
def wMax : BitVec 64 := 0x7fefffffffffffff#64

/-- `3`, `1/2`, `1/8`, `2^-9` and `2^-500`. -/
def w3 : ℕ := 0x4008000000000000
def wHalf : ℕ := 0x3fe0000000000000
def w8th : ℕ := 0x3fc0000000000000
def wm9 : ℕ := 0x3f60000000000000
def wm500 : ℕ := 0x20b0000000000000

/-- What undoes the scale of the rows: `2^-4`, `2^-9`, `2^-14`; that of the last rows without and with the scale of `a`:
`2^-16`, `2^-266`. -/
def wS : ℕ → ℕ
  | 0 => 0x3fb0000000000000
  | 1 => 0x3f60000000000000
  | _ => 0x3f10000000000000
def wF : ℕ := 0x3ef0000000000000
def wFb : ℕ := 0x2f50000000000000

/-! ## The models -/

/-- `2^s·e^(-a)·I_n(a)` as a pair, `a < 31`. -/
def nearP (b : Bool) (T : List (BitVec 64)) (n : ℕ) (a : Binary64) : Binary64 × Binary64 :=
  let P := dirP b T (ixY 47 0x8010#32 (d64 w3 + a)) a
  if n = 0 then P else if n = 1 then (a * P.1, pmX b a P.1 P.2)
  else (a * a * P.1, pmXW b (a * a) (mulE b a a (a * a)) P.1 P.2)

/-- `e^a·e^(-a)·I_n(a)`, `a < 716`. -/
def mainF (b : Bool) (T : List (BitVec 64)) (K : Ker64) (n : ℕ) (u : BitVec 64) (a : Binary64) : Binary64 :=
  if u.toNat < w31.toNat then
    expTimesL b K (d64 (wS n)) (nearP b T n a).1 (nearP b T n a).2 a (d64 0)
  else
    let r := d64 wOne / a
    expTimesL b K (d64 wCp) (farV b T 115 a r r).1 (farV b T 115 a r r).2 (a - d64 wLh) (d64 wLl)

/-- `∞` from 716 on, and NaN. -/
def topW (u : BitVec 64) : BitVec 64 := if (u - wOv).toNat < (wInf - wOv + 1#64).toNat then wInf else wNaN

/-- `i0`, `i1`, `i2` next to 0 and from 716 on, `a = |x|` and its word, `g` the sign of `x`. -/
def edgeF (n : ℕ) (u g : BitVec 64) (a : Binary64) : Binary64 :=
  if n = 0 then ofW (if u.toNat < wT.toNat then wOneB else topW u)
  else if n = 1 then ofW ((if u.toNat < wT.toNat then bw (a * d64 wHalf) else topW u) ^^^ g)
  else ofW (if u.toNat < wT.toNat then bw (a * d64 w8th * a) else topW u)

/-- `i0`, `i1`, `i2`. -/
def iF (b : Bool) (T : List (BitVec 64)) (K : Ker64) (n : ℕ) (x : Binary64) : Binary64 :=
  let u := bw x &&& 0x7fffffffffffffff#64
  let g := bw x &&& wSgn
  if (u - wT).toNat < (wOv - wT).toNat then
    if n = 1 then ofW (bw (mainF b T K n u (ofW u)) ^^^ g) else mainF b T K n u (ofW u)
  else edgeF n u g (ofW u)

/-- `e^(-a)·I_n(a)` for `a ≥ 31`: `A = a·2^-500` for large `a`, and `1/a` is as good as 0 from `2^58` on. -/
def farE (b : Bool) (T : List (BitVec 64)) (u : BitVec 64) (a : Binary64) : Binary64 :=
  let A := if u.toNat < w500.toNat then a else a * d64 wm500
  let r := d64 wOne / A
  let P := farV b T 115 A r (if u.toNat < w58.toNat then r else d64 0)
  (P.1 + P.2) * (if u.toNat < w500.toNat then d64 wF else d64 wFb)

/-- `i0e`, `i1e` next to 0 and at infinity. -/
def edgeE (n : ℕ) (u g : BitVec 64) (a : Binary64) : Binary64 :=
  if n = 0 then ofW (if u.toNat < wTe.toNat then wOneB else if u.toNat < (wInf + 1#64).toNat then 0#64 else wNaN)
  else ofW ((if u.toNat < wTe.toNat then bw (a * d64 wHalf) else if u.toNat < (wInf + 1#64).toNat then 0#64 else wNaN) ^^^ g)

/-- `i0e`, `i1e`. -/
def ieF (b : Bool) (T : List (BitVec 64)) (n : ℕ) (x : Binary64) : Binary64 :=
  let u := bw x &&& 0x7fffffffffffffff#64
  let a := ofW u
  let g := bw x &&& wSgn
  if (u - wTe).toNat < (wInf - wTe).toNat then
    let P := dirP b T (ixY 47 0x8010#32 (d64 w3 + a)) a
    if n = 0 then
      if u.toNat < w31.toNat then (P.1 + P.2) * d64 (wS 0) else farE b T u a
    else ofW (bw (if u.toNat < w31.toNat then a * d64 wm9 * P.1 + pmX b (a * d64 wm9) P.1 P.2 else farE b T u a) ^^^ g)
  else edgeE n u g a

/-! ## The programs -/

section
variable {Γ : List Ty}

/-- `farV`, on `[u, ra, A, …]`. -/
def farVIR (pre : String) (b : Bool) (T : List (BitVec 64)) (j : ℕ) : Exp (.f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  .let_ "r" (rowIdxIR (.f64 wSh) (.word (BitVec.ofNat 32 j)) (v# 0)) <|
  .unpack (names := ["p", "l"]) (rowCall pre b T (v# 1) (v# 0)) <|
  -- [l, p, r, u, ra, A, …]
  .note (.rem "Over sqrt(a) = s + d, d = (a - s*s)/(2*s).") <|
  .let_ "s" (.sqrt64 (v# 5)) <|
  .let_ "rs" (.mul64 (v# 0) (v# 5)) <|
  .let_ "q" (.mul64 (v# 3) (v# 0)) <|
  -- [q, rs, s, l, p, r, u, ra, A, …]
  .let_ "d" (.mul64 (.mul64 (rsEIR b (v# 2) (v# 2) (v# 8)) (v# 1)) (.f64 wHalf)) <|
  .tcons (v# 1) (.tcons (.mul64 (maIR b (.neg64 (v# 1)) (v# 0) (.add64 (rsEIR b (v# 1) (v# 3) (v# 5)) (v# 4))) (v# 2)) .tnil)

/-- The row of `3 + a`, on `[a, …]`. -/
def rowAIR (pre : String) (b : Bool) (T : List (BitVec 64)) : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  .let_ "r" (ixYIR 47 0x8010#32 (.add64 (.f64 w3) (v# 0))) (rowCall pre b T (v# 1) (v# 0))

/-- `a·(p + l)`, on `[l, p, a, …]`. -/
def mul1IR (b : Bool) : Exp (.f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  .let_ "q" (.mul64 (v# 2) (v# 1)) <|
  .tcons (v# 0) (.tcons (maIR b (v# 3) (v# 1) (mulEIR b (v# 3) (v# 2) (v# 0))) .tnil)

/-- `a²·(p + l)`, on `[l, p, a, …]`. -/
def mul2IR (b : Bool) : Exp (.f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  .let_ "a2" (.mul64 (v# 2) (v# 2)) <|
  .let_ "e2" (mulEIR b (v# 3) (v# 3) (v# 0)) <|
  -- [e2, a2, l, p, a, …]
  .let_ "q" (.mul64 (v# 1) (v# 3)) <|
  .tcons (v# 0) (.tcons (.add64 (mulEIR b (v# 2) (v# 4) (v# 0)) (maIR b (v# 2) (v# 3) (.mul64 (v# 1) (v# 4)))) .tnil)

/-- `a·2^-9·(p + l)`, on `[l, p, a, …]`. -/
def sum1IR (b : Bool) : Exp (.f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .let_ "X" (.mul64 (v# 2) (.f64 wm9)) <|
  .let_ "q" (.mul64 (v# 0) (v# 2)) <|
  .add64 (v# 0) (maIR b (v# 1) (v# 2) (mulEIR b (v# 1) (v# 3) (v# 0)))

/-- `nearP`, on `[a, …]`. -/
def nearIR (pre : String) (b : Bool) (T : List (BitVec 64)) (n : ℕ) : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  if n = 0 then rowAIR pre b T
  else .unpack (names := ["p", "l"]) (rowAIR pre b T) (if n = 1 then mul1IR b else mul2IR b)

/-- What `expTimesL` takes, on `[a, u, …]`. -/
def argIR (pre : String) (b : Bool) (T : List (BitVec 64)) (n : ℕ) :
    Exp (.f64 :: .u64 :: Γ) (.tup [.f64, .f64, .f64, .f64, .f64]) :=
  .ite (.ult (v# 1) (.word w31))
    (.note (.rem "a < 31: exp(-a)*I(a), over the powers of a that I has, from the row of 3 + a.") <|
     .unpack (names := ["p", "q"]) (nearIR pre b T n) <|
     .tcons (.f64 (wS n)) (.tcons (v# 1) (.tcons (v# 0) (.tcons (v# 2) (.tcons (.f64 0) .tnil)))))
    (.note (.rem "a >= 31: sqrt(a)*exp(-a)*I(a) from the row of 1/a. exp(a) = 2^31*exp(a - 31*log(2)), as exp(a) overflows first.") <|
     .let_ "ra" (.div64 (.f64 wOne) (v# 0)) <|
     .unpack (names := ["p", "q"]) (.let_ "A" (v# 1) (.let_ "r1" (v# 1) (.let_ "t" (v# 0) (farVIR pre b T 115)))) <|
     .tcons (.f64 wCp) (.tcons (v# 1) (.tcons (v# 0) (.tcons (.sub64 (v# 3) (.f64 wLh)) (.tcons (.f64 wLl) .tnil)))))

/-- `mainF`, on `[a, u, …]`. -/
def mainIR (pre : String) (b : Bool) (T : List (BitVec 64)) (KI : Ker64IR) (n : ℕ) : Exp (.f64 :: .u64 :: Γ) .f64 :=
  .unpack (names := ["c", "p", "q", "y", "d"]) (argIR pre b T n) (expTimesLIR b KI)

/-- The sum of the pair without its scale, on `[q, p, t, ra, A, as, a, u, …]`. -/
def farOutIR : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .u64 :: Γ) .f64 :=
  .let_ "c" (.ite (.ult (v# 7) (.word w500)) (.f64 wF) (.f64 wFb)) <|
  .mul64 (.add64 (v# 2) (v# 1)) (v# 0)

/-- `farE`, on `[a, u, …]`. -/
def farEIR (pre : String) (b : Bool) (T : List (BitVec 64)) : Exp (.f64 :: .u64 :: Γ) .f64 :=
  .note (.rem "a >= 31: sqrt(a)*exp(-a)*I(a) from the row of 1/a, which is as good as 0 from 2^58 on; 2^-500 keeps the") <|
  .note (.rem "residuals of large a in range.") <|
  .let_ "as" (.mul64 (v# 0) (.f64 wm500)) <|
  .let_ "A" (.ite (.ult (v# 2) (.word w500)) (v# 1) (v# 0)) <|
  .let_ "ra" (.div64 (.f64 wOne) (v# 0)) <|
  .let_ "t" (.ite (.ult (v# 4) (.word w58)) (v# 0) (.f64 0)) <|
  -- [t, ra, A, as, a, u, …]
  .unpack (names := ["p", "q"]) (farVIR pre b T 115) farOutIR

/-- `topW`, of the word `u`. -/
def topIR (u : Exp Γ .u64) : Exp Γ .u64 :=
  .ite (.ult (.isub u (.word wOv)) (.word (wInf - wOv + 1#64))) (.word wInf) (.word wNaN)

/-- The overflow flag, where the result is `∞` for a finite argument. -/
def ovFlag {t : Ty} (u : Exp Γ .u64) (e : Exp Γ t) : Exp Γ t :=
  .flag .overflow (.ofBits64 (.ite (.ult (.isub u (.word wOv)) (.word (wInf - wOv))) (.word wMax) (.word 0#64))) e

/-- `edgeF`, on `[u, ux, …]`. -/
def edgeIR (n : ℕ) : Exp (.u64 :: .u64 :: Γ) .f64 :=
  ovFlag (v# 0) <|
  if n = 0 then
    .note (.rem "I0(a) = 1 next to 0; infinite from 716 on; NaN gives NaN.") <|
    .ofBits64 (.ite (.ult (v# 0) (.word wT)) (.word wOneB) (topIR (v# 0)))
  else
    .let_ "a" (.ofBits64 (v# 0)) <|
    if n = 1 then
      .note (.rem "I1(a) = a/2 next to 0; infinite from 716 on; NaN gives NaN; the sign of x.") <|
      .let_ "hb" (.bits64 (.mul64 (v# 0) (.f64 wHalf))) <|
      .let_ "tb" (topIR (v# 2)) <|
      .ofBits64 (.xor (.ite (.ult (v# 3) (.word wT)) (v# 1) (v# 0)) (.and (v# 4) (.word wSgn)))
    else
      .note (.rem "I2(a) = a^2/8 next to 0; infinite from 716 on; NaN gives NaN.") <|
      .let_ "hb" (.bits64 (.mul64 (.mul64 (v# 0) (.f64 w8th)) (v# 0))) <|
      .let_ "tb" (topIR (v# 2)) <|
      .ofBits64 (.ite (.ult (v# 3) (.word wT)) (v# 1) (v# 0))

/-- `edgeE`, on `[u, ux, …]`. -/
def edgeEIR (n : ℕ) : Exp (.u64 :: .u64 :: Γ) .f64 :=
  if n = 0 then
    .note (.rem "1 next to 0, 0 at infinity; NaN gives NaN.") <|
    .ofBits64 (.ite (.ult (v# 0) (.word wTe)) (.word wOneB) (.ite (.ult (v# 0) (.word (wInf + 1#64))) (.word 0#64) (.word wNaN)))
  else
    .note (.rem "a/2 next to 0, 0 at infinity, with the sign of x; NaN gives NaN.") <|
    .let_ "a" (.ofBits64 (v# 0)) <|
    .let_ "hb" (.bits64 (.mul64 (v# 0) (.f64 wHalf))) <|
    .let_ "tb" (.ite (.ult (v# 2) (.word (wInf + 1#64))) (.word 0#64) (.word wNaN)) <|
    .ofBits64 (.xor (.ite (.ult (v# 3) (.word wTe)) (v# 1) (v# 0)) (.and (v# 4) (.word wSgn)))

end

/-- `i0`, `i1`, `i2`. -/
def iFn (pre : String) (b : Bool) (T : List (BitVec 64)) (KI : Ker64IR) (n : ℕ) (name : String) : Fn1D := ⟨name,
  .let_ "ux" (.bits64 (v# 0)) <|
  .let_ "u" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .ite (.expect (.ult (.isub (v# 0) (.word wT)) (.word (wOv - wT))) true)
    (.let_ "a" (.ofBits64 (v# 0)) <|
     .let_ "v" (mainIR pre b T KI n) <|
      -- [v, a, u, ux, x]
      if n = 1 then .ofBits64 (.xor (.bits64 (v# 0)) (.and (v# 3) (.word wSgn))) else v# 0)
    (edgeIR n)⟩

/-- `i0e`, `i1e`. -/
def ieFn (pre : String) (b : Bool) (T : List (BitVec 64)) (n : ℕ) (name : String) : Fn1D := ⟨name,
  .let_ "ux" (.bits64 (v# 0)) <|
  .let_ "u" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .ite (.expect (.ult (.isub (v# 0) (.word wTe)) (.word (wInf - wTe))) true)
    (.let_ "a" (.ofBits64 (v# 0)) <|
      -- [a, u, ux, x]
      if n = 0 then
        .ite (.ult (v# 1) (.word w31))
          (.note (.rem "a < 31: the row of 3 + a.") <|
           .unpack (names := ["p", "q"]) (rowAIR pre b T) <| .mul64 (.add64 (v# 1) (v# 0)) (.f64 (wS 0)))
          (farEIR pre b T)
      else
        .let_ "w" (.ite (.ult (v# 1) (.word w31))
          (.note (.rem "a < 31: exp(-a)*I1(a)/a from the row of 3 + a, times a.") <|
           .unpack (names := ["p", "l"]) (rowAIR pre b T) (sum1IR b))
          (farEIR pre b T)) <|
        .ofBits64 (.xor (.bits64 (v# 0)) (.and (v# 3) (.word wSgn))))
    (edgeEIR n)⟩

/-! ## They are the models -/

section
variable {Γ : List Ty}

theorem farVIR_eval (pre : String) (b : Bool) (T : List (BitVec 64)) (j : ℕ) (u ra A : Binary64) (ρ : Env Γ) :
    (farVIR pre b T j).evalP rwPool (.cons u (.cons ra (.cons A ρ))) = ((farV b T j A ra u).1, (farV b T j A ra u).2, ()) := by
  unfold farVIR
  rw [let_eval]
  refine (rowUnpack_eval pre b T _ _ _ _ _).trans ?_
  cases b <;> rfl

private theorem rowAIR_eval (pre : String) (b : Bool) (T : List (BitVec 64)) (a : Binary64) (ρ : Env Γ) {t : Ty}
    (B : Exp (.f64 :: .f64 :: .f64 :: Γ) t) (names : List String) :
    (Exp.unpack (ts := [.f64, .f64]) (rowAIR pre b T) B names).evalP rwPool (.cons a ρ) =
      B.evalP rwPool (.cons (dirP b T (ixY 47 0x8010#32 (d64 w3 + a)) a).2 (.cons (dirP b T (ixY 47 0x8010#32 (d64 w3 + a)) a).1 (.cons a ρ))) := by
  show B.evalP rwPool (Env.pushT ((rowAIR pre b T).evalP rwPool (.cons a ρ)) (.cons a ρ)) = _
  unfold rowAIR; rw [let_eval, rowCall_eval]; rfl

private theorem mul1IR_eval (b : Bool) (l p a : Binary64) (ρ : Env Γ) :
    (mul1IR b).evalP rwPool (.cons l (.cons p (.cons a ρ))) = (a * p, pmX b a p l, ()) := by
  simp only [mul1IR, Exp.evalP, mulEIR_eval, maIR_evalP, Env.get, pmX]

private theorem mul2IR_eval (b : Bool) (l p a : Binary64) (ρ : Env Γ) :
    (mul2IR b).evalP rwPool (.cons l (.cons p (.cons a ρ))) = (a * a * p, pmXW b (a * a) (mulE b a a (a * a)) p l, ()) := by
  simp only [mul2IR, Exp.evalP, mulEIR_eval, maIR_evalP, Env.get, pmXW]

private theorem sum1IR_eval (b : Bool) (l p a : Binary64) (ρ : Env Γ) :
    (sum1IR b).evalP rwPool (.cons l (.cons p (.cons a ρ))) = a * d64 wm9 * p + pmX b (a * d64 wm9) p l := by
  simp only [sum1IR, Exp.evalP, mulEIR_eval, maIR_evalP, Env.get, pmX]

private theorem nearIR_eval (pre : String) (b : Bool) (T : List (BitVec 64)) (n : ℕ) (a : Binary64) (ρ : Env Γ) :
    (nearIR pre b T n).evalP rwPool (.cons a ρ) = ((nearP b T n a).1, (nearP b T n a).2, ()) := by
  unfold nearIR nearP
  by_cases h0 : n = 0
  · simp only [h0, ite_true]
    unfold rowAIR; rw [let_eval, rowCall_eval]; rfl
  by_cases h1 : n = 1
  · simp only [h1, one_ne_zero, ite_true, ite_false]
    exact (rowAIR_eval pre b T a ρ _ _).trans (mul1IR_eval b _ _ _ _)
  · simp only [h0, h1, ite_false]
    exact (rowAIR_eval pre b T a ρ _ _).trans (mul2IR_eval b _ _ _ _)

private theorem mainIR_eval (pre : String) (b : Bool) (T : List (BitVec 64)) {KI : Ker64IR} {K : Ker64} (hK : Ker64IR.Eval KI K) (n : ℕ)
    (a : Binary64) (u : BitVec 64) (ρ : Env Γ) :
    (mainIR pre b T KI n).evalP rwPool (.cons a (.cons (t := .u64) u ρ)) = mainF b T K n u a := by
  have hA : (argIR pre b T n).evalP rwPool (.cons a (.cons (t := .u64) u ρ)) =
      if u.toNat < w31.toNat then (d64 (wS n), (nearP b T n a).1, (nearP b T n a).2, a, d64 0, ())
      else (d64 wCp, (farV b T 115 a (d64 wOne / a) (d64 wOne / a)).1, (farV b T 115 a (d64 wOne / a) (d64 wOne / a)).2,
        a - d64 wLh, d64 wLl, ()) := by
    unfold argIR
    refine ite_eval rfl ?_ ?_
    · rw [note_eval, unpack_eval, nearIR_eval]; rfl
    · rw [note_eval, let_eval, unpack_eval, let_eval, let_eval, let_eval]
      erw [farVIR_eval]; rfl
  unfold mainIR mainF
  show (expTimesLIR b KI).evalP rwPool (Env.pushT ((argIR pre b T n).evalP rwPool (.cons a (.cons (t := .u64) u ρ)))
    (Env.cons (t := .f64) a (Env.cons (t := .u64) u ρ))) = _
  rw [hA]
  split_ifs <;> exact expTimesLIR_eval b hK rwPool _ _ _ _ _ _

private theorem farOutIR_eval (q p t ra A as a : Binary64) (u : BitVec 64) (ρ : Env Γ) :
    farOutIR.evalP rwPool (.cons q (.cons p (.cons t (.cons ra (.cons A (.cons as (.cons a (.cons (t := .u64) u ρ)))))))) =
      (p + q) * (if u.toNat < w500.toNat then d64 wF else d64 wFb) := by
  unfold farOutIR
  rw [let_eval]
  exact congrArg (fun z : Binary64 => (p + q) * z) (ite_eval rfl rfl rfl)

private theorem farEIR_eval (pre : String) (b : Bool) (T : List (BitVec 64)) (a : Binary64) (u : BitVec 64) (ρ : Env Γ) :
    (farEIR pre b T).evalP rwPool (.cons a (.cons (t := .u64) u ρ)) = farE b T u a := by
  have hA : ∀ s : Binary64, (Exp.ite (.ult (v# 2) (.word w500)) (v# 1) (v# 0) : Exp (.f64 :: .f64 :: .u64 :: Γ) .f64).evalP rwPool
      (.cons s (.cons a (.cons (t := .u64) u ρ))) = if u.toNat < w500.toNat then a else s := fun s => ite_eval rfl rfl rfl
  have hu : ∀ r A s : Binary64, (Exp.ite (.ult (v# 4) (.word w58)) (v# 0) (.f64 0) :
      Exp (.f64 :: .f64 :: .f64 :: .f64 :: .u64 :: Γ) .f64).evalP rwPool
      (.cons r (.cons A (.cons s (.cons a (.cons (t := .u64) u ρ))))) = if u.toNat < w58.toNat then r else d64 0 :=
    fun r A s => ite_eval rfl rfl rfl
  unfold farEIR farE
  rw [note_eval, note_eval, let_eval, let_eval, hA, let_eval, let_eval, hu]
  show farOutIR.evalP rwPool (Env.pushT ((farVIR pre b T 115).evalP rwPool _) _) = _
  rw [farVIR_eval]
  exact farOutIR_eval _ _ _ _ _ _ _ _ _

private theorem topIR_eval (u : Exp Γ .u64) (ρ : Env Γ) : (topIR u).evalP rwPool ρ = topW (u.evalP rwPool ρ) := ite_eval rfl rfl rfl

private theorem edgeIR_eval (n : ℕ) (u ux : BitVec 64) (ρ : Env Γ) :
    (edgeIR n).evalP rwPool (.cons (t := .u64) u (.cons (t := .u64) ux ρ)) = edgeF n u (ux &&& wSgn) (ofW u) := by
  unfold edgeIR edgeF ovFlag
  rw [Exp.evalP]
  by_cases h0 : n = 0
  · simp only [h0, ite_true]
    exact congrArg ofW (ite_eval rfl rfl (topIR_eval _ _))
  by_cases h1 : n = 1
  · simp only [h1, one_ne_zero, ite_true, ite_false]
    rw [let_eval, note_eval, let_eval, let_eval]
    exact congrArg (fun w => ofW (w ^^^ (ux &&& wSgn))) (ite_eval rfl rfl (topIR_eval (v# 2) _))
  · simp only [h0, h1, ite_false]
    rw [let_eval, note_eval, let_eval, let_eval]
    exact congrArg ofW (ite_eval rfl rfl (topIR_eval (v# 2) _))

private theorem edgeEIR_eval (n : ℕ) (u ux : BitVec 64) (ρ : Env Γ) :
    (edgeEIR n).evalP rwPool (.cons (t := .u64) u (.cons (t := .u64) ux ρ)) = edgeE n u (ux &&& wSgn) (ofW u) := by
  unfold edgeEIR edgeE
  by_cases h0 : n = 0
  · simp only [h0, ite_true]
    rw [note_eval]
    exact congrArg ofW (ite_eval rfl rfl (ite_eval rfl rfl rfl))
  · simp only [h0, ite_false]
    rw [note_eval, let_eval, let_eval, let_eval]
    exact congrArg (fun w => ofW (w ^^^ (ux &&& wSgn))) (ite_eval rfl rfl (ite_eval rfl rfl rfl))

end

theorem iFn_run (pre : String) (b : Bool) (T : List (BitVec 64)) {KI : Ker64IR} {K : Ker64} (hK : Ker64IR.Eval KI K) (n : ℕ)
    (name : String) (x : Binary64) : (iFn pre b T KI n name).run x = iF b T K n x := by
  unfold iFn iF Fn1D.run Exp.eval
  dsimp only
  rw [let_eval, let_eval]
  refine ite_eval rfl ?_ (edgeIR_eval n _ _ _)
  rw [let_eval, let_eval, mainIR_eval pre b T hK]
  split_ifs <;> rfl

theorem ieFn_run (pre : String) (b : Bool) (T : List (BitVec 64)) (n : ℕ) (name : String) (x : Binary64) :
    (ieFn pre b T n name).run x = ieF b T n x := by
  unfold ieFn ieF Fn1D.run Exp.eval
  dsimp only
  rw [let_eval, let_eval]
  refine ite_eval rfl ?_ (edgeEIR_eval n _ _ _)
  rw [let_eval]
  by_cases h0 : n = 0
  · simp only [h0, ite_true]
    refine ite_eval rfl ?_ (farEIR_eval pre b T _ _ _)
    rw [note_eval]
    exact rowAIR_eval pre b T _ _ _ _
  · simp only [h0, ite_false]
    rw [let_eval]
    refine congrArg (fun z => ofW (bw z ^^^ (bw x &&& wSgn))) (ite_eval rfl ?_ (farEIR_eval pre b T _ _ _))
    rw [note_eval]
    exact (rowAIR_eval pre b T _ _ _ _).trans (sum1IR_eval b _ _ _ _)

end Mathri.Special.BesselIn.F64
