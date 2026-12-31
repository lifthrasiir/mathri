/-
The binary64 `hypot` of every rounding mode, as MathriIR programs and their Lean models. With
`a >= b` the larger and smaller of `|x|`, `|y|`, first compare the magnitude words.

* When the magnitude words differ by at least `28·2^52`, point results take `a`.
  For finite inputs, this is within an ulp even at the largest finite value.
  For correct rounding, provided there is room for a finite successor, add
  the least subnormal to `a` for nonzero `b`, or zero otherwise.
* Otherwise, for `a` in `[2^-962, 2^1022)`, the kernel on `a`, `b` scaled into its range
  gives `h + l`. The point program `anFn` ends with
  `Mathri.F64.fixDD`, faithful (the directed modes of every `_pN`, `Mathri.TryMode`), `anCRFn` with
  `Mathri.F64.zivDD`, rounded in the mode or NaN (those of `_cr`, `Mathri.TryDir`).

The remaining inputs return NaN to request the fallback.
-/
module

public import Mathri.IR.Mode64
public import Mathri.F64.ModeOut
public import Mathri.F64.ModeDD
public import Mathri.Promise.Try

@[expose] public section

namespace Mathri.Hypot.F64.AnyMode

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## The Lean models -/

/-- `(h, l)` close to `sqrt(A^2 + B^2)`, for `A >= B` in the kernel's range. -/
noncomputable def anKer (m : Mode) (A B : Binary64) : Binary64 × Binary64 :=
  let p := ExecFloat.Binary.mul A A m
  let pe := ExecFloat.Binary.fma A A (-p) m
  let q := ExecFloat.Binary.mul B B m
  let qe := ExecFloat.Binary.fma B B (-q) m
  let s := ExecFloat.Binary.add p q m
  let se := ExecFloat.Binary.sub q (ExecFloat.Binary.sub s p m) m
  let h := ExecFloat.Binary.sqrt s m
  let d := ExecFloat.Binary.fma (-h) h s m
  let lo := ExecFloat.Binary.add d (ExecFloat.Binary.add se (ExecFloat.Binary.add pe qe m) m) m
  (h, ExecFloat.Binary.div lo (ExecFloat.Binary.add h h m) m)

/-- The word of `|x|`. -/
noncomputable def anW (x : Binary64) : BitVec 64 :=
  BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64

/-- The larger word. -/
noncomputable def anHi (x y : Binary64) : BitVec 64 := if (anW x).toNat < (anW y).toNat then anW y else anW x

/-- The smaller word. -/
noncomputable def anLo (x y : Binary64) : BitVec 64 := if (anW x).toNat < (anW y).toNat then anW x else anW y

/-- The scale of the kernel's arguments, from the word of `a`: `2^-600`, `1` or `2^600`. -/
noncomputable def anK (wa : BitVec 64) : Binary64 :=
  if wa.toNat < (0x5f30000000000000#64).toNat then
    if wa.toNat < (0x26f0000000000000#64).toNat then ExecFloat.Binary.ofNatBits 0x6570000000000000
    else ExecFloat.Binary.ofNatBits 0x3ff0000000000000
  else ExecFloat.Binary.ofNatBits 0x1a70000000000000

/-- The inverse of `anK`. -/
noncomputable def anKi (wa : BitVec 64) : Binary64 :=
  if wa.toNat < (0x5f30000000000000#64).toNat then
    if wa.toNat < (0x26f0000000000000#64).toNat then ExecFloat.Binary.ofNatBits 0x1a70000000000000
    else ExecFloat.Binary.ofNatBits 0x3ff0000000000000
  else ExecFloat.Binary.ofNatBits 0x6570000000000000

/-- The least subnormal for a nonzero smaller operand, zero for zero. -/
def anC (wb : BitVec 64) : BitVec 64 :=
  if (0#64).toNat < wb.toNat then 1#64 else 0#64

/-- Keep room for a finite successor even in round-up. -/
def anFar (wa wb : BitVec 64) : Bool :=
  if (0x01bfffffffffffff#64).toNat < (wa - wb).toNat then
    decide (wa.toNat < (0x7fefffffffffffff#64).toNat)
  else false

/-- The function with the kernel `k` and the ending `e` of its double-double (`anKer` with FMA,
`Mathri.Hypot.F64.AnyMode.NoFma.anKerNf` without). -/
noncomputable def anG (k : Mode → Binary64 → Binary64 → Binary64 × Binary64) (e : Mode → Binary64 → Binary64 → Binary64) (m : Mode) (x y : Binary64) :
    Binary64 :=
  let wa := anHi x y
  let wb := anLo x y
  if anFar wa wb then
    ExecFloat.Binary.add (ExecFloat.Binary.ofNatBits wa.toNat)
      (ExecFloat.Binary.ofNatBits (anC wb).toNat) m
  else if (wa - 0x03d0000000000000#64).toNat < (0x7c00000000000000#64).toNat then
    let hl := k m (ExecFloat.Binary.mul (ExecFloat.Binary.ofNatBits wa.toNat) (anK wa) m)
      (ExecFloat.Binary.mul (ExecFloat.Binary.ofNatBits wb.toNat) (anK wa) m)
    ExecFloat.Binary.mul (e m hl.1 hl.2) (anKi wa) m
  else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat

/-- For point results the larger magnitude already lies within one ulp of the norm when
the gap is large. A NaN still requests the fallback. -/
noncomputable def pointG (k : Mode → Binary64 → Binary64 → Binary64 × Binary64)
    (e : Mode → Binary64 → Binary64 → Binary64) (m : Mode) (x y : Binary64) : Binary64 :=
  if (0x01bfffffffffffff#64).toNat < (anHi x y - anLo x y).toNat then
    ExecFloat.Binary.ofNatBits (anHi x y).toNat
  else anG k e m x y

/-- The width of the rounding test, `2^-63`. -/
def wAnE : Nat := 0x3c00000000000000

/-- The faithful function, or NaN. -/
noncomputable def anF : Mode → Binary64 → Binary64 → Binary64 := pointG anKer fixDD

/-- The rounded function, or NaN. -/
noncomputable def anCR : Mode → Binary64 → Binary64 → Binary64 :=
  anG anKer fun m => zivDD m (ExecFloat.Binary.ofNatBits wAnE)

/-! ## The programs -/

/-- `(h, l)`, on `[B, A]`. -/
def anKerIR : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "In any rounding mode: h + l ~ sqrt(A^2 + B^2) within 2^-90 of it.\n\
      p + pe = A^2 and q + qe = B^2 exactly; s + se ~ p + q, d = s - h^2.") <|
    .let_ "p" (.mul64 (v# 1) (v# 1))
  (.let_ "pe" (.fma64 (v# 2) (v# 2) (.neg64 (v# 0)))
  (.let_ "q" (.mul64 (v# 2) (v# 2))
  (.let_ "qe" (.fma64 (v# 3) (v# 3) (.neg64 (v# 0)))
  (.let_ "s" (.add64 (v# 3) (v# 1))
  (.let_ "se" (.sub64 (v# 2) (.sub64 (v# 0) (v# 4)))
  (.let_ "h" (.sqrt64 (v# 1))
  (.let_ "d" (.fma64 (.neg64 (v# 0)) (v# 0) (v# 2))
  (.let_ "lo" (.add64 (v# 0) (.add64 (v# 2) (.add64 (v# 6) (v# 4))))
  (.let_ "l" (.div64 (v# 0) (.add64 (v# 2) (v# 2)))
    (.tcons (v# 3) (.tcons (v# 0) .tnil)))))))))))

theorem anKerIR_evalM (m : Mode) (pool : Nat → Binary32) (A B : Binary64) :
    anKerIR.evalM m pool (.cons B (.cons A .nil)) = ((anKer m A B).1, (anKer m A B).2, ()) := by
  simp only [anKerIR, Exp.evalM, Env.get, anKer]

/-- `(h, l)` by a call of `hypot_any_ker` on `A` and `B`, then `body` on `[l, h, …]`. -/
def anCall {Γ : List Ty} {t : Ty} (A B : Exp Γ .f64) (body : Exp (.f64 :: .f64 :: Γ) t) : Exp Γ t :=
  .unpack (ts := [.f64, .f64]) (names := ["h", "l"])
    (.call (ps := [.f64, .f64]) (params := ["A", "B"]) "hypot_any_ker" .hot anKerIR
      (.tcons A (.tcons B .tnil))) body

theorem anCall_evalM {Γ : List Ty} {t : Ty} (A B : Exp Γ .f64) (body : Exp (.f64 :: .f64 :: Γ) t)
    (m : Mode) (pool : Nat → Binary32) (ρ : Env Γ) :
    (anCall A B body).evalM m pool ρ =
      body.evalM m pool (.cons (anKer m (A.evalM m pool ρ) (B.evalM m pool ρ)).2
        (.cons (anKer m (A.evalM m pool ρ) (B.evalM m pool ρ)).1 ρ)) :=
  congrArg (fun p : Binary64 × Binary64 × Unit => body.evalM m pool (.cons p.2.1 (.cons p.1 ρ)))
    (anKerIR_evalM m pool (A.evalM m pool ρ) (B.evalM m pool ρ))

/-- A call of a kernel on `A` and `B`, then a body on `[l, h, …]`. -/
abbrev KerCall := {Γ : List Ty} → {t : Ty} → Exp Γ .f64 → Exp Γ .f64 → Exp (.f64 :: .f64 :: Γ) t → Exp Γ t

/-- The program with the kernel `ker` and the ending `e`, on `[y, x]`. -/
def anIR (point : Bool) (ker : KerCall) (e : {Γ : List Ty} → Exp (.f64 :: .f64 :: Γ) .f64) : Exp [.f64, .f64] .f64 :=
  .note (.rem "In the caller's rounding mode. wa >= wb are the words of |x|, |y|.") <|
    .let_ "wx" (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))
  (.let_ "wy" (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))
  (.let_ "swap" (.ult (v# 1) (v# 0))
  (.let_ "wa" (.ite (v# 0) (v# 1) (v# 2))
  (.let_ "wb" (.ite (v# 1) (v# 3) (v# 2))
    (let gap : Exp [.u64,.u64,.bool,.u64,.u64,.f64,.f64] .bool := .ult (.word 0x01bfffffffffffff#64) (.isub (v# 1) (v# 0))
     let other : Exp [.u64,.u64,.bool,.u64,.u64,.f64,.f64] .f64 := (.ite (.ult (.isub (v# 1) (.word 0x03d0000000000000#64)) (.word 0x7c00000000000000#64))
          (.note (.rem "\nScale a into [2^-422, 2^500), so that the squares are exact with their \
              errors.") <|
            .let_ "k" (.ite (.ult (v# 1) (.word 0x5f30000000000000#64))
              (.ite (.ult (v# 1) (.word 0x26f0000000000000#64)) (.f64 0x6570000000000000)
                (.f64 0x3ff0000000000000)) (.f64 0x1a70000000000000))
          (.let_ "ki" (.ite (.ult (v# 2) (.word 0x5f30000000000000#64))
              (.ite (.ult (v# 2) (.word 0x26f0000000000000#64)) (.f64 0x1a70000000000000)
                (.f64 0x3ff0000000000000)) (.f64 0x6570000000000000))
          (.let_ "A" (.mul64 (.ofBits64 (v# 3)) (v# 1))
          (.let_ "B" (.mul64 (.ofBits64 (v# 3)) (v# 2))
            (ker (v# 1) (v# 0)
              (.let_ "r" e
                (.mul64 (v# 0) (v# 5))))))))
          (.ofBits64 (.word 0x7ff8000000000000#64)))
     if point then
       .note (.rem "\nFor separated magnitudes, the larger alone is faithful.") <|
       .ite (.expect gap false) (.ofBits64 (v# 1)) other
     else
       .note (.rem "\nFor separated operands, a + (b == 0 ? 0 : 2^-1074) rounds as the norm.") <|
       .ite (.expect gap false)
         (.ite (.ult (v# 1) (.word 0x7fefffffffffffff#64))
         (.add64 (.ofBits64 (v# 1)) (.ofBits64
           (.ite (.ult (.word 0#64) (v# 0)) (.word 1#64) (.word 0#64))))
           (.ofBits64 (.word 0x7ff8000000000000#64)))
         other)))))

/-- The faithful program. -/
def anFn : Fn2D := ⟨"mathri_hypot_p0_any", anIR true anCall fixDDIR⟩

theorem anFn_runM (m : Mode) (x y : Binary64) : anFn.runM m x y = anF m x y := by
  unfold anFn Fn2D.runM anF pointG anG anIR
  by_cases gap : (0x01bfffffffffffff#64).toNat < (anHi x y - anLo x y).toNat <;>
    simp only [anFar, gap, ↓reduceIte, Bool.false_eq_true] <;>
    unfold anHi anLo anW at gap <;>
    simp only [gap, Exp.evalM, Env.get, anCall_evalM, fixDDIR_evalM, anHi, anLo, anW, anK, anKi,
      decide_eq_true_eq, ↓reduceIte] <;> rfl

/-- In the separated branch the only remaining test is room for the successor.
The ordinary kernel's range already excludes all words failing this test. -/
theorem anSelect (wa wb : BitVec 64) (a b c : Binary64) :
    (if anFar wa wb then a
     else if (wa - 0x03d0000000000000#64).toNat < (0x7c00000000000000#64).toNat then b else c) =
    (if (0x01bfffffffffffff#64).toNat < (wa - wb).toNat then
      if wa.toNat < (0x7fefffffffffffff#64).toNat then a else c
     else if (wa - 0x03d0000000000000#64).toNat < (0x7c00000000000000#64).toNat then b else c) := by
  unfold anFar
  by_cases g : (0x01bfffffffffffff#64).toNat < (wa - wb).toNat
  · simp only [g, ite_true, decide_eq_true_eq]
    split_ifs with f u
    · rfl
    · rw [BitVec.toNat_sub, show (0x03d0000000000000#64).toNat = 61 * 2 ^ 52 from rfl,
        show (0x7c00000000000000#64).toNat = 1984 * 2 ^ 52 from rfl] at u
      have := wa.isLt
      rw [show (0x7fefffffffffffff#64).toNat = 2047 * 2 ^ 52 - 1 from rfl] at f
      omega
    · rfl
  · simp only [g, ite_false, Bool.false_eq_true]

/-- The rounded program. -/
def anCRFn : Fn2D := ⟨"mathri_hypot_cr_any", anIR false anCall (zivDDIR wAnE)⟩

theorem anCRFn_runM (m : Mode) (x y : Binary64) : anCRFn.runM m x y = anCR m x y := by
  unfold anCRFn Fn2D.runM anCR anG anIR
  dsimp only
  rw [anSelect]
  simp only [Bool.false_eq_true, ↓reduceIte, Exp.evalM, Env.get, anCall_evalM, zivDDIR_evalM, anHi, anLo, anW, anC, anK, anKi,
      decide_eq_true_eq]
  rfl

end Mathri.Hypot.F64.AnyMode
