/-
The binary64 `hypot` without FMA of every rounding mode, as MathriIR programs and their Lean models: the
scaling and the far case of `Mathri.Hypot.F64.AnyMode.Fn` around a kernel of products of 26-bit halves.
With `ah` the high half of `A` (its word with the low 27 bits cleared, so that `ah²` is exact) and `al` its
low one:

    s + se = ah² + bh²,  t = al·(A + ah) + bl·(B + bh),     A² + B² = s + se + t
    h = √(s + t),  r = ((s - hh²) - hl·(h + hh)) + (se + t),   r ≈ A² + B² - h²,   l = r/2h

`anFnNf` ends with `Mathri.F64.fixDD`, faithful (the directed modes of `_p0` and `_p1`), `anCRFnNf` with
`Mathri.F64.zivDDN`, rounded in the mode or NaN (those of `_cr`); `quickFn` is `√(A² + B²)` scaled back, for
`_p45` and `_p49`.
-/
module

public import Mathri.F64.ModeEnds
public import Mathri.Hypot.F64.AnyMode.Fn
public import Mathri.F64.Hi26

@[expose] public section

namespace Mathri.Hypot.F64.AnyMode.NoFma

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## The Lean models -/

/-- `(h, l)` from `s + se ≈ ah² + bh²` and the rest `t`. -/
noncomputable def anTail (m : Mode) (s se t : Binary64) : Binary64 × Binary64 :=
  let h := ExecFloat.Binary.sqrt (ExecFloat.Binary.add s t m) m
  let hh := hi26 h
  let hl := ExecFloat.Binary.sub h hh m
  let r := ExecFloat.Binary.add
    (ExecFloat.Binary.sub (ExecFloat.Binary.sub s (ExecFloat.Binary.mul hh hh m) m)
      (ExecFloat.Binary.mul hl (ExecFloat.Binary.add h hh m) m) m)
    (ExecFloat.Binary.add se t m) m
  (h, ExecFloat.Binary.div r (ExecFloat.Binary.add h h m) m)

/-- `(h, l)` close to `sqrt(A^2 + B^2)`, for `A >= B` in the kernel's range. -/
noncomputable def anKerNf (m : Mode) (A B : Binary64) : Binary64 × Binary64 :=
  let ah := hi26 A
  let al := ExecFloat.Binary.sub A ah m
  let bh := hi26 B
  let bl := ExecFloat.Binary.sub B bh m
  let p := ExecFloat.Binary.mul ah ah m
  let q := ExecFloat.Binary.mul bh bh m
  let s := ExecFloat.Binary.add p q m
  anTail m s (ExecFloat.Binary.sub q (ExecFloat.Binary.sub s p m) m)
    (ExecFloat.Binary.add (ExecFloat.Binary.mul al (ExecFloat.Binary.add A ah m) m)
      (ExecFloat.Binary.mul bl (ExecFloat.Binary.add B bh m) m) m)

/-- The faithful function, or NaN. -/
noncomputable def anFNf : Mode → Binary64 → Binary64 → Binary64 := pointG anKerNf fixDD

/-- The rounded function, or NaN. -/
noncomputable def anCRNf : Mode → Binary64 → Binary64 → Binary64 :=
  anG anKerNf fun m => zivDDN m (ExecFloat.Binary.ofNatBits wAnE)

/-- `(√(A² + B²), 0)`, for the tiers that need no more. -/
noncomputable def quickKer (m : Mode) (A B : Binary64) : Binary64 × Binary64 :=
  (ExecFloat.Binary.sqrt (ExecFloat.Binary.add (ExecFloat.Binary.mul A A m)
    (ExecFloat.Binary.mul B B m) m) m, ExecFloat.Binary.ofNatBits 0)

/-- The exact power of two at the bottom of the binade of the larger operand. -/
def quickScale (w : BitVec 64) : BitVec 64 := w &&& 0x7ff0000000000000#64

/-- Divide a normal operand by the scale by adjusting its exponent field. -/
noncomputable def quickNorm (w s : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (w + (0x3ff0000000000000#64 - s)).toNat

/-- The larger magnitude across a wide gap, otherwise the scaled norm or a request to retry. -/
noncomputable def quickF (m : Mode) (x y : Binary64) : Binary64 :=
  let wa := anHi x y
  let wb := anLo x y
  if (0x01bfffffffffffff#64).toNat < (wa - wb).toNat then
    ExecFloat.Binary.ofNatBits wa.toNat
  else if (wa - 0x03d0000000000000#64).toNat < (0x7c00000000000000#64).toNat then
    let s := quickScale wa
    let h := quickKer m (quickNorm wa s) (quickNorm wb s)
    ExecFloat.Binary.mul h.1 (ExecFloat.Binary.ofNatBits s.toNat) m
  else ExecFloat.Binary.ofNatBits 0x7ff8000000000000

/-! ## The programs -/

/-- `(h, l)`, on `[B, A]`. -/
def anKerNfIR : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "In any rounding mode: h + l ~ sqrt(A^2 + B^2) within 2^-70 of it.\n\
      ah, al and bh, bl are halves of A and B; s + se = ah^2 + bh^2, t = the rest of A^2 + B^2;\n\
      h = sqrt(A^2 + B^2) roughly, r = A^2 + B^2 - h^2 from the halves hh, hl of h.") <|
    .let_ "ah" (hi26IR (v# 1))
  (.let_ "al" (.sub64 (v# 2) (v# 0))
  (.let_ "bh" (hi26IR (v# 2))
  (.let_ "bl" (.sub64 (v# 3) (v# 0))
  (.let_ "p" (.mul64 (v# 3) (v# 3))
  (.let_ "q" (.mul64 (v# 2) (v# 2))
  (.let_ "s" (.add64 (v# 1) (v# 0))
  (.let_ "se" (.sub64 (v# 1) (.sub64 (v# 0) (v# 2)))
  (.let_ "t" (.add64 (.mul64 (v# 6) (.add64 (v# 9) (v# 7))) (.mul64 (v# 4) (.add64 (v# 8) (v# 5))))
  (.let_ "h" (.sqrt64 (.add64 (v# 2) (v# 0)))
  (.let_ "hh" (hi26IR (v# 0))
  (.let_ "hl" (.sub64 (v# 1) (v# 0))
  (.let_ "r" (.add64 (.sub64 (.sub64 (v# 5) (.mul64 (v# 1) (v# 1)))
      (.mul64 (v# 0) (.add64 (v# 2) (v# 1)))) (.add64 (v# 4) (v# 3)))
  (.let_ "l" (.div64 (v# 0) (.add64 (v# 3) (v# 3)))
    (.tcons (v# 4) (.tcons (v# 0) .tnil)))))))))))))))

theorem anKerNfIR_evalM (m : Mode) (pool : Nat → Binary32) (A B : Binary64) :
    anKerNfIR.evalM m pool (.cons B (.cons A .nil)) = ((anKerNf m A B).1, (anKerNf m A B).2, ()) := by
  simp only [anKerNfIR, hi26IR, Exp.evalM, Env.get, anKerNf, anTail, hi26]

/-- `(h, l)` by a call of `hypot_any_nf_ker` on `A` and `B`, then `body` on `[l, h, …]`. -/
def anCallNf : KerCall := fun A B body =>
  .unpack (ts := [.f64, .f64]) (names := ["h", "l"])
    (.call (ps := [.f64, .f64]) (params := ["A", "B"]) "hypot_any_nf_ker" .hot anKerNfIR
      (.tcons A (.tcons B .tnil))) body

theorem anCallNf_evalM {Γ : List Ty} {t : Ty} (A B : Exp Γ .f64) (body : Exp (.f64 :: .f64 :: Γ) t)
    (m : Mode) (pool : Nat → Binary32) (ρ : Env Γ) :
    (anCallNf A B body).evalM m pool ρ =
      body.evalM m pool (.cons (anKerNf m (A.evalM m pool ρ) (B.evalM m pool ρ)).2
        (.cons (anKerNf m (A.evalM m pool ρ) (B.evalM m pool ρ)).1 ρ)) :=
  congrArg (fun p : Binary64 × Binary64 × Unit => body.evalM m pool (.cons p.2.1 (.cons p.1 ρ)))
    (anKerNfIR_evalM m pool (A.evalM m pool ρ) (B.evalM m pool ρ))

/-- The faithful program. -/
def anFnNf : Fn2D := ⟨"mathri_hypot_p0_any", anIR true anCallNf fixDDIR⟩

theorem anFnNf_runM (m : Mode) (x y : Binary64) : anFnNf.runM m x y = anFNf m x y := by
  unfold anFnNf Fn2D.runM anFNf pointG anG anIR
  by_cases gap : (0x01bfffffffffffff#64).toNat < (anHi x y - anLo x y).toNat <;>
    simp only [anFar, gap, ↓reduceIte, Bool.false_eq_true] <;>
    unfold anHi anLo anW at gap <;>
    simp only [gap, Exp.evalM, Env.get, anCallNf_evalM, fixDDIR_evalM, anHi, anLo, anW, anK, anKi,
      decide_eq_true_eq, ↓reduceIte] <;> rfl

/-- The rounded program. -/
def anCRFnNf : Fn2D := ⟨"mathri_hypot_cr_any", anIR false anCallNf (zivDDNIR wAnE)⟩

theorem anCRFnNf_runM (m : Mode) (x y : Binary64) : anCRFnNf.runM m x y = anCRNf m x y := by
  unfold anCRFnNf Fn2D.runM anCRNf anG anIR
  dsimp only
  rw [anSelect]
  simp only [Bool.false_eq_true, ↓reduceIte, Exp.evalM, Env.get, anCallNf_evalM, zivDDNIR_evalM, anHi, anLo, anW, anC, anK, anKi,
      decide_eq_true_eq]
  rfl

/-- The program of `_p45` and `_p49`. -/
def quickFn : Fn2D :=
  ⟨"mathri_hypot_p45_any",
    .let_ "wx" (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) <|
    .let_ "wy" (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) <|
    .let_ "swap" (.ult (v# 1) (v# 0)) <|
    .let_ "wa" (.ite (v# 0) (v# 1) (v# 2)) <|
    .let_ "wb" (.ite (v# 1) (v# 3) (v# 2)) <|
    .ite (.expect (.ult (.word 0x01bfffffffffffff#64) (.isub (v# 1) (v# 0))) false)
      (.ofBits64 (v# 1))
      (.ite (.ult (.isub (v# 1) (.word 0x03d0000000000000#64)) (.word 0x7c00000000000000#64))
        (.note (.rem "Divide by the power of two at the start of a's binade. Both products are normal.") <|
          .let_ "sc" (.and (v# 1) (.word 0x7ff0000000000000#64)) <|
          .let_ "d" (.isub (.word 0x3ff0000000000000#64) (v# 0)) <|
          .let_ "A" (.ofBits64 (.iadd (v# 3) (v# 0))) <|
          .let_ "B" (.ofBits64 (.iadd (v# 3) (v# 1))) <|
          .mul64 (.sqrt64 (.add64 (.mul64 (v# 1) (v# 1)) (.mul64 (v# 0) (v# 0)))) (.ofBits64 (v# 3)))
        (.ofBits64 (.word 0x7ff8000000000000#64)))⟩

theorem quickFn_runM (m : Mode) (x y : Binary64) : quickFn.runM m x y = quickF m x y := by
  unfold quickFn Fn2D.runM quickF
  simp only [Exp.evalM, Env.get, anHi, anLo, anW, decide_eq_true_eq]
  rfl

end Mathri.Hypot.F64.AnyMode.NoFma
