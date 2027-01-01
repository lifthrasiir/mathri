/-
The binary64 `log1p`, `log2p1` and `log10p1` programs of every rounding mode (`lpFn`), on the kernel
of the `cr` fast paths of the logarithms (`Mathri.Log.lcrEnd`), every operation rounding in the
caller's mode `m`. With `L = log b`:

    |x| < 2^-56       the tiny arm (below)
    |x| < 2^-8        the kernel on v = x, s = 0:  t = x·C0h, a its error
    x > -1            u = RN_m(1 + x), c = 1 + x - u, d = c / u,
                      the kernel on u, a + d·C0h in place of a
    x = -1            -∞  (divide-by-zero)
    x < -1            NaN (invalid)

The two forms of `c`, for `|x| < 1` and not, are both computed and one selected: a branch there is mispredicted in
half of the calls on ordinary inputs.

The end is the rounding test (`cr`: NaN if undecided) or the correction
`Mathri.F64.fixDD` (faithful).
The tiny arm is `x` for `log1p`; for `log2p1` and `log10p1` it is the correction of a double-double
of `2^200·x/L`, scaled back, and below `2^-1022` (`2^-1020` for base 10) the integer nearest to
`|x|·2^1074 / L`, by a 64-bit fixed-point product, which is the word of the result.
-/
module

public import Mathri.Log.F64.AnyMode.CrFn
public import Mathri.F64.ModeOut

@[expose] public section

namespace Mathri.Log1p.AnyMode

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Log2 Mathri.Log1p FloatLib.Floats

/-- What differs between the functions and the two ends. -/
structure LPArgs where
  /-- base `e` -/
  e : Bool
  P : LFWords
  /-- the word of the width constant -/
  cE : Nat
  /-- the rounding test (`cr`) or the correction -/
  cr : Bool
  /-- the word below which the integer arm runs (`0` for `log1p`) -/
  wT : BitVec 64
  /-- `floor(2^63 / log b)` -/
  C : BitVec 64

/-- The word of `2^-56`. -/
def wLpTiny : BitVec 64 := 0x3c70000000000000#64
/-- The word of `2^-8`. -/
def wLpSmall : BitVec 64 := 0x3f70000000000000#64
/-- The word of `2^200`. -/
def wLpUp : Nat := 0x4c70000000000000
/-- The word of `2^-200`. -/
def wLpDown : Nat := 0x3370000000000000

/-! ## The Lean model -/

/-- The end on the kernel. -/
noncomputable def lpEnd (A : LPArgs) (m : Mode) (v s t a : Binary64) : Binary64 :=
  if A.cr then lcrEnd m A.P A.cE v s t a
  else fixDD m (lcrH m s t) (lcrL m A.P v s t a)

/-- The integer nearest to `n / log b`, `n` the integer of the word `ax` of `|x|`. -/
def lpInt (C ax : BitVec 64) : BitVec 64 :=
  let n := if ax.toNat < (0x0020000000000000#64).toNat then ax
    else (ax - 0x0010000000000000#64) <<< 1
  (BitVec.ofNat 64 ((n <<< 2).toNat * C.toNat / 2 ^ 64) + 1#64) >>> 1

/-- The double-double of `2^200·x / log b`, corrected and scaled back. -/
noncomputable def lpScaled (A : LPArgs) (m : Mode) (x : Binary64) : Binary64 :=
  let xs := ExecFloat.Binary.mul x (d64 wLpUp) m
  let h := ExecFloat.Binary.mul xs (d64 A.P.c0h) m
  let l := ExecFloat.Binary.fma xs (d64 A.P.c0l)
    (ExecFloat.Binary.fma xs (d64 A.P.c0h) (-h) m) m
  ExecFloat.Binary.mul (fixDD m h l) (d64 wLpDown) m

/-- The tiny arm. -/
noncomputable def lpTiny (A : LPArgs) (m : Mode) (x : Binary64) : Binary64 :=
  let ux := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  let ax := ux &&& 0x7fffffffffffffff#64
  if A.e then x
  else if ax.toNat < A.wT.toNat then
    ExecFloat.Binary.ofNatBits (lpInt A.C ax ||| (ux &&& 0x8000000000000000#64)).toNat
  else lpScaled A m x

/-- The arm `|x| < 2^-8`. -/
noncomputable def lpSmall (A : LPArgs) (m : Mode) (x : Binary64) : Binary64 :=
  lpEnd A m x (d64 0) (lcrT m A.e A.P x) (lcrA m A.e A.P x (d64 0) (lcrT m A.e A.P x))

/-- `u = 1 + x`, in the mode `m`. -/
noncomputable def lpU (m : Mode) (x : Binary64) : Binary64 := ExecFloat.Binary.add x (d64 wOne64) m

/-- `c ≈ 1 + x - u`. -/
noncomputable def lpC (m : Mode) (x : Binary64) : Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
      (0x3ff0000000000000#64).toNat then
    ExecFloat.Binary.sub x (ExecFloat.Binary.sub (lpU m x) (d64 wOne64) m) m
  else ExecFloat.Binary.sub (d64 wOne64) (ExecFloat.Binary.sub (lpU m x) x m) m

/-- The rest of the kernel on `u`, plus `c/u` in base `b`. -/
noncomputable def lpA (A : LPArgs) (m : Mode) (x : Binary64) : Binary64 :=
  let u := lpU m x
  let v := lcrV m A.P u
  let d := ExecFloat.Binary.div (lpC m x) u m
  ExecFloat.Binary.add (lcrA m A.e A.P v (lcrLo m A.P u) (lcrT m A.e A.P v))
    (if A.e then d else ExecFloat.Binary.mul d (d64 A.P.c0h) m) m

/-- The arm `|x| ≥ 2^-8`, `x > -1`. -/
noncomputable def lpBig (A : LPArgs) (m : Mode) (x : Binary64) : Binary64 :=
  let u := lpU m x
  lpEnd A m (lcrV m A.P u) (lcrS m A.P u) (lcrT m A.e A.P (lcrV m A.P u)) (lpA A m x)

/-- The result at `-1`: `-∞`, undecided in `cr` (`log 0` is `0` in `ℝ`). -/
def lpPole (A : LPArgs) : BitVec 64 :=
  if A.cr then 0x7ff8000000000000#64 else 0xfff0000000000000#64

/-- The whole program. -/
noncomputable def lpF (A : LPArgs) (m : Mode) (x : Binary64) : Binary64 :=
  let ux := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  let ax := ux &&& 0x7fffffffffffffff#64
  if ax.toNat < wLpTiny.toNat then lpTiny A m x
  else if ax.toNat < wLpSmall.toNat then lpSmall A m x
  else if ux.toNat < (0xbff0000000000000#64).toNat then lpBig A m x
  else if ux = 0xbff0000000000000#64 then ExecFloat.Binary.ofNatBits (lpPole A).toNat
  else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat

/-! ## The program -/

/-- The kernel and the correction on `[a, t, s, v]`. -/
def lpFixIR (P : LFWords) {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "\nh + l ~ log from s (table, exponent), t ~ v/ln b, a (low part), poly in v") <|
  .let_ "h" (.add64 (v# 2) (v# 1))
  -- l0: [h, a, t, s, v]
  (.let_ "l0" (.add64 (.add64 (.sub64 (v# 3) (v# 0)) (v# 2)) (v# 1))
  -- v2: [l0, h, a, t, s, v]
  (.let_ "v2" (.mul64 (v# 5) (v# 5))
  -- l: [v2, l0, h, a, t, s, v]
  (.let_ "l" (.fma64 (v# 0)
      (.fma64 (v# 0)
        (.fma64 (v# 0) (.fma64 (v# 6) (.f64 P.p5) (.f64 P.p4))
          (.fma64 (v# 6) (.f64 P.p3) (.f64 P.p2)))
        (.fma64 (v# 6) (.f64 P.p1) (.f64 P.p0)))
      (v# 1))
  -- [l, h, …]
  (.let_ "h'" (v# 3) (.let_ "l'" (v# 1) fixDDIR)))))

theorem lpFixIR_evalM (P : LFWords) (m : Mode) (pool : Nat → Binary32) {Γ : List Ty}
    (v s t a : Binary64) (ρ : Env Γ) :
    (lpFixIR P).evalM m pool (.cons a (.cons t (.cons s (.cons v ρ)))) =
      fixDD m (lcrH m s t) (lcrL m P v s t a) := by
  simp only [lpFixIR, Exp.evalM, Env.get, fixDDIR_evalM]
  rfl

/-- The end. -/
def lpEndIR (A : LPArgs) {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  if A.cr then lcrEndIR A.P A.cE else lpFixIR A.P

theorem lpEndIR_evalM (A : LPArgs) (m : Mode) (pool : Nat → Binary32) {Γ : List Ty}
    (v s t a : Binary64) (ρ : Env Γ) :
    (lpEndIR A).evalM m pool (.cons a (.cons t (.cons s (.cons v ρ)))) = lpEnd A m v s t a := by
  unfold lpEndIR lpEnd
  split
  · rw [lcrEndIR_evalM]
  · rw [lpFixIR_evalM]

/-- The tiny arm on `x`. -/
def lpTinyIR (A : LPArgs) : Exp [.f64] .f64 :=
  if A.e then .note (.rem "log1p(x) is within x^2 of x, and x is faithful") (v# 0)
  else
    .let_ "ux" (.bits64 (v# 0))
    (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
    (.ite (.ult (v# 0) (.word A.wT))
      (.note (.rem "The result is subnormal or nearly: the word of its magnitude is the integer \
          nearest to |x|*2^1074 / log(b).") <|
       .let_ "n" (.ite (.ult (v# 0) (.word 0x0020000000000000#64)) (v# 0)
          (.shl (.isub (v# 0) (.word 0x0010000000000000#64)) 1))
       (.ofBits64 (.or (.shr (.iadd (.umulhi (.shl (v# 0) 2) (.word A.C)) (.word 1#64)) 1)
          (.and (v# 2) (.word 0x8000000000000000#64)))))
      (.note (.rem "x/log(b) as a double-double of 2^200*x/log(b), corrected and scaled back") <|
       .let_ "xs" (.mul64 (v# 2) (.f64 wLpUp))
      (.let_ "h" (.mul64 (v# 0) (.f64 A.P.c0h))
      (.let_ "l" (.fma64 (v# 1) (.f64 A.P.c0l) (.fma64 (v# 1) (.f64 A.P.c0h) (.neg64 (v# 0))))
      (.let_ "r" fixDDIR
        (.mul64 (v# 0) (.f64 wLpDown))))))))

private theorem lpTinyIR_evalM (A : LPArgs) (m : Mode) (pool : Nat → Binary32) (x : Binary64) :
    (lpTinyIR A).evalM m pool (.cons x .nil) = lpTiny A m x := by
  unfold lpTinyIR lpTiny
  cases h : A.e
  · simp only [Exp.evalM, Env.get, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
      fixDDIR_evalM]
    split
    · simp only [lpInt]
    · rfl
  · simp only [Exp.evalM, Env.get, ↓reduceIte]

/-- The arm `|x| < 2^-8`. -/
def lpSmallIR (A : LPArgs) : Exp [.f64] .f64 :=
  .note (.rem "\n|x| < 2^-8: the kernel on v = x itself") <|
  .let_ "t" (if A.e then v# 0 else .mul64 (v# 0) (.f64 A.P.c0h))
  -- [t, x]
  (.let_ "a" (if A.e then .f64 0 else .add64 (.fma64 (v# 1) (.f64 A.P.c0h) (.neg64 (v# 0)))
      (.fma64 (v# 1) (.f64 A.P.c0l) (.f64 0)))
  -- [a, t, x]
  (.let_ "v" (v# 2) (.let_ "s" (.f64 0) (.let_ "t'" (v# 3) (.let_ "a'" (v# 3)
    (lpEndIR A))))))

private theorem lpSmallIR_evalM (A : LPArgs) (m : Mode) (pool : Nat → Binary32) (x : Binary64) :
    (lpSmallIR A).evalM m pool (.cons x .nil) = lpSmall A m x := by
  unfold lpSmallIR lpSmall
  cases h : A.e <;>
    simp only [Exp.evalM, Env.get, lpEndIR_evalM, lcrT, lcrA, d64, Bool.false_eq_true,
      ↓reduceIte]

/-- The arm `|x| ≥ 2^-8`. -/
def lpBigIR (A : LPArgs) : Exp [.f64] .f64 :=
  .note (.rem "\nu + c = 1 + x, and log(u + c) = log(u) + c/u up to 2^-100") <|
  .let_ "u" (.add64 (v# 0) (.f64 wOne64))
  -- [u, x]
  (.let_ "c" (.let_ "c1" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wOne64)))
      -- [c1, u, x]
      (.let_ "c2" (.sub64 (.f64 wOne64) (.sub64 (v# 1) (v# 2)))
      -- [c2, c1, u, x]
      (.ite (.ult (.and (.bits64 (v# 3)) (.word 0x7fffffffffffffff#64))
        (.word 0x3ff0000000000000#64)) (v# 1) (v# 0))))
  -- [c, u, x]
  (.let_ "d" (.div64 (v# 0) (v# 1))
  -- [d, c, u, x]
  (.let_ "u'" (v# 2)
  (lfFrontIR A.P
    -- [lo, s, kf, v, iw, kk, uu, ix, u, d, c, u, x]
    (.let_ "t" (if A.e then v# 3 else .mul64 (v# 3) (.f64 A.P.c0h))
    -- [t, lo, s, kf, v, …, d at 10]
    (.let_ "a" (.add64
        (if A.e then v# 1 else .add64 (.fma64 (v# 4) (.f64 A.P.c0h) (.neg64 (v# 0)))
          (.fma64 (v# 4) (.f64 A.P.c0l) (v# 1)))
        (if A.e then v# 10 else .mul64 (v# 10) (.f64 A.P.c0h)))
    -- [a, t, lo, s, kf, v, …]
    (.let_ "v" (v# 5) (.let_ "s" (v# 4) (.let_ "t'" (v# 3) (.let_ "a'" (v# 3)
      (lpEndIR A)))))))))))

private theorem lpBigIR_evalM (A : LPArgs) (m : Mode) (pool : Nat → Binary32) (x : Binary64) :
    (lpBigIR A).evalM m pool (.cons x .nil) = lpBig A m x := by
  unfold lpBigIR lpBig lpA lpC lpU
  simp only [Exp.evalM, Env.get, lcrFront_evalM, decide_eq_true_eq]
  cases h : A.e <;>
    simp only [Exp.evalM, Env.get, lpEndIR_evalM, lcrT, lcrA, d64, Bool.false_eq_true,
      ↓reduceIte]

/-- The program. -/
def lpFn (A : LPArgs) (name : String) : Fn1D :=
  ⟨name, .note (.rem "For finite x with |x| < 2^1000, in the current rounding mode.") <|
    .ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wLpTiny))
      (lpTinyIR A)
      (.ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wLpSmall))
        (lpSmallIR A)
        (.ite (.expect (.ult (.bits64 (v# 0)) (.word 0xbff0000000000000#64)) true)
          (lpBigIR A)
          (.ite (.eq (.bits64 (v# 0)) (.word 0xbff0000000000000#64))
            (.flag .divByZero (v# 0) (.ofBits64 (.word (lpPole A))))
            (.flag .invalid (v# 0) (.ofBits64 (.word 0x7ff8000000000000#64))))))⟩

theorem lpFn_runM (A : LPArgs) (name : String) (m : Mode) (x : Binary64) :
    (lpFn A name).runM m x = lpF A m x := by
  unfold lpFn Fn1D.runM lpF
  simp only [Exp.evalM, Env.get, lpTinyIR_evalM, lpSmallIR_evalM, lpBigIR_evalM,
    decide_eq_true_eq]

end Mathri.Log1p.AnyMode
