/-
The correctly rounding FMA-free binary64 `cosh` and `sinh` programs of the directed modes, as MathriIR
programs and their Lean models (`Mathri.Sinh.chNfCRF`, `shaNfCRF`): NaN, or the value rounded in the mode.
Each path gives a double-double `h + l` of `f(x)` scaled by `2^(1-ie)`; `nfZEnd` renormalises it, applies
Ziv's test in the mode, and scales back. With `a = |x|`:

    a tiny      x moved away from zero (sinh), 1 moved up (cosh)
    a < 1/2     sinh: the double-double of the Taylor polynomial (`shaPoly`)
    a <= 22     (e^a ∓ e^-a)/2 from `exp`'s kernel of every mode without FMA on a and -a
    above       e^a/2 from the kernel

`mathri_sinh_cr` and `mathri_cosh_cr` run them on `2^-1020 ≤ |x| < 690` outside round-to-nearest
(`Mathri.AltDir64`).
-/
module

public import Mathri.Sinh.F64.AnyMode.NoFma.SinhFn
public import Mathri.Sinh.F64.AnyMode.NoFma.CoshCrFn
public import Mathri.Sinh.F64.AnyMode.NoFma.PolyFn
public import Mathri.F64.ModeEnds
public import Mathri.Expm1.F64.AnyMode.Ends

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.Exp2 FloatLib.Floats
open Mathri.F64 (d64 zivDDN zivDDNIR zivDDNIR_evalM)
open Mathri.Expm1 (powW armK wNfStep)
open Mathri.Exp (acKerNf acKerNfIR acKerNfIR_evalM)

/-! ## `sinh` -/

/-- `-y` when the word `ux` of `x` is negative. -/
def nfSgn (ux : BitVec 64) (y : Binary64) : Binary64 :=
  if ux.toNat < wSignB.toNat then y else -y

/-- The word of `3/8`, up to which the polynomial path takes the narrower width. -/
def wNfZ38 : BitVec 64 := 0x3fd8000000000000#64
/-- The word of `3/4`. -/
def wNfZ34 : BitVec 64 := 0x3fe8000000000000#64
/-- The word of `1`. -/
def wNfZOne : BitVec 64 := 0x3ff0000000000000#64
/-- The width `52·2^-65`. -/
def wNfE52 : Nat := 0x3c3a000000000000
/-- The width `38·2^-65`. -/
def wNfE38 : Nat := 0x3c33000000000000

/-- The width of the polynomial path's test, by `a`. -/
def shaPolyW (ax : BitVec 64) : Nat := if ax.toNat < wNfZ38.toNat then wNfE60 else wNfE59

/-- The width of the middle path's test, by `a`. -/
def shaNfW (ax : BitVec 64) : Nat :=
  if ax.toNat < wNfZ34.toNat then wNfE52 else if ax.toNat < wNfZOne.toNat then wNfE38 else wNfE60

/-- The correctly rounding `sinh` in the mode `m`. -/
noncomputable def shaNfCRF (m : Mode) (x : Binary64) : Binary64 :=
  let ux := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  let ax := ux &&& wAbsMask
  if ax.toNat < wNfT26.toNat then
    ExecFloat.Binary.add x
      (ExecFloat.Binary.ofNatBits (ux &&& 0x8000000000000000#64 ||| 1#64).toNat) m
  else
    let a : Binary64 := ExecFloat.Binary.ofNatBits ax.toNat
    if ax.toNat < wNfZHalf.toNat then
      let hl := shaPoly m a
      nfZEnd m (d64 (shaPolyW ax)) (nfSgn ux hl.1) (nfSgn ux hl.2) (d64 wNfTwo)
    else
      let k := acKerNf m a
      if (d64 wT22 : Binary64) < a then
        nfZEnd m (d64 wNfE60) (nfSgn ux k.1) (nfSgn ux k.2.1) (powW (armK k.2.2))
      else
        let hl := shaNfMidHL m k (acKerNf m (-a))
        nfZEnd m (d64 (shaNfW ax)) (nfSgn ux hl.1) (nfSgn ux hl.2) (powW (armK k.2.2))

/-- The end of a path of `sinh` on `[l, h, …]`: the sign of `x` (`pos`), the width, the scale,
`nfZEnd`. -/
def nfSgnEndIR {Γ : List Ty} (pos : Exp (.f64 :: .f64 :: Γ) .bool)
    (E : Exp (.f64 :: .f64 :: .bool :: .f64 :: .f64 :: Γ) .f64)
    (two : Exp (.f64 :: .f64 :: .f64 :: .bool :: .f64 :: .f64 :: Γ) .f64) :
    Exp (.f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "the sign of x") <|
  .let_ "pos" pos
  (.let_ "hs" (.ite (v# 0) (v# 2) (.neg64 (v# 2)))
  (.let_ "ls" (.ite (v# 1) (v# 2) (.neg64 (v# 2)))
  (.let_ "E" E (.let_ "two" two nfZEndIR))))

/-- The program of `sinh` on `x` (variable 0). -/
def shaNfCRIR : Exp [.f64] .f64 :=
  .note (.rem "sinh x, or NaN when the rounding is not decided. a = |x|.") <|
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word wAbsMask))
  (.ite (.ult (v# 0) (.word wNfT26))
    (.note (.rem "sinh x is just beyond x: add 2^-1074 with the sign of x.") <|
      .add64 (v# 2) (.ofBits64 (.or (.and (v# 1) (.word 0x8000000000000000#64))
        (.word 1#64))))
  (.let_ "a" (.ofBits64 (v# 0))
  (.unpack (names := ["h", "l", "E", "two"])
    (.ite (.ult (v# 1) (.word wNfZHalf))
    (.note (.rem "a < 1/2: the double-double of the Taylor polynomial") <|
    .unpack (names := ["h", "l"]) shaPolyIR
      (.tcons (v# 1) (.tcons (v# 0)
        (.tcons (.ite (.ult (v# 3) (.word wNfZ38)) (.f64 wNfE60) (.f64 wNfE59))
        (.tcons (.f64 wNfTwo) .tnil)))))
  (.unpack (names := ["th", "fl", "sb"]) acKerNfIR
  (.ite (.lt64 (.f64 wT22) (v# 3))
    (.note (.rem "a > 22: e^-a does not count") <|
      .tcons (v# 2) (.tcons (v# 1) (.tcons (.f64 wNfE60)
        (.tcons (.ofBits64 (.iadd (.word 0x3ff0000000000000#64) (.shl (.shr (v# 0) 12) 52)))
          .tnil))))
  (.let_ "na" (.neg64 (v# 3))
  (.unpack (names := ["th", "fl", "sb"]) acKerNfIR
  (.note (.rem "D = 2^(ie2 - ie), by the exponent field; N = th2 D is exact") <|
  .let_ "D" (.ofBits64 (.iadd (.word 0x3ff0000000000000#64)
      (.isub (.shl (.shr (v# 0) 12) 52) (.shl (.shr (v# 4) 12) 52))))
  (.let_ "N" (.mul64 (v# 3) (v# 0))
  (.let_ "h" (.sub64 (v# 8) (v# 0))
  (.let_ "e" (.sub64 (.sub64 (v# 9) (v# 0)) (v# 1))
  (.let_ "l" (.add64 (.add64 (.mul64 (.neg64 (v# 5)) (v# 3)) (v# 9)) (v# 0))
  (.tcons (v# 2) (.tcons (v# 0)
    (.tcons (.ite (.ult (v# 13) (.word wNfZ34)) (.f64 wNfE52)
      (.ite (.ult (v# 13) (.word wNfZOne)) (.f64 wNfE38) (.f64 wNfE60)))
    (.tcons (.ofBits64 (.iadd (.word 0x3ff0000000000000#64) (.shl (.shr (v# 9) 12) 52)))
      .tnil))))))))))))))
  -- [two, E, l, h, a, ax, ux, x]
  (.let_ "hh" (v# 3) (.let_ "ll" (v# 3)
  (nfSgnEndIR (.ult (v# 8) (.word wSignB)) (v# 6) (v# 6))))))))

/-- The program of `sinh`, named `name`. -/
def shaNfCRFn (name : String) : Fn1D := ⟨name, shaNfCRIR⟩

theorem nfSgnEndIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty}
    (pos : Exp (.f64 :: .f64 :: Γ) .bool)
    (E : Exp (.f64 :: .f64 :: .bool :: .f64 :: .f64 :: Γ) .f64)
    (two : Exp (.f64 :: .f64 :: .f64 :: .bool :: .f64 :: .f64 :: Γ) .f64)
    (l h : Binary64) (ρ : Env Γ) {p : Bool} {hs ls e t : Binary64}
    (hp : pos.evalM m pool (.cons l (.cons h ρ)) = p)
    (hhs : hs = if p then h else -h) (hls : ls = if p then l else -l)
    (he : E.evalM m pool (.cons ls (.cons hs (.cons p (.cons l (.cons h ρ))))) = e)
    (ht : two.evalM m pool (.cons e (.cons ls (.cons hs (.cons p (.cons l (.cons h ρ)))))) = t) :
    (nfSgnEndIR pos E two).evalM m pool (.cons l (.cons h ρ)) = nfZEnd m e hs ls t := by
  subst hhs hls hp he ht
  unfold nfSgnEndIR
  simp only [Exp.evalM, Env.get, nfZEndIR_evalM]

theorem nfSgnEndIR_eval (m : Mode) (pool : Nat → Binary32) {Γ : List Ty}
    (pos : Exp (.f64 :: .f64 :: Γ) .bool)
    (E : Exp (.f64 :: .f64 :: .bool :: .f64 :: .f64 :: Γ) .f64)
    (two : Exp (.f64 :: .f64 :: .f64 :: .bool :: .f64 :: .f64 :: Γ) .f64)
    (l h : Binary64) (ρ : Env Γ) :
    (nfSgnEndIR pos E two).evalM m pool (.cons l (.cons h ρ)) =
      let p := pos.evalM m pool (.cons l (.cons h ρ))
      let hs := if p then h else -h
      let ls := if p then l else -l
      let e := E.evalM m pool (.cons ls (.cons hs (.cons p (.cons l (.cons h ρ)))))
      nfZEnd m e hs ls
        (two.evalM m pool (.cons e (.cons ls (.cons hs (.cons p (.cons l (.cons h ρ))))))) :=
  nfSgnEndIR_evalM m pool pos E two l h ρ rfl rfl rfl rfl rfl

theorem shaNfCRFn_runM (name : String) (m : Mode) (x : Binary64) :
    (shaNfCRFn name).runM m x = shaNfCRF m x := by
  unfold shaNfCRFn Fn1D.runM shaNfCRIR
  simp only [Exp.evalM, Env.get, Env.pushT, List.reverseAux, acKerNfIR_evalM, nfSgnEndIR_eval,
    shaPolyIR_evalM, decide_eq_true_eq]
  unfold shaNfCRF shaNfW shaPolyW shaNfMidHL chaD nfSgn d64
  dsimp only
  simp only [apply_ite ExecFloat.Binary.ofNatBits]
  split_ifs <;> rfl

end Mathri.Sinh
