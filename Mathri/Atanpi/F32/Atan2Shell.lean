/-
The shell of the binary32 `atan2pi` programs (`atan2pif_cr`, `atan2pif_in`, `atan2pif_p0`), first
argument `y`: with `uy`, `ux` the words of `y`, `x` and `ay`, `ax` those of `|y|`, `|x|`,

    finite nonzero y, x     → the general case `gen ux ax ay`, a magnitude, with the sign of `y`
                              (`a2pGeneral`: `ay - 1` and `ax - 1` below `0x7f7fffff`, unsigned)
    NaN in                  → NaN
    otherwise               → the exact value of C23 F.10.1.5 (`a2pSpecial`), with the sign of `y`

The interval version takes the ends of the general case (negated and swapped for a negative `y`),
and `[c, c]` for the value `c` of the scalar shell elsewhere (`atan2pfS`). Both keep
`Atan2piEnds32` whatever the general case (`atan2pfS_ends`).
-/
module

public import Mathri.Atanpi.Atan2Spec
public import Mathri.Atan2.F32.IN.Fn
import Mathri.Atan2.F32.Spec
import Mathri.F32.Class

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR FloatLib.Floats
open Mathri.F32 (nan32 wordOf Ends32 endsW endsWIR bits32_lt)
open Mathri.Atan2 (negEnds ax_nat ux_nat A2Ends)

/-- The magnitude words of `1`, `1/2`, `1/4`, `3/4`. -/
def wONEf : BitVec 32 := 0x3f800000#32
def wHALFf : BitVec 32 := 0x3f000000#32
def wQf : BitVec 32 := 0x3e800000#32
def wQ3f : BitVec 32 := 0x3f400000#32

/-! ## The Lean model -/

/-- Finite nonzero `y` and `x`, on the magnitude words. -/
def a2pGeneral (ax ay : BitVec 32) : Bool :=
  decide ((ay - 1#32).toNat < (0x7f7fffff#32).toNat) && decide ((ax - 1#32).toNat < (0x7f7fffff#32).toNat)

/-- The magnitude word of a special case (no NaN, not general). -/
def a2pSpecial (ux ax ay : BitVec 32) : BitVec 32 :=
  if ay.toNat < (0x7f800000#32).toNat then
    if ax.toNat < (0x7f800000#32).toNat then
      if ay.toNat < (1#32).toNat then (if ux.toNat < (0x80000000#32).toNat then 0#32 else wONEf)
      else wHALFf
    else (if ux.toNat < (0x80000000#32).toNat then 0#32 else wONEf)
  else if ax.toNat < (0x7f800000#32).toNat then wHALFf
  else (if ux.toNat < (0x80000000#32).toNat then wQf else wQ3f)

/-- The scalar shell off the general case: NaN, or the special magnitude with the sign of `y`. -/
def atan2pfS (y x : Binary32) : Binary32 :=
  let uy := wordOf y
  let ux := wordOf x
  let ay := uy &&& 0x7fffffff#32
  let ax := ux &&& 0x7fffffff#32
  if ay.toNat < (0x7f800001#32).toNat then
    if ax.toNat < (0x7f800001#32).toNat then
      ExecFloat.Binary.ofNatBits ((a2pSpecial ux ax ay ^^^ (uy &&& 0x80000000#32)).toNat)
    else nan32
  else nan32

/-- The whole `atan2pif(y, x)` around the general case. -/
def atan2pfG (gen : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32) (y x : Binary32) : Binary32 :=
  let uy := wordOf y
  let ux := wordOf x
  let ay := uy &&& 0x7fffffff#32
  let ax := ux &&& 0x7fffffff#32
  if a2pGeneral ax ay then
    ExecFloat.Binary.ofNatBits ((gen ux ax ay ^^^ (uy &&& 0x80000000#32)).toNat)
  else atan2pfS y x

/-- The whole `atan2pif_in(y, x)` around the general case (magnitude ends). -/
def atan2pfGI (gen : BitVec 32 → BitVec 32 → BitVec 32 → Ends32) (y x : Binary32) : Ends32 :=
  let uy := wordOf y
  let ux := wordOf x
  let ay := uy &&& 0x7fffffff#32
  let ax := ux &&& 0x7fffffff#32
  if a2pGeneral ax ay then
    (if uy.toNat < (0x80000000#32).toNat then gen ux ax ay else negEnds (gen ux ax ay))
  else (atan2pfS y x, atan2pfS y x, ())

/-! ## The programs -/

/-- The general test, in a context `[ax, ay, …]`. -/
def a2pGeneralIR {Γ : List Ty} : Exp (.u32 :: .u32 :: Γ) .bool :=
  .ite (.ult (.isub (v# 1) (.word 1#32)) (.word 0x7f7fffff#32))
    (.ult (.isub (v# 0) (.word 1#32)) (.word 0x7f7fffff#32))
    (.ult (.isub (v# 1) (.word 1#32)) (.word 0x7f7fffff#32))

/-- The special magnitude, in a context `[ax, ay, ux, …]`. -/
def a2pSpecialIR {Γ : List Ty} : Exp (.u32 :: .u32 :: .u32 :: Γ) .u32 :=
  .ite (.ult (v# 1) (.word 0x7f800000#32))
    (.ite (.ult (v# 0) (.word 0x7f800000#32))
      (.ite (.ult (v# 1) (.word 1#32))
        (.ite (.ult (v# 2) (.word 0x80000000#32)) (.word 0#32) (.word wONEf))
        (.word wHALFf))
      (.ite (.ult (v# 2) (.word 0x80000000#32)) (.word 0#32) (.word wONEf)))
    (.ite (.ult (v# 0) (.word 0x7f800000#32)) (.word wHALFf)
      (.ite (.ult (v# 2) (.word 0x80000000#32)) (.word wQf) (.word wQ3f)))

/-- The scalar shell off the general case, in a context `[ax, ay, ux, uy, …]`. -/
def atan2pfSIR {Γ : List Ty} : Exp (.u32 :: .u32 :: .u32 :: .u32 :: Γ) .f32 :=
  .ite (.ult (v# 1) (.word 0x7f800001#32))
    (.ite (.ult (v# 0) (.word 0x7f800001#32))
      (.ofBits (.xor a2pSpecialIR (.and (v# 3) (.word 0x80000000#32))))
      (.ofBits (.word 0x7fc00000#32)))
    (.ofBits (.word 0x7fc00000#32))

/-- `atan2pif`, in the context `[x, y]` of `Mathri.IR.Fn2`, with the general case `gen` (in a
context `[ux, ax, ay, …]`). -/
def atan2pfIR (gen : ∀ {Γ' : List Ty}, Exp (.u32 :: .u32 :: .u32 :: Γ') .u32) : Exp [.f32, .f32] .f32 :=
  -- [uy, x, y], [ux, uy, x, y], [ay, ux, uy, x, y], [ax, ay, ux, uy, x, y]
  .note (.rem "Words of y and x and of |y| and |x|.") <|
  .let_ "uy" (.bits (v# 1))
  (.let_ "ux" (.bits (v# 1))
  (.let_ "ay" (.and (v# 1) (.word 0x7fffffff#32))
  (.let_ "ax" (.and (v# 1) (.word 0x7fffffff#32))
  (.note
    (.rem "Finite nonzero y, x: the general case with the sign of y; else special values.") <|
  .ite a2pGeneralIR
    -- [ux, ax, ay, ux, uy, x, y], with `ax`, `ay` reordered for `gen`
    (.ofBits (.xor (.let_ "ay" (v# 1) (.let_ "ax" (v# 1)
        (.let_ "ux" (v# 4) gen))) (.and (v# 3) (.word 0x80000000#32))))
    atan2pfSIR))))

/-- `atan2pif_in`, in the context `[x, y]` of `Mathri.IR.Fn2I`. -/
def atan2pfIRI (gen : ∀ {Γ' : List Ty}, Exp (.u32 :: .u32 :: .u32 :: Γ') (.tup [.f32, .f32])) :
    Exp [.f32, .f32] (.tup [.f32, .f32]) :=
  .note (.rem "Words of y and x and of |y| and |x|.") <|
  .let_ "uy" (.bits (v# 1))
  (.let_ "ux" (.bits (v# 1))
  (.let_ "ay" (.and (v# 1) (.word 0x7fffffff#32))
  (.let_ "ax" (.and (v# 1) (.word 0x7fffffff#32))
  (.note
      (.rem "General case: e = the ends of the magnitude, swapped and negated for negative y.") <|
  .ite a2pGeneralIR
    -- [e, ax, ay, ux, uy, x, y]
    (.let_ "e" (.let_ "ay" (v# 1) (.let_ "ax" (v# 1) (.let_ "ux" (v# 4) gen)))
      (.ite (.ult (v# 4) (.word 0x80000000#32)) (v# 0)
        -- [hi, lo, e, ax, ay, ux, uy, x, y]
        (.unpack (names := ["lo", "hi"]) (v# 0)
          (.tcons (.ofBits (.xor (.bits (v# 0)) (.word 0x80000000#32)))
            (.tcons (.ofBits (.xor (.bits (v# 1)) (.word 0x80000000#32))) .tnil)))))
    (.note (.rem "Special values: the scalar value c as both ends.") <|
      .let_ "c" atan2pfSIR (.tcons (v# 0) (.tcons (v# 0) .tnil)))))))

/-! ## The programs compute the models -/

section
variable (pool : Nat → Binary32)

private theorem a2pGeneralIR_eval {Γ : List Ty} (ax ay : BitVec 32) (ρ : Env Γ) :
    (a2pGeneralIR (Γ := Γ)).evalP pool (.cons ax (.cons ay ρ)) = a2pGeneral ax ay := by
  unfold a2pGeneralIR a2pGeneral
  simp only [Exp.evalP, Env.get]
  by_cases h : (ay - 1#32).toNat < (0x7f7fffff#32).toNat <;> simp

theorem atan2pfIR_eval {gen : ∀ {Γ' : List Ty}, Exp (.u32 :: .u32 :: .u32 :: Γ') .u32}
    {genF : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32}
    (hgen : ∀ {Γ' : List Ty} (ux ax ay : BitVec 32) (ρ : Env Γ'),
      gen.evalP pool (.cons ux (.cons ax (.cons ay ρ))) = genF ux ax ay)
    (y x : Binary32) :
    (atan2pfIR gen).evalP pool (.cons x (.cons y .nil)) = atan2pfG genF y x := by
  simp only [atan2pfIR, Exp.evalP, Env.get, a2pGeneralIR_eval, hgen, atan2pfSIR, a2pSpecialIR,
    decide_eq_true_eq]
  rfl

theorem atan2pfIRI_eval {gen : ∀ {Γ' : List Ty}, Exp (.u32 :: .u32 :: .u32 :: Γ') (.tup [.f32, .f32])}
    {genF : BitVec 32 → BitVec 32 → BitVec 32 → Ends32}
    (hgen : ∀ {Γ' : List Ty} (ux ax ay : BitVec 32) (ρ : Env Γ'),
      gen.evalP pool (.cons ux (.cons ax (.cons ay ρ))) = genF ux ax ay)
    (y x : Binary32) :
    (atan2pfIRI gen).evalP pool (.cons x (.cons y .nil)) = atan2pfGI genF y x := by
  simp only [atan2pfIRI, Exp.evalP, Env.get, a2pGeneralIR_eval, hgen, atan2pfSIR, a2pSpecialIR,
    decide_eq_true_eq]
  rfl

end

end Mathri.Atanpi
