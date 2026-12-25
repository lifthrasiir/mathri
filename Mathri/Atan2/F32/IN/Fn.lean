/-
`atan2f_in`, the enclosure of the binary32 `atan2`, as a MathriIR program and its Lean model. It is
`atan2f_cr` (`Mathri.Atan2.F32.Fn`) with both ends of the magnitude `G` of the result, negated and
swapped for a `y` with its sign bit set:

    NaN in                 → [NaN, NaN]
    exact zeros            → [0, 0]
    π, π/2, π/4, 3π/4      → [w - 1, w] for the word `w` of RN, which lies above
    the general case       → the tiny branch: the ends from the binary64 below `q0`
                             (`Mathri.Atan2.F32.IN.Tiny`); elsewhere the ends from `r`
                             (`F32.tailF`) when `r` lies more than `2^-46·r` from `RN32(r)`
                             (`a2fGate`), else the word below `G` from the accurate path with
                             the truncated output and the next word (`atan2f_in_accurate`).
-/
module

public import Mathri.Atan2.F32.CR.Fn
public import Mathri.Atan2.F32.IN.Gate
public import Mathri.Atan2.F32.IN.Lin

@[expose] public section

namespace Mathri.Atan2

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.F32 (Ends32 endsW endsWIR k46 m63)
open Mathri.F32 (wordOf)
open Mathri.Atan (AtWords ArcAccData)

/-! ## The Lean model -/

/-- The tiny branch of `atan2f_in`: the ends from the binary64 below `q0`. -/
def a2fTinyIn (q0 : Binary64) : Ends32 :=
  F32.tailF (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits q0) - 1#64).toNat)

/-- The tail of `atan2f_in`: the ends from `r` when the gate passes, else those of the accurate path
(as its program computes it). -/
def a2fTailIn (pool : Nat → Binary32) (D : ArcAccData) (r a b : Binary64) (xpos inv : Bool) :
    Ends32 :=
  if a2fGate r then F32.tailF r
  else
    let w := (a2fAccIRG outT D [.u64, .u64, .u64, .u64]).evalP pool (accEnv a b xpos inv)
    endsW w (w + 1#32)

/-- `[w - 1, w]`: the ends of a constant whose RN word `w` lies above it. -/
def endsBelow (w : BitVec 32) : Ends32 := endsW (w - 1#32) w

/-- The magnitude ends on `ux`, `ax`, `ay` (no NaN), around the general case `gen ux ax ay`. -/
def a2fMagI (gen : BitVec 32 → BitVec 32 → BitVec 32 → Ends32) (ux ax ay : BitVec 32) : Ends32 :=
  if ay.toNat < (0x7f800000#32).toNat then
    if ax.toNat < (0x7f800000#32).toNat then
      if ay.toNat < (1#32).toNat then
        (if ux.toNat < (0x80000000#32).toNat then endsW 0#32 0#32 else endsBelow wPIf)
      else if ax.toNat < (1#32).toNat then endsBelow wPI2f else gen ux ax ay
    else (if ux.toNat < (0x80000000#32).toNat then endsW 0#32 0#32 else endsBelow wPIf)
  else if ax.toNat < (0x7f800000#32).toNat then endsBelow wPI2f
  else (if ux.toNat < (0x80000000#32).toNat then endsBelow wPI4f else endsBelow wPI34f)

/-- The ends negated and swapped: `[-hi, -lo]`, by the sign bits. -/
def negEnds (e : Ends32) : Ends32 :=
  endsW (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits e.2.1) ^^^ 0x80000000#32)
    (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits e.1) ^^^ 0x80000000#32)

/-- The whole `atan2f_in(y, x)` around the general case. -/
def atan2fGI (gen : BitVec 32 → BitVec 32 → BitVec 32 → Ends32) (y x : Binary32) : Ends32 :=
  let uy := wordOf y
  let ux := wordOf x
  let ay := uy &&& 0x7fffffff#32
  let ax := ux &&& 0x7fffffff#32
  if ay.toNat < (0x7f800001#32).toNat then
    if ax.toNat < (0x7f800001#32).toNat then
      if uy.toNat < (0x80000000#32).toNat then a2fMagI gen ux ax ay else negEnds (a2fMagI gen ux ax ay)
    else endsW 0x7fc00000#32 0x7fc00000#32
  else endsW 0x7fc00000#32 0x7fc00000#32

/-! ## The program -/

/-- The tiny branch, in a context `[xpos, q0, …]`. -/
def a2fTinyInIR {Γ : List Ty} : Exp (.bool :: .f64 :: Γ) (.tup [.f32, .f32]) :=
  .let_ "qd" (.note (.rem "Tiny case: the ends from the binary64 just below q0.")
      (.ofBits64 (.isub (.bits64 (v# 1)) (.word 1#64)))) F32.tailIR

/-- The gate on `r`, in the context `[r, a, b, xpos, inv, …]`, with `acc` (the word below `G`) when
it fails. -/
def tailInIR {Γ : List Ty} (acc : Exp (TailCtx Γ) .u32) : Exp (TailCtx Γ) (.tup [.f32, .f32]) :=
  .ite (.note (.rem "\nIf r is more than 2^-46*r from RN32(r), the ends follow from r; else") <|
        .note (.rem "take the accurate path for the binary32 below the magnitude.")
      (.ult (.isub (.and (.bits64 (v# 0)) (.word m63)) (.word k46))
      (.and (.bits64 (.sub64 (v# 0) (.ext (.rnd (v# 0))))) (.word m63))))
    F32.tailIR
    -- [w, r, a, b, xpos, inv, …]
    (.let_ "w" acc (.tcons (.ofBits (v# 0)) (.tcons (.ofBits (.iadd (v# 0) (.word 1#32))) .tnil)))

/-- The tail of `atan2f_in`, in the context `[r, a, b, xpos, inv, …]`. -/
def a2fTailInIR (D : ArcAccData) {Γ : List Ty} : Exp (TailCtx Γ) (.tup [.f32, .f32]) :=
  tailInIR (a2fAccCallT D (.bits64 (v# 1)) (.bits64 (v# 2)) (.ite (v# 3) (.word 0#64) (.word 1#64))
    (.ite (v# 4) (.word 1#64) (.word 0#64)))

/-- `[w - 1, w]` as a program. -/
def endsBelowIR {Γ : List Ty} (w : BitVec 32) : Exp Γ (.tup [.f32, .f32]) := endsWIR (w - 1#32) w

/-- The magnitude ends, in a context `[ax, ay, ux, …]`, around the general case `gen` (in a context
`[ux, ax, ay, …]`). -/
def a2fMagIRI {Γ : List Ty} (gen : ∀ {Γ' : List Ty}, Exp (.u32 :: .u32 :: .u32 :: Γ') (.tup [.f32, .f32])) :
    Exp (.u32 :: .u32 :: .u32 :: Γ) (.tup [.f32, .f32]) :=
  .note (.rem "\nSpecial values: constants [w - 1, w] where the rounded constant w lies above") <|
  .note (.rem "the value.") <|
  .ite (.ult (v# 1) (.word 0x7f800000#32))
    (.ite (.ult (v# 0) (.word 0x7f800000#32))
      (.ite (.ult (v# 1) (.word 1#32))
        (.ite (.ult (v# 2) (.word 0x80000000#32)) (endsWIR 0#32 0#32) (endsBelowIR wPIf))
        (.ite (.ult (v# 0) (.word 1#32)) (endsBelowIR wPI2f)
          (.let_ "ay" (v# 1) (.let_ "ax" (v# 1) (.let_ "ux" (v# 4) gen)))))
      (.ite (.ult (v# 2) (.word 0x80000000#32)) (endsWIR 0#32 0#32) (endsBelowIR wPIf)))
    (.ite (.ult (v# 0) (.word 0x7f800000#32)) (endsBelowIR wPI2f)
      (.ite (.ult (v# 2) (.word 0x80000000#32)) (endsBelowIR wPI4f) (endsBelowIR wPI34f)))

/-- `atan2f_in`, in the context `[x, y]` of `Mathri.IR.Fn2I` (the first argument is `y`). -/
def atan2fIRI (gen : ∀ {Γ' : List Ty}, Exp (.u32 :: .u32 :: .u32 :: Γ') (.tup [.f32, .f32])) :
    Exp [.f32, .f32] (.tup [.f32, .f32]) :=
  -- [uy, x, y], [ux, uy, x, y], [ay, ux, uy, x, y], [ax, ay, ux, uy, x, y]
  .note (.rem "atan2f_in: the interval [lo, hi] of binary32 around atan2(y, x). The ends of") <|
  .note (.rem "the magnitude are computed, then negated and swapped when y is negative.") <|
  .let_ "uy" (.bits (v# 1))
  (.let_ "ux" (.bits (v# 1))
  (.let_ "ay" (.and (v# 1) (.word 0x7fffffff#32))
  (.let_ "ax" (.and (v# 1) (.word 0x7fffffff#32))
  (.ite (.ult (v# 1) (.word 0x7f800001#32))
    (.ite (.ult (v# 0) (.word 0x7f800001#32))
      -- [e, ax, ay, ux, uy, x, y]
      (.let_ "e" (a2fMagIRI gen)
        (.note (.rem "y negative: [-hi, -lo].") <|
        .ite (.ult (v# 4) (.word 0x80000000#32)) (v# 0)
          -- [hi, lo, e, ax, ay, ux, uy, x, y]
          (.unpack (names := ["lo", "hi"]) (v# 0)
            (.tcons (.ofBits (.xor (.bits (v# 0)) (.word 0x80000000#32)))
              (.tcons (.ofBits (.xor (.bits (v# 1)) (.word 0x80000000#32))) .tnil)))))
      (endsWIR 0x7fc00000#32 0x7fc00000#32))
    (endsWIR 0x7fc00000#32 0x7fc00000#32)))))

/-! ## The programs compute the models -/

local notation "pool₀" => (fun w => ExecFloat.Binary.ofNatBits w : Nat → Binary32)

private theorem a2fTinyInIR_eval {Γ : List Ty} (xp : Bool) (q0 : Binary64) (ρ : Env Γ) :
    (a2fTinyInIR (Γ := Γ)).evalP pool₀ (.cons xp (.cons q0 ρ)) = a2fTinyIn q0 :=
  rfl

/-- The call of the accurate path from `[r, a, b, xpos, inv, …]`, for any body. -/
private theorem callIn_eval (name : String) (B : Exp [.u64, .u64, .u64, .u64] .u32)
    {Γ : List Ty} (r a b : Binary64) (xp iv : Bool) (ρ : Env Γ) :
    (Exp.call (Γ := TailCtx Γ) (ps := [.u64, .u64, .u64, .u64]) name .cold B
      (.tcons (.ite (v# 4) (.word 1#64) (.word 0#64)) (.tcons (.ite (v# 3) (.word 0#64) (.word 1#64))
        (.tcons (.bits64 (v# 2)) (.tcons (.bits64 (v# 1)) .tnil))))
      (params := ["inv", "xneg", "wb", "wa"])).evalP pool₀
        (.cons r (.cons a (.cons b (.cons xp (.cons iv ρ))))) =
      B.evalP pool₀ (accEnv a b xp iv) := by
  unfold accEnv
  cases xp <;> cases iv <;> rfl

private theorem tailInIR_eval {Γ : List Ty} (acc : Exp (TailCtx Γ) .u32) (r a b : Binary64) (xp iv : Bool)
    (ρ : Env Γ) :
    (tailInIR acc).evalP pool₀ (.cons r (.cons a (.cons b (.cons xp (.cons iv ρ))))) =
      if a2fGate r then F32.tailF r
      else
        let w := acc.evalP pool₀ (.cons r (.cons a (.cons b (.cons xp (.cons iv ρ)))))
        endsW w (w + 1#32) := by
  unfold tailInIR a2fGate
  simp only [Exp.evalP, Env.get, F32.tailIR_eval]
  rfl

private theorem a2fTailInIR_eval (D : ArcAccData) {Γ : List Ty} (r a b : Binary64) (xp iv : Bool)
    (ρ : Env Γ) :
    (a2fTailInIR D).evalP pool₀ (.cons r (.cons a (.cons b (.cons xp (.cons iv ρ))))) =
      a2fTailIn pool₀ D r a b xp iv := by
  unfold a2fTailInIR
  rw [tailInIR_eval, a2fAccCallT, a2fAccCallG, callIn_eval]
  rfl

private theorem a2fMagIRI_eval {Γ : List Ty}
    {gen : ∀ {Γ' : List Ty}, Exp (.u32 :: .u32 :: .u32 :: Γ') (.tup [.f32, .f32])}
    {genF : BitVec 32 → BitVec 32 → BitVec 32 → Ends32}
    (hgen : ∀ {Γ' : List Ty} (ux ax ay : BitVec 32) (ρ : Env Γ'),
      gen.evalP pool₀ (.cons ux (.cons ax (.cons ay ρ))) = genF ux ax ay)
    (ax ay ux : BitVec 32) (ρ : Env Γ) :
    (a2fMagIRI gen).evalP pool₀ (.cons ax (.cons ay (.cons ux ρ))) = a2fMagI genF ux ax ay := by
  simp only [a2fMagIRI, Exp.evalP, Env.get, hgen, decide_eq_true_eq]
  rfl

private theorem atan2fIRI_eval {gen : ∀ {Γ' : List Ty}, Exp (.u32 :: .u32 :: .u32 :: Γ') (.tup [.f32, .f32])}
    {genF : BitVec 32 → BitVec 32 → BitVec 32 → Ends32}
    (hgen : ∀ {Γ' : List Ty} (ux ax ay : BitVec 32) (ρ : Env Γ'),
      gen.evalP pool₀ (.cons ux (.cons ax (.cons ay ρ))) = genF ux ax ay)
    (y x : Binary32) :
    (atan2fIRI gen).evalP pool₀ (.cons x (.cons y .nil)) = atan2fGI genF y x := by
  simp only [atan2fIRI, Exp.evalP, Env.get, a2fMagIRI_eval hgen, decide_eq_true_eq]
  rfl

/-! ## The function -/

/-- `atan2f_in` with the core `W` and the accurate path `D`, as an interval function of two
arguments (`y` first). -/
def atan2fInFn (W : AtWords) (D : ArcAccData) (name : String) : Fn2I :=
  ⟨name, atan2fIRI (a2fGenIRA W a2fTinyInIR (a2fTailInIR D))⟩

theorem atan2fInFn_run (W : AtWords) (D : ArcAccData) (name : String) (y x : Binary32) :
    (atan2fInFn W D name).run y x =
      let e := atan2fGI (a2fGenA W a2fTinyIn (a2fTailIn pool₀ D)) y x
      (e.1, e.2.1) := by
  unfold Fn2I.run atan2fInFn Exp.eval
  rw [atan2fIRI_eval (genF := a2fGenA W a2fTinyIn (a2fTailIn pool₀ D))
    (fun ux ax ay ρ => a2fGenIRA_eval pool₀ W (tinyF := a2fTinyIn)
      (fun xp q0 ρ => a2fTinyInIR_eval xp q0 ρ) (fun r a b xp iv ρ => a2fTailInIR_eval D r a b xp iv ρ)
      ux ax ay ρ)]

end Mathri.Atan2
