/-
The program around the rows of the binary64 `erf` with FMA (docs/erf.md), for `erf_cr`, `erf_p0` and
`erf_in`: the range `2^-30 ≤ |x| < 95.5/16`, the reduction and the kernel (`Mathri.Erf.erfHeadIR`), and the
sign of `x` put on a result.
-/
module

public import Mathri.Erf.F64.Row.Fn
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Erf

open Mathri.IR Mathri.F64 Mathri.Atan FloatLib.Floats

section
variable {Γ : List Ty}

/-- `y` with the sign of the word `ux`: a choice of the sign, which no target makes by way of the
general registers. -/
def rowSgnIR (y : Var Γ .f64) (ux : Exp Γ .u64) : Exp Γ .f64 :=
  .ite (.ult ux (.word 0x8000000000000000#64)) (.var y) (.neg64 (.var y))

/-- `erf` on the range of the rows: `body` on the kernel's value, in the context
`[l, s, z, z, r, r, S, a, ax, ux, x]`; elsewhere `out`, in `[ax, ux, x]`. -/
def erfHeadIR {t : Ty} (f : Bool) (T : List (BitVec 64))
    (body : Exp [.f64, .f64, .f64, .f64, .u32, .u32, .f64, .f64, .u64, .u64, .f64] t)
    (out : Exp [.u64, .u64, .f64] t) : Exp [.f64] t :=
  .note (.rem "ux = bits of x, ax = bits of |x|. 2^-30 <= |x| < 95.5/16: the rows of the table.") <|
  .let_ "ux" (.bits64 (v# 0)) <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  -- [ax, ux, x]
  .ite (.expect (.ult (.isub (v# 0) (.word (BitVec.ofNat 64 erLo))) (.word (BitVec.ofNat 64 erN))) true)
    (.let_ "a" (.ofBits64 (v# 0)) <|
     .note (.rem
        "S = a + 1.5*2^48 holds 16*a, rounded, in its low bits: the cell j; z = a - j/16, exact.") <|
     .let_ "S" (.add64 (v# 0) (.f64 rwM)) <|
     .let_ "r" (.shl (.trunc (.bits64 (v# 0))) 4) <|
     .let_ "rp" (v# 0) <|
     -- [r', r, S, a, ax, ux, x]
     .let_ "z" (.sub64 (v# 3) (.sub64 (v# 2) (.f64 rwM))) <|
     .let_ "zs" (v# 0) <|
     .unpack (names := ["s", "l"]) (rowKerIR f T) body)
    out

end

/-- The kernel's value, bound for the rest of a program. -/
theorem rowKer_unpack {nms : List String} {Γ : List Ty} {t : Ty} (f : Bool) (T : List (BitVec 64))
    (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .u32 :: .u32 :: Γ) t) (z zs : Binary64)
    (r r' : BitVec 32) (ρ : Env Γ) :
    (Exp.unpack (rowKerIR f T) body nms).evalP rwPool (.cons zs (.cons z (.cons r' (.cons r ρ)))) =
      body.evalP rwPool (.cons (rowKerF f (rowW T r r') z zs).2 (.cons (rowKerF f (rowW T r r') z zs).1
        (.cons zs (.cons z (.cons r' (.cons r ρ)))))) := by
  change body.evalP rwPool (Env.pushT ((rowKerIR f T).evalP rwPool _) _) = _
  rw [rowKerIR_eval]
  rfl

/-- What `erfHeadIR` gives its `body`. -/
def erfHeadEnv (f : Bool) (T : List (BitVec 64)) (x : Binary64) :
    Env [.f64, .f64, .f64, .f64, .u32, .u32, .f64, .f64, .u64, .u64, .f64] :=
  .cons (erfRowK f T (f64w (absW x).toNat)).2 <| .cons (erfRowK f T (f64w (absW x).toNat)).1 <|
  .cons (rwZ (f64w (absW x).toNat)) <| .cons (rwZ (f64w (absW x).toNat)) <|
  .cons (rwJ (f64w (absW x).toNat) <<< 4) <| .cons (rwJ (f64w (absW x).toNat) <<< 4) <|
  .cons (rwS (f64w (absW x).toNat)) <| .cons (f64w (absW x).toNat) <|
  .cons (absW x) <| .cons (bits64 x) <| .cons x .nil

theorem erfHeadIR_eval {t : Ty} (f : Bool) (T : List (BitVec 64))
    {body : Exp [.f64, .f64, .f64, .f64, .u32, .u32, .f64, .f64, .u64, .u64, .f64] t}
    {out : Exp [.u64, .u64, .f64] t} {x : Binary64} {A B : t.denote}
    (hb : body.evalP rwPool (erfHeadEnv f T x) = A)
    (ho : out.evalP rwPool (.cons (absW x) (.cons (bits64 x) (.cons x .nil))) = B) :
    (erfHeadIR f T body out).evalP rwPool (.cons x .nil) =
      if (absW x - BitVec.ofNat 64 erLo).toNat < erN then A else B := by
  unfold erfHeadIR
  rw [note_eval, let_eval, let_eval]
  refine ite_eval (P := (absW x - BitVec.ofNat 64 erLo).toNat < erN) rfl ?_ ho
  rw [let_eval, note_eval, let_eval, let_eval, let_eval, let_eval, let_eval]
  exact (rowKer_unpack f T body (rwZ (f64w (absW x).toNat)) (rwZ (f64w (absW x).toNat))
    (rwJ (f64w (absW x).toNat) <<< 4) (rwJ (f64w (absW x).toNat) <<< 4) _).trans hb

/-- The sign put on `y` is `a64Sgn`'s. -/
theorem rowSgnIR_eval {Γ : List Ty} (y : Var Γ .f64) {ux : Exp Γ .u64} {ρ : Env Γ} {x : Binary64}
    (hu : ux.evalP rwPool ρ = bits64 x) :
    (rowSgnIR y ux).evalP rwPool ρ = a64Sgn (ρ.get y) x := by
  rw [sp64_sgn]
  refine ite_eval ?_ rfl rfl
  show decide ((ux.evalP rwPool ρ).toNat < _) = _
  rw [hu, sp64_bits]; rfl

end Mathri.Erf
