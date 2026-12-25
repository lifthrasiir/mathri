/-
The program around the rows of the binary64 `erfc` with FMA (docs/erfc.md), for `erfc_cr`, `erfc_p0`
and `erfc_in`: the range `2^-60 ≤ |x|` (from `2^-30` on for `erfc_p0`), `-95.5/16 < x < 32.5/16`, the
reduction and the kernel.
-/
module

public import Mathri.Erfc.F64.Row.Fn
public import Mathri.Erf.F64.Row.Head

@[expose] public section

namespace Mathri.Erfc

open Mathri.IR Mathri.F64 Mathri.Atan Mathri.Erf FloatLib.Floats

/-- `erfc` on the range of the rows from the word `lo` on, `P` the length for `x > 0`: `body` on the kernel's value, in the context
`[l, s, zs, z, r', r, S, a, m, ax, ux, x]`; elsewhere `out`, in `[m, ax, ux, x]`. -/
def erfcHeadIR {t : Ty} (f : Bool) (lo P : ℕ) (T : List (BitVec 64))
    (body : Exp [.f64, .f64, .f64, .f64, .u32, .u32, .f64, .f64, .u64, .u64, .u64, .f64] t)
    (out : Exp [.u64, .u64, .u64, .f64] t) : Exp [.f64] t :=
  .note (.rem "ux = bits of x, ax = bits of |x|, m = all ones for x < 0. The rows of the table hold \
          up to 32.5/16 for x > 0 and to 95.5/16 for x < 0.") <|
  .let_ "ux" (.bits64 (v# 0)) <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .let_ "m" (.isub (.word 0#64) (.shr (v# 1) 63)) <|
  -- [m, ax, ux, x]
  .ite (.expect (.ult (.isub (v# 1) (.word (BitVec.ofNat 64 lo)))
      (.iadd (.word (BitVec.ofNat 64 P)) (.and (v# 0) (.word (BitVec.ofNat 64 rcD))))) true)
    (.let_ "a" (.ofBits64 (v# 1)) <|
     .note (.rem
        "S = a + 1.5*2^48 holds 16*a, rounded, in its low bits: the cell j; z = a - j/16, \
          exact. erfc(x) is 1 - erf(a) or 1 + erf(a): zs is z with the sign that x has not, \
          and the row has both h0, h1 (at r, rp).") <|
     .let_ "S" (.add64 (v# 0) (.f64 rwM)) <|
     .let_ "r" (.shl (.trunc (.bits64 (v# 0))) 4) <|
     .let_ "rp" (.iadd (v# 0) (.and (.trunc (v# 3)) (.word 3#32))) <|
     -- [r', r, S, a, m, ax, ux, x]
     .let_ "z" (.sub64 (v# 3) (.sub64 (v# 2) (.f64 rwM))) <|
     .let_ "zs" (.mul64 (.ofBits64 (.xor (.and (v# 7) (.word 0x8000000000000000#64))
       (.word 0xbff0000000000000#64))) (v# 0)) <|
     .unpack (names := ["s", "l"]) (rowKerIR f T) body)
    out

/-- What `erfcHeadIR` gives its `body`. -/
def erfcHeadEnv (f : Bool) (T : List (BitVec 64)) (x : Binary64) :
    Env [.f64, .f64, .f64, .f64, .u32, .u32, .f64, .f64, .u64, .u64, .u64, .f64] :=
  .cons (erfcRowK f T x (f64w (absW x).toNat)).2 <| .cons (erfcRowK f T x (f64w (absW x).toNat)).1 <|
  .cons (rcSg x * rwZ (f64w (absW x).toNat)) <| .cons (rwZ (f64w (absW x).toNat)) <|
  .cons (rcR x (rwJ (f64w (absW x).toNat) <<< 4)) <| .cons (rwJ (f64w (absW x).toNat) <<< 4) <|
  .cons (rwS (f64w (absW x).toNat)) <| .cons (f64w (absW x).toNat) <|
  .cons (rcM x) <| .cons (absW x) <| .cons (bits64 x) <| .cons x .nil

theorem erfcHeadIR_eval {t : Ty} (f : Bool) (lo P : ℕ) (T : List (BitVec 64))
    {body : Exp [.f64, .f64, .f64, .f64, .u32, .u32, .f64, .f64, .u64, .u64, .u64, .f64] t}
    {out : Exp [.u64, .u64, .u64, .f64] t} {x : Binary64} {A B : t.denote}
    (hb : body.evalP rwPool (erfcHeadEnv f T x) = A)
    (ho : out.evalP rwPool (.cons (rcM x) (.cons (absW x) (.cons (bits64 x) (.cons x .nil)))) = B) :
    (erfcHeadIR f lo P T body out).evalP rwPool (.cons x .nil) =
      if (absW x - BitVec.ofNat 64 lo).toNat <
        (BitVec.ofNat 64 P + (rcM x &&& BitVec.ofNat 64 rcD)).toNat then A else B := by
  unfold erfcHeadIR
  rw [note_eval, let_eval, let_eval, let_eval]
  refine ite_eval (P := (absW x - BitVec.ofNat 64 lo).toNat <
    (BitVec.ofNat 64 P + (rcM x &&& BitVec.ofNat 64 rcD)).toNat) rfl ?_ ho
  rw [let_eval, note_eval, let_eval, let_eval, let_eval, let_eval, let_eval]
  exact (rowKer_unpack f T body (rwZ (f64w (absW x).toNat)) (rcSg x * rwZ (f64w (absW x).toNat))
    (rwJ (f64w (absW x).toNat) <<< 4) (rcR x (rwJ (f64w (absW x).toNat) <<< 4)) _).trans hb

end Mathri.Erfc
