/-
The operations that the generated C performs through a function of `c/prelude.h` of its own (`Prim`):
choices as selects, signs moved in the register a float is in, and the low bits of a word. Each `sem`
is what the C function computes, in the words of `Exp`; `Mathri.Emit.Lower` puts them in place of the
expressions with that meaning. To add one: its definition here (or beside the program that uses
it), the C function in `c/prelude.h`, and for the SPMD versions its `mv_…` in the vector layer.
-/
module

public import Mathri.IR

@[expose] public section

namespace Mathri.IR

open FloatLib.Floats

/-- The word of a binary32, as `Exp.bits` gives it. -/
abbrev wordF (x : Binary32) : BitVec 32 := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
/-- The word of a binary64, as `Exp.bits64` gives it. -/
abbrev wordD (x : Binary64) : BitVec 64 := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
/-- The binary32 of a word. -/
abbrev floatW (w : BitVec 32) : Binary32 := ExecFloat.Binary.ofNatBits w.toNat
/-- The binary64 of a word. -/
abbrev doubleW (w : BitVec 64) : Binary64 := ExecFloat.Binary.ofNatBits w.toNat

/-! ## Types with selects -/

/-- The scalar types of the selects of `c/prelude.h`. -/
inductive ST where
  | f | d | w32 | w64
  deriving DecidableEq, Repr

@[reducible] def ST.ty : ST → Ty
  | .f => .f32 | .d => .f64 | .w32 => .u32 | .w64 => .u64

/-- The letters of the type in the names. -/
def ST.sfx : ST → String
  | .f => "f" | .d => "d" | .w32 => "32" | .w64 => "64"

/-- The type `t`, if it has selects. -/
def ST.of? : (t : Ty) → Option { s : ST // s.ty = t }
  | .f32 => some ⟨.f, rfl⟩
  | .f64 => some ⟨.d, rfl⟩
  | .bv 32 => some ⟨.w32, rfl⟩
  | .bv 64 => some ⟨.w64, rfl⟩
  | _ => none

/-- The comparisons that a select takes the operands of. -/
inductive CmpK where
  | ltf | ltd | lt32 | lt64 | eq32 | eq64
  deriving DecidableEq, Repr

@[reducible] def CmpK.ty : CmpK → Ty
  | .ltf => .f32 | .ltd => .f64 | .lt32 | .eq32 => .u32 | .lt64 | .eq64 => .u64

def CmpK.sfx : CmpK → String
  | .ltf => "ltf" | .ltd => "ltd" | .lt32 => "lt32" | .lt64 => "lt64" | .eq32 => "eq32" | .eq64 => "eq64"

def CmpK.sem : (k : CmpK) → k.ty.denote → k.ty.denote → Bool
  | .ltf, x, y => decide ((x : Binary32) < y)
  | .ltd, x, y => decide ((x : Binary64) < y)
  | .lt32, x, y => decide ((x : BitVec 32).toNat < (y : BitVec 32).toNat)
  | .lt64, x, y => decide ((x : BitVec 64).toNat < (y : BitVec 64).toNat)
  | .eq32, x, y => decide ((x : BitVec 32) = y)
  | .eq64, x, y => decide ((x : BitVec 64) = y)

/-- Whether it compares floats, which raises a flag on a NaN and takes longer than one on words. -/
def CmpK.isFloat : CmpK → Bool
  | .ltf | .ltd => true
  | _ => false

/-- The width of a word. -/
inductive WK where
  | w32 | w64
  deriving DecidableEq, Repr

@[reducible] def WK.bits : WK → Nat
  | .w32 => 32 | .w64 => 64

/-- Whether the sign bit of a word is clear. -/
def posW (k : WK) (x : BitVec k.bits) : Bool := decide (x.toNat < 2 ^ (k.bits - 1))

/-- Whether a word is even. -/
def evenW (k : WK) (x : BitVec k.bits) : Bool := decide (x &&& 1#_ = 0#_)

/-- The IEEE negation at a float type; elsewhere the value itself (not used). -/
def ST.neg : (s : ST) → s.ty.denote → s.ty.denote
  | .f, x => -(x : Binary32)
  | .d, x => -(x : Binary64)
  | .w32, x => x
  | .w64, x => x

/-! ## Selects: every arm is computed, and no branch is taken -/

namespace Prim

/-- `mathri_selT(c, a, b)`: `c ? a : b`. -/
def sel (s : ST) : Prim [.bool, s.ty, s.ty] s.ty where
  name := "sel" ++ s.sfx
  cheap := true
  sem := fun (c, a, b, _) => if c then a else b

/-- `mathri_selT_OPK(x, y, a, b)`: `x OP y ? a : b`. -/
def selCmp (s : ST) (k : CmpK) : Prim [k.ty, k.ty, s.ty, s.ty] s.ty where
  name := s!"sel{s.sfx}_{k.sfx}"
  cheap := !k.isFloat
  sem := fun (x, y, a, b, _) => if k.sem x y then a else b

/-- `mathri_selT_posK(x, a, b)`: `a` if the sign bit of the word `x` is clear, else `b`. -/
def selPos (s : ST) (k : WK) : Prim [.bv k.bits, s.ty, s.ty] s.ty where
  name := s!"sel{s.sfx}_pos{k.bits}"
  cheap := true
  sem := fun (x, a, b, _) => if posW k x then a else b

/-- `mathri_selT_evenK(x, a, b)`: `a` if the word `x` is even, else `b`. -/
def selEven (s : ST) (k : WK) : Prim [.bv k.bits, s.ty, s.ty] s.ty where
  name := s!"sel{s.sfx}_even{k.bits}"
  cheap := true
  sem := fun (x, a, b, _) => if evenW k x then a else b

/-- `mathri_xsgnT_K(v, x)`: `v`, negated if the sign bit of the word `x` is set. -/
def xsgn (s : ST) (k : WK) : Prim [s.ty, .bv k.bits] s.ty where
  name := s!"xsgn{s.sfx}_{k.bits}"
  cheap := true
  sem := fun (v, x, _) => if posW k x then v else s.neg v

/-- `mathri_negT_OPK(x, y, v)`: `x OP y ? -v : v`. -/
def negIf (s : ST) (k : CmpK) : Prim [k.ty, k.ty, s.ty] s.ty where
  name := s!"neg{s.sfx}_{k.sfx}"
  cheap := !k.isFloat
  sem := fun (x, y, v, _) => if k.sem x y then s.neg v else v

/-- `mathri_maxf(x, y)`: `x < y ? y : x`. -/
def maxf : Prim [.f32, .f32] .f32 where
  name := "maxf"
  sem := fun (x, y, _) => if (x : Binary32) < y then y else x
/-- `mathri_minf(x, y)`: `x < y ? x : y`. -/
def minf : Prim [.f32, .f32] .f32 where
  name := "minf"
  sem := fun (x, y, _) => if (x : Binary32) < y then x else y
/-- `mathri_maxd(x, y)`: `x < y ? y : x`. -/
def maxd : Prim [.f64, .f64] .f64 where
  name := "maxd"
  sem := fun (x, y, _) => if (x : Binary64) < y then y else x
/-- `mathri_mind(x, y)`: `x < y ? x : y`. -/
def mind : Prim [.f64, .f64] .f64 where
  name := "mind"
  sem := fun (x, y, _) => if (x : Binary64) < y then x else y

/-- `mathri_bitK(c)`: `c ? 1 : 0`. -/
def bit (k : WK) : Prim [.bool] (.bv k.bits) where
  name := s!"bit{k.bits}"
  cheap := true
  sem := fun (c, _) => if c then 1#_ else 0#_
/-- `mathri_nbitK(c)`: `c ? 0 : 1`. -/
def nbit (k : WK) : Prim [.bool] (.bv k.bits) where
  name := s!"nbit{k.bits}"
  cheap := true
  sem := fun (c, _) => if c then 0#_ else 1#_
/-- `mathri_not(c)`: `!c`. -/
def not : Prim [.bool] .bool where
  name := "not"
  cheap := true
  sem := fun (c, _) => !c
/-- `mathri_mask32(c)`: `c ? 0xffffffff : 0`. -/
def mask : Prim [.bool] .u32 where
  name := "mask32"
  cheap := true
  sem := fun (c, _) => if c then 0xffffffff#32 else 0#32
/-- `mathri_nmask32(c)`: `c ? 0 : 0xffffffff`. -/
def nmask : Prim [.bool] .u32 where
  name := "nmask32"
  cheap := true
  sem := fun (c, _) => if c then 0#32 else 0xffffffff#32

/-! ## Signs, in the register the value is in -/

/-- `mathri_flipsignf(v, x)`: `v`, its sign bit xor that of the word `x`. -/
def flipsignf : Prim [.f32, .u32] .f32 where
  name := "flipsignf"
  cheap := true
  sem := fun (v, x, _) => floatW (wordF v ^^^ (x &&& 0x80000000#32))
/-- `mathri_xorf(v, x)`: the word of `v`, xor `x`, as a float. -/
def xorf : Prim [.f32, .u32] .f32 where
  name := "xorf"
  cheap := true
  sem := fun (v, x, _) => floatW (wordF v ^^^ x)
/-- `mathri_flipsignd(v, x)`. -/
def flipsignd : Prim [.f64, .u64] .f64 where
  name := "flipsignd"
  cheap := true
  sem := fun (v, x, _) => doubleW (wordD v ^^^ (x &&& 0x8000000000000000#64))
/-- `mathri_ndouble(w)`: the double of the word `w` with its sign flipped. -/
def ndouble : Prim [.u64] .f64 where
  name := "ndouble"
  cheap := true
  sem := fun (w, _) => doubleW (w ^^^ 0x8000000000000000#64)
/-- `mathri_adouble(w)`: the double of the word `w` with its sign cleared. -/
def adouble : Prim [.u64] .f64 where
  name := "adouble"
  cheap := true
  sem := fun (w, _) => doubleW (w &&& 0x7fffffffffffffff#64)
/-- `mathri_fabs(v)`: `v` with its sign cleared. -/
def fabs : Prim [.f64] .f64 where
  name := "fabs"
  cheap := true
  sem := fun (v, _) => doubleW (wordD v &&& 0x7fffffffffffffff#64)
/-- `mathri_abits64(v)`: the word of `v` with its sign cleared. -/
def abits64 : Prim [.f64] .u64 where
  name := "abits64"
  cheap := true
  sem := fun (v, _) => wordD v &&& 0x7fffffffffffffff#64

/-- `mathri_low64(x, k)`: the low `k` bits of `x`, `0 < k < 64`. -/
def low64 (k : Nat) : Prim [.u64] .u64 where
  name := "low64"
  imms := [k]
  cheap := true
  sem := fun (x, _) => x &&& BitVec.ofNat 64 (2 ^ k - 1)

end Prim

end Mathri.IR
