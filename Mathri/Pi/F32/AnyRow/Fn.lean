/-
`sinpif`, `cospif` and `tanpif` on the row kernels, in the caller's rounding mode, whichever it is:

    |x| in [lo, 2^16) (cospi, tanpi: 2^15):
      r  = x - near(x)                 near(x) the nearest multiple of 2^-6 (tanpi: 2^-7), exact
      i  = the row, near(x)·2^6 mod 128 (cospi: + 32)
      r ≠ 0:  RM32(k(i, r))            k the kernel (`Mathri.Pi.F32.AnyRow.Kernel`)
    |x| < lo:    RM32(x·π);  cospi: RM32(1 - 2^-31)
    x = 0, |x| ≥ 2^24:  the zero with the sign of x;  cospi: 1

`near` rounds to nearest whatever the mode (`Mathri.F32.nearF`): elsewhere the rounding of `x + C` is in the
mode, and `|r|` could be twice as large. In round-to-nearest the sum does (`Rd.rn`), and saves a few cycles of
latency. `r = 0` and the few other inputs run a cold program `g`. The tiny and the large inputs share one arm,
and a select: on inputs of every magnitude a branch between them would be taken at random. `sinpi` and `tanpi`
select the factor of `π`, `x` or the zero with its sign: the product of a large `x` would raise an overflow.

`_p0` rounds the kernel's value to 24 bits to nearest (`Mathri.F32.near24`) before the conversion, which is then
exact: a directed rounding of an approximation can miss the function's two neighbours.
-/
module

public import Mathri.IR.Cold
public import Mathri.F32.Nearest
public import Mathri.F32.Near24
public import Mathri.Pi.F32.AnyRow.Kernel
public import Mathri.Pi.F32.CR.CellPoly.Fn

@[expose] public section

namespace Mathri.Pi.AnyRow

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.F32 (nearF nearI nearfP neariP near24 near24P)

/-- A kernel: its term, with the row at variable 0 and `r` at variable 1, and its value in a mode. -/
structure Ker where
  ir : Exp [.u32, .f64, .f32, .f32, .u32, .f32] .f64
  val : Mode → BitVec 32 → Binary64 → Binary64
  ok : ∀ m (i : BitVec 32) (r : Binary64) (ρ : Env [.f32, .f32, .u32, .f32]),
    ir.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons i (.cons r ρ)) = val m i r

def kSin : Ker := ⟨Mathri.Sin.Row.ksinIR, ksinM, fun _ _ _ _ => rfl⟩
def kTan : Ker := ⟨Mathri.Tan.Row.ktanIR, ktanM, fun _ _ _ _ => rfl⟩
/-- The kernels of `_p0`, rounded to 24 bits. -/
def kSin0 : Ker :=
  ⟨.note (.rem "The cubic, rounded to 24 bits to nearest on its word: the conversion is then exact.")
    (.prim near24P (.tcons k3IR .tnil)), fun m i r => near24 (k3M m i r), fun _ _ _ _ => rfl⟩
def kTan0 : Ker :=
  ⟨.note (.rem "The quotient, rounded to 24 bits to nearest on its word: the conversion is then exact.")
    (.prim near24P (.tcons k0TIR .tnil)), fun m i r => near24 (k0TM m i r), fun _ _ _ _ => rfl⟩

/-- The magnitude word. -/
abbrev axW (x : Binary32) : BitVec 32 := wordF x &&& 0x7fffffff#32

/-! ## The reductions -/

/-- A reduction: the terms of `kf`, on `[ax, x]`, and of the row's first entry, on `[r, rf, kf, ax, x]`, and
their values in a mode; the remainder is `x - kf` (`C = 0`) or `x - (kf - C)`. -/
structure Rd where
  kf : Exp [.u32, .f32] .f32
  rf : Exp [.f32, .u32, .f32] .f32
  ix : Exp [.f64, .f32, .f32, .u32, .f32] .u32
  r : Mode → Binary32 → Binary32
  i : Mode → Binary32 → BitVec 32
  kv : Mode → Binary32 → Binary32
  okk : ∀ m ax x, kf.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ax (.cons x .nil)) = kv m x
  okr : ∀ m ax x, rf.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons (kv m x) (.cons ax (.cons x .nil))) = r m x
  oki : ∀ m ax x d, ix.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
    (.cons d (.cons (r m x) (.cons (kv m x) (.cons ax (.cons x .nil))))) = i m x

/-- The remainder, and the row's first entry: to multiples of `2^-s`, in rows of `2^sh` entries, `off` rows on. -/
def anyR (s : ℕ) (m : Mode) (x : Binary32) : Binary32 := ExecFloat.Binary.sub x (nearF s x) m
def anyI (s sh : ℕ) (x : Binary32) : BitVec 32 := (nearI s x &&& 127#32) <<< sh
def anyIO (s sh : ℕ) (off : BitVec 32) (x : Binary32) : BitVec 32 := ((nearI s x + off) &&& 127#32) <<< sh

def anyKf (s : ℕ) : Exp [.u32, .f32] .f32 :=
  .note (.rem "x = kf + rf exactly, kf the multiple of one over the rows of a unit that is nearest to") <|
  .note (.rem "x in any rounding mode.") <| .prim (nearfP s) (.tcons (v# 1) .tnil)

/-- To nearest in every mode. -/
def Rd.any (s sh : ℕ) : Rd where
  kf := anyKf s
  rf := .sub (v# 2) (v# 0)
  ix := .shl (.and (.prim (neariP s) (.tcons (v# 4) .tnil)) (.word 127#32)) sh
  r := anyR s
  i := fun _ x => anyI s sh x
  kv := fun _ x => nearF s x
  okk := fun _ _ _ => by simp only [anyKf, Exp.evalM, Env.get]; rfl
  okr := fun _ _ _ => by simp only [Exp.evalM, Env.get, anyR]
  oki := fun _ _ _ _ => by simp only [Exp.evalM, Env.get, anyI]; rfl

/-- The same, `off` rows on. -/
def Rd.anyO (s sh : ℕ) (off : BitVec 32) : Rd where
  kf := anyKf s
  rf := .sub (v# 2) (v# 0)
  ix := .shl (.and (.iadd (.prim (neariP s) (.tcons (v# 4) .tnil)) (.word off)) (.word 127#32)) sh
  r := anyR s
  i := fun _ x => anyIO s sh off x
  kv := fun _ x => nearF s x
  okk := fun _ _ _ => by simp only [anyKf, Exp.evalM, Env.get]; rfl
  okr := fun _ _ _ => by simp only [Exp.evalM, Env.get, anyR]
  oki := fun _ _ _ _ => by simp only [Exp.evalM, Env.get, anyIO]; rfl

/-- In round-to-nearest: `kf = x + C`, `C` with its last bit `2^-s`. -/
def Rd.rn (C sh : ℕ) : Rd where
  kf := .note (.rem "Reduction: x = K/N + rf, exactly, with N rows to a unit; K is in the low bits of kf,") <|
    .note (.rem "and the row is K mod 128.") <| .add (v# 1) (.f32 C)
  rf := .sub (v# 2) (.sub (v# 0) (.f32 C))
  ix := .shl (.and (.bits (v# 2)) (.word 127#32)) sh
  r := fun m x => ExecFloat.Binary.sub x (ExecFloat.Binary.sub
    (ExecFloat.Binary.add x (ExecFloat.Binary.ofNatBits C) m) (ExecFloat.Binary.ofNatBits C) m) m
  i := fun m x => (wordF (ExecFloat.Binary.add x (ExecFloat.Binary.ofNatBits C) m) &&& 127#32) <<< sh
  kv := fun m x => ExecFloat.Binary.add x (ExecFloat.Binary.ofNatBits C) m
  okk := fun _ _ _ => rfl
  okr := fun _ _ _ => rfl
  oki := fun _ _ _ _ => rfl

/-! ## The function -/

/-- Inputs that the cold program takes from the fast path: where the product of the magnitude word with `mul` is
below `lim`. -/
structure Exc where
  mul : BitVec 32
  lim : BitVec 32

def inExc : Option Exc → BitVec 32 → Bool
  | none, _ => false
  | some h, w => decide ((w * h.mul).toNat < h.lim.toNat)

/-- The fast path. -/
def arF (d : Rd) (k : Ker) (m : Mode) (x : Binary32) : Binary32 :=
  rndM m (k.val m (d.i m x) (extM m (d.r m x)))

/-- The tiny inputs, before the rounding. -/
def arTinyV (fn : PiFn) (m : Mode) (x : Binary32) : Binary64 :=
  match fn with
  | .cos => f64w wPCCos1
  | _ => mul64M m (extM m x) (f64w wPCPi)

/-- Their end. -/
def arLo : PiFn → BitVec 32
  | .cos => 0x38800000#32
  | _ => 0x31000000#32

/-- At 0 and from `2^24` up. -/
def arBig (fn : PiFn) (x : Binary32) : Binary32 :=
  match fn with
  | .cos => ExecFloat.Binary.ofNatBits 0x3f800000
  | _ => ExecFloat.Binary.ofNatBits (wordF x &&& 0x80000000#32).toNat

/-- Outside the range that ends at `hi`: `g` for the infinities, NaN and the inputs between the ranges, and for `_p0`
(`p0`) the subnormal ones, whose results `near24` does not serve. -/
def arOut (fn : PiFn) (m : Mode) (p0 : Bool) (hi : BitVec 32) (g : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if (axW x).toNat < (0x7f800000#32).toNat then
    if (axW x - hi).toNat < (0x4b800000#32 - hi).toNat then g x
    else if p0 && decide ((axW x - 1#32).toNat < (0x7fffff#32).toNat) then g x
    else if (axW x - 1#32).toNat < (arLo fn - 1#32).toNat then
      rndM m (if p0 then near24 (arTinyV fn m x) else arTinyV fn m x)
    else arBig fn x
  else g x

/-- The whole function; `exc`, the inputs that `g` takes from the fast path. -/
def arG (fn : PiFn) (d : Rd) (k : Ker) (p0 : Bool) (exc : Option Exc) (hi : BitVec 32) (m : Mode) (g : Binary32 → Binary32)
    (x : Binary32) : Binary32 :=
  if (axW x - arLo fn).toNat < (hi - arLo fn).toNat then
    if (ExecFloat.Binary.ofNatBits 0 : Binary32) < ExecFloat.Binary.abs (d.r m x) then
      if inExc exc (axW x) = true then g x else arF d k m x
    else g x
  else arOut fn m p0 hi g x

/-! ## The program -/

/-- The tiny and the large inputs, on `[ax, x]`. -/
def arLastIR (fn : PiFn) (p0 : Bool) : Exp [.u32, .f32] .f32 :=
  let rnd {Γ : List Ty} (e : Exp Γ .f64) : Exp Γ .f32 := .rnd (if p0 then .prim near24P (.tcons e .tnil) else e)
  match fn with
  | .cos =>
    .note (.rem "A tiny x: just below 1, and 1 at 0. |x| >= 2^24, an even integer: 1.") <|
    .ite (.ult (.isub (v# 0) (.word 1#32)) (.word (arLo fn - 1#32))) (rnd (.f64 wPCCos1)) (.f32 0x3f800000)
  | _ =>
    .note (.rem "A tiny x: x*pi. 0, and |x| >= 2^24, an even integer: the zero with the sign of x, by the") <|
    .note (.rem "same product, which cannot overflow.") <|
    .let_ "zero" (.ofBits (.and (.bits (v# 1)) (.word 0x80000000#32)))
    (.let_ "y" (.ite (.ult (.isub (v# 1) (.word 1#32)) (.word (arLo fn - 1#32))) (v# 2) (v# 0))
      (rnd (.mul64 (.ext (v# 0)) (.f64 wPCPi))))

/-- `arOut`, on `[ax, x]`. -/
def arOutIR (fn : PiFn) (p0 : Bool) (hi : BitVec 32) (g : Fn1) (cold : String) : Exp [.u32, .f32] .f32 :=
  .ite (.expect (.ult (v# 0) (.word 0x7f800000#32)) true)
    (.ite (.expect (.ult (.isub (v# 0) (.word hi)) (.word (0x4b800000#32 - hi))) false)
      (g.cold cold (v# 1))
      (if p0 then
        .ite (.expect (.ult (.isub (v# 0) (.word 1#32)) (.word 0x7fffff#32)) false) (g.cold cold (v# 1))
          (arLastIR fn p0)
      else arLastIR fn p0))
    (g.cold cold (v# 1))

/-- `s` at the magnitude words of `exc`, else `e`. -/
def arExcIR {Γ : List Ty} (ax : Exp Γ .u32) (s e : Exp Γ .f32) : Option Exc → Exp Γ .f32
  | none => e
  | some h =>
    .note (.rem "The few inputs whose value can round to the wrong side, found by a product (with some others).") <|
    .ite (.expect (.ult (.imul ax (.word h.mul)) (.word h.lim)) false) s e

/-- The program. -/
def arIR (fn : PiFn) (d : Rd) (k : Ker) (p0 : Bool) (exc : Option Exc) (hi : BitVec 32) (g : Fn1) (cold : String) : Exp [.f32] .f32 :=
  .let_ "ax" (.and (.bits (v# 0)) (.word 0x7fffffff#32))
  (.ite (.expect (.ult (.isub (v# 0) (.word (arLo fn))) (.word (hi - arLo fn))) true)
    (.let_ "kf" d.kf
    (.let_ "rf" d.rf
      (.ite (.expect (.lt (.f32 0) (.abs (v# 0))) true)
        (arExcIR (v# 2) (g.cold cold (v# 3)) (.let_ "r" (.ext (v# 0)) (.let_ "i" d.ix (.rnd k.ir))) exc)
        (g.cold cold (v# 3)))))
    (arOutIR fn p0 hi g cold))

variable (m : Mode) (g : Fn1) (cold : String)

/-- The zero times `π`, rounded, is the zero. -/
private theorem arZero (p0 : Bool) (x : Binary32) :
    rndM m (if p0 then near24 (arTinyV .sin m (arBig .sin x)) else arTinyV .sin m (arBig .sin x)) = arBig .sin x := by
  have h : wordF x &&& 0x80000000#32 = 0#32 ∨ wordF x &&& 0x80000000#32 = 0x80000000#32 := by
    have e := F32.sign_mask32 (wordF x).toNat (wordF x).isLt
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at e
    rw [e]
    split_ifs <;> simp
  unfold arBig
  rcases h with h | h <;> rw [h] <;> cases m <;> cases p0 <;> decide +kernel

theorem arLastIR_evalM (fn : PiFn) (p0 : Bool) (x : Binary32) :
    (arLastIR fn p0).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons (axW x) (.cons x .nil)) =
      if (axW x - 1#32).toNat < (arLo fn - 1#32).toNat then
        rndM m (if p0 then near24 (arTinyV fn m x) else arTinyV fn m x)
      else arBig fn x := by
  have z := arZero m p0 x
  cases fn <;> cases p0 <;>
    simp only [arLastIR, Exp.evalM, Env.get, decide_eq_true_eq, ite_true, Bool.false_eq_true, ite_false] at z ⊢ <;>
    split_ifs <;> first | rfl | exact z

private theorem arOutIR_evalM (fn : PiFn) (p0 : Bool) (hi : BitVec 32) (x : Binary32) :
    (arOutIR fn p0 hi g cold).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons (axW x) (.cons x .nil)) =
      arOut fn m p0 hi (g.runM m) x := by
  have e := arLastIR_evalM m fn p0 x
  cases p0 <;>
    simp only [arOutIR, Exp.evalM, Env.get, decide_eq_true_eq, arOut, e, Bool.false_eq_true, ite_false,
      Bool.false_and, ite_true, Bool.true_and] <;>
    rfl

private theorem arExcIR_evalM {Γ : List Ty} (m : Mode) (ax : Exp Γ .u32) (s e : Exp Γ .f32) (ev : Nat → Binary32)
    (ρ : Env Γ) : ∀ o, (arExcIR ax s e o).evalM m ev ρ =
      if inExc o (ax.evalM m ev ρ) = true then s.evalM m ev ρ else e.evalM m ev ρ
  | none => by simp [arExcIR, inExc]
  | some h => rfl

theorem arIR_evalM (fn : PiFn) (d : Rd) (k : Ker) (p0 : Bool) (exc : Option Exc) (hi : BitVec 32) (x : Binary32) :
    (arIR fn d k p0 exc hi g cold).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      arG fn d k p0 exc hi m (g.runM m) x := by
  have ho := arOutIR_evalM m g cold fn p0 hi x
  change (if _ then _ else Exp.evalM m _ (arOutIR fn p0 hi g cold) (.cons (axW x) (.cons x .nil))) = _
  rw [ho]
  simp only [Exp.evalM, arExcIR_evalM, Env.get, Env.pushT, Fn1.cold, k.ok, d.okk, d.okr, d.oki, decide_eq_true_eq, arG]
  rfl

end Mathri.Pi.AnyRow
