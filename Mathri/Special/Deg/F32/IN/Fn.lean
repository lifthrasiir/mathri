/-
The binary32 interval versions of `sind`, `cosd` and `tand`, around the kernel of their correctly
rounded versions (`Mathri.Special.Deg.F32.Fn`), with both ends:

    ux = bits(x); aw = the word of |x|, wrapped below 2^39 modulo 360 (`dgW`)
    x not finite                 [NaN, NaN]
    cosd, |x| < 2^-7             [1⁻, 1] (`[1, 1]` at `±0`, `Mathri.Cos.cosTinyF`)
    sind, tand, 0 < |x| < 29·2^-149
                                 f(|x|) < 2^-150 rounds to 0: [+0, 2^-149], or its negation
    f(x) rational (`dgExactF`)   [r, r], r the result of the correctly rounded program without its
                                 exceptions: the zeros and poles, ±1, and ±1/2
    otherwise                    the ends from the kernel value `v` on `aw`, negated for a negative
                                 `x` when the function is odd (`F32.absTailF`), with the
                                 exceptions keyed by `aw`

The exact numerator `y = 32r - 45K` of the reduction tells the rational points: `y = 0` on a table
entry `0 mod 64` (`32` for `tand`), or `y = ±15`, a third of a table step, on the entries next to 30
and 150 degrees modulo 180 (`sind`), 60 and 120 (`cosd`). The strict axioms leave these points
out. Every exception is below `2^27`, where `aw` is the word of `|x|`.
-/
module

public import Mathri.Special.Deg.F32.Fn
public import Mathri.Pi.F32.IN.Fn

@[expose] public section

namespace Mathri.Special.Deg

open Mathri.IR Mathri.Pi Mathri.Sin Mathri.Tan Mathri.Cos Mathri.F64 FloatLib.Floats
open Mathri.F32 (Ends32 endsW endsWIR m63 absTailF absTailIR absTailIR_eval)
open FloatLib.Floats.Formats.BinaryInterchange

/-! ## The Lean model -/

/-- The table entries modulo 128 where `f = ±1/2`: with `y = 15`, and with `y = -15`. No entry for
`tand`. -/
def dgHalf : PiFn → BitVec 32 × BitVec 32
  | .sin => (21#32, 107#32)
  | .cos => (85#32, 43#32)
  | .tan => (128#32, 128#32)

/-- `15.0` and `-15.0`. -/
def w15 : BitVec 64 := 0x402e000000000000#64
def wm15 : BitVec 64 := 0xc02e000000000000#64

/-- Whether `f(a)` is rational, from the word `yw` of the numerator and the index `i`. -/
def dgExactW (fn : PiFn) (yw : BitVec 64) (i : BitVec 32) : Bool :=
  if yw = w15 then i &&& 127#32 == (dgHalf fn).1
  else if yw = wm15 then i &&& 127#32 == (dgHalf fn).2
  else ((yw &&& m63) ||| (i &&& pfExMask fn).setWidth 64) == 0#64

/-- Whether `f(a)` is rational. -/
def dgExactF (fn : PiFn) (a : Binary32) : Bool :=
  dgExactW fn (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (dgY (dgR a)).1)) (pfIdx (dgRed a).2)

/-- The kernel value `v`, negated for a negative `x` (the word `ux`) when `fn` is odd. -/
def dgSV (fn : PiFn) (ux : BitVec 32) (v : Binary64) : Binary64 :=
  match fn with
  | .cos => v
  | _ => if ux.toNat < (0x80000000#32).toNat then v else -v

/-- The path off `cosd`'s tiny path, on the wrapped `|x|`. -/
def dgInMainF (W : CRWords) (fn : PiFn) (ex : List (BitVec 32 × BitVec 32)) (ux aw : BitVec 32) (a : Binary32) : Ends32 :=
  if dgExactF fn a then
    (pfSign fn ux (dgPos W fn [] aw a), pfSign fn ux (dgPos W fn [] aw a), ())
  else absTailF fn.odd ex ux aw (dgSV fn ux (pfVal W fn (dgRed a).1 (pfIdx (dgRed a).2)))

/-- The ends around zero: `[+0, 2^-149]`, or its negation for a negative `x`. -/
def dgTinyF (ux : BitVec 32) : Ends32 :=
  if ux.toNat < (0x80000000#32).toNat then endsW 0#32 1#32 else endsW 0x80000001#32 0x80000000#32

/-- The path on finite inputs. -/
def dgInFinF (W : CRWords) (fn : PiFn) (ex : List (BitVec 32 × BitVec 32)) (ux aw : BitVec 32) (a : Binary32) : Ends32 :=
  match fn with
  | .cos => if (ux &&& 0x7fffffff#32).toNat < (0x3c000000#32).toNat then cosTinyF ux
      else dgInMainF W .cos ex ux aw a
  | fn => if ((ux &&& 0x7fffffff#32) - 1#32).toNat < (28#32).toNat then dgTinyF ux
      else dgInMainF W fn ex ux aw a

/-- The whole interval function. -/
def dgInF (W : CRWords) (fn : PiFn) (ex : List (BitVec 32 × BitVec 32)) (x : Binary32) : Ends32 :=
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat <
      (0x7f800000#32).toNat then
    dgInFinF W fn ex (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
      (dgW (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32))
      (ExecFloat.Binary.ofNatBits
        (dgW (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32)).toNat)
  else endsW 0x7fc00000#32 0x7fc00000#32

/-! ## The program -/

/-- The zeros and poles, and `±1`: `y = 0` on an entry of `pfExMask`. -/
def dgZeroWIR {Γ : List Ty} (fn : PiFn) : Exp (.u32 :: .u64 :: Γ) .bool :=
  .eq (.or (.and (v# 1) (.word m63)) (.zext (.and (v# 0) (.word (pfExMask fn))))) (.word 0#64)

/-- The same and the half points, for `sind` and `cosd`. -/
def dgHalfWIR {Γ : List Ty} (fn : PiFn) : Exp (.u32 :: .u64 :: Γ) .bool :=
  .ite (.eq (v# 1) (.word w15)) (.eq (.and (v# 0) (.word 127#32)) (.word (dgHalf fn).1))
    (.ite (.eq (v# 1) (.word wm15)) (.eq (.and (v# 0) (.word 127#32)) (.word (dgHalf fn).2))
      (dgZeroWIR fn))

/-- `dgExactW` on the word at variable 1 and the index at variable 0; `tand` has no half point. -/
def dgExactWIR {Γ : List Ty} (fn : PiFn) : Exp (.u32 :: .u64 :: Γ) .bool :=
  match fn with
  | .tan => dgZeroWIR .tan
  | fn => dgHalfWIR fn

/-- No index modulo 128 is `tand`'s mark. -/
private theorem and127_ne (i : BitVec 32) : (i &&& 127#32 == 128#32) = false := by
  rw [beq_eq_false_iff_ne]
  intro h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_and, show (127#32).toNat = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    show (128#32).toNat = 128 from rfl] at this
  omega

private theorem or_ne (yw m : BitVec 64) (h : yw &&& m63 ≠ 0#64) :
    ((yw &&& m63) ||| m == 0#64) = false := by
  rw [beq_eq_false_iff_ne]
  exact fun e => h (BitVec.or_eq_zero_iff.1 e).1

private theorem dgExactWIR_eval {Γ : List Ty} (pool : Nat → Binary32) (fn : PiFn) (yw : BitVec 64)
    (i : BitVec 32) (ρ : Env Γ) :
    (dgExactWIR fn).evalP pool (.cons i (.cons yw ρ)) = dgExactW fn yw i := by
  cases fn
  case tan =>
    have e : (dgExactWIR .tan).evalP pool (.cons i (.cons yw ρ)) =
        (((yw &&& m63) ||| (i &&& pfExMask .tan).setWidth 64) == 0#64) := by
      simp only [dgExactWIR, dgZeroWIR, Exp.evalP, Env.get]
      rfl
    rw [e]
    unfold dgExactW
    split
    · rename_i h; subst h
      exact (or_ne _ _ (by decide)).trans (and127_ne i).symm
    · split
      · rename_i h; subst h
        exact (or_ne _ _ (by decide)).trans (and127_ne i).symm
      · rfl
  all_goals
    simp only [dgExactWIR, dgHalfWIR, dgZeroWIR, Exp.evalP, Env.get, decide_eq_true_eq]
    unfold dgExactW
    rfl

/-- `dgExactF`, in the context `[aw, ux, x]`. -/
def dgExactIR (fn : PiFn) : Exp [.u32, .u32, .f32] .bool :=
  .let_ "" (.ofBits (v# 0))
  (dgYIR (.let_ "" (.bits64 (v# 0)) (.let_ "" (.trunc (.bits64 (v# 2))) (dgExactWIR fn))))

private theorem dgExactIR_eval (fn : PiFn) (aw ux : BitVec 32) (x : Binary32) :
    (dgExactIR fn).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons aw (.cons ux (.cons x .nil))) =
      dgExactF fn (ExecFloat.Binary.ofNatBits aw.toNat) := by
  simp only [dgExactIR, Exp.evalP, Env.get, dgYIR_eval, dgExactWIR_eval]; rfl

/-- `dgSV` of the kernel value, in the context `[aw, ux, x]`. -/
def dgSVIR (W : CRWords) (fn : PiFn) : Exp [.u32, .u32, .f32] .f64 :=
  .let_ "" (dgValIR W fn)
    (match fn with
     | .cos => v# 0
     | _ => .ite (.ult (v# 2) (.word 0x80000000#32)) (v# 0) (.neg64 (v# 0)))

private theorem dgSVIR_eval (W : CRWords) (fn : PiFn) (aw ux : BitVec 32) (x : Binary32) :
    (dgSVIR W fn).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons aw (.cons ux (.cons x .nil))) =
      dgSV fn ux (pfVal W fn (dgRed (ExecFloat.Binary.ofNatBits aw.toNat)).1
        (pfIdx (dgRed (ExecFloat.Binary.ofNatBits aw.toNat)).2)) := by
  cases fn <;>
  · simp only [dgSVIR, Exp.evalP, Env.get, dgValIR_eval, decide_eq_true_eq]
    rfl

/-- `dgInMainF`, in the context `[aw, ux, x]`. -/
def dgInMainIR (W : CRWords) (fn : PiFn) (ex : List (BitVec 32 × BitVec 32)) (H : ExHash) : Exp [.u32, .u32, .f32] (.tup [.f32, .f32]) :=
  .ite (dgExactIR fn)
    (.let_ "" (pfSignIR fn (.rnd (dgValIR W fn))) (.tcons (v# 0) (.tcons (v# 0) .tnil)))
    (.let_ "" (dgSVIR W fn) (absTailIR fn.odd H ex))

private theorem dgSignMain_eval (W : CRWords) (fn : PiFn) (aw ux : BitVec 32) (x : Binary32) :
    (pfSignIR fn (.rnd (dgValIR W fn))).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons aw (.cons ux (.cons x .nil))) =
      pfSign fn ux (dgPos W fn [] aw (ExecFloat.Binary.ofNatBits aw.toNat)) := by
  cases fn <;>
  · simp only [pfSignIR, Exp.evalP, Env.get, dgValIR_eval]
    rfl

private theorem dgInMainIR_eval (W : CRWords) (fn : PiFn) (ex : List (BitVec 32 × BitVec 32))
    (H : ExHash) (aw ux : BitVec 32) (x : Binary32) :
    (dgInMainIR W fn ex H).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons aw (.cons ux (.cons x .nil))) =
      dgInMainF W fn ex ux aw (ExecFloat.Binary.ofNatBits aw.toNat) := by
  simp only [dgInMainIR, Exp.evalP, Env.get, dgExactIR_eval, dgSignMain_eval, dgSVIR_eval,
    absTailIR_eval]
  rfl

/-- `dgInFinF`, in the context `[aw, ux, x]`. -/
def dgInFinIR (W : CRWords) (fn : PiFn) (ex : List (BitVec 32 × BitVec 32)) (H : ExHash) : Exp [.u32, .u32, .f32] (.tup [.f32, .f32]) :=
  match fn with
  | .cos => .ite (.ult (.and (v# 1) (.word 0x7fffffff#32)) (.word 0x3c000000#32))
      (.ite (.ult (.and (v# 1) (.word 0x7fffffff#32)) (.word 1#32))
        (endsWIR 0x3f800000#32 0x3f800000#32) (endsWIR 0x3f7fffff#32 0x3f800000#32))
      (dgInMainIR W .cos ex H)
  | fn => .ite (.ult (.isub (.and (v# 1) (.word 0x7fffffff#32)) (.word 1#32)) (.word 28#32))
      (.ite (.ult (v# 1) (.word 0x80000000#32)) (endsWIR 0#32 1#32)
        (endsWIR 0x80000001#32 0x80000000#32))
      (dgInMainIR W fn ex H)

private theorem dgInFinIR_eval (W : CRWords) (fn : PiFn) (ex : List (BitVec 32 × BitVec 32))
    (H : ExHash) (aw ux : BitVec 32) (x : Binary32) :
    (dgInFinIR W fn ex H).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons aw (.cons ux (.cons x .nil))) =
      dgInFinF W fn ex ux aw (ExecFloat.Binary.ofNatBits aw.toNat) := by
  cases fn <;>
  · simp only [dgInFinIR, dgInFinF, Exp.evalP, Env.get, dgInMainIR_eval, decide_eq_true_eq,
      cosTinyF, dgTinyF, endsWIR, endsW]

/-- The whole program. -/
def dgInIR (W : CRWords) (fn : PiFn) (ex : List (BitVec 32 × BitVec 32)) (H : ExHash) : Exp [.f32] (.tup [.f32, .f32]) :=
  .let_ "" (.bits (v# 0))
  (.let_ "" (.let_ "" (.and (v# 0) (.word 0x7fffffff#32)) dgWIR)
    (.ite (.ult (.and (v# 1) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
      (dgInFinIR W fn ex H)
      (endsWIR 0x7fc00000#32 0x7fc00000#32)))

/-- The interval function an instance names. -/
def dgInFn (W : CRWords) (fn : PiFn) (ex : List (BitVec 32 × BitVec 32)) (name : String)
    (H : ExHash := .empty) : Fn1I := ⟨name, dgInIR W fn ex H⟩

theorem dgInFn_run (W : CRWords) (fn : PiFn) (ex : List (BitVec 32 × BitVec 32)) (name : String)
    (H : ExHash) (x : Binary32) :
    (dgInFn W fn ex name H).run x = ((dgInF W fn ex x).1, (dgInF W fn ex x).2.1) := by
  have e : (dgInIR W fn ex H).eval (.cons x .nil) = dgInF W fn ex x := by
    unfold Exp.eval dgInIR
    simp only [Exp.evalP, Env.get, dgWIR_eval, dgInFinIR_eval, decide_eq_true_eq]
    unfold dgInF endsW
    rfl
  rw [Fn1I.run, show (dgInFn W fn ex name H).body = dgInIR W fn ex H from rfl, e]

end Mathri.Special.Deg
