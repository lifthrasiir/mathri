/-
`sechf`, `cschf` and `cothf` as MathriIR programs and their Lean models: the reciprocal of a proved
binary64 `cosh`, `sinh` or `tanh` (`g`, the body of the program of `cosh_p0`, `sinh_p0` or
`tanh_p0`), rounded once to binary32.

    ux = bits(x), ax = ux & 0x7fffffff, a = |x|
    the kernel y (`kerF`), a binary64 in the cell of f(x) on the 25-bit grid (docs/sech.md):
      ax < lo                  tiny
      ax < hi                  1 / g((double)x)
      otherwise                big
               lo      hi      tiny                          big
      sech     2^-13   105     1 - 2^-40                     2^-200
      csch     2^-26   105     (1/(double)x)·(1 - 2^-51)     ±2^-200
      coth     2^-26   9       (1/(double)x)·(1 + 2^-51)     ±(1 + 2^-40)

The correctly rounded programs return `rnd(y)`, or `rnd(z)` for the binary64 `z` listed for the word
`ux` (`Mathri.CellPoly.cpExcIR`). `csch` and `coth` return `±∞` for `a ≤ 2^-128`. The interval
versions return the ends of the same binary64 (`Mathri.F32.cpTail2IR`), but where `|f(x)|` is past
the largest binary32 (`a ≤ 2^-128`) or below the smallest (`ax ≥ wMin`).
-/
module

public import Mathri.F32.EndsSel
public import Mathri.IR.Mode64
public import Mathri.IR.ModeIn

@[expose] public section

namespace Mathri.Special.Sech

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats
open Mathri.F32 (Ends32 cpTail2FM cpTail2IR cpTail2IR_evalM)

/-- `2^-128`, the largest `|x|` where `|csch x|` and `|coth x|` overflow, and the next word. -/
def wPole : BitVec 32 := 0x00200001#32

/-- The first word where `sech` and `|csch|` are below `2^-149`. -/
def wMin : BitVec 32 := 0x42cff1b5#32

/-! ## The kernel -/

/-- The parts of a kernel: the ends of the range of `1/g`, and the binary64 below and above it. -/
structure Ker where
  lo : BitVec 32
  hi : BitVec 32
  tiny : Exp [.u32, .f32] .f64
  big : Exp [.u32, .f32] .f64

/-- `±c` with the sign of `x`, in the context `[ux, x]`. -/
def sgnIR (c c' : Nat) : Exp [.u32, .f32] .f64 :=
  .opq64 (.ite (.ult (v# 0) (.word 0x80000000#32)) (.f64 c) (.f64 c'))

/-- `(1/(double)x)·c`, in the context `[ux, x]`. -/
def recIR (c : Nat) : Exp [.u32, .f32] .f64 :=
  .mul64 (.div64 (.f64 wOne64) (.ext (v# 1))) (.f64 c)

def sechK : Ker := ⟨0x39000000#32, 0x42d20000#32, .opq64 (.f64 0x3fefffffffffe000),
  .opq64 (.f64 0x3370000000000000)⟩
def cschK : Ker := ⟨0x32800000#32, 0x42d20000#32, recIR 0x3feffffffffffffc,
  sgnIR 0x3370000000000000 0xb370000000000000⟩
def cothK : Ker := ⟨0x32800000#32, 0x41100000#32, recIR 0x3ff0000000000002,
  sgnIR 0x3ff0000000001000 0xbff0000000001000⟩

/-- The kernel around the body `g` of a binary64 program, printed as the C function `nm`. -/
def kerIR (K : Ker) (nm : String) (g : Exp [.f64] .f64) : Exp [.u32, .f32] .f64 :=
  .ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word K.lo)) K.tiny
    (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word K.hi))
      (.div64 (.f64 wOne64) (.call (ps := [.f64]) nm .dontCare g (.tcons (.ext (v# 1)) .tnil)))
      K.big)

/-- The model of the kernel around the function `g`. -/
def kerF (K : Ker) (g : Binary64 → Binary64) (ux : BitVec 32) (x : Binary32) : Binary64 :=
  if (ux &&& 0x7fffffff#32).toNat < K.lo.toNat then K.tiny.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil))
  else if (ux &&& 0x7fffffff#32).toNat < K.hi.toNat then f64w wOne64 / g (extF x)
  else K.big.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil))

theorem kerIR_eval (K : Ker) (nm : String) (g : Fn1D) (ux : BitVec 32) (x : Binary32) :
    (kerIR K nm g.body).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons ux (.cons x .nil)) = kerF K g.run ux x := by
  rw [show g.run = g.runM .nearest from (funext g.runM_nearest).symm]
  simp only [kerIR, kerF, Exp.evalM, Env.get, decide_eq_true_eq]
  rfl

/-! ## The programs -/

/-- The MathriIR of `mathri_sechf_cr`. -/
def sechCRIR (X : List (Nat × Nat)) (H : ExHash) (k : Exp [.u32, .f32] .f64) : Exp [.f32] .f32 :=
  .let_ "" (.bits (v# 0))
  (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32)) (cpExcIR H X (.rnd k))
    (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32)) (.ofBits (.word 0#32))
      (.ofBits (.word 0x7fc00000#32))))

/-- The MathriIR of `mathri_cschf_cr` and `mathri_cothf_cr`, with the limit `e` at `+∞`. -/
def poleCRIR (e : BitVec 32) (X : List (Nat × Nat)) (H : ExHash) (k : Exp [.u32, .f32] .f64) :
    Exp [.f32] .f32 :=
  .let_ "" (.bits (v# 0))
  (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
    (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word wPole))
      (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0#32))
        (.flag .divByZero (v# 1)
          (.ofBits (.or (.and (v# 0) (.word 0x80000000#32)) (.word 0x7f800000#32))))
        (.flag .overflow (.f32 0x7f000000)
          (.ofBits (.or (.and (v# 0) (.word 0x80000000#32)) (.word 0x7f800000#32)))))
      (cpExcIR H X (.rnd k)))
    (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
      (.ofBits (.or (.and (v# 0) (.word 0x80000000#32)) (.word e)))
      (.ofBits (.word 0x7fc00000#32))))

/-- `[a, b]` by its words. -/
def endsIR {Γ : List Ty} (a b : Exp Γ .u32) : Exp Γ (.tup [.f32, .f32]) :=
  .tcons (.ofBits a) (.tcons (.ofBits b) .tnil)

/-- The MathriIR of `mathri_sechf_in`. -/
def sechInIR (X : List (Nat × Nat)) (H : ExHash) (k : Exp [.u32, .f32] .f64) :
    Exp [.f32] (.tup [.f32, .f32]) :=
  .let_ "" (.bits (v# 0))
  (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word wMin))
    (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0#32))
      (endsIR (.word 0x3f800000#32) (.word 0x3f800000#32)) (cpTail2IR H X k))
    (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
      (endsIR (.word 0#32) (.word 1#32))
      (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
        (endsIR (.word 0#32) (.word 0#32))
        (endsIR (.word 0x7fc00000#32) (.word 0x7fc00000#32)))))

/-- The MathriIR of `mathri_cschf_in` and `mathri_cothf_in`: `|f(x)|` is below `2^-149` from the
word `w` on (`+∞`: nowhere). -/
def poleInIR (w e : BitVec 32) (X : List (Nat × Nat)) (H : ExHash) (k : Exp [.u32, .f32] .f64) :
    Exp [.f32] (.tup [.f32, .f32]) :=
  .let_ "" (.bits (v# 0))
  (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word wPole))
    (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0#32))
      (.flag .divByZero (v# 1)
        (endsIR (.or (.and (v# 0) (.word 0x80000000#32)) (.word 0x7f800000#32))
          (.or (.and (v# 0) (.word 0x80000000#32)) (.word 0x7f800000#32))))
      (.ite (.ult (v# 0) (.word 0x80000000#32))
        (endsIR (.word 0x7f7fffff#32) (.word 0x7f800000#32))
        (endsIR (.word 0xff800000#32) (.word 0xff7fffff#32))))
    (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word w)) (cpTail2IR H X k)
      (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
        (.ite (.ult (v# 0) (.word 0x80000000#32)) (endsIR (.word 0#32) (.word 1#32))
          (endsIR (.word 0x80000001#32) (.word 0x80000000#32)))
        (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
          (endsIR (.or (.and (v# 0) (.word 0x80000000#32)) (.word e))
            (.or (.and (v# 0) (.word 0x80000000#32)) (.word e)))
          (endsIR (.word 0x7fc00000#32) (.word 0x7fc00000#32))))))

/-! ## The models -/

/-- The binary64 whose rounding or ends a program returns: the one listed for `ux`, else the
kernel's. -/
def zOf (X : List (Nat × Nat)) (ux : BitVec 32) (y : Binary64) : Binary64 :=
  match cpLook X ux with
  | some z => f64w z
  | none => y

theorem cpExc_zOf (X : List (Nat × Nat)) (ux : BitVec 32) (y : Binary64) :
    cpExc .nearest X ux (rndM .nearest y) = rndM .nearest (zOf X ux y) := by
  rw [cpExc_look]; unfold zOf; cases cpLook X ux <;> rfl

theorem cpTail2_zOf (X : List (Nat × Nat)) (ux : BitVec 32) (y : Binary64) :
    cpTail2FM .nearest X ux y = F32.tail2FM .nearest (zOf X ux y) := by
  unfold cpTail2FM zOf; cases cpLook X ux <;> rfl

/-- The binary32 of a word. -/
def fw (w : BitVec 32) : Binary32 := ExecFloat.Binary.ofNatBits w.toNat

/-- The model of `sechCRIR` around the kernel `k`. -/
def sechCRF (X : List (Nat × Nat)) (k : BitVec 32 → Binary32 → Binary64) (x : Binary32) :
    Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then rndM .nearest (zOf X ux (k ux x))
  else if ux &&& 0x7fffffff#32 = 0x7f800000#32 then fw 0#32 else fw 0x7fc00000#32

/-- The model of `poleCRIR`. -/
def poleCRF (e : BitVec 32) (X : List (Nat × Nat)) (k : BitVec 32 → Binary32 → Binary64)
    (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    if (ux &&& 0x7fffffff#32).toNat < wPole.toNat then
      fw (ux &&& 0x80000000#32 ||| 0x7f800000#32)
    else rndM .nearest (zOf X ux (k ux x))
  else if ux &&& 0x7fffffff#32 = 0x7f800000#32 then fw (ux &&& 0x80000000#32 ||| e)
  else fw 0x7fc00000#32

/-- The model of `sechInIR`. -/
def sechInF (X : List (Nat × Nat)) (k : BitVec 32 → Binary32 → Binary64) (x : Binary32) :
    Ends32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux &&& 0x7fffffff#32).toNat < wMin.toNat then
    if ux &&& 0x7fffffff#32 = 0#32 then (fw 0x3f800000#32, fw 0x3f800000#32, ())
    else F32.tail2FM .nearest (zOf X ux (k ux x))
  else if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then (fw 0#32, fw 1#32, ())
  else if ux &&& 0x7fffffff#32 = 0x7f800000#32 then (fw 0#32, fw 0#32, ())
  else (fw 0x7fc00000#32, fw 0x7fc00000#32, ())

/-- The model of `poleInIR`. -/
def poleInF (w e : BitVec 32) (X : List (Nat × Nat)) (k : BitVec 32 → Binary32 → Binary64)
    (x : Binary32) : Ends32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux &&& 0x7fffffff#32).toNat < wPole.toNat then
    if ux &&& 0x7fffffff#32 = 0#32 then
      (fw (ux &&& 0x80000000#32 ||| 0x7f800000#32), fw (ux &&& 0x80000000#32 ||| 0x7f800000#32), ())
    else if ux.toNat < (0x80000000#32).toNat then (fw 0x7f7fffff#32, fw 0x7f800000#32, ())
    else (fw 0xff800000#32, fw 0xff7fffff#32, ())
  else if (ux &&& 0x7fffffff#32).toNat < w.toNat then F32.tail2FM .nearest (zOf X ux (k ux x))
  else if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    if ux.toNat < (0x80000000#32).toNat then (fw 0#32, fw 1#32, ())
    else (fw 0x80000001#32, fw 0x80000000#32, ())
  else if ux &&& 0x7fffffff#32 = 0x7f800000#32 then
    (fw (ux &&& 0x80000000#32 ||| e), fw (ux &&& 0x80000000#32 ||| e), ())
  else (fw 0x7fc00000#32, fw 0x7fc00000#32, ())

section
variable {X : List (Nat × Nat)} {H : ExHash} (hok : cpHashOK H X = true) {K : Ker} {nm : String}
  {g : Fn1D} (name : String) (x : Binary32)
include hok

theorem sechCR_run : (Fn1.mk name (sechCRIR X H (kerIR K nm g.body))).run x =
    sechCRF X (kerF K g.run) x := by
  rw [← Fn1.runM_nearest]
  unfold Fn1.runM sechCRIR sechCRF
  dsimp only
  rw [← cpExc_zOf]
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, cpExcIR_evalM _ hok, kerIR_eval]
  rfl

theorem poleCR_run (e : BitVec 32) :
    (Fn1.mk name (poleCRIR e X H (kerIR K nm g.body))).run x = poleCRF e X (kerF K g.run) x := by
  rw [← Fn1.runM_nearest]
  unfold Fn1.runM poleCRIR poleCRF
  dsimp only
  rw [← cpExc_zOf]
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, cpExcIR_evalM _ hok, kerIR_eval, ite_self]
  rfl

theorem sechIn_run : (Fn1I.mk name (sechInIR X H (kerIR K nm g.body))).run x =
    ((sechInF X (kerF K g.run) x).1, (sechInF X (kerF K g.run) x).2.1) := by
  rw [← Fn1I.runM_nearest]
  unfold Fn1I.runM sechInIR sechInF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, cpTail2IR_evalM _ hok, kerIR_eval, endsIR,
    cpTail2_zOf]
  rfl

theorem poleIn_run (w e : BitVec 32) :
    (Fn1I.mk name (poleInIR w e X H (kerIR K nm g.body))).run x =
      ((poleInF w e X (kerF K g.run) x).1, (poleInF w e X (kerF K g.run) x).2.1) := by
  rw [← Fn1I.runM_nearest]
  unfold Fn1I.runM poleInIR poleInF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, cpTail2IR_evalM _ hok, kerIR_eval, endsIR,
    cpTail2_zOf]
  rfl

end

end Mathri.Special.Sech
