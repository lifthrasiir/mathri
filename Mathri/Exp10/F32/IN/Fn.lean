/-
`mathri_exp10f_in` (docs/exp10f.md): the interval version on the kernel of `mathri_exp10f_cr`, as a
MathriIR program and its Lean model in the mode `m`:

    ux = bits(x)
    (ux & 0x7fffffff) - 0x32000000 < 0x101a209b (unsigned)  → body       (2^-27 ≤ |x| < 0x1.344136p5)
    |x| < 2^-27              → [1, 1] for ±0, [1, 1 + 2^-23] for x > 0, [1 - 2^-24, 1] for x < 0
    x not finite             → [+∞, +∞], [+0, +0] for -∞, [NaN, NaN]
    x ≥ 0x1.344136p5         → [largest finite, +∞]                       (above 128·log10 2)
    x < -0x1.66d3e6p5        → [+0, 2^-149]                               (below -149·log10 2)
    otherwise                → body

    body: ux listed in Ein ? the ends of its binary64 (`Mathri.F32.tailFM`)
                           : the ends of the kernel's binary64 (`Mathri.F32.tail2FM`)

The fast path's test is that of `mathri_exp10f_cr` (`Mathri.Exp10.e10FastT`). Every operation
rounds in the caller's mode `m`.
-/
module

public import Mathri.Exp10.F32.CR.FastFn
public import Mathri.Exp2.F32.IN.Fn
public import Mathri.F32.CellInX
public import Mathri.IR.ModeIn

@[expose] public section

namespace Mathri.Exp10

open Mathri.IR Mathri.F64 Mathri.Exp Mathri.Exp2 Mathri.CellPoly FloatLib.Floats
open Mathri.F32 (Ends32 endsW endsWIR cpTailXFM cpTailXIR)

/-- `-0x1.66d3e6p5 = -11758067·2^-18`, the least binary32 above `-149·log10 2`. -/
def wLoI10 : Nat := 0xc23369f3

/-- The model of `e10fInIR` in the mode `m`, with the kernel `K`. -/
def e10fInF (m : Mode) (K : Binary32 → Binary64) (Ein : List (Nat × Nat)) (x : Binary32) :
    Ends32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if e10FastT ux then cpTailXFM m Ein ux (K x)
  else if (ux &&& 0x7fffffff#32).toNat < (BitVec.ofNat 32 wCPNear10).toNat then e2TinyF ux
  else if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    if x < (ExecFloat.Binary.ofNatBits wHiT32 : Binary32) then
      if x < (ExecFloat.Binary.ofNatBits wLoI10 : Binary32) then endsW 0#32 1#32
      else cpTailXFM m Ein ux (K x)
    else endsW 0x7f7fffff#32 0x7f800000#32
  else
    if ux = 0x7f800000#32 then endsW 0x7f800000#32 0x7f800000#32
    else if ux = 0xff800000#32 then endsW 0#32 0#32
    else endsW 0x7fc00000#32 0x7fc00000#32

/-- The MathriIR, with the kernel `ker` in the context `[ux, x]`. -/
def e10fInIR (ker : Exp [.u32, .f32] .f64) (Ein : List (Nat × Nat)) (H : ExHash) :
    Exp [.f32] (.tup [.f32, .f32]) :=
  .note (.rem "Interval version: returns [lo, hi] around 10^x, rounded in the caller's mode.") <|
  .note (.rem "One unsigned test selects 2^-27 <= |x| below overflow: the exceptions or kernel.") <|
  .let_ "ux" (.bits (v# 0))
  (.ite (.ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 e10FastLoW)))
      (.word (BitVec.ofNat 32 e10FastSpanW)))
    (cpTailXIR H Ein ker)
    (.note (.rem "\n|x| < 2^-27: 1 and its neighbour, by the sign of x.") <|
      .ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 wCPNear10))) e2TinyIR
      (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
        (.note (.rem "\nLarge finite x: below the range [0, 2^-149], above it [MAX, inf].") <|
        .ite (.lt (v# 1) (.f32 wHiT32))
          (.ite (.lt (v# 1) (.f32 wLoI10)) (endsWIR 0#32 1#32) (cpTailXIR H Ein ker))
          (endsWIR 0x7f7fffff#32 0x7f800000#32))
        (.note (.rem "\nInfinities give themselves (+0 for -inf), NaN gives NaN.") <|
          .ite (.eq (v# 0) (.word 0x7f800000#32)) (endsWIR 0x7f800000#32 0x7f800000#32)
          (.ite (.eq (v# 0) (.word 0xff800000#32)) (endsWIR 0#32 0#32)
            (endsWIR 0x7fc00000#32 0x7fc00000#32))))))

/-- The program. -/
def e10fInFn (ker : Exp [.u32, .f32] .f64) (Ein : List (Nat × Nat)) (H : ExHash) (name : String) :
    Fn1I :=
  ⟨name, e10fInIR ker Ein H⟩

private theorem e2TinyIR_evalM' (m : Mode) (ux : BitVec 32) (x : Binary32) :
    e2TinyIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      e2TinyF ux := by
  simp only [e2TinyIR, e2TinyF, Exp.evalM, Env.get, decide_eq_true_eq]
  rfl

/-- **The program in the mode `m` is the model**, for a kernel whose IR runs as `K`. -/
theorem e10fInFn_runM (m : Mode) {ker : Exp [.u32, .f32] .f64} {K : Binary32 → Binary64}
    (hK : ∀ ux x, ker.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      K x)
    {Ein : List (Nat × Nat)} {H : ExHash} (hok : cpHashOK H Ein = true) (name : String)
    (x : Binary32) :
    (e10fInFn ker Ein H name).runM m x = ((e10fInF m K Ein x).1, (e10fInF m K Ein x).2.1) := by
  rw [Fn1I.runM]
  unfold e10fInFn e10fInIR e10fInF e10FastT
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, e2TinyIR_evalM',
    F32.cpTailXIR_evalM m hok, hK]
  split_ifs <;> rfl

end Mathri.Exp10
