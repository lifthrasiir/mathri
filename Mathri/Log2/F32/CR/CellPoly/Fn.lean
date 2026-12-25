/-
The binary32 logarithms with one polynomial, correctly rounded in every rounding mode
(`mathri_log2f_cr` and `mathri_logf_cr`, after RLIBM; docs/cellpoly.md), as MathriIR programs and
their Lean models in the mode `m`:

    ux = bits(x)
    0 < x < +∞, x ≠ 1   → rnd(y), or rnd(z) for a listed exception (`cpExc`, by a perfect hash)
    x = 1               → +0
    x = ±0              → -∞
    x = +∞              → +∞
    otherwise           → NaN (x < 0, -∞ and NaN)

with the kernel of the other binary32 `log2` programs (`Mathri.Log2.l2KerGM`: the reduction
`x = 2^k·z`, `w = z·R[j] - 1`, exact in every mode) and the tail of degree 6

    q  = w·(c1 + w·(c2 + … + w·c6))      Horner's scheme, coefficients from tools/cellpoly
    y2 = (k + Lh[j]) + (q + Ll[j])        log2f: y = y2
    y  = LN2·y2                           logf: LN2 = RN(log 2)

or, with `C.fma` (the programs with FMA), the tail `fma(w, h, Ll[j])` with Estrin's scheme
`h = fma(w², fma(w², fma(w, c6, c5), fma(w, c4, c3)), fma(w, c2, c1))`.

Every operation rounds in the caller's mode, the final conversion included. At `x = 1` the kernel's
zero would be `-0` in round-down, so the program returns `+0` there by a test of the word.
-/
module

public import Mathri.Log2.F32.AnyMode.Fn
public import Mathri.F32.CellPoly

@[expose] public section

namespace Mathri.Log2

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats

/-- The coefficient words of the tail's polynomial, and whether the tail runs with FMA. -/
structure CPWords where
  c1 : Nat
  c2 : Nat
  c3 : Nat
  c4 : Nat
  c5 : Nat
  c6 : Nat
  fma : Bool := false

/-- The word of `LN2 = RN(log 2)`. -/
def wLn2 : Nat := 0x3fe62e42fefa39ef

section
variable (m : Mode)

/-- The polynomial in the mode `m`: `w·(c1 + w·(c2 + … + w·c6))`. -/
def cpPolyM (C : CPWords) (w : Binary64) : Binary64 :=
  mul64M m w (add64M m (f64w C.c1) (mul64M m w (add64M m (f64w C.c2) (mul64M m w
    (add64M m (f64w C.c3) (mul64M m w (add64M m (f64w C.c4) (mul64M m w
      (add64M m (f64w C.c5) (mul64M m w (f64w C.c6)))))))))))

/-- `h ≈ c1 + w·(c2 + … + w·c6)` by Estrin's scheme with FMA in the mode `m`. -/
def cpEstrinM (C : CPWords) (w : Binary64) : Binary64 :=
  fma64M m (mul64M m w w)
    (fma64M m (mul64M m w w) (fma64M m w (f64w C.c6) (f64w C.c5)) (fma64M m w (f64w C.c4) (f64w C.c3)))
    (fma64M m w (f64w C.c2) (f64w C.c1))

/-- The tail in the mode `m`: `q + Ll`, or `fma(w, h, Ll)` with `C.fma`. -/
def cpTailM (C : CPWords) (w ll : Binary64) : Binary64 :=
  if C.fma then fma64M m w (cpEstrinM m C w) ll else add64M m (cpPolyM m C w) ll

/-- The kernel of `log2f` in the mode `m`. -/
abbrev lcpKerM (W : L2Words) (C : CPWords) : Binary32 → Binary64 := l2KerGM m W (cpTailM m C)

/-- The kernel of `logf` in the mode `m`: `LN2·y2`. -/
def lcpKerEM (W : L2Words) (C : CPWords) (x : Binary32) : Binary64 :=
  mul64M m (f64w wLn2) (lcpKerM m W C x)

/-- The shell around a binary64 kernel, with the exceptions `E`. -/
def lcpShell (E : List (Nat × Nat)) (ker : Binary32 → Binary64) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux - 1#32).toNat < (0x7f7fffff#32).toNat then
    if ux = 0x3f800000#32 then ExecFloat.Binary.ofNatBits 0
    else cpExc m E ux (rndM m (ker x))
  else if (ux &&& 0x7fffffff#32).toNat < (1#32).toNat then
    ExecFloat.Binary.ofNatBits (0xff800000#32).toNat
  else if ux = 0x7f800000#32 then ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

end

/-! ## The programs -/

/-- The polynomial, with `w` on top of the context. -/
def cpPolyIR (C : CPWords) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .mul64 (v# 0) (.add64 (.f64 C.c1) (.mul64 (v# 0) (.add64 (.f64 C.c2)
    (.mul64 (v# 0) (.add64 (.f64 C.c3) (.mul64 (v# 0) (.add64 (.f64 C.c4)
      (.mul64 (v# 0) (.add64 (.f64 C.c5) (.mul64 (v# 0) (.f64 C.c6)))))))))))

/-- `h` by Estrin's scheme with FMA, with `w` on top of the context. -/
def cpEstrinIR (C : CPWords) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .fma64 (.mul64 (v# 0) (v# 0))
    (.fma64 (.mul64 (v# 0) (v# 0)) (.fma64 (v# 0) (.f64 C.c6) (.f64 C.c5))
      (.fma64 (v# 0) (.f64 C.c4) (.f64 C.c3)))
    (.fma64 (v# 0) (.f64 C.c2) (.f64 C.c1))

/-- The tail `q + Ll`, or `fma(w, h, Ll)` with `C.fma`. -/
def cpTailIR (C : CPWords) (ll : Exp L2Ctx .f64) : Exp L2Ctx .f64 :=
  if C.fma then .fma64 (v# 0) (cpEstrinIR C) ll else .add64 (cpPolyIR C) ll

/-- The kernel of `log2f`, in the context `[ux, x]`. -/
abbrev lcpKerIR (W : L2Words) (C : CPWords) : Exp [.u32, .f32] .f64 := l2KerIRG W (cpTailIR C)

/-- The kernel of `logf`. -/
def lcpKerEIR (W : L2Words) (C : CPWords) : Exp [.u32, .f32] .f64 :=
  .mul64 (.f64 wLn2) (lcpKerIR W C)

/-- The program around a kernel. -/
def lcpShellIR (H : ExHash) (E : List (Nat × Nat)) (ker : Exp [.u32, .f32] .f64) :
    Exp [.f32] .f32 :=
  .note (.rem "Positive finite x: round the binary64 kernel")
    <| .note (.rem "value in the current mode, except for the listed")
    <| .note (.rem "hard cases; +0 at x = 1. Else -inf at x = +-0,")
    <| .note (.rem "+inf at +inf, NaN for x < 0 and NaN.")
  <| .let_ "ux" (.bits (v# 0))
  (.ite (.ult (.isub (v# 0) (.word 1#32)) (.word 0x7f7fffff#32))
    (.ite (.eq (v# 0) (.word 0x3f800000#32)) (.f32 0) (cpExcIR H E (.rnd ker)))
    (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 1#32))
      (.flag .divByZero (v# 1) (.ofBits (.word 0xff800000#32)))
      (.ite (.eq (v# 0) (.word 0x7f800000#32))
        (.ofBits (.word 0x7f800000#32))
        (.flag .invalid (v# 1) (.ofBits (.word 0x7fc00000#32))))))

/-- `mathri_log2f_cr`. -/
def lcpFn (W : L2Words) (C : CPWords) (E : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1 :=
  ⟨name, lcpShellIR H E (lcpKerIR W C)⟩

/-- `mathri_logf_cr`. -/
def lcpFnE (W : L2Words) (C : CPWords) (E : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1 :=
  ⟨name, lcpShellIR H E (lcpKerEIR W C)⟩

/-! ## The programs are the models -/

theorem lcpKerIR_evalM (m : Mode) (W : L2Words) (C : CPWords) (ux : BitVec 32)
    (x : Binary32) :
    (lcpKerIR W C).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      lcpKerM m W C x := by
  unfold lcpKerIR lcpKerM cpTailIR cpTailM
  cases C.fma <;>
  · simp only [l2KerIRG, l2TabIR, cpPolyIR, cpEstrinIR, Exp.evalM, Env.get, Bool.false_eq_true,
      ite_true, ite_false]
    rfl

private theorem lcpKerEIR_evalM (m : Mode) (W : L2Words) (C : CPWords) (ux : BitVec 32)
    (x : Binary32) :
    (lcpKerEIR W C).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      lcpKerEM m W C x := by
  simp only [lcpKerEIR, Exp.evalM, lcpKerIR_evalM]
  rfl

/-- The exceptions in MathriIR are the model's: through the perfect hash, or none. -/
private theorem cpExcIR_evalM' (m : Mode) {H : ExHash} {E : List (Nat × Nat)}
    (hok : E = [] ∨ cpHashOK H E = true) (k : Exp [.u32, .f32] .f32) (ux : BitVec 32)
    (x : Binary32) :
    (cpExcIR H E k).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      cpExc m E ux (k.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil))) := by
  rcases hok with rfl | hok
  · rfl
  · exact cpExcIR_evalM m hok k ux x

private theorem lcpShellIR_evalM (m : Mode) {H : ExHash} {E : List (Nat × Nat)}
    (hok : E = [] ∨ cpHashOK H E = true) {ker : Exp [.u32, .f32] .f64}
    {kerF : Binary32 → Binary64}
    (hk : ∀ (ux : BitVec 32) (x : Binary32),
      ker.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = kerF x)
    (x : Binary32) :
    (lcpShellIR H E ker).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      lcpShell m E kerF x := by
  unfold lcpShellIR lcpShell
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, cpExcIR_evalM' m hok, hk]
  rfl

/-- **`mathri_log2f_cr` in the mode `m` is the model.** -/
theorem lcpFn_runM (m : Mode) (W : L2Words) (C : CPWords) {E : List (Nat × Nat)} {H : ExHash}
    (hok : E = [] ∨ cpHashOK H E = true) (name : String) (x : Binary32) :
    (lcpFn W C E H name).runM m x = lcpShell m E (lcpKerM m W C) x :=
  lcpShellIR_evalM m hok (lcpKerIR_evalM m W C) x

/-- **`mathri_logf_cr` in the mode `m` is the model.** -/
theorem lcpFnE_runM (m : Mode) (W : L2Words) (C : CPWords) {E : List (Nat × Nat)} {H : ExHash}
    (hok : E = [] ∨ cpHashOK H E = true) (name : String) (x : Binary32) :
    (lcpFnE W C E H name).runM m x = lcpShell m E (lcpKerEM m W C) x :=
  lcpShellIR_evalM m hok (lcpKerEIR_evalM m W C) x

end Mathri.Log2
