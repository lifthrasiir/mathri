/-
The binary32 `log2` programs (`Mathri.Log2.F32.Fn`) in a rounding mode `m`, as `Mathri.IR.Exp.evalM`
runs them: the kernel `l2KerGM m` has every binary64 operation, the extension and the conversion of
`k` round in `m`. And the shell of the programs that keep their promise in every mode (`l2ShellW`,
`l2ShellWIR`): `l2Shell` without exceptions, whose last rounding is on the words
(`Mathri.F32.rndWF`), the same in every mode. `mathri_log2f_p0` is that shell around the kernel of
`Mathri.Log2.F32.P0.Fn` (`l2qFnW`), and `l2qFnW_runM`: the program run in `m` is the model.
-/
import Mathri.Log2.F32.P0.Fn
import Mathri.Exp2.F32.AnyMode.Fn

namespace Mathri.Log2

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Exp2 (add64M sub64M mul64M)
open FloatLib.Floats.Formats.BinaryInterchange (FloatFormat Model)

/-- Binary64 FMA in the mode `m`. -/
abbrev fma64M (m : Mode) (a b c : Binary64) : Binary64 := ExecFloat.Binary.fma a b c m

/-- `cvt64` in the mode `m`. -/
def cvt64M (m : Mode) (a : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofModel (Formats.BinaryInterchange.ExecDType.convertFromInt FloatFormat.binary64
    (⟨a⟩ : FloatLib.Numerics.Representations.FixedInt 64) m)

section
variable (m : Mode)

/-- A binary64 kernel on the tables of `W` in the mode `m`, with the tail `tl w Ll[i]`. -/
def l2KerGM (W : L2Words) (tl : Binary64 → Binary64 → Binary64) (x : Binary32) : Binary64 :=
  let ix := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (extM m x))
  let u := ix + wAdd
  let kk := u >>> 52
  let iw := u >>> 45
  let z : Binary64 := ExecFloat.Binary.ofNatBits (ix - (kk <<< 52) + 0x4000000000000000#64).toNat
  let w := sub64M m (mul64M m z (l2Tab W.R iw)) (f64w wOne)
  add64M m (add64M m (sub64M m (cvt64M m kk) (f64w w1024)) (l2Tab W.Lh iw))
    (tl w (l2Tab W.Ll iw))

/-- The tail of `log2f_p0` in the mode `m`: `fma(w, fma(w, fma(w, Q3, Q2), Q1), Ll)`. -/
def l2qTailM (q1 q2 q3 : Nat) (w ll : Binary64) : Binary64 :=
  fma64M m w (fma64M m w (fma64M m w (f64w q3) (f64w q2)) (f64w q1)) ll

end

/-- The shell of the programs whose last rounding is on the words, around the binary64 kernel
`ker`: as `l2Shell` without exceptions, and `+0` at `x = 1`. The kernel's exact zero there is `-0`
in round-down (an exact zero sum rounds to `-0` in that mode), but `log2 1` is `+0` in every mode
(C, Annex F). -/
def l2ShellW (ker : Binary32 → Binary64) (x : Binary32) : Binary32 :=
  if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - 1#32).toNat < (0x7f7fffff#32).toNat then
    if BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = 0x3f800000#32 then ExecFloat.Binary.ofNatBits 0
    else F32.rndWF (ker x)
  else if (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat < (1#32).toNat then
    ExecFloat.Binary.ofNatBits (0xff800000#32).toNat
  else if BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = 0x7f800000#32 then
    ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-- The MathriIR of `l2ShellW`: `l2ShellIR` without exceptions, the kernel rounded on the words. -/
def l2ShellWIR (ker : Exp [.u32, .f32] .f64) : Exp [.f32] .f32 :=
  .let_ (.bits (v# 0))
  (.ite (.ult (.isub (v# 0) (.word 1#32)) (.word 0x7f7fffff#32))
    (.ite (.eq (v# 0) (.word 0x3f800000#32)) (.f32 0) (F32.rndWIR ker))
    (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 1#32))
      (.flag .divByZero (v# 1) (.ofBits (.word 0xff800000#32)))
      (.ite (.eq (v# 0) (.word 0x7f800000#32))
        (.ofBits (.word 0x7f800000#32))
        (.flag .invalid (v# 1) (.ofBits (.word 0x7fc00000#32))))))

theorem l2KerIRG_evalM (m : Mode) (W : L2Words) {tl : Exp L2Ctx .f64 → Exp L2Ctx .f64}
    {tlF : Binary64 → Binary64 → Binary64}
    (ht : ∀ (e : Exp L2Ctx .f64) (ρ : Env L2Ctx),
      (tl e).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
        tlF (ρ.get .zero) (e.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ))
    (ux : BitVec 32) (x : Binary32) :
    (l2KerIRG W tl).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      l2KerGM m W tlF x := by
  simp only [l2KerIRG, l2TabIR, Exp.evalM, ht, Env.get]
  rfl

theorem l2qKerIR_evalM (m : Mode) (W : L2Words) (q1 q2 q3 : Nat) (ux : BitVec 32) (x : Binary32) :
    (l2KerIRG W (l2qTailIR q1 q2 q3)).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons ux (.cons x .nil)) = l2KerGM m W (l2qTailM m q1 q2 q3) x :=
  l2KerIRG_evalM m W (tlF := l2qTailM m q1 q2 q3) (fun e ρ => by
    cases ρ
    simp only [l2qTailIR, Exp.evalM, Env.get]
    rfl) ux x

theorem l2ShellWIR_evalM (m : Mode) {ker : Exp [.u32, .f32] .f64} {kerF : Binary32 → Binary64}
    (hk : ∀ (ux : BitVec 32) (x : Binary32),
      ker.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = kerF x)
    (x : Binary32) :
    (l2ShellWIR ker).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      l2ShellW kerF x := by
  unfold l2ShellWIR
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, F32.rndWIR_evalM, hk]
  rfl

/-- The program with its last rounding on the words, mode-independent: `mathri_log2f_p0`. -/
def l2qFnW (W : L2Words) (q1 q2 q3 : Nat) (name : String) : Fn1 :=
  ⟨name, l2ShellWIR (l2KerIRG W (l2qTailIR q1 q2 q3))⟩

/-- **The program in the mode `m` is the model.** -/
theorem l2qFnW_runM (m : Mode) (W : L2Words) (q1 q2 q3 : Nat) (name : String) (x : Binary32) :
    (l2qFnW W q1 q2 q3 name).runM m x = l2ShellW (l2KerGM m W (l2qTailM m q1 q2 q3)) x :=
  l2ShellWIR_evalM m (l2qKerIR_evalM m W q1 q2 q3) x

end Mathri.Log2
