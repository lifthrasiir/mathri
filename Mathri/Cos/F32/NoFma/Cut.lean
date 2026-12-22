/-
`cos` on every binary32 input without FMA, cut at `M`: the FMA-free Cody–Waite program of
`Mathri.Cos.Nf.cosCWNfIR` for `|x| < M` (the word test of `Mathri.Sin.Nf.cutIR`), and the FMA-free
correctly rounded `mathri_cosf_nofma` (`Mathri.NoFma.cosfFn`, faithful with no axiom) for every
other input: large arguments, NaN and infinities.
-/
module

public import Mathri.Cos.F32.NoFma.CW
public import Mathri.Cos.F32.NoFma
public import Mathri.Sin.F32.NoFma.Cut

@[expose] public section

namespace Mathri.Cos.Nf

open Mathri.Sin Mathri.Sin.Nf Mathri.F32 Mathri.IR Mathri.Kernel FloatLib.Floats

/-- The program: the word test, the FMA-free Cody–Waite path below `M`, `cosf_nofma` elsewhere. -/
def cosNfCutIR (P : CosCWParams) (K : KParams) (wM : Nat) : Exp [.f32] .f32 :=
  cutIR (cosCWNfIR P.wIP P.wH P.wSH P.wTWO P.wNONE P.wQ1 P.wQ2 P.wQ3 K.c K.cs)
    (Mathri.NoFma.cosfFn "").body wM

def cosNfCutFn (P : CosCWParams) (K : KParams) (wM : Nat) (name : String) : Fn1 :=
  ⟨name, cosNfCutIR P K wM⟩

/-- **The cut program keeps the promise of its two paths.** -/
theorem cosNfCut_spec (P : CosCWParams) (K : KParams) (wM : Nat) (name : String)
    (hCW : CosSpec (cosCWNfFn P K name).run P.M P.p) (hdM : decodes wM P.M = true)
    (hw1 : 2 ^ 23 ≤ wM) (hw2 : wM < 0x7f800000) (hMw : wordAbs32 wM = (P.M : ℝ))
    (hp : 0 ≤ P.p) :
    CosSpecFull (cosNfCutFn P K wM name).run P.p := by
  have hFB := Mathri.NoFma.cosf_spec "" P.p hp
  obtain ⟨hfin, hnf⟩ := cut_run (cosCWNfIR P.wIP P.wH P.wSH P.wTWO P.wNONE P.wQ1 P.wQ2 P.wQ3
    K.c K.cs) (Mathri.NoFma.cosfFn "").body wM name name "" hdM hw1 hw2 hMw
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [show (cosNfCutFn P K wM name).run x = _ from hfin x hx]
    split_ifs with h
    · exact hCW x hx h.le
    · exact hFB.1 x hx
  · intro x hx
    rw [show (cosNfCutFn P K wM name).run x = _ from hnf x hx]
    exact hFB.2 x hx

end Mathri.Cos.Nf
