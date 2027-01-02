/-
`Mathri.F64.inShellIR` with a second stage: what the test on `h + l` does not decide goes to a cold function that
computes a more accurate `h + l`, tests it in the same way, and only then runs the accurate path, a strict truncation.
-/
module

public import Mathri.F64.InShellM

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR

/-- The context of the accurate path: what `endsDDIR` computed, above `[x]`. -/
abbrev AccCtx : List Ty := [.f64, .f64, .f64, .f64, .f64, .f64, .f64]

/-- The slow path: `hl` with the width `wE`, then the truncation `z`. -/
def midEndsIR (name : String) (hl : Exp [.f64] (.tup [.f64, .f64])) (wE : Nat) (z : Exp AccCtx .f64) :
    Exp SlowCtx (.tup [.f64, .f64]) :=
  .call (ps := [.f64]) (params := ["x"]) name .cold
    (.note (.rem "What the test on the first h + l left open.") <|
      .unpack (ts := [.f64, .f64]) (names := ["h", "l"]) hl (endsDDIR wE (truncEndsIR z)))
    (.tcons (v# 8) .tnil)

/-- **The shell encloses in every mode**, with a second stage. -/
theorem inShellIR_cases_mid (m : Mode) {title cname : String} {c : Exp [.u64, .u64, .f64] .bool}
    {hl : Exp [.u64, .u64, .f64] (.tup [.f64, .f64])} {hl2 : Exp [.f64] (.tup [.f64, .f64])} {wE wE2 : Nat}
    {z : Exp AccCtx .f64} {rest : Exp [.u64, .u64, .f64] (.tup [.f64, .f64])} (hc : c.noRnd = true)
    (hz : z.noRnd = true) (hr : rest.noRnd = true) (name : String) (x : Binary64) {h l h2 l2 y : Binary64}
    (hhl : hl.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) = (h, l, ()))
    (hhl2 : hl2.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = (h2, l2, ()))
    (hy : ∀ d ub lb w l h : Binary64, z.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons d (.cons ub (.cons lb (.cons w (.cons l (.cons h (.cons x .nil))))))) = y) :
    (⟨name, inShellIR title c hl wE (midEndsIR cname hl2 wE2 z) rest⟩ : Fn1DI).runM m x =
      if c.evalP (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) = true then
        endsDD m (ExecFloat.Binary.ofNatBits wE) h l (endsDD m (ExecFloat.Binary.ofNatBits wE2) h2 l2 (truncEnds y))
      else ((rest.evalP (fun w => ExecFloat.Binary.ofNatBits w) (env3 x)).1,
        (rest.evalP (fun w => ExecFloat.Binary.ofNatBits w) (env3 x)).2.1) := by
  have free : (truncEndsIR z).noRnd = true := by
    simp only [truncEndsIR, Exp.noRnd, hz, Bool.true_and]; rfl
  have key2 := endsDDIR_evalM m wE2 (truncEndsIR z) h2 l2 (.cons x .nil) (truncEnds y) fun d ub lb w => by
    rw [Exp.evalM_of_noRnd m _ _ free]; exact truncEndsIR_eval _ _ (hy d ub lb w l2 h2)
  have key := endsDDIR_evalM m wE (midEndsIR cname hl2 wE2 z) h l (env3 x)
      (endsDD m (ExecFloat.Binary.ofNatBits wE2) h2 l2 (truncEnds y)) fun d ub lb w => by
    unfold midEndsIR env3
    simp only [Exp.evalM, Env.get, Env.pushT, List.reverseAux]
    erw [hhl2]
    exact key2
  unfold Fn1DI.runM inShellIR
  simp only [Exp.evalM, Env.get]
  change ((if c.evalM m _ (env3 x) = true then _ else rest.evalM m _ (env3 x)).1,
    (if c.evalM m _ (env3 x) = true then _ else rest.evalM m _ (env3 x)).2.1) = _
  rw [Exp.evalM_of_noRnd m _ _ hc, Exp.evalM_of_noRnd m _ _ hr]
  split_ifs
  · erw [hhl, key]
  · rfl

end Mathri.F64
