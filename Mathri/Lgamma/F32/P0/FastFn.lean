/-
The fast `mathri_lgammaf_p0` (docs/lgamma.md) as a MathriIR program (`lgFastFn`) and its evaluation
in round-to-nearest (`lgFastFn_run`).

On the kernel's domain, `-42.5 ≤ x < 0x1.18522p5`, it is the binary64 `log |y|` of `mathri_lgammaf_cr`
with `y` the kernel of `tgammaf` (`Mathri.Tgamma.kerM`) and the logarithm of a binary64 `log`
program `L` in place of the CellPoly logarithm `logM`, which is the main cost of the cr program:
`L` is `mathri_log_p26` (FMA-free: `p26NoFma`), within `2^26` ulp. The result is rounded on its
words (`Mathri.F32.rndBF`). Near the zeros of `log |Γ|`, where the absolute error of the kernel is
no longer below an ulp of the result (`|l| < 2^-16`), and outside the domain, it runs the program
`slow` instead (`mathri_lgammaf_p0_any`). The ends are `endsF`'s.
-/
module

public import Mathri.Lgamma.F32.Fn
public import Mathri.F32.RndB

@[expose] public section

namespace Mathri.Lgamma

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Tgamma (TgWords tinyIR fIR tIR)

/-- `2^-16`: below it `log |y|` of the kernel is no longer within an ulp. -/
def wTheta : Nat := 0x3ef0000000000000

/-- `+0`. -/
def wZero64 : Nat := 0

/-- The kernel's domain, in the context `[z, ax, ux, …]`: `-42.5 ≤ x < 0x1.18522p5` (the finite
non-pole `x` among them). -/
def lgRegionIR {Γ : List Ty} : Exp (.f64 :: .u32 :: .u32 :: Γ) .bool :=
  .ite (.ult (v# 2) (.word 0x80000000#32)) (.ult (v# 1) (.word (BitVec.ofNat 32 Tgamma.wXHI)))
    (.ite (.ult (.word (BitVec.ofNat 32 Tgamma.wNeg)) (v# 1)) fIR tIR)

/-- A call of the binary64 logarithm `L`. -/
def logFastCall {Γ : List Ty} (ln : String) (L : Exp [.f64] .f64) (a : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64]) (params := ["v"]) ln .dontCare L (.tcons a .tnil)

/-- A call of the slow program. -/
def slowCall {Γ : List Ty} (slow : Exp [.f32] .f32) (a : Exp Γ .f32) : Exp Γ .f32 :=
  .call (ps := [.f32]) (params := ["x"]) "lgammaf_slow_frame" .dontCare slow (.tcons a .tnil)

/-- The kernel's path with the logarithm `L`, in the context `[z, ax, ux, …]`. -/
def lkerFastIR {Γ : List Ty} (ln : String) (L : Exp [.f64] .f64) (TW : TgWords) :
    Exp (.f64 :: .u32 :: .u32 :: Γ) .f64 :=
  logFastCall ln L (abs64IR (.ite (.ult (v# 1) (.word (BitVec.ofNat 32 Tgamma.wSmall)))
    (tinyIR (Γ := .u32 :: .u32 :: Γ)) (genCall TW (v# 0))))

/-- The finite nonzero non-poles other than `1` and `2`, in the context `[ux, x]`. -/
def lgFastBodyIR (ln : String) (L : Exp [.f64] .f64) (TW : TgWords) (slow : Exp [.f32] .f32) :
    Exp (.u32 :: [.f32]) .f32 :=
  -- [ax, ux, x]
  .note (.rem
    "\nFast path: the tgamma kernel and a fast binary64 log, for -42.5 <= x < 0x1.18522p5.") <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffff#32)) <|
  -- [z, ax, ux, x]
  .let_ "z" (.ext (.ofBits (v# 1))) <|
  -- [l, z, ax, ux, x]: `0` outside the domain
  .let_ "l" (.ite lgRegionIR (lkerFastIR ln L TW) (.f64 wZero64)) <|
  .note (.rem
    "|l| < 2^-16 (near a zero of log |Gamma|, or outside the range): the slow function.") <|
  .ite (.ite (.lt64 (abs64IR (v# 0)) (.f64 wTheta)) fIR tIR) (F32.rndBIR (v# 0))
    (slowCall slow (v# 4))

/-- The MathriIR of the fast `mathri_lgammaf_p0`. -/
def lgFastIR (ln : String) (L : Exp [.f64] .f64) (TW : TgWords) (slow : Exp [.f32] .f32) : Exp [.f32] .f32 :=
  .let_ "ux" (.bits (v# 0)) (endsIR (lgFastBodyIR ln L TW slow))

def lgFastFn (ln : String) (L : Exp [.f64] .f64) (TW : TgWords) (slow : Exp [.f32] .f32) (name : String) : Fn1 :=
  ⟨name, lgFastIR ln L TW slow⟩

/-! ## The program is the model, in round-to-nearest -/

set_option linter.unusedTactic false in
/-- **In round-to-nearest, `evalM` is `evalP`.** (`Mathri.IR.Exp.evalM_nearest` is private; this is
its statement, for the binary64 logarithm `L`.) -/
theorem evalM_nearest (pool : Nat → Binary32) {Γ : List Ty} {t : Ty} (e : Exp Γ t) (ρ : Env Γ) :
    e.evalM .nearest pool ρ = e.evalP pool ρ := by
  induction e with
  | _ => simp_all [Exp.evalM, Exp.evalP] <;> rfl

/-- The kernel's domain, on the words. -/
def lgRegionB (ux ax : BitVec 32) : Bool :=
  if ux.toNat < (0x80000000#32).toNat then decide (ax.toNat < (BitVec.ofNat 32 Tgamma.wXHI).toNat)
  else !decide ((BitVec.ofNat 32 Tgamma.wNeg).toNat < ax.toNat)

/-- The binary64 `l` of the fast program: `L` on the kernel's `|y|`, `0` outside the domain. -/
noncomputable def lgFastL (TW : TgWords) (Lf : Binary64 → Binary64) (ux : BitVec 32) : Binary64 :=
  let ax := ux &&& 0x7fffffff#32
  if lgRegionB ux ax then
    Lf (ExecFloat.Binary.abs (Tgamma.kerM .nearest TW ax (extM .nearest (Tgamma.ofW ux))))
  else f64w wZero64

/-- The model of the fast `mathri_lgammaf_p0`. -/
noncomputable def lgFastF (TW : TgWords) (Lf : Binary64 → Binary64) (slowF : Binary32 → Binary32)
    (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  endsF ux
    (if ExecFloat.Binary.abs (lgFastL TW Lf ux) < f64w wTheta then slowF x
     else F32.rndBF .nearest (lgFastL TW Lf ux))

private theorem fIR_eval (m : Mode) (pool : Nat → Binary32) {Δ : List Ty} (σ : Env Δ) :
    (fIR (Γ := Δ)).evalM m pool σ = false := by simp [fIR, Exp.evalM]

private theorem tIR_eval (m : Mode) (pool : Nat → Binary32) {Δ : List Ty} (σ : Env Δ) :
    (tIR (Γ := Δ)).evalM m pool σ = true := by simp [tIR, Exp.evalM]

private theorem ite_not_ite {α : Type} (P : Prop) [Decidable P] (a b : α) :
    (if (if decide P = true then false else true) = true then a else b) = if P then b else a := by
  by_cases h : P <;> simp [h]

theorem lgRegionIR_eval (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (z : Binary64)
    (ax ux : BitVec 32) (ρ : Env Γ) :
    (lgRegionIR (Γ := Γ)).evalM m pool (.cons z (.cons ax (.cons ux ρ))) = lgRegionB ux ax := by
  simp only [lgRegionIR, lgRegionB, Exp.evalM, Env.get, fIR_eval, tIR_eval]
  simp only [Tgamma.wNeg, Tgamma.wXHI] at *
  split_ifs <;> simp_all <;> omega

theorem lkerFastIR_eval (ln : String) (L : Exp [.f64] .f64) (TW : TgWords) (Lf : Binary64 → Binary64)
    (hL : ∀ v, L.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons v .nil) = Lf v)
    {Γ : List Ty} (z : Binary64) (ax ux : BitVec 32) (ρ : Env Γ) :
    (lkerFastIR ln L TW).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons z (.cons ax (.cons ux ρ))) = Lf (ExecFloat.Binary.abs (Tgamma.kerM .nearest TW ax z)) := by
  simp only [lkerFastIR, logFastCall, Exp.evalM, abs64IR_evalM, Env.get, genCall_evalM, tinyIR,
    Tgamma.kerM, Tgamma.tinyM, decide_eq_true_eq]
  exact hL _

theorem lgFastFn_run (ln : String) (L : Exp [.f64] .f64) (TW : TgWords) (slow : Exp [.f32] .f32)
    (Lf : Binary64 → Binary64) (slowF : Binary32 → Binary32) (name : String)
    (hL : ∀ v, L.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons v .nil) = Lf v)
    (hS : ∀ x, slow.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = slowF x)
    (x : Binary32) : (lgFastFn ln L TW slow name).run x = lgFastF TW Lf slowF x := by
  rw [← Fn1.runM_nearest]
  unfold lgFastFn Fn1.runM lgFastIR
  simp only [Exp.evalM, Env.get, endsIR_evalM]
  unfold lgFastF lgFastL
  congr 1
  simp only [lgFastBodyIR, slowCall, Exp.evalM, Env.get, lgRegionIR_eval, lkerFastIR_eval ln L TW Lf hL,
    abs64IR_evalM, F32.rndBIR_evalM, fIR_eval, tIR_eval]
  simp only [ite_not_ite, extM, Tgamma.ofW, f64w]
  split_ifs <;> first | rfl | exact hS x

end Mathri.Lgamma
