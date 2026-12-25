/-
The binary32 `lgamma` as a MathriIR program (`lgCRFn`, `lgP0Fn`), and its evaluation as the Lean
model of `Mathri/Lgamma/F32/Model.lean` in every rounding mode (`lgCRFn_runM`, `lgP0Fn_runM`).
The logarithm, Stirling's series and the general path of `tgammaf`'s kernel are C functions
(`call`), each printed once: the logarithm runs on every path, and the reflection runs the other
two twice and once.
-/
module

public import Mathri.Lgamma.F32.Model
public import Mathri.Tgamma.F32.Fn
public import Mathri.Lgamma.F32.Hash2
import Mathri.F64.Abs

@[expose] public section

namespace Mathri.Lgamma

open Mathri.IR Mathri.F64 Mathri.CellPoly Mathri.Asinh FloatLib.Floats
open Mathri.Exp10m1 (hornerM hornerIR hornerIR_evalM)
open Mathri.Pow (yIntW yIntIR)
open Mathri.Tgamma (TgWords genIR genIR_evalM tinyIR fIR tIR negInt)

/-! ## The program -/

/-- `|a|`: the word with the sign bit cleared. -/
def abs64IR {Γ : List Ty} (a : Exp Γ .f64) : Exp Γ .f64 :=
  .ofBits64 (.and (.bits64 a) (.word 0x7fffffffffffffff#64))

/-- `logM`, with `v` in `v# 0`. -/
def logIR (W : CPWords) : Exp [.f64] .f64 :=
  -- [w, v]
  .note (.rem
    "Natural log of v > 0: take w = max(v, 1/v), bring it into [2, 2^128], use the") <|
  .note (.rem
    "table logarithm of w - 1, then undo the scalings.") <|
  .let_ "w" (.ite (.lt64 (v# 0) (.f64 wLOne)) (.div64 (.f64 wLOne) (v# 0)) (v# 0)) <|
  -- [w2, w, v]
  .let_ "w2" (.ite (.lt64 (.f64 wP128) (v# 0)) (.mul64 (v# 0) (.f64 wM64)) (v# 0)) <|
  -- [w3, w2, w, v]
  .let_ "w3" (.ite (.lt64 (v# 0) (.f64 wLTwo)) (.add64 (v# 0) (v# 0)) (v# 0)) <|
  -- [r, w3, w2, w, v]
  .let_ "r" (.let_ "u" (.sub64 (v# 0) (.f64 wLOne)) (cpLogIR W)) <|
  -- [t, r, w3, w2, w, v]
  .let_ "t" (.ite (.lt64 (.f64 wP128) (v# 3)) (.add64 (v# 0) (.f64 w64Ln2))
    (.ite (.lt64 (v# 2) (.f64 wLTwo)) (.sub64 (v# 0) (.f64 wLn2)) (v# 0))) <|
  .ite (.lt64 (v# 5) (.f64 wLOne)) (.neg64 (v# 0)) (v# 0)

/-- A call of the logarithm. -/
def logCall {Γ : List Ty} (W : CPWords) (a : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64]) (params := ["v"]) "lgammaf_log" .dontCare (logIR W) (.tcons a .tnil)

/-- `stirM`, with `y` in `v# 0`. -/
def stirIR (W : CPWords) : Exp [.f64] .f64 :=
  .note (.rem
    "Stirling: log Gamma(y) = (y - 1/2) (log y - 1) + (log(2 pi) - 1)/2 + series in 1/y.") <|
  .add64 (.mul64 (.sub64 (v# 0) (.f64 wHalf64)) (.sub64 (logCall W (v# 0)) (.f64 wLOne)))
    (.add64 (.f64 wC0) (.let_ "iy" (.div64 (.f64 wLOne) (v# 0))
      (.mul64 (v# 0) (hornerIR (.mul64 (v# 0) (v# 0)) stirWs))))

/-- A call of Stirling's series. -/
def stirCall {Γ : List Ty} (W : CPWords) (a : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64]) (params := ["y"]) "lgammaf_stirling" .dontCare (stirIR W) (.tcons a .tnil)

/-- A call of the general path of `tgammaf`'s kernel. -/
def genCall {Γ : List Ty} (TW : TgWords) (a : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64]) (params := ["z"]) "lgammaf_gamma" .dontCare (genIR (Γ := []) TW) (.tcons a
      .tnil)

/-- The kernel's path, in the context `[z, ax, ux, …]`. -/
def lkerIR {Γ : List Ty} (W : CPWords) (TW : TgWords) : Exp (.f64 :: .u32 :: .u32 :: Γ) .f64 :=
  .note (.rem "log |Gamma(z)| from the kernel of tgamma (its tiny path near 0).") <|
  logCall W (abs64IR (.ite (.ult (v# 1) (.word (BitVec.ofNat 32 Tgamma.wSmall)))
    (tinyIR (Γ := .u32 :: .u32 :: Γ)) (genCall TW (v# 0))))

/-- The reflection, in the context `[z, …]`. -/
def reflIR {Γ : List Ty} (W : CPWords) (TW : TgWords) : Exp (.f64 :: Γ) .f64 :=
  -- [a, z]
  .note (.rem
    "\nReflection for z < -42.5, with a = -z and f its distance to an integer:") <|
  .note (.rem
    "log |Gamma(z)| = log(Gamma(f) * Gamma(1 - f)) - log Gamma(1 - z).") <|
  .let_ "a" (.neg64 (v# 0)) <|
  -- [f, a, z]
  .let_ "f" (abs64IR (.sub64 (v# 0) (.sub64 (.add64 (v# 0) (.f64 Tgamma.wSH)) (.f64 Tgamma.wSH)))) <|
  .sub64 (logCall W (.mul64 (genCall TW (v# 0)) (genCall TW (.sub64 (.f64 wLOne) (v# 0)))))
    (stirCall W (.sub64 (.f64 wLOne) (v# 2)))

/-- The binary64 to round, in the context `[ax, ux, …]`. -/
def coreIR {Γ : List Ty} (W : CPWords) (TW : TgWords) : Exp (.u32 :: .u32 :: Γ) .f64 :=
  .note (.rem
    "\nx > 0: kernel up to about 36, Stirling beyond, a constant from x0 = 0x1.895f1cp121") <|
  .note (.rem
    "(overflow).") <|
  .note (.rem
    "x < 0: the reflection below -42.5, else the kernel.") <|
  .let_ "z" (.ext (.ofBits (v# 1))) <|
  .ite (.ult (v# 2) (.word 0x80000000#32))
    (.ite (.ult (v# 1) (.word (BitVec.ofNat 32 Tgamma.wXHI))) (lkerIR W TW)
      (.ite (.ult (v# 1) (.word (BitVec.ofNat 32 wX0))) (stirCall W (v# 0))
        (.ite (.eq (v# 1) (.word (BitVec.ofNat 32 wX0))) (.f64 wTop) (.f64 Tgamma.wHuge))))
    (.ite (.ult (.word (BitVec.ofNat 32 Tgamma.wNeg)) (v# 1)) (reflIR W TW) (lkerIR W TW))

/-- `isOvf`, in the context `[t, ax, ux, …]`. -/
def isOvfIR {Γ : List Ty} : Exp (.f64 :: .u32 :: .u32 :: Γ) .bool :=
  .ite (.ult (v# 2) (.word 0x80000000#32))
    (.ite (.ult (v# 1) (.word (BitVec.ofNat 32 wX0))) fIR tIR) fIR

/-- `mathri_lgammaf_p0`'s rounded result, in the context `[ax, ux, …]`. The two roundings share one
`coreIR`: a copy in each arm took a stack frame of about a page on 16 lanes. -/
def coreP0IR {Γ : List Ty} (W : CPWords) (TW : TgWords) : Exp (.u32 :: .u32 :: Γ) .f32 :=
  .let_ "t" (coreIR W TW) <|
  .note (.rem "Round the binary64 result on its bits; the overflow constant converts normally.") <|
  .ite isOvfIR (.rnd (v# 0)) (F32.rndBIR (v# 0))

/-- `endsF` around `body`, in the context `[ux, …]`, with Annex F's flag divide-by-zero at the
poles (`±0` and the negative integers). The test for a pole precedes `body`, which would divide by
zero there. -/
def endsIR {Γ : List Ty} (body : Exp (.u32 :: Γ) .f32) : Exp (.u32 :: Γ) .f32 :=
  .note (.rem
    "\nSpecial inputs: +inf at the poles (0 and negative integers, divide-by-zero) and at") <|
  .note (.rem
    "+-inf, +0 at 1 and 2, NaN for NaN.") <|
  .ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
    (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0#32))
      (.flag .divByZero (.ofBits (.word 0#32)) (.ofBits (.word 0x7f800000#32)))
      (.ite (.ite (.ult (.word 0x7fffffff#32) (v# 0)) (yIntIR (.and (v# 0) (.word 0x7fffffff#32)))
          fIR)
        (.flag .divByZero (.ofBits (.word 0#32)) (.ofBits (.word 0x7f800000#32)))
        (.ite (.eq (v# 0) (.word 0x3f800000#32)) (.ofBits (.word 0#32))
          (.ite (.eq (v# 0) (.word 0x40000000#32)) (.ofBits (.word 0#32)) body))))
    (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
      (.ofBits (.word 0x7f800000#32)) (.ofBits (.word 0x7fc00000#32)))

/-- The MathriIR of `mathri_lgammaf_cr`. -/
def lgCRIR (W : CPWords) (TW : TgWords) (H : ExHash2) (K : List (BitVec 32)) (V : List (BitVec 64)) :
    Exp [.f32] .f32 :=
  .note (.rem "Inputs whose result is hard to round come from a table of exceptions first.") <|
  .let_ "ux" (.bits (v# 0))
    (exc2IR H K V (endsIR (.rnd (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32)) (coreIR W TW)))))

/-- The MathriIR of `mathri_lgammaf_p0`. -/
def lgP0IR (W : CPWords) (TW : TgWords) (X : List (Nat × Nat)) (H : ExHash) : Exp [.f32] .f32 :=
  .note (.rem "Exceptions near the zeros of log |Gamma| come from a table first.") <|
  .let_ "ux" (.bits (v# 0))
    (cpExcIR H X (endsIR (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32)) (coreP0IR W TW))))

def lgCRFn (W : CPWords) (TW : TgWords) (H : ExHash2) (K : List (BitVec 32))
    (V : List (BitVec 64)) (name : String) : Fn1 := ⟨name, lgCRIR W TW H K V⟩

def lgP0Fn (W : CPWords) (TW : TgWords) (X : List (Nat × Nat)) (H : ExHash) (name : String) :
    Fn1 := ⟨name, lgP0IR W TW X H⟩

/-! ## The program is the model -/

private theorem mask63 (n : Nat) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n &&& 0x7fffffffffffffff#64).toNat = n % 2 ^ 63 := by
  have c : (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 := rfl
  rw [BitVec.toNat_and, c, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn]

theorem abs64IR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (a : Exp Γ .f64)
    (ρ : Env Γ) : (abs64IR a).evalM m pool ρ = ExecFloat.Binary.abs (a.evalM m pool ρ) := by
  simp only [abs64IR, Exp.evalM]
  rw [mask63 _ (ExecFloat.Binary.toModel _).toNatBits_lt_two_pow, abs_eq_word]

theorem logIR_evalM (m : Mode) (W : CPWords) (v : Binary64) :
    (logIR W).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons v .nil) = logM m W v := by
  simp only [logIR, Exp.evalM, Env.get, cpLogIR_evalM]
  unfold logM logTailM
  by_cases h : v < f64w wLOne
  · simp only [h, decide_true, ite_true]
  · simp only [h, decide_false, ite_false, Bool.false_eq_true]

theorem logCall_evalM (m : Mode) (W : CPWords) {Γ : List Ty} (a : Exp Γ .f64) (ρ : Env Γ) :
    (logCall W a).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      logM m W (a.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ) := by
  simp only [logCall, Exp.evalM]
  exact logIR_evalM m W _

theorem stirIR_evalM (m : Mode) (W : CPWords) (y : Binary64) :
    (stirIR W).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons y .nil) = stirM m W y := by
  simp only [stirIR, Exp.evalM, logCall_evalM, hornerIR_evalM]
  unfold stirM stirTailM
  rfl

theorem stirCall_evalM (m : Mode) (W : CPWords) {Γ : List Ty} (a : Exp Γ .f64) (ρ : Env Γ) :
    (stirCall W a).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      stirM m W (a.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ) := by
  simp only [stirCall, Exp.evalM]
  exact stirIR_evalM m W _

theorem genCall_evalM (m : Mode) (TW : TgWords) {Γ : List Ty} (a : Exp Γ .f64) (ρ : Env Γ) :
    (genCall TW a).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      Tgamma.genM m TW (a.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ) := by
  simp only [genCall, Exp.evalM]
  exact genIR_evalM m TW _ _

theorem lkerIR_evalM (m : Mode) (W : CPWords) (TW : TgWords) {Γ : List Ty} (z : Binary64)
    (ax ux : BitVec 32) (ρ : Env Γ) :
    (lkerIR W TW).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons z (.cons ax (.cons ux ρ))) =
      lkerM m W TW ax z := by
  simp only [lkerIR, logCall_evalM, abs64IR_evalM, Exp.evalM, Env.get, genCall_evalM, tinyIR,
    lkerM, Tgamma.kerM, Tgamma.tinyM, decide_eq_true_eq]

theorem reflIR_evalM (m : Mode) (W : CPWords) (TW : TgWords) {Γ : List Ty} (z : Binary64)
    (ρ : Env Γ) :
    (reflIR W TW).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons z ρ) =
      reflM m W TW z := by
  simp only [reflIR, logCall_evalM, stirCall_evalM, abs64IR_evalM, genCall_evalM, Exp.evalM,
    Env.get, reflM, reflF, reflI]

theorem coreIR_evalM (m : Mode) (W : CPWords) (TW : TgWords) {Γ : List Ty} (ux : BitVec 32)
    (ρ : Env Γ) :
    (coreIR W TW).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (ux &&& 0x7fffffff#32) (.cons ux ρ)) = coreM m W TW ux := by
  simp only [coreIR, Exp.evalM, Env.get, lkerIR_evalM, reflIR_evalM, stirCall_evalM, coreM,
    decide_eq_true_eq]
  rfl

theorem isOvfIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (t : Binary64)
    (ux : BitVec 32) (ρ : Env Γ) :
    (isOvfIR (Γ := Γ)).evalM m pool (.cons t (.cons (ux &&& 0x7fffffff#32) (.cons ux ρ))) =
      isOvf ux := by
  have hf : ∀ {Δ : List Ty} (σ : Env Δ), (fIR (Γ := Δ)).evalM m pool σ = false :=
    fun _ => by simp [fIR, Exp.evalM]
  have ht : ∀ {Δ : List Ty} (σ : Env Δ), (tIR (Γ := Δ)).evalM m pool σ = true := fun _ => by
    simp [tIR, Exp.evalM]
  simp only [isOvfIR, isOvf, hf, ht, Exp.evalM, Env.get, decide_eq_true_eq]

private theorem yIntIR_evalM {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (ay : Exp Γ .u32)
    (ρ : Env Γ) : (yIntIR ay).evalM m pool ρ = yIntW (ay.evalM m pool ρ) := by
  simp only [yIntIR, yIntW, Mathri.Pow.yFracZeroIR, Mathri.Pow.yFracZero, Mathri.Pow.yShift,
    Exp.evalM, Env.get]
  rfl

theorem endsIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty}
    (body : Exp (.u32 :: Γ) .f32)
    (ux : BitVec 32) (ρ : Env Γ) :
    (endsIR body).evalM m pool (.cons ux ρ) = endsF ux (body.evalM m pool (.cons ux ρ)) := by
  have hf : ∀ {Δ : List Ty} (σ : Env Δ), (fIR (Γ := Δ)).evalM m pool σ = false :=
    fun _ => by simp [fIR, Exp.evalM]
  simp only [endsIR, Exp.evalM, Env.get, yIntIR_evalM, endsF, negInt, hf, decide_eq_true_eq]
  rfl

/-- **`mathri_lgammaf_cr` in the mode `m` is the model.** -/
theorem lgCRFn_runM (m : Mode) (W : CPWords) (TW : TgWords) {X : List (Nat × Nat)} {H : ExHash2}
    {K : List (BitVec 32)} {V : List (BitVec 64)} (hok : H.ok X K V = true) (name : String)
    (x : Binary32) :
    (lgCRFn W TW H K V name).runM m x = lgCRF m W TW X x := by
  unfold lgCRFn Fn1.runM lgCRIR lgCRF
  simp only [Exp.evalM, Env.get, exc2IR_evalM m hok, endsIR_evalM, coreIR_evalM]
  rfl

/-- **`mathri_lgammaf_p0` in the mode `m` is the model.** -/
theorem lgP0Fn_runM (m : Mode) (W : CPWords) (TW : TgWords) {X : List (Nat × Nat)} {H : ExHash}
    (hok : cpHashOK H X = true) (name : String) (x : Binary32) :
    (lgP0Fn W TW X H name).runM m x = lgP0F m W TW X x := by
  unfold lgP0Fn Fn1.runM lgP0IR lgP0F coreP0IR
  simp only [Exp.evalM, Env.get, cpExcIR_evalM m hok, endsIR_evalM, coreIR_evalM, isOvfIR_evalM,
    F32.rndBIR_evalM]
  split_ifs <;> rfl

end Mathri.Lgamma
