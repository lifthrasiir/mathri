/-
The fast path of the directed roundings of `exp_cr`, `exp2_cr` and `exp10_cr` without FMA (`altIR`),
over the FMA-free any-mode kernel of the base: below the word `T` one step off `1`
(`Mathri.F64.oneStepM`), else the rounding test of `Mathri.Exp.acTest` on the kernel's `(th, fl, sb)`.
For a tiny argument the sign bit on the least normal number selects the side of the step.
-/
module

public import Mathri.Exp.F64.CR.AnyFn
public import Mathri.F64.TinyStep
public import Mathri.F64.Scale
public import Mathri.Promise.AltDir64
import Mathri.Exp.F64.CR.AnySpec
import Mathri.F64.Bits
import Mathri.F64.Sign
import Mathri.F64.SignBit
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Exp2.NoFmaAlt

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats
open Mathri.Exp (acTest acTest_spec isRound_of_normal wE61)

/-- A kernel: `(th, fl, sb)`. -/
abbrev Ker := Mode → Binary64 → Binary64 × Binary64 × BitVec 64

/-- A kernel program. -/
abbrev KerIR := ∀ {Γ : List Ty}, Exp (.f64 :: Γ) (.tup [.f64, .f64, .u64])

/-- `kerIR` computes `ker`. -/
def Computes (ker : Ker) (kerIR : KerIR) : Prop :=
  ∀ (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (x : Binary64) (ρ : Env Γ),
    (kerIR (Γ := Γ)).evalM m pool (.cons x ρ) = ((ker m x).1, (ker m x).2.1, (ker m x).2.2, ())

/-- The rounding test and scale on the kernel's result. -/
def mainIR (kerIR : KerIR) : Exp [.f64] .f64 :=
  .unpack (names := ["th", "fl", "sb"]) kerIR <|
  .note (.rem "Rounding test: lb and ub are th + fl moved down and up by e = th*2^-61.") <|
  .let_ "e" (.mul64 (v# 2) (.f64 wE61)) <|
  .let_ "lb" (.add64 (v# 3) (.sub64 (v# 2) (v# 0))) <|
  .let_ "ub" (.add64 (v# 4) (.add64 (v# 3) (v# 1))) <|
  .note (.rem "If they round differently, return NaN (undecided), else scale lb by 2^ie.") <|
  .ite (.ult (.word 0#64) (.xor (.bits64 (v# 1)) (.bits64 (v# 0))))
    (.ofBits64 (.word 0x7ff8000000000000#64)) (scaleIR (v# 1) (v# 3))

/-- A single addition in the caller's mode. The sign of the argument picks the side. -/
def tinyIR : Exp [.f64] .f64 :=
  .note (.rem "Tiny nonzero x: 1 + copysign(2^-1022, x) rounds to the result.") <|
  .add64 (.f64 0x3ff0000000000000)
    (.ofBits64 (.or (.and (.bits64 (v# 0)) (.word 0x8000000000000000#64)) (.word 0x0010000000000000#64)))

/-- The program on `x` (variable 0), with tiny arguments below the word `T`. -/
def altIR (kerIR : KerIR) (T : BitVec 64) : Exp [.f64] .f64 :=
  .ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word T))
    tinyIR (mainIR kerIR)

/-- The program, named `name`. -/
def altFn (kerIR : KerIR) (T : BitVec 64) (name : String) : Fn1D := ⟨name, altIR kerIR T⟩

theorem altFn_runM {ker : Ker} {kerIR : KerIR} (hk : Computes ker kerIR) (T : BitVec 64)
    (name : String) (m : Mode) (x : Binary64) :
    (altFn kerIR T name).runM m x =
      if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < T.toNat
      then
        if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < 2 ^ 63 then oneStepM m true
        else oneStepM m false
      else acTest m (ker m x) := by
  unfold altFn Fn1D.runM altIR
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  refine ite_congr rfl (fun _ => ?_) (fun _ => ?_)
  · simp only [tinyIR, Exp.evalM, Env.get]
    generalize BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = b
    split
    · next h => rw [and_sign_lt b h]; rfl
    · next h =>
        rw [and_sign_ge b h]
        cases m <;> rfl
  · simp only [mainIR, Exp.evalM, Env.get, Env.pushT]
    erw [hk m]
    refine (ite_congr decide_eq_true_eq (fun _ => rfl) (fun _ => rfl)).trans ?_
    rfl

/-- What the kernel gives at `x` for the value `F`: `th + fl ≈ V` and `V·2^ie = F`, normal. -/
def KerAt (r : Binary64 × Binary64 × BitVec 64) (F : ℝ) : Prop :=
  ∃ (ie : ℤ) (V : ℝ), ie ≤ 1021 ∧ (r.2.2 >>> 12) <<< 52 = BitVec.ofInt 64 (ie * 2 ^ 52) ∧
    Fin64 r.1 ∧ Fin64 r.2.1 ∧ 1 ≤ val r.1 ∧ val r.1 ≤ 2 ∧ |val r.2.1| ≤ val r.1 / 2 ^ 12 ∧
    |val r.1 + val r.2.1 - V| ≤ 27 * val r.1 / 2 ^ 66 ∧ V * (2 : ℝ) ^ ie = F ∧
    (2 : ℝ) ^ (-1022 : ℤ) ≤ F

/-- **The program in a directed mode**: NaN, or `e^(x·λ)` rounded in the mode, for `x ≠ 0` with the
kernel's facts at `x`, the tiny arguments below the word `T` (`|x|·λ ≤ 2^-55`). -/
theorem altFn_isRound {ker : Ker} {kerIR : KerIR} (hk : Computes ker kerIR) {T : BitVec 64}
    {lam : ℝ} (hlam : 0 < lam) (hT : 2 ^ 52 ≤ T.toNat) (hTv : wordAbs T.toNat * lam ≤ 1 / 2 ^ 55)
    (name : String) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64}
    (hx : Fin64 x) (hx0 : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 0)
    (hK : KerAt (ker m x) (Real.exp (val x * lam))) :
    (altFn kerIR T name).runM m x = altNaN64 ∨
      F64.IsRound m (Real.exp (val x * lam)) ((altFn kerIR T name).runM m x) := by
  rw [altFn_runM hk, word64_abs_toNat,
    show (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x)]]
  split
  · next htiny =>
    right
    have hax : |val x| < wordAbs T.toNat := (word_cmp hx hT).1 htiny
    have ht : |val x * lam| ≤ 1 / 2 ^ 55 := by
      rw [abs_mul, abs_of_pos hlam]
      exact (mul_le_mul_of_nonneg_right hax.le hlam.le).trans hTv
    have hclose : |Real.exp (val x * lam) - 1| ≤ 1 / 2 ^ 54 := by
      have := Real.abs_exp_sub_one_le (x := val x * lam) (ht.trans (by norm_num))
      linarith only [this, ht]
    obtain ⟨s1, s2, s3, -⟩ := val_word_sign x hx
    have hne := s3 hx0
    split
    · next hs =>
      have hpos : 0 < val x := lt_of_le_of_ne (s1 hs) (Ne.symm hne)
      refine oneStepM_isRound hm (out := true) ?_ hclose
      have : 1 < Real.exp (val x * lam) := Real.one_lt_exp_iff.2 (mul_pos hpos hlam)
      rw [ite_eq_left rfl]; linarith only [this]
    · next hs =>
      have hneg : val x < 0 := lt_of_le_of_ne (s2 (not_lt.1 hs)) hne
      refine oneStepM_isRound hm (out := false) ?_ hclose
      have : Real.exp (val x * lam) < 1 :=
        Real.exp_lt_one_iff.2 (mul_neg_of_neg_of_pos hneg hlam)
      rw [ite_eq_right Bool.false_ne_true]; linarith only [this]
  · obtain ⟨ie, V, hie, hsc, fth, ffl, h1, h2, hfl, hv, hVe, hexp⟩ := hK
    rcases acTest_spec m hie hsc fth ffl h1 h2 hfl hv hVe hexp with h | ⟨hf, hv', hb1, hb2⟩
    · exact Or.inl h
    · exact Or.inr (isRound_of_normal hf hv' hb1 hb2)

end Mathri.Exp2.NoFmaAlt
