/-
The correctly rounded binary64 `atan2` and `atan2pi` in two stages (`z2CrFn`): the first stage of
`Mathri.Atan2.F64.CR.ZFn` in the frame `Mathri.Atan2.flatIR`, so on operands scaled to `[2^-56, 1)`, and
its rounding test after the result. A rejected input takes `rest` as a cold function (`flatFn`): the
program `S` with its far quotients first (`Mathri.Atan2.farIR`). The operands outside the frame's range
take it too, or inline: lanes of a vector are better off so, but a scalar function then saves registers on
its way in that the first stage does not need. A run gives what `S` gives, failure included, or the
rounded value without failing (`z2Cr_cases`); so the program is correctly rounded where a run does not
fail (`z2Cr_exact`), fails nowhere if `S` does not (`z2Cr_nofail`), and has the ends of `S` (`z2Cr_ends`).
-/
module

public import Mathri.Atan2.F64.CR.ZEnd
public import Mathri.Atan2.F64.CR.ZTestN
public import Mathri.IR.Cold

@[expose] public section

namespace Mathri.Atan2

open Mathri.IR Mathri.F64 Mathri.Atan FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Atan2.Row (maIR)
open Mathri.Real (atan2R)

set_option exponentiation.threshold 2000

/-- `rest` as a function of its own. -/
def flatFn (rest : Exp Flat .f64) (name : String) : Fn2D := ⟨name, flatLetsIR rest⟩

theorem flatFn_run (rest : Exp Flat .f64) (name : String) (y x : Binary64) :
    (flatFn rest name).run y x = rest.eval (flatEnv y x) := Sem.eval.flatLets rest y x

theorem flatFn_fails (rest : Exp Flat .f64) (name : String) (y x : Binary64) :
    (flatFn rest name).fails y x =
      rest.failsP (fun w => ExecFloat.Binary.ofNatBits w) (flatEnv y x) :=
  congrArg Prod.snd (Sem.both.flatLets rest y x)

/-- `s + L` if the test accepts it, else a cold call of `R`. -/
def z2CrSelIR (fm : Bool) (R : Fn2D) (cold : String) : Exp (.f64 :: .f64 :: Z2Rest) .f64 :=
  -- [v, L, s, …]
  .let_ "v" (.note (.rem "\nZiv test: accept s + L if rounding it with L scaled by 1 + 2^-9 agrees.")
      (.add64 (v# 1) (v# 0)))
  (.ite (.expect (.eq (.bits64 (maIR fm (.sub64 (v# 1) (.sub64 (v# 0) (v# 2))) (.f64 wCy) (v# 0)))
      (.bits64 (v# 0))) true)
    (v# 0) (R.cold cold (v# 17) (v# 16)))

/-- The two-stage function around `rest`, inline (`inl`) or not outside the frame. -/
def z2CrFn (W : Z2W) (K : {Γ : List Ty} → Exp (Z2Ctx Γ) (.tup [.f64, .f64])) (fm inl : Bool)
    (rest : Exp Flat .f64) (cold name : String) : Fn2D :=
  ⟨name, flatIR (z2NearIR W K (z2CrSelIR fm (flatFn rest cold) cold))
    (if inl then rest else (flatFn rest cold).cold cold (v# 8) (v# 7))⟩

/-- The test on the first stage's `s` and `L`. -/
private theorem z2CrSelIR_run (fm : Bool) (R : Fn2D) (cold : String) (s L : Binary64)
    (g j d hb la k₀ : BitVec 64) (y x : Binary64) :
    Sem.both.run (z2CrSelIR fm R cold) (.cons L (.cons s (.cons hb (.cons la (.cons g (.cons j (.cons d
        (.cons k₀ (flatEnv y x))))))))) =
      if bits64 (z2T fm s L) = bits64 (ztY s L) then (ztY s L, false) else (R.run y x, R.fails y x) := by
  unfold z2CrSelIR
  rw [Sem.both.let_ _ _ _ rfl]
  split_ifs with h
  · rw [Sem.both.iteT _ _ _ _ (by cases fm <;> rfl) (by cases fm <;> exact decide_eq_true h)]
    rfl
  · rw [Sem.both.iteF _ _ _ _ (by cases fm <;> rfl) (by cases fm <;> exact decide_eq_false h)]
    rfl

section
variable {W : Z2W} {κ : ℝ} {K : {Γ : List Ty} → Exp (Z2Ctx Γ) (.tup [.f64, .f64])} {k : Z2Ker}
  (hI : Z2Inst W κ) (hK : Z2KOK K k) (hKf : ∀ Γ, (K (Γ := Γ)).hasFail = false) (hk : Z2KerOK κ k)
  (fm inl : Bool) {S : Fn2D} {rest : Exp Flat .f64}
  (hr : ∀ y x, rest.eval (flatEnv y x) = S.run y x)
  (hrf : ∀ y x, rest.failsP (fun w => ExecFloat.Binary.ofNatBits w) (flatEnv y x) = S.fails y x)
  (cold name : String)
include hI hK hKf hk hr hrf

/-- **The program**: `S`, or the rounded value of finite nonzero operands. -/
theorem z2Cr_cases (y x : Binary64) :
    ((z2CrFn W K fm inl rest cold name).run y x = S.run y x ∧
      (z2CrFn W K fm inl rest cold name).fails y x = S.fails y x) ∨
    (Fin64 y ∧ Fin64 x ∧ val y ≠ 0 ∧ val x ≠ 0 ∧ (z2CrFn W K fm inl rest cold name).fails y x = false ∧
      Fin64 ((z2CrFn W K fm inl rest cold name).run y x) ∧
      val ((z2CrFn W K fm inl rest cold name).run y x) =
        Model.roundAt fmt (κ * atan2R (val y) (val x))) := by
  have e : ((z2CrFn W K fm inl rest cold name).run y x, (z2CrFn W K fm inl rest cold name).fails y x) =
      Sem.both.run (z2CrFn W K fm inl rest cold name).body (.cons x (.cons y .nil)) := rfl
  have hR : ((flatFn rest cold).run y x, (flatFn rest cold).fails y x) = (S.run y x, S.fails y x) := by
    rw [flatFn_run, flatFn_fails, hr, hrf]
  have hi : Sem.both.run (if inl then rest else (flatFn rest cold).cold cold (v# 8) (v# 7)) (flatEnv y x) =
      (S.run y x, S.fails y x) := by
    cases inl
    · exact hR
    · exact Prod.ext (hr y x) (hrf y x)
  rcases z2Near_cases Sem.both W hK hKf (z2CrSelIR fm (flatFn rest cold) cold)
    (if inl then rest else (flatFn rest cold).cold cold (v# 8) (v# 7)) y x with
    h | ⟨fy, fx, y0, x0, y', x', h, eA, g, j, d, hb, la, k₀, h'⟩
  · have h := (e.trans h).trans hi
    rw [Prod.mk.injEq] at h
    exact .inl h
  · replace h' := e.trans h'
    rw [z2CrSelIR_run, hR] at h'
    split_ifs at h' with hc
    · rw [Prod.mk.injEq] at h'
      obtain ⟨f1, f2⟩ := z2_test fm (z2SL_near hI hk h) hc
      rw [h'.1, h'.2, ← eA]
      exact .inr ⟨fy, fx, y0, x0, rfl, f1, f2⟩
    · rw [Prod.mk.injEq] at h'
      exact .inl h'

/-- **Correct rounding** where a run does not fail. -/
theorem z2Cr_exact {y x : Binary64}
    (hS : S.fails y x = false → Fin64 (S.run y x) ∧
      val (S.run y x) = Model.roundAt fmt (κ * atan2R (val y) (val x)))
    (hf : (z2CrFn W K fm inl rest cold name).fails y x = false) :
    Fin64 ((z2CrFn W K fm inl rest cold name).run y x) ∧ val ((z2CrFn W K fm inl rest cold name).run y x) =
      Model.roundAt fmt (κ * atan2R (val y) (val x)) := by
  rcases z2Cr_cases hI hK hKf hk fm inl hr hrf cold name y x with ⟨h1, h2⟩ | ⟨-, -, -, -, -, h⟩
  · rw [h1]; exact hS (by rw [← h2]; exact hf)
  · exact h

theorem z2Cr_nofail (hS : ∀ y x, S.fails y x = false) (y x : Binary64) :
    (z2CrFn W K fm inl rest cold name).fails y x = false := by
  rcases z2Cr_cases hI hK hKf hk fm inl hr hrf cold name y x with ⟨-, h⟩ | ⟨-, -, -, -, h, -⟩
  · rw [h]; exact hS y x
  · exact h

/-- **Zeros, infinities and NaN** take `S`. -/
theorem z2Cr_ends {A : A2Words}
    (hS : A2Ends ExecFloat.Binary.isNaN ExecFloat.Binary.isFinite F64.val ExecFloat.Binary.toNatBits
      ExecFloat.Binary.ofNatBits A S.run) :
    A2Ends ExecFloat.Binary.isNaN ExecFloat.Binary.isFinite F64.val ExecFloat.Binary.toNatBits
      ExecFloat.Binary.ofNatBits A (z2CrFn W K fm inl rest cold name).run := by
  refine A2Ends.congr (fun x hx => Bool.eq_false_iff.2 (sp64_nan_not_fin hx)) (fun y x h => ?_) hS
  rcases z2Cr_cases hI hK hKf hk fm inl hr hrf cold name y x with ⟨h1, -⟩ | ⟨fy, fx, y0, x0, -⟩
  · exact h1
  · rcases h with h | h | h | h
    · exact absurd fy (by unfold Fin64; rw [h]; decide)
    · exact absurd fx (by unfold Fin64; rw [h]; decide)
    · exact absurd h y0
    · exact absurd h x0

end

end Mathri.Atan2
