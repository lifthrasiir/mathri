/-
`hypotf` within 2 ulp: `√(x·x + y·y)` in binary32, without FMA, on `|x|, |y| < 2^63` and
`x² + y² ≥ 2^-90`; elsewhere the program of `hypotf_cr` without FMA, called cold.

The three roundings below the root give `r = S·(1 + e)²`, `|e| ≤ u`, so `√r` is within `u·h ≤ ulp(h)` of
`h = √S` (`Mathri.Hypot.sqrt_sum_real`), and rounds to within `2·ulp(h)` (`Mathri.F32.rn_two`).
-/
module

public import Mathri.Hypot.F32.CR.Spec
public import Mathri.Hypot.F32.CR.Fn
public import Mathri.Hypot.Promise
import Mathri.Hypot.SumReal
import Mathri.F32.Tight
import Mathri.F32.EFT
import Mathri.F32.Bits
import Mathri.F32.Cmp
import Mathri.F32.Sign

@[expose] public section

namespace Mathri.Hypot.F32

open Mathri.IR Mathri.Hypot Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `RN(RN(x²) + RN(y²))`. -/
def sR (x y : Binary32) : Binary32 := x * x + y * y

/-- The words of `|x|` and `|y|` are below that of `2^63`, tested at once by the top bit: no square
overflows, which would raise an undeserved flag. -/
def sGate (x y : Binary32) : Bool :=
  decide ((wAbs x + 0x20800000#32 ||| wAbs y + 0x20800000#32).toNat < (0x80000000#32).toNat)

/-- The word of `r` is that of a number from `2^-90` up. -/
def sRange (r : Binary32) : Prop :=
  (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits r) - 0x12800000#32).toNat < (0x6d000000#32).toNat

instance (r : Binary32) : Decidable (sRange r) := inferInstanceAs (Decidable (_ < _))

/-- The model. -/
def hypotfP1 (x y : Binary32) : Binary32 :=
  if sGate x y then if sRange (sR x y) then ExecFloat.Binary.sqrt (sR x y) else hypotfCR x y
  else hypotfCR x y

/-- The cold call. -/
def crSlowIR {Γ : List Ty} (x y : Exp Γ .f32) : Exp Γ .f32 :=
  .call (ps := [.f32, .f32]) "hypotf_cr_slow" .cold (hShellIR crKerIR) (.tcons x (.tcons y .tnil))

/-- The program past the test of the arguments. -/
def p1BodyIR : Exp [.f32, .f32] .f32 :=
  -- r: [r, y, x]
  .let_ (.add (.mul (v# 1) (v# 1)) (.mul (v# 0) (v# 0)))
  (.ite (.expect (.ult (.isub (.bits (v# 0)) (.word 0x12800000#32)) (.word 0x6d000000#32)) true)
    (.sqrt (v# 0)) (crSlowIR (v# 2) (v# 1)))

/-- One side of `sGate`. -/
def sGateIR {Γ : List Ty} (x : Exp Γ .f32) : Exp Γ .u32 :=
  .iadd (.and (.bits x) (.word 0x7fffffff#32)) (.word 0x20800000#32)

private theorem slow_eval (x y : Binary32) :
    (hShellIR crKerIR).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      hypotfCR x y := hShellIR_run crKerIR_eval x y

private theorem crSlowIR_eval {Γ : List Ty} (x y : Exp Γ .f32) (ρ : Env Γ) :
    (crSlowIR x y).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      hypotfCR (x.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
        (y.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) := by
  unfold crSlowIR
  simp only [Exp.evalP, Env.pushT]
  exact slow_eval _ _

private theorem p1Body_eval (x y : Binary32) :
    p1BodyIR.eval (.cons y (.cons x .nil)) =
      if sRange (sR x y) then ExecFloat.Binary.sqrt (sR x y) else hypotfCR x y := by
  unfold Exp.eval p1BodyIR
  simp only [Exp.evalP, Env.get, crSlowIR_eval, decide_eq_true_eq]
  rfl

private theorem gate_eval (b c : Exp [.f32, .f32] .f32) (x y : Binary32) :
    (Exp.ite (.expect (.ult (.or (sGateIR (v# 1)) (sGateIR (v# 0))) (.word 0x80000000#32)) true)
      b c).eval (.cons y (.cons x .nil)) =
      if sGate x y then b.eval (.cons y (.cons x .nil)) else c.eval (.cons y (.cons x .nil)) := rfl

private theorem crSlow_eval (x y : Binary32) :
    (crSlowIR (v# 1) (v# 0) : Exp [.f32, .f32] .f32).eval (.cons y (.cons x .nil)) =
      hypotfCR x y := crSlowIR_eval (v# 1) (v# 0) (.cons y (.cons x .nil))

/-- The program after its name. -/
def p1IR : Exp [.f32, .f32] .f32 :=
  .ite (.expect (.ult (.or (sGateIR (v# 1)) (sGateIR (v# 0))) (.word 0x80000000#32)) true)
    p1BodyIR (crSlowIR (v# 1) (v# 0))

/-- The program. -/
def p1Fn (name : String) : Fn2 := ⟨name, p1IR⟩

theorem p1Fn_run (name : String) (x y : Binary32) : (p1Fn name).run x y = hypotfP1 x y := by
  have e : (p1Fn name).body = p1IR := rfl
  rw [Fn2.run, e]
  unfold p1IR hypotfP1
  rw [gate_eval, p1Body_eval, crSlow_eval]

/-- **The kernel** is within 2 ulp on the range. -/
theorem p1_ker {x y : Binary32} (h : sRange (sR x y)) :
    Fin32 x ∧ Fin32 y ∧ 0 < norm (val x) (val y) ∧ Fin32 (ExecFloat.Binary.sqrt (sR x y)) ∧
      |val (ExecFloat.Binary.sqrt (sR x y)) - norm (val x) (val y)| ≤
        2 ^ (1 : ℤ) * ulp (norm (val x) (val y)) := by
  -- the range
  have hw := bits32_lt (sR x y)
  unfold sRange at h
  rw [BitVec.toNat_sub, show (0x12800000#32).toNat = 37 * 2 ^ 23 from rfl,
    show (0x6d000000#32).toNat = 218 * 2 ^ 23 from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw] at h
  set n := ExecFloat.Binary.toNatBits (sR x y) with hn
  have n1 : 37 * 2 ^ 23 ≤ n ∧ n < 255 * 2 ^ 23 := by omega
  have fr : Fin32 (sR x y) := (fin_iff_word _).2 (by omega)
  have r1 : (2 : ℝ) ^ (-90 : ℤ) ≤ val (sR x y) := by
    have h0 := (val_word_sign _ fr).1 (by omega)
    have hc := word_cmp32 fr (c := 37 * 2 ^ 23) (by norm_num)
    rw [abs_of_nonneg h0, ← hn, Nat.mod_eq_of_lt (by omega : n < 2 ^ 31)] at hc
    have w1 : wordAbs32 (37 * 2 ^ 23) = 2 ^ (-90 : ℤ) := by unfold wordAbs32; norm_num
    rw [← w1]
    rcases n1.1.eq_or_lt with e | e
    · exact (hc.2.1 e.symm).ge
    · exact (hc.2.2 e).le
  -- the operations
  have hfin : Fin32 x ∧ Fin32 y ∧ Fin32 (x * x) ∧ Fin32 (y * y) := by
    have fr' := fr
    unfold sR Fin32 ExecFloat.Binary.isFinite at fr'
    rw [ExecFloat.Binary.toModel_hAdd] at fr'
    have h1 := Model.isFinite_of_isFinite_add fmt_ieee fr'
    have h2 := h1.1
    have h3 := h1.2
    rw [ExecFloat.Binary.toModel_hMul] at h2 h3
    exact ⟨(Model.isFinite_of_isFinite_mul fmt_ieee h2).1,
      (Model.isFinite_of_isFinite_mul fmt_ieee h3).1, h1.1, h1.2⟩
  obtain ⟨fx, fy, f1, f2⟩ := hfin
  have hA : 0 ≤ val x ^ 2 := sq_nonneg _
  have hB : 0 ≤ val y ^ 2 := sq_nonneg _
  have v1 : val (x * x) = Model.roundAt fmt (val x ^ 2) := by rw [mul_val f1, sq]
  have v2 : val (y * y) = Model.roundAt fmt (val y ^ 2) := by rw [mul_val f2, sq]
  have vr : val (sR x y) = Model.roundAt fmt (val (x * x) + val (y * y)) := add_val fr
  have e1 := round_err (val x ^ 2)
  have e2 := round_err (val y ^ 2)
  have hu24 : u = 1 / 2 ^ 24 := by rw [u_eq]; norm_num
  rw [← v1, abs_of_nonneg hA, hu24] at e1
  rw [← v2, abs_of_nonneg hB, hu24] at e2
  have z0 : ∀ {v : ℝ}, 0 ≤ v → 0 ≤ Model.roundAt fmt v := fun hv => by
    have := Model.roundAt_mono fmt hv
    rwa [show Model.roundAt fmt 0 = 0 from roundAt_of_onGrid onGrid_zero] at this
  have p1 : 0 ≤ val (x * x) := v1 ▸ z0 hA
  have p2 : 0 ≤ val (y * y) := v2 ▸ z0 hB
  have hR0 : 0 < val (sR x y) := (two_zpow_pos _).trans_le r1
  have hz : (2 : ℝ) ^ (-125 : ℤ) ≤ |val (x * x) + val (y * y)| := by
    rw [abs_of_nonneg (add_nonneg p1 p2)]
    by_contra hc
    have g : OnGrid ((2 : ℝ) ^ (-125 : ℤ)) := ⟨1, -125, by norm_num, by norm_num, by norm_num⟩
    have h1 := Model.roundAt_mono fmt (not_le.1 hc).le
    rw [← vr, roundAt_of_onGrid g] at h1
    exact absurd (r1.trans h1) (not_le.2 (zpow_lt_zpow_right₀ (by norm_num) (by norm_num)))
  have e3 := rn_tight hz
  rw [← vr] at e3
  have fT : Fin32 (ExecFloat.Binary.sqrt (sR x y)) := sqrt_fin fr hR0.le
  have vT := sqrt_val fr hR0.le
  have hη0 : 0 ≤ η := (two_zpow_pos _).le
  have hη1 : 0 < η := two_zpow_pos _
  have hηr : η * 2 ^ 60 ≤ 2 ^ (-90 : ℤ) := by rw [η_eq]; norm_num
  have e3' := (abs_le.1 e3).2
  rw [abs_of_nonneg (add_nonneg p1 p2)] at e3 e3'
  have hS : 8 * η ≤ 1 / 2 ^ 24 * (1 / 2 ^ 24) * (val x ^ 2 + val y ^ 2) := by
    have e1' := (abs_le.1 e1).2
    have e2' := (abs_le.1 e2).2
    generalize (2 : ℝ) ^ (-90 : ℤ) = q at r1 hηr
    generalize η = e at *
    have k : q ≤ 2 * (val x ^ 2 + val y ^ 2) + 4 * e := by
      linarith only [r1, e1', e2', e3', hη0, hA, hB]
    linarith only [k, hηr, hη0, hA, hB]
  have key := sqrt_sum_real hA hB (by norm_num) (by norm_num) hη0 e1 e2 (by
    rw [abs_of_nonneg (add_nonneg p1 p2)]
    refine e3.trans (le_of_eq ?_)
    congr 1; norm_num) hS
  have hS0 : 0 < val x ^ 2 + val y ^ 2 := by
    by_contra hc
    have h0 : val x ^ 2 + val y ^ 2 = 0 := le_antisymm (not_lt.1 hc) (add_nonneg hA hB)
    rw [h0, mul_zero] at hS
    generalize η = e at *
    linarith only [hS, hη1]
  have hh : 0 < norm (val x) (val y) := Real.sqrt_pos.2 hS0
  refine ⟨fx, fy, hh, fT, ?_⟩
  change |_ - norm (val x) (val y)| ≤ _ * norm (val x) (val y) at key
  have hu := ulp_ge (norm (val x) (val y))
  rw [abs_of_pos hh, show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at hu
  rw [vT, zpow_one]
  exact rn_two (key.trans hu)

/-- `hypotf_cr` is within 2 ulp. -/
private theorem hypotfCR_p1 : HypotSpec32 hypotfCR 1 := by
  obtain ⟨h1, h2, h3⟩ := hypotfCR_spec
  refine ⟨fun x y hx hy => ?_, h3⟩
  by_cases hl : norm (val x) (val y) < ovf32
  · exact .inl (F32.close_of_rn (h1 x y hx hy hl) (by norm_num))
  · have hl := not_lt.1 hl
    refine .inr ⟨h2 x y hx hy hl, ?_⟩
    have := mul_nonneg (zpow_pos (by norm_num : (0 : ℝ) < 2) 1).le
      (ulp32_nonneg (norm (val x) (val y)))
    linarith only [this, hl, max32_lt_ovf32]

/-- **`hypotf` within 2 ulp**, with no axiom. -/
theorem p1Fn_spec (name : String) : HypotSpec32 (p1Fn name).run 1 := by
  rw [show (p1Fn name).run = hypotfP1 from funext₂ (p1Fn_run name)]
  obtain ⟨h1, h2, h3, h4⟩ := hypotfCR_p1
  have off : ∀ {x y : Binary32}, ¬ sRange (sR x y) → hypotfP1 x y = hypotfCR x y := fun h => by
    unfold hypotfP1; rw [ite_eq_right h, ite_self]
  have nan : ∀ {x : Binary32}, IsInf32 x → ¬ Fin32 x := by
    rintro x (h | h) <;> subst h <;> decide
  have nnan : ∀ {x : Binary32}, ExecFloat.Binary.isNaN x = true → ¬ Fin32 x := fun {x} hx h => by
    have h1 := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
    exact Bool.false_ne_true (h1.symm.trans h)
  refine ⟨fun x y fx fy => ?_, fun x y h => ?_, fun x y h h' => ?_, fun x y fx fy hx hy => ?_⟩
  · unfold hypotfP1
    split_ifs with hg hr
    · obtain ⟨-, -, -, f, e⟩ := p1_ker hr
      exact .inl ⟨f, e⟩
    · exact h1 x y fx fy
    · exact h1 x y fx fy
  · rw [off fun hr => ?_]
    · exact h2 x y h
    · rcases h with h | h
      · exact nan h (p1_ker hr).1
      · exact nan h (p1_ker hr).2.1
  · rw [off fun hr => ?_]
    · exact h3 x y h h'
    · rcases h with h | h
      · exact nnan h (p1_ker hr).1
      · exact nnan h (p1_ker hr).2.1
  · rw [off fun hr => ?_]
    · exact h4 x y fx fy hx hy
    · have := (p1_ker hr).2.2.1
      rw [hx, hy] at this
      simp [norm] at this

end Mathri.Hypot.F32
