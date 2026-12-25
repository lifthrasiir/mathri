/-
The binary64 `atan2pi` pN programs around a polynomial evaluation `pe` (`pnAtan2piF`): the shell of
`atan2pi_p0` (`Mathri.Atanpi.atan2pG`, with the clamps `1/2` and `1`) around the general case of
the `atan2` pN program (`Mathri.Atan2.a2TailPn`) with its result times `RN(1/π)`:

* the tail: `RN(a2TailPn(A, B)·RN(1/π))`;
* the tiny branch (`|y/x| ≤ 2^-55`, `x > 0`): `RN(RN(a/b)·RN(1/π))`.

`atan2piG_close`: a tail of `atan2` within `2^p` ulp (`Mathri.Atan2.TailClose`) gives `atan2pi`
within `2^(p+1)` ulp, `2 ≤ p ≤ 40` (`pn_mulpi`); `pnAtan2piF_spec` for the pN tail. The special
values are those of the shell, as in `atan2pi_p0`.
-/
module

public import Mathri.Atanpi.F64.Atan2ShellSpec
public import Mathri.Atanpi.F64.PnMul
public import Mathri.Atan2.F64.PnSpec
import Mathri.Atan.F64.PnShell
public import Mathri.Atanpi.Atan2Spec64
import Mathri.Atanpi.F64.P0.Atan2Spec
import Mathri.Atan.F64.SpecKer
import Mathri.F64.Exact
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Atan (AtanPolyOK pnAtanD pn_ulp_le sp64_faith)
open Mathri.Atan2 (a2F a2G a2GenK a2Gen_cases a2TailPn a2TailPnIR a2TailPn_ok a2TailPn_close
  a2DivIR TailClose atan_tiny54 Tail64Ctx Tiny64Ctx Tail64OK Tiny64OK)

set_option exponentiation.threshold 2000

/-- The tail of `atan2pi`: the tail of `atan2` times `RN(1/π)`. -/
def a2pTailPn (tF : Binary64 → Binary64 → Bool → Bool → Binary64) (A B : Binary64)
    (xpos inv : Bool) : Binary64 := tF A B xpos inv * d64 wIPh

/-- The tiny branch of `atan2pi`: `RN(RN(a/b)·RN(1/π))`. -/
def a2pTinyPn (a b : Binary64) : Binary64 := a / b * d64 wIPh

/-- **`atan2pi` within `2^(p+1)` ulp** for a tail of `atan2` within `2^p` ulp, `2 ≤ p ≤ 40`, with
no axiom. -/
theorem atan2piG_close {tF : Binary64 → Binary64 → Bool → Bool → Binary64} {p : ℤ} (hp : 2 ≤ p)
    (hp40 : p ≤ 40) (hT : TailClose tF p) :
    Atan2piSpec64 (atan2pG (a2GenK a2pK a2pTinyPn (a2pTailPn tF))) (p + 1) := by
  refine ⟨fun y x hy hx hy0 hx0 => ?_, atan2pG_ends _⟩
  obtain ⟨a, b, xpos, inv, fa, fb, ha, hab, -, -, hF, hout⟩ :=
    a2Gen_cases a2pK a2pTinyPn (a2pTailPn tF) hy hx hy0 hx0
  have hb : 0 < val b := ha.trans_le hab
  have hQ0 : 0 ≤ val a / val b := div_nonneg ha.le hb.le
  have hp1 : (0 : ℤ) ≤ p + 1 := by omega
  obtain ⟨r, fr, er, hg⟩ : ∃ r : Binary64, Fin64 r ∧
      |val r - a2F (val y) (val x) / Real.pi| ≤ 2 ^ (p + 1) * ulp (a2F (val y) (val x) / Real.pi) ∧
      a2GenK a2pK a2pTinyPn (a2pTailPn tF) (bits64 x) (bits64 x &&& 0x7fffffffffffffff#64)
        (bits64 y &&& 0x7fffffffffffffff#64) = r := by
    rw [hF]
    rcases hout with ⟨hxp, hinv, hQ, hbm, hr⟩ | ⟨himp, hQ, hr⟩ |
        ⟨A, B, fA, fB, hB1, hB2, hAB, hQ, hq, hr⟩
    · subst hxp hinv
      have hQ' := hQ.trans (by norm_num : (1 : ℝ) / 2 ^ 55 ≤ 1 / 2 ^ 54)
      have hQ1 : |val a / val b| ≤ 2 ^ (1023 : ℤ) := by
        rw [abs_of_nonneg hQ0]
        exact hQ'.trans (by
          rw [show (1 : ℝ) / 2 ^ 54 = 2 ^ (-54 : ℤ) by norm_num]
          exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
      have fq := div_fin fa fb hb.ne' hQ1
      have hQp : 0 < val a / val b := div_pos ha hb
      have hT0 : 0 < Real.arctan (val a / val b) := Real.arctan_pos.2 hQp
      have hT4 : Real.arctan (val a / val b) ≤ 4 :=
        ((Real.arctan_le_self hQ0).trans hQ).trans (by norm_num)
      have e1 : |val (a / b) - Real.arctan (val a / val b)| ≤ 2 ^ (2 : ℤ) * ulp (Real.arctan (val a / val b)) := by
        rw [div_val fb fq]
        refine (sp64_faith (Real.arctan_nonneg.2 hQ0) (atan_tiny54 hQ0 hQ')).trans ?_
        have hu : 0 ≤ ulp (Real.arctan (val a / val b)) := by
          have := ulp_ge (Real.arctan (val a / val b))
          have h2 : 0 ≤ (2 : ℝ) ^ (-53 : ℤ) * |Real.arctan (val a / val b)| := by positivity
          linarith only [this, h2]
        nlinarith only [hu]
      obtain ⟨f, e⟩ := pn_mulpi (p := 2) (by norm_num) (by norm_num) fq hT0 hT4 e1
      refine ⟨_, f, ?_, hr⟩
      simp only [a2G, ite_true, Bool.false_eq_true, ite_false]
      refine e.trans (mul_le_mul_of_nonneg_right ?_ (by
        have := ulp_ge (Real.arctan (val a / val b) / Real.pi)
        have h2 : 0 ≤ (2 : ℝ) ^ (-53 : ℤ) * |Real.arctan (val a / val b) / Real.pi| := by positivity
        linarith only [this, h2]))
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    · obtain ⟨f, e⟩ := clampP xpos inv himp (Real.arctan_nonneg.2 hQ0)
        ((Real.arctan_le_self hQ0).trans hQ)
      exact ⟨_, f, pn_ulp_le hp1 e, hr⟩
    · have hBp : 0 < val B := by linarith only [hB1]
      have hQ1 : val A / val B ≤ 1 := (div_le_one hBp).2 hAB
      obtain ⟨T0, T1⟩ := tail_T xpos inv hQ hQ1
      obtain ⟨fk, ek⟩ := hT A B xpos inv fA fB hB1 hB2 hAB hQ.le
      obtain ⟨f, e⟩ := pn_mulpi hp hp40 fk (lt_of_lt_of_le (by positivity) T0)
        (T1.trans (by norm_num)) ek
      rw [hq] at e
      exact ⟨_, f, e, hr⟩
  obtain ⟨f, e, hu⟩ := shellP_close _ hy hx hy0 hx0 fr hg er
  refine ⟨f, ?_⟩
  rw [hu]; exact e

/-- The atan2 pN tail times `RN(1/π)`, as a model. -/
def pnAtan2piF (pe : Binary64 → Binary64) : Binary64 → Binary64 → Binary64 :=
  atan2pG (a2GenK a2pK a2pTinyPn (a2pTailPn (a2TailPn pe)))

/-- **`atan2pi` for the pN tail** within `2^(p+1)` ulp, `2 ≤ p ≤ 40`. -/
theorem pnAtan2piF_spec {pe : Binary64 → Binary64} {P : ℝ → ℝ} {ε L EP MP : ℝ} {p : ℤ}
    (ok : AtanPolyOK pe P ε L EP MP) (hp : 2 ≤ p) (hp40 : p ≤ 40)
    (hD : pnAtanD ε L EP MP ≤ 1 / 2 ^ 21)
    (hlo : 135 / 100 * (pnAtanD ε L EP MP + 1 / 2 ^ 53 + 1 / 2 ^ 70) + 1 / 2 ^ 52 ≤ 2 ^ p / 2 ^ 53)
    (hhi : (pnAtanD ε L EP MP + 1 / 2 ^ 52) + (2 + (pnAtanD ε L EP MP + 1 / 2 ^ 52)) / 2 ^ 53 +
      1 / 2 ^ 200 ≤ 2 ^ p / 2 ^ 53) :
    Atan2piSpec64 (pnAtan2piF pe) (p + 1) :=
  atan2piG_close hp hp40 (a2TailPn_close ok (by omega) hD hlo hhi)

/-! ## The program -/

/-- The tiny branch, in the context `[word(b), word(a), b, a, …]`: `RN(RN(a/b)·RN(1/π))`, raising
underflow when the quotient is subnormal. -/
def a2pTinyPnIR {Γ : List Ty} : Exp (Tiny64Ctx Γ) .f64 :=
  .let_ "r" (.note (.rem "Tiny quotient |y/x| <= 2^-55, x > 0: (a/b)/pi.")
      (.mul64 (.div64 (v# 3) (v# 2)) (.f64 wIPh))) (.flag .underflow (v# 0) (v# 0))

theorem a2pTinyPnIR_ok (pool : Nat → Binary32) : Tiny64OK pool a2pTinyPnIR a2pTinyPn :=
  fun _ _ _ => rfl

/-- The tail, in the context `[A, B, xpos, inv, |y|, x, …]`: the tail of `atan2` times `RN(1/π)`;
the tail of `atan` a call `name`, the polynomial a call `pname`. -/
def a2pTailPnIR (name pname : String) (pB : Exp [.f64] .f64) {Γ : List Ty} :
    Exp (Tail64Ctx Γ) .f64 :=
  .note (.rem "The polynomial tail of atan2, times 1/pi.")
    (.mul64 (a2TailPnIR name pname pB) (.f64 wIPh))

theorem a2pTailPnIR_ok {name pname : String} {pB : Exp [.f64] .f64} {pe : Binary64 → Binary64}
    (hp : ∀ (pool : Nat → Binary32) w, pB.evalP pool (.cons w .nil) = pe w)
    (pool : Nat → Binary32) : Tail64OK pool (a2pTailPnIR name pname pB) (a2pTailPn (a2TailPn pe)) := by
  intro Γ' a b xp iv yv xv ρ
  change Exp.evalP _ (a2TailPnIR name pname pB) _ * _ = _
  rw [a2TailPn_ok hp pool (Γ' := Γ') a b xp iv yv xv ρ]; rfl

/-- `atan2pi`, the program. -/
def pnAtan2piFn (name tail pname : String) (pB : Exp [.f64] .f64) : Fn2D :=
  atan2pFn a2pTinyPnIR (a2pTailPnIR tail pname pB) name

theorem pnAtan2piFn_run {name tail pname : String} {pB : Exp [.f64] .f64}
    {pe : Binary64 → Binary64}
    (hp : ∀ (pool : Nat → Binary32) w, pB.evalP pool (.cons w .nil) = pe w) (y x : Binary64) :
    (pnAtan2piFn name tail pname pB).run y x = pnAtan2piF pe y x :=
  atan2pFn_run (a2pTinyPnIR_ok _) (a2pTailPnIR_ok hp _) name y x

end Mathri.Atanpi
