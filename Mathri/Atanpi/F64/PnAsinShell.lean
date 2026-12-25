/-
The shell of the binary64 `asinpi` pN programs around a core `K` on `a = |x|` (`aspGF`), the
program `asp64IRk` of it, and the promise (`aspGF_spec`): a core within `2^p` ulp of `asinpi a` on
`2^-26 ≤ a < 1` gives the whole function within `2^p` ulp, `2 ≤ p`. The special inputs are those of
`asinpi_p0` (`Mathri.Atanpi.asp64F`): `|x| < 2^-26` gives `RN(x/RN(π))` (`pn_tinypi`), `±1` give
`±1/2`, every other input NaN.

`asinpiCoreOK_mul`: a core of `asin` within `2^p` ulp (`Mathri.Atan.AsinCoreOK`) times `RN(1/π)`
is a core of `asinpi` within `2^(p+1)` ulp.
-/
module

public import Mathri.Atanpi.F64.PnShell
public import Mathri.Atanpi.F64.Fn
public import Mathri.Atanpi.Spec64
public import Mathri.Atan.F64.PnShell
public import Mathri.Atan.F64.FnEval
import Mathri.Atanpi.F64.PnMul
import Mathri.Atanpi.F64.P0.Spec
import Mathri.Atanpi.F64.P0.AsinSpec
import Mathri.Atan.F64.SpecReal
import Mathri.Atan.F64.SpecWord
import Mathri.F64.Word
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Atanpi

open Mathri.Atan Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
  _root_.Real

set_option exponentiation.threshold 2000

/-! ## The model and the program -/

/-- `asinpi` around the core `K` on `a = |x|`, `2^-26 ≤ a < 1`. -/
def aspGF (K : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if (absW x).toNat < wOne64 then
    if (absW x).toNat < 0x3e50000000000000 then x / d64 wPIh
    else a64Sgn (K (d64 (absW x).toNat)) x
  else if (absW x).toNat < wOne64 + 1 then a64Sgn (d64 wHalf64) x
  else d64 wNaN64

/-- `asinpi` around the function `K` on `a = |x|`. -/
def asp64IRk (K : (Γ : List Ty) → Exp (.f64 :: Γ) .f64) : Exp [.f64] .f64 :=
  .let_ "ux" (.note (.rem "asinpi(x) = asin(x)/pi: special cases, else the core on |x|.")
      (.bits64 (v# 0)))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word 0x3ff0000000000000#64))
    (.ite (.note (.rem "|x| < 2^-26: x/pi.") (.ult (v# 0) (.word 0x3e50000000000000#64)))
      (.div64 (v# 2) (.f64 wPIh))
      (a64SgnIR (.let_ "a" (.ofBits64 (v# 0)) (K _)) (v# 1)))
    (.ite (.note (.rem "+-1 gives +-1/2; |x| > 1 and NaN give NaN.")
        (.ult (v# 0) (.word 0x3ff0000000000001#64))) (a64SgnIR (.f64 wHalf64) (v# 1))
      (.flag .invalid (v# 2) (.ofBits64 (.word 0x7ff8000000000000#64))))))

section
variable (pool : Nat → Binary32)

/-- Take the true arm of the `ite` at the head of the left side. -/
local macro "iteT " h:term : tactic =>
  `(tactic| (refine (a64ite_T _ ?_).trans ?_; exact decide_eq_true $h))

/-- Take the false arm of the `ite` at the head of the left side. -/
local macro "iteF " h:term : tactic =>
  `(tactic| (refine (a64ite_F _ ?_).trans ?_; exact decide_eq_false $h))

theorem asp64IRk_evalG {K : (Γ : List Ty) → Exp (.f64 :: Γ) .f64} {k : Binary64 → Binary64}
    (hK : ∀ (Γ : List Ty) (a : Binary64) (ρ : Env Γ), (K Γ).evalP pool (.cons a ρ) = k a)
    (x : Binary64) : (asp64IRk K).evalP pool (.cons x .nil) = aspGF k x := by
  unfold asp64IRk aspGF
  rw [a64let_eval, a64let_eval]
  by_cases h1 : (absW x).toNat < wOne64
  · iteT h1; rw [ite_eq_left h1]
    by_cases h3 : (absW x).toNat < 0x3e50000000000000
    · iteT h3; rw [ite_eq_left h3]; rfl
    · iteF h3; rw [ite_eq_right h3]
      change ExecFloat.Binary.ofNatBits (bits64 ((K _).evalP pool (.cons _ _)) ^^^ _).toNat = _
      rw [hK]; rfl
  · iteF h1; rw [ite_eq_right h1]
    by_cases h2 : (absW x).toNat < wOne64 + 1
    · iteT h2; rw [ite_eq_left h2]; rfl
    · iteF h2; rw [ite_eq_right h2]; rfl

end

/-! ## The promise -/

/-- What a core of `asinpi` promises: on the word `w` of `a = |x|`, `2^-26 ≤ a < 1`, within `2^p`
ulp of `asinpi a`. -/
def AsinpiCoreOK (K : Binary64 → Binary64) (p : ℤ) : Prop :=
  ∀ (a : Binary64) (w : ℕ), Fin64 a → ExecFloat.Binary.toNatBits a = w → 0x3e50000000000000 ≤ w →
    w < wOne64 → val a = wordAbs w →
    Fin64 (K a) ∧ |val (K a) - asinpiR (val a)| ≤ 2 ^ p * ulp (asinpiR (val a))

/-- **The core of `asinpi`** from one of `asin` within `2^p` ulp: within `2^(p+1)` ulp. -/
theorem asinpiCoreOK_mul {K : Binary64 → Binary64} {p : ℤ} (hp2 : 2 ≤ p) (hp40 : p ≤ 40)
    (hK : AsinCoreOK K p) : AsinpiCoreOK (fun a => K a * d64 wIPh) (p + 1) := by
  intro a w fa ta h0 h1 va
  obtain ⟨fk, hk⟩ := hK a w fa ta h0 h1 va
  have ha0 : 1 / 2 ^ 26 ≤ val a := by
    rw [va, ← sp64_wa_as]; exact sp64_le (by norm_num) h0
  have ha1 : val a < 1 := by rw [va, ← sp64_wa_one]; exact sp64_lt (by omega) h1
  have hT0 : 0 < Real.arcsin (val a) := Real.arcsin_pos.2 (lt_of_lt_of_le (by norm_num) ha0)
  have hT2 : Real.arcsin (val a) ≤ 4 := by
    linarith only [Real.arcsin_le_pi_div_two (val a), Real.pi_lt_four]
  exact pn_mulpi hp2 hp40 fk hT0 hT2 hk

/-- `asinpi` off its domain, on `±0` and `±1`. -/
private theorem aspGF_ends (K : Binary64 → Binary64) : AsinpiEnds64 (aspGF K) := by
  refine ⟨fun x hx => ?_, fun x hx h0 => ?_, ?_, ?_⟩
  · unfold aspGF; rw [sp64_absW]
    have h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wOne64 + 1 := fun h => hx (sp64_dom h)
    have h0 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wOne64 := fun h => h1 (by omega)
    rw [ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_right_of_eq_false _ _ (eq_false h1)]
    exact sp64_isNaN_nan
  · have h := sp64_zero hx h0
    have hw := toNatBits_lt64 x
    unfold aspGF; rw [sp64_absW, h]; norm_num
    rcases (by omega : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 2 ^ 63) with e | e <;>
      rw [← ExecFloat.Binary.ofNatBits_toNatBits x, e] <;> decide +kernel
  · have e : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) =
        0x3ff0000000000000 := toNatBits_ofNatBits_lt _ (by norm_num)
    unfold aspGF; rw [sp64_absW, e, ite_eq_right (by unfold wOne64; norm_num),
      ite_eq_left (by unfold wOne64; norm_num)]
    decide +kernel
  · have e : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits 0xbff0000000000000 : Binary64) =
        0xbff0000000000000 := toNatBits_ofNatBits_lt _ (by norm_num)
    unfold aspGF; rw [sp64_absW, e, ite_eq_right (by unfold wOne64; norm_num),
      ite_eq_left (by unfold wOne64; norm_num)]
    decide +kernel

/-- **`asinpi` around a core within `2^p` ulp** is within `2^p` ulp, `2 ≤ p`. -/
theorem aspGF_spec {K : Binary64 → Binary64} {p : ℤ} (hp : 2 ≤ p) (hK : AsinpiCoreOK K p) :
    AsinpiSpec64 (aspGF K) p := by
  refine ⟨fun x hx hx1 => ?_, aspGF_ends K⟩
  have h4 : (4 : ℝ) ≤ 2 ^ p := by
    have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hp
    rwa [show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num] at this
  unfold aspGF; rw [sp64_absW]
  split_ifs with h1 h2 h3
  · have hb := sp64_abs_le_of hx (c := 0x3e50000000000000) (by norm_num) h2
    rw [sp64_wa_as, max_eq_left (by norm_num)] at hb
    obtain ⟨fd, hd⟩ := pn_tinypi hx (hb.trans (by norm_num)) (sp64_asin_tiny hb)
    refine ⟨fd, hd.trans ?_⟩
    exact mul_le_mul_of_nonneg_right h4 (by
      obtain ⟨c, -, hc, -⟩ := ulp_spec (Real.arcsin (val x) / π)
      change 0 ≤ ulp _; rw [hc]; positivity)
  · have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    obtain ⟨fa, ta, va, -⟩ := sp64_abs hx hn
    rw [sp64_absW] at fa ta va
    have hm := hK _ _ fa ta (by omega) h1 va
    rw [va] at hm
    exact pn_odd asinpiR_neg hx hn hm.1 hm.2
  · have he : ExecFloat.Binary.toNatBits x % 2 ^ 63 = wOne64 := by omega
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wOne64 at he; omega
    refine pn_odd asinpiR_neg hx hn half_word.1 ?_
    rw [he, sp64_wa_one, half_word.2]
    unfold asinpiR
    rw [arcsin_one, show π / 2 / π = 1 / 2 by field_simp, sub_self, abs_zero]
    exact mul_nonneg (zpow_nonneg (by norm_num) _) (ulp_ge _ |>.trans' (by positivity))
  · exfalso
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wOne64 at h1; omega
    obtain ⟨-, -, -, hv⟩ := sp64_abs hx hn
    have := sp64_le (a := wOne64 + 1) (by unfold wOne64; norm_num) (not_lt.1 h3)
    rw [sp64_wa_one1, ← hv] at this
    exact absurd (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 1 + 1 / 2 ^ 52) this) (not_lt.2 hx1)

end Mathri.Atanpi
