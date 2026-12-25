/-
The shell of the binary64 `atanpi` pN programs around a core `K` on `a = |x|` (`atpGF`), the
program `atp64IRk` of it, and the promise (`atpGF_spec`): a core within `2^p` ulp of `atanpi a` on
`2^-27 ≤ a < 2^54` gives the whole function within `2^p` ulp, `2 ≤ p`. The special inputs are those
of `atanpi_p0` (`Mathri.Atanpi.atp64F`): NaN, `±∞` (`±1/2`), `±0`, tiny inputs (`RN(x/RN(π))`,
here below `2^-27`, `pn_tinypi`) and huge ones (`±1/2`).

`atanpiCoreOK_mul`: the product by `1/π` (`pn_mulpi`) turns a core of `atan` within `2^p` ulp
(`Mathri.Atan.AtanCoreOK`) into a core of `atanpi` within `2^(p+1)` ulp.
-/
module

public import Mathri.Atanpi.F64.PnShell
public import Mathri.Atanpi.F64.Fn
public import Mathri.Atan.F64.PnShell
public import Mathri.Atan.F64.FnEval
import Mathri.Atanpi.F64.PnMul
import Mathri.Atanpi.F64.P0.Spec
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

/-- `atanpi` around the core `K` on `a = |x|`, `2^-27 ≤ a < 2^54`. -/
def atpGF (K : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if (absW x).toNat < 0x7ff0000000000001 then
    if (absW x).toNat < 0x4350000000000000 then
      if (absW x).toNat < 0x3e40000000000000 then x / d64 wPIh
      else a64Sgn (K (d64 (absW x).toNat)) x
    else a64Sgn (d64 wHalf64) x
  else d64 wNaN64

/-- `atanpi` around the function `K` on `a = |x|`. -/
def atp64IRk (K : (Γ : List Ty) → Exp (.f64 :: Γ) .f64) : Exp [.f64] .f64 :=
  -- [ux, x], then [ax, ux, x]
  .let_ "ux" (.note (.rem "atanpi(x) = atan(x)/pi: special cases, else the core on |x|.")
      (.bits64 (v# 0)))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word 0x7ff0000000000001#64))
    (.ite (.ult (v# 0) (.word 0x4350000000000000#64))
      (.ite (.note (.rem "|x| < 2^-27: x/pi.") (.ult (v# 0) (.word 0x3e40000000000000#64)))
        (.div64 (v# 2) (.f64 wPIh))
        (a64SgnIR (.let_ "a" (.ofBits64 (v# 0)) (K _)) (v# 1)))
      (.note (.rem "|x| >= 2^54 and infinities: +-1/2.") (a64SgnIR (.f64 wHalf64) (v# 1))))
    (.note (.rem "NaN input.") (.ofBits64 (.word 0x7ff8000000000000#64)))))

section
variable (pool : Nat → Binary32)

/-- Take the true arm of the `ite` at the head of the left side. -/
local macro "iteT " h:term : tactic =>
  `(tactic| (refine (a64ite_T _ ?_).trans ?_; exact decide_eq_true $h))

/-- Take the false arm of the `ite` at the head of the left side. -/
local macro "iteF " h:term : tactic =>
  `(tactic| (refine (a64ite_F _ ?_).trans ?_; exact decide_eq_false $h))

theorem atp64IRk_evalG {K : (Γ : List Ty) → Exp (.f64 :: Γ) .f64} {k : Binary64 → Binary64}
    (hK : ∀ (Γ : List Ty) (a : Binary64) (ρ : Env Γ), (K Γ).evalP pool (.cons a ρ) = k a)
    (x : Binary64) : (atp64IRk K).evalP pool (.cons x .nil) = atpGF k x := by
  unfold atp64IRk atpGF
  rw [a64let_eval, a64let_eval]
  by_cases h1 : (absW x).toNat < 0x7ff0000000000001
  · iteT h1; rw [ite_eq_left h1]
    by_cases h2 : (absW x).toNat < 0x4350000000000000
    · iteT h2; rw [ite_eq_left h2]
      by_cases h3 : (absW x).toNat < 0x3e40000000000000
      · iteT h3; rw [ite_eq_left h3]; rfl
      · iteF h3; rw [ite_eq_right h3]
        change ExecFloat.Binary.ofNatBits (bits64 ((K _).evalP pool (.cons _ _)) ^^^ _).toNat = _
        rw [hK]; rfl
    · iteF h2; rw [ite_eq_right h2]; rfl
  · iteF h1; rw [ite_eq_right h1]; rfl

end

/-! ## The promise -/

/-- What a core of `atanpi` promises: on the word `w` of `a = |x|`, `2^-27 ≤ a < 2^54`, within
`2^p` ulp of `atanpi a`. -/
def AtanpiCoreOK (K : Binary64 → Binary64) (p : ℤ) : Prop :=
  ∀ (a : Binary64) (w : ℕ), Fin64 a → ExecFloat.Binary.toNatBits a = w → 0x3e40000000000000 ≤ w →
    w < 0x4350000000000000 → val a = wordAbs w →
    Fin64 (K a) ∧ |val (K a) - atanpiR (val a)| ≤ 2 ^ p * ulp (atanpiR (val a))

/-- **The core of `atanpi`** from one of `atan` within `2^p` ulp: within `2^(p+1)` ulp. -/
theorem atanpiCoreOK_mul {K : Binary64 → Binary64} {p : ℤ} (hp2 : 2 ≤ p) (hp40 : p ≤ 40)
    (hK : AtanCoreOK K p) : AtanpiCoreOK (fun a => K a * d64 wIPh) (p + 1) := by
  intro a w fa ta h0 h1 va
  obtain ⟨fk, hk⟩ := hK a w fa ta h0 h1 va
  have ha0 : 1 / 2 ^ 27 ≤ val a := by
    rw [va, ← sp64_wa_at]; exact sp64_le (by norm_num) h0
  have hT0 : 0 < Real.arctan (val a) :=
    Real.arctan_pos.2 (lt_of_lt_of_le (by norm_num) ha0)
  have hT2 : Real.arctan (val a) ≤ 4 := by
    have := Real.arctan_lt_pi_div_two (val a)
    linarith only [this, Real.pi_lt_four]
  exact pn_mulpi hp2 hp40 fk hT0 hT2 hk

/-- `atanpi` on NaN, `±∞` and `±0`. -/
private theorem atpGF_ends (K : Binary64 → Binary64) : AtanpiEnds64 (atpGF K) := by
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · have h := sp64_nan_word hx
    unfold atpGF; rw [sp64_absW, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    exact sp64_isNaN_nan
  · unfold atpGF; rw [sp64_absW, sp64_inf_val, sp64_sgn, sp64_inf_val]
    simp only [show 0x7ff0000000000000 % 2 ^ 63 = 0x7ff0000000000000 by norm_num]
    norm_num; rfl
  · unfold atpGF; rw [sp64_absW, sp64_ninf_val, sp64_sgn, sp64_ninf_val]
    simp only [show 0xfff0000000000000 % 2 ^ 63 = 0x7ff0000000000000 by norm_num]
    norm_num; decide
  · have h := sp64_zero hx h0
    have hw := toNatBits_lt64 x
    unfold atpGF; rw [sp64_absW, h]; norm_num
    rcases (by omega : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 2 ^ 63) with e | e <;>
      rw [← ExecFloat.Binary.ofNatBits_toNatBits x, e] <;> decide +kernel

/-- **`atanpi` around a core within `2^p` ulp** is within `2^p` ulp, `2 ≤ p`. -/
theorem atpGF_spec {K : Binary64 → Binary64} {p : ℤ} (hp : 2 ≤ p) (hK : AtanpiCoreOK K p) :
    AtanpiSpec64 (atpGF K) p := by
  refine ⟨fun x hx => ?_, atpGF_ends K⟩
  have hfl := sp64_fin_lt hx
  have h4 : (4 : ℝ) ≤ 2 ^ p := by
    have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hp
    rwa [show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num] at this
  unfold atpGF
  rw [sp64_absW, ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
  split_ifs with h1 h2
  · have hb := sp64_abs_le_of hx (c := 0x3e40000000000000) (by norm_num) h2
    rw [sp64_wa_at, max_eq_left (by norm_num)] at hb
    obtain ⟨fd, hd⟩ := pn_tinypi hx (hb.trans (by norm_num)) (sp64_atan_tiny hb)
    refine ⟨fd, hd.trans ?_⟩
    exact mul_le_mul_of_nonneg_right h4 (by
      obtain ⟨c, -, hc, -⟩ := ulp_spec (Real.arctan (val x) / π)
      change 0 ≤ ulp _; rw [hc]; positivity)
  · have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    obtain ⟨fa, ta, va, -⟩ := sp64_abs hx hn
    rw [sp64_absW] at fa ta va
    have hm := hK _ _ fa ta (by omega) h1 va
    rw [va] at hm
    exact pn_odd atanpiR_neg hx hn hm.1 hm.2
  · have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    refine pn_odd atanpiR_neg hx hn half_word.1 (pn_ulp_le (by omega) (atp64_huge ?_))
    rw [← sp64_wa_huge]; exact sp64_le (by norm_num) (by omega)

end Mathri.Atanpi
