/-
The shell of the binary64 `acospi` pN programs around a core `K` on `a = |x|` and the word of `x`
(`acpGF`), the program `acp64IRk` of it, and the promise (`acpGF_spec`): a core within `2^p` ulp of
`acospi x` on `2^-55 ≤ |x| < 1` gives the whole function within `2^p` ulp, `0 ≤ p`. The special
inputs are those of `acospi_p0` (`Mathri.Atanpi.acp64F`): `|x| < 2^-55` gives `1/2`, `1` gives `+0`,
`-1` gives `1`, every other input NaN.

`acospiCoreOK_mul`: a core of `acos` within `2^p` ulp (`Mathri.Atan.AcosCoreOK`) times `RN(1/π)`
is a core of `acospi` within `2^(p+1)` ulp.
-/
module

public import Mathri.Atanpi.F64.PnShell
public import Mathri.Atanpi.F64.Fn
public import Mathri.Atanpi.Spec64
public import Mathri.Atan.F64.PnShell
public import Mathri.Atan.F64.FnEval
import Mathri.Atanpi.F64.PnMul
import Mathri.Atanpi.F64.P0.Spec
import Mathri.Atanpi.F64.P0.AcosSpec
import Mathri.Atan.F64.SpecReal
import Mathri.Atan.F64.SpecWord
import Mathri.F64.Exact
import Mathri.F64.Word
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Atanpi

open Mathri.Atan Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
  _root_.Real

set_option exponentiation.threshold 2000

/-! ## The model and the program -/

/-- `acospi` around the core `K` on `a = |x|`, `2^-55 ≤ a < 1`, and the word of `x`. -/
def acpGF (K : Binary64 → BitVec 64 → Binary64) (x : Binary64) : Binary64 :=
  if (absW x).toNat < wOne64 then
    if (absW x).toNat < 0x3c80000000000000 then d64 wHalf64
    else K (d64 (absW x).toNat) (bits64 x)
  else if (absW x).toNat < wOne64 + 1 then
    if (bits64 x).toNat < 2 ^ 63 then d64 wZero64 else d64 wOne64
  else d64 wNaN64

/-- `acospi` around the function `K` on `a = |x|` and `x`'s word. -/
def acp64IRk (K : (Γ : List Ty) → Exp (.f64 :: .u64 :: Γ) .f64) : Exp [.f64] .f64 :=
  .let_ "ux" (.note (.rem "acospi(x) = acos(x)/pi: special cases, else the core on |x| and x.")
      (.bits64 (v# 0)))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word 0x3ff0000000000000#64))
    (.ite (.note (.rem "|x| < 2^-55: acos(x)/pi rounds to 1/2.")
        (.ult (v# 0) (.word 0x3c80000000000000#64)))
      (.f64 wHalf64)
      (.let_ "a" (.ofBits64 (v# 0)) (.let_ "ux" (v# 2) (.let_ "a" (v# 1) (K _)))))
    (.ite (.note (.rem "x = 1 gives 0, x = -1 gives 1; |x| > 1 and NaN give NaN.")
        (.ult (v# 0) (.word 0x3ff0000000000001#64)))
      (.ite (.ult (v# 1) (.word 0x8000000000000000#64)) (.f64 wZero64) (.f64 wOne64))
      (.flag .invalid (v# 2) (.ofBits64 (.word 0x7ff8000000000000#64))))))

section
variable (pool : Nat → Binary32)

/-- Take the true arm of the `ite` at the head of the left side. -/
local macro "iteT " h:term : tactic =>
  `(tactic| (refine (a64ite_T _ ?_).trans ?_; exact decide_eq_true $h))

/-- Take the false arm of the `ite` at the head of the left side. -/
local macro "iteF " h:term : tactic =>
  `(tactic| (refine (a64ite_F _ ?_).trans ?_; exact decide_eq_false $h))

theorem acp64IRk_evalG {K : (Γ : List Ty) → Exp (.f64 :: .u64 :: Γ) .f64}
    {k : Binary64 → BitVec 64 → Binary64}
    (hK : ∀ (Γ : List Ty) (a : Binary64) (ux : BitVec 64) (ρ : Env Γ),
      (K Γ).evalP pool (.cons a (.cons ux ρ)) = k a ux)
    (x : Binary64) : (acp64IRk K).evalP pool (.cons x .nil) = acpGF k x := by
  unfold acp64IRk acpGF
  rw [a64let_eval, a64let_eval]
  by_cases h1 : (absW x).toNat < wOne64
  · iteT h1; rw [ite_eq_left h1]
    by_cases h3 : (absW x).toNat < 0x3c80000000000000
    · iteT h3; rw [ite_eq_left h3]; rfl
    · iteF h3; rw [ite_eq_right h3, a64let_eval, a64let_eval, a64let_eval]
      exact hK _ _ _ _
  · iteF h1; rw [ite_eq_right h1]
    by_cases h2 : (absW x).toNat < wOne64 + 1
    · iteT h2; rw [ite_eq_left h2]
      by_cases hs : (bits64 x).toNat < 2 ^ 63
      · iteT hs; rw [ite_eq_left hs]; rfl
      · iteF hs; rw [ite_eq_right hs]; rfl
    · iteF h2; rw [ite_eq_right h2]; rfl

end

/-! ## The promise -/

/-- What a core of `acospi` promises: on the word `w` of `a = |x|`, `2^-55 ≤ a < 1`, and the word
`ux` of `x = ±a`. -/
def AcospiCoreOK (K : Binary64 → BitVec 64 → Binary64) (p : ℤ) : Prop :=
  ∀ (a : Binary64) (w : ℕ) (ux : BitVec 64) (X : ℝ), Fin64 a → ExecFloat.Binary.toNatBits a = w →
    0x3c80000000000000 ≤ w → w < wOne64 → val a = wordAbs w →
    (ux.toNat < 2 ^ 63 → X = val a) → (¬ ux.toNat < 2 ^ 63 → X = -val a) →
    Fin64 (K a ux) ∧ |val (K a ux) - acospiR X| ≤ 2 ^ p * ulp (acospiR X)

/-- **The core of `acospi`** from one of `acos` within `2^p` ulp: within `2^(p+1)` ulp. -/
theorem acospiCoreOK_mul {K : Binary64 → BitVec 64 → Binary64} {p : ℤ} (hp2 : 2 ≤ p)
    (hp40 : p ≤ 40) (hK : AcosCoreOK K p) :
    AcospiCoreOK (fun a ux => K a ux * d64 wIPh) (p + 1) := by
  intro a w ux X fa ta h0 h1 va hx1 hx2
  obtain ⟨fk, hk⟩ := hK a w ux X fa ta h0 h1 va hx1 hx2
  have hlt : val a < 1 := by rw [va, ← sp64_wa_one]; exact sp64_lt (by omega) h1
  have hlo : 0 ≤ val a := by
    rw [va]; unfold wordAbs; positivity
  have hX : -1 < X ∧ X < 1 := by
    by_cases hs : ux.toNat < 2 ^ 63
    · rw [hx1 hs]; constructor <;> linarith only [hlt, hlo]
    · rw [hx2 hs]; constructor <;> linarith only [hlt, hlo]
  have hT0 : 0 < Real.arccos X := Real.arccos_pos.2 hX.2
  have hT2 : Real.arccos X ≤ 4 := by
    linarith only [Real.arccos_le_pi X, Real.pi_lt_four]
  exact pn_mulpi hp2 hp40 fk hT0 hT2 hk

/-- Off `[-1, 1]` and on NaNs, a NaN. -/
private theorem acpGF_nan (K : Binary64 → BitVec 64 → Binary64) : ArcNaN64 (acpGF K) := by
  intro x hx
  unfold acpGF
  rw [sp64_absW]
  have h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wOne64 + 1 := fun h => hx (sp64_dom h)
  have h0 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wOne64 := fun h => h1 (by omega)
  rw [ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_right_of_eq_false _ _ (eq_false h1)]
  exact sp64_isNaN_nan

/-- **`acospi` around a core within `2^p` ulp** is within `2^p` ulp, `0 ≤ p`. -/
theorem acpGF_spec {K : Binary64 → BitVec 64 → Binary64} {p : ℤ} (hp : 0 ≤ p)
    (hK : AcospiCoreOK K p) : AcospiSpec64 (acpGF K) p := by
  refine ⟨fun x hx hx1 => ?_, acpGF_nan K⟩
  unfold acpGF
  rw [sp64_absW, sp64_bits]
  split_ifs with h1 h2 h3 h4
  · have := sp64_abs_le_of hx (c := 0x3c80000000000000) (by norm_num) h2
    rw [sp64_wa_ac, max_self] at this
    refine ⟨half_word.1, pn_ulp_le hp ?_⟩
    have h := acospiR_tiny this
    rwa [zpow_zero, one_mul] at h
  · have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    obtain ⟨fa, ta, va, -⟩ := sp64_abs hx hn
    rw [sp64_absW] at fa ta va
    have hvx := sp64_val_sign hx hn
    refine hK _ _ (bits64 x) (val x) fa ta (by omega) h1 va (fun h => ?_) (fun h => ?_)
    · rw [sp64_bits] at h; rw [hvx, va]; simp only [h, ↓reduceIte, one_mul]
    · rw [sp64_bits] at h; rw [hvx, va]; simp only [h, ↓reduceIte, neg_one_mul]
  · have he : ExecFloat.Binary.toNatBits x % 2 ^ 63 = wOne64 := by omega
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wOne64 at he; omega
    obtain ⟨fz, vz⟩ := sp64_zero64
    refine ⟨fz, ?_⟩
    rw [sp64_val_sign hx hn, he, sp64_wa_one, ite_eq_left_of_eq_true _ _ (eq_true h4), one_mul, vz]
    unfold acospiR
    rw [arccos_one, zero_div, sub_zero, abs_zero]
    exact mul_nonneg (zpow_nonneg (by norm_num) _) (ulp_ge _ |>.trans' (by positivity))
  · have he : ExecFloat.Binary.toNatBits x % 2 ^ 63 = wOne64 := by omega
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wOne64 at he; omega
    obtain ⟨fo, vo⟩ := wOne64_spec
    refine ⟨fo, ?_⟩
    rw [sp64_val_sign hx hn, he, sp64_wa_one, ite_eq_right_of_eq_false _ _ (eq_false h4),
      neg_one_mul, vo]
    unfold acospiR
    rw [arccos_neg_one, div_self pi_pos.ne', sub_self, abs_zero]
    exact mul_nonneg (zpow_nonneg (by norm_num) _) (ulp_ge _ |>.trans' (by positivity))
  · exfalso
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wOne64 at h1; omega
    obtain ⟨-, -, -, hv⟩ := sp64_abs hx hn
    have := sp64_le (a := wOne64 + 1) (by unfold wOne64; norm_num) (not_lt.1 h3)
    rw [sp64_wa_one1, ← hv] at this
    exact absurd (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 1 + 1 / 2 ^ 52) this) (not_lt.2 hx1)

end Mathri.Atanpi
