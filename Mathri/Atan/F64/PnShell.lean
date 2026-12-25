/-
The shells of the binary64 `atan`, `asin` and `acos` pN programs around a core `K` on `a = |x|`
(`atanGF`, `asinGF`, `acosGF`): the special inputs of `Mathri.Atan.atan64F`, `asin64F` and `acos64F`
(NaN, `±∞`, `±1`, tiny and huge inputs), the sign of `x` put back on `K(|x|)` (`atan`, `asin`), and
the programs `atan64IRk`, `asin64IRk` and `acos64IRk` of `Mathri.Atan.F64.Fn` around a core program.

`atanGF_spec`, `asinGF_spec`, `acosGF_spec`: a core within `2^p` ulp (`p ≥ 0`) on the main inputs
gives the whole function within `2^p` ulp; the special inputs are within an ulp.
-/
module

public import Mathri.Atan.F64.FnEval
public import Mathri.Atan.F64.SpecWord
public import Mathri.Atan.Spec
import Mathri.Atan.F64.SpecReal
import Mathri.Atan.F64.P0.SpecAtan
import Mathri.Atan.F64.P0.SqAsin
import Mathri.F64.Word
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Atan

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## The models -/

/-- `atan` around the core `K` on `a = |x|`, `2^-27 ≤ a < 2^54`. -/
def atanGF (K : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if (absW x).toNat < 0x7ff0000000000001 then
    if (absW x).toNat < 0x4350000000000000 then
      if (absW x).toNat < 0x3e40000000000000 then x
      else a64Sgn (K (d64 (absW x).toNat)) x
    else a64Sgn (d64 wPI2h) x
  else d64 wNaN64

/-- `asin` around the core `K` on `a = |x|`, `2^-26 ≤ a < 1`. -/
def asinGF (K : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if (absW x).toNat < wOne64 then
    if (absW x).toNat < 0x3e50000000000000 then x
    else a64Sgn (K (d64 (absW x).toNat)) x
  else if (absW x).toNat < wOne64 + 1 then a64Sgn (d64 wPI2h) x
  else d64 wNaN64

/-- `acos` around the core `K` on `a = |x|`, `2^-55 ≤ a < 1`, and the word of `x`. -/
def acosGF (K : Binary64 → BitVec 64 → Binary64) (x : Binary64) : Binary64 :=
  if (absW x).toNat < wOne64 then
    if (absW x).toNat < 0x3c80000000000000 then d64 wPI2h
    else K (d64 (absW x).toNat) (bits64 x)
  else if (absW x).toNat < wOne64 + 1 then
    if (bits64 x).toNat < 2 ^ 63 then d64 wZero64 else d64 wPIh
  else d64 wNaN64

/-! ## The programs compute the models -/

section
variable (pool : Nat → Binary32)

/-- Take the true arm of the `ite` at the head of the left side. -/
local macro "iteT " h:term : tactic =>
  `(tactic| (refine (a64ite_T _ ?_).trans ?_; exact decide_eq_true $h))

/-- Take the false arm of the `ite` at the head of the left side. -/
local macro "iteF " h:term : tactic =>
  `(tactic| (refine (a64ite_F _ ?_).trans ?_; exact decide_eq_false $h))

theorem atan64IRk_evalG {K : (Γ : List Ty) → Exp (.f64 :: Γ) .f64} {k : Binary64 → Binary64}
    (hK : ∀ (Γ : List Ty) (a : Binary64) (ρ : Env Γ), (K Γ).evalP pool (.cons a ρ) = k a)
    (x : Binary64) : (atan64IRk K).evalP pool (.cons x .nil) = atanGF k x := by
  unfold atan64IRk atanGF
  rw [a64note_eval, a64let_eval, a64let_eval]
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

theorem asin64IRk_evalG {K : (Γ : List Ty) → Exp (.f64 :: Γ) .f64} {k : Binary64 → Binary64}
    (hK : ∀ (Γ : List Ty) (a : Binary64) (ρ : Env Γ), (K Γ).evalP pool (.cons a ρ) = k a)
    (x : Binary64) : (asin64IRk K).evalP pool (.cons x .nil) = asinGF k x := by
  unfold asin64IRk asinGF
  rw [a64note_eval, a64let_eval, a64let_eval]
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

theorem acos64IRk_evalG {K : (Γ : List Ty) → Exp (.f64 :: .u64 :: Γ) .f64}
    {k : Binary64 → BitVec 64 → Binary64}
    (hK : ∀ (Γ : List Ty) (a : Binary64) (ux : BitVec 64) (ρ : Env Γ),
      (K Γ).evalP pool (.cons a (.cons ux ρ)) = k a ux)
    (x : Binary64) : (acos64IRk K).evalP pool (.cons x .nil) = acosGF k x := by
  unfold acos64IRk acosGF
  rw [a64note_eval, a64let_eval, a64let_eval]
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

/-! ## The promises -/

set_option exponentiation.threshold 2000

/-- An ulp is at most `2^p` ulp for `p ≥ 0`. -/
theorem pn_ulp_le {p : ℤ} (hp : 0 ≤ p) {z f : ℝ} (h : |z - f| ≤ ulp f) : |z - f| ≤ 2 ^ p * ulp f := by
  have h1 : (1 : ℝ) ≤ 2 ^ p := one_le_zpow₀ (by norm_num) hp
  have h0 : 0 ≤ ulp f := (abs_nonneg _).trans h
  nlinarith only [h, h1, h0]

/-- **The odd shell** within `2^p` ulp: the sign of `x` put on a result within `2^p` ulp of
`g(|x|)`. -/
theorem pn_odd {g : ℝ → ℝ} (hodd : ∀ t, g (-t) = -g t) {p : ℤ} {x r : Binary64} (hx : Fin64 x)
    (hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) (hr : Fin64 r)
    (h : |val r - g (wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63))| ≤
      2 ^ p * ulp (g (wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63)))) :
    Fin64 (a64Sgn r x) ∧ |val (a64Sgn r x) - g (val x)| ≤ 2 ^ p * ulp (g (val x)) := by
  rw [sp64_sgn, sp64_val_sign hx hn]
  split_ifs
  · simpa using ⟨hr, h⟩
  · refine ⟨neg_fin hr, ?_⟩
    rw [val_neg hr, neg_one_mul, hodd, ulp_neg, show -val r - -g _ = -(val r - g _) by ring, abs_neg]
    exact h

/-- What a core of `atan` promises: on the word `w` of `a = |x|`, `2^-27 ≤ a < 2^54`, within `2^p`
ulp of `arctan a`. -/
def AtanCoreOK (K : Binary64 → Binary64) (p : ℤ) : Prop :=
  ∀ (a : Binary64) (w : ℕ), Fin64 a → ExecFloat.Binary.toNatBits a = w → 0x3e40000000000000 ≤ w →
    w < 0x4350000000000000 → val a = wordAbs w →
    Fin64 (K a) ∧ |val (K a) - Real.arctan (val a)| ≤ 2 ^ p * ulp (Real.arctan (val a))

/-- What a core of `asin` promises: on the word `w` of `a = |x|`, `2^-26 ≤ a < 1`. -/
def AsinCoreOK (K : Binary64 → Binary64) (p : ℤ) : Prop :=
  ∀ (a : Binary64) (w : ℕ), Fin64 a → ExecFloat.Binary.toNatBits a = w → 0x3e50000000000000 ≤ w →
    w < wOne64 → val a = wordAbs w →
    Fin64 (K a) ∧ |val (K a) - Real.arcsin (val a)| ≤ 2 ^ p * ulp (Real.arcsin (val a))

/-- What a core of `acos` promises: on the word `w` of `a = |x|`, `2^-55 ≤ a < 1`, and the word
`ux` of `x = ±a`. -/
def AcosCoreOK (K : Binary64 → BitVec 64 → Binary64) (p : ℤ) : Prop :=
  ∀ (a : Binary64) (w : ℕ) (ux : BitVec 64) (X : ℝ), Fin64 a → ExecFloat.Binary.toNatBits a = w →
    0x3c80000000000000 ≤ w → w < wOne64 → val a = wordAbs w →
    (ux.toNat < 2 ^ 63 → X = val a) → (¬ ux.toNat < 2 ^ 63 → X = -val a) →
    Fin64 (K a ux) ∧ |val (K a ux) - Real.arccos X| ≤ 2 ^ p * ulp (Real.arccos X)

/-- From `2^54` up: `RN(π/2)`. -/
private theorem pn_atan_huge {a : ℝ} (ha : 2 ^ 54 ≤ a) :
    |val (d64 wPI2h) - Real.arctan a| ≤ ulp (Real.arctan a) := by
  obtain ⟨h1, h2⟩ := sp64_atan_big ha
  have hp := sp64_pi2.2
  have hpi := Real.pi_gt_three
  have hu := ulp_ge_pow (v := Real.arctan a) (E := 0)
    (by rw [abs_of_pos (by linarith only [h1, hpi])]; norm_num; linarith only [h1, hpi])
  rw [show (2 : ℝ) ^ ((0 : ℤ) - 52) = 1 / 2 ^ 52 by norm_num] at hu
  have hp' := abs_le.1 hp
  rw [abs_le]; constructor <;> linarith only [hp'.1, hp'.2, h1, h2, hu]

/-- `atan` on NaN, `±∞` and `±0`. -/
private theorem atanGF_ends (K : Binary64 → Binary64) : AtanEnds64 (atanGF K) := by
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · have h := sp64_nan_word hx
    unfold atanGF; rw [sp64_absW, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    exact sp64_isNaN_nan
  · unfold atanGF; rw [sp64_absW, sp64_inf_val, sp64_sgn, sp64_inf_val]
    simp only [show 0x7ff0000000000000 % 2 ^ 63 = 0x7ff0000000000000 by norm_num]
    norm_num; rfl
  · unfold atanGF; rw [sp64_absW, sp64_ninf_val, sp64_sgn, sp64_ninf_val]
    simp only [show 0xfff0000000000000 % 2 ^ 63 = 0x7ff0000000000000 by norm_num]
    norm_num; exact sp64_neg_PI2h
  · have h := sp64_zero hx h0
    unfold atanGF; rw [sp64_absW, h]; norm_num

/-- **`atan` around a core within `2^p` ulp** is within `2^p` ulp. -/
theorem atanGF_spec {K : Binary64 → Binary64} {p : ℤ} (hp : 0 ≤ p) (hK : AtanCoreOK K p) :
    AtanSpec64 (atanGF K) p := by
  refine ⟨fun x hx => ?_, atanGF_ends K⟩
  have hfl := sp64_fin_lt hx
  unfold atanGF
  rw [sp64_absW, ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
  split_ifs with h1 h2
  · refine ⟨hx, pn_ulp_le hp ((sp64_rel_ulp ?_).trans (by rw [zpow_zero, one_mul]))⟩
    have := sp64_abs_le_of hx (c := 0x3e40000000000000) (by norm_num) h2
    rw [sp64_wa_at, max_eq_left (by norm_num)] at this
    exact sp64_atan_tiny this
  · have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    obtain ⟨fa, ta, va, -⟩ := sp64_abs hx hn
    rw [sp64_absW] at fa ta va
    have hm := hK _ _ fa ta (by omega) h1 va
    rw [va] at hm
    exact pn_odd Real.arctan_neg hx hn hm.1 hm.2
  · have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    refine pn_odd Real.arctan_neg hx hn sp64_PI2h.1 (pn_ulp_le hp (pn_atan_huge ?_))
    rw [← sp64_wa_huge]; exact sp64_le (by norm_num) (by omega)

/-- Off `[-1, 1]` and on NaNs, a NaN. -/
private theorem asinGF_nan (K : Binary64 → Binary64) : ArcNaN64 (asinGF K) := by
  intro x hx
  unfold asinGF
  rw [sp64_absW]
  have h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wOne64 + 1 := fun h => hx (sp64_dom h)
  have h0 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wOne64 := fun h => h1 (by omega)
  rw [ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_right_of_eq_false _ _ (eq_false h1)]
  exact sp64_isNaN_nan

/-- **`asin` around a core within `2^p` ulp** is within `2^p` ulp. -/
theorem asinGF_spec {K : Binary64 → Binary64} {p : ℤ} (hp : 0 ≤ p) (hK : AsinCoreOK K p) :
    AsinSpec64 (asinGF K) p := by
  refine ⟨fun x hx hx1 => ?_, asinGF_nan K, fun x hx h0 => ?_⟩
  · unfold asinGF
    rw [sp64_absW]
    split_ifs with h1 h2 h3
    · refine ⟨hx, pn_ulp_le hp ((sp64_rel_ulp ?_).trans (by rw [zpow_zero, one_mul]))⟩
      have := sp64_abs_le_of hx (c := 0x3e50000000000000) (by norm_num) h2
      rw [sp64_wa_as, max_eq_left (by norm_num)] at this
      exact sp64_asin_tiny this
    · have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
      obtain ⟨fa, ta, va, -⟩ := sp64_abs hx hn
      rw [sp64_absW] at fa ta va
      have hm := hK _ _ fa ta (by omega) h1 va
      rw [va] at hm
      exact pn_odd Real.arcsin_neg hx hn hm.1 hm.2
    · have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wOne64 at h1; omega
      have he : ExecFloat.Binary.toNatBits x % 2 ^ 63 = wOne64 := by omega
      refine pn_odd Real.arcsin_neg hx hn sp64_PI2h.1 (pn_ulp_le hp ?_)
      rw [he, sp64_wa_one, Real.arcsin_one]
      exact sq_PI2h_ulp
    · exfalso
      have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wOne64 at h1; omega
      obtain ⟨-, -, -, hv⟩ := sp64_abs hx hn
      have := sp64_le (a := wOne64 + 1) (by unfold wOne64; norm_num) (not_lt.1 h3)
      rw [sp64_wa_one1, ← hv] at this
      exact absurd (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 1 + 1 / 2 ^ 52) this) (not_lt.2 hx1)
  · have h := sp64_zero hx h0
    unfold asinGF wOne64; rw [sp64_absW, h]; norm_num

/-- Tiny `x`: `RN(π/2)`. -/
private theorem pn_acos_tiny {x : ℝ} (h : |x| ≤ 1 / 2 ^ 55) :
    |val (d64 wPI2h) - Real.arccos x| ≤ ulp (Real.arccos x) := by
  have hs := sp64_asin_small (h.trans (by norm_num))
  have hs' := abs_le.1 hs
  have hp := abs_le.1 sp64_pi2.2
  have hpi := Real.pi_gt_three
  rw [Real.arccos_eq_pi_div_two_sub_arcsin] at ⊢
  have hu := ulp_ge_pow (v := Real.pi / 2 - Real.arcsin x) (E := 0)
    (by rw [abs_of_pos (by linarith only [hpi, hs'.2, h])]; norm_num; linarith only [hpi, hs'.2, h])
  rw [show (2 : ℝ) ^ ((0 : ℤ) - 52) = 1 / 2 ^ 52 by norm_num] at hu
  rw [abs_le]; constructor <;> linarith only [hp.1, hp.2, hs'.1, hs'.2, hu, h]

/-- At `-1`: `RN(π)`. -/
private theorem pn_PIh_ulp : |val (d64 wPIh) - Real.pi| ≤ ulp Real.pi := by
  have hp := sp64_pi.2
  have hpi := Real.pi_gt_three
  have hu := ulp_ge_pow (v := Real.pi) (E := 1)
    (by rw [abs_of_pos (by linarith only [hpi])]; norm_num; linarith only [hpi])
  rw [show (2 : ℝ) ^ ((1 : ℤ) - 52) = 2 / 2 ^ 52 by norm_num] at hu
  linarith only [hp, hu]

/-- Off `[-1, 1]` and on NaNs, a NaN. -/
private theorem acosGF_nan (K : Binary64 → BitVec 64 → Binary64) : ArcNaN64 (acosGF K) := by
  intro x hx
  unfold acosGF
  rw [sp64_absW]
  have h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wOne64 + 1 := fun h => hx (sp64_dom h)
  have h0 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wOne64 := fun h => h1 (by omega)
  rw [ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_right_of_eq_false _ _ (eq_false h1)]
  exact sp64_isNaN_nan

/-- **`acos` around a core within `2^p` ulp** is within `2^p` ulp. -/
theorem acosGF_spec {K : Binary64 → BitVec 64 → Binary64} {p : ℤ} (hp : 0 ≤ p)
    (hK : AcosCoreOK K p) : AcosSpec64 (acosGF K) p := by
  refine ⟨fun x hx hx1 => ?_, acosGF_nan K⟩
  unfold acosGF
  rw [sp64_absW, sp64_bits]
  split_ifs with h1 h2 h3 h4
  · refine ⟨sp64_PI2h.1, pn_ulp_le hp (pn_acos_tiny ?_)⟩
    have := sp64_abs_le_of hx (c := 0x3c80000000000000) (by norm_num) h2
    rwa [sp64_wa_ac, max_self] at this
  · have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    obtain ⟨fa, ta, va, -⟩ := sp64_abs hx hn
    rw [sp64_absW] at fa ta va
    have hvx := sp64_val_sign hx hn
    refine hK _ _ (bits64 x) (val x) fa ta (by omega) h1 va (fun h => ?_) (fun h => ?_)
    · rw [sp64_bits] at h; rw [hvx, va]; simp only [h, ↓reduceIte, one_mul]
    · rw [sp64_bits] at h; rw [hvx, va]; simp only [h, ↓reduceIte, neg_one_mul]
  · have he : ExecFloat.Binary.toNatBits x % 2 ^ 63 = wOne64 := by omega
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wOne64 at he; omega
    rw [sp64_val_sign hx hn, he, sp64_wa_one, ite_eq_left_of_eq_true _ _ (eq_true h4), one_mul,
      Real.arccos_one]
    obtain ⟨fz, vz⟩ := sp64_zero64
    refine ⟨fz, ?_⟩
    rw [vz, sub_zero, abs_zero]
    exact mul_nonneg (zpow_nonneg (by norm_num) _) (ulp_ge 0 |>.trans' (by simp))
  · have he : ExecFloat.Binary.toNatBits x % 2 ^ 63 = wOne64 := by omega
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wOne64 at he; omega
    rw [sp64_val_sign hx hn, he, sp64_wa_one, ite_eq_right_of_eq_false _ _ (eq_false h4),
      neg_one_mul, Real.arccos_neg_one]
    exact ⟨sp64_PIh.1, pn_ulp_le hp pn_PIh_ulp⟩
  · exfalso
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wOne64 at h1; omega
    obtain ⟨-, -, -, hv⟩ := sp64_abs hx hn
    have := sp64_le (a := wOne64 + 1) (by unfold wOne64; norm_num) (not_lt.1 h3)
    rw [sp64_wa_one1, ← hv] at this
    exact absurd (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 1 + 1 / 2 ^ 52) this) (not_lt.2 hx1)

end Mathri.Atan
