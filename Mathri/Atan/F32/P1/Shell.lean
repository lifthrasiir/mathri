/-
The shells of `Mathri.Atan.F32.P1.Fn` (`asinfG`, `acosfG`, `atanfG`) keep a promise of 2 ulp
around a binary32 kernel within 2 ulp of the function of `|x|` (of `x` for `acosf`): `abs` keeps the
bound for a nonnegative function, the odd functions put the sign of `x` back, and below `2^-12`
return `x` itself (`Mathri.Atan.F32.AnyMode.Tiny`), as the shells of `mathri_asinf_p0_any` and
`mathri_atanf_p0` (`Mathri.Atan.F32.AnyMode.Spec`, `Mathri.Atan.F32.P0.AtanSpec`).
-/
module

public import Mathri.Atan.F32.P1.Fn
public import Mathri.Atan.F32.Spec
public import Mathri.Atan.F32.AnyMode.Tiny
public import Mathri.F32.Cmp

@[expose] public section

namespace Mathri.Atan.P1

set_option exponentiation.threshold 2000

open Mathri.Atan FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (ax_toNat fin_ax nan32_isNaN nan_ax sgnOr wordOf Fin32 val ulp wordAbs32 word_cmp32)

theorem ulp_neg32 (v : ℝ) : ulp (-v) = ulp v :=
  le_antisymm (Model.ulpAt_mono F32.fmt (by rw [abs_neg]))
    (Model.ulpAt_mono F32.fmt (by rw [abs_neg]))

theorem ulp_nonneg32 (v : ℝ) : 0 ≤ ulp v :=
  le_trans (by positivity) (F32.ulp_ge v)

/-- `abs` keeps a bound around a nonnegative `F`. -/
theorem abs_ker {K : Binary32} {F : ℝ} (hK : Fin32 K) (hF0 : 0 ≤ F)
    (hb : |val K - F| ≤ 2 ^ (1 : ℤ) * ulp F) :
    Fin32 (ExecFloat.Binary.abs K) ∧ |val (ExecFloat.Binary.abs K) - F| ≤ 2 ^ (1 : ℤ) * ulp F := by
  refine ⟨F32.abs_fin hK, ?_⟩
  rw [F32.val_abs hK]
  refine le_trans ?_ hb
  have := abs_abs_sub_abs_le (val K) F
  rwa [abs_of_nonneg (a := F) hF0] at this

/-- The odd functions off the tiny branch. -/
theorem odd_ker {g : ℝ → ℝ} (hodd : ∀ t, g (-t) = -g t) {x : Binary32} (hx : Fin32 x)
    {K : Binary32} (hK : Fin32 K) (hF0 : 0 ≤ g (|val x|))
    (hb : |val K - g (|val x|)| ≤ 2 ^ (1 : ℤ) * ulp (g (|val x|))) :
    Fin32 (sgnOr (ExecFloat.Binary.abs K) (wordOf x)) ∧
      |val (sgnOr (ExecFloat.Binary.abs K) (wordOf x)) - g (val x)| ≤
        2 ^ (1 : ℤ) * ulp (g (val x)) := by
  obtain ⟨f, e⟩ := abs_ker hK hF0 hb
  obtain ⟨f', e'⟩ := odd_sign hodd hx f
  refine ⟨f', ?_⟩
  rw [e', abs_mul]
  have hu : ulp (g (val x)) = ulp (g (|val x|)) := by
    obtain ⟨hs0, hs1, -, -⟩ := F32.val_word_sign x hx
    by_cases h : ExecFloat.Binary.toNatBits x < 2 ^ 31
    · rw [abs_of_nonneg (hs0 h)]
    · rw [abs_of_nonpos (hs1 (by omega)), hodd, ulp_neg32]
  rw [hu]
  have : |(if ExecFloat.Binary.toNatBits x < 2 ^ 31 then (1 : ℝ) else -1)| = 1 := by
    split_ifs <;> simp
  rw [this, one_mul]; exact e

/-- The tiny branch: `x` itself. -/
theorem odd_tiny {g : ℝ → ℝ} (hodd : ∀ t, g (-t) = -g t) {x : Binary32}
    (hF0 : 0 ≤ g (|val x|))
    (hb : |(|val x|) - g (|val x|)| ≤ 1 / 2 ^ 24 * g (|val x|)) :
    |val x - g (val x)| ≤ 2 ^ (1 : ℤ) * ulp (g (val x)) := by
  have hu := F32.ulp_ge (g (val x))
  have hu0 := ulp_nonneg32 (g (val x))
  rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at hu
  rw [show (2 : ℝ) ^ (1 : ℤ) = 2 by norm_num]
  rcases le_total 0 (val x) with h | h
  · rw [abs_of_nonneg h] at hb hF0
    rw [abs_of_nonneg hF0] at hu
    linarith only [hb, hu, hu0]
  · have ex : val x = -|val x| := by rw [abs_of_nonpos h, neg_neg]
    generalize |val x| = a at ex hb hF0
    rw [ex, hodd, ulp_neg32, show -a - -g a = -(a - g a) by ring, abs_neg]
    rw [ex, hodd, abs_neg, abs_of_nonneg hF0, ulp_neg32] at hu
    rw [ex, hodd, ulp_neg32] at hu0
    linarith only [hb, hu, hu0]

/-- A zero `x` is in the tiny branch. -/
theorem zero_tiny {x : Binary32} (hx : Fin32 x) (h0 : val x = 0) :
    (wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat := by
  obtain ⟨-, -, hnz, -⟩ := F32.val_word_sign x hx
  have hw : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by by_contra h; exact hnz h h0
  rw [ax_toNat, hw]; decide

/-- `|x|` from its word. -/
theorem aOf_ax {x : Binary32} (hx : Fin32 x) :
    Fin32 (aOf (axOf x)) ∧ val (aOf (axOf x)) = |val x| := by
  have e : aOf (axOf x) = ExecFloat.Binary.abs x := by
    rw [aOf, ← F32.toNatBits_abs, ExecFloat.Binary.ofNatBits_toNatBits]
  rw [e]; exact ⟨F32.abs_fin hx, F32.val_abs hx⟩

/-! ## `RN(π/2)` near the ends -/

theorem pi2f_ok : Fin32 (ExecFloat.Binary.ofNatBits wPI2f.toNat : Binary32) ∧
    val (ExecFloat.Binary.ofNatBits wPI2f.toNat : Binary32) = ((13176795 / 2 ^ 23 : ℚ) : ℝ) :=
  F32.of_decodes (by decide +kernel)

theorem pi2f_err : |((13176795 / 2 ^ 23 : ℚ) : ℝ) - Real.pi / 2| ≤ 1 / 2 ^ 24 := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  push_cast; rw [abs_le]; constructor <;> linarith only [h1, h2]

/-- `arcsin a ≤ a·(1 + 2^-23)` below `2^-12`. -/
theorem asin_small {a : ℝ} (h0 : 0 ≤ a) (h : a ≤ 1 / 2 ^ 12) :
    Real.arcsin a ≤ a * (1 + 1 / 2 ^ 23) := by
  have := (abs_le.1 (tiny_asin_real h0 h)).1
  have h3 : Real.arcsin a ≤ 2 := (Real.arcsin_le_pi_div_two a).trans (by
    linarith only [Real.pi_lt_four])
  nlinarith only [this, h0, h3]

theorem atan_small {a : ℝ} (h0 : 0 ≤ a) (h : a ≤ 1 / 2 ^ 12) :
    Real.arctan a ≤ a * (1 + 1 / 2 ^ 23) := by
  have := (abs_le.1 (tiny_atan_real h0 h)).1
  have h3 : Real.arctan a ≤ 2 := (Real.arctan_lt_pi_div_two a).le.trans (by
    linarith only [Real.pi_lt_four])
  nlinarith only [this, h0, h3]

/-- `RN(π/2)` is within 2 ulp of `arccos x` below `2^-26`. -/
theorem acos_tiny {x : Binary32} (h : |val x| ≤ 1 / 2 ^ 26) :
    |val (ExecFloat.Binary.ofNatBits wPI2f.toNat : Binary32) - Real.arccos (val x)| ≤
      2 ^ (1 : ℤ) * ulp (Real.arccos (val x)) := by
  rw [pi2f_ok.2, Real.arccos_eq_pi_div_two_sub_arcsin]
  have hs : |Real.arcsin (val x)| ≤ 1 / 2 ^ 25 := by
    have hA := asin_small (abs_nonneg (val x)) (h.trans (by norm_num))
    have hA0 := Real.arcsin_nonneg.2 (abs_nonneg (val x))
    have e : |Real.arcsin (val x)| = Real.arcsin (|val x|) := by
      rcases le_total 0 (val x) with h0 | h0
      · rw [abs_of_nonneg h0, abs_of_nonneg (Real.arcsin_nonneg.2 h0)]
      · rw [abs_of_nonpos h0, Real.arcsin_neg,
          abs_of_nonpos (Real.arcsin_nonpos.2 h0)]
    rw [e]; nlinarith only [hA, h]
  have hu := F32.ulp_ge (Real.pi / 2 - Real.arcsin (val x))
  have hp := Real.pi_gt_three
  rw [abs_of_pos (by linarith only [hp, (abs_le.1 hs).2])] at hu
  have he := pi2f_err
  rw [abs_le] at hs he ⊢
  rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at hu
  rw [show (2 : ℝ) ^ (1 : ℤ) = 2 by norm_num]
  constructor <;> nlinarith only [hs.1, hs.2, he.1, he.2, hu, hp]

/-- `RN(π/2)` is within 2 ulp of `arctan a` from `2^24` on. -/
theorem atan_big {a : ℝ} (h : 2 ^ 24 ≤ a) :
    |val (ExecFloat.Binary.ofNatBits wPI2f.toNat : Binary32) - Real.arctan a| ≤
      2 ^ (1 : ℤ) * ulp (Real.arctan a) := by
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) h
  have hb0 : 0 ≤ a⁻¹ := (inv_pos.2 ha0).le
  have hb1 : a⁻¹ ≤ 1 / 2 ^ 24 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) h
  have e : Real.arctan a = Real.pi / 2 - Real.arctan a⁻¹ := by
    rw [Real.arctan_inv_of_pos ha0]; ring
  have hs := atan_small hb0 (hb1.trans (by norm_num))
  have hs0 := Real.arctan_nonneg.2 hb0
  rw [pi2f_ok.2, e]
  have hu := F32.ulp_ge (Real.pi / 2 - Real.arctan a⁻¹)
  have hp := Real.pi_gt_three
  rw [abs_of_pos (by nlinarith only [hp, hs, hb1, hb0])] at hu
  have he := pi2f_err
  rw [abs_le] at he ⊢
  rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at hu
  rw [show (2 : ℝ) ^ (1 : ℤ) = 2 by norm_num]
  constructor <;> nlinarith only [hs, hs0, hb0, hb1, he.1, he.2, hu, hp]

theorem pi2f_sgn (x : Binary32) :
    ExecFloat.Binary.ofNatBits ((wPI2f ^^^ (wordOf x &&& 0x80000000#32)).toNat) =
      sgnOr (ExecFloat.Binary.abs (ExecFloat.Binary.ofNatBits wPI2f.toNat)) (wordOf x) := by
  unfold sgnOr
  have : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits
      (ExecFloat.Binary.abs (ExecFloat.Binary.ofNatBits wPI2f.toNat : Binary32))) = wPI2f := by
    decide +kernel
  rw [this]

/-! ## The shells -/

/-- **`asinfG`** around a kernel within 2 ulp of `arcsin |x|` off the tiny inputs. -/
theorem asinfG_spec
    (hk : ∀ x : Binary32, Fin32 x → |val x| ≤ 1 → 1 / 2 ^ 12 ≤ |val x| →
      Fin32 (asinK (axOf x)) ∧
        |val (asinK (axOf x)) - Real.arcsin (|val x|)| ≤
          2 ^ (1 : ℤ) * ulp (Real.arcsin (|val x|))) :
    AsinSpec32 asinfG 1 := by
  have hnan : ArcNaN32 asinfG := arcNaN fun x h => by
    have h2 : ¬ (wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat := fun h' =>
      h (lt_of_lt_of_le h' (by decide))
    unfold asinfG
    rw [ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_right_of_eq_false _ _ (eq_false h)]
  refine ⟨fun x hx h1 => ?_, hnan, fun x hx h0 => ?_⟩
  · have hA0 := abs_nonneg (val x)
    obtain ⟨h0, -⟩ := asin_bnd _ hA0
    by_cases ht : (wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat
    · have e : asinfG x = x := by unfold asinfG; rw [ite_eq_left_of_eq_true _ _ (eq_true ht)]
      rw [e]
      exact ⟨hx, odd_tiny Real.arcsin_neg h0 (tiny_asin_real hA0 (tiny_lt hx ht))⟩
    · have e : asinfG x = sgnOr (ExecFloat.Binary.abs (asinK (axOf x))) (wordOf x) := by
        unfold asinfG
        rw [ite_eq_right_of_eq_false _ _ (eq_false ht),
          ite_eq_left_of_eq_true _ _ (eq_true (dom_ax.2 ⟨hx, h1⟩))]
      rw [e]
      obtain ⟨hK, hb⟩ := hk x hx h1 (tiny_ge hx ht)
      exact odd_ker Real.arcsin_neg hx hK h0 hb
  · unfold asinfG; rw [ite_eq_left_of_eq_true _ _ (eq_true (zero_tiny hx h0))]

/-- **`acosfG`** around a kernel within 2 ulp of `arccos x`. -/
theorem acosfG_spec
    (hk : ∀ x : Binary32, Fin32 x → |val x| ≤ 1 →
      Fin32 (acosK (axOf x) (wordOf x)) ∧
        |val (acosK (axOf x) (wordOf x)) - Real.arccos (val x)| ≤
          2 ^ (1 : ℤ) * ulp (Real.arccos (val x))) :
    AcosSpec32 acosfG 1 := by
  refine ⟨fun x hx h1 => ?_, arcNaN fun x h => by
    have h2 : ¬ (wordOf x &&& 0x7fffffff#32).toNat < (0x32800000#32).toNat := fun h' =>
      h (lt_of_lt_of_le h' (by decide))
    unfold acosfG
    rw [ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_right_of_eq_false _ _ (eq_false h)]⟩
  by_cases ht : (wordOf x &&& 0x7fffffff#32).toNat < (0x32800000#32).toNat
  · have e : acosfG x = ExecFloat.Binary.ofNatBits wPI2f.toNat := by
      unfold acosfG; rw [ite_eq_left_of_eq_true _ _ (eq_true ht)]
    rw [e]
    refine ⟨pi2f_ok.1, acos_tiny ?_⟩
    rw [ax_toNat] at ht
    have := (word_cmp32 hx (c := 0x32800000) (by norm_num)).1 ht
    rw [show wordAbs32 0x32800000 = 1 / 2 ^ 26 by unfold wordAbs32; norm_num] at this
    exact this.le
  have e : acosfG x = ExecFloat.Binary.abs (acosK (axOf x) (wordOf x)) := by
    unfold acosfG
    rw [ite_eq_right_of_eq_false _ _ (eq_false ht),
      ite_eq_left_of_eq_true _ _ (eq_true (dom_ax.2 ⟨hx, h1⟩))]
  rw [e]
  obtain ⟨hK, hb⟩ := hk x hx h1
  exact abs_ker hK (Real.arccos_nonneg _) hb

/-- **`atanfG`** around a kernel within 2 ulp of `arctan |x|` off the tiny inputs. -/
theorem atanfG_spec
    (hk : ∀ x : Binary32, Fin32 x → 1 / 2 ^ 12 ≤ |val x| →
      Fin32 (atanK (axOf x)) ∧
        |val (atanK (axOf x)) - Real.arctan (|val x|)| ≤
          2 ^ (1 : ℤ) * ulp (Real.arctan (|val x|))) :
    AtanSpec32 atanfG 1 := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · have hA0 := abs_nonneg (val x)
    obtain ⟨h0, -⟩ := atan_bnd _ hA0
    by_cases ht : (wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat
    · have e : atanfG x = x := by unfold atanfG; rw [ite_eq_left_of_eq_true _ _ (eq_true ht)]
      rw [e]
      exact ⟨hx, odd_tiny Real.arctan_neg h0 (tiny_atan_real hA0 (tiny_lt hx ht))⟩
    by_cases hb : (wordOf x &&& 0x7fffffff#32).toNat < (0x4b800000#32).toNat
    · have e : atanfG x = sgnOr (ExecFloat.Binary.abs (atanK (axOf x))) (wordOf x) := by
        unfold atanfG
        rw [ite_eq_right_of_eq_false _ _ (eq_false ht), ite_eq_left_of_eq_true _ _ (eq_true hb)]
      rw [e]
      obtain ⟨hK, hb⟩ := hk x hx (tiny_ge hx ht)
      exact odd_ker Real.arctan_neg hx hK h0 hb
    · have hf : (wordOf x &&& 0x7fffffff#32).toNat < (0x7f800001#32).toNat :=
        lt_of_lt_of_le (fin_ax hx) (by decide)
      have e : atanfG x =
          sgnOr (ExecFloat.Binary.abs (ExecFloat.Binary.ofNatBits wPI2f.toNat)) (wordOf x) := by
        unfold atanfG
        rw [ite_eq_right_of_eq_false _ _ (eq_false ht), ite_eq_right_of_eq_false _ _ (eq_false hb),
          ite_eq_left_of_eq_true _ _ (eq_true hf), pi2f_sgn]
      rw [e]
      have h24 : 2 ^ 24 ≤ |val x| := by
        rw [ax_toNat, show (0x4b800000#32).toNat = 0x4b800000 from rfl, not_lt] at hb
        have hw : wordAbs32 0x4b800000 = 2 ^ 24 := by unfold wordAbs32; norm_num
        rcases hb.lt_or_eq with hb | hb
        · rw [← hw]; exact ((word_cmp32 hx (by norm_num)).2.2 hb).le
        · rw [← hw]; exact ((word_cmp32 hx (by norm_num)).2.1 hb.symm).ge
      exact odd_ker Real.arctan_neg hx pi2f_ok.1 h0 (atan_big h24)
  · have h1 := nan_ax hx
    have h0 : ¬ (wordOf x &&& 0x7fffffff#32).toNat < (0x4b800000#32).toNat := fun h =>
      h1 (lt_of_lt_of_le h (by decide))
    have h2 : ¬ (wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat := fun h =>
      h1 (lt_of_lt_of_le h (by decide))
    unfold atanfG
    rw [ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_right_of_eq_false _ _ (eq_false h0),
      ite_eq_right_of_eq_false _ _ (eq_false h1)]
    exact nan32_isNaN
  · unfold atanfG; simp +decide only
  · unfold atanfG; simp +decide only
  · unfold atanfG; rw [ite_eq_left_of_eq_true _ _ (eq_true (zero_tiny hx h0))]

end Mathri.Atan.P1
