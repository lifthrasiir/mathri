/-
The shells of `Mathri.Atan.F32.P1.Fn` around any kernel (`asinfGK`, `acosfGK`, `atanfGK`, the
models of `Mathri.Atan.P1.asinfIR`, `acosfIR` and `atanfIR`) keep a promise of `2^N` ulp,
`N ≥ 1`, around a kernel within `2^N` ulp of the function of `|x|` (of `x` for `acosf`), as
`Mathri.Atan.P1.asinfG_spec`, `acosfG_spec` and `atanfG_spec` do for `N = 1`: their own branches
(`x` below `2^-12`, `RN(π/2)` for `acosf` below `2^-26` and for `atanf` from `2^24` on) are within
2 ulp.
-/
module

public import Mathri.Atan.F32.P1.Shell

@[expose] public section

namespace Mathri.Atan.Pn

set_option exponentiation.threshold 2000

open Mathri.Atan Mathri.Atan.P1 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (ax_toNat fin_ax nan32_isNaN nan_ax sgnOr wordOf Fin32 val ulp wordAbs32 word_cmp32)

/-! ## The models -/

/-- `asinf` around the kernel `K` (as `Mathri.Atan.P1.asinfG`). -/
noncomputable def asinfGK (K : BitVec 32 → Binary32) (x : Binary32) : Binary32 :=
  if (axOf x).toNat < (0x39800000#32).toNat then x
  else if (axOf x).toNat < (0x3f800001#32).toNat then
    sgnOr (ExecFloat.Binary.abs (K (axOf x))) (wordOf x)
  else F32.nan32

/-- `acosf` around the kernel `K`. -/
noncomputable def acosfGK (K : BitVec 32 → BitVec 32 → Binary32) (x : Binary32) : Binary32 :=
  if (axOf x).toNat < (0x32800000#32).toNat then ExecFloat.Binary.ofNatBits wPI2f.toNat
  else if (axOf x).toNat < (0x3f800001#32).toNat then
    ExecFloat.Binary.abs (K (axOf x) (wordOf x))
  else F32.nan32

/-- `atanf` around the kernel `K`. -/
noncomputable def atanfGK (K : BitVec 32 → Binary32) (x : Binary32) : Binary32 :=
  if (axOf x).toNat < (0x39800000#32).toNat then x
  else if (axOf x).toNat < (0x4b800000#32).toNat then
    sgnOr (ExecFloat.Binary.abs (K (axOf x))) (wordOf x)
  else if (axOf x).toNat < (0x7f800001#32).toNat then
    ExecFloat.Binary.ofNatBits ((wPI2f ^^^ (wordOf x &&& 0x80000000#32)).toNat)
  else F32.nan32

/-! ## Bounds -/

theorem two_mono {N : ℕ} (hN : 1 ≤ N) (v : ℝ) : 2 ^ (1 : ℤ) * ulp v ≤ 2 ^ (N : ℤ) * ulp v :=
  mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by omega)) (ulp_nonneg32 v)

/-- `abs` keeps a bound around a nonnegative `F`. -/
theorem abs_kerN {N : ℤ} {K : Binary32} {F : ℝ} (hK : Fin32 K) (hF0 : 0 ≤ F)
    (hb : |val K - F| ≤ 2 ^ N * ulp F) :
    Fin32 (ExecFloat.Binary.abs K) ∧ |val (ExecFloat.Binary.abs K) - F| ≤ 2 ^ N * ulp F := by
  refine ⟨F32.abs_fin hK, ?_⟩
  rw [F32.val_abs hK]
  refine le_trans ?_ hb
  have := abs_abs_sub_abs_le (val K) F
  rwa [abs_of_nonneg (a := F) hF0] at this

/-- The odd functions off the tiny branch. -/
theorem odd_kerN {N : ℤ} {g : ℝ → ℝ} (hodd : ∀ t, g (-t) = -g t) {x : Binary32} (hx : Fin32 x)
    {K : Binary32} (hK : Fin32 K) (hF0 : 0 ≤ g (|val x|))
    (hb : |val K - g (|val x|)| ≤ 2 ^ N * ulp (g (|val x|))) :
    Fin32 (sgnOr (ExecFloat.Binary.abs K) (wordOf x)) ∧
      |val (sgnOr (ExecFloat.Binary.abs K) (wordOf x)) - g (val x)| ≤ 2 ^ N * ulp (g (val x)) := by
  obtain ⟨f, e⟩ := abs_kerN hK hF0 hb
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

/-! ## The shells -/

/-- **`asinfGK`** around a kernel within `2^N` ulp of `arcsin |x|` off the tiny inputs. -/
theorem asinfGK_spec {K : BitVec 32 → Binary32} {N : ℕ} (hN : 1 ≤ N)
    (hk : ∀ x : Binary32, Fin32 x → |val x| ≤ 1 → 1 / 2 ^ 12 ≤ |val x| →
      Fin32 (K (axOf x)) ∧
        |val (K (axOf x)) - Real.arcsin (|val x|)| ≤ 2 ^ (N : ℤ) * ulp (Real.arcsin (|val x|))) :
    AsinSpec32 (asinfGK K) N := by
  have hnan : ArcNaN32 (asinfGK K) := arcNaN fun x h => by
    have h2 : ¬ (wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat := fun h' =>
      h (lt_of_lt_of_le h' (by decide))
    unfold asinfGK
    rw [ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_right_of_eq_false _ _ (eq_false h)]
  refine ⟨fun x hx h1 => ?_, hnan, fun x hx h0 => ?_⟩
  · have hA0 := abs_nonneg (val x)
    obtain ⟨h0, -⟩ := asin_bnd _ hA0
    by_cases ht : (wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat
    · have e : asinfGK K x = x := by unfold asinfGK; rw [ite_eq_left_of_eq_true _ _ (eq_true ht)]
      rw [e]
      exact ⟨hx, (odd_tiny Real.arcsin_neg h0 (tiny_asin_real hA0 (tiny_lt hx ht))).trans
        (two_mono hN _)⟩
    · have e : asinfGK K x = sgnOr (ExecFloat.Binary.abs (K (axOf x))) (wordOf x) := by
        unfold asinfGK
        rw [ite_eq_right_of_eq_false _ _ (eq_false ht),
          ite_eq_left_of_eq_true _ _ (eq_true (dom_ax.2 ⟨hx, h1⟩))]
      rw [e]
      obtain ⟨hK, hb⟩ := hk x hx h1 (tiny_ge hx ht)
      exact odd_kerN Real.arcsin_neg hx hK h0 hb
  · unfold asinfGK; rw [ite_eq_left_of_eq_true _ _ (eq_true (zero_tiny hx h0))]

/-- **`acosfGK`** around a kernel within `2^N` ulp of `arccos x`. -/
theorem acosfGK_spec {K : BitVec 32 → BitVec 32 → Binary32} {N : ℕ} (hN : 1 ≤ N)
    (hk : ∀ x : Binary32, Fin32 x → |val x| ≤ 1 →
      Fin32 (K (axOf x) (wordOf x)) ∧
        |val (K (axOf x) (wordOf x)) - Real.arccos (val x)| ≤
          2 ^ (N : ℤ) * ulp (Real.arccos (val x))) :
    AcosSpec32 (acosfGK K) N := by
  refine ⟨fun x hx h1 => ?_, arcNaN fun x h => by
    have h2 : ¬ (wordOf x &&& 0x7fffffff#32).toNat < (0x32800000#32).toNat := fun h' =>
      h (lt_of_lt_of_le h' (by decide))
    unfold acosfGK
    rw [ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_right_of_eq_false _ _ (eq_false h)]⟩
  by_cases ht : (wordOf x &&& 0x7fffffff#32).toNat < (0x32800000#32).toNat
  · have e : acosfGK K x = ExecFloat.Binary.ofNatBits wPI2f.toNat := by
      unfold acosfGK; rw [ite_eq_left_of_eq_true _ _ (eq_true ht)]
    rw [e]
    refine ⟨pi2f_ok.1, (acos_tiny ?_).trans (two_mono hN _)⟩
    rw [ax_toNat] at ht
    have := (word_cmp32 hx (c := 0x32800000) (by norm_num)).1 ht
    rw [show wordAbs32 0x32800000 = 1 / 2 ^ 26 by unfold wordAbs32; norm_num] at this
    exact this.le
  have e : acosfGK K x = ExecFloat.Binary.abs (K (axOf x) (wordOf x)) := by
    unfold acosfGK
    rw [ite_eq_right_of_eq_false _ _ (eq_false ht),
      ite_eq_left_of_eq_true _ _ (eq_true (dom_ax.2 ⟨hx, h1⟩))]
  rw [e]
  obtain ⟨hK, hb⟩ := hk x hx h1
  exact abs_kerN hK (Real.arccos_nonneg _) hb

/-- **`atanfGK`** around a kernel within `2^N` ulp of `arctan |x|` off the tiny inputs. -/
theorem atanfGK_spec {K : BitVec 32 → Binary32} {N : ℕ} (hN : 1 ≤ N)
    (hk : ∀ x : Binary32, Fin32 x → 1 / 2 ^ 12 ≤ |val x| →
      Fin32 (K (axOf x)) ∧
        |val (K (axOf x)) - Real.arctan (|val x|)| ≤ 2 ^ (N : ℤ) * ulp (Real.arctan (|val x|))) :
    AtanSpec32 (atanfGK K) N := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · have hA0 := abs_nonneg (val x)
    obtain ⟨h0, -⟩ := atan_bnd _ hA0
    by_cases ht : (wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat
    · have e : atanfGK K x = x := by unfold atanfGK; rw [ite_eq_left_of_eq_true _ _ (eq_true ht)]
      rw [e]
      exact ⟨hx, (odd_tiny Real.arctan_neg h0 (tiny_atan_real hA0 (tiny_lt hx ht))).trans
        (two_mono hN _)⟩
    by_cases hb : (wordOf x &&& 0x7fffffff#32).toNat < (0x4b800000#32).toNat
    · have e : atanfGK K x = sgnOr (ExecFloat.Binary.abs (K (axOf x))) (wordOf x) := by
        unfold atanfGK
        rw [ite_eq_right_of_eq_false _ _ (eq_false ht), ite_eq_left_of_eq_true _ _ (eq_true hb)]
      rw [e]
      obtain ⟨hK, hb⟩ := hk x hx (tiny_ge hx ht)
      exact odd_kerN Real.arctan_neg hx hK h0 hb
    · have hf : (wordOf x &&& 0x7fffffff#32).toNat < (0x7f800001#32).toNat :=
        lt_of_lt_of_le (fin_ax hx) (by decide)
      have e : atanfGK K x =
          sgnOr (ExecFloat.Binary.abs (ExecFloat.Binary.ofNatBits wPI2f.toNat)) (wordOf x) := by
        unfold atanfGK
        rw [ite_eq_right_of_eq_false _ _ (eq_false ht), ite_eq_right_of_eq_false _ _ (eq_false hb),
          ite_eq_left_of_eq_true _ _ (eq_true hf), pi2f_sgn]
      rw [e]
      have h24 : 2 ^ 24 ≤ |val x| := by
        rw [ax_toNat, show (0x4b800000#32).toNat = 0x4b800000 from rfl, not_lt] at hb
        have hw : wordAbs32 0x4b800000 = 2 ^ 24 := by unfold wordAbs32; norm_num
        rcases hb.lt_or_eq with hb | hb
        · rw [← hw]; exact ((word_cmp32 hx (by norm_num)).2.2 hb).le
        · rw [← hw]; exact ((word_cmp32 hx (by norm_num)).2.1 hb.symm).ge
      exact odd_kerN Real.arctan_neg hx pi2f_ok.1 h0 ((atan_big h24).trans (two_mono hN _))
  · have h1 := nan_ax hx
    have h0 : ¬ (wordOf x &&& 0x7fffffff#32).toNat < (0x4b800000#32).toNat := fun h =>
      h1 (lt_of_lt_of_le h (by decide))
    have h2 : ¬ (wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat := fun h =>
      h1 (lt_of_lt_of_le h (by decide))
    unfold atanfGK
    rw [ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_right_of_eq_false _ _ (eq_false h0),
      ite_eq_right_of_eq_false _ _ (eq_false h1)]
    exact nan32_isNaN
  · unfold atanfGK; simp +decide only [ite_false]
  · unfold atanfGK; simp +decide only [ite_false]
  · unfold atanfGK; rw [ite_eq_left_of_eq_true _ _ (eq_true (zero_tiny hx h0))]

end Mathri.Atan.Pn
