/-
`mathri_atanf_p0`, `mathri_asinf_p0_any` and `mathri_acosf_p0_any` are faithful in every rounding
mode (`atanfFnW_faithful`, `asinfFnW_faithful`, `acosfFnW_faithful`), with no axiom, and so in
round-to-nearest (`…_rn`).

A kernel within `2^-26·F` of `F ≥ 0` (`Mathri.Atan.F32.AnyMode.Kernel` gives `2^-30`), rounded at
least as close as `RN` (`F32.NearLast`: on the words, `F32.rndWF_spec`, or by the hardware in
round-to-nearest), is within an ulp of `F` (`F32.faithful_of_le`); `abs` keeps that. The odd
functions put the sign of `x` back, and return `x` itself below `2^-12`
(`Mathri.Atan.F32.AnyMode.Tiny`), which also gives `±0` on `±0`. `asinfGW_faithful` and
`acosfGW_faithful` state this for any kernel and rounding.
-/
module

public import Mathri.Atan.F32.AnyMode.Kernel
public import Mathri.Atan.F32.AnyMode.Tiny
import Mathri.Sin.F32.P0.Faithful
import Mathri.F32.RndW
public import Mathri.F32.LastRnd
import Mathri.F64.Err
import Mathri.Sin.F32.P0.CW

@[expose] public section

namespace Mathri.Atan

set_option exponentiation.threshold 2000

open Mathri.IR Mathri.Sin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (ax_toNat fin_ax nan32_isNaN nan_ax sgnOr wordOf)

/-- A kernel within `2^-26·F` of `F ∈ [0, 4]`, rounded by `R` and made nonnegative: within an ulp
of `F`. -/
private theorem rndW_abs {R : Binary64 → Binary32} (hR : F32.NearLast R) {K : Binary64} {F : ℝ}
    (hK : Fin64 K) (hF0 : 0 ≤ F) (hF4 : F ≤ 4) (hb : |val K - F| ≤ F / 2 ^ 26) :
    F32.Fin32 (ExecFloat.Binary.abs (R K)) ∧
      |F32.val (ExecFloat.Binary.abs (R K)) - F| ≤ F32.ulp F := by
  have hKa : |val K| ≤ 5 := by
    have := abs_le_of_sub hb; rw [abs_of_nonneg hF0] at this; linarith only [this, hF4]
  obtain ⟨f, hw⟩ := hR hK (hKa.trans (by rw [F32.posMax_eq]; norm_num))
  have hu := F32.half_ulp_rel F
  rw [abs_of_nonneg hF0] at hu
  have h1 : F / 2 ^ 26 ≤ 2 ^ (-25 : ℤ) * F := by
    rw [show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num]; linarith only [hF0]
  have hf := F32.faithful_of_le hw (hb.trans (h1.trans hu))
  refine ⟨F32.abs_fin f, ?_⟩
  rw [F32.val_abs f]
  refine le_trans ?_ hf
  have := abs_abs_sub_abs_le (F32.val (R K)) F
  rwa [abs_of_nonneg (a := F) hF0] at this

/-- The odd functions off the tiny branch: the sign of `x` on a nonnegative result within an ulp
of `g |x|`. -/
private theorem oddW_faithful {R : Binary64 → Binary32} (hR : F32.NearLast R) {g : ℝ → ℝ}
    (hodd : ∀ t, g (-t) = -g t) {x : Binary32} (hx : F32.Fin32 x)
    {K : Binary64} (hK : Fin64 K) (hF0 : 0 ≤ g (|F32.val x|)) (hF4 : g (|F32.val x|) ≤ 4)
    (hb : |val K - g (|F32.val x|)| ≤ g (|F32.val x|) / 2 ^ 26) :
    F32.Fin32 (sgnOr (ExecFloat.Binary.abs (R K)) (wordOf x)) ∧
      |F32.val (sgnOr (ExecFloat.Binary.abs (R K)) (wordOf x)) - g (F32.val x)| ≤
        2 ^ (0 : ℤ) * F32.ulp (g (F32.val x)) := by
  obtain ⟨f, e⟩ := rndW_abs hR hK hF0 hF4 hb
  obtain ⟨f', e'⟩ := odd_sign hodd hx f
  refine ⟨f', ?_⟩
  rw [e', abs_mul, zpow_zero, one_mul]
  have hu : F32.ulp (g (F32.val x)) = F32.ulp (g (|F32.val x|)) := by
    obtain ⟨hs0, hs1, -, -⟩ := F32.val_word_sign x hx
    by_cases h : ExecFloat.Binary.toNatBits x < 2 ^ 31
    · rw [abs_of_nonneg (hs0 h)]
    · rw [abs_of_nonpos (hs1 (by omega)), hodd, ulp_neg]
  rw [hu]
  have : |(if ExecFloat.Binary.toNatBits x < 2 ^ 31 then (1 : ℝ) else -1)| = 1 := by
    split_ifs <;> simp
  rw [this, one_mul]; exact e

/-- `2^-30` is within `2^-26`. -/
private theorem rel30 {K F : ℝ} (hF0 : 0 ≤ F) (h : |K - F| ≤ F / 2 ^ 30) : |K - F| ≤ F / 2 ^ 26 :=
  h.trans (by linarith only [hF0])

/-- The tiny branch: `x` itself, within `2^-24·g |x|` of `g |x|`. -/
private theorem oddW_tiny {g : ℝ → ℝ} (hodd : ∀ t, g (-t) = -g t) {x : Binary32}
    (hF0 : 0 ≤ g (|F32.val x|))
    (hb : |(|F32.val x|) - g (|F32.val x|)| ≤ 1 / 2 ^ 24 * g (|F32.val x|)) :
    |F32.val x - g (F32.val x)| ≤ 2 ^ (0 : ℤ) * F32.ulp (g (F32.val x)) := by
  rw [zpow_zero, one_mul]
  have hu := F32.ulp_ge (g (F32.val x))
  rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at hu
  rcases le_total 0 (F32.val x) with h | h
  · rw [abs_of_nonneg h] at hb hF0
    rw [abs_of_nonneg hF0] at hu
    exact hb.trans hu
  · have ex : F32.val x = -|F32.val x| := by rw [abs_of_nonpos h, neg_neg]
    generalize |F32.val x| = a at ex hb hF0
    rw [ex, hodd, ulp_neg, show -a - -g a = -(a - g a) by ring, abs_neg]
    rw [ex, hodd, abs_neg, abs_of_nonneg hF0, ulp_neg] at hu
    exact hb.trans hu

/-- A zero `x` is in the tiny branch. -/
private theorem zero_tiny {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x = 0) :
    (wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat := by
  obtain ⟨-, -, hnz, -⟩ := F32.val_word_sign x hx
  have hw : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by by_contra h; exact hnz h h0
  rw [ax_toNat, hw]; decide

/-! ## atanf -/

private theorem atanfGW_ends (ker : BitVec 32 → Binary64) : AtanEnds32 (atanfGW ker) := by
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · have h1 := nan_ax hx
    have h0 : ¬ (wordOf x &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat := fun h =>
      h1 (lt_of_lt_of_le h (by decide))
    have h2 : ¬ (wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat := fun h =>
      h1 (lt_of_lt_of_le h (by decide))
    unfold atanfGW
    rw [ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_right_of_eq_false _ _ (eq_false h0),
      ite_eq_right_of_eq_false _ _ (eq_false h1)]
    exact nan32_isNaN
  · unfold atanfGW; simp +decide only [ite_true, ite_false]
  · unfold atanfGW; simp +decide only [ite_true, ite_false]
  · unfold atanfGW; rw [ite_eq_left_of_eq_true _ _ (eq_true (zero_tiny hx h0))]

/-- **`mathri_atanf_p0` is faithful in every rounding mode**, with no axiom. -/
theorem atanfFnW_faithful {W : AtWords} {c1 c2 c3 : ℚ} {d : ℕ} (hI : AtInst W c1 c2 c3 d)
    (name : String) (m : Mode) : AtanSpec32 ((atanfFnW W name).runM m) 0 := by
  have hrun : (atanfFnW W name).runM m = atanfGW (atanKerM m W) :=
    funext (atanfFnW_runM m W name)
  rw [hrun]
  refine ⟨fun x hx => ?_, atanfGW_ends _⟩
  have hA0 := abs_nonneg (F32.val x)
  obtain ⟨h0, h2⟩ := atan_bnd _ hA0
  by_cases ht : (wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat
  · have e : atanfGW (atanKerM m W) x = x := by
      unfold atanfGW; rw [ite_eq_left_of_eq_true _ _ (eq_true ht)]
    rw [e]
    exact ⟨hx, oddW_tiny Real.arctan_neg h0 (tiny_atan_real hA0 (tiny_lt hx ht))⟩
  · have e : atanfGW (atanKerM m W) x = sgnOr (ExecFloat.Binary.abs (F32.rndWF
        (atanKerM m W (wordOf x &&& 0x7fffffff#32)))) (wordOf x) := by
      unfold atanfGW
      rw [ite_eq_right_of_eq_false _ _ (eq_false ht),
        ite_eq_left_of_eq_true _ _ (eq_true (fin_ax hx))]
    rw [e]
    obtain ⟨hK, hb⟩ := atanKerM_spec m hI hx (tiny_ge hx ht)
    exact oddW_faithful F32.rndWF_near Real.arctan_neg hx hK h0 h2 (rel30 h0 hb)

/-- The same in round-to-nearest, for `Mathri.Atan.CertifiedAtanf`. -/
theorem atanfFnW_faithful_rn {W : AtWords} {c1 c2 c3 : ℚ} {d : ℕ} (hI : AtInst W c1 c2 c3 d)
    (name : String) : AtanSpec32 (atanfFnW W name).run 0 := by
  have h := atanfFnW_faithful hI name .nearest
  rwa [show (atanfFnW W name).runM .nearest = (atanfFnW W name).run from
    funext (Fn1.runM_nearest _)] at h

/-! ## asinf and acosf -/

/-- `asinf` around a kernel within `2^-26·arcsin |x|` of `arcsin |x|` (for `2^-12 ≤ |x| ≤ 1`), its
last rounding `R`, is faithful. -/
theorem asinfGW_faithful {R : Binary64 → Binary32} (hR : F32.NearLast R)
    {ker : BitVec 32 → Binary64}
    (hk : ∀ x : Binary32, F32.Fin32 x → |F32.val x| ≤ 1 → 1 / 2 ^ 12 ≤ |F32.val x| →
      Fin64 (ker (wordOf x &&& 0x7fffffff#32)) ∧
        |val (ker (wordOf x &&& 0x7fffffff#32)) - Real.arcsin (|F32.val x|)| ≤
          Real.arcsin (|F32.val x|) / 2 ^ 26) :
    AsinSpec32 (asinfGW R ker) 0 := by
  have hnan : ArcNaN32 (asinfGW R ker) := arcNaN fun x h => by
    have h2 : ¬ (wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat := fun h' =>
      h (lt_of_lt_of_le h' (by decide))
    unfold asinfGW
    rw [ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_right_of_eq_false _ _ (eq_false h)]
  refine ⟨fun x hx h1 => ?_, hnan, fun x hx h0 => ?_⟩
  · have hA0 := abs_nonneg (F32.val x)
    obtain ⟨h0, h2⟩ := asin_bnd _ hA0
    by_cases ht : (wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat
    · have e : asinfGW R ker x = x := by
        unfold asinfGW; rw [ite_eq_left_of_eq_true _ _ (eq_true ht)]
      rw [e]
      exact ⟨hx, oddW_tiny Real.arcsin_neg h0 (tiny_asin_real hA0 (tiny_lt hx ht))⟩
    · have e : asinfGW R ker x = sgnOr (ExecFloat.Binary.abs (R
          (ker (wordOf x &&& 0x7fffffff#32)))) (wordOf x) := by
        unfold asinfGW
        rw [ite_eq_right_of_eq_false _ _ (eq_false ht),
          ite_eq_left_of_eq_true _ _ (eq_true (dom_ax.2 ⟨hx, h1⟩))]
      rw [e]
      obtain ⟨hK, hb⟩ := hk x hx h1 (tiny_ge hx ht)
      exact oddW_faithful hR Real.arcsin_neg hx hK h0 h2 hb
  · unfold asinfGW; rw [ite_eq_left_of_eq_true _ _ (eq_true (zero_tiny hx h0))]

/-- `acosf` around a kernel within `2^-26·arccos x` of `arccos x` (for `|x| ≤ 1`), its last
rounding `R`, is faithful. -/
theorem acosfGW_faithful {R : Binary64 → Binary32} (hR : F32.NearLast R)
    {ker : BitVec 32 → Binary64}
    (hk : ∀ x : Binary32, F32.Fin32 x → |F32.val x| ≤ 1 →
      Fin64 (ker (wordOf x)) ∧
        |val (ker (wordOf x)) - Real.arccos (F32.val x)| ≤ Real.arccos (F32.val x) / 2 ^ 26) :
    AcosSpec32 (acosfGW R ker) 0 := by
  refine ⟨fun x hx h1 => ?_, arcNaN fun x h => by
    unfold acosfGW; rw [ite_eq_right_of_eq_false _ _ (eq_false h)]⟩
  have e : acosfGW R ker x = ExecFloat.Binary.abs (R (ker (wordOf x))) := by
    unfold acosfGW; rw [ite_eq_left_of_eq_true _ _ (eq_true (dom_ax.2 ⟨hx, h1⟩))]
  rw [e, zpow_zero, one_mul]
  obtain ⟨hK, hb⟩ := hk x hx h1
  obtain ⟨h0, h2⟩ := acos_bnd (F32.val x)
  exact rndW_abs hR hK h0 h2 hb

/-- **`mathri_asinf_p0_any` is faithful in every rounding mode**, with no axiom. -/
theorem asinfFnW_faithful {W : AtWords} {c1 c2 c3 : ℚ} {d : ℕ} (hI : AtInst W c1 c2 c3 d)
    (name : String) (m : Mode) : AsinSpec32 ((asinfFnW W name).runM m) 0 := by
  rw [show (asinfFnW W name).runM m = asinfGW F32.rndWF (asinKerM m W) from
    funext (asinfFnW_runM m W name)]
  refine asinfGW_faithful F32.rndWF_near fun x hx h1 h12 => ?_
  obtain ⟨hK, hb⟩ := asinKerM_spec m hI hx h1 h12
  exact ⟨hK, rel30 (Real.arcsin_nonneg.2 (abs_nonneg _)) hb⟩

/-- The same in round-to-nearest. -/
theorem asinfFnW_faithful_rn {W : AtWords} {c1 c2 c3 : ℚ} {d : ℕ} (hI : AtInst W c1 c2 c3 d)
    (name : String) : AsinSpec32 (asinfFnW W name).run 0 := by
  have h := asinfFnW_faithful hI name .nearest
  rwa [show (asinfFnW W name).runM .nearest = (asinfFnW W name).run from
    funext (Fn1.runM_nearest _)] at h

/-- **`mathri_acosf_p0_any` is faithful in every rounding mode**, with no axiom. -/
theorem acosfFnW_faithful {W : AtWords} {c1 c2 c3 : ℚ} {d : ℕ} (hI : AtInst W c1 c2 c3 d)
    (name : String) (m : Mode) : AcosSpec32 ((acosfFnW W name).runM m) 0 := by
  rw [show (acosfFnW W name).runM m = acosfGW F32.rndWF (acosKerM m W) from
    funext (acosfFnW_runM m W name)]
  refine acosfGW_faithful F32.rndWF_near fun x hx h1 => ?_
  obtain ⟨hK, hb⟩ := acosKerM_spec m hI hx h1
  exact ⟨hK, rel30 (acos_bnd _).1 hb⟩

/-- The same in round-to-nearest. -/
theorem acosfFnW_faithful_rn {W : AtWords} {c1 c2 c3 : ℚ} {d : ℕ} (hI : AtInst W c1 c2 c3 d)
    (name : String) : AcosSpec32 (acosfFnW W name).run 0 := by
  have h := acosfFnW_faithful hI name .nearest
  rwa [show (acosfFnW W name).runM .nearest = (acosfFnW W name).run from
    funext (Fn1.runM_nearest _)] at h

end Mathri.Atan
