/-
The binary64 programs `mathri_atanpi_p0`, `asinpi_p26` and `acospi_p26` (with FMA) on a binary32 input,
rounded to binary32 (`castFn`): faithful, with no axiom. `2^26` ulp of binary64 is `2^-26` of the
result, less than half an ulp of binary32 (`cast_near`), and a real that close rounds to within one
ulp (`Mathri.F32.NearLast.faithful`).
-/
module

public import Mathri.Atanpi.Spec
public import Mathri.Atanpi.Spec64
public import Mathri.F64.Cvt
public import Mathri.IR.Cold
import Mathri.F32.Bits
import Mathri.F32.Class
import Mathri.F32.EFT
import Mathri.F32.LastRnd
import Mathri.F32.Word
import Mathri.F64.Class
import Mathri.F64.EFT
import FloatLib.Floats.Formats.BinaryInterchange.Conversion.Cast.NaN

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `g` on `x` in binary64, rounded. -/
def castFn (name inner : String) (g : Fn1D) : Fn1 :=
  ⟨name, .rnd (.call (ps := [.f64]) inner .hot g.body (.tcons (.ext (v# 0)) .tnil))⟩

theorem castFn_run (name inner : String) (g : Fn1D) (x : Binary32) :
    (castFn name inner g).run x = rndF (g.run (extF x)) := rfl

/-! ## The conversions off the finite numbers -/

private theorem ext_nan {x : Binary32} (h : ExecFloat.Binary.isNaN x = true) :
    ExecFloat.Binary.isNaN (extF x) = true :=
  (congrArg Model.isNaN (ExecFloat.Binary.toModel_ofModel _)).trans
    (Model.isNaN_cast_of_isNaN (by decide) h)

private theorem rnd_nan {y : Binary64} (h : ExecFloat.Binary.isNaN y = true) :
    ExecFloat.Binary.isNaN (rndF y) = true :=
  (congrArg Model.isNaN (ExecFloat.Binary.toModel_ofModel _)).trans
    (Model.isNaN_cast_of_isNaN (by decide) h)

private theorem ext_inf : extF (ExecFloat.Binary.ofNatBits 0x7f800000) = ExecFloat.Binary.ofNatBits 0x7ff0000000000000 ∧
    extF (ExecFloat.Binary.ofNatBits 0xff800000) = ExecFloat.Binary.ofNatBits 0xfff0000000000000 := by
  decide +kernel

private theorem ext_one : extF (ExecFloat.Binary.ofNatBits 0x3f800000) = ExecFloat.Binary.ofNatBits 0x3ff0000000000000 ∧
    extF (ExecFloat.Binary.ofNatBits 0xbf800000) = ExecFloat.Binary.ofNatBits 0xbff0000000000000 := by
  decide +kernel

private theorem rnd_half : rndF (ExecFloat.Binary.ofNatBits 0x3fe0000000000000) = ExecFloat.Binary.ofNatBits 0x3f000000 ∧
    rndF (ExecFloat.Binary.ofNatBits 0xbfe0000000000000) = ExecFloat.Binary.ofNatBits 0xbf000000 := by
  decide +kernel

private theorem rnd_zero : rndF (extF (ExecFloat.Binary.ofNatBits 0)) = ExecFloat.Binary.ofNatBits 0 ∧
    rndF (extF (ExecFloat.Binary.ofNatBits 0x80000000)) = ExecFloat.Binary.ofNatBits 0x80000000 := by
  decide +kernel

private theorem rnd_ext_zero {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x = 0) : rndF (extF x) = x := by
  have h32 := F32.bits32_lt x
  have h := F32.word_zero hx h0
  have e := (ExecFloat.Binary.ofNatBits_toNatBits x).symm
  rcases (by omega : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 0x80000000) with h | h
  · rw [h] at e; rw [e]; exact rnd_zero.1
  · rw [h] at e; rw [e]; exact rnd_zero.2

private theorem ext_val_zero {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x = 0) : val (extF x) = 0 := by
  rw [(ext_spec hx).2, h0]

/-- Off `[-1, 1]` in binary32 is off `[-1, 1]` in binary64. -/
private theorem ext_dom {x : Binary32} (h : ¬ (F32.Fin32 x ∧ |F32.val x| ≤ 1)) :
    ¬ (Fin64 (extF x) ∧ |val (extF x)| ≤ 1) := by
  by_cases hx : F32.Fin32 x
  · obtain ⟨-, v⟩ := ext_spec hx
    rw [v]; exact fun hc => h ⟨hx, hc.2⟩
  · have hw := mt (F32.fin_iff_word x).2 hx
    have h32 := F32.bits32_lt x
    have e := (ExecFloat.Binary.ofNatBits_toNatBits x).symm
    by_cases hn : 0x7f800000 < ExecFloat.Binary.toNatBits x % 2 ^ 31
    · exact fun hc => Mathri.F64.nan_not_fin (ext_nan (F32.nan_of_word hn)) hc.1
    · rcases (by omega : ExecFloat.Binary.toNatBits x = 0x7f800000 ∨
        ExecFloat.Binary.toNatBits x = 0xff800000) with h | h
      · rw [h] at e; rw [e, ext_inf.1]
        exact fun hc => absurd hc.1 (by decide +kernel)
      · rw [h] at e; rw [e, ext_inf.2]
        exact fun hc => absurd hc.1 (by decide +kernel)

/-! ## The last rounding -/

/-- **A binary64 within `2^26` of its ulps rounds faithfully.** -/
theorem cast_near {K : Binary64} {F : ℝ} (hK : Fin64 K) (hF : |F| ≤ 4)
    (h : |val K - F| ≤ 2 ^ (26 : ℤ) * ulp F) :
    F32.Fin32 (rndF K) ∧ |F32.val (rndF K) - F| ≤ F32.ulp F := by
  by_cases hF0 : (2 : ℝ) ^ (-1000 : ℤ) ≤ |F|
  · have hA : 0 < |F| := lt_of_lt_of_le (by positivity) hF0
    obtain ⟨n, h1, h2⟩ := exists_mem_Ico_zpow hA (one_lt_two (α := ℝ))
    have h4 : -1000 < n + 1 := (zpow_lt_zpow_iff_right₀ (one_lt_two (α := ℝ))).1 (lt_of_le_of_lt hF0 h2)
    have hu : ulp F ≤ 2 ^ (-52 : ℤ) * |F| := by
      refine (ulp_le_of_lt (E := n + 1) (abs_pos.1 hA) (by omega) h2).trans ?_
      rw [show n + 1 - 53 = -52 + n by ring, zpow_add₀ two_ne_zero]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have h5 : |val K - F| ≤ 2 ^ (-26 : ℤ) * |F| := by
      refine h.trans ((mul_le_mul_of_nonneg_left hu (by positivity)).trans (le_of_eq ?_))
      rw [← mul_assoc, ← zpow_add₀ two_ne_zero]; norm_num
    have h6 : (2 : ℝ) ^ (-26 : ℤ) * |F| ≤ 2 ^ (-25 : ℤ) * |F| :=
      mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) (abs_nonneg _)
    refine F32.rndF_near.faithful hK ?_ (h5.trans h6)
    have h7 := abs_sub_abs_le_abs_sub (val K) F
    norm_num at h5 ⊢
    linarith only [h7, h5, hF]
  · have hF1 := not_le.1 hF0
    have hp : (0 : ℝ) < 2 ^ (-1000 : ℤ) := by positivity
    have hu : ulp F ≤ 2 ^ (-1052 : ℤ) :=
      (Model.ulpAt_mono fmt (by rw [abs_of_pos hp]; exact hF1.le)).trans
        (ulp_le_of_lt (v := 2 ^ (-1000 : ℤ)) (E := -999) hp.ne' (by norm_num)
          (by rw [abs_of_pos hp]; exact zpow_lt_zpow_right₀ (by norm_num) (by norm_num)))
    have h1 : |val K - F| ≤ 2 ^ (-1000 : ℤ) := by
      refine h.trans ((mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_)
      rw [← zpow_add₀ two_ne_zero]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have hs : (2 : ℝ) ^ (-1000 : ℤ) ≤ 2 ^ (-160 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h2 := abs_sub_abs_le_abs_sub (val K) F
    have h3 : |val K| ≤ 2 ^ (-159 : ℤ) := by
      rw [show (-159 : ℤ) = 1 + -160 by norm_num, zpow_add₀ two_ne_zero, zpow_one]
      linarith only [h1, h2, hs, hF1]
    obtain ⟨f, hr⟩ := F32.rndF_near hK (by
      rw [F32.posMax_eq]
      refine h3.trans ?_
      have : (2 : ℝ) ^ (-159 : ℤ) ≤ 1 := by norm_num
      have h8 : (1 : ℝ) ≤ 16777215 * 2 ^ (104 : ℤ) := by norm_num
      exact this.trans h8)
    refine ⟨f, ?_⟩
    have h4 := hr.trans (F32.round_err (val K))
    obtain ⟨c, hc, hc', -⟩ := F32.ulp_spec F
    have h5 : (2 : ℝ) ^ (-149 : ℤ) ≤ F32.ulp F := by
      rw [hc']; exact zpow_le_zpow_right₀ (by norm_num) hc
    have h6 := abs_sub_le (F32.val (rndF K)) (val K) F
    have h7 : F32.u * |val K| ≤ 1 * |val K| := mul_le_mul_of_nonneg_right (by norm_num [F32.u]) (abs_nonneg _)
    have h9 : F32.η = 2 ^ (-150 : ℤ) := by norm_num [F32.η]
    have h10 : (2 : ℝ) ^ (-149 : ℤ) = 2 * 2 ^ (-150 : ℤ) := by
      rw [show (-149 : ℤ) = 1 + -150 by norm_num, zpow_add₀ two_ne_zero, zpow_one]
    have h11 : (2 : ℝ) ^ (-159 : ℤ) = 2 ^ (-150 : ℤ) / 512 := by
      rw [show (-159 : ℤ) = -150 + -9 by norm_num, zpow_add₀ two_ne_zero]; norm_num
    have h12 : (2 : ℝ) ^ (-160 : ℤ) = 2 ^ (-150 : ℤ) / 1024 := by
      rw [show (-160 : ℤ) = -150 + -10 by norm_num, zpow_add₀ two_ne_zero]; norm_num
    have h13 : (0 : ℝ) < 2 ^ (-150 : ℤ) := by positivity
    rw [h9] at h4
    rw [h11] at h3; rw [h12] at hs; rw [h10] at h5
    clear h9 h10 h11 h12 hu hF0 hF1 hr hp
    generalize (2 : ℝ) ^ (-150 : ℤ) = t at *
    generalize (2 : ℝ) ^ (-1000 : ℤ) = s at *
    linarith only [h1, h3, h4, h5, h6, h7, hs, h13]

private theorem p_le {p : ℤ} (hp : p ≤ 26) {F d : ℝ} (h : d ≤ 2 ^ p * ulp F) : d ≤ 2 ^ (26 : ℤ) * ulp F :=
  h.trans (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hp)
    (by obtain ⟨c, -, hc, -⟩ := ulp_spec F; rw [hc]; positivity))

/-! ## The promises -/

theorem castAtanpi_spec {f : Binary64 → Binary64} {p : ℤ} (hp : p ≤ 26) (h : AtanpiSpec64 f p) :
    AtanpiSpec32 (fun x => rndF (f (extF x))) 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun x hx => ?_, fun x hx => rnd_nan (h2 _ (ext_nan hx)), ?_, ?_, fun x hx h0 => ?_⟩
  · obtain ⟨fe, ve⟩ := ext_spec hx
    obtain ⟨fK, hK⟩ := h1 _ fe
    rw [ve] at hK
    rw [zpow_zero, one_mul]
    refine cast_near fK ?_ (p_le hp hK)
    have p0 := Real.pi_pos
    unfold atanpiR
    rw [abs_div, abs_of_pos p0, div_le_iff₀ p0]
    have a1 := Real.arctan_lt_pi_div_two (F32.val x)
    have a2 := Real.neg_pi_div_two_lt_arctan (F32.val x)
    rw [abs_le]; constructor <;> linarith only [a1, a2, p0]
  · dsimp only; rw [ext_inf.1, h3]; exact rnd_half.1
  · dsimp only; rw [ext_inf.2, h4]; exact rnd_half.2
  · dsimp only; rw [h5 _ (ext_spec hx).1 (ext_val_zero hx h0)]; exact rnd_ext_zero hx h0

theorem castAsinpi_spec {f : Binary64 → Binary64} {p : ℤ} (hp : p ≤ 26) (h : AsinpiSpec64 f p) :
    AsinpiSpec32 (fun x => rndF (f (extF x))) 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun x hx hx1 => ?_, fun x hx => rnd_nan (h2 _ (ext_dom hx)), fun x hx h0 => ?_, ?_, ?_⟩
  · obtain ⟨fe, ve⟩ := ext_spec hx
    obtain ⟨fK, hK⟩ := h1 _ fe (by rw [ve]; exact hx1)
    rw [ve] at hK
    rw [zpow_zero, one_mul]
    refine cast_near fK ?_ (p_le hp hK)
    have p0 := Real.pi_pos
    unfold asinpiR
    rw [abs_div, abs_of_pos p0, div_le_iff₀ p0]
    have a1 := Real.arcsin_le_pi_div_two (F32.val x)
    have a2 := Real.neg_pi_div_two_le_arcsin (F32.val x)
    rw [abs_le]; constructor <;> linarith only [a1, a2, p0]
  · dsimp only; rw [h3 _ (ext_spec hx).1 (ext_val_zero hx h0)]; exact rnd_ext_zero hx h0
  · dsimp only; rw [ext_one.1, h4]; exact rnd_half.1
  · dsimp only; rw [ext_one.2, h5]; exact rnd_half.2

theorem castAcospi_spec {f : Binary64 → Binary64} {p : ℤ} (hp : p ≤ 26) (h : AcospiSpec64 f p) :
    AcospiSpec32 (fun x => rndF (f (extF x))) 0 := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun x hx hx1 => ?_, fun x hx => rnd_nan (h2 _ (ext_dom hx))⟩
  obtain ⟨fe, ve⟩ := ext_spec hx
  obtain ⟨fK, hK⟩ := h1 _ fe (by rw [ve]; exact hx1)
  rw [ve] at hK
  rw [zpow_zero, one_mul]
  refine cast_near fK ?_ (p_le hp hK)
  have p0 := Real.pi_pos
  unfold acospiR
  rw [abs_div, abs_of_pos p0, div_le_iff₀ p0, abs_of_nonneg (Real.arccos_nonneg _)]
  linarith only [Real.arccos_le_pi (F32.val x), p0]

private theorem castFn_eq (name inner : String) (g : Fn1D) :
    (castFn name inner g).run = fun x => rndF (g.run (extF x)) := funext (castFn_run name inner g)

/-- The programs, for any `g`: `rfl` would unfold a given one. -/
theorem castFn_atanpi (name inner : String) (g : Fn1D) {p : ℤ} (hp : p ≤ 26) (h : AtanpiSpec64 g.run p) :
    AtanpiSpec32 (castFn name inner g).run 0 := by
  rw [castFn_eq]; exact castAtanpi_spec hp h

theorem castFn_asinpi (name inner : String) (g : Fn1D) {p : ℤ} (hp : p ≤ 26) (h : AsinpiSpec64 g.run p) :
    AsinpiSpec32 (castFn name inner g).run 0 := by
  rw [castFn_eq]; exact castAsinpi_spec hp h

theorem castFn_acospi (name inner : String) (g : Fn1D) {p : ℤ} (hp : p ≤ 26) (h : AcospiSpec64 g.run p) :
    AcospiSpec32 (castFn name inner g).run 0 := by
  rw [castFn_eq]; exact castAcospi_spec hp h

end Mathri.Atanpi
