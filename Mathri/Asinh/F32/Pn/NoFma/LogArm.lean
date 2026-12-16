/-
The FMA-free log arms of the binary32 `asinhf_pN`, `acoshf_pN` and `atanhf_pN`: the kernel
(`Mathri.Asinh.ahKerN_spec`, within `κ = kerRelN φ` of `log v`) on the arguments
(`Mathri.Asinh.asn_arg`, `acn_arg`, `at_arg`, within `c` of the function in `log`), relative to
the function, from a lower bound `m` of the function on the arm, as in`Mathri.Asinh.asn_log`:

    |r - F| ≤ (κ·(1 + c/m) + c/m)·F

* `asn_log`: `2^-12 ≤ T ≤ a ≤ 2^12`, `c = 3.1u`, `m = T/(1 + T)`;
* `acn_log`: `1 + T ≤ x ≤ 2^12`, `c = 3.6u`, `m = (T + s₀)/(1 + T + s₀)` for `s₀² ≤ 2T`;
* `atn_log`: `T ≤ a < 1`, `c = 3.1u`, `m = T/(1 + T)`, halved;
* `asn_big`, `acn_big`: `ker(a, 1) = log(2a)` from `2^12`, within `κ(1 + u/8) + u/8`.
-/
module

public import Mathri.Asinh.F32.Pn.Arg
public import Mathri.Asinh.F32.Pn.NoFma.Arg
public import Mathri.Asinh.F32.Pn.NoFma.Ker
public import Mathri.Asinh.F32.Pn.Wrap
import Mathri.Asinh.F32.P2.Arg
import Mathri.Asinh.F32.P2.ArgAsinh
import Mathri.Asinh.F32.P2.ArgAcosh
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Asinh

open Mathri.F32 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem kerRelN_nonneg {φ : ℚ} (h : 0 ≤ φ) : 0 ≤ kerRelN φ := by
  unfold kerRelN
  have : (0 : ℝ) ≤ φ := by exact_mod_cast h
  positivity

/-- `ah_comb` with a relative `c`. -/
private theorem ahn_comb_rel {r L F κ c : ℝ} (hκ : 0 ≤ κ) (hF : 0 ≤ F)
    (hk : |r - L| ≤ κ * |L|) (hL : |L - F| ≤ c * F) :
    |r - F| ≤ (κ * (1 + c) + c) * F := by
  have hLF : |L| ≤ F + c * F := by
    have := abs_sub_abs_le_abs_sub L F; rw [abs_of_nonneg hF] at this; linarith only [this, hL]
  have := abs_sub_le r L F
  have h2 : κ * |L| ≤ κ * (F + c * F) := mul_le_mul_of_nonneg_left hLF hκ
  have e : (κ * (1 + c) + c) * F = κ * (F + c * F) + c * F := by ring
  rw [e]
  linarith only [this, hk, hL, h2]

/-- The kernel on `v ≥ 1/2`, `n = 0`. -/
private theorem kern0 {P : LP32Words} {ch : ℚ} {cs : List ℚ} {φ : ℚ} {N M : ℕ}
    (hI : LPN32Inst false P ch cs φ N M) {v : Binary32} (fv : Fin32 v) (hv : 1 / 2 ≤ val v) :
    Fin32 (ahKerN P v (adjW 0)) ∧
      |val (ahKerN P v (adjW 0)) - Real.log (val v)| ≤ kerRelN φ * |Real.log (val v)| := by
  obtain ⟨h1, h2⟩ := ah_ker_bits fv (by linarith only [hv, show (1 : ℝ) / 2 ^ 126 ≤ 1 / 2 by norm_num])
  have k := ahKerN_spec hI h1 h2 (n := 0) (by norm_num)
  simp only [Nat.cast_zero, zero_mul, add_zero] at k
  exact k

/-- The kernel on `v ≥ 1/2`, `n = 1`. -/
private theorem kern1 {P : LP32Words} {ch : ℚ} {cs : List ℚ} {φ : ℚ} {N M : ℕ}
    (hI : LPN32Inst false P ch cs φ N M) {v : Binary32} (fv : Fin32 v) (hv : 1 / 2 ≤ val v) :
    Fin32 (ahKerN P v (adjW 1)) ∧
      |val (ahKerN P v (adjW 1)) - Real.log (2 * val v)| ≤ kerRelN φ * |Real.log (2 * val v)| := by
  obtain ⟨h1, h2⟩ := ah_ker_bits fv (by linarith only [hv, show (1 : ℝ) / 2 ^ 126 ≤ 1 / 2 by norm_num])
  have k := ahKerN_spec hI h1 h2 (n := 1) le_rfl
  have e : Real.log (val v) + ((1 : ℕ) : ℝ) * Real.log 2 = Real.log (2 * val v) := by
    rw [Real.log_mul (by norm_num) (by linarith only [hv])]; push_cast; ring
  rw [e] at k
  exact k

/-- `A/(1 + A) ≥ T/(1 + T)` for `A ≥ T ≥ 0`. -/
private theorem fracn_mono {T A : ℝ} (hT : 0 ≤ T) (hA : T ≤ A) : T / (1 + T) ≤ A / (1 + A) := by
  rw [div_le_div_iff₀ (by linarith only [hT]) (by linarith only [hT, hA])]
  linarith only [hA]

/-- `log w ≥ (w - 1)/w`. -/
private theorem logn_ge_frac {w : ℝ} (hw : 0 < w) : (w - 1) / w ≤ Real.log w := by
  have := (Mathri.Real.log_bounds hw).1
  have e : (w - 1) / w = 1 - 1 / w := by field_simp
  linarith only [this, e]

/-! ## `asinh` -/

private theorem arsinhn_ge {A : ℝ} (hA : 0 ≤ A) : A / (1 + A) ≤ Real.arsinh A := by
  have h1 : 1 ≤ √(1 + A ^ 2) := Real.one_le_sqrt.2 (by nlinarith only [hA])
  have h2 := logn_ge_frac (w := 1 + A) (by linarith only [hA])
  have h3 : Real.log (1 + A) ≤ Real.arsinh A := by
    rw [Real.arsinh]; exact Real.log_le_log (by linarith only [hA]) (by linarith only [h1])
  rw [show 1 + A - 1 = A by ring] at h2
  linarith only [h2, h3]

/-- **The log arm of `asinh`**. -/
theorem asn_log {P : LP32Words} {ch : ℚ} {cs : List ℚ} {φ : ℚ} {N M : ℕ}
    (hI : LPN32Inst false P ch cs φ N M) {a : Binary32} (fa : Fin32 a) {T : ℝ} (hT0 : 0 < T)
    (hT : T ≤ val a) (ha1 : 1 / 2 ^ 12 ≤ val a) (ha2 : val a ≤ 2 ^ 12) :
    Fin32 (ahKerN P (ahAsVN a) (adjW 0)) ∧
      |val (ahKerN P (ahAsVN a) (adjW 0)) - Real.arsinh (val a)| ≤
        (kerRelN φ * (1 + 31 / 10 * (1 / 2 ^ 24) / (T / (1 + T))) +
          31 / 10 * (1 / 2 ^ 24) / (T / (1 + T))) * Real.arsinh (val a) := by
  obtain ⟨fv, hv1, -, hl⟩ := asn_arg fa ha1 ha2
  obtain ⟨fk, hk⟩ := kern0 hI fv hv1
  refine ⟨fk, ah_comb (kerRelN_nonneg hI.base.phi0) (div_pos hT0 (by linarith only [hT0])) ?_ hk hl⟩
  exact (fracn_mono hT0.le hT).trans (arsinhn_ge (by linarith only [hT0, hT]))

/-- **The large arm of `asinh`**. -/
theorem asn_big {P : LP32Words} {ch : ℚ} {cs : List ℚ} {φ : ℚ} {N M : ℕ}
    (hI : LPN32Inst false P ch cs φ N M) {a : Binary32} (fa : Fin32 a) (ha : 2 ^ 12 ≤ val a) :
    Fin32 (ahKerN P a (adjW 1)) ∧
      |val (ahKerN P a (adjW 1)) - Real.arsinh (val a)| ≤
        (kerRelN φ * (1 + 1 / 8 * (1 / 2 ^ 24)) + 1 / 8 * (1 / 2 ^ 24)) * Real.arsinh (val a) := by
  obtain ⟨fk, hk⟩ := kern1 hI fa (by linarith only [ha])
  obtain ⟨hb, hF⟩ := a2_asinh_big_real ha
  refine ⟨fk, ahn_comb_rel (kerRelN_nonneg hI.base.phi0) hF hk ?_⟩
  have := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 32 * (1 / 2 ^ 24) ≤ 1 / 8 * (1 / 2 ^ 24)) hF
  linarith only [hb, this]

/-! ## `acosh` -/

private theorem arcoshn_ge {X T s0 : ℝ} (hT : 0 ≤ T) (hs0 : 0 ≤ s0) (hs : s0 ^ 2 ≤ 2 * T) (hX : 1 + T ≤ X) :
    (T + s0) / (1 + T + s0) ≤ Real.arcosh X := by
  have h1 : s0 ≤ √(X ^ 2 - 1) := Real.le_sqrt_of_sq_le (by nlinarith only [hT, hX, hs])
  have h2 := logn_ge_frac (w := X + √(X ^ 2 - 1)) (by linarith only [h1, hs0, hT, hX])
  have h3 : (T + s0) / (1 + T + s0) ≤ (X + √(X ^ 2 - 1) - 1) / (X + √(X ^ 2 - 1)) := by
    rw [div_le_div_iff₀ (by linarith only [hT, hs0]) (by linarith only [h1, hs0, hT, hX])]
    nlinarith only [h1, hX, hT, hs0]
  rw [Real.arcosh]
  linarith only [h2, h3]

/-- **The log arm of `acosh`**. -/
theorem acn_log {P : LP32Words} {ch : ℚ} {cs : List ℚ} {φ : ℚ} {N M : ℕ}
    (hI : LPN32Inst false P ch cs φ N M) {x : Binary32} (fx : Fin32 x) {T s0 : ℝ} (hT0 : 0 < T)
    (hs0 : 0 ≤ s0) (hs : s0 ^ 2 ≤ 2 * T) (hT : 1 + T ≤ val x) (hx1 : 1 + 1 / 2 ^ 23 ≤ val x)
    (hx2 : val x ≤ 2 ^ 12) :
    Fin32 (ahKerN P (ahAcVN x) (adjW 0)) ∧
      |val (ahKerN P (ahAcVN x) (adjW 0)) - Real.arcosh (val x)| ≤
        (kerRelN φ * (1 + 36 / 10 * (1 / 2 ^ 24) / ((T + s0) / (1 + T + s0))) +
          36 / 10 * (1 / 2 ^ 24) / ((T + s0) / (1 + T + s0))) * Real.arcosh (val x) := by
  obtain ⟨fv, hv1, -, hl⟩ := acn_arg fx hx1 hx2
  obtain ⟨fk, hk⟩ := kern0 hI fv hv1
  refine ⟨fk, ah_comb (kerRelN_nonneg hI.base.phi0) (div_pos (by linarith only [hT0, hs0])
    (by linarith only [hT0, hs0])) (arcoshn_ge hT0.le hs0 hs hT) hk hl⟩

/-- **The large arm of `acosh`**. -/
theorem acn_big {P : LP32Words} {ch : ℚ} {cs : List ℚ} {φ : ℚ} {N M : ℕ}
    (hI : LPN32Inst false P ch cs φ N M) {x : Binary32} (fx : Fin32 x) (hx : 2 ^ 12 ≤ val x) :
    Fin32 (ahKerN P x (adjW 1)) ∧
      |val (ahKerN P x (adjW 1)) - Real.arcosh (val x)| ≤
        (kerRelN φ * (1 + 1 / 8 * (1 / 2 ^ 24)) + 1 / 8 * (1 / 2 ^ 24)) * Real.arcosh (val x) := by
  obtain ⟨fk, hk⟩ := kern1 hI fx (by linarith only [hx])
  obtain ⟨hb, hF⟩ := a2_acosh_big_real hx
  exact ⟨fk, ahn_comb_rel (kerRelN_nonneg hI.base.phi0) hF hk hb⟩

/-! ## `atanh` -/

private theorem artanhn_ge {A : ℝ} (hA0 : 0 ≤ A) (hA : A < 1) : A / (1 + A) ≤ Real.artanh A := by
  have hd : 0 < 1 - A := by linarith only [hA]
  rw [Real.artanh_eq_half_log ⟨by linarith only [hA0], hA.le⟩]
  have hw : 0 < (1 + A) / (1 - A) := div_pos (by linarith only [hA0]) hd
  have h2 := logn_ge_frac hw
  have e : ((1 + A) / (1 - A) - 1) / ((1 + A) / (1 - A)) = 2 * (A / (1 + A)) := by
    field_simp; ring
  linarith only [h2, e]

/-- **The log arm of `atanh`**, halved. -/
theorem atn_log {P : LP32Words} {ch : ℚ} {cs : List ℚ} {φ : ℚ} {N M : ℕ}
    (hI : LPN32Inst false P ch cs φ N M) (hB : kerRelN φ ≤ 1 / 4) {a : Binary32} (fa : Fin32 a)
    {T : ℝ} (hT0 : 1 / 2 ^ 12 ≤ T) (hT : T ≤ val a) (ha2 : val a ≤ 1 - 1 / 2 ^ 24) :
    Fin32 (ahKerN P (ahAtV a) (adjW 0) * d32 ahHalf) ∧
      |val (ahKerN P (ahAtV a) (adjW 0) * d32 ahHalf) - Real.artanh (val a)| ≤
        (kerRelN φ * (1 + 31 / 10 * (1 / 2 ^ 24) / (2 * (T / (1 + T)))) +
          31 / 10 * (1 / 2 ^ 24) / (2 * (T / (1 + T)))) * Real.artanh (val a) := by
  have hTp : 0 < T := lt_of_lt_of_le (by norm_num) hT0
  obtain ⟨fv, hv1, -, hl⟩ := at_arg fa (hT0.trans hT) ha2
  obtain ⟨fk, hk⟩ := kern0 hI fv (by linarith only [hv1])
  have hm : 0 < 2 * (T / (1 + T)) := by positivity
  have hF : 2 * (T / (1 + T)) ≤ 2 * Real.artanh (val a) := by
    have := (fracn_mono hTp.le hT).trans (artanhn_ge (by linarith only [hTp, hT])
      (by linarith only [ha2]))
    linarith only [this]
  have hc := ah_comb (kerRelN_nonneg hI.base.phi0) hm hF hk hl
  set r := ahKerN P (ahAtV a) (adjW 0)
  set K := kerRelN φ * (1 + 31 / 10 * (1 / 2 ^ 24) / (2 * (T / (1 + T)))) +
    31 / 10 * (1 / 2 ^ 24) / (2 * (T / (1 + T)))
  -- `r ≥ 2^-100`
  have hcm : 31 / 10 * (1 / 2 ^ 24) / (2 * (T / (1 + T))) ≤ 1 / 4 := by
    rw [div_le_iff₀ hm]
    have : (1 : ℝ) / 2 ^ 12 / (1 + 1) ≤ T / (1 + T) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith only [hTp])]; nlinarith only [hT0, hTp]
    nlinarith only [this]
  have hK : K ≤ 3 / 4 := by
    have h0 := kerRelN_nonneg hI.base.phi0
    have hc0 : 0 ≤ 31 / 10 * (1 / 2 ^ 24) / (2 * (T / (1 + T))) := by positivity
    have : kerRelN φ * (1 + 31 / 10 * (1 / 2 ^ 24) / (2 * (T / (1 + T)))) ≤ 1 / 4 * (1 + 1 / 4) :=
      mul_le_mul hB (by linarith only [hcm]) (by positivity) (by norm_num)
    simp only [K]; linarith only [this, hcm]
  have hF0 : 0 ≤ 2 * Real.artanh (val a) := by linarith only [hF, hm]
  have hr : 1 / 2 ^ 100 ≤ val r := by
    have h1 := (abs_le.1 hc).1
    have h2 : K * (2 * Real.artanh (val a)) ≤ 3 / 4 * (2 * Real.artanh (val a)) :=
      mul_le_mul_of_nonneg_right hK hF0
    have h3 : (1 : ℝ) / 2 ^ 100 ≤ 1 / 4 * (2 * (T / (1 + T))) := by
      have : (1 : ℝ) / 2 ^ 12 / (1 + 1) ≤ T / (1 + T) := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith only [hTp])]; nlinarith only [hT0, hTp]
      linarith only [this]
    linarith only [h1, h2, h3, hF]
  obtain ⟨fh, vh⟩ := half_exact fk hr
  have e : d32 ahHalf = d32 wHalf32 := rfl
  rw [e]
  refine ⟨fh, ?_⟩
  rw [vh]
  have e2 : val r / 2 - Real.artanh (val a) = (val r - 2 * Real.artanh (val a)) / 2 := by ring
  rw [e2, abs_div, abs_two]
  have e3 : K * (2 * Real.artanh (val a)) / 2 = K * Real.artanh (val a) := by ring
  linarith only [hc, e3]

end Mathri.Asinh
