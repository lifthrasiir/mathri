/-
**The accurate paths of the correctly rounded binary64 `asinpi` and `acospi` round right** (axioms
`Mathri.TMD.asinpi_tmd`, `acospi_tmd`), and their truncating versions enclose (axioms
`Mathri.TMD.asinpi_in_tmd`, `acospi_in_tmd`).

`V` is `asin`'s (for `2^-60 ≤ |x| < 1`) or `acos`'s (for `2^-55 ≤ |x| < 1`), within
`2^-130·φ·F + 10` of `φ·F` (`φ = arcsin|x|` or `arccos x`, `F = 2^190`; `Mathri.Atan.arc_comb_sub`
and its kin); the product by `IP = ⌊2^192/π⌋` and the truncation add at most `2^37` to
`N ≈ (φ/π)·2^224 ≥ 2^162.3`, so `N` is within `2^-120` (relative) of `(φ/π)·2^224`
(`pi_out_N130`), inside the axioms' `2^-117`.
-/
module

public import Mathri.Atanpi.F64.LinAsin
public import Mathri.Atan.F64.CR.AccSpecSin
public import Mathri.Log2.F64.IN.AccOut
public import Mathri.F64.EndsZ
import Mathri.Atanpi.F64.AccSin
import Mathri.Atanpi.F64.AccSpec
import Mathri.Atanpi.F64.CR.TMD
import Mathri.Atanpi.F64.IN.TMD
import Mathri.Atanpi.F64.TinySpec
import Mathri.Atan.F64.CR.AccSpec
import Mathri.Atan.F64.CR.AccSpecErr
import Mathri.Atan.F64.CR.LinPre
import Mathri.F64.Exact
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atanpi

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Atan _root_.Real

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- **The product by `1/π`**, `V` within `2^-130·φ·F + 10` of `φ·F`, `0.99·2^-60 ≤ φ ≤ 3.2`:
`N = ⌊V·IP/2^158⌋` is in range and within `2^-120·f·2^224` of `f·2^224`, `f = φ/π`. -/
theorem pi_out_N130 {V : ℕ} {φ : ℝ} (hφ0 : 99 / 100 / 2 ^ 60 ≤ φ) (hφ1 : φ ≤ 16 / 5)
    (hV : |(V : ℝ) - φ * 2 ^ 190| ≤ φ * 2 ^ 190 / 2 ^ 130 + 10) :
    V < 2 ^ 192 ∧ 2 ^ 162 ≤ V * tpIP / 2 ^ 158 ∧ V * tpIP / 2 ^ 158 < 2 ^ 225 ∧ 0 < φ / π ∧
      |((V * tpIP / 2 ^ 158 : ℕ) : ℝ) / 2 ^ 224 - φ / π| ≤ φ / π / 2 ^ 120 := by
  obtain ⟨q1, q2⟩ := tpIP_pi
  have hp := pi_pos
  have hp3 := pi_gt_three
  have hp4 : π < 63 / 20 := by have := pi_lt_d2; norm_num at this ⊢; linarith only [this]
  have hV' := abs_le.1 hV
  have hVr : (V : ℝ) < 2 ^ 192 := by linarith only [hV'.2, hφ1]
  have hVlt : V < 2 ^ 192 := by exact_mod_cast hVr
  set u : ℝ := 1 / π with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u < 1 / 3 := by rw [hu]; exact one_div_lt_one_div_of_lt (by norm_num) hp3
  have hu2 : 1 / (63 / 20) < u := by rw [hu]; exact one_div_lt_one_div_of_lt hp hp4
  set N := V * tpIP / 2 ^ 158 with hN
  set q : ℝ := (tpIP : ℝ) / 2 ^ 192
  have hV0 : (0 : ℝ) ≤ V := Nat.cast_nonneg _
  have hN1 : (N : ℝ) ≤ V * q * 2 ^ 34 := by
    have : ((N * 2 ^ 158 : ℕ) : ℝ) ≤ ((V * tpIP : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self _ _
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at this
    have e : (V : ℝ) * q * 2 ^ 34 = (V : ℝ) * tpIP / 2 ^ 158 := by ring
    rw [e, le_div_iff₀ (by positivity)]; exact this
  have hN2 : (V : ℝ) * q * 2 ^ 34 < N + 1 := by
    have : ((V * tpIP : ℕ) : ℝ) < (((N + 1) * 2 ^ 158 : ℕ) : ℝ) := by
      exact_mod_cast (show V * tpIP < (N + 1) * 2 ^ 158 by
        rw [add_mul, one_mul]; exact Nat.lt_div_mul_add (by positivity))
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at this
    have e : (V : ℝ) * q * 2 ^ 34 = (V : ℝ) * tpIP / 2 ^ 158 := by ring
    rw [e, div_lt_iff₀ (by positivity)]; exact this
  have hq1 : (V : ℝ) * q ≤ V * u := mul_le_mul_of_nonneg_left q1 hV0
  have hq2 : (V : ℝ) * u ≤ V * q + 2 ^ 192 / 2 ^ 192 := by
    have h := mul_le_mul_of_nonneg_left (show u ≤ q + 1 / 2 ^ 192 by
      rw [show q + 1 / 2 ^ 192 = ((tpIP : ℝ) + 1) / 2 ^ 192 by ring]; exact q2.le) hV0
    have h2 : (V : ℝ) * (1 / 2 ^ 192) ≤ 2 ^ 192 / 2 ^ 192 := by
      rw [mul_one_div]; exact div_le_div_of_nonneg_right hVr.le (by positivity)
    linarith only [h, h2]
  set f : ℝ := φ * u with hf
  have hf0 : 99 / 100 / 2 ^ 60 * (1 / (63 / 20)) ≤ f := by
    rw [hf]; exact mul_le_mul hφ0 hu2.le (by norm_num) (by linarith only [hφ0])
  have hVu1 : (V : ℝ) * u - f * 2 ^ 190 ≤ f * 2 ^ 190 / 2 ^ 130 + 10 * u := by
    have := mul_le_mul_of_nonneg_right hV'.2 hu0.le
    rw [hf]; nlinarith only [this]
  have hVu2 : -(f * 2 ^ 190 / 2 ^ 130 + 10 * u) ≤ (V : ℝ) * u - f * 2 ^ 190 := by
    have := mul_le_mul_of_nonneg_right hV'.1 hu0.le
    rw [hf]; nlinarith only [this]
  have hNf : |(N : ℝ) - f * 2 ^ 224| ≤ f * 2 ^ 224 / 2 ^ 130 + 2 ^ 37 := by
    rw [abs_le]; constructor <;> nlinarith only [hN1, hN2, hq1, hq2, hVu1, hVu2, hu1, hu0]
  have hNlo : 2 ^ 162 ≤ N := by
    have : (2 : ℝ) ^ 162 ≤ N := by nlinarith only [hNf, hf0, abs_le.1 hNf]
    exact_mod_cast this
  refine ⟨hVlt, hNlo, mulIP_lt hVlt, by positivity, ?_⟩
  have hff : φ / π = f := by rw [hf, hu, mul_one_div]
  rw [hff]
  have e : (N : ℝ) / 2 ^ 224 - f = ((N : ℝ) - f * 2 ^ 224) / 2 ^ 224 := by field_simp
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 224), div_le_iff₀ (by positivity)]
  have h37 : (2 : ℝ) ^ 37 ≤ f * 2 ^ 224 / 2 ^ 125 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith only [hf0]
  have : f * 2 ^ 224 / 2 ^ 130 + f * 2 ^ 224 / 2 ^ 125 ≤ f / 2 ^ 120 * 2 ^ 224 := by
    have hfp : 0 ≤ f * 2 ^ 224 := by nlinarith only [hf0]
    rw [show f / 2 ^ 120 * 2 ^ 224 = f * 2 ^ 224 / 2 ^ 120 by ring,
      div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hfp]
  linarith only [hNf, this, h37]

/-- `±N/2^224` within `|g|/2^k` of `g = ±f`, `k ≤ 120`. -/
private theorem pi_out_near' {N : ℕ} {f g : ℝ} {s : Bool} {k : ℕ} (hk : k ≤ 120) (hfp : 0 < f)
    (hN : |(N : ℝ) / 2 ^ 224 - f| ≤ f / 2 ^ 120) (hg : g = (if s then -1 else 1) * f) :
    |(if s then -1 else 1) * ((N : ℝ) / 2 ^ 224) - g| ≤ |g| / 2 ^ k := by
  have h1 : |(if s then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> simp
  have hga : |g| = f := by rw [hg, abs_mul, h1, one_mul, abs_of_pos hfp]
  rw [hga, hg, ← mul_sub, abs_mul, h1, one_mul]
  exact hN.trans (div_le_div_of_nonneg_left hfp.le (by positivity) (pow_le_pow_right₀ (by norm_num) hk))

/-- **The output rounds right**: as `pi_out_N130`, under the table-maker's bound `2^-k`, `k ≤ 120`. -/
theorem pi_out_round130 {V : ℕ} {φ g : ℝ} {s : Bool} {k : ℕ} (hk : k ≤ 120)
    (hφ0 : 99 / 100 / 2 ^ 60 ≤ φ) (hφ1 : φ ≤ 16 / 5)
    (hV : |(V : ℝ) - φ * 2 ^ 190| ≤ φ * 2 ^ 190 / 2 ^ 130 + 10)
    (hg : g = (if s then -1 else 1) * (φ / π))
    (hT : Model.roundAt fmt (g - |g| / 2 ^ k) = Model.roundAt fmt (g + |g| / 2 ^ k)) :
    V < 2 ^ 192 ∧ 2 ^ 162 ≤ V * tpIP / 2 ^ 158 ∧
      Fin64 (ExecFloat.Binary.ofNatBits (Mathri.F64.c64Bits (V * tpIP / 2 ^ 158) s) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (Mathri.F64.c64Bits (V * tpIP / 2 ^ 158) s) : Binary64) =
        Model.roundAt fmt g := by
  obtain ⟨hVlt, hNlo, hNhi, hfp, hN⟩ := pi_out_N130 hφ0 hφ1 hV
  obtain ⟨fin, vN⟩ := Mathri.F64.c64Bits_spec hNlo hNhi s
  refine ⟨hVlt, hNlo, fin, ?_⟩
  have hsg : (if s then -1 else 1) * Model.roundAt fmt ((V * tpIP / 2 ^ 158 : ℕ) / 2 ^ 224 : ℝ) =
      Model.roundAt fmt ((if s then -1 else 1) * ((V * tpIP / 2 ^ 158 : ℕ) / 2 ^ 224 : ℝ)) := by
    cases s
    · simp
    · simp only [ite_true, neg_one_mul, Model.roundAt_neg_nearest]
  rw [vN, hsg]
  have h1 : |(if s then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> simp
  have hga : |g| = φ / π := by rw [hg, abs_mul, h1, one_mul, abs_of_pos hfp]
  exact round_eq_of_tmd64 (by rw [hga]; positivity) hT (pi_out_near' hk hfp hN hg)

/-- **The truncated output encloses `g`**: as `pi_out_N130`, under the strict bound. -/
theorem pi_out_trunc130 {V : ℕ} {φ g : ℝ} {s : Bool} {k : ℕ} (hk : k ≤ 120)
    (hφ0 : 99 / 100 / 2 ^ 60 ≤ φ) (hφ1 : φ ≤ 16 / 5)
    (hV : |(V : ℝ) - φ * 2 ^ 190| ≤ φ * 2 ^ 190 / 2 ^ 130 + 10)
    (hg : g = (if s then -1 else 1) * (φ / π))
    (hax : ∀ y : Binary64, Fin64 y → |g| / 2 ^ k < |val y - g|) :
    V < 2 ^ 192 ∧ 2 ^ 162 ≤ V * tpIP / 2 ^ 158 ∧
      Fin64 (ExecFloat.Binary.ofNatBits (Mathri.Log2.c64BitsZ (V * tpIP / 2 ^ 158) s) : Binary64) ∧
      Encl (endsSF (ExecFloat.Binary.ofNatBits (Mathri.Log2.c64BitsZ (V * tpIP / 2 ^ 158) s))
          (BitVec.ofNat 64 (Mathri.Log2.c64BitsZ (V * tpIP / 2 ^ 158) s))).1
        (endsSF (ExecFloat.Binary.ofNatBits (Mathri.Log2.c64BitsZ (V * tpIP / 2 ^ 158) s))
          (BitVec.ofNat 64 (Mathri.Log2.c64BitsZ (V * tpIP / 2 ^ 158) s))).2 g := by
  obtain ⟨hVlt, hNlo, hNhi, hfp, hN⟩ := pi_out_N130 hφ0 hφ1 hV
  set N := V * tpIP / 2 ^ 158
  have hzY : |(if s then -1 else 1) * ((((N * 2 ^ 32 : ℕ) : ℝ)) / 2 ^ 256) - g| ≤ |g| / 2 ^ k := by
    have e : (((N * 2 ^ 32 : ℕ) : ℝ)) / 2 ^ 256 = (N : ℝ) / 2 ^ 224 := by push_cast; field_simp; ring
    rw [e]; exact pi_out_near' hk hfp hN hg
  have := Mathri.Log2.outZ_case (T := N * 2 ^ 32) (N := N) (j := 32) (k := 0) (s := s) rfl
    (by norm_num) (by rw [Nat.mul_div_cancel _ (by positivity)]) hNlo hNhi hzY hax
  simp only [zero_mul, add_zero] at this
  exact ⟨hVlt, hNlo, this.2.1, this.2.2⟩

/-! ## `asinpi` -/

/-- `arcsin t ≥ t` on `[0, 1]`. -/
theorem le_arcsin_self {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : t ≤ arcsin t := by
  have := Real.sin_le (arcsin_nonneg.2 h0)
  rwa [sin_arcsin (by linarith only [h0]) h1] at this

/-- **`V` of `asin`'s accurate path** is within `2^-130·φ·F + 10` of `φ·F`, `φ = arcsin|x|`, for
`2^-60 ≤ |x| < 1`. -/
theorem asinpi_v_err {D : ArcAccData} (hD : ArcAccInst D) {x : Binary64} (hx : Fin64 x)
    (hlo : 1 / 2 ^ 60 ≤ |val x|) (hhi : |val x| < 1) :
    |(asinV D (ExecFloat.Binary.toNatBits x) : ℝ) - arcsin |val x| * 2 ^ 190| ≤
      arcsin |val x| * 2 ^ 190 / 2 ^ 130 + 10 := by
  obtain ⟨-, hA, -⟩ := arc_word60 hx hlo
  have ha1 := arc_word_lt1 hx hhi (norm60 hlo)
  obtain ⟨hw1, hw2⟩ := arc_word_isq hx
  unfold asinV arcSinTheta
  split_ifs with h
  · obtain ⟨hθ, h0, -⟩ := arcSinTheta_lo60 hD hA hlo (hw1 h)
    have : 0 ≤ arcsin |val x| * 2 ^ 190 / 2 ^ 139 := by
      have := arcsin_nonneg.2 (abs_nonneg (val x)); positivity
    have hφ : 0 ≤ arcsin |val x| := arcsin_nonneg.2 (abs_nonneg _)
    linarith only [hθ, hφ]
  · obtain ⟨hθ, h1, h2⟩ := arcSinTheta_hi hD hA (hw2 h) ha1
    obtain ⟨hle, hV⟩ := arc_comb_sub h2 le_rfl hθ (arc_pi hD).1
    have hle' : arcTheta D (2 * arcA (ExecFloat.Binary.toNatBits x))
        (2 * arcSqrt D (arcA (ExecFloat.Binary.toNatBits x))) ≤ D.PI2 := by exact_mod_cast hle
    rw [Nat.cast_sub hle']
    rw [show π / 2 - arccos |val x| = arcsin |val x| by rw [arccos_eq_pi_div_two_sub_arcsin]; ring] at hV
    linarith only [hV]

/-- The real side of `asinpi`'s accurate path. -/
private theorem asinpi_acc_real {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 60 ≤ |val x|)
    (hhi : |val x| < 1) :
    99 / 100 / 2 ^ 60 ≤ arcsin |val x| ∧ arcsin |val x| ≤ 16 / 5 ∧
      Real.arcsin (val x) / π = (if arcS (ExecFloat.Binary.toNatBits x) then -1 else 1) *
        (arcsin |val x| / π) := by
  obtain ⟨-, -, hsgn⟩ := arc_word60 hx hlo
  refine ⟨le_trans (by linarith only [hlo]) (le_arcsin_self (abs_nonneg _) hhi.le), ?_, ?_⟩
  · have := arcsin_le_pi_div_two |val x|; linarith only [this, pi_lt_d2]
  · rw [arc_odd arcsin_neg hsgn, mul_div_assoc]

/-- **`asinpi`, accurate path** (axiom `Mathri.TMD.asinpi_tmd`): for `2^-60 ≤ |x| < 1`, the
program's precondition holds and the word is that of `RN(arcsin x/π)`. -/
theorem asinpiAcc_spec {D : ArcAccData} (hD : ArcAccInst D) {x : Binary64} (hx : Fin64 x)
    (hlo : 1 / 2 ^ 60 ≤ |val x|) (hhi : |val x| < 1) :
    ArcPreAsinpi D (ExecFloat.Binary.toNatBits x) ∧
      Fin64 (ExecFloat.Binary.ofNatBits (asinpiAccG false D (ExecFloat.Binary.toNatBits x)) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (asinpiAccG false D (ExecFloat.Binary.toNatBits x)) : Binary64) =
        Model.roundAt fmt (Real.arcsin (val x) / π) := by
  obtain ⟨hφ0, hφ1, hg⟩ := asinpi_acc_real hx hlo hhi
  have hT := Mathri.TMD.asinpi_tmd x hx hhi.le
  obtain ⟨hVlt, hNlo, fin, v⟩ :=
    pi_out_round130 (k := 118) (by norm_num) hφ0 hφ1 (asinpi_v_err hD hx hlo hhi) hg hT
  exact ⟨⟨arcPreSin_of60 hD hx hlo hhi, hVlt, hNlo⟩, fin, v⟩

/-- **`asinpi_in`, accurate path** (axiom `Mathri.TMD.asinpi_in_tmd`): for `2^-60 ≤ |x| < 1`, the
ends from the truncated word enclose `arcsin x/π`. -/
theorem asinpiAccIn_spec {D : ArcAccData} (hD : ArcAccInst D) {x : Binary64} (hx : Fin64 x)
    (hlo : 1 / 2 ^ 60 ≤ |val x|) (hhi : |val x| < 1) :
    ArcPreAsinpi D (ExecFloat.Binary.toNatBits x) ∧
      Fin64 (ExecFloat.Binary.ofNatBits (asinpiAccG true D (ExecFloat.Binary.toNatBits x)) : Binary64) ∧
      Encl (endsSF (ExecFloat.Binary.ofNatBits (asinpiAccG true D (ExecFloat.Binary.toNatBits x)))
          (BitVec.ofNat 64 (asinpiAccG true D (ExecFloat.Binary.toNatBits x)))).1
        (endsSF (ExecFloat.Binary.ofNatBits (asinpiAccG true D (ExecFloat.Binary.toNatBits x)))
          (BitVec.ofNat 64 (asinpiAccG true D (ExecFloat.Binary.toNatBits x)))).2
        (Real.arcsin (val x) / π) := by
  obtain ⟨hφ0, hφ1, hg⟩ := asinpi_acc_real hx hlo hhi
  have h0 : val x ≠ 0 := fun e => by rw [e, abs_zero] at hlo; exact absurd hlo (by norm_num)
  have hT := Mathri.TMD.asinpi_in_tmd x hx h0 hhi
  obtain ⟨hVlt, hNlo, fin, he⟩ :=
    pi_out_trunc130 (k := 117) (by norm_num) hφ0 hφ1 (asinpi_v_err hD hx hlo hhi) hg hT
  exact ⟨⟨arcPreSin_of60 hD hx hlo hhi, hVlt, hNlo⟩, fin, he⟩

/-! ## `acospi` -/

/-- **`V` of `acos`'s accurate path** is within `2^-130·φ·F + 10` of `φ·F`, `φ = arccos x`, for
`2^-55 ≤ |x| < 1`, and `2^-28 ≤ φ ≤ π`. -/
theorem acospi_v_err {D : ArcAccData} (hD : ArcAccInst D) {x : Binary64} (hx : Fin64 x)
    (hlo : 1 / 2 ^ 55 ≤ |val x|) (hhi : |val x| < 1) :
    |(acosV D (ExecFloat.Binary.toNatBits x) : ℝ) - arccos (val x) * 2 ^ 190| ≤
      arccos (val x) * 2 ^ 190 / 2 ^ 130 + 10 ∧ 1 / 2 ^ 28 ≤ arccos (val x) := by
  obtain ⟨hA, hsgn, ha1⟩ := arc_word_sin hx hlo hhi
  obtain ⟨hw1, hw2⟩ := arc_word_isq hx
  have hpi := arc_pi hD
  have hp3 := pi_gt_three
  have e1 := arccos_eq_pi_div_two_sub_arcsin |val x|
  unfold acosV arcSinTheta
  split_ifs with hs h h
  · -- `x < 0`, below `RN(1/√2)`: `π/2 + arcsin a`
    obtain ⟨hθ, h0, h2, -⟩ := arcSinTheta_lo hD hA hlo (hw1 h)
    have hV := arc_comb_add h0 le_rfl hθ hpi.1
    rw [← Nat.cast_add] at hV
    have e : arccos (val x) = π / 2 + arcsin |val x| := by
      rw [hsgn, hs, ite_eq_left rfl, neg_one_mul, arccos_neg, e1, abs_neg, abs_abs]; ring
    rw [e]
    exact ⟨by linarith only [hV], by linarith only [h0, hp3]⟩
  · -- `x < 0`, from `RN(1/√2)` up: `π - arccos a`
    obtain ⟨hθ, h1, h2⟩ := arcSinTheta_hi hD hA (hw2 h) ha1
    obtain ⟨hle, hV⟩ := arc_comb_sub h2 (by linarith only [pi_pos]) hθ hpi.2
    have hle' : arcTheta D (2 * arcA (ExecFloat.Binary.toNatBits x))
        (2 * arcSqrt D (arcA (ExecFloat.Binary.toNatBits x))) ≤ 2 * D.PI2 := by exact_mod_cast hle
    rw [← Nat.cast_sub hle'] at hV
    have e : arccos (val x) = π - arccos |val x| := by
      rw [hsgn, hs, ite_eq_left rfl, neg_one_mul, arccos_neg]
      simp only [abs_neg, abs_abs]
    rw [e]
    exact ⟨by linarith only [hV], by linarith only [h2, hp3]⟩
  · -- `x ≥ 0`, below `RN(1/√2)`: `π/2 - arcsin a`
    obtain ⟨hθ, h0, h2, -⟩ := arcSinTheta_lo hD hA hlo (hw1 h)
    obtain ⟨hle, hV⟩ := arc_comb_sub h2 le_rfl hθ hpi.1
    have hle' : arcTheta D (2 * arcSqrt D (arcA (ExecFloat.Binary.toNatBits x)))
        (2 * arcA (ExecFloat.Binary.toNatBits x)) ≤ D.PI2 := by exact_mod_cast hle
    rw [← Nat.cast_sub hle'] at hV
    have e : arccos (val x) = π / 2 - arcsin |val x| := by
      rw [hsgn, ite_eq_right hs, one_mul, e1]
      simp only [abs_abs]
    rw [e]
    exact ⟨by linarith only [hV], by linarith only [h2, hp3]⟩
  · -- `x ≥ 0`, from `RN(1/√2)` up: `arccos a`
    obtain ⟨hθ, h1, h2⟩ := arcSinTheta_hi hD hA (hw2 h) ha1
    have e : arccos (val x) = arccos |val x| := by rw [hsgn, ite_eq_right hs, one_mul, abs_abs]
    rw [e]
    have : 0 ≤ arccos |val x| * 2 ^ 190 / 2 ^ 139 := by
      have := arccos_nonneg |val x|; positivity
    exact ⟨by linarith only [hθ, h1], h1⟩

/-- **`acospi`, accurate path** (axiom `Mathri.TMD.acospi_tmd`): for `2^-55 ≤ |x| < 1`, the
program's precondition holds and the word is that of `RN(arccos x/π)`. -/
theorem acospiAcc_spec {D : ArcAccData} (hD : ArcAccInst D) {x : Binary64} (hx : Fin64 x)
    (hlo : 1 / 2 ^ 55 ≤ |val x|) (hhi : |val x| < 1) :
    ArcPreAcospi D (ExecFloat.Binary.toNatBits x) ∧
      Fin64 (ExecFloat.Binary.ofNatBits (acospiAccG false D (ExecFloat.Binary.toNatBits x)) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (acospiAccG false D (ExecFloat.Binary.toNatBits x)) : Binary64) =
        Model.roundAt fmt (Real.arccos (val x) / π) := by
  obtain ⟨hV, h28⟩ := acospi_v_err hD hx hlo hhi
  have hT := Mathri.TMD.acospi_tmd x hx hhi.le
  have hφ1 : arccos (val x) ≤ 16 / 5 := by have := arccos_le_pi (val x); linarith only [this, pi_lt_d2]
  obtain ⟨hVlt, hNlo, fin, v⟩ := pi_out_round130 (s := false) (k := 120) (by norm_num)
    (le_trans (by norm_num) h28) hφ1 hV (by simp) hT
  exact ⟨⟨arcPreSin_of hD hx hlo hhi, hVlt, hNlo⟩, fin, v⟩

/-- **`acospi_in`, accurate path** (axiom `Mathri.TMD.acospi_in_tmd`): for `2^-55 ≤ |x| < 1`, the
ends from the truncated word enclose `arccos x/π`. -/
theorem acospiAccIn_spec {D : ArcAccData} (hD : ArcAccInst D) {x : Binary64} (hx : Fin64 x)
    (hlo : 1 / 2 ^ 55 ≤ |val x|) (hhi : |val x| < 1) :
    ArcPreAcospi D (ExecFloat.Binary.toNatBits x) ∧
      Fin64 (ExecFloat.Binary.ofNatBits (acospiAccG true D (ExecFloat.Binary.toNatBits x)) : Binary64) ∧
      Encl (endsSF (ExecFloat.Binary.ofNatBits (acospiAccG true D (ExecFloat.Binary.toNatBits x)))
          (BitVec.ofNat 64 (acospiAccG true D (ExecFloat.Binary.toNatBits x)))).1
        (endsSF (ExecFloat.Binary.ofNatBits (acospiAccG true D (ExecFloat.Binary.toNatBits x)))
          (BitVec.ofNat 64 (acospiAccG true D (ExecFloat.Binary.toNatBits x)))).2
        (Real.arccos (val x) / π) := by
  obtain ⟨hV, h28⟩ := acospi_v_err hD hx hlo hhi
  have hT := Mathri.TMD.acospi_in_tmd x hx (le_trans (by norm_num) hlo) hhi
  have hφ1 : arccos (val x) ≤ 16 / 5 := by have := arccos_le_pi (val x); linarith only [this, pi_lt_d2]
  obtain ⟨hVlt, hNlo, fin, he⟩ := pi_out_trunc130 (s := false) (k := 119) (by norm_num)
    (le_trans (by norm_num) h28) hφ1 hV (by simp) hT
  exact ⟨⟨arcPreSin_of hD hx hlo hhi, hVlt, hNlo⟩, fin, he⟩

end Mathri.Atanpi
