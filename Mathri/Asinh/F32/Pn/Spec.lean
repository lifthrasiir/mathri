/-
The binary32 `asinhf_pN`, `acoshf_pN` and `atanhf_pN` (`Mathri.Asinh.F32.Pn.Fn`) against their
promises, for any data that meets the obligations (`Mathri.Asinh.AsFit` and the like) and the
error budget of the tier, with no axiom (`u = 2^-24`):

* the log arms (`Mathri.Asinh.as_log` and the like): `κ(1 + c/m) + c/m`, `κ = kerRel φ`;
* the small arms: `(e₁ + e₂)/(1 - d - e₂)` (`Mathri.Asinh.small_comb`), `e₁` the rounding
  (`Mathri.Asinh.odd_spec`), `e₂` the fit and `d` the distance to `a`; for `acosh`,
  `(e₁ + e₂)/0.9` (`arcosh_ge_sqrt`).

The moderate tier (`ahAsinhF` and the like) has its small arms below `1/4` (`5/4` for `acosh`),
the aggressive one (`agAsinhF` and the like) `a` and `√(2t)` below `2^-6`.
-/
module

public import Mathri.Asinh.F32.Pn.LogArm
public import Mathri.Asinh.F32.Pn.Small
public import Mathri.Asinh.F32.Pn.Wrap
import Mathri.Asinh.F32.P2.KerReal
import Mathri.F32.Sign
import Mathri.F32.Cmp

@[expose] public section

namespace Mathri.Asinh

open Mathri.F32 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## Real lemmas -/

/-- `arcosh(1 + τ) ≥ 0.9·√(2τ)` on `[0, 1/4]`. -/
private theorem arcosh_ge_sqrt {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1 / 4) :
    9 / 10 * √(2 * τ) ≤ Real.arcosh (1 + τ) := by
  set S := √(2 * τ) with hSd
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hSS : S ^ 2 = 2 * τ := Real.sq_sqrt (by linarith only [h0])
  have hS1 : S ≤ 71 / 100 := by
    rw [hSd, Real.sqrt_le_left (by norm_num)]; linarith only [h1]
  have hR : S ≤ √((1 + τ) ^ 2 - 1) := Real.sqrt_le_sqrt (by nlinarith only [h0])
  set w := τ + √((1 + τ) ^ 2 - 1)
  have hw : τ + S ≤ w := by simp only [w]; linarith only [hR]
  have hl := log_one_add_ge (x := w) (by linarith only [hw, h0, hS0])
  have e : Real.arcosh (1 + τ) = Real.log (1 + w) := by
    rw [Real.arcosh]; simp only [w]; ring_nf
  rw [e]
  have h2 : 2 * (τ + S) / (2 + (τ + S)) ≤ 2 * w / (2 + w) := by
    rw [div_le_div_iff₀ (by linarith only [h0, hS0]) (by linarith only [hw, h0, hS0])]
    nlinarith only [hw]
  have h3 : 9 / 10 * S ≤ 2 * (τ + S) / (2 + (τ + S)) := by
    rw [le_div_iff₀ (by linarith only [h0, hS0])]
    nlinarith only [hSS, hS0, hS1, h0]
  linarith only [hl, h2, h3]

/-- The small arm of `acosh`, relative to the function. -/
private theorem small_comb2 {y Y F S e1 e2 : ℝ} (he1 : 0 ≤ e1) (he2 : 0 ≤ e2)
    (hF : 9 / 10 * S ≤ F) (h1 : |y - Y| ≤ e1 * S) (h2 : |Y - F| ≤ e2 * S) :
    |y - F| ≤ (e1 + e2) / (9 / 10) * F := by
  have := abs_sub_le y Y F
  have h3 : (e1 + e2) * (9 / 10 * S) ≤ (e1 + e2) * F := mul_le_mul_of_nonneg_left hF (by positivity)
  have e : (e1 + e2) / (9 / 10) * F = 10 / 9 * ((e1 + e2) * F) := by ring
  rw [e]
  nlinarith only [this, h1, h2, h3]

/-- A relative bound within `2^N·u` is `2^N` ulp. -/
private theorem rel_ulp {r F K : ℝ} {N : ℕ} (hF : 0 ≤ F) (h : |r - F| ≤ K * F)
    (hK : K ≤ 2 ^ N * (1 / 2 ^ 24)) : |r - F| ≤ 2 ^ N * (1 / 2 ^ 24) * F :=
  h.trans (mul_le_mul_of_nonneg_right hK hF)

private theorem odd_d {ws : List Nat} {Q : List ℚ} (hd : lp32Dec ws Q = true) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : A ≤ 1 / 4) : |A * (1 + A ^ 2 * hornR (qR Q) (A ^ 2)) - A| ≤ 3 / 16 * A := by
  have hAA : A ^ 2 ≤ 1 / 16 := by nlinarith only [hA0, hA]
  have hH := hornR_small ws Q hd (t := A ^ 2) (by rw [abs_of_nonneg (sq_nonneg A)]; linarith only [hAA])
  rw [show A * (1 + A ^ 2 * hornR (qR Q) (A ^ 2)) - A = A * (A ^ 2 * hornR (qR Q) (A ^ 2)) by ring,
    abs_mul, abs_mul, abs_of_nonneg hA0, abs_of_nonneg (sq_nonneg A)]
  have : A ^ 2 * |hornR (qR Q) (A ^ 2)| ≤ 1 / 16 * 3 := mul_le_mul hAA hH (abs_nonneg _) (by norm_num)
  have := mul_le_mul_of_nonneg_left this hA0
  linarith only [this]

/-- **The odd arm**, relative to `g`, from a fit within `e·a`. -/
private theorem odd_arm {ws : List Nat} {Q : List ℚ} (hne : ws ≠ []) (hd : lp32Dec ws Q = true)
    {g : ℝ → ℝ} {a : Binary32} (fa : Fin32 a) (ha1 : 1 / 2 ^ 12 ≤ val a) (ha2 : val a ≤ 1 / 4)
    {e : ℝ} (he : 3 / 16 + e < 1)
    (hfit : |val a * (1 + val a ^ 2 * hornR (qR Q) (val a ^ 2)) - g (val a)| ≤ e * val a) :
    Fin32 (ahOdd ws a) ∧
      |val (ahOdd ws a) - g (val a)| ≤ (8 * (1 / 2 ^ 24) + e) / (1 - 3 / 16 - e) * g (val a) := by
  obtain ⟨fy, ey⟩ := odd_spec hne hd fa ha1 ha2
  exact ⟨fy, small_comb (by linarith only [ha1]) he ey hfit
    (odd_d hd (by linarith only [ha1]) ha2)⟩

/-- **The identity arm**, relative to `g`, from a fit within `e·a`. -/
private theorem id_arm {g : ℝ → ℝ} {A e : ℝ} (hA : 0 < A) (he : e < 1) (hfit : |A - g A| ≤ e * A) :
    |A - g A| ≤ (0 + e) / (1 - 0 - e) * g A :=
  small_comb hA (by linarith only [he]) (by simp) hfit (by simp)

/-- The fit of `asinh`, with the threshold. -/
private theorem as_fit' {ws : List Nat} {Q E : List ℚ} {B ε : ℚ} (h : AsFit ws Q E B ε) {T : ℝ}
    (hB : (B : ℝ) = T ^ 2) (hT : T ≤ 1 / 4) {A : ℝ} (hA0 : 0 ≤ A) (hA : A ≤ T) :
    |A * (1 + A ^ 2 * hornR (qR Q) (A ^ 2)) - Real.arsinh A| ≤ ((ε : ℝ) + 1 / 2 ^ 28) * A := by
  have hT0 : 0 ≤ T := hA0.trans hA
  have hB' : B ≤ 1 / 16 := by
    have : (B : ℝ) ≤ 1 / 16 := by rw [hB]; nlinarith only [hT, hT0]
    exact Rat.cast_le.mp (show ((B : ℚ) : ℝ) ≤ ((1 / 16 : ℚ) : ℝ) by push_cast; exact this)
  exact as_fit h hB' hA0 (by rw [hB]; nlinarith only [hA, hA0])

private theorem at_fit' {ws : List Nat} {Q D : List ℚ} {B ε : ℚ} (h : AtFit ws Q D B ε) {T : ℝ}
    (hB : (B : ℝ) = T ^ 2) (hT : T ≤ 1 / 4) {A : ℝ} (hA0 : 0 ≤ A) (hA : A ≤ T) :
    |A * (1 + A ^ 2 * hornR (qR Q) (A ^ 2)) - Real.artanh A| ≤ ((ε : ℝ) + 1 / 2 ^ 28) * A := by
  have hT0 : 0 ≤ T := hA0.trans hA
  have hB' : B ≤ 1 / 16 := by
    have : (B : ℝ) ≤ 1 / 16 := by rw [hB]; nlinarith only [hT, hT0]
    exact Rat.cast_le.mp (show ((B : ℚ) : ℝ) ≤ ((1 / 16 : ℚ) : ℝ) by push_cast; exact this)
  exact at_fit h hB' hA0 (by rw [hB]; nlinarith only [hA, hA0])

private theorem ac_fit' {ws : List Nat} {R E : List ℚ} {B ε : ℚ} (h : AcFit ws R E B ε) {T : ℝ}
    (hB : (B : ℝ) = T / 2) (hT : T ≤ 1 / 4) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ T) :
    |√(2 * τ) * (1 + τ * hornR (qR R) τ) - Real.arcosh (1 + τ)| ≤
      ((ε : ℝ) + 1 / 2 ^ 28) * √(2 * τ) := by
  have hB' : B ≤ 1 / 8 := by
    have : (B : ℝ) ≤ 1 / 8 := by rw [hB]; linarith only [hT]
    exact Rat.cast_le.mp (show ((B : ℚ) : ℝ) ≤ ((1 / 8 : ℚ) : ℝ) by push_cast; exact this)
  exact ac_fit h hB' hτ0 (by rw [hB]; linarith only [hτ])

/-- The cases of the word of `|x|` against a threshold `c`. -/
private theorem ah_below {x : Binary32} (hx : Fin32 x) {c : ℕ} (hc : 2 ^ 23 ≤ c)
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 < (BitVec.ofNat 32 c).toNat) (hc2 : c < 2 ^ 32) :
    |val x| < Mathri.F32.wordAbs32 c := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc2] at h
  exact ah_word_lt hx hc h

private theorem ah_above {x : Binary32} (hx : Fin32 x) {c : ℕ} (hc : 2 ^ 23 ≤ c)
    (h : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < (BitVec.ofNat 32 c).toNat) (hc2 : c < 2 ^ 32) :
    Mathri.F32.wordAbs32 c ≤ |val x| := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc2] at h
  exact ah_word_ge hx hc (by omega)

/-! ## The moderate tier -/

section Moderate

variable {W : AhWords} {ch : ℚ} {cs : List ℚ} {φ : ℚ} {NL N : ℕ}

set_option maxHeartbeats 1000000 in
private theorem ahAsinhFast_spec (hI : LP32Inst false W.L ch cs φ NL) {Q E : List ℚ} {B ε : ℚ}
    (hA : AsFit W.qs Q E B ε) (hne : W.qs ≠ []) (hB : (B : ℝ) = (1 / 4) ^ 2)
    (hε : 3 / 16 + ((ε : ℝ) + 1 / 2 ^ 28) < 1)
    (hlog : kerRel φ * (1 + 27 / 10 * (1 / 2 ^ 24) / ((1 / 4) / (1 + 1 / 4))) +
      27 / 10 * (1 / 2 ^ 24) / ((1 / 4) / (1 + 1 / 4)) ≤ 2 ^ N * (1 / 2 ^ 24))
    (hbig : kerRel φ * (1 + 1 / 8 * (1 / 2 ^ 24)) + 1 / 8 * (1 / 2 ^ 24) ≤ 2 ^ N * (1 / 2 ^ 24))
    (hsm : (8 * (1 / 2 ^ 24) + ((ε : ℝ) + 1 / 2 ^ 28)) / (1 - 3 / 16 - ((ε : ℝ) + 1 / 2 ^ 28)) ≤
      2 ^ N * (1 / 2 ^ 24))
    {x : Binary32} (hc : ahAsinhCond x) :
    Fin32 (ahAsinhFast W x) ∧
      |val (ahAsinhFast W x) - Real.arsinh (val x)| ≤ 2 ^ (N : ℤ) * ulp (Real.arsinh (val x)) := by
  obtain ⟨hw1, hw2⟩ := ah_asinh_cond hc
  have hx := ah_fin_of_word hw2
  have fa := abs_fin hx
  have va := val_abs hx
  have hA1 : 1 / 2 ^ 12 ≤ |val x| := ah_wa_tiny ▸ ah_word_ge hx (by norm_num) hw1
  have hF0 : 0 ≤ Real.arsinh |val x| := Real.arsinh_nonneg_iff.2 (abs_nonneg _)
  unfold ahAsinhFast
  simp only []
  rw [ah_abs_word, ah_ax_eq]
  suffices h : ∀ r : Binary32, Fin32 r →
      |val r - Real.arsinh (|val x|)| ≤ 2 ^ N * (1 / 2 ^ 24) * Real.arsinh (|val x|) →
      Fin32 (sgnOr r (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) ∧
        |val (sgnOr r (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) - Real.arsinh (val x)| ≤
          2 ^ (N : ℤ) * ulp (Real.arsinh (val x)) by
    have hA1' : 1 / 2 ^ 12 ≤ val (ExecFloat.Binary.abs x) := by rw [va]; exact hA1
    by_cases hsm' : ExecFloat.Binary.toNatBits x % 2 ^ 31 < (0x3e800000#32).toNat
    · simp only [decide_eq_true_eq, hsm', ↓reduceIte]
      have hA2 : val (ExecFloat.Binary.abs x) ≤ 1 / 4 := by
        rw [va]; exact (ah_wa_q ▸ ah_below hx (by norm_num) hsm' (by norm_num)).le
      obtain ⟨fy, ey⟩ := odd_arm hne hA.dec fa hA1' hA2 hε
        (as_fit' hA hB le_rfl (by linarith only [hA1']) hA2)
      rw [va] at ey
      exact h _ fy (rel_ulp hF0 ey hsm)
    · simp only [decide_eq_true_eq, hsm', ↓reduceIte]
      have hA2 : 1 / 4 ≤ val (ExecFloat.Binary.abs x) := by
        rw [va]; exact ah_wa_q ▸ ah_above hx (by norm_num) hsm' (by norm_num)
      by_cases hlg : ExecFloat.Binary.toNatBits x % 2 ^ 31 < (0x45800000#32).toNat
      · simp only [hlg, ↓reduceIte]
        have hA3 : val (ExecFloat.Binary.abs x) ≤ 2 ^ 12 := by
          rw [va]; exact (ah_wa_big ▸ ah_below hx (by norm_num) hlg (by norm_num)).le
        obtain ⟨fy, ey⟩ := as_log hI fa (T := 1 / 4) (by norm_num) hA2 hA1' hA3
        rw [va] at ey
        exact h _ fy (rel_ulp hF0 ey hlog)
      · simp only [hlg, ↓reduceIte]
        have hA3 : 2 ^ 12 ≤ val (ExecFloat.Binary.abs x) := by
          rw [va]; exact ah_wa_big ▸ ah_above hx (by norm_num) hlg (by norm_num)
        obtain ⟨fy, ey⟩ := as_big hI fa hA3
        rw [va] at ey
        exact h _ fy (rel_ulp hF0 ey hbig)
  intro r fr hr
  exact ah_odd Real.arsinh_neg hx fr hF0 hr

set_option maxHeartbeats 1000000 in
private theorem ahAcoshFast_spec (hI : LP32Inst false W.L ch cs φ NL) {R E : List ℚ} {B ε : ℚ}
    (hA : AcFit W.rc R E B ε) (hne : W.rc ≠ []) (hB : (B : ℝ) = (1 / 4) / 2)
    (hlog : kerRel φ * (1 + 27 / 10 * (1 / 2 ^ 24) / ((1 / 4 + 7 / 10) / (1 + 1 / 4 + 7 / 10))) +
      27 / 10 * (1 / 2 ^ 24) / ((1 / 4 + 7 / 10) / (1 + 1 / 4 + 7 / 10)) ≤ 2 ^ N * (1 / 2 ^ 24))
    (hbig : kerRel φ * (1 + 1 / 8 * (1 / 2 ^ 24)) + 1 / 8 * (1 / 2 ^ 24) ≤ 2 ^ N * (1 / 2 ^ 24))
    (hsm : (16 * (1 / 2 ^ 24) + ((ε : ℝ) + 1 / 2 ^ 28)) / (9 / 10) ≤ 2 ^ N * (1 / 2 ^ 24))
    (hε0 : 0 ≤ ε) {x : Binary32} (hc : ahAcoshCond x) :
    Fin32 (ahAcoshFast W x) ∧
      |val (ahAcoshFast W x) - Real.arcosh (val x)| ≤ 2 ^ (N : ℤ) * ulp (Real.arcosh (val x)) := by
  obtain ⟨hw1, hw2⟩ := ah_acosh_cond hc
  obtain ⟨hx, hX1⟩ := ah_acosh_val hc
  have hm : ExecFloat.Binary.toNatBits x % 2 ^ 31 = ExecFloat.Binary.toNatBits x :=
    Nat.mod_eq_of_lt (by omega)
  have hX0 : 0 ≤ val x := by linarith only [hX1]
  have hF0 : 0 ≤ Real.arcosh (val x) := by
    rw [Real.arcosh]; exact Real.log_nonneg (by
      have := Real.sqrt_nonneg (val x ^ 2 - 1); linarith only [this, hX1])
  have hε' : (0 : ℝ) ≤ ε := by exact_mod_cast hε0
  unfold ahAcoshFast
  simp only []
  rw [BitVec.toNat_ofNat (ExecFloat.Binary.toNatBits x), Nat.mod_eq_of_lt (bits32_lt x)]
  suffices h : ∀ r : Binary32, Fin32 r →
      |val r - Real.arcosh (val x)| ≤ 2 ^ N * (1 / 2 ^ 24) * Real.arcosh (val x) →
      Fin32 r ∧ |val r - Real.arcosh (val x)| ≤ 2 ^ (N : ℤ) * ulp (Real.arcosh (val x)) by
    by_cases hsm' : ExecFloat.Binary.toNatBits x < (0x3fa00000#32).toNat
    · simp only [decide_eq_true_eq, hsm', ↓reduceIte]
      have hX2 : val x ≤ 5 / 4 := by
        have := ah_wa_54 ▸ ah_below hx (c := 0x3fa00000) (by norm_num) (by rw [hm]; exact hsm')
          (by norm_num)
        rw [abs_of_nonneg hX0] at this; exact this.le
      obtain ⟨fy, ey⟩ := acs_spec hne hA.dec hx hX1 hX2
      have hfit := ac_fit' hA hB (by norm_num) (τ := val x - 1) (by linarith only [hX1])
        (by linarith only [hX2])
      have hF := arcosh_ge_sqrt (τ := val x - 1) (by linarith only [hX1]) (by linarith only [hX2])
      rw [show 1 + (val x - 1) = val x by ring] at hfit hF
      exact h _ fy (rel_ulp hF0 (small_comb2 (by norm_num) (by positivity)
        hF ey hfit) hsm)
    · simp only [decide_eq_true_eq, hsm', ↓reduceIte]
      have hX2 : 5 / 4 ≤ val x := by
        have := ah_wa_54 ▸ ah_above hx (c := 0x3fa00000) (by norm_num) (by rw [hm]; exact hsm')
          (by norm_num)
        rwa [abs_of_nonneg hX0] at this
      by_cases hlg : ExecFloat.Binary.toNatBits x < (0x45800000#32).toNat
      · simp only [hlg, ↓reduceIte]
        have hX3 : val x ≤ 2 ^ 12 := by
          have := ah_wa_big ▸ ah_below hx (c := 0x45800000) (by norm_num) (by rw [hm]; exact hlg)
            (by norm_num)
          rw [abs_of_nonneg hX0] at this; exact this.le
        obtain ⟨fy, ey⟩ := ac_log hI hx (T := 1 / 4) (s0 := 7 / 10) (by norm_num) (by norm_num)
          (by norm_num) (by linarith only [hX2]) hX1 hX3
        exact h _ fy (rel_ulp hF0 ey hlog)
      · simp only [hlg, ↓reduceIte]
        have hX3 : 2 ^ 12 ≤ val x := by
          have := ah_wa_big ▸ ah_above hx (c := 0x45800000) (by norm_num) (by rw [hm]; exact hlg)
            (by norm_num)
          rwa [abs_of_nonneg hX0] at this
        obtain ⟨fy, ey⟩ := ac_big hI hx hX3
        exact h _ fy (rel_ulp hF0 ey hbig)
  intro r fr hr
  exact ⟨fr, ah_ulp (by rwa [abs_of_nonneg hF0])⟩

set_option maxHeartbeats 1000000 in
private theorem ahAtanhFast_spec (hI : LP32Inst false W.L ch cs φ NL) {Q D : List ℚ} {B ε : ℚ}
    (hA : AtFit W.qt Q D B ε) (hne : W.qt ≠ []) (hB : (B : ℝ) = (1 / 4) ^ 2)
    (hε : 3 / 16 + ((ε : ℝ) + 1 / 2 ^ 28) < 1) (hK : kerRel φ ≤ 1 / 4)
    (hlog : kerRel φ * (1 + 31 / 10 * (1 / 2 ^ 24) / (2 * ((1 / 4) / (1 + 1 / 4)))) +
      31 / 10 * (1 / 2 ^ 24) / (2 * ((1 / 4) / (1 + 1 / 4))) ≤ 2 ^ N * (1 / 2 ^ 24))
    (hsm : (8 * (1 / 2 ^ 24) + ((ε : ℝ) + 1 / 2 ^ 28)) / (1 - 3 / 16 - ((ε : ℝ) + 1 / 2 ^ 28)) ≤
      2 ^ N * (1 / 2 ^ 24))
    {x : Binary32} (hc : ahAtanhCond x) :
    Fin32 (ahAtanhFast W x) ∧
      |val (ahAtanhFast W x) - Real.artanh (val x)| ≤ 2 ^ (N : ℤ) * ulp (Real.artanh (val x)) := by
  obtain ⟨hx, hA1, hA2⟩ := ah_atanh_val hc
  have fa := abs_fin hx
  have va := val_abs hx
  have hF0 : 0 ≤ Real.artanh (|val x|) := Real.artanh_nonneg (abs_nonneg _)
  unfold ahAtanhFast
  simp only []
  rw [ah_abs_word, ah_ax_eq]
  suffices h : ∀ r : Binary32, Fin32 r →
      |val r - Real.artanh (|val x|)| ≤ 2 ^ N * (1 / 2 ^ 24) * Real.artanh (|val x|) →
      Fin32 (sgnOr r (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) ∧
        |val (sgnOr r (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) - Real.artanh (val x)| ≤
          2 ^ (N : ℤ) * ulp (Real.artanh (val x)) by
    have hA1' : 1 / 2 ^ 12 ≤ val (ExecFloat.Binary.abs x) := by rw [va]; exact hA1
    have hA2' : val (ExecFloat.Binary.abs x) ≤ 1 - 1 / 2 ^ 24 := by rw [va]; exact hA2
    by_cases hsm' : ExecFloat.Binary.toNatBits x % 2 ^ 31 < (0x3e800000#32).toNat
    · simp only [decide_eq_true_eq, hsm', ↓reduceIte]
      have hA3 : val (ExecFloat.Binary.abs x) ≤ 1 / 4 := by
        rw [va]; exact (ah_wa_q ▸ ah_below hx (by norm_num) hsm' (by norm_num)).le
      obtain ⟨fy, ey⟩ := odd_arm hne hA.dec fa hA1' hA3 hε
        (at_fit' hA hB le_rfl (by linarith only [hA1']) hA3)
      rw [va] at ey
      exact h _ fy (rel_ulp hF0 ey hsm)
    · simp only [decide_eq_true_eq, hsm', ↓reduceIte]
      have hA3 : 1 / 4 ≤ val (ExecFloat.Binary.abs x) := by
        rw [va]; exact ah_wa_q ▸ ah_above hx (by norm_num) hsm' (by norm_num)
      obtain ⟨fy, ey⟩ := at_log hI hK fa (T := 1 / 4) (by norm_num) hA3 hA2'
      rw [va] at ey
      exact h _ fy (rel_ulp hF0 ey hlog)
  intro r fr hr
  exact ah_odd artanh_odd hx fr hF0 hr

theorem ahAsinhF_spec (hI : LP32Inst false W.L ch cs φ NL) {Q E : List ℚ} {B ε : ℚ}
    (hA : AsFit W.qs Q E B ε) (hne : W.qs ≠ []) (hB : (B : ℝ) = (1 / 4) ^ 2)
    (hε : 3 / 16 + ((ε : ℝ) + 1 / 2 ^ 28) < 1)
    (hlog : kerRel φ * (1 + 27 / 10 * (1 / 2 ^ 24) / ((1 / 4) / (1 + 1 / 4))) +
      27 / 10 * (1 / 2 ^ 24) / ((1 / 4) / (1 + 1 / 4)) ≤ 2 ^ N * (1 / 2 ^ 24))
    (hbig : kerRel φ * (1 + 1 / 8 * (1 / 2 ^ 24)) + 1 / 8 * (1 / 2 ^ 24) ≤ 2 ^ N * (1 / 2 ^ 24))
    (hsm : (8 * (1 / 2 ^ 24) + ((ε : ℝ) + 1 / 2 ^ 28)) / (1 - 3 / 16 - ((ε : ℝ) + 1 / 2 ^ 28)) ≤
      2 ^ N * (1 / 2 ^ 24))
    {slow : Binary32 → Binary32} (hs : AsinhSpec32 slow 0) : AsinhSpec32 (ahAsinhF W slow) N :=
  ah_asinh_wrap (by positivity) (fun _ hc => ahAsinhFast_spec hI hA hne hB hε hlog hbig hsm hc) hs

theorem ahAcoshF_spec (hI : LP32Inst false W.L ch cs φ NL) {R E : List ℚ} {B ε : ℚ}
    (hA : AcFit W.rc R E B ε) (hne : W.rc ≠ []) (hB : (B : ℝ) = (1 / 4) / 2)
    (hlog : kerRel φ * (1 + 27 / 10 * (1 / 2 ^ 24) / ((1 / 4 + 7 / 10) / (1 + 1 / 4 + 7 / 10))) +
      27 / 10 * (1 / 2 ^ 24) / ((1 / 4 + 7 / 10) / (1 + 1 / 4 + 7 / 10)) ≤ 2 ^ N * (1 / 2 ^ 24))
    (hbig : kerRel φ * (1 + 1 / 8 * (1 / 2 ^ 24)) + 1 / 8 * (1 / 2 ^ 24) ≤ 2 ^ N * (1 / 2 ^ 24))
    (hsm : (16 * (1 / 2 ^ 24) + ((ε : ℝ) + 1 / 2 ^ 28)) / (9 / 10) ≤ 2 ^ N * (1 / 2 ^ 24))
    (hε0 : 0 ≤ ε) {slow : Binary32 → Binary32} (hs : AcoshSpec32 slow 0) :
    AcoshSpec32 (ahAcoshF W slow) N :=
  ah_acosh_wrap (by positivity) (fun _ hc => ahAcoshFast_spec hI hA hne hB hlog hbig hsm hε0 hc) hs

theorem ahAtanhF_spec (hI : LP32Inst false W.L ch cs φ NL) {Q D : List ℚ} {B ε : ℚ}
    (hA : AtFit W.qt Q D B ε) (hne : W.qt ≠ []) (hB : (B : ℝ) = (1 / 4) ^ 2)
    (hε : 3 / 16 + ((ε : ℝ) + 1 / 2 ^ 28) < 1) (hK : kerRel φ ≤ 1 / 4)
    (hlog : kerRel φ * (1 + 31 / 10 * (1 / 2 ^ 24) / (2 * ((1 / 4) / (1 + 1 / 4)))) +
      31 / 10 * (1 / 2 ^ 24) / (2 * ((1 / 4) / (1 + 1 / 4))) ≤ 2 ^ N * (1 / 2 ^ 24))
    (hsm : (8 * (1 / 2 ^ 24) + ((ε : ℝ) + 1 / 2 ^ 28)) / (1 - 3 / 16 - ((ε : ℝ) + 1 / 2 ^ 28)) ≤
      2 ^ N * (1 / 2 ^ 24))
    {slow : Binary32 → Binary32} (hs : AtanhSpec32 slow 0) : AtanhSpec32 (ahAtanhF W slow) N :=
  ah_atanh_wrap (by positivity) (fun _ hc => ahAtanhFast_spec hI hA hne hB hε hK hlog hsm hc) hs

end Moderate

/-! ## The aggressive tier -/

section Aggressive

variable {W : AhWords} {ch : ℚ} {cs : List ℚ} {φ : ℚ} {NL N : ℕ}

private theorem hornR_nil (t : ℝ) : hornR (qR []) t = 0 := by simp [qR, hornR]

set_option maxHeartbeats 1000000 in
private theorem agAsinhFast_spec (hI : LP32Inst false W.L ch cs φ NL) {E : List ℚ} {B ε : ℚ}
    (hA : AsFit W.qs [] E B ε) (hB : (B : ℝ) = (1 / 64) ^ 2) (hε : (ε : ℝ) + 1 / 2 ^ 28 < 1)
    (hlog : kerRel φ * (1 + 27 / 10 * (1 / 2 ^ 24) / ((1 / 64) / (1 + 1 / 64))) +
      27 / 10 * (1 / 2 ^ 24) / ((1 / 64) / (1 + 1 / 64)) ≤ 2 ^ N * (1 / 2 ^ 24))
    (hbig : kerRel φ * (1 + 1 / 8 * (1 / 2 ^ 24)) + 1 / 8 * (1 / 2 ^ 24) ≤ 2 ^ N * (1 / 2 ^ 24))
    (hsm : (0 + ((ε : ℝ) + 1 / 2 ^ 28)) / (1 - 0 - ((ε : ℝ) + 1 / 2 ^ 28)) ≤ 2 ^ N * (1 / 2 ^ 24))
    {x : Binary32} (hc : ahAsinhCond x) :
    Fin32 (agAsinhFast W x) ∧
      |val (agAsinhFast W x) - Real.arsinh (val x)| ≤ 2 ^ (N : ℤ) * ulp (Real.arsinh (val x)) := by
  obtain ⟨hw1, hw2⟩ := ah_asinh_cond hc
  have hx := ah_fin_of_word hw2
  have fa := abs_fin hx
  have va := val_abs hx
  have hA1 : 1 / 2 ^ 12 ≤ |val x| := ah_wa_tiny ▸ ah_word_ge hx (by norm_num) hw1
  have hF0 : 0 ≤ Real.arsinh |val x| := Real.arsinh_nonneg_iff.2 (abs_nonneg _)
  unfold agAsinhFast
  simp only []
  rw [ah_abs_word, ah_ax_eq]
  suffices h : ∀ r : Binary32, Fin32 r →
      |val r - Real.arsinh (|val x|)| ≤ 2 ^ N * (1 / 2 ^ 24) * Real.arsinh (|val x|) →
      Fin32 (sgnOr r (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) ∧
        |val (sgnOr r (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) - Real.arsinh (val x)| ≤
          2 ^ (N : ℤ) * ulp (Real.arsinh (val x)) by
    have hA1' : 1 / 2 ^ 12 ≤ val (ExecFloat.Binary.abs x) := by rw [va]; exact hA1
    by_cases hsm' : ExecFloat.Binary.toNatBits x % 2 ^ 31 < (0x3c800000#32).toNat
    · simp only [decide_eq_true_eq, hsm', ↓reduceIte]
      have hA2 : |val x| ≤ 1 / 64 := (ah_wa_q64 ▸ ah_below hx (by norm_num) hsm' (by norm_num)).le
      have hfit := as_fit' hA hB (by norm_num) (abs_nonneg _) hA2
      rw [hornR_nil, mul_zero, add_zero, mul_one] at hfit
      exact h _ fa (by rw [va]; exact rel_ulp hF0 (id_arm (by linarith only [hA1]) hε hfit) hsm)
    · simp only [decide_eq_true_eq, hsm', ↓reduceIte]
      have hA2 : 1 / 64 ≤ val (ExecFloat.Binary.abs x) := by
        rw [va]; exact ah_wa_q64 ▸ ah_above hx (by norm_num) hsm' (by norm_num)
      by_cases hlg : ExecFloat.Binary.toNatBits x % 2 ^ 31 < (0x45800000#32).toNat
      · simp only [hlg, ↓reduceIte]
        have hA3 : val (ExecFloat.Binary.abs x) ≤ 2 ^ 12 := by
          rw [va]; exact (ah_wa_big ▸ ah_below hx (by norm_num) hlg (by norm_num)).le
        obtain ⟨fy, ey⟩ := as_log hI fa (T := 1 / 64) (by norm_num) hA2 hA1' hA3
        rw [va] at ey
        exact h _ fy (rel_ulp hF0 ey hlog)
      · simp only [hlg, ↓reduceIte]
        have hA3 : 2 ^ 12 ≤ val (ExecFloat.Binary.abs x) := by
          rw [va]; exact ah_wa_big ▸ ah_above hx (by norm_num) hlg (by norm_num)
        obtain ⟨fy, ey⟩ := as_big hI fa hA3
        rw [va] at ey
        exact h _ fy (rel_ulp hF0 ey hbig)
  intro r fr hr
  exact ah_odd Real.arsinh_neg hx fr hF0 hr

set_option maxHeartbeats 1000000 in
private theorem agAcoshFast_spec (hI : LP32Inst false W.L ch cs φ NL) {E : List ℚ} {B ε : ℚ}
    (hA : AcFit W.rc [] E B ε) (hB : (B : ℝ) = (1 / 64) / 2)
    (hlog : kerRel φ * (1 + 27 / 10 * (1 / 2 ^ 24) / ((1 / 64 + 1 / 6) / (1 + 1 / 64 + 1 / 6))) +
      27 / 10 * (1 / 2 ^ 24) / ((1 / 64 + 1 / 6) / (1 + 1 / 64 + 1 / 6)) ≤ 2 ^ N * (1 / 2 ^ 24))
    (hbig : kerRel φ * (1 + 1 / 8 * (1 / 2 ^ 24)) + 1 / 8 * (1 / 2 ^ 24) ≤ 2 ^ N * (1 / 2 ^ 24))
    (hsm : (2 * (1 / 2 ^ 24) + ((ε : ℝ) + 1 / 2 ^ 28)) / (9 / 10) ≤ 2 ^ N * (1 / 2 ^ 24))
    (hε0 : 0 ≤ ε) {x : Binary32} (hc : ahAcoshCond x) :
    Fin32 (agAcoshFast W x) ∧
      |val (agAcoshFast W x) - Real.arcosh (val x)| ≤ 2 ^ (N : ℤ) * ulp (Real.arcosh (val x)) := by
  obtain ⟨hw1, hw2⟩ := ah_acosh_cond hc
  obtain ⟨hx, hX1⟩ := ah_acosh_val hc
  have hm : ExecFloat.Binary.toNatBits x % 2 ^ 31 = ExecFloat.Binary.toNatBits x :=
    Nat.mod_eq_of_lt (by omega)
  have hX0 : 0 ≤ val x := by linarith only [hX1]
  have hF0 : 0 ≤ Real.arcosh (val x) := by
    rw [Real.arcosh]; exact Real.log_nonneg (by
      have := Real.sqrt_nonneg (val x ^ 2 - 1); linarith only [this, hX1])
  have hε' : (0 : ℝ) ≤ ε := by exact_mod_cast hε0
  unfold agAcoshFast
  simp only []
  rw [BitVec.toNat_ofNat (ExecFloat.Binary.toNatBits x), Nat.mod_eq_of_lt (bits32_lt x)]
  suffices h : ∀ r : Binary32, Fin32 r →
      |val r - Real.arcosh (val x)| ≤ 2 ^ N * (1 / 2 ^ 24) * Real.arcosh (val x) →
      Fin32 r ∧ |val r - Real.arcosh (val x)| ≤ 2 ^ (N : ℤ) * ulp (Real.arcosh (val x)) by
    by_cases hsm' : ExecFloat.Binary.toNatBits x < (0x3f820000#32).toNat
    · simp only [decide_eq_true_eq, hsm', ↓reduceIte]
      have hX2 : val x ≤ 1 + 1 / 64 := by
        have := ah_wa_164 ▸ ah_below hx (c := 0x3f820000) (by norm_num) (by rw [hm]; exact hsm')
          (by norm_num)
        rw [abs_of_nonneg hX0] at this; exact this.le
      obtain ⟨fy, ey⟩ := sq2_spec hx hX1 (by linarith only [hX2])
      have hfit := ac_fit' hA hB (by norm_num) (τ := val x - 1) (by linarith only [hX1])
        (by linarith only [hX2])
      have hF := arcosh_ge_sqrt (τ := val x - 1) (by linarith only [hX1]) (by linarith only [hX2])
      rw [show 1 + (val x - 1) = val x by ring] at hfit hF
      rw [hornR_nil, mul_zero, add_zero, mul_one] at hfit
      exact h _ fy (rel_ulp hF0 (small_comb2 (by norm_num) (by positivity)
        hF ey hfit) hsm)
    · simp only [decide_eq_true_eq, hsm', ↓reduceIte]
      have hX2 : 1 + 1 / 64 ≤ val x := by
        have := ah_wa_164 ▸ ah_above hx (c := 0x3f820000) (by norm_num) (by rw [hm]; exact hsm')
          (by norm_num)
        rwa [abs_of_nonneg hX0] at this
      by_cases hlg : ExecFloat.Binary.toNatBits x < (0x45800000#32).toNat
      · simp only [hlg, ↓reduceIte]
        have hX3 : val x ≤ 2 ^ 12 := by
          have := ah_wa_big ▸ ah_below hx (c := 0x45800000) (by norm_num) (by rw [hm]; exact hlg)
            (by norm_num)
          rw [abs_of_nonneg hX0] at this; exact this.le
        obtain ⟨fy, ey⟩ := ac_log hI hx (T := 1 / 64) (s0 := 1 / 6) (by norm_num) (by norm_num)
          (by norm_num) hX2 hX1 hX3
        exact h _ fy (rel_ulp hF0 ey hlog)
      · simp only [hlg, ↓reduceIte]
        have hX3 : 2 ^ 12 ≤ val x := by
          have := ah_wa_big ▸ ah_above hx (c := 0x45800000) (by norm_num) (by rw [hm]; exact hlg)
            (by norm_num)
          rwa [abs_of_nonneg hX0] at this
        obtain ⟨fy, ey⟩ := ac_big hI hx hX3
        exact h _ fy (rel_ulp hF0 ey hbig)
  intro r fr hr
  exact ⟨fr, ah_ulp (by rwa [abs_of_nonneg hF0])⟩

set_option maxHeartbeats 1000000 in
private theorem agAtanhFast_spec (hI : LP32Inst false W.L ch cs φ NL) {D : List ℚ} {B ε : ℚ}
    (hA : AtFit W.qt [] D B ε) (hB : (B : ℝ) = (1 / 64) ^ 2) (hε : (ε : ℝ) + 1 / 2 ^ 28 < 1)
    (hK : kerRel φ ≤ 1 / 4)
    (hlog : kerRel φ * (1 + 31 / 10 * (1 / 2 ^ 24) / (2 * ((1 / 64) / (1 + 1 / 64)))) +
      31 / 10 * (1 / 2 ^ 24) / (2 * ((1 / 64) / (1 + 1 / 64))) ≤ 2 ^ N * (1 / 2 ^ 24))
    (hsm : (0 + ((ε : ℝ) + 1 / 2 ^ 28)) / (1 - 0 - ((ε : ℝ) + 1 / 2 ^ 28)) ≤ 2 ^ N * (1 / 2 ^ 24))
    {x : Binary32} (hc : ahAtanhCond x) :
    Fin32 (agAtanhFast W x) ∧
      |val (agAtanhFast W x) - Real.artanh (val x)| ≤ 2 ^ (N : ℤ) * ulp (Real.artanh (val x)) := by
  obtain ⟨hx, hA1, hA2⟩ := ah_atanh_val hc
  have fa := abs_fin hx
  have va := val_abs hx
  have hF0 : 0 ≤ Real.artanh (|val x|) := Real.artanh_nonneg (abs_nonneg _)
  unfold agAtanhFast
  simp only []
  rw [ah_abs_word, ah_ax_eq]
  suffices h : ∀ r : Binary32, Fin32 r →
      |val r - Real.artanh (|val x|)| ≤ 2 ^ N * (1 / 2 ^ 24) * Real.artanh (|val x|) →
      Fin32 (sgnOr r (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) ∧
        |val (sgnOr r (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) - Real.artanh (val x)| ≤
          2 ^ (N : ℤ) * ulp (Real.artanh (val x)) by
    have hA2' : val (ExecFloat.Binary.abs x) ≤ 1 - 1 / 2 ^ 24 := by rw [va]; exact hA2
    by_cases hsm' : ExecFloat.Binary.toNatBits x % 2 ^ 31 < (0x3c800000#32).toNat
    · simp only [decide_eq_true_eq, hsm', ↓reduceIte]
      have hA3 : |val x| ≤ 1 / 64 := (ah_wa_q64 ▸ ah_below hx (by norm_num) hsm' (by norm_num)).le
      have hfit := at_fit' hA hB (by norm_num) (abs_nonneg _) hA3
      rw [hornR_nil, mul_zero, add_zero, mul_one] at hfit
      exact h _ fa (by rw [va]; exact rel_ulp hF0 (id_arm (by linarith only [hA1]) hε hfit) hsm)
    · simp only [decide_eq_true_eq, hsm', ↓reduceIte]
      have hA3 : 1 / 64 ≤ val (ExecFloat.Binary.abs x) := by
        rw [va]; exact ah_wa_q64 ▸ ah_above hx (by norm_num) hsm' (by norm_num)
      obtain ⟨fy, ey⟩ := at_log hI hK fa (T := 1 / 64) (by norm_num) hA3 hA2'
      rw [va] at ey
      exact h _ fy (rel_ulp hF0 ey hlog)
  intro r fr hr
  exact ah_odd artanh_odd hx fr hF0 hr

theorem agAsinhF_spec (hI : LP32Inst false W.L ch cs φ NL) {E : List ℚ} {B ε : ℚ}
    (hA : AsFit W.qs [] E B ε) (hB : (B : ℝ) = (1 / 64) ^ 2) (hε : (ε : ℝ) + 1 / 2 ^ 28 < 1)
    (hlog : kerRel φ * (1 + 27 / 10 * (1 / 2 ^ 24) / ((1 / 64) / (1 + 1 / 64))) +
      27 / 10 * (1 / 2 ^ 24) / ((1 / 64) / (1 + 1 / 64)) ≤ 2 ^ N * (1 / 2 ^ 24))
    (hbig : kerRel φ * (1 + 1 / 8 * (1 / 2 ^ 24)) + 1 / 8 * (1 / 2 ^ 24) ≤ 2 ^ N * (1 / 2 ^ 24))
    (hsm : (0 + ((ε : ℝ) + 1 / 2 ^ 28)) / (1 - 0 - ((ε : ℝ) + 1 / 2 ^ 28)) ≤ 2 ^ N * (1 / 2 ^ 24))
    {slow : Binary32 → Binary32} (hs : AsinhSpec32 slow 0) : AsinhSpec32 (agAsinhF W slow) N :=
  ah_asinh_wrap (by positivity) (fun _ hc => agAsinhFast_spec hI hA hB hε hlog hbig hsm hc) hs

theorem agAcoshF_spec (hI : LP32Inst false W.L ch cs φ NL) {E : List ℚ} {B ε : ℚ}
    (hA : AcFit W.rc [] E B ε) (hB : (B : ℝ) = (1 / 64) / 2)
    (hlog : kerRel φ * (1 + 27 / 10 * (1 / 2 ^ 24) / ((1 / 64 + 1 / 6) / (1 + 1 / 64 + 1 / 6))) +
      27 / 10 * (1 / 2 ^ 24) / ((1 / 64 + 1 / 6) / (1 + 1 / 64 + 1 / 6)) ≤ 2 ^ N * (1 / 2 ^ 24))
    (hbig : kerRel φ * (1 + 1 / 8 * (1 / 2 ^ 24)) + 1 / 8 * (1 / 2 ^ 24) ≤ 2 ^ N * (1 / 2 ^ 24))
    (hsm : (2 * (1 / 2 ^ 24) + ((ε : ℝ) + 1 / 2 ^ 28)) / (9 / 10) ≤ 2 ^ N * (1 / 2 ^ 24))
    (hε0 : 0 ≤ ε) {slow : Binary32 → Binary32} (hs : AcoshSpec32 slow 0) :
    AcoshSpec32 (agAcoshF W slow) N :=
  ah_acosh_wrap (by positivity) (fun _ hc => agAcoshFast_spec hI hA hB hlog hbig hsm hε0 hc) hs

theorem agAtanhF_spec (hI : LP32Inst false W.L ch cs φ NL) {D : List ℚ} {B ε : ℚ}
    (hA : AtFit W.qt [] D B ε) (hB : (B : ℝ) = (1 / 64) ^ 2) (hε : (ε : ℝ) + 1 / 2 ^ 28 < 1)
    (hK : kerRel φ ≤ 1 / 4)
    (hlog : kerRel φ * (1 + 31 / 10 * (1 / 2 ^ 24) / (2 * ((1 / 64) / (1 + 1 / 64)))) +
      31 / 10 * (1 / 2 ^ 24) / (2 * ((1 / 64) / (1 + 1 / 64))) ≤ 2 ^ N * (1 / 2 ^ 24))
    (hsm : (0 + ((ε : ℝ) + 1 / 2 ^ 28)) / (1 - 0 - ((ε : ℝ) + 1 / 2 ^ 28)) ≤ 2 ^ N * (1 / 2 ^ 24))
    {slow : Binary32 → Binary32} (hs : AtanhSpec32 slow 0) : AtanhSpec32 (agAtanhF W slow) N :=
  ah_atanh_wrap (by positivity) (fun _ hc => agAtanhFast_spec hI hA hB hε hK hlog hsm hc) hs

end Aggressive

end Mathri.Asinh
