/-
The binary32 `atan` core (`Mathri.Atan.atKF`) keeps its promise: for a finite binary64 `q` in
`(0, 1]` (not too small: `η ≤ q/2^800`), `K(q)` is finite and within `7·u·arctan q` of `arctan q`
(`atK_spec`); at `q = 0` it is `0` exactly (`atK_zero`).
-/
import Mathri.Atan.F32.Red
import Mathri.Atan.F32.Table
import Mathri.Atan.F32.Err

namespace Mathri.Atan

open Mathri.F64 Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

theorem rn_div {a b : Binary64} {A : ℝ} (ha : Fin64 a) (hb : Fin64 b) (hA : |val a| ≤ A)
    (hb0 : 1 / 2 ≤ val b) (hAB : A ≤ 2 ^ 60) :
    Fin64 (a / b) ∧ |val (a / b) - val a / val b| ≤ u * |val a / val b| + η ∧
      |val (a / b)| ≤ 2 * (2 * A) + 1 := by
  have hb0' : 0 < val b := by linarith
  have hq : |val a / val b| ≤ 2 * A := by
    rw [abs_div, abs_of_pos hb0', div_le_iff₀ hb0']
    have := abs_nonneg (val a); nlinarith
  have hf : Fin64 (a / b) := div_fin ha hb hb0'.ne' (hq.trans (by
    rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]
    calc 2 * A ≤ 2 * 2 ^ 60 := by linarith
      _ ≤ 2 ^ 1023 := by norm_num))
  have he : |val (a / b) - val a / val b| ≤ u * |val a / val b| + η := by
    rw [div_val hb hf]; exact roundAt_err _
  refine ⟨hf, he, ?_⟩
  have := abs_le_of_sub he
  have hu : u ≤ 1 := by unfold u; exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have hη : η ≤ 1 := by unfold η; exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have : u * |val a / val b| ≤ 2 * A := (mul_le_of_le_one_left (abs_nonneg _) hu).trans hq
  linarith

theorem cast_abs_le' {q c : ℚ} (h : |q| ≤ c) : |(q : ℝ)| ≤ c := by
  rw [← Rat.cast_abs]; exact_mod_cast h

/-- `Q - i/64` is exact: `i = 0`, or `Q ≥ 1/128` and the difference is a multiple of `2^-59`
below `2^-7`. -/
theorem at_sub_onGrid {Q : ℝ} (hQ : OnGrid Q) (h0 : 0 ≤ Q) {i : ℕ}
    (hQi : |Q - i / 64| ≤ 1 / 128) (hi : i = 0 ∨ 1 / 128 ≤ Q) : OnGrid (Q - i / 64) := by
  rcases hi with hi | hi
  · subst hi; simpa using hQ
  · obtain ⟨n, hn⟩ := exists_int_of_le hQ (-7) (by
      rw [abs_of_nonneg h0]; norm_num; linarith)
    refine ⟨n - i * 2 ^ 53, -59, ?_, ?_, by norm_num⟩
    · rw [hn, show (-7 : ℤ) - 52 = -59 by norm_num]; push_cast
      rw [show (2 : ℝ) ^ (-59 : ℤ) = 1 / 2 ^ 59 by norm_num]; ring
    · have e : Q - i / 64 = ((n - i * 2 ^ 53 : ℤ) : ℝ) * 2 ^ (-59 : ℤ) := by
        rw [hn, show (-7 : ℤ) - 52 = -59 by norm_num]; push_cast
        rw [show (2 : ℝ) ^ (-59 : ℤ) = 1 / 2 ^ 59 by norm_num]; ring
      rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-59 : ℤ)),
        show (2 : ℝ) ^ (-59 : ℤ) = 1 / 2 ^ 59 by norm_num] at hQi
      have h1 : |((n - i * 2 ^ 53 : ℤ) : ℝ)| ≤ 2 ^ 52 := by
        have : |((n - i * 2 ^ 53 : ℤ) : ℝ)| * (1 / 2 ^ 59) ≤ 1 / 128 := hQi
        have e2 : |((n - i * 2 ^ 53 : ℤ) : ℝ)| = |((n - i * 2 ^ 53 : ℤ) : ℝ)| * (1 / 2 ^ 59) * 2 ^ 59 := by
          field_simp
        rw [e2]
        have := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 2 ^ 59)
        linarith
      have h2 : |n - i * 2 ^ 53| ≤ 2 ^ 52 := by
        rw [← Int.cast_abs] at h1; exact_mod_cast h1
      omega

set_option maxHeartbeats 1000000 in
/-- **The core**, on `q ∈ (0, 1]`. -/
theorem atK_spec {W : AtWords} {c1 c2 c3 : ℚ} {d : ℕ} (hI : AtInst W c1 c2 c3 d) {q : Binary64}
    (hq : Fin64 q) (h0 : 0 < val q) (h1 : val q ≤ 1) (hη : η ≤ val q / 2 ^ 800) :
    Fin64 (atKF W q) ∧ |val (atKF W q) - Real.arctan (val q)| ≤ 7 * u * Real.arctan (val q) := by
  obtain ⟨hb1, hb2, hb3⟩ := hI.bnd
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨d1, d2⟩, d3⟩ := hdec
  obtain ⟨f1, v1⟩ := of_decodes d1
  obtain ⟨f2, v2⟩ := of_decodes d2
  obtain ⟨f3, v3⟩ := of_decodes d3
  have r1 : |(c1 : ℝ) + 1 / 3| ≤ 1 / 2 ^ 54 := by
    have := cast_abs_le' hb1; push_cast at this; exact this
  have r2 : |(c2 : ℝ) - 1 / 5| ≤ 1 / 2 ^ 55 := by
    have := cast_abs_le' hb2; push_cast at this; exact this
  have r3 : |(c3 : ℝ) + 1 / 7| ≤ 1 / 2 ^ 55 := by
    have := cast_abs_le' hb3; push_cast at this; exact this
  have a1 : |val (f64w W.wC1)| ≤ 1 := by
    rw [v1]; obtain ⟨l, r⟩ := abs_le.1 r1; exact abs_le.2 ⟨by linarith, by linarith⟩
  have a2 : |val (f64w W.wC2)| ≤ 1 := by
    rw [v2]; obtain ⟨l, r⟩ := abs_le.1 r2; exact abs_le.2 ⟨by linarith, by linarith⟩
  have a3 : |val (f64w W.wC3)| ≤ 1 := by
    rw [v3]; obtain ⟨l, r⟩ := abs_le.1 r3; exact abs_le.2 ⟨by linarith, by linarith⟩
  -- the reduction
  obtain ⟨i, hi64, htf, htv, hQi, hi0, hbits⟩ := at_red hq h0.le h1
  set s := q * f64w w64 + f64w wSH with hs
  set t := (s - f64w wSH) * f64w wI64 with ht
  have ht0 : (0 : ℝ) ≤ i / 64 := by positivity
  have ht1 : (i : ℝ) / 64 ≤ 1 := by
    rw [div_le_one (by norm_num)]; exact_mod_cast hi64
  -- the table entry
  have htab : atTab W.T (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)) =
      ExecFloat.Binary.ofNatBits (W.T.getD i 0).toNat := by
    unfold atTab; rw [hI.len, hbits]
  obtain ⟨fT, eT⟩ := hI.tab_spec hi64
  -- n = q - t, exact
  have hnf : Fin64 (q - t) := sub_fin hq htf (by
    rw [htv]; refine hQi.trans ?_
    rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]; norm_num)
  have hnv : val (q - t) = val q - i / 64 := by
    rw [sub_exact hnf (by rw [htv]; exact at_sub_onGrid (onGrid_val hq) h0.le hQi hi0), htv]
  have hna : |val (q - t)| ≤ 1 / 128 := by rw [hnv]; exact hQi
  -- p, d, h
  obtain ⟨fOne, vOne⟩ := wOne_spec
  have hqa : |val q| ≤ 1 := by rw [abs_of_pos h0]; exact h1
  have hta : |val t| ≤ 1 := by rw [htv, abs_of_nonneg ht0]; exact ht1
  obtain ⟨gp, ep, -⟩ := rn_mul hq htf hqa hta (by norm_num)
  have hqt : |val q * val t| ≤ 1 := (pm hqa hta).trans (by norm_num)
  have hu8 : u ≤ 1 / 32 := by rw [u_eq]; norm_num
  have hη8 : η ≤ 1 / 8 := η_le.trans (by norm_num)
  have huqt : u * |val q * val t| ≤ 1 / 32 :=
    (mul_le_mul hu8 hqt (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hpa : |val (q * t)| ≤ 2 := by
    have := abs_le_of_sub ep
    clear_value s t; generalize u = U at *; generalize η = E at *
    linarith only [this, hqt, huqt, hη8]
  have hpnn : -1 / 4 ≤ val (q * t) := by
    have := (abs_le.1 ep).1
    have hqt0 : 0 ≤ val q * val t := by rw [htv]; exact mul_nonneg h0.le ht0
    clear_value s t; generalize u = U at *; generalize η = E at *
    linarith only [this, hqt0, huqt, hη8]
  obtain ⟨gd, ed, -⟩ := rn_add fOne gp (by rw [vOne]) hpa (by norm_num)
  have hd2 : 1 / 2 ≤ val (f64w wOne + q * t) := by
    have h4 := (abs_le.1 ed).1
    have h3 : |val (f64w wOne) + val (q * t)| ≤ 3 := by
      refine (abs_add_le _ _).trans ?_; rw [vOne]; norm_num; linarith only [hpa]
    have hb8 : u * |val (f64w wOne) + val (q * t)| ≤ 1 / 8 :=
      (mul_le_mul hu8 h3 (abs_nonneg _) (by norm_num)).trans (by norm_num)
    rw [vOne] at h4 hb8
    clear_value s t; generalize u = U at *; generalize η = E at *
    linarith only [hb8, hpnn, hη8, h4]
  obtain ⟨gh, eh, hha⟩ := rn_div hnf gd hna hd2 (by norm_num)
  -- the polynomial
  set h := (q - t) / (f64w wOne + q * t) with hh
  obtain ⟨gS, eS, aS⟩ := rn_mul gh gh hha hha (by norm_num)
  obtain ⟨gm, em, am⟩ := rn_mul gh gS hha aS (by norm_num)
  obtain ⟨gb3, eb3, ab3⟩ := rn_mul gS f3 aS a3 (by norm_num)
  obtain ⟨ga2, ea2, aa2⟩ := rn_add f2 gb3 a2 ab3 (by norm_num)
  obtain ⟨gb2, eb2, ab2⟩ := rn_mul gS ga2 aS aa2 (by norm_num)
  obtain ⟨gP, eP, aP⟩ := rn_add f1 gb2 a1 ab2 (by norm_num)
  obtain ⟨gmP, emP, amP⟩ := rn_mul gm gP am aP (by norm_num)
  obtain ⟨gy, ey, ay⟩ := rn_add gh gmP hha amP (by norm_num)
  have aT : |val (ExecFloat.Binary.ofNatBits (W.T.getD i 0).toNat : Binary64)| ≤ 2 := by
    have hA : Real.arctan (i / 64) ≤ 1 := (Real.arctan_le_self ht0).trans ht1
    have hA0 : 0 ≤ Real.arctan (i / 64) := Real.arctan_nonneg.2 ht0
    have := abs_le_of_sub eT
    rw [abs_of_nonneg hA0] at this
    have hu1 : (1 + 1 / 64) * u ≤ 1 := by rw [u_eq]; norm_num
    have hp : (1 + 1 / 64) * u * Real.arctan (i / 64) ≤ 1 :=
      (mul_le_mul hu1 hA hA0 (by norm_num)).trans (by norm_num)
    linarith only [this, hp, hA]
  obtain ⟨gr, er, -⟩ := rn_add fT gy aT ay (by norm_num)
  have hK : atKF W q = ExecFloat.Binary.ofNatBits (W.T.getD i 0).toNat + atPolyF W h := by
    change atTab W.T (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)) + atPolyF W (atRedF q t) = _
    rw [htab]; rfl
  refine ⟨hK ▸ gr, ?_⟩
  rw [hK]
  rw [v1, v2, v3, vOne, hnv, htv] at *
  have := atK_real h0 h1 hη ht0 ht1 hQi (hi0.imp (fun h => by rw [h]; simp) id) eT r1 r2 r3 ep ed eh eS em eb3 ea2 eb2 eP emP ey er
  exact this

/-- **The core at `0`**: `K(±0) = 0`. -/
theorem atK_zero {W : AtWords} {c1 c2 c3 : ℚ} {d : ℕ} (hI : AtInst W c1 c2 c3 d) {q : Binary64}
    (hq : Fin64 q) (h0 : val q = 0) : Fin64 (atKF W q) ∧ val (atKF W q) = 0 := by
  obtain ⟨i, hi64, htf, htv, hQi, hi0, hbits⟩ := at_red hq h0.ge (by rw [h0]; norm_num)
  have hi : i = 0 := by
    rcases hi0 with h | h
    · exact h
    · rw [h0] at h; norm_num at h
  subst hi
  simp only [Nat.cast_zero, zero_div] at htv
  set s := q * f64w w64 + f64w wSH with hs
  set t := (s - f64w wSH) * f64w wI64 with ht
  have htab : atTab W.T (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)) =
      ExecFloat.Binary.ofNatBits (W.T.getD 0 0).toNat := by
    unfold atTab; rw [hI.len, hbits]
  obtain ⟨fT, eT⟩ := hI.tab_spec (i := 0) (by norm_num)
  simp only [Nat.cast_zero, zero_div, Real.arctan_zero, mul_zero] at eT
  have vT : val (ExecFloat.Binary.ofNatBits (W.T.getD 0 0).toNat : Binary64) = 0 := by
    simpa using eT
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨d1, d2⟩, d3⟩ := hdec
  obtain ⟨f1, -⟩ := of_decodes d1
  obtain ⟨f2, -⟩ := of_decodes d2
  obtain ⟨f3, -⟩ := of_decodes d3
  obtain ⟨fOne, vOne⟩ := wOne_spec
  have g0 : OnGrid 0 := ⟨0, 0, by simp, by norm_num, by norm_num⟩
  have big : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) := by norm_cast
  -- every step is exact
  have hnf : Fin64 (q - t) := sub_fin hq htf (by rw [h0, htv]; norm_num)
  have hnv : val (q - t) = 0 := by rw [sub_exact hnf (by rw [h0, htv]; norm_num; exact g0), h0, htv]; norm_num
  have hpf : Fin64 (q * t) := mul_fin hq htf (by rw [h0, htv]; norm_num)
  have hpv : val (q * t) = 0 := by rw [mul_exact hpf (by rw [h0, htv]; norm_num; exact g0), h0, htv]; norm_num
  have hdf : Fin64 (f64w wOne + q * t) := add_fin fOne hpf (by rw [vOne, hpv, big]; norm_num)
  have hdv : val (f64w wOne + q * t) = 1 := by
    rw [add_exact hdf (by rw [vOne, hpv]; norm_num; exact onGrid_int 1 (by norm_num)), vOne, hpv]
    norm_num
  set h := (q - t) / (f64w wOne + q * t) with hh
  have hhf : Fin64 h := div_fin hnf hdf (by rw [hdv]; norm_num) (by rw [hnv, hdv, big]; norm_num)
  have hhv : val h = 0 := by
    rw [div_val hdf hhf, hnv, hdv, zero_div]; exact roundAt_of_onGrid g0
  -- the polynomial at h = 0
  have mul0 : ∀ {a b : Binary64}, Fin64 a → Fin64 b → val a = 0 → |val b| ≤ 2 ^ 100 →
      Fin64 (a * b) ∧ val (a * b) = 0 := by
    intro a b ha hb hv hbb
    have hf : Fin64 (a * b) := mul_fin ha hb (by rw [hv, zero_mul, big]; norm_num)
    exact ⟨hf, by rw [mul_exact hf (by rw [hv, zero_mul]; exact g0), hv, zero_mul]⟩
  have mul0' : ∀ {a b : Binary64}, Fin64 a → Fin64 b → |val a| ≤ 2 ^ 100 → val b = 0 →
      Fin64 (a * b) ∧ val (a * b) = 0 := by
    intro a b ha hb haa hv
    have hf : Fin64 (a * b) := mul_fin ha hb (by rw [hv, mul_zero, big]; norm_num)
    exact ⟨hf, by rw [mul_exact hf (by rw [hv, mul_zero]; exact g0), hv, mul_zero]⟩
  have add0 : ∀ {a b : Binary64}, Fin64 a → Fin64 b → val a = 0 → val b = 0 →
      Fin64 (a + b) ∧ val (a + b) = 0 := by
    intro a b ha hb hva hvb
    have hf : Fin64 (a + b) := add_fin ha hb (by rw [hva, hvb, big]; norm_num)
    exact ⟨hf, by rw [add_exact hf (by rw [hva, hvb]; norm_num; exact g0), hva, hvb]; norm_num⟩
  have addr : ∀ {a b : Binary64}, Fin64 a → Fin64 b → |val a| ≤ 1 → |val b| ≤ 1 →
      Fin64 (a + b) := by
    intro a b ha hb haa hbb
    exact add_fin ha hb ((abs_add_le _ _).trans (by rw [big]; norm_num; linarith))
  obtain ⟨gS, vS⟩ := mul0 hhf hhf hhv (by rw [hhv]; norm_num)
  obtain ⟨gm, vm⟩ := mul0 hhf gS hhv (by rw [vS]; norm_num)
  set S := h * h
  -- P is finite (its value does not matter)
  obtain ⟨gb3, vb3⟩ := mul0 gS f3 vS (by
    obtain ⟨-, v3⟩ := of_decodes d3; rw [v3]; have := cast_abs_le' hI.bnd.2.2
    push_cast at this; obtain ⟨l, r⟩ := abs_le.1 this
    exact abs_le.2 ⟨by linarith, by linarith⟩)
  have ga2 : Fin64 (f64w W.wC2 + S * f64w W.wC3) := add_fin f2 gb3 (by
    rw [vb3, add_zero]; obtain ⟨-, v2⟩ := of_decodes d2; rw [v2]
    have := cast_abs_le' hI.bnd.2.1; push_cast at this; obtain ⟨l, r⟩ := abs_le.1 this
    rw [big]; exact abs_le.2 ⟨by norm_num; linarith, by norm_num; linarith⟩)
  obtain ⟨gb2, vb2⟩ := mul0 gS ga2 vS (by
    rw [add_val ga2, vb3, add_zero]; obtain ⟨-, v2⟩ := of_decodes d2; rw [v2]
    have := cast_abs_le' hI.bnd.2.1; push_cast at this; obtain ⟨l, r⟩ := abs_le.1 this
    rw [roundAt_of_onGrid (by rw [← v2]; exact onGrid_val f2)]
    exact abs_le.2 ⟨by norm_num; linarith, by norm_num; linarith⟩)
  have gP : Fin64 (f64w W.wC1 + S * (f64w W.wC2 + S * f64w W.wC3)) := add_fin f1 gb2 (by
    rw [vb2, add_zero]; obtain ⟨-, v1⟩ := of_decodes d1; rw [v1]
    have := cast_abs_le' hI.bnd.1; push_cast at this; obtain ⟨l, r⟩ := abs_le.1 this
    rw [big]; exact abs_le.2 ⟨by norm_num; linarith, by norm_num; linarith⟩)
  obtain ⟨gmP, vmP⟩ := mul0 gm gP vm (by
    rw [add_val gP, vb2, add_zero]; obtain ⟨-, v1⟩ := of_decodes d1; rw [v1]
    have := cast_abs_le' hI.bnd.1; push_cast at this; obtain ⟨l, r⟩ := abs_le.1 this
    rw [roundAt_of_onGrid (by rw [← v1]; exact onGrid_val f1)]
    exact abs_le.2 ⟨by norm_num; linarith, by norm_num; linarith⟩)
  obtain ⟨gy, vy⟩ := add0 hhf gmP hhv vmP
  obtain ⟨gr, vr⟩ := add0 fT gy vT vy
  have hK : atKF W q = ExecFloat.Binary.ofNatBits (W.T.getD 0 0).toNat + atPolyF W h := by
    change atTab W.T (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)) + atPolyF W (atRedF q t) = _
    rw [htab]; rfl
  rw [hK]
  exact ⟨gr, vr⟩

end Mathri.Atan
