/-
The reduction of `powf`'s exponential, the one of `exp2f` (`Mathri.Exp2.e2_red`) on a binary64
`t` with `-151 ≤ t < 128`:

    s = t + SH  is  SH + k/64  with  |t - k/64| ≤ 1/128  (`SH = 1.5·2^46`, round to nearest)
    r = t - (s - SH)  is exactly  t - k/64

and the word of `s` holds `k` in its low bits, as `exp2f`'s core (`Mathri.Exp2.e2Core_spec`)
reads it.
-/
module

public import Mathri.Pow.F32.Fn
public import Mathri.Exp2.F32.Kernel
public import Mathri.Exp.F32.Red
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

set_option maxHeartbeats 1000000 in
/-- **The reduction.** -/
private theorem pw_red {t : Binary64} (htf : Fin64 t) (hlo : -151 ≤ val t) (hhi : val t < 128) :
    ∃ k : ℤ, -9664 ≤ k ∧ k ≤ 8192 ∧
      Fin64 (t - (t + f64w wSH - f64w wSH)) ∧
      val (t - (t + f64w wSH - f64w wSH)) = val t - k / 64 ∧
      |val t - k / 64| ≤ 1 / 128 ∧
      (ExecFloat.Binary.toNatBits (t + f64w wSH) : ℤ) % 4503599627370496 =
        2251799813685248 + k := by
  set T := val t with hTd
  obtain ⟨hSf, hSv⟩ := wSH_spec
  set SH : ℝ := 105553116266496 with hSHd
  -- s
  have hsf : Fin64 (t + f64w wSH) := add_fin htf hSf (by
    rw [hSv]
    have : (0 : ℝ) ≤ T + SH := by rw [hSHd]; linarith
    rw [abs_of_nonneg this, show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]
    rw [hSHd]; norm_num; linarith)
  have hsv : val (t + f64w wSH) = Model.roundAt fmt (T + SH) := by
    rw [add_val hsf, hSv]
  -- the nearest multiple of 1/64
  set k0 : ℤ := ⌊64 * T + 1 / 2⌋ with hk0
  have hk0a : (k0 : ℝ) ≤ 64 * T + 1 / 2 := Int.floor_le _
  have hk0b : 64 * T + 1 / 2 < k0 + 1 := Int.lt_floor_add_one _
  have hk0lo : -9665 < k0 := by
    have : (-9665 : ℝ) < k0 := by linarith
    exact_mod_cast this
  have hk0hi : k0 < 8193 := by
    have : (k0 : ℝ) < 8193 := by linarith
    exact_mod_cast this
  have hg : OnGrid (SH + k0 / 64) := by
    refine ⟨6755399441055744 + k0, -6, ?_, ?_, by norm_num⟩
    · rw [hSHd]; push_cast; rw [show (2 : ℝ) ^ (-6 : ℤ) = 1 / 64 by norm_num]; ring
    · rw [abs_lt]; constructor <;> omega
  have hnear := round_nearest hg (T + SH)
  have hgz : |SH + k0 / 64 - (T + SH)| ≤ 1 / 128 := by
    rw [show SH + k0 / 64 - (T + SH) = k0 / 64 - T by ring, abs_le]
    constructor <;> linarith
  rw [← hsv] at hnear
  have hs1 : |val (t + f64w wSH) - (T + SH)| ≤ 1 / 128 := hnear.trans hgz
  -- `s` is a multiple of `1/64`
  have hsbig : (2 : ℝ) ^ (46 : ℤ) ≤ |val (t + f64w wSH)| := by
    have := (abs_le.1 hs1).1
    have h46 : (2 : ℝ) ^ (46 : ℤ) = 70368744177664 := by norm_num
    rw [h46, abs_of_nonneg (by rw [hSHd] at this; linarith)]
    rw [hSHd] at this; linarith
  obtain ⟨n, hn⟩ := exists_int_of_le (hsv ▸ onGrid_roundAt (T + SH)) 46 hsbig
  rw [show (46 : ℤ) - 52 = -6 by norm_num] at hn
  have h64 : (2 : ℝ) ^ (-6 : ℤ) = 1 / 64 := by norm_num
  set k : ℤ := n - 6755399441055744 with hkd
  have hsk : val (t + f64w wSH) = SH + k / 64 := by
    rw [hn, h64, hkd, hSHd]; push_cast; ring
  have hkX : |T - k / 64| ≤ 1 / 128 := by
    rw [hsk, show SH + k / 64 - (T + SH) = -(T - k / 64) by ring, abs_neg] at hs1
    exact hs1
  have hk1 : -9664 ≤ k := by
    have : (-9665 : ℝ) < k := by have := (abs_le.1 hkX).2; linarith
    have : (-9665 : ℤ) < k := by exact_mod_cast this
    omega
  have hk2 : k ≤ 8192 := by
    have : (k : ℝ) < 8193 := by have := (abs_le.1 hkX).1; linarith
    have : k < (8193 : ℤ) := by exact_mod_cast this
    omega
  -- kd = s - SH = k/64, exactly
  have hkg : OnGrid ((k : ℝ) / 64) :=
    ⟨k, -6, by rw [h64]; ring, by rw [abs_lt]; constructor <;> omega, by norm_num⟩
  have hkdf : Fin64 (t + f64w wSH - f64w wSH) := sub_fin hsf hSf (by
    rw [hsk, hSv, show SH + k / 64 - SH = (k : ℝ) / 64 by rw [hSHd]; ring]
    rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast, abs_le]
    constructor
    · have : (-9664 : ℝ) ≤ k := by exact_mod_cast hk1
      have : (0 : ℝ) < 2 ^ (1023 : ℕ) := by positivity
      norm_num; linarith
    · have : (k : ℝ) ≤ 8192 := by exact_mod_cast hk2
      norm_num; linarith)
  have hkdv : val (t + f64w wSH - f64w wSH) = k / 64 := by
    have : val (t + f64w wSH) - val (f64w wSH) = k / 64 := by rw [hsk, hSv, hSHd]; ring
    rw [sub_exact hkdf (by rw [this]; exact hkg), this]
  -- r = t - kd, exactly
  have hrg : OnGrid (T - k / 64) := Mathri.Exp.onGrid_sub_k64 (onGrid_val htf) k hkX
  have hrf : Fin64 (t - (t + f64w wSH - f64w wSH)) := sub_fin htf hkdf (by
    rw [hkdv]
    refine hkX.trans ?_
    rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]; norm_num)
  have hrv : val (t - (t + f64w wSH - f64w wSH)) = T - k / 64 := by
    rw [sub_exact hrf (by rw [hkdv]; exact hrg), hkdv]
  -- the low bits of s
  have hbits := toNatBits_mod_normal (t + f64w wSH) hsf (6755399441055744 + k) (-6)
    (by rw [hsk, h64, hSHd]; push_cast; ring) (by omega) (by omega) (by norm_num)
  refine ⟨k, hk1, hk2, hrf, hrv, hkX, ?_⟩
  rw [hbits]; ring

/-- Error of the Estrin degree-5 polynomial `pwE2Poly` against `e2PolyR` on `|r| ≤ 1/127`. -/
private theorem pwE2Poly_real {r c1 c2 c3 c4 c5 r2 m3 q23 m5 q45 m45 q25 m1 m25 q : ℝ}
    (hr : |r| ≤ 1 / 127)
    (hc1 : |c1| ≤ 7 / 10) (hc2 : |c2| ≤ 1 / 4) (hc3 : |c3| ≤ 1 / 16)
    (hc4 : |c4| ≤ 1 / 64) (hc5 : |c5| ≤ 1 / 512)
    (er2 : |r2 - r * r| ≤ u * |r * r| + η)
    (em3 : |m3 - r * c3| ≤ u * |r * c3| + η)
    (eq23 : |q23 - (c2 + m3)| ≤ u * |c2 + m3| + η)
    (em5 : |m5 - r * c5| ≤ u * |r * c5| + η)
    (eq45 : |q45 - (c4 + m5)| ≤ u * |c4 + m5| + η)
    (em45 : |m45 - r2 * q45| ≤ u * |r2 * q45| + η)
    (eq25 : |q25 - (q23 + m45)| ≤ u * |q23 + m45| + η)
    (em1 : |m1 - r * c1| ≤ u * |r * c1| + η)
    (em25 : |m25 - r2 * q25| ≤ u * |r2 * q25| + η)
    (eq : |q - (m1 + m25)| ≤ u * |m1 + m25| + η) :
    |q - e2PolyR c1 c2 c3 c4 c5 r| ≤ 1 / 2 ^ 59 := by
  have hu : u = 1 / 2 ^ 53 := by norm_num
  have hη : η ≤ 1 / 2 ^ 200 := η_le
  have hη0 : (0 : ℝ) ≤ η := by positivity
  rw [hu] at er2 em3 eq23 em5 eq45 em45 eq25 em1 em25 eq
  -- `r2 ≈ r²`
  have hr2 : |r * r| ≤ 1 / 16129 := by
    have := pm hr hr; linarith only [this]
  have dr2 : |r2 - r * r| ≤ 1 / 2 ^ 66 := by linarith only [er2, hr2, hη]
  have ar2 : |r2| ≤ 1 / 16000 := by have := abs_le_of_sub dr2; linarith only [this, hr2]
  -- `q23 ≈ c2 + r·c3`
  have am3 : |r * c3| ≤ 1 / 2032 := by have := pm hr hc3; linarith only [this]
  have dm3 : |m3 - r * c3| ≤ 1 / 2 ^ 63 := by linarith only [em3, am3, hη]
  have bm3 : |m3| ≤ 1 / 2000 := by have := abs_le_of_sub dm3; linarith only [this, am3]
  have aq23' : |c2 + m3| ≤ 26 / 100 := by have := abs_add_le c2 m3; linarith only [this, hc2, bm3]
  have dq23 : |q23 - (c2 + r * c3)| ≤ 3 / 10 / 2 ^ 53 := by
    have h1 := abs_sub_le q23 (c2 + m3) (c2 + r * c3)
    rw [show c2 + m3 - (c2 + r * c3) = m3 - r * c3 by ring] at h1
    linarith only [h1, eq23, aq23', dm3, hη]
  have aq23 : |q23| ≤ 27 / 100 := by
    have h1 := abs_le_of_sub dq23; have h2 := abs_add_le c2 (r * c3); linarith only [h1, h2, hc2, am3]
  -- `q45 ≈ c4 + r·c5`
  have am5 : |r * c5| ≤ 1 / 65024 := by have := pm hr hc5; linarith only [this]
  have dm5 : |m5 - r * c5| ≤ 1 / 2 ^ 68 := by linarith only [em5, am5, hη]
  have bm5 : |m5| ≤ 1 / 64000 := by have := abs_le_of_sub dm5; linarith only [this, am5]
  have aq45' : |c4 + m5| ≤ 2 / 100 := by have := abs_add_le c4 m5; linarith only [this, hc4, bm5]
  have dq45 : |q45 - (c4 + r * c5)| ≤ 3 / 100 / 2 ^ 53 := by
    have h1 := abs_sub_le q45 (c4 + m5) (c4 + r * c5)
    rw [show c4 + m5 - (c4 + r * c5) = m5 - r * c5 by ring] at h1
    linarith only [h1, eq45, aq45', dm5, hη]
  have aq45 : |q45| ≤ 2 / 100 := by
    have h1 := abs_le_of_sub dq45; have h2 := abs_add_le c4 (r * c5); linarith only [h1, h2, hc4, am5]
  -- `m45 ≈ r²·(c4 + r·c5)`
  have a45_e : |c4 + r * c5| ≤ 2 / 100 := by have := abs_add_le c4 (r * c5); linarith only [this, hc4, am5]
  have dm45_1 : |r2 * q45 - r * r * (c4 + r * c5)| ≤ 1 / 2 ^ 70 := by
    have := err_mul dr2 dq45 hr2 aq45; linarith only [this]
  have am45_0 : |r2 * q45| ≤ 1 / 800000 := by have := pm ar2 aq45; linarith only [this]
  have dm45 : |m45 - r * r * (c4 + r * c5)| ≤ 1 / 2 ^ 69 := by
    have := abs_sub_le m45 (r2 * q45) (r * r * (c4 + r * c5))
    linarith only [this, em45, am45_0, dm45_1, hη]
  have bm45 : |m45| ≤ 1 / 700000 := by
    have := abs_le_of_sub dm45; have := pm hr2 a45_e; linarith only [‹|m45| ≤ _›, this]
  -- `q25 ≈ (c2 + r·c3) + r²·(c4 + r·c5)`
  set P25 := (c2 + r * c3) + r * r * (c4 + r * c5)
  have aP25 : |P25| ≤ 27 / 100 := by
    have h1 := abs_add_le (c2 + r * c3) (r * r * (c4 + r * c5))
    have h2 := abs_add_le c2 (r * c3)
    have h3 := pm hr2 a45_e
    linarith only [h1, h2, h3, hc2, am3]
  have aq25' : |q23 + m45| ≤ 28 / 100 := by have := abs_add_le q23 m45; linarith only [this, aq23, bm45]
  have dq25 : |q25 - P25| ≤ 6 / 10 / 2 ^ 53 := by
    have h1 := abs_sub_le q25 (q23 + m45) P25
    have h2 : q23 + m45 - P25 = (q23 - (c2 + r * c3)) + (m45 - r * r * (c4 + r * c5)) := by ring
    rw [h2] at h1
    have h3 := abs_add_le (q23 - (c2 + r * c3)) (m45 - r * r * (c4 + r * c5))
    linarith only [h1, h3, eq25, aq25', dq23, dm45, hη]
  have aq25 : |q25| ≤ 28 / 100 := by have := abs_le_of_sub dq25; linarith only [this, aP25]
  -- `m25 ≈ r²·P25`
  have dm25_1 : |r2 * q25 - r * r * P25| ≤ 1 / 2 ^ 65 := by
    have := err_mul dr2 dq25 hr2 aq25; linarith only [this]
  have am25_0 : |r2 * q25| ≤ 1 / 50000 := by have := pm ar2 aq25; linarith only [this]
  have dm25 : |m25 - r * r * P25| ≤ 1 / 2 ^ 64 := by
    have := abs_sub_le m25 (r2 * q25) (r * r * P25)
    linarith only [this, em25, am25_0, dm25_1, hη]
  have bm25 : |m25| ≤ 1 / 40000 := by
    have := abs_le_of_sub dm25; have := pm hr2 aP25; linarith only [‹|m25| ≤ _›, this]
  -- `m1 ≈ r·c1` and `q ≈ m1 + m25`
  have am1 : |r * c1| ≤ 7 / 10 / 127 := by have := pm hr hc1; linarith only [this]
  have dm1 : |m1 - r * c1| ≤ 7 / 10 / 127 / 2 ^ 53 + 1 / 2 ^ 200 := by linarith only [em1, am1, hη]
  have bm1 : |m1| ≤ 71 / 100 / 127 := by have := abs_le_of_sub dm1; linarith only [this, am1]
  have am125 : |m1 + m25| ≤ 72 / 100 / 127 := by have := abs_add_le m1 m25; linarith only [this, bm1, bm25]
  have heq : e2PolyR c1 c2 c3 c4 c5 r = r * c1 + r * r * P25 := by
    unfold e2PolyR; ring
  rw [heq]
  have h1 := abs_sub_le q (m1 + m25) (r * c1 + r * r * P25)
  have h2 : m1 + m25 - (r * c1 + r * r * P25) = (m1 - r * c1) + (m25 - r * r * P25) := by ring
  rw [h2] at h1
  have h3 := abs_add_le (m1 - r * c1) (m25 - r * r * P25)
  linarith only [h1, h3, eq, am125, dm1, dm25, hη]

private theorem pwE2Term {r : ℝ} (hr : |r| ≤ 1 / 127) (c : ℚ) (i k : ℕ) (hk : 0 < k) {L : ℝ}
    (hL : L ∈ Set.Icc (Mathri.Real.ln2Lo : ℝ) Mathri.Real.ln2Hi) :
    |r ^ i * ((c : ℝ) - L ^ i / k)| ≤ (1 / 127) ^ i * (e2D c i k : ℝ) := by
  rw [abs_mul, abs_pow]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg r) hr i) (e2D_spec c i k hk hL) (abs_nonneg _)
    (by positivity)

private theorem pwE2PolyOK_spec {c1 c2 c3 c4 c5 : ℚ} (h : e2PolyOK c1 c2 c3 c4 c5 = true) :
    ∀ r ∈ Set.Icc (-1 / 127 : ℝ) (1 / 127),
      ∀ L ∈ Set.Icc (Mathri.Real.ln2Lo : ℝ) Mathri.Real.ln2Hi,
        |r * ((c1 : ℝ) - L) + r ^ 2 * ((c2 : ℝ) - L ^ 2 / 2) + r ^ 3 * ((c3 : ℝ) - L ^ 3 / 6) +
          r ^ 4 * ((c4 : ℝ) - L ^ 4 / 24) + r ^ 5 * ((c5 : ℝ) - L ^ 5 / 120)| ≤ 1 / 2 ^ 59 := by
  intro r hr L hL
  have hra : |r| ≤ 1 / 127 := abs_le.2 ⟨by linarith [hr.1], hr.2⟩
  unfold e2PolyOK at h
  have h' := (Rat.cast_le (K := ℝ)).2 (of_decide_eq_true h)
  push_cast at h'
  have t1 := pwE2Term hra c1 1 1 (by norm_num) hL
  have t2 := pwE2Term hra c2 2 2 (by norm_num) hL
  have t3 := pwE2Term hra c3 3 6 (by norm_num) hL
  have t4 := pwE2Term hra c4 4 24 (by norm_num) hL
  have t5 := pwE2Term hra c5 5 120 (by norm_num) hL
  simp only [pow_one, Nat.cast_one, div_one] at t1
  have a1 := abs_add_le (r * ((c1 : ℝ) - L) + r ^ 2 * ((c2 : ℝ) - L ^ 2 / 2) +
    r ^ 3 * ((c3 : ℝ) - L ^ 3 / 6) + r ^ 4 * ((c4 : ℝ) - L ^ 4 / 24)) (r ^ 5 * ((c5 : ℝ) - L ^ 5 / 120))
  have a2 := abs_add4 (r * ((c1 : ℝ) - L)) (r ^ 2 * ((c2 : ℝ) - L ^ 2 / 2))
    (r ^ 3 * ((c3 : ℝ) - L ^ 3 / 6)) (r ^ 4 * ((c4 : ℝ) - L ^ 4 / 24))
  linarith only [h', t1, t2, t3, t4, t5, a1, a2]

set_option maxRecDepth 10000 in
/-- **The Estrin exponential core**: within `3·2^-53·2^(k/64 + r)` of `2^(k/64 + r)`. -/
private theorem pwE2Core_spec {W : E2Words} {c1 c2 c3 c4 c5 : ℚ} (hI : E2Inst W c1 c2 c3 c4 c5)
    {w : ℕ} (hw : w < 2 ^ 64) {k : ℤ} (hk1 : -10240 ≤ k) (hk2 : k ≤ 8320)
    (hbits : (w : ℤ) % 4503599627370496 = 2251799813685248 + k)
    {r : Binary64} (hrf : Fin64 r) (hra : |val r| ≤ 1 / 127) :
    Fin64 (pwE2Core W (BitVec.ofNat 64 w) r) ∧
      |val (pwE2Core W (BitVec.ofNat 64 w) r) - (2 : ℝ) ^ ((k : ℝ) / 64 + val r)| ≤
        3 / 2 ^ 53 * (2 : ℝ) ^ ((k : ℝ) / 64 + val r) := by
  obtain ⟨e, hke, he1, he2, hsc, hj⟩ := e2_bits w hw k hk1 hk2 hbits
  set j := w % 64 with hjd
  have hj64 : j < 64 := Nat.mod_lt _ (by norm_num)
  obtain ⟨hTl, hT⟩ := e2Tab_spec hI.tab
  obtain ⟨htf, ht1, ht2, htv⟩ := hT j hj64
  set t : Binary64 := ExecFloat.Binary.ofNatBits (W.T.getD j 0).toNat with htd
  set v := val t with hvd
  have hTab : e2TabF W (BitVec.ofNat 64 w) = t := by unfold e2TabF; rw [hTl, hj]
  obtain ⟨hscf, hscv⟩ := e2Scale_spec e he1 he2
  have hScale : e2ScaleF (BitVec.ofNat 64 w) =
      (ExecFloat.Binary.ofNatBits ((e + 1023).toNat * 2 ^ 52) : Binary64) := by
    unfold e2ScaleF; rw [hsc]
  have h2e : (0 : ℝ) < 2 ^ e := zpow_pos (by norm_num) e
  have h2e1 : (2 : ℝ) ^ e ≤ 2 ^ (130 : ℤ) := zpow_le_zpow_right₀ (by norm_num) he2
  have h2e0 : (2 : ℝ) ^ (-160 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) he1
  set sc : Binary64 := ExecFloat.Binary.ofNatBits ((e + 1023).toNat * 2 ^ 52) with hscd
  have htef : Fin64 (t * sc) := mul_fin htf hscf (by
    rw [hscv, abs_mul, abs_of_pos h2e, abs_of_pos (by linarith)]
    calc v * 2 ^ e ≤ 2 * 2 ^ (130 : ℤ) := mul_le_mul ht2.le h2e1 h2e.le (by norm_num)
      _ ≤ 2 ^ (1023 : ℤ) := by norm_num)
  have hgr : OnGrid (val t * val sc) := by
    rw [hscv]
    exact onGrid_mul_pow (onGrid_val htf) (by rw [abs_of_pos (by linarith)]; exact ht1) he1
  have htev : val (t * sc) = v * 2 ^ e := by rw [mul_exact htef hgr, hscv]
  set A := v * 2 ^ e with hAd
  have hA0 : 0 < A := by positivity
  have hA1 : A ≤ 2 ^ (131 : ℤ) := by
    rw [hAd]
    calc v * 2 ^ e ≤ 2 * 2 ^ (130 : ℤ) := mul_le_mul ht2.le h2e1 h2e.le (by norm_num)
      _ = 2 ^ (131 : ℤ) := by norm_num
  have hA2 : 2 ^ (-160 : ℤ) ≤ A := by
    rw [hAd]; calc (2 : ℝ) ^ (-160 : ℤ) = 1 * 2 ^ (-160 : ℤ) := by ring
      _ ≤ v * 2 ^ e := mul_le_mul ht1 h2e0 (by positivity) (by linarith)
  obtain ⟨hc1, hc2, hc3, hc4, hc5⟩ := hI.bnd
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨⟨⟨d1, d2⟩, d3⟩, d4⟩, d5⟩ := hdec
  obtain ⟨f1, v1⟩ := of_decodes d1
  obtain ⟨f2, v2⟩ := of_decodes d2
  obtain ⟨f3, v3⟩ := of_decodes d3
  obtain ⟨f4, v4⟩ := of_decodes d4
  obtain ⟨f5, v5⟩ := of_decodes d5
  have r1 : |(c1 : ℝ)| ≤ 7 / 10 := by have := (Rat.cast_le (K := ℝ)).2 hc1; push_cast at this; exact this
  have r2 : |(c2 : ℝ)| ≤ 1 / 4 := by have := (Rat.cast_le (K := ℝ)).2 hc2; push_cast at this; exact this
  have r3 : |(c3 : ℝ)| ≤ 1 / 16 := by have := (Rat.cast_le (K := ℝ)).2 hc3; push_cast at this; exact this
  have r4 : |(c4 : ℝ)| ≤ 1 / 64 := by have := (Rat.cast_le (K := ℝ)).2 hc4; push_cast at this; exact this
  have r5 : |(c5 : ℝ)| ≤ 1 / 512 := by have := (Rat.cast_le (K := ℝ)).2 hc5; push_cast at this; exact this
  have b1 : |val (f64w W.wC1)| ≤ 7 / 10 := by rw [v1]; exact r1
  have b2 : |val (f64w W.wC2)| ≤ 1 / 4 := by rw [v2]; exact r2
  have b3 : |val (f64w W.wC3)| ≤ 1 / 16 := by rw [v3]; exact r3
  have b4 : |val (f64w W.wC4)| ≤ 1 / 64 := by rw [v4]; exact r4
  have b5 : |val (f64w W.wC5)| ≤ 1 / 512 := by rw [v5]; exact r5
  obtain ⟨fr2, er2, ar2⟩ := rn_mul hrf hrf hra hra (by norm_num)
  obtain ⟨fm3, em3, am3⟩ := rn_mul hrf f3 hra b3 (by norm_num)
  obtain ⟨fq23, eq23, aq23⟩ := rn_add f2 fm3 b2 am3 (by norm_num)
  obtain ⟨fm5, em5, am5⟩ := rn_mul hrf f5 hra b5 (by norm_num)
  obtain ⟨fq45, eq45, aq45⟩ := rn_add f4 fm5 b4 am5 (by norm_num)
  obtain ⟨fm45, em45, am45⟩ := rn_mul fr2 fq45 ar2 aq45 (by norm_num)
  obtain ⟨fq25, eq25, aq25⟩ := rn_add fq23 fm45 aq23 am45 (by norm_num)
  obtain ⟨fm1, em1, am1⟩ := rn_mul hrf f1 hra b1 (by norm_num)
  obtain ⟨fm25, em25, am25⟩ := rn_mul fr2 fq25 ar2 aq25 (by norm_num)
  obtain ⟨fq, eq, -⟩ := rn_add fm1 fm25 am1 am25 (by norm_num)
  have hpoly := pwE2Poly_real hra b1 b2 b3 b4 b5 er2 em3 eq23 em5 eq45 em45 eq25 em1 em25 eq
  have happrox := e2Approx (pwE2PolyOK_spec hI.poly) hra
  rw [v1, v2, v3, v4, v5] at hpoly
  set q := pwE2Poly W r with hqd
  have hqf : Fin64 q := fq
  have hQ := two_rpow_sub_one_le hra
  have hq : |val q - ((2 : ℝ) ^ val r - 1)| ≤ 1 / 2 ^ 59 + (1 / 2 ^ 59 + 1 / 2 ^ 54) := by
    have e : val q - ((2 : ℝ) ^ val r - 1) =
        (val q - e2PolyR c1 c2 c3 c4 c5 (val r)) +
          (e2PolyR c1 c2 c3 c4 c5 (val r) - ((2 : ℝ) ^ val r - 1)) := by ring
    rw [e]; exact (abs_add_le _ _).trans (add_le_add hpoly happrox)
  have hqa : |val q| ≤ 1 / 89 := by have := abs_le_of_sub hq; norm_num at this hQ ⊢; linarith
  have hAq : |A * val q| ≤ 2 ^ (131 : ℤ) := by
    rw [abs_mul, abs_of_pos hA0]
    calc A * |val q| ≤ 2 ^ (131 : ℤ) * 1 := mul_le_mul hA1 (hqa.trans (by norm_num))
          (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hAq' : |val (t * sc) * val q| ≤ 2 ^ (1023 : ℤ) := by
    rw [htev]; exact hAq.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have htqf : Fin64 (t * sc * q) := mul_fin htef hqf hAq'
  have etq : |val (t * sc * q) - A * val q| ≤ u * |A * val q| + η := by
    rw [mul_val htqf, htev]; exact roundAt_err _
  have htqa : |val (t * sc * q)| ≤ 2 ^ (133 : ℤ) := by
    have := abs_le_of_sub etq
    have h1 : u * |A * val q| ≤ 2 ^ (131 : ℤ) := by
      have hu1 : u ≤ 1 := by norm_num
      calc u * |A * val q| ≤ 1 * |A * val q| := mul_le_mul_of_nonneg_right hu1 (abs_nonneg _)
        _ ≤ 2 ^ (131 : ℤ) := by rw [one_mul]; exact hAq
    have h2 : η ≤ 1 := by norm_num
    have : (2 : ℝ) ^ (131 : ℤ) + 2 ^ (131 : ℤ) + 1 ≤ 2 ^ (133 : ℤ) := by norm_num
    linarith
  have hyf : Fin64 (t * sc + t * sc * q) := add_fin htef htqf (by
    rw [htev]; refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos hA0]
    have : (2 : ℝ) ^ (131 : ℤ) + 2 ^ (133 : ℤ) ≤ 2 ^ (1023 : ℤ) := by norm_num
    linarith)
  have ey : |val (t * sc + t * sc * q) - (A + val (t * sc * q))| ≤
      u * |A + val (t * sc * q)| + η := by
    rw [add_val hyf, htev]; exact roundAt_err _
  have hη : η ≤ A / 2 ^ 200 := by
    have : (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ (-160 : ℤ) / 2 ^ 200 := by norm_num
    have h2 : (2 : ℝ) ^ (-160 : ℤ) / 2 ^ 200 ≤ A / 2 ^ 200 := by gcongr
    exact this.trans h2
  have hfin := e2Final_real hA0 hη hQ hq (by norm_num) etq ey
  have hK : pwE2Core W (BitVec.ofNat 64 w) r = t * sc + t * sc * q := by
    unfold pwE2Core; dsimp only; rw [hTab, hScale]
  rw [hK]
  refine ⟨hyf, ?_⟩
  set G : ℝ := (2 : ℝ) ^ ((j : ℝ) / 64) * 2 ^ e
  have hAG : |A - G| ≤ A / 2 ^ 53 := by
    rw [hAd, show v * 2 ^ e - (2 : ℝ) ^ ((j : ℝ) / 64) * 2 ^ e =
      (v - (2 : ℝ) ^ ((j : ℝ) / 64)) * 2 ^ e by ring, abs_mul, abs_of_pos h2e]
    have := mul_le_mul_of_nonneg_right htv h2e.le
    linarith only [this]
  have hGeq : G * (1 + ((2 : ℝ) ^ val r - 1)) = (2 : ℝ) ^ ((k : ℝ) / 64 + val r) := by
    rw [show 1 + ((2 : ℝ) ^ val r - 1) = (2 : ℝ) ^ val r by ring]
    rw [show G = (2 : ℝ) ^ ((j : ℝ) / 64) * (2 : ℝ) ^ (e : ℝ) by rw [Mathri.Real.two_rpow_int]]
    rw [← Mathri.Real.two_rpow_add, ← Mathri.Real.two_rpow_add]
    have hke' : (k : ℝ) = 64 * (e : ℝ) + (j : ℝ) := by exact_mod_cast hke
    have heq : (j : ℝ) / 64 + (e : ℝ) + val r = (k : ℝ) / 64 + val r := by linarith only [hke']
    rw [heq]
  rw [← hGeq]
  -- Same final step as `e2Total_real`
  rw [u_eq] at hfin
  obtain ⟨hQ1, hQ2⟩ := abs_le.1 hQ
  have hG : A * (1 - 1 / 2 ^ 53) ≤ G := by have := (abs_le.1 hAG).2; linarith only [this]
  have hG0 : 0 ≤ G := le_trans (by positivity) hG
  have h1 : |(A - G) * (1 + ((2 : ℝ) ^ val r - 1))| ≤ A / 2 ^ 53 * (1 + 1 / 90) := by
    rw [abs_mul, abs_of_pos (by linarith only [hQ1] : (0 : ℝ) < 1 + ((2 : ℝ) ^ val r - 1))]
    exact mul_le_mul hAG (by linarith only [hQ2]) (by linarith only [hQ1]) (by positivity)
  have h2 : G * (89 / 90) ≤ G * (1 + ((2 : ℝ) ^ val r - 1)) :=
    mul_le_mul_of_nonneg_left (by linarith only [hQ1]) hG0
  have he : val (t * sc + t * sc * q) - G * (1 + ((2 : ℝ) ^ val r - 1)) =
      (val (t * sc + t * sc * q) - A * (1 + ((2 : ℝ) ^ val r - 1))) +
        (A - G) * (1 + ((2 : ℝ) ^ val r - 1)) := by ring
  rw [he]
  have := abs_add_le (val (t * sc + t * sc * q) - A * (1 + ((2 : ℝ) ^ val r - 1)))
    ((A - G) * (1 + ((2 : ℝ) ^ val r - 1)))
  linarith only [this, hfin, h1, h2, hG, hA0]

/-- **The exponential** of `powf`: `E` within `3·2^-53·2^t` of `2^t` for `-151 ≤ t < 128`. -/
theorem pwE_spec {E : E2Words} {c1 c2 c3 c4 c5 : ℚ} (hI : E2Inst E c1 c2 c3 c4 c5)
    {t : Binary64} (htf : Fin64 t) (hlo : -151 ≤ val t) (hhi : val t < 128) :
    Fin64 (pwE E t) ∧ |val (pwE E t) - (2 : ℝ) ^ val t| ≤ 3 / 2 ^ 53 * (2 : ℝ) ^ val t := by
  obtain ⟨k, hk1, hk2, hrf, hrv, hkX, hbits⟩ := pw_red htf hlo hhi
  have hT : val t = (k : ℝ) / 64 + val (t - (t + f64w wSH - f64w wSH)) := by rw [hrv]; ring
  have h := pwE2Core_spec hI (toNatBits_lt64 _) (by omega) (hk2.trans (by norm_num)) hbits hrf
    (by rw [hrv]; exact hkX.trans (by norm_num))
  rw [← hT] at h
  exact h

end Mathri.Pow
