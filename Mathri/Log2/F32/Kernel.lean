/-
The binary64 kernel of the binary32 `log2` against `log2 x`: for a finite binary32 `x > 0`,
`l2KerF W x` is finite and within `7·u·|log2 x| + 8η` of `log2 x` when `|x - 1| < 1/32`, and within
`1.75·u·|log2 x| + 8η` otherwise (`l2Ker_spec`), under the obligations of an instance (`L2Inst`).

The steps are exact up to the polynomial: `k` (from the word), `k + Lh`, `z·R` (`z` has 24
significant bits, `R` at most 29) and `w = z·R - 1`. Then `log2 x = k + λ + log2 (1 + w)` with
`λ = -log2 R`, and `Err` bounds the rest.
-/
import Mathri.Log2.F32.Table

namespace Mathri.Log2

open Mathri.F64 Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The obligations of an instance, with the values `c1 … c7` of the coefficient words. -/
structure L2Inst (W : L2Words) (c1 c2 c3 c4 c5 c6 c7 : ℚ) : Prop where
  dec : (decodes W.wC1 c1 && decodes W.wC2 c2 && decodes W.wC3 c3 && decodes W.wC4 c4 &&
    decodes W.wC5 c5 && decodes W.wC6 c6 && decodes W.wC7 c7) = true
  bnd : |c1| ≤ 1443 / 1000 ∧ |c2| ≤ 73 / 100 ∧ |c3| ≤ 49 / 100 ∧ |c4| ≤ 37 / 100 ∧
    |c5| ≤ 29 / 100 ∧ |c6| ≤ 1 / 4 ∧ |c7| ≤ 21 / 100
  tab : l2TabOK W.R W.Lh W.Ll = true
  poly : l2PolyOK c1 c2 c3 c4 c5 c6 c7 = true

/-! ## The polynomial -/

theorem cast_abs_le {q c : ℚ} (h : |q| ≤ c) : |(q : ℝ)| ≤ c := by
  have := (Rat.cast_le (K := ℝ)).2 h; push_cast at this; exact this

set_option maxHeartbeats 1000000 in
/-- **The polynomial** is within `3.5·u·|w| + η` of `log2 (1 + w)`. -/
theorem l2Poly_spec {W : L2Words} {c1 c2 c3 c4 c5 c6 c7 : ℚ} (hI : L2Inst W c1 c2 c3 c4 c5 c6 c7)
    {w : Binary64} (hwf : Fin64 w) (hw : |val w| ≤ 1 / 256) :
    Fin64 (l2PolyF W w) ∧
      |val (l2PolyF W w) - Real.logb 2 (1 + val w)| ≤ 35 / 10 / 2 ^ 53 * |val w| + η := by
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩ := hI.bnd
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨⟨⟨⟨⟨d1, d2⟩, d3⟩, d4⟩, d5⟩, d6⟩, d7⟩ := hdec
  obtain ⟨f1, v1⟩ := of_decodes d1
  obtain ⟨f2, v2⟩ := of_decodes d2
  obtain ⟨f3, v3⟩ := of_decodes d3
  obtain ⟨f4, v4⟩ := of_decodes d4
  obtain ⟨f5, v5⟩ := of_decodes d5
  obtain ⟨f6, v6⟩ := of_decodes d6
  obtain ⟨f7, v7⟩ := of_decodes d7
  have r1 := cast_abs_le hc1
  have r2 := cast_abs_le hc2
  have r3 := cast_abs_le hc3
  have r4 := cast_abs_le hc4
  have r5 := cast_abs_le hc5
  have r6 := cast_abs_le hc6
  have r7 := cast_abs_le hc7
  push_cast at r1 r2 r3 r4 r5 r6 r7
  have b1 : |val (f64w W.wC1)| ≤ 1443 / 1000 := by rw [v1]; exact r1
  have b2 : |val (f64w W.wC2)| ≤ 73 / 100 := by rw [v2]; exact r2
  have b3 : |val (f64w W.wC3)| ≤ 49 / 100 := by rw [v3]; exact r3
  have b4 : |val (f64w W.wC4)| ≤ 37 / 100 := by rw [v4]; exact r4
  have b5 : |val (f64w W.wC5)| ≤ 29 / 100 := by rw [v5]; exact r5
  have b6 : |val (f64w W.wC6)| ≤ 1 / 4 := by rw [v6]; exact r6
  have b7 : |val (f64w W.wC7)| ≤ 21 / 100 := by rw [v7]; exact r7
  obtain ⟨g1, e1, a1⟩ := rn_mul hwf f7 hw b7 (by norm_num)
  obtain ⟨g2, e2, a2⟩ := rn_add f6 g1 b6 a1 (by norm_num)
  obtain ⟨g3, e3, a3⟩ := rn_mul hwf g2 hw a2 (by norm_num)
  obtain ⟨g4, e4, a4⟩ := rn_add f5 g3 b5 a3 (by norm_num)
  obtain ⟨g5, e5, a5⟩ := rn_mul hwf g4 hw a4 (by norm_num)
  obtain ⟨g6, e6, a6⟩ := rn_add f4 g5 b4 a5 (by norm_num)
  obtain ⟨g7, e7, a7⟩ := rn_mul hwf g6 hw a6 (by norm_num)
  obtain ⟨g8, e8, a8⟩ := rn_add f3 g7 b3 a7 (by norm_num)
  obtain ⟨g9, e9, a9⟩ := rn_mul hwf g8 hw a8 (by norm_num)
  obtain ⟨g10, e10, a10⟩ := rn_add f2 g9 b2 a9 (by norm_num)
  obtain ⟨g11, e11, a11⟩ := rn_mul hwf g10 hw a10 (by norm_num)
  obtain ⟨g12, e12, a12⟩ := rn_add f1 g11 b1 a11 (by norm_num)
  obtain ⟨g13, e13, -⟩ := rn_mul hwf g12 hw a12 (by norm_num)
  rw [v1, v2, v3, v4, v5, v6, v7] at *
  obtain ⟨hi1, hi2⟩ := l2Inner_real hw r1 r2 r3 r4 r5 r6 r7 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12
  have hq := l2Q_real hi1 hi2 e13
  have happ := l2Approx (l2PolyOK_spec hI.poly) hw
  refine ⟨g13, ?_⟩
  have hq' : |val (l2PolyF W w) - val w * l2InnerR c1 c2 c3 c4 c5 c6 c7 (val w)| ≤
      292 / 100 / 2 ^ 53 * |val w| + η := hq
  have e : val (l2PolyF W w) - Real.logb 2 (1 + val w) =
      (val (l2PolyF W w) - val w * l2InnerR c1 c2 c3 c4 c5 c6 c7 (val w)) +
        (val w * l2InnerR c1 c2 c3 c4 c5 c6 c7 (val w) - Real.logb 2 (1 + val w)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have hw0 := abs_nonneg (val w)
  linarith only [hq', happ, hw0]

/-! ## The exact steps -/

set_option maxRecDepth 8000 in
/-- A positive normal word below `2^62` is finite, of value `wordAbs`. -/
theorem f64_word {a : ℕ} (h1 : 2 ^ 52 ≤ a) (h2 : a < 2 ^ 62) :
    Fin64 (ExecFloat.Binary.ofNatBits a : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits a : Binary64) = wordAbs a := by
  have hw : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits a : Binary64) = a :=
    ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by change _ < 2 ^ 64; omega)
  have hf : Fin64 (ExecFloat.Binary.ofNatBits a : Binary64) := (fin_iff_word64 _).2 (by rw [hw]; omega)
  refine ⟨hf, ?_⟩
  rw [val_word hf (by rw [hw]; omega), hw]
  simp only [show a < 2 ^ 63 by omega, ↓reduceIte, one_mul]
  rw [Nat.mod_eq_of_lt (by omega)]

set_option maxRecDepth 8000 in
/-- A word below `2^53` converts exactly. -/
theorem cvt_small {a : BitVec 64} (h : a.toNat < 2 ^ 53) :
    Fin64 (cvt64F a) ∧ val (cvt64F a) = a.toNat := by
  obtain ⟨hf, hv⟩ := cvt64_spec a
  refine ⟨hf, ?_⟩
  rw [hv, BitVec.toInt_eq_toNat_of_lt (by omega)]
  have := onGrid_of_int (a.toNat : ℤ) 0 (by rw [abs_lt]; constructor <;> omega) (by norm_num)
  rw [zpow_zero, mul_one] at this
  push_cast
  exact roundAt_of_onGrid (by exact_mod_cast this)

/-- `z = x·2^-k` in `[0.7, 1.41]` has 24 significant bits: `z·2^24` is an integer. -/
theorem z_int {X z : ℝ} (hX : F32.OnGrid X) {k : ℤ} (hzk : z * 2 ^ k = X) (hz : 7 / 10 ≤ z) :
    ∃ N : ℤ, z = N / 2 ^ 24 := by
  obtain ⟨m, e, hm, hm1, -⟩ := hX
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  have hz' : z = m * 2 ^ (e - k) := by
    rw [zpow_sub₀ (by norm_num), ← mul_div_assoc, ← hm, ← hzk]; field_simp
  have he : -24 ≤ e - k := by
    by_contra hc
    push Not at hc
    have h1 : (2 : ℝ) ^ (e - k) ≤ 2 ^ (-25 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : |(m : ℝ)| < 2 ^ 24 := by rw [← Int.cast_abs]; exact_mod_cast hm1
    have h3 : z ≤ |(m : ℝ)| * 2 ^ (e - k) := by
      rw [hz']; exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    have h4 : |(m : ℝ)| * 2 ^ (e - k) ≤ 2 ^ 24 * 2 ^ (-25 : ℤ) :=
      mul_le_mul h2.le h1 (by positivity) (by positivity)
    have : (2 : ℝ) ^ 24 * 2 ^ (-25 : ℤ) = 1 / 2 := by norm_num
    rw [this] at h4
    linarith
  refine ⟨m * 2 ^ (e - k + 24).toNat, ?_⟩
  rw [hz']
  push_cast
  rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_add₀ (by norm_num)]
  field_simp

/-! ## The kernel -/

/-- `log2 x = k + λ + log2 (1 + w)` for `x = 2^k·z` and `1 + w = z·r`. -/
theorem l2_decomp {X z r w : ℝ} {k : ℤ} (hz : 0 < z) (hr : 0 < r) (hX : z * 2 ^ k = X)
    (hw : w = z * r - 1) :
    Real.logb 2 X = k + -Real.log r / Real.log 2 + Real.logb 2 (1 + w) := by
  rw [← hX, mul_comm, Mathri.Real.logb2_mul_zpow hz, show 1 + w = z * r by rw [hw]; ring,
    Real.logb_mul hz.ne' hr.ne', Mathri.Real.logb2_eq r]
  ring

/-- Near `1`, `x = 2^k·z` with `z ∈ [0.7, 1.41]` has `k = 0`. -/
theorem l2_k0 {X z : ℝ} {k : ℤ} (hX : z * 2 ^ k = X) (h1 : 7 / 10 ≤ z) (h2 : z ≤ 141 / 100)
    (hn : |X - 1| < 1 / 32) : k = 0 := by
  obtain ⟨n1, n2⟩ := abs_lt.1 hn
  by_contra hk
  rcases lt_or_gt_of_ne hk with hk | hk
  · have : (2 : ℝ) ^ k ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have : z * 2 ^ k ≤ z * 2 ^ (-1 : ℤ) := mul_le_mul_of_nonneg_left this (by linarith)
    norm_num at this; linarith
  · have : (2 : ℝ) ^ (1 : ℤ) ≤ 2 ^ k := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have : z * 2 ^ (1 : ℤ) ≤ z * 2 ^ k := mul_le_mul_of_nonneg_left this (by linarith)
    norm_num at this; linarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
/-- `k + Lh`, exact. -/
theorem l2_s0 {A LH : Binary64} {k : ℤ} {lh : ℚ} {nl : ℤ} (hkf : Fin64 A) (hkv : val A = k)
    (hk1 : -150 ≤ k) (hk2 : k ≤ 128) (fLh : Fin64 LH) (vLh : val LH = lh)
    (hlh : |(lh : ℝ)| ≤ 52 / 100) (hnl : (lh : ℝ) = nl / 2 ^ 44) :
    Fin64 (A + LH) ∧ val (A + LH) = k + lh := by
  have hlh' := hlh
  have hs0f : Fin64 (A + LH) := add_fin hkf fLh (by
    rw [hkv, vLh]
    have : |(k : ℝ)| ≤ 150 := by rw [abs_le]; constructor <;> exact_mod_cast (by omega)
    exact (abs_add_le _ _).trans (by linarith [show (150 : ℝ) + 52 / 100 ≤ 2 ^ (1023 : ℤ) by norm_num]))
  have hs0v : val (A + LH) = k + lh := by
    rw [add_exact hs0f ?_, hkv, vLh]
    rw [hkv, vLh]
    have e : (k : ℝ) + lh = ((k * 2 ^ 44 + nl : ℤ) : ℝ) * 2 ^ (-44 : ℤ) := by
      rw [hnl]; simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
      rw [zpow_neg]; norm_num; field_simp
    rw [e]
    refine onGrid_of_int _ _ ?_ (by norm_num)
    have hk' : |(k : ℝ)| ≤ 150 := by rw [abs_le]; constructor <;> exact_mod_cast (by omega)
    have hn' : |(nl : ℝ)| ≤ 52 / 100 * 2 ^ 44 := by
      have : (nl : ℝ) = lh * 2 ^ 44 := by rw [hnl]; field_simp
      rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 44)]
      exact mul_le_mul_of_nonneg_right hlh' (by norm_num)
    have : |((k * 2 ^ 44 + nl : ℤ) : ℝ)| < 2 ^ 53 := by
      have e2 : ((k * 2 ^ 44 + nl : ℤ) : ℝ) = (k : ℝ) * 2 ^ 44 + nl := by
        simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
      rw [e2]
      have h1 : |(k : ℝ) * 2 ^ 44| ≤ 150 * 2 ^ 44 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 44)]
        exact mul_le_mul_of_nonneg_right hk' (by norm_num)
      have h2 := abs_add_le ((k : ℝ) * 2 ^ 44) (nl : ℝ)
      have h3 : (150 : ℝ) * 2 ^ 44 + 52 / 100 * 2 ^ 44 < 2 ^ 53 := by norm_num
      linarith
    exact_mod_cast this
  exact ⟨hs0f, hs0v⟩

/-- `w = z·R - 1`, exact. -/
theorem l2_w {Z RR : Binary64} {X z : ℝ} {k : ℤ} {r : ℚ} {nr : ℤ} (hx : F32.OnGrid X)
    (fZ : Fin64 Z) (vZ : val Z = z) (hzx : z * 2 ^ k = X) (hz7 : 7 / 10 ≤ z)
    (fR : Fin64 RR) (vR : val RR = r) (hr0 : (0 : ℝ) < r) (hnr : (r : ℝ) = nr / 2 ^ 28)
    (hwb' : |z * r - 1| ≤ 1 / 256) :
    Fin64 (Z * RR - f64w wOne) ∧ val (Z * RR - f64w wOne) = z * r - 1 := by
  obtain ⟨N, hN⟩ := z_int hx hzx hz7
  have hr0' : (0 : ℝ) < r := hr0
  have hzr0 : 0 < z * r := mul_pos (by linarith) hr0'
  have hzr : z * r ≤ 257 / 256 := by linarith [(abs_le.1 hwb').2]
  have hNn : ((N * nr : ℤ) : ℝ) = z * r * 2 ^ 52 := by
    rw [hN, hnr]; push_cast; field_simp
  have h52 : (2 : ℝ) ^ (-52 : ℤ) * 2 ^ 52 = 1 := by norm_num
  have hZRf : Fin64 (Z * RR) := mul_fin fZ fR (by
    rw [vZ, vR, abs_of_pos hzr0]; exact hzr.trans (by norm_num))
  have hZRv : val (Z * RR) = z * r := by
    rw [mul_exact hZRf ?_, vZ, vR]
    rw [vZ, vR]
    have e : z * (r : ℝ) = ((N * nr : ℤ) : ℝ) * 2 ^ (-52 : ℤ) := by
      rw [hNn, mul_assoc, mul_comm ((2 : ℝ) ^ 52), h52, mul_one]
    rw [e]
    refine onGrid_of_int _ _ ?_ (by norm_num)
    have : |((N * nr : ℤ) : ℝ)| < 2 ^ 53 := by
      rw [hNn, abs_of_pos (by positivity)]
      have := mul_le_mul_of_nonneg_right hzr (by norm_num : (0 : ℝ) ≤ 2 ^ 52)
      linarith [show (257 : ℝ) / 256 * 2 ^ 52 < 2 ^ 53 by norm_num]
    exact_mod_cast this
  obtain ⟨fOne, vOne⟩ := of_decodes (w := wOne) (q := 1) (by decide +kernel)
  have hWf : Fin64 (Z * RR - f64w wOne) := sub_fin hZRf fOne (by
    rw [hZRv, vOne]; push_cast; exact hwb'.trans (by norm_num))
  have hWv : val (Z * RR - f64w wOne) = z * r - 1 := by
    rw [sub_exact hWf ?_, hZRv, vOne]
    · push_cast; ring
    rw [hZRv, vOne]; push_cast
    have e : z * (r : ℝ) - 1 = ((N * nr - 2 ^ 52 : ℤ) : ℝ) * 2 ^ (-52 : ℤ) := by
      have : ((N * nr - 2 ^ 52 : ℤ) : ℝ) = ((N * nr : ℤ) : ℝ) - 2 ^ 52 := by push_cast; ring
      rw [this, hNn, sub_mul, mul_assoc, mul_comm ((2 : ℝ) ^ 52), h52, mul_one]
    rw [e]
    refine onGrid_of_int _ _ ?_ (by norm_num)
    have : |((N * nr - 2 ^ 52 : ℤ) : ℝ)| < 2 ^ 53 := by
      have : ((N * nr - 2 ^ 52 : ℤ) : ℝ) = (z * r - 1) * 2 ^ 52 := by
        have h' : ((N * nr - 2 ^ 52 : ℤ) : ℝ) = ((N * nr : ℤ) : ℝ) - 2 ^ 52 := by push_cast; ring
        rw [h', hNn]; ring
      rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 52)]
      have : |z * r - 1| * 2 ^ 52 ≤ 1 / 256 * 2 ^ 52 :=
        mul_le_mul_of_nonneg_right hwb' (by norm_num)
      linarith [show (1 : ℝ) / 256 * 2 ^ 52 < 2 ^ 53 by norm_num]
    exact_mod_cast this
  exact ⟨hWf, hWv⟩

/-- **The kernel** against `log2 x`. -/
theorem l2Ker_spec {W : L2Words} {c1 c2 c3 c4 c5 c6 c7 : ℚ} (hI : L2Inst W c1 c2 c3 c4 c5 c6 c7)
    {x : Binary32} (hx : F32.Fin32 x) (hpos : 0 < F32.val x) :
    Fin64 (l2KerF W x) ∧
      |val (l2KerF W x) - Real.logb 2 (F32.val x)| ≤
        (if |F32.val x - 1| < 1 / 32 then 7 else 7 / 4) * u * |Real.logb 2 (F32.val x)| + 8 * η := by
  set X := F32.val x with hXd
  obtain ⟨k, j, zw, hk1, hk2, hj, hz1, hz2, hkk, hjj, hzw, hzx⟩ := l2_red hx hpos
  rw [← hXd] at hzx
  obtain ⟨hRl, hLhl, hLll, hT⟩ := l2Tab_spec hI.tab
  obtain ⟨r, lh, ll, fR, vR, fLh, vLh, fLl, vLl, hE⟩ := hT j hj
  obtain ⟨zl7, zh141, hr0, hr1, ⟨nr, hnr⟩, ⟨nl, hnl⟩, hlh, hll, hwb, hlam, hone, hother⟩ :=
    l2Entry_spec hE
  set ix := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (extF x)) with hixd
  set kk := (ix + wAdd) >>> 52 with hkkd
  -- the model's pieces
  have hTab : ∀ T : List (BitVec 64), T.length = 128 →
      l2Tab T ((ix + wAdd) >>> 45) = ExecFloat.Binary.ofNatBits (T.getD j 0).toNat := by
    intro T hTl; unfold l2Tab; rw [hTl, hjj]
  set RR : Binary64 := ExecFloat.Binary.ofNatBits (W.R.getD j 0).toNat with hRRd
  set LH : Binary64 := ExecFloat.Binary.ofNatBits (W.Lh.getD j 0).toNat with hLHd
  set LL : Binary64 := ExecFloat.Binary.ofNatBits (W.Ll.getD j 0).toNat with hLLd
  set Z : Binary64 := ExecFloat.Binary.ofNatBits zw with hZd
  have hK : l2KerF W x = (cvt64F kk - f64w w1024 + LH) + (l2PolyF W (Z * RR - f64w wOne) + LL) := by
    unfold l2KerF; dsimp only; rw [hTab _ hRl, hTab _ hLhl, hTab _ hLll, hzw]
  -- `z`
  have hzwlo : 2 ^ 52 ≤ zw := by unfold wOff at hz1; omega
  have hzwhi : zw < 2 ^ 62 := by unfold wOff at hz2; omega
  obtain ⟨fZ, vZ⟩ := f64_word hzwlo hzwhi
  set z := wordAbs zw with hzd
  have hzlo : (zLo j : ℝ) ≤ z := by
    unfold zLo; rw [← wordAbs_eq]
    rcases Nat.lt_or_ge (wOff + j * 2 ^ 45) zw with h | h
    · exact (wordAbs_lt (by unfold wOff; omega) h).le
    · rw [hzd, show zw = wOff + j * 2 ^ 45 by omega]
  have hzhi : z ≤ (zHi j : ℝ) := by
    unfold zHi; rw [← wordAbs_eq]; exact (wordAbs_lt hzwlo hz2).le
  have hz7 : (7 : ℝ) / 10 ≤ z := zl7.trans hzlo
  have hz14 : z ≤ 141 / 100 := hzhi.trans zh141
  -- `k`
  have hkn : kk.toNat < 2 ^ 53 := by omega
  obtain ⟨fkd, vkd⟩ := cvt_small hkn
  have vkd' : val (cvt64F kk) = (k : ℝ) + 1024 := by rw [vkd]; exact_mod_cast hkk
  obtain ⟨f1024, v1024⟩ := of_decodes (w := w1024) (q := 1024) (by decide +kernel)
  have hkf : Fin64 (cvt64F kk - f64w w1024) := sub_fin fkd f1024 (by
    rw [vkd', v1024]; push_cast
    rw [show (k : ℝ) + 1024 - 1024 = k by ring]
    have : |(k : ℝ)| ≤ 150 := by rw [abs_le]; constructor <;> exact_mod_cast (by omega)
    exact this.trans (by norm_num))
  have hkv : val (cvt64F kk - f64w w1024) = k := by
    rw [sub_exact hkf (by
      rw [vkd', v1024]; push_cast
      rw [show (k : ℝ) + 1024 - 1024 = k by ring]
      exact onGrid_int k (by rw [abs_lt]; constructor <;> omega)), vkd', v1024]
    push_cast; ring
  obtain ⟨hs0f, hs0v⟩ := l2_s0 hkf hkv (by omega) (by omega) fLh vLh hlh hnl
  have hr0' : (0 : ℝ) < r := hr0
  have hwb' : |z * r - 1| ≤ 1 / 256 := hwb z hzlo hzhi
  obtain ⟨hWf, hWv⟩ := l2_w (F32.onGrid_val hx) fZ vZ hzx hz7 fR vR hr0' hnr hwb'
  have hw256 : |val (Z * RR - f64w wOne)| ≤ 1 / 256 := by rw [hWv]; exact hwb'
  -- the polynomial, `t = p + Ll` and `y = s0 + t`
  obtain ⟨fP, hP⟩ := l2Poly_spec hI hWf hw256
  have hℓ1 := Mathri.Real.abs_logb2_one_add_le hw256
  have hPa : |val (l2PolyF W (Z * RR - f64w wOne))| ≤ 1 := by
    have := abs_le_of_sub hP
    have hη : η ≤ 1 / 2 ^ 200 := η_le
    have hw0 := abs_nonneg (val (Z * RR - f64w wOne))
    linarith
  have hll' : |val LL| ≤ 1 / 2 ^ 44 := by rw [vLl]; exact hll
  obtain ⟨ft, et, at'⟩ := rn_add fP fLl hPa hll' (by norm_num)
  have hs0a : |val (cvt64F kk - f64w w1024 + LH)| ≤ 151 := by
    rw [hs0v]
    have : |(k : ℝ)| ≤ 150 := by rw [abs_le]; constructor <;> exact_mod_cast (by omega)
    exact (abs_add_le _ _).trans (by linarith)
  obtain ⟨fy, ey, -⟩ := rn_add hs0f ft hs0a at' (by norm_num)
  rw [hK]
  refine ⟨fy, ?_⟩
  rw [vLl] at et
  have hℓ := l2_decomp (by linarith : 0 < z) hr0' hzx hWv
  by_cases hn : |X - 1| < 1 / 32
  · simp only [hn, ↓reduceIte]
    have hk0 := l2_k0 hzx hz7 hz14 hn
    have hXz : X = z := by rw [← hzx, hk0, zpow_zero, mul_one]
    rw [hXz] at hℓ ⊢
    have hℓn := Mathri.Real.logb2_near hpos (by linarith [(abs_lt.1 hn).2])
    rw [hXz] at hℓn
    have hzl0 := abs_nonneg (z - 1)
    by_cases hjo : j = iOne
    · obtain ⟨rfl, rfl, rfl⟩ := hone hjo
      push_cast at hWv hℓ et hs0v ⊢
      refine l2Near_real hℓ hs0v ?_ hℓ1 hP (by simp; positivity) (by simp; positivity) et ey
      have e1 : val (Z * RR - f64w wOne) = z - 1 := by rw [hWv]; ring
      rw [e1]; linarith
    · obtain ⟨h1, h2⟩ := hother hjo z hzlo hzhi
      have hℓ0 : 139 / 100 * (1 / 512) ≤ |Real.logb 2 z| := by
        have := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 139 / 100); linarith
      refine l2Near_real hℓ hs0v ?_ hℓ1 hP ?_ ?_ et ey
      · rw [hWv]; linarith
      · rw [le_div_iff₀ (by norm_num)]
        have := mul_le_mul_of_nonneg_right hll (by norm_num : (0 : ℝ) ≤ 2 ^ 30)
        linarith [show (1 : ℝ) / 2 ^ 44 * 2 ^ 30 ≤ 139 / 100 * (1 / 512) by norm_num]
      · rw [le_div_iff₀ (by norm_num)]
        have := mul_le_mul_of_nonneg_right hlam (by norm_num : (0 : ℝ) ≤ 2 ^ 60)
        linarith [show (1 : ℝ) / 2 ^ 90 * 2 ^ 60 ≤ 139 / 100 * (1 / 512) by norm_num]
  · simp only [hn, ↓reduceIte]
    have hfar := Mathri.Real.logb2_far hpos (not_lt.1 hn)
    exact l2Far_real hℓ hs0v hfar hw256 hℓ1 hP hll hlam et ey

end Mathri.Log2
