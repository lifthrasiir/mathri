/-
The binary32 reduction of the `pN` `sinpi`, `cospi` and `tanpi`, for `0 ≤ a < 2^23`, all in binary32
and exact:

    t  = a + 2^23           -- 2^23 + T with T = round(a), an integer
    a1 = a - (t - 2^23)     -- a - T, |a1| ≤ 1/2
    w  = (a1 + a1) + 1.5·2^23  -- 1.5·2^23 + k with k = round(2·a1) ∈ {-1, 0, 1}
    r  = a1 - (w - 1.5·2^23)·0.5  -- a - T - k/2, |r| ≤ 1/4
    q  = (bits(t) << 1) + bits(w) -- 2T + k mod 4 in its two low bits

so `πa = (2T + k)·π/2 + πr`. Also: words of finite zeros, and values of words.
-/
import Mathri.Pi.F32.Spec

namespace Mathri.Pi

open Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `2^23`. -/
def c23 : Binary32 := ExecFloat.Binary.ofNatBits 0x4b000000
/-- `1.5·2^23`. -/
def c15 : Binary32 := ExecFloat.Binary.ofNatBits 0x4b400000
/-- `1/2`. -/
def half : Binary32 := ExecFloat.Binary.ofNatBits 0x3f000000

/-- `t = a + 2^23`. -/
def pqT (a : Binary32) : Binary32 := a + c23
/-- `a1 = a - (t - 2^23)`. -/
def pqA (a : Binary32) : Binary32 := a - (pqT a - c23)
/-- `w = (a1 + a1) + 1.5·2^23`. -/
def pqW (a : Binary32) : Binary32 := (pqA a + pqA a) + c15
/-- `r = a1 - (w - 1.5·2^23)·0.5`. -/
def pqR (a : Binary32) : Binary32 := pqA a - (pqW a - c15) * half
/-- The quadrant `2T + k` in the two low bits. -/
def pqQ (a : Binary32) : BitVec 32 :=
  (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (pqT a)) <<< 1) +
    BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (pqW a))

theorem c23_dec : Fin32 c23 ∧ val c23 = ((2 ^ 23 : ℚ) : ℝ) := of_dec32 (by decide +kernel)
theorem c15_dec : Fin32 c15 ∧ val c15 = ((12582912 : ℚ) : ℝ) := of_dec32 (by decide +kernel)
theorem half_dec : Fin32 half ∧ val half = ((1 / 2 : ℚ) : ℝ) := of_dec32 (by decide +kernel)

/-! ## Rounding to an integer -/

/-- Rounding `z ∈ [2^23, 2^24]` gives a nearest integer. -/
theorem round_int {z : ℝ} (hzlo : 2 ^ 23 ≤ z) (hzhi : z ≤ 2 ^ 24) :
    ∃ n : ℤ, Model.roundAt fmt z = n ∧ |(n : ℝ) - z| ≤ 1 / 2 ∧ 2 ^ 23 ≤ n ∧ n ≤ 2 ^ 24 := by
  obtain ⟨n0, hn0a, hn0b⟩ : ∃ n0 : ℤ, (n0 : ℝ) ≤ z + 1 / 2 ∧ z + 1 / 2 < n0 + 1 :=
    ⟨⌊z + 1 / 2⌋, Int.floor_le _, Int.lt_floor_add_one _⟩
  have hn0lo : (2 ^ 23 : ℝ) ≤ n0 := by
    have : (2 ^ 23 - 1 : ℝ) < n0 := by linarith
    have h : (2 ^ 23 - 1 : ℤ) < n0 := by exact_mod_cast this
    exact_mod_cast (by omega : (2 ^ 23 : ℤ) ≤ n0)
  have hn0hi : (n0 : ℝ) ≤ 2 ^ 24 := by
    have : (n0 : ℝ) < 2 ^ 24 + 1 := by linarith
    have h : n0 < (2 ^ 24 + 1 : ℤ) := by exact_mod_cast this
    exact_mod_cast (by omega : n0 ≤ (2 ^ 24 : ℤ))
  have hn0g : OnGrid (n0 : ℝ) := by
    have h3 : |n0| ≤ 2 ^ 24 := by
      rw [abs_le]; constructor
      · have : (0 : ℤ) ≤ n0 := by exact_mod_cast (by linarith : (0 : ℝ) ≤ n0)
        omega
      · exact_mod_cast hn0hi
    simpa using onGrid_of_int_le n0 0 h3 (by norm_num)
  have hnear : |Model.roundAt fmt z - z| ≤ 1 / 2 :=
    (round_nearest hn0g z).trans (by rw [abs_le]; constructor <;> linarith)
  have hlo : (2 : ℝ) ^ 23 ≤ Model.roundAt fmt z := by
    have h := Model.roundAt_mono fmt hzlo
    rw [show ((2 : ℝ) ^ 23) = ((1 : ℤ) : ℝ) * 2 ^ (23 : ℤ) by norm_num,
      roundAt_int_mul 1 23 (by norm_num) (by norm_num)] at h
    simpa using h
  have hhi : Model.roundAt fmt z ≤ 2 ^ 24 := by
    have h := Model.roundAt_mono fmt hzhi
    rw [show ((2 : ℝ) ^ 24) = ((1 : ℤ) : ℝ) * 2 ^ (24 : ℤ) by norm_num,
      roundAt_int_mul 1 24 (by norm_num) (by norm_num)] at h
    simpa using h
  have hge : (2 : ℝ) ^ (23 : ℤ) ≤ |Model.roundAt fmt z| := by
    rw [abs_of_pos (by linarith)]; exact_mod_cast hlo
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_roundAt z) 23 hge
  norm_num at hn
  rw [hn] at hlo hhi
  refine ⟨n, hn, by rw [← hn]; exact hnear, by exact_mod_cast hlo, by exact_mod_cast hhi⟩

/-! ## Words -/

theorem bits_eq_of_val {x y : Binary32} (hv : val x = val y) (h0 : val y ≠ 0) :
    ExecFloat.Binary.toNatBits x = ExecFloat.Binary.toNatBits y := by
  have := Model.eq_of_toReal_eq_of_nonzero (x := ExecFloat.Binary.toModel x)
    (y := ExecFloat.Binary.toModel y) hv (fun h => h0 (by rw [← hv]; exact h))
  show (ExecFloat.Binary.toModel x).bits.toNat = (ExecFloat.Binary.toModel y).bits.toNat
  rw [this]

/-- The two low bits of `t`'s word, with `val t ∈ [2^23, 2^24]` an integer. -/
theorem bits_mod_four {t : Binary32} (ht : Fin32 t) {n : ℤ} (hv : val t = n) (hlo : 2 ^ 23 ≤ n)
    (hhi : n ≤ 2 ^ 24) : (ExecFloat.Binary.toNatBits t : ℤ) % 4 = n % 4 ∨ n = 2 ^ 24 ∧
      (ExecFloat.Binary.toNatBits t : ℤ) % 4 = 0 := by
  rcases lt_or_eq_of_le hhi with h | h
  · exact .inl (toNatBits_mod_four t ht n hv (by simpa using hlo) (by simpa using h))
  · refine .inr ⟨h, ?_⟩
    have hd := h24_decodes
    rw [bits_eq_of_val (y := ExecFloat.Binary.ofNatBits 0x4b800000)
      (by rw [hv, hd.2, h]; push_cast; norm_num) (by rw [hd.2]; norm_num)]
    decide +kernel

/-! ## The reduction -/

/-- A grid value `A ≥ 1/4` is an integer multiple of `2^-25`. -/
theorem grid25 {A : ℝ} (hg : OnGrid A) (h : 1 / 4 ≤ A) : ∃ m : ℤ, A = m * 2 ^ (-25 : ℤ) := by
  obtain ⟨m, hm⟩ := exists_int_of_le hg (-2) (by rw [abs_of_pos (by linarith)]; norm_num; linarith)
  exact ⟨m, by rw [hm]; norm_num⟩

/-- An integer multiple `z·2^-25` with `|z·2^-25| ≤ 1/2` is a grid point. -/
theorem onGrid25 (z : ℤ) (h : |(z : ℝ) * 2 ^ (-25 : ℤ)| ≤ 1 / 2) : OnGrid ((z : ℝ) * 2 ^ (-25 : ℤ)) := by
  refine onGrid_of_int_le z _ ?_ (by norm_num)
  have h2 : (0 : ℝ) < 2 ^ (-25 : ℤ) := by positivity
  rw [abs_mul, abs_of_pos h2] at h
  have : |(z : ℝ)| ≤ 2 ^ 24 := by
    have e : (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 := by norm_num
    rw [e] at h h2
    have := (le_div_iff₀ h2).2 h
    calc |(z : ℝ)| ≤ 1 / 2 / (1 / 2 ^ 25) := (le_div_iff₀ h2).2 h
      _ = 2 ^ 24 := by norm_num
  exact_mod_cast this

theorem onGrid_two_mul {A : ℝ} (h : OnGrid A) : OnGrid (2 * A) := by
  obtain ⟨m, e, rfl, hm, he⟩ := h
  exact ⟨m, e + 1, by rw [zpow_add₀ (by norm_num), zpow_one]; ring, hm, by omega⟩

/-- `t = a + 2^23` is `2^23 + T`, `T` a nearest integer to `a`. -/
theorem pqT_spec {a : Binary32} (ha : Fin32 a) (h0 : 0 ≤ val a) (h1 : val a < 2 ^ 23) :
    Fin32 (pqT a) ∧ ∃ T : ℤ, val (pqT a) = 2 ^ 23 + T ∧ |(T : ℝ) - val a| ≤ 1 / 2 ∧ 0 ≤ T ∧
      T ≤ 2 ^ 23 := by
  obtain ⟨hcf, hcv⟩ := c23_dec
  have hfin : Fin32 (pqT a) := add_fin ha hcf (by
    rw [hcv, abs_le]; push_cast; norm_num; constructor <;> linarith)
  refine ⟨hfin, ?_⟩
  obtain ⟨n, hn, hd, hlo, hhi⟩ := round_int (z := val a + 2 ^ 23) (by linarith) (by linarith)
  refine ⟨n - 2 ^ 23, ?_, ?_, ?_, ?_⟩
  · rw [pqT, add_val hfin, hcv, show (((2 : ℚ) ^ 23 : ℚ) : ℝ) = 2 ^ 23 by push_cast; ring, hn]
    push_cast; ring
  · push_cast
    have e : (n : ℝ) - 8388608 - val a = n - (val a + 2 ^ 23) := by ring
    rw [e]; exact hd
  · omega
  · omega

/-- The grid of `a - T - k/2`, for `a - T` (`k = 0`) and for `r`. -/
theorem pq_grid {a : Binary32} (ha : Fin32 a) (h0 : 0 ≤ val a) {T k : ℤ} (hT0 : 0 ≤ T)
    (hTd : |(T : ℝ) - val a| ≤ 1 / 2)
    (hk : (k = 0 ∧ |val a - T - k / 2| ≤ 1 / 2) ∨ |val a - T - k / 2| ≤ 1 / 4) :
    OnGrid (val a - T - k / 2) := by
  have hTd' := abs_le.mp hTd
  by_cases hA : 1 / 4 ≤ val a
  · obtain ⟨m, hm⟩ := grid25 (onGrid_val ha) hA
    have e : val a - T - k / 2 = ((m - T * 2 ^ 25 - k * 2 ^ 24 : ℤ) : ℝ) * 2 ^ (-25 : ℤ) := by
      rw [hm]; push_cast; ring_nf
    have hk' : |val a - T - k / 2| ≤ 1 / 2 := by
      rcases hk with ⟨-, h⟩ | h
      · exact h
      · linarith
    rw [e] at hk' ⊢; exact onGrid25 _ hk'
  · have hT : T = 0 := by
      have : (T : ℝ) < 1 := by linarith
      have : T < 1 := by exact_mod_cast this
      omega
    subst hT
    have hk0 : k = 0 := by
      rcases hk with ⟨h, -⟩ | h
      · exact h
      · have := abs_le.mp h
        push_cast at this
        have h1 : (k : ℝ) < 1 := by linarith
        have h2 : (-1 : ℝ) < k := by linarith
        have h1' : k < 1 := by exact_mod_cast h1
        have h2' : -1 < k := by exact_mod_cast h2
        omega
    subst hk0; simpa using onGrid_val ha

/-- **The reduction**: `a = T + k/2 + r` with `|r| ≤ 1/4`, exactly, and `2T + k` in `q`. -/
theorem pq_spec {a : Binary32} (ha : Fin32 a) (h0 : 0 ≤ val a) (h1 : val a < 2 ^ 23) :
    Fin32 (pqR a) ∧ ∃ T k : ℤ, val a = T + k / 2 + val (pqR a) ∧ |val (pqR a)| ≤ 1 / 4 ∧
      ((pqQ a).toNat : ℤ) % 4 = (2 * T + k) % 4 ∧ (val a < 1 / 4 → T = 0 ∧ k = 0) := by
  obtain ⟨htf, T, htv, hTd, hT0, hT1⟩ := pqT_spec ha h0 h1
  obtain ⟨hcf, hcv⟩ := c23_dec
  obtain ⟨hdf, hdv⟩ := c15_dec
  obtain ⟨hhf, hhv⟩ := half_dec
  push_cast at hcv hdv hhv
  have hTd' := abs_le.mp hTd
  -- `t - 2^23 = T`
  have hsf : Fin32 (pqT a - c23) := sub_fin htf hcf (by
    rw [htv, hcv, abs_le]; constructor <;> linarith)
  have hsv : val (pqT a - c23) = T := by
    have hg : OnGrid ((T : ℝ) * 2 ^ (0 : ℤ)) := onGrid_of_int_le T 0
      (by rw [abs_le]; constructor <;> omega) (by norm_num)
    rw [zpow_zero, mul_one] at hg
    rw [sub_exact hsf (by rw [htv, hcv]; ring_nf; exact hg)]
    rw [htv, hcv]; ring
  -- `a1 = a - T`
  have haf : Fin32 (pqA a) := sub_fin ha hsf (by
    rw [hsv, abs_le]; constructor <;> linarith)
  have hav : val (pqA a) = val a - T := by
    have hg := pq_grid ha h0 hT0 hTd (k := 0) (.inl ⟨rfl, by
      rw [abs_le]; constructor <;> linarith⟩)
    rw [pqA, sub_exact haf (by rw [hsv]; simpa using hg), hsv]
  have hgA : OnGrid (val a - T) := by simpa using pq_grid ha h0 hT0 hTd (k := 0) (.inl ⟨rfl, by
      rw [abs_le]; constructor <;> push_cast <;> linarith⟩)
  -- `a1 + a1 = 2(a - T)`
  have hDf : Fin32 (pqA a + pqA a) := add_fin haf haf (by
    rw [hav, abs_le]; constructor <;> linarith)
  have hDv : val (pqA a + pqA a) = 2 * (val a - T) := by
    rw [add_val hDf, hav, ← two_mul]; exact roundAt_of_onGrid (onGrid_two_mul hgA)
  -- `w = 1.5·2^23 + k`
  have hwf : Fin32 (pqW a) := add_fin hDf hdf (by
    rw [hDv, hdv, abs_le]; constructor <;> linarith)
  obtain ⟨n2, hn2, hd2, hlo2, hhi2⟩ := round_int (z := 2 * (val a - T) + 12582912)
    (by linarith) (by linarith)
  have hwv : val (pqW a) = n2 := by rw [pqW, add_val hwf, hDv, hdv]; exact hn2
  have hd2' := abs_le.mp hd2
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, n2 = 12582912 + k := ⟨n2 - 12582912, by ring⟩
  push_cast at hd2' hwv
  have hk1 : |k| ≤ 2 := by
    have h1 : (k : ℝ) ≤ 2 := by linarith
    have h2 : (-2 : ℝ) ≤ k := by linarith
    have h1' : k ≤ 2 := by exact_mod_cast h1
    have h2' : -2 ≤ k := by exact_mod_cast h2
    rw [abs_le]; constructor <;> omega
  have hkf : Fin32 (pqW a - c15) := sub_fin hwf hdf (by
    rw [hwv, hdv, abs_le]; constructor <;> linarith)
  have hkv : val (pqW a - c15) = k := by
    have hg : OnGrid ((k : ℝ) * 2 ^ (0 : ℤ)) := onGrid_of_int_le k 0 (hk1.trans (by norm_num)) (by norm_num)
    rw [zpow_zero, mul_one] at hg
    rw [sub_exact hkf (by rw [hwv, hdv]; ring_nf; exact hg), hwv, hdv]; ring
  -- `k/2`
  have hhf' : Fin32 ((pqW a - c15) * half) := mul_fin hkf hhf (by
    rw [hkv, hhv, abs_le]; constructor <;> linarith)
  have hhv' : val ((pqW a - c15) * half) = k / 2 := by
    have hg : OnGrid ((k : ℝ) * 2 ^ (-1 : ℤ)) := onGrid_of_int_le k (-1) (hk1.trans (by norm_num)) (by norm_num)
    rw [mul_val hhf', hkv, hhv]
    rw [show (k : ℝ) * 2 ^ (-1 : ℤ) = k * (1 / 2) by norm_num] at hg
    rw [roundAt_of_onGrid hg]; ring
  -- `r = a - T - k/2`
  have hr4 : |val a - T - k / 2| ≤ 1 / 4 := by rw [abs_le]; constructor <;> linarith
  have hrf : Fin32 (pqR a) := sub_fin haf hhf' (by
    rw [hav, hhv', abs_le]; constructor <;> linarith [abs_le.mp hr4])
  have hrv : val (pqR a) = val a - T - k / 2 := by
    rw [pqR, sub_exact hrf (by rw [hav, hhv']; exact pq_grid ha h0 hT0 hTd (.inr hr4)), hav, hhv']
  refine ⟨hrf, T, k, by rw [hrv]; ring, by rw [hrv]; exact hr4, ?_, ?_⟩
  · -- the quadrant from the words
    have hk2 := abs_le.mp hk1
    have hbw := toNatBits_mod_four (pqW a) hwf (12582912 + k) (by rw [hwv]; push_cast; ring)
      (by omega) (by omega)
    have hbt := bits_mod_four htf (n := 2 ^ 23 + T) (by rw [htv]; push_cast; ring) (by omega)
      (by omega)
    have hlt : ∀ y : Binary32, ExecFloat.Binary.toNatBits y < 2 ^ 32 :=
      fun y => (ExecFloat.Binary.toModel y).toNatBits_lt_two_pow
    have ht32 := hlt (pqT a)
    have hw32 := hlt (pqW a)
    unfold pqQ
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    generalize ExecFloat.Binary.toNatBits (pqT a) = bt at hbt ht32
    generalize ExecFloat.Binary.toNatBits (pqW a) = bw at hbw hw32
    rw [Nat.shiftLeft_eq]
    omega
  · intro hA
    have hT : T = 0 := by
      have : (T : ℝ) < 1 := by linarith
      have : T < 1 := by exact_mod_cast this
      omega
    refine ⟨hT, ?_⟩
    subst hT
    push_cast at hd2'
    have h1 : (k : ℝ) < 1 := by linarith
    have h2 : (-1 : ℝ) < k := by linarith
    have h1' : k < 1 := by exact_mod_cast h1
    have h2' : -1 < k := by exact_mod_cast h2
    omega

end Mathri.Pi
