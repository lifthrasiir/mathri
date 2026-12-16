/-
The binary32 reduction of the `pN` `sinpi`, `cospi` and `tanpi`, for `0 ≤ a < 2^23`, all in binary32
and exact:

    a1 = a < 2^21 ? a : a - ((a + 2^25) - 2^25)  -- a - 4M, |a1| ≤ 2 in the second case
    t  = fma(a1, 2, 1.5·2^23)                     -- 1.5·2^23 + N, N = round(2·a1) ∈ [-4, 2^22]
    r  = fma(t - 1.5·2^23, -0.5, a1)              -- a1 - N/2, |r| ≤ 1/4
    q  = bits(t)                                  -- N mod 4 in its two low bits

so `πa = (8M + N)·π/2 + πr`. Also: words of finite zeros, and values of words.

The products `a1·2` and `(t - 1.5·2^23)·(-0.5)` are exact, so the FMA-free programs (`nf = true`)
compute `t` and `r` as a product and a sum, with the same values.
-/
module

public import Mathri.Pi.F32.Spec

@[expose] public section

namespace Mathri.Pi

open Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `2^21`. -/
def c21 : Binary32 := ExecFloat.Binary.ofNatBits 0x4a000000
/-- `2^23`. -/
def c23 : Binary32 := ExecFloat.Binary.ofNatBits 0x4b000000
/-- `2^25`. -/
def c25 : Binary32 := ExecFloat.Binary.ofNatBits 0x4c000000
/-- `1.5·2^23`. -/
def c15 : Binary32 := ExecFloat.Binary.ofNatBits 0x4b400000
/-- `2`. -/
def two : Binary32 := ExecFloat.Binary.ofNatBits 0x40000000
/-- `-1/2`. -/
def mhalf : Binary32 := ExecFloat.Binary.ofNatBits 0xbf000000

/-- `a1 = a < 2^21 ? a : a - ((a + 2^25) - 2^25)`. -/
def pqA (a : Binary32) : Binary32 := if a < c21 then a else a - ((a + c25) - c25)
/-- `x·y + z`: one FMA, or with `nf` a product and a sum. -/
def pqFma (nf : Bool) (x y z : Binary32) : Binary32 :=
  if nf then x * y + z else ExecFloat.Binary.fma x y z
/-- `t = fma(a1, 2, 1.5·2^23)`. -/
def pqT (nf : Bool) (a : Binary32) : Binary32 := pqFma nf (pqA a) two c15
/-- `r = fma(t - 1.5·2^23, -0.5, a1)`. -/
def pqR (nf : Bool) (a : Binary32) : Binary32 := pqFma nf (pqT nf a - c15) mhalf (pqA a)
/-- The quadrant in the two low bits. -/
def pqQ (nf : Bool) (a : Binary32) : BitVec 32 :=
  BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (pqT nf a))

theorem c21_dec : Fin32 c21 ∧ val c21 = ((2 ^ 21 : ℚ) : ℝ) :=
    F32.of_decodes (by decide +kernel)
theorem c23_dec : Fin32 c23 ∧ val c23 = ((2 ^ 23 : ℚ) : ℝ) :=
    F32.of_decodes (by decide +kernel)
private theorem c25_dec : Fin32 c25 ∧ val c25 = ((2 ^ 25 : ℚ) : ℝ) :=
    F32.of_decodes (by decide +kernel)
theorem c15_dec : Fin32 c15 ∧ val c15 = ((12582912 : ℚ) : ℝ) :=
    F32.of_decodes (by decide +kernel)
private theorem two_dec : Fin32 two ∧ val two = ((2 : ℚ) : ℝ) := F32.of_decodes (by decide +kernel)
private theorem mhalf_dec : Fin32 mhalf ∧ val mhalf = ((-1 / 2 : ℚ) : ℝ) :=
    F32.of_decodes (by decide +kernel)

/-! ## Rounding to a multiple of `2^e` -/

/-- Rounding `y·2^e` with `y ∈ [2^23, 2^24]` gives `n·2^e`, `n` a nearest integer to `y`. -/
theorem round_int {y : ℝ} (e : ℤ) (he : 0 ≤ e) (hylo : 2 ^ 23 ≤ y) (hyhi : y ≤ 2 ^ 24) :
    ∃ n : ℤ, Model.roundAt fmt (y * 2 ^ e) = n * 2 ^ e ∧ |(n : ℝ) - y| ≤ 1 / 2 ∧ 2 ^ 23 ≤ n ∧
      n ≤ 2 ^ 24 := by
  have hp : (0 : ℝ) < 2 ^ e := by positivity
  obtain ⟨n0, hn0a, hn0b⟩ : ∃ n0 : ℤ, (n0 : ℝ) ≤ y + 1 / 2 ∧ y + 1 / 2 < n0 + 1 :=
    ⟨⌊y + 1 / 2⌋, Int.floor_le _, Int.lt_floor_add_one _⟩
  have hn0lo : (2 ^ 23 : ℝ) ≤ n0 := by
    have : (2 ^ 23 - 1 : ℝ) < n0 := by linarith only [hylo, hn0b]
    have h : (2 ^ 23 - 1 : ℤ) < n0 := by exact_mod_cast this
    exact_mod_cast (by omega : (2 ^ 23 : ℤ) ≤ n0)
  have hn0hi : (n0 : ℝ) ≤ 2 ^ 24 := by
    have : (n0 : ℝ) < 2 ^ 24 + 1 := by linarith only [hyhi, hn0a]
    have h : n0 < (2 ^ 24 + 1 : ℤ) := by exact_mod_cast this
    exact_mod_cast (by omega : n0 ≤ (2 ^ 24 : ℤ))
  have hn0g : OnGrid ((n0 : ℝ) * 2 ^ e) := by
    refine onGrid_of_int_le n0 e ?_ (by omega)
    rw [abs_le]; constructor
    · have : (0 : ℤ) ≤ n0 := by exact_mod_cast (by linarith only [hn0lo] : (0 : ℝ) ≤ n0)
      omega
    · exact_mod_cast hn0hi
  have hnear : |Model.roundAt fmt (y * 2 ^ e) - y * 2 ^ e| ≤ 1 / 2 * 2 ^ e := by
    refine (round_nearest hn0g _).trans ?_
    rw [← sub_mul, abs_mul, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_right
      (by rw [abs_le]; constructor <;> linarith only [hn0b, hn0a]) hp.le
  have hpow : ∀ k : ℤ, 0 ≤ k → k ≤ 24 →
      Model.roundAt fmt ((2 : ℝ) ^ k * 2 ^ e) = 2 ^ k * 2 ^ e := by
    intro k hk0 hk1
    rw [← zpow_add₀ (by norm_num), show ((2 : ℝ) ^ (k + e)) = ((1 : ℤ) : ℝ) * 2 ^ (k + e) by simp,
      roundAt_int_mul 1 (k + e) (by norm_num) (by omega)]
  have hlo : (2 : ℝ) ^ (23 : ℤ) * 2 ^ e ≤ Model.roundAt fmt (y * 2 ^ e) := by
    have h := Model.roundAt_mono fmt (mul_le_mul_of_nonneg_right
      (show (2 : ℝ) ^ (23 : ℤ) ≤ y by norm_num; linarith only [hylo]) hp.le)
    rwa [hpow 23 (by norm_num) (by norm_num)] at h
  have hhi : Model.roundAt fmt (y * 2 ^ e) ≤ (2 : ℝ) ^ (24 : ℤ) * 2 ^ e := by
    have h := Model.roundAt_mono fmt (mul_le_mul_of_nonneg_right
      (show y ≤ (2 : ℝ) ^ (24 : ℤ) by norm_num; linarith only [hyhi]) hp.le)
    rwa [hpow 24 (by norm_num) (by norm_num)] at h
  have hge : (2 : ℝ) ^ (23 + e) ≤ |Model.roundAt fmt (y * 2 ^ e)| := by
    rw [zpow_add₀ (by norm_num), abs_of_pos (lt_of_lt_of_le (by positivity) hlo)]; exact hlo
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_roundAt _) (23 + e) hge
  rw [show 23 + e - 23 = e by ring] at hn
  rw [hn] at hlo hhi hnear
  have hlo' : (2 : ℝ) ^ (23 : ℤ) ≤ n := le_of_mul_le_mul_right hlo hp
  have hhi' : (n : ℝ) ≤ 2 ^ (24 : ℤ) := le_of_mul_le_mul_right hhi hp
  rw [← sub_mul, abs_mul, abs_of_pos hp] at hnear
  refine ⟨n, hn, le_of_mul_le_mul_right hnear hp, ?_, ?_⟩
  · have : ((2 ^ 23 : ℤ) : ℝ) ≤ n := by
      rw [show ((2 ^ 23 : ℤ) : ℝ) = (2 : ℝ) ^ (23 : ℤ) by norm_num]; exact hlo'
    exact_mod_cast this
  · have : (n : ℝ) ≤ ((2 ^ 24 : ℤ) : ℝ) := by
      rw [show ((2 ^ 24 : ℤ) : ℝ) = (2 : ℝ) ^ (24 : ℤ) by norm_num]; exact hhi'
    exact_mod_cast this

/-! ## Words -/

theorem bits_eq_of_val {x y : Binary32} (hv : val x = val y) (h0 : val y ≠ 0) :
    ExecFloat.Binary.toNatBits x = ExecFloat.Binary.toNatBits y := by
  have := Model.eq_of_toReal_eq_of_nonzero (x := ExecFloat.Binary.toModel x)
    (y := ExecFloat.Binary.toModel y) hv (fun h => h0 (by rw [← hv]; exact h))
  show (ExecFloat.Binary.toModel x).bits.toNat = (ExecFloat.Binary.toModel y).bits.toNat
  rw [this]

/-- The two low bits of `t`'s word, with `val t ∈ [2^23, 2^24]` an integer. -/
private theorem bits_mod_four {t : Binary32} (ht : Fin32 t) {n : ℤ} (hv : val t = n) (hlo : 2 ^ 23 ≤ n)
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

/-- `pqFma` with an exact product: the sum rounded once, as one FMA. -/
private theorem pqFma_spec (nf : Bool) {x y z : Binary32} (hx : Fin32 x) (hy : Fin32 y) (hz : Fin32 z)
    (hg : OnGrid (val x * val y)) (hxy : |val x * val y| ≤ 2 ^ (127 : ℤ))
    (hr : |val x * val y + val z| ≤ 2 ^ (127 : ℤ)) :
    Fin32 (pqFma nf x y z) ∧ val (pqFma nf x y z) = Model.roundAt fmt (val x * val y + val z) := by
  cases nf
  · have hf := fma_fin hx hy hz hr
    exact ⟨hf, fma_val hf⟩
  · have hm := mul_fin hx hy hxy
    have hmv : val (x * y) = val x * val y := by rw [mul_val hm, roundAt_of_onGrid hg]
    have hf := add_fin hm hz (by rw [hmv]; exact hr)
    exact ⟨hf, by show val (x * y + z) = _; rw [add_val hf, hmv]⟩

private theorem onGrid_mul_two {x : ℝ} (h : OnGrid x) : OnGrid (x * 2) := by
  obtain ⟨m, e, rfl, hm, he⟩ := h
  exact ⟨m, e + 1, by rw [zpow_add₀ (by norm_num)]; ring, hm, by omega⟩

/-- A grid value `A ≥ 1/4` is an integer multiple of `2^-25`. -/
private theorem grid25 {A : ℝ} (hg : OnGrid A) (h : 1 / 4 ≤ A) : ∃ m : ℤ, A = m * 2 ^ (-25 : ℤ) := by
  obtain ⟨m, hm⟩ := exists_int_of_le hg (-2) (by
    rw [abs_of_pos (by linarith only [h])]; norm_num; linarith only [h])
  exact ⟨m, by rw [hm]; norm_num⟩

/-- An integer multiple `z·2^-25` with `|z·2^-25| ≤ 1/2` is a grid point. -/
private theorem onGrid25 (z : ℤ) (h : |(z : ℝ) * 2 ^ (-25 : ℤ)| ≤ 1 / 2) : OnGrid ((z : ℝ) * 2 ^ (-25 : ℤ)) := by
  refine onGrid_of_int_le z _ ?_ (by norm_num)
  have h2 : (0 : ℝ) < 2 ^ (-25 : ℤ) := by positivity
  rw [abs_mul, abs_of_pos h2] at h
  have : |(z : ℝ)| ≤ 2 ^ 24 := by
    have e : (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 := by norm_num
    rw [e] at h h2
    calc |(z : ℝ)| ≤ 1 / 2 / (1 / 2 ^ 25) := (le_div_iff₀ h2).2 h
      _ = 2 ^ 24 := by norm_num
  exact_mod_cast this

/-- `a1 = a - 4M`: `a` itself below `2^21`, otherwise within `2` of `0`. -/
private theorem pqA_spec {a : Binary32} (ha : Fin32 a) (h0 : 0 ≤ val a) (h1 : val a < 2 ^ 23) :
    Fin32 (pqA a) ∧ ∃ M : ℤ, val (pqA a) = val a - 4 * M ∧ -2 ≤ val (pqA a) ∧
      val (pqA a) < 2 ^ 21 ∧ (val a < 2 ^ 21 → M = 0) := by
  obtain ⟨c21f, c21v⟩ := c21_dec
  obtain ⟨c25f, c25v⟩ := c25_dec
  push_cast at c21v c25v
  unfold pqA
  by_cases hc : val a < 2 ^ 21
  · rw [ite_eq_left ((lt_iff ha c21f).2 (by rw [c21v]; exact hc))]
    exact ⟨ha, 0, by simp, by linarith only [h0], hc, fun _ => rfl⟩
  rw [ite_eq_right (fun h => hc (by rw [← c21v]; exact (lt_iff ha c21f).1 h))]
  rw [not_lt] at hc
  -- `a + 2^25 = 4n`
  have hsf : Fin32 (a + c25) := add_fin ha c25f (by
    rw [c25v, abs_le]; constructor <;> norm_num <;> linarith only [hc, h1])
  obtain ⟨n, hn, hd, hlo, hhi⟩ := round_int (y := val a / 4 + 2 ^ 23) 2 (by norm_num)
    (by linarith only [hc]) (by linarith only [h1])
  rw [show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num,
    show (val a / 4 + 2 ^ 23) * 4 = val a + 2 ^ 25 by ring] at hn
  have hsv : val (a + c25) = n * 4 := by rw [add_val hsf, c25v, hn]
  have hnlo : (2 ^ 23 : ℝ) ≤ n := by exact_mod_cast hlo
  have hnhi : (n : ℝ) ≤ 2 ^ 24 := by exact_mod_cast hhi
  -- `(a + 2^25) - 2^25 = 4(n - 2^23)`
  have hdf : Fin32 (a + c25 - c25) := sub_fin hsf c25f (by
    rw [hsv, c25v, abs_le]; constructor <;> linarith only [hnlo, hnhi])
  have hdv : val (a + c25 - c25) = 4 * ((n - 2 ^ 23 : ℤ) : ℝ) := by
    have hg := onGrid_of_int_le (n - 2 ^ 23) 2 (by rw [abs_le]; constructor <;> omega) (by norm_num)
    rw [sub_exact hdf (by rw [hsv, c25v]; convert hg using 1; push_cast; norm_num; ring), hsv, c25v]
    push_cast; ring
  -- `a - 4(n - 2^23)`, a multiple of `1/4` within `2` of `0`
  have hd' := abs_le.mp hd
  have hb : |val a - 4 * ((n - 2 ^ 23 : ℤ) : ℝ)| ≤ 2 := by
    push_cast; rw [abs_le]; constructor <;> linarith only [hd']
  have hf : Fin32 (a - (a + c25 - c25)) :=
    sub_fin ha hdf (by rw [hdv]; exact hb.trans (by norm_num))
  obtain ⟨m, hm⟩ := exists_int_of_le (onGrid_val ha) 21 (by
    rw [abs_of_nonneg h0]; norm_num; linarith only [hc])
  have hgA : OnGrid (val a - val (a + c25 - c25)) := by
    have e : val a - val (a + c25 - c25) = ((m - 16 * (n - 2 ^ 23) : ℤ) : ℝ) * 2 ^ (-2 : ℤ) := by
      rw [hdv, hm]; push_cast; norm_num; ring
    have hb2 := hb
    rw [← hdv, e, abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ (-2 : ℤ) by positivity)] at hb2
    rw [e]
    refine onGrid_of_int_le _ _ ?_ (by norm_num)
    have : |((m - 16 * (n - 2 ^ 23) : ℤ) : ℝ)| ≤ 2 ^ 24 := by
      have h4 : (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 := by norm_num
      rw [h4] at hb2
      generalize |((m - 16 * (n - 2 ^ 23) : ℤ) : ℝ)| = z at hb2 ⊢
      linarith only [hb2]
    exact_mod_cast this
  have hv : val (a - (a + c25 - c25)) = val a - 4 * ((n - 2 ^ 23 : ℤ) : ℝ) := by
    rw [sub_exact hf hgA, hdv]
  rw [abs_le] at hb
  refine ⟨hf, n - 2 ^ 23, hv, by linarith only [hb, hv], by linarith only [hb, hv],
    fun h => absurd h (not_lt.2 hc)⟩

/-- **The reduction**: `a = N/2 + r` with `|r| ≤ 1/4`, exactly, and `N mod 4` in `q`. -/
theorem pq_spec (nf : Bool) {a : Binary32} (ha : Fin32 a) (h0 : 0 ≤ val a) (h1 : val a < 2 ^ 23) :
    Fin32 (pqR nf a) ∧ |val (pqR nf a)| ≤ 1 / 4 ∧ ∃ N : ℤ, val a = N / 2 + val (pqR nf a) ∧
      (((pqQ nf a).toNat % 4 : ℕ) : ℤ) = N % 4 ∧ (val a < 1 / 4 → N = 0) := by
  obtain ⟨haf, M, hav, hA1lo, hA1hi, hM0⟩ := pqA_spec ha h0 h1
  obtain ⟨twof, twov⟩ := two_dec
  obtain ⟨c15f, c15v⟩ := c15_dec
  obtain ⟨mhf, mhv⟩ := mhalf_dec
  push_cast at twov c15v mhv
  -- `t = 1.5·2^23 + N`
  obtain ⟨n, hn, hd, hlo, hhi⟩ := round_int (y := 2 * val (pqA a) + 12582912) 0 le_rfl
    (by linarith only [hA1lo]) (by linarith only [hA1hi])
  rw [zpow_zero, mul_one, mul_one] at hn
  obtain ⟨htf, htv⟩ := pqFma_spec nf haf twof c15f (by rw [twov]; exact onGrid_mul_two (onGrid_val haf))
    (by rw [twov, abs_le]; constructor <;> linarith only [hA1lo, hA1hi])
    (by rw [twov, c15v, abs_le]; constructor <;> linarith only [hA1lo, hA1hi])
  change Fin32 (pqT nf a) at htf
  replace htv : val (pqT nf a) = n := by
    rw [pqT, htv, twov, c15v, ← hn]; ring_nf
  have hnlo : (2 ^ 23 : ℝ) ≤ n := by exact_mod_cast hlo
  have hnhi : (n : ℝ) ≤ 2 ^ 24 := by exact_mod_cast hhi
  have hkf : Fin32 (pqT nf a - c15) := sub_fin htf c15f (by
    rw [htv, c15v, abs_le]; constructor <;> linarith only [hnlo, hnhi])
  have hkv : val (pqT nf a - c15) = ((n - 12582912 : ℤ) : ℝ) := by
    have hg := onGrid_of_int_le (n - 12582912) 0 (by rw [abs_le]; constructor <;> omega)
      (by norm_num)
    rw [zpow_zero, mul_one] at hg
    rw [sub_exact hkf (by rw [htv, c15v]; push_cast at hg ⊢; exact hg), htv, c15v]; push_cast; ring
  -- `r = a - 4M - N/2`
  have hd' := abs_le.mp hd
  have hrval : val (pqT nf a - c15) * val mhalf + val (pqA a) =
      val a - 4 * M - ((n - 12582912 : ℤ) : ℝ) / 2 := by
    rw [hkv, mhv, hav]; ring
  have hr4 : |val a - 4 * M - ((n - 12582912 : ℤ) : ℝ) / 2| ≤ 1 / 4 := by
    push_cast; rw [abs_le]; constructor <;> linarith only [hav, hd']
  have hkg : OnGrid (val (pqT nf a - c15) * val mhalf) := by
    have hg := onGrid_of_int_le (12582912 - n) (-1) (by rw [abs_le]; constructor <;> omega)
      (by norm_num)
    rw [hkv, mhv]; convert hg using 1; push_cast; norm_num; ring
  obtain ⟨hrf, hrv0⟩ := pqFma_spec nf hkf mhf haf hkg
    (by rw [hkv, mhv, abs_le]; push_cast; constructor <;> linarith only [hnlo, hnhi])
    (by rw [hrval]; exact hr4.trans (by norm_num))
  change Fin32 (pqR nf a) at hrf
  have hsmall : val a < 1 / 4 → M = 0 ∧ n = 12582912 := by
    intro hA
    have hM : M = 0 := hM0 (by linarith only [hA])
    refine ⟨hM, ?_⟩
    subst hM
    push_cast at hav
    have h1' : (n : ℝ) < 12582912 + 1 := by linarith only [hd', hA, hav]
    have h2' : (12582912 - 1 : ℝ) < n := by linarith only [h0, hd', hav]
    have h1'' : n < 12582912 + 1 := by exact_mod_cast h1'
    have h2'' : 12582912 - 1 < n := by exact_mod_cast h2'
    omega
  have hgrid : OnGrid (val a - 4 * M - ((n - 12582912 : ℤ) : ℝ) / 2) := by
    by_cases hA : 1 / 4 ≤ val a
    · obtain ⟨m, hm⟩ := grid25 (onGrid_val ha) hA
      have e : val a - 4 * M - ((n - 12582912 : ℤ) : ℝ) / 2 =
          ((m - M * 2 ^ 27 - (n - 12582912) * 2 ^ 24 : ℤ) : ℝ) * 2 ^ (-25 : ℤ) := by
        rw [hm]; push_cast; ring_nf
      rw [e] at hr4 ⊢; exact onGrid25 _ (hr4.trans (by norm_num))
    · obtain ⟨hM, hn0⟩ := hsmall (by linarith only [hA])
      subst hM hn0
      simpa using onGrid_val ha
  have hrv : val (pqR nf a) = val a - 4 * M - ((n - 12582912 : ℤ) : ℝ) / 2 := by
    rw [pqR, hrv0, hrval, roundAt_of_onGrid hgrid]
  refine ⟨hrf, by rw [hrv]; exact hr4, 8 * M + (n - 12582912), by rw [hrv]; push_cast; ring, ?_, ?_⟩
  · -- the quadrant from the word of `t`
    have hbt := bits_mod_four htf htv hlo hhi
    have ht32 : ExecFloat.Binary.toNatBits (pqT nf a) < 2 ^ 32 :=
      (ExecFloat.Binary.toModel (pqT nf a)).toNatBits_lt_two_pow
    unfold pqQ
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht32]
    generalize ExecFloat.Binary.toNatBits (pqT nf a) = bt at hbt ht32
    omega
  · intro hA
    obtain ⟨hM, hn0⟩ := hsmall hA
    subst hM hn0
    rfl

end Mathri.Pi
