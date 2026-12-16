/-
The fast path of the binary32 `log2f_pN` and `logf_pN`: within `2^N` ulp on every positive normal
`x` (`lp32Fast_spec`), with no axiom.

With `x = 2^k·z`, `f = z - 1` exact and `log_b x = k·λ + g`, `λ = log 2/L`, `g = log(1 + f)/L`:

* `k = 0`: `kc = 0` and the result is `RN(f·P(f))`, relative to `g` (`Mathri.Log2.lp32_zero_real`),
  or `+0` at `x = 1`;
* `k ≠ 0`: `|log_b x| ≥ 0.4869·|k|·λ`, and `kc = RN(k·C)` adds `1.6u·|k|·λ`
  (`Mathri.Log2.lp32_k_real`).
-/
module

public import Mathri.Log2.F32.PnKernel
import Mathri.Log2.F32.PnErr

@[expose] public section

namespace Mathri.Log2

open Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `kk - 128`, exactly, for `kk = q ≤ 256`. -/
private theorem lp32_kf {kk : BitVec 32} {q : ℕ} (hq : kk.toNat = q) (hq2 : q ≤ 256) :
    Fin32 (cvtF (kk.setWidth 64) - d32 w128f) ∧
      val (cvtF (kk.setWidth 64) - d32 w128f) = (q : ℝ) - 128 := by
  obtain ⟨fc, vc⟩ := cvt_spec (kk.setWidth 64)
  have hi : (kk.setWidth 64).toInt = q := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth, hq]
    have : q % 2 ^ 64 = q := Nat.mod_eq_of_lt (by omega)
    rw [this, ite_eq_left (by omega)]
  have hqv : val (cvtF (kk.setWidth 64)) = q := by
    rw [vc, hi]
    have := roundAt_int_mul (q : ℤ) 0 (by rw [abs_of_nonneg (by omega)]; omega) (by norm_num)
    simpa using this
  obtain ⟨fa, va⟩ := F32.of_decodes (w := w128f) (q := 128) (by decide +kernel)
  push_cast at va
  have hd : |val (cvtF (kk.setWidth 64)) - val (d32 w128f)| ≤ 2 ^ (127 : ℤ) := by
    rw [hqv, va]
    have : (q : ℝ) ≤ 256 := by exact_mod_cast hq2
    have h0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have h3 : |(q : ℝ) - 128| ≤ 128 := abs_le.2 ⟨by linarith only [h0], by linarith only [this]⟩
    exact h3.trans (by norm_num)
  have f := sub_fin fc fa hd
  refine ⟨f, ?_⟩
  rw [sub_exact f ?_, hqv, va]
  rw [hqv, va, show (q : ℝ) - 128 = (((q : ℤ) - 128 : ℤ) : ℝ) * 2 ^ (0 : ℤ) by push_cast; ring]
  exact onGrid_of_int _ _ (by rw [abs_lt]; constructor <;> omega) (by norm_num)

/-- A grid point in `[1/2, 3/2]`, less `1`, is an integer multiple of `2^-24` with fewer than 24
bits. -/
private theorem lp32_sub1 {z : ℝ} (hg : OnGrid z) (h1 : 1 / 2 ≤ z) (h2 : z ≤ 3 / 2) :
    ∃ n : ℤ, z - 1 = n * 2 ^ (-24 : ℤ) ∧ |n| < 2 ^ 24 := by
  obtain ⟨n, hn⟩ := exists_int_of_le hg (-1) (by
    rw [abs_of_pos (by linarith only [h1])]; norm_num; linarith only [h1])
  rw [show (-1 : ℤ) - 23 = -24 by norm_num] at hn
  refine ⟨n - 2 ^ 24, ?_, ?_⟩
  · rw [hn, show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num]; push_cast; ring
  have e : ((n - 2 ^ 24 : ℤ) : ℝ) = 2 ^ 24 * (z - 1) := by
    rw [hn, show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num]; push_cast; ring
  have : |((n - 2 ^ 24 : ℤ) : ℝ)| < 2 ^ 24 := by
    rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 24)]
    have : |z - 1| ≤ 1 / 2 := abs_le.2 ⟨by linarith only [h1], by linarith only [h2]⟩
    have := mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 2 ^ 24)
    linarith only [this]
  exact_mod_cast this

/-- `f = z - 1`, exactly, and `|f| ≥ 2^-24` unless `z = 1`. -/
private theorem lp32_f {z : Binary32} (fz : Fin32 z) (h1 : 1 / 2 ≤ val z) (h2 : val z ≤ 3 / 2) :
    Fin32 (z - d32 wOne32) ∧ val (z - d32 wOne32) = val z - 1 ∧
      (val z ≠ 1 → 1 / 2 ^ 24 ≤ |val z - 1|) := by
  obtain ⟨f1, v1⟩ := F32.of_decodes (w := wOne32) (q := 1) (by decide +kernel)
  push_cast at v1
  obtain ⟨n, hn, hnb⟩ := lp32_sub1 (onGrid_val fz) h1 h2
  have hd : |val z - val (d32 wOne32)| ≤ 2 ^ (127 : ℤ) := by
    rw [v1, abs_le]; constructor <;> norm_num <;> linarith only [h1, h2]
  have f := sub_fin fz f1 hd
  have hv : val (z - d32 wOne32) = val z - 1 := by
    rw [sub_exact f (by rw [v1, hn]; exact onGrid_of_int n _ hnb (by norm_num)), v1]
  refine ⟨f, hv, fun hne => ?_⟩
  have h0 : n ≠ 0 := by
    rintro rfl; apply hne; linarith only [hn, show ((0 : ℤ) : ℝ) * 2 ^ (-24 : ℤ) = 0 by simp]
  rw [hn, abs_mul, ← Int.cast_abs, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-24 : ℤ)),
    show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num]
  have : (1 : ℝ) ≤ ((|n| : ℤ) : ℝ) := by have := Int.one_le_abs h0; exact_mod_cast this
  linarith only [mul_le_mul_of_nonneg_right this (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 24)]

/-- The range of `z`. -/
private theorem lp32_zrange {zw : ℕ} (h1 : wOff32 ≤ zw) (h2 : zw ≤ wOff32 + 2 ^ 23) :
    359 / 512 ≤ wordAbs32 zw ∧ wordAbs32 zw ≤ 359 / 256 := by
  have a : wordAbs32 wOff32 = 359 / 512 := by norm_num [wordAbs32, wOff32]
  have b : wordAbs32 (wOff32 + 2 ^ 23) = 359 / 256 := by norm_num [wordAbs32, wOff32]
  exact ⟨a ▸ wordAbs32_le h1, b ▸ wordAbs32_le h2⟩

/-- `kc = RN(k·C)`: `0` at `k = 0`, within `1.6u·|k|·λ + η` of `k·λ` in general. -/
private theorem lp32_kc {kf c : Binary32} {k : ℤ} {ch lam : ℝ} (fk : Fin32 kf) (fc : Fin32 c)
    (vk : val kf = k) (vc : val c = ch) (hk : |(k : ℝ)| ≤ 128) (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 3 / 2) (hch : |ch - lam| ≤ lam / 2 ^ 25) :
    Fin32 (kf * c) ∧ (k = 0 → val (kf * c) = 0) ∧
      |val (kf * c) - k * lam| ≤ 16 / 10 / 2 ^ 24 * (|(k : ℝ)| * lam) + 1 / 2 ^ 150 := by
  have hchb : |ch| ≤ lam * (1 + 1 / 2 ^ 25) := by
    have := abs_sub_abs_le_abs_sub ch lam
    rw [abs_of_pos hlam0] at this; linarith only [this, hch]
  have hp : |val kf * val c| ≤ 2 ^ (127 : ℤ) := by
    rw [vk, vc, abs_mul]
    have := mul_le_mul hk hchb (abs_nonneg _) (by norm_num)
    have h2 : (128 : ℝ) * (lam * (1 + 1 / 2 ^ 25)) ≤ 2 ^ (127 : ℤ) := by
      have : lam * (1 + 1 / 2 ^ 25) ≤ 3 / 2 * (1 + 1 / 2 ^ 25) :=
        mul_le_mul_of_nonneg_right hlam1 (by norm_num)
      have h3 : (128 : ℝ) * (3 / 2 * (1 + 1 / 2 ^ 25)) ≤ 2 ^ (127 : ℤ) := by norm_num
      linarith only [this, h3]
    linarith only [this, h2]
  have f := mul_fin fk fc hp
  refine ⟨f, fun h0 => ?_, ?_⟩
  · rw [mul_val f, vk, h0]
    simp
  · have e := mul_err f
    rw [vk, vc] at e
    have hk0 := abs_nonneg (k : ℝ)
    have e1 : |(k : ℝ) * ch - k * lam| ≤ |(k : ℝ)| * (lam / 2 ^ 25) := by
      rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left hch hk0
    have e2 : |(k : ℝ) * ch| ≤ |(k : ℝ)| * (lam * (1 + 1 / 2 ^ 25)) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hchb hk0
    have := abs_sub_le (val (kf * c)) (k * ch) (k * lam)
    have hkl : 0 ≤ |(k : ℝ)| * lam := mul_nonneg hk0 hlam0.le
    norm_num [u, η] at e e1 e2 ⊢
    nlinarith only [this, e, e1, e2, hkl]

set_option maxHeartbeats 1000000 in
/-- **The fast path**: within `2^N` ulp of `log_b x` on every positive normal `x`. -/
theorem lp32Fast_spec {b2 : Bool} {P : LP32Words} {ch : ℚ} {cs : List ℚ} {φ : ℚ} {N : ℕ}
    (hI : LP32Inst b2 P ch cs φ N) {x : Binary32}
    (h1 : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits x) (h2 : ExecFloat.Binary.toNatBits x < 0x7f800000) :
    Fin32 (lp32Fast P x) ∧
      |val (lp32Fast P x) - Real.log (val x) / baseL b2| ≤
        2 ^ (N : ℤ) * ulp (Real.log (val x) / baseL b2) := by
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨fCH, vCH⟩ := F32.of_decodes hdec.1
  obtain ⟨hL1', hL2'⟩ := baseL_bounds b2
  set L := baseL b2 with hLd
  have hL0 : 0 < L := by linarith only [hL1']
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  set lam := Real.log 2 / L with hlamd
  have hlam1 : 69 / 100 ≤ lam := by
    rw [hlamd, le_div_iff₀ hL0]; nlinarith only [hl2, hL2', hL1']
  have hlam2 : lam ≤ 3 / 2 := by
    rw [hlamd, div_le_iff₀ hL0]; nlinarith only [hl2', hL1']
  -- the reduction
  obtain ⟨-, hxv⟩ := f32_self h1 h2
  obtain ⟨q, j, zw, hq2, hq3, hj, hz1, hz2, hkk, -, hzw, hzx⟩ :=
    lq32_red_word (ExecFloat.Binary.toNatBits x) h1 h2
  rw [← hxv] at hzx
  unfold lp32Fast
  simp only []
  rw [hzw]
  have hoff : wOff32 = 1060339712 := rfl
  obtain ⟨fZ, vZ⟩ := f32_word (a := zw) (by omega) (by omega)
  obtain ⟨hzlo, hzhi⟩ := lp32_zrange (zw := zw) (by omega) (by omega)
  set z := wordAbs32 zw with hzd
  rw [← vZ] at hzlo hzhi
  -- `k`
  obtain ⟨hkf, hkv0⟩ := lp32_kf hkk hq3
  set k : ℤ := (q : ℤ) - 128 with hkd
  have hkv : val (cvtF (((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) + wAdd32) >>> 23).setWidth
      64) - d32 w128f) = k := by rw [hkv0, hkd]; push_cast; ring
  have hkb : |(k : ℝ)| ≤ 128 := by
    rw [← Int.cast_abs]
    have : |k| ≤ 128 := by rw [abs_le]; constructor <;> omega
    exact_mod_cast this
  set kf := cvtF (((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) + wAdd32) >>> 23).setWidth 64) -
    d32 w128f
  obtain ⟨fkc, vkc0, ekc⟩ := lp32_kc hkf fCH hkv vCH hkb (by linarith only [hlam1]) hlam2 hI.base
  set kc := kf * d32 P.wCH
  -- `f`
  obtain ⟨fF, vF, hF24⟩ := lp32_f fZ (by linarith only [hzlo]) (by linarith only [hzhi])
  set f := ExecFloat.Binary.ofNatBits zw - d32 wOne32
  have hfr : -(153 / 512) ≤ val f ∧ val f ≤ 103 / 256 :=
    ⟨by rw [vF]; linarith only [hzlo], by rw [vF]; linarith only [hzhi]⟩
  have hfb : |val f| ≤ 1 / 2 := abs_le.2 ⟨by linarith only [hfr.1], by linarith only [hfr.2]⟩
  -- `P(f)`
  obtain ⟨fp, ep, bp⟩ := lp32Horn_spec fF hfb P.cs cs hI.ne hdec.2
  set p := lp32Horn f P.cs
  have hφ0 : (0 : ℝ) ≤ φ := by exact_mod_cast hI.phi0
  have hφb : (φ : ℝ) + 1 / 2 ^ 21 ≤ 1 / 10 ∧ (107 / 100 * (φ + 1 / 2 ^ 21) + 1 / 2 ^ 20 : ℝ) ≤
      2 ^ (N : ℤ) / 2 ^ 24 := by
    have hb : ((107 / 100 * (φ + 1 / 2 ^ 21) + 1 / 2 ^ 20 : ℚ) : ℝ) ≤ ((2 ^ N / 2 ^ 24 : ℚ) : ℝ) :=
      Rat.cast_le.mpr hI.bound
    push_cast at hb
    rw [zpow_natCast]
    have h20 : (2 : ℝ) ^ N ≤ 2 ^ 20 := pow_le_pow_right₀ (by norm_num) hI.hN
    refine ⟨?_, hb⟩
    nlinarith only [hb, h20, hφ0]
  have happ := lp32Approx hL1' hL2' hφ0 (by linarith only [hφb.1])
    (cs := cs.map (fun q : ℚ => (q : ℝ))) hI.poly (w := val f) hfr
  set ρ : ℝ := φ + 1 / 2 ^ 21
  set g := Real.log (1 + val f) / L with hgd
  -- `log_b x`
  have hz0 : (0 : ℝ) < z := by rw [← vZ]; linarith only [hzlo]
  have hY : Real.log (val x) / L = k * lam + g := by
    rw [← hzx, hgd, hlamd, vF, vZ, add_sub_cancel, Real.log_mul hz0.ne' (zpow_ne_zero _ (by norm_num)),
      Real.log_zpow]
    ring
  set Y := Real.log (val x) / L
  -- the result
  have hX : |val f * val p + val kc| ≤ 2 ^ (127 : ℤ) := by
    have hpb : |val p| ≤ 4 := by
      have := abs_sub_abs_le_abs_sub (val p) (hornR (cs.map (fun q : ℚ => (q : ℝ))) (val f))
      linarith only [this, ep, bp]
    have h1 : |val f * val p| ≤ 2 := by
      rw [abs_mul]; have := mul_le_mul hfb hpb (abs_nonneg _) (by norm_num); linarith only [this]
    have h2 : |val kc| ≤ 200 := by
      have := abs_sub_abs_le_abs_sub (val kc) (k * lam)
      have h3 : |(k : ℝ) * lam| ≤ 128 * (3 / 2) := by
        rw [abs_mul, abs_of_pos (by linarith only [hlam1] : (0 : ℝ) < lam)]
        exact mul_le_mul hkb hlam2 (by linarith only [hlam1]) (by norm_num)
      have h4 : 16 / 10 / 2 ^ 24 * (|(k : ℝ)| * lam) ≤ 16 / 10 / 2 ^ 24 * (128 * (3 / 2)) := by
        have := mul_le_mul hkb hlam2 (by linarith only [hlam1]) (by norm_num)
        exact mul_le_mul_of_nonneg_left this (by norm_num)
      linarith only [this, ekc, h3, h4]
    have := abs_add_le (val f * val p) (val kc)
    have h5 : (202 : ℝ) ≤ 2 ^ (127 : ℤ) := by norm_num
    linarith only [this, h1, h2, h5]
  have fy := fma_fin fF fp fkc hX
  have ey := fma_err fy
  refine ⟨fy, ?_⟩
  have hfinal : |val (ExecFloat.Binary.fma f p kc) - Y| ≤ (107 / 100 * ρ + 1 / 2 ^ 20) * |Y| →
      |val (ExecFloat.Binary.fma f p kc) - Y| ≤ 2 ^ (N : ℤ) * ulp Y := by
    intro h
    have hu := ulp_ge Y
    rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at hu
    have h3 : (107 / 100 * ρ + 1 / 2 ^ 20) * |Y| ≤ 2 ^ (N : ℤ) / 2 ^ 24 * |Y| :=
      mul_le_mul_of_nonneg_right hφb.2 (abs_nonneg Y)
    have h4 : 2 ^ (N : ℤ) / 2 ^ 24 * |Y| ≤ 2 ^ (N : ℤ) * ulp Y := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
      have := mul_le_mul_of_nonneg_left hu (by positivity : (0 : ℝ) ≤ 2 ^ (N : ℤ))
      linarith only [this]
    linarith only [h, h3, h4]
  apply hfinal
  have hρ0 : 0 ≤ ρ := by positivity
  by_cases hk0 : k = 0
  · have hkc0 := vkc0 hk0
    rw [hkc0, add_zero] at ey
    have hk0' : (k : ℝ) = 0 := by rw [hk0]; norm_num
    have hYg : Y = g := by rw [hY, hk0', zero_mul, zero_add]
    rw [hYg]
    by_cases hz1 : val (ExecFloat.Binary.ofNatBits zw : Binary32) = 1
    · -- `x = 1`: `f = 0`
      have hf0 : val f = 0 := by rw [vF, hz1, sub_self]
      have hg0 : g = 0 := by rw [hgd, hf0]; simp
      rw [hg0, sub_zero, abs_zero, mul_zero]
      -- only `η` is left: `fma(0, p, 0) = 0`
      have hv : val (ExecFloat.Binary.fma f p kc) = 0 := by
        have hg0' : OnGrid (val f * val p + val kc) := by
          rw [hf0, hkc0, zero_mul, add_zero]
          simpa using onGrid_of_int 0 0 (by norm_num) (by norm_num)
        rw [fma_exact fy hg0', hf0, hkc0]
        ring
      rw [hv, abs_zero]
    · have hf24 := hF24 hz1
      rw [← vF] at hf24
      have hlg := lp32_log_ge hfr.1 hfr.2
      have hg : 7 / 10 * |val f| ≤ |g| := by
        rw [hgd, abs_div, abs_of_pos hL0, le_div_iff₀ hL0]
        have := mul_le_mul_of_nonneg_left hL2' (by positivity : (0 : ℝ) ≤ 7 / 10 * |val f|)
        linarith only [hlg, this]
      norm_num [u, η] at ey
      exact lp32_zero_real hf24 hg ep happ hρ0 (by linarith only [hφb.1]) (by norm_num; exact ey)
  · have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
    have hlz := lp32_abs_log_le hzlo hzhi
    have hgl : |g| ≤ 5131 / 10000 * lam := by
      rw [hgd, hlamd, vF, add_sub_cancel, abs_div, abs_of_pos hL0, ← mul_div_assoc,
        div_le_div_iff_of_pos_right hL0]
      linarith only [hlz, hl2]
    have hK : lam ≤ |(k : ℝ)| * lam := le_mul_of_one_le_left (by linarith only [hlam1]) hk1
    norm_num [u, η] at ey
    exact lp32_k_real hK hlam1 hgl hY
      (by rw [abs_mul, abs_of_pos (by linarith only [hlam1] : (0 : ℝ) < lam)])
      (abs_le.2 ⟨by linarith only [hfr.1], by linarith only [hfr.2]⟩) ep happ hρ0
      (by linarith only [hφb.1]) ekc (by norm_num; exact ey)

end Mathri.Log2
