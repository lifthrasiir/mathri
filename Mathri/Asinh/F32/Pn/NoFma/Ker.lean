/-
The FMA-free log kernel of the binary32 `asinhf_pN`, `acoshf_pN` and `atanhf_pN`
(`Mathri.Asinh.ahKerN`): `logf_pN`'s FMA-free fast path (`Mathri.Log2.lpn32Fast_spec`) with `kf`
read off the word `kk + 0x4b000000 + n`, as in `Mathri.Asinh.ahKer_spec`, so that the kernel gives
`log(v·2^n)`, `n ∈ {0, 1}`, within `kerRelN φ = 1.07(φ + 2^-21) + 3·2^-21` relatively
(`ahKerN_spec`): the two roundings that the FMA saved cost `2^-21`.
-/
module

public import Mathri.Asinh.F32.Pn.NoFma.Fn
public import Mathri.Log2.F32.NoFma.PnKernel
import Mathri.Asinh.F32.Pn.Ker
import Mathri.Log2.F32.NoFma.PnErr
import Mathri.Log2.F32.P1.Red
import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Asinh

open Mathri.F32 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The relative bound of the FMA-free kernel, from the fit `φ` of an instance. -/
noncomputable def kerRelN (φ : ℚ) : ℝ := 107 / 100 * ((φ : ℝ) + 1 / 2 ^ 21) + 3 / 2 ^ 21

/-- `kf = kk + n - 128`, exactly, from the word `kk + 0x4b000000 + n`. -/
private theorem ahn_kf {kk : BitVec 32} {q : ℕ} (hq : kk.toNat = q) (hq2 : q ≤ 256) {n : ℕ}
    (hn : n ≤ 1) :
    Fin32 ((ExecFloat.Binary.ofNatBits (kk + adjW n).toNat : Binary32) - d32 ahMag) ∧
      val ((ExecFloat.Binary.ofNatBits (kk + adjW n).toNat : Binary32) - d32 ahMag) =
        (q : ℝ) + n - 128 := by
  have hw : (kk + adjW n).toNat = 0x4b000000 + (q + n) := by
    rw [BitVec.toNat_add, hq, adjW, BitVec.toNat_ofNat]
    omega
  rw [hw]
  obtain ⟨fa, va⟩ := f32_word (a := 0x4b000000 + (q + n)) (by omega) (by omega)
  have hv : wordAbs32 (0x4b000000 + (q + n)) = 2 ^ 23 + ((q + n : ℕ) : ℝ) := by
    unfold wordAbs32
    have e1 : (0x4b000000 + (q + n)) % 2 ^ 23 = q + n := by omega
    have e2 : (0x4b000000 + (q + n)) / 2 ^ 23 = 150 := by omega
    rw [e1, e2]
    push_cast
    norm_num
  rw [hv] at va
  obtain ⟨fm, vm⟩ := F32.of_decodes (w := ahMag) (q := 2 ^ 23 + 128) (by decide +kernel)
  push_cast at vm
  have hqr : ((q + n : ℕ) : ℝ) ≤ 257 := by exact_mod_cast (show q + n ≤ 257 by omega)
  have hd : |val (ExecFloat.Binary.ofNatBits (0x4b000000 + (q + n)) : Binary32) - val (d32 ahMag)| ≤
      2 ^ (127 : ℤ) := by
    rw [va, vm]
    have h0 : (0 : ℝ) ≤ ((q + n : ℕ) : ℝ) := Nat.cast_nonneg _
    push_cast at hqr h0 ⊢
    rw [abs_le]; constructor <;> norm_num <;> linarith only [hqr, h0]
  have f := sub_fin fa fm hd
  refine ⟨f, ?_⟩
  have e : (2 : ℝ) ^ 23 + ((q + n : ℕ) : ℝ) - (2 ^ 23 + 128) =
      (((q : ℤ) + n - 128 : ℤ) : ℝ) * 2 ^ (0 : ℤ) := by push_cast; ring
  rw [sub_exact f ?_, va, vm]
  · push_cast; ring
  · rw [va, vm, e]
    exact onGrid_of_int _ _ (by rw [abs_lt]; constructor <;> omega) (by norm_num)

/-- The range of `z`. -/
private theorem ahn_zrange {zw : ℕ} (h1 : wOff32 ≤ zw) (h2 : zw ≤ wOff32 + 2 ^ 23) :
    359 / 512 ≤ wordAbs32 zw ∧ wordAbs32 zw ≤ 359 / 256 := by
  have a : wordAbs32 wOff32 = 359 / 512 := by norm_num [wordAbs32, wOff32]
  have b : wordAbs32 (wOff32 + 2 ^ 23) = 359 / 256 := by norm_num [wordAbs32, wOff32]
  exact ⟨a ▸ wordAbs32_le h1, b ▸ wordAbs32_le h2⟩

/-- `kc = RN(k·C)`: `0` at `k = 0`, within `1.6u·|k|·λ + η` of `k·λ` in general. -/
private theorem ahn_kc {kf c : Binary32} {k : ℤ} {ch lam : ℝ} (fk : Fin32 kf) (fc : Fin32 c)
    (vk : val kf = k) (vc : val c = ch) (hk : |(k : ℝ)| ≤ 256) (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 3 / 2) (hch : |ch - lam| ≤ lam / 2 ^ 25) :
    Fin32 (kf * c) ∧ (k = 0 → val (kf * c) = 0) ∧
      |val (kf * c) - k * lam| ≤ 16 / 10 / 2 ^ 24 * (|(k : ℝ)| * lam) + 1 / 2 ^ 150 := by
  have hchb : |ch| ≤ lam * (1 + 1 / 2 ^ 25) := by
    have := abs_sub_abs_le_abs_sub ch lam
    rw [abs_of_pos hlam0] at this; linarith only [this, hch]
  have hp : |val kf * val c| ≤ 2 ^ (127 : ℤ) := by
    rw [vk, vc, abs_mul]
    have := mul_le_mul hk hchb (abs_nonneg _) (by norm_num)
    have h2 : (256 : ℝ) * (lam * (1 + 1 / 2 ^ 25)) ≤ 2 ^ (127 : ℤ) := by
      have : lam * (1 + 1 / 2 ^ 25) ≤ 3 / 2 * (1 + 1 / 2 ^ 25) :=
        mul_le_mul_of_nonneg_right hlam1 (by norm_num)
      have h3 : (256 : ℝ) * (3 / 2 * (1 + 1 / 2 ^ 25)) ≤ 2 ^ (127 : ℤ) := by norm_num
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

/-- `|RN(f·p) + kc| ≤ 403`. -/
private theorem ahn_sum {t kc lam : ℝ} {k : ℤ} (ht : |t| ≤ 3) (hkb : |(k : ℝ)| ≤ 256)
    (hlam1 : 69 / 100 ≤ lam) (hlam2 : lam ≤ 3 / 2)
    (ekc : |kc - k * lam| ≤ 16 / 10 / 2 ^ 24 * (|(k : ℝ)| * lam) + 1 / 2 ^ 150) :
    |t + kc| ≤ 403 := by
  have h2 : |kc| ≤ 400 := by
    have := abs_sub_abs_le_abs_sub kc (k * lam)
    have hm := mul_le_mul hkb hlam2 (by linarith only [hlam1]) (by norm_num)
    have h3 : |(k : ℝ) * lam| ≤ 256 * (3 / 2) := by
      rw [abs_mul, abs_of_pos (by linarith only [hlam1] : (0 : ℝ) < lam)]; exact hm
    have h4 : 16 / 10 / 2 ^ 24 * (|(k : ℝ)| * lam) ≤ 16 / 10 / 2 ^ 24 * (256 * (3 / 2)) :=
      mul_le_mul_of_nonneg_left hm (by norm_num)
    linarith only [this, ekc, h3, h4]
  have := abs_add_le t kc
  linarith only [this, ht, h2]

/-- The fit of an instance leaves room: `φ + 2^-21 ≤ 1/10`. -/
private theorem ahn_phi {P : LP32Words} {ch : ℚ} {cs : List ℚ} {φ : ℚ} {N M : ℕ}
    (hI : LPN32Inst false P ch cs φ N M) : (φ : ℝ) + 1 / 2 ^ 21 ≤ 1 / 10 := by
  have hb : ((107 / 100 * (φ + 1 / 2 ^ 21) + 3 / 2 ^ 21 : ℚ) : ℝ) ≤ ((2 ^ N / 2 ^ 24 : ℚ) : ℝ) :=
    Rat.cast_le.mpr hI.bound
  push_cast at hb
  have h19 : (2 : ℝ) ^ N ≤ 2 ^ 19 := pow_le_pow_right₀ (by norm_num) hI.hN
  have hφ0 : (0 : ℝ) ≤ φ := by exact_mod_cast hI.base.phi0
  nlinarith only [hb, h19, hφ0]

set_option maxHeartbeats 1000000 in
/-- **The kernel**: within `kerRelN φ` of `log(v·2^n)`, relatively, on every positive normal `v`
and `n ≤ 1`. -/
theorem ahKerN_spec {P : LP32Words} {ch : ℚ} {cs : List ℚ} {φ : ℚ} {N M : ℕ}
    (hI : LPN32Inst false P ch cs φ N M) {v : Binary32}
    (h1 : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits v) (h2 : ExecFloat.Binary.toNatBits v < 0x7f800000)
    {n : ℕ} (hn : n ≤ 1) :
    Fin32 (ahKerN P v (adjW n)) ∧
      |val (ahKerN P v (adjW n)) - (Real.log (val v) + n * Real.log 2)| ≤
        kerRelN φ * |Real.log (val v) + n * Real.log 2| := by
  have hdec := hI.base.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨fCH, vCH⟩ := F32.of_decodes hdec.1
  have hL : baseL false = 1 := by simp [baseL]
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  set lam := Real.log 2 with hlamd
  have hlam1 : 69 / 100 ≤ lam := by rw [hlamd]; linarith only [hl2]
  have hlam2 : lam ≤ 3 / 2 := by rw [hlamd]; linarith only [hl2']
  have hbase : |(ch : ℝ) - lam| ≤ lam / 2 ^ 25 := by
    have := hI.base.base; rw [hL, div_one] at this; exact this
  -- the reduction
  obtain ⟨-, hxv⟩ := f32_self h1 h2
  obtain ⟨q, j, zw, hq2, hq3, hj, hz1, hz2, hkk, -, hzw, hzx⟩ :=
    lq32_red_word (ExecFloat.Binary.toNatBits v) h1 h2
  rw [← hxv] at hzx
  unfold ahKerN
  simp only []
  rw [hzw]
  have hoff : wOff32 = 1060339712 := rfl
  obtain ⟨fZ, vZ⟩ := f32_word (a := zw) (by omega) (by omega)
  obtain ⟨hzlo, hzhi⟩ := ahn_zrange (zw := zw) (by omega) (by omega)
  set z := wordAbs32 zw with hzd
  rw [← vZ] at hzlo hzhi
  -- `k`
  obtain ⟨hkf, hkv0⟩ := ahn_kf hkk hq3 hn
  set k : ℤ := (q : ℤ) + n - 128 with hkd
  have hkv : val ((ExecFloat.Binary.ofNatBits
      (((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits v) + wAdd32) >>> 23) + adjW n).toNat :
        Binary32) - d32 ahMag) = k := by rw [hkv0, hkd]; push_cast; ring
  have hkb : |(k : ℝ)| ≤ 256 := by
    rw [← Int.cast_abs]
    have : |k| ≤ 256 := by rw [abs_le]; constructor <;> omega
    exact_mod_cast this
  set kf := (ExecFloat.Binary.ofNatBits
      (((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits v) + wAdd32) >>> 23) + adjW n).toNat :
        Binary32) - d32 ahMag
  obtain ⟨fkc, vkc0, ekc⟩ := ahn_kc hkf fCH hkv vCH hkb (by linarith only [hlam1]) hlam2 hbase
  set kc := kf * d32 P.wCH
  -- `f`
  obtain ⟨fF, vF, hF24⟩ := ah_f fZ (by linarith only [hzlo]) (by linarith only [hzhi])
  set f := ExecFloat.Binary.ofNatBits zw - d32 Log2.wOne32
  have hfr : -(153 / 512) ≤ val f ∧ val f ≤ 103 / 256 :=
    ⟨by rw [vF]; linarith only [hzlo], by rw [vF]; linarith only [hzhi]⟩
  have hfb : |val f| ≤ 41 / 100 :=
    abs_le.2 ⟨by linarith only [hfr.1], by linarith only [hfr.2]⟩
  -- `P(f)`
  obtain ⟨fp, ep, bp⟩ := lpn32Horn_spec fF hfb P.cs cs hI.base.ne hdec.2
  set p := lpn32Horn f P.cs
  have hφ0 : (0 : ℝ) ≤ φ := by exact_mod_cast hI.base.phi0
  have hφb := ahn_phi hI
  have happ := lp32Approx (L := 1) (by norm_num) le_rfl hφ0 (by linarith only [hφb])
    (cs := cs.map (fun q : ℚ => (q : ℝ))) (by have := hI.base.poly; rwa [hL] at this)
    (w := val f) hfr
  set ρ : ℝ := φ + 1 / 2 ^ 21
  set g := Real.log (1 + val f) / 1 with hgd
  -- `log(v·2^n)`
  have hz0 : (0 : ℝ) < z := by rw [← vZ]; linarith only [hzlo]
  have hY : Real.log (val v) + n * Real.log 2 = k * lam + g := by
    rw [← hzx, hgd, hlamd, vF, vZ, add_sub_cancel,
      Real.log_mul hz0.ne' (zpow_ne_zero _ (by norm_num)), Real.log_zpow, hkd]
    push_cast
    ring
  set Y := Real.log (val v) + n * Real.log 2
  -- `t = RN(f·p)`
  have hpb : |val p| ≤ 4 := by
    have := abs_sub_abs_le_abs_sub (val p) (hornR (cs.map (fun q : ℚ => (q : ℝ))) (val f))
    linarith only [this, ep, bp]
  have hfp : |val f * val p| ≤ 2 := by
    rw [abs_mul]; have := mul_le_mul hfb hpb (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨ft, et⟩ := mul_stepN32 fF fp hfp (by norm_num)
  set t := f * p
  have htb : |val t| ≤ 3 := by
    have := abs_sub_abs_le_abs_sub (val t) (val f * val p)
    linarith only [this, et, hfp]
  -- the result
  obtain ⟨fy, ey⟩ := add_stepN32 ft fkc (ahn_sum htb hkb hlam1 hlam2 ekc) (by norm_num)
  refine ⟨fy, ?_⟩
  show |val (t + kc) - Y| ≤ kerRelN φ * |Y|
  unfold kerRelN
  have hρ0 : 0 ≤ ρ := by positivity
  by_cases hk0 : k = 0
  · have hkc0 := vkc0 hk0
    have hk0' : (k : ℝ) = 0 := by rw [hk0]; norm_num
    have hYg : Y = g := by rw [hY, hk0', zero_mul, zero_add]
    rw [hYg]
    -- `t + 0 = t`
    have hy : val (t + kc) = val t := by
      rw [add_val fy, hkc0, add_zero]; exact roundAt_of_onGrid (onGrid_val ft)
    rw [hy]
    by_cases hz1 : val (ExecFloat.Binary.ofNatBits zw : Binary32) = 1
    · have hf0 : val f = 0 := by rw [vF, hz1, sub_self]
      have hg0 : g = 0 := by rw [hgd, hf0]; simp
      rw [hg0, sub_zero, abs_zero, mul_zero]
      rw [(mul0_32 fF fp (by rw [hf0, zero_mul])).2, abs_zero]
    · have hf24 := hF24 hz1
      rw [← vF] at hf24
      have hlg := lp32_log_ge hfr.1 hfr.2
      have hg : 7 / 10 * |val f| ≤ |g| := by rw [hgd, div_one]; exact hlg
      exact lpn32_zero_real hf24 hg ep happ hρ0 hφb et
  · have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
    have hlz := lp32_abs_log_le hzlo hzhi
    have hgl : |g| ≤ 5131 / 10000 * lam := by
      rw [hgd, div_one, vF, add_sub_cancel]
      linarith only [hlz, hl2]
    have hK : lam ≤ |(k : ℝ)| * lam := le_mul_of_one_le_left (by linarith only [hlam1]) hk1
    exact lpn32_k_real hK hlam1 hgl hY
      (by rw [abs_mul, abs_of_pos (by linarith only [hlam1] : (0 : ℝ) < lam)])
      hfb ep happ hρ0 hφb ekc et ey

end Mathri.Asinh
