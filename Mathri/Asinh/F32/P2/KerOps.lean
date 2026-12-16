/-
Binary32 steps of the kernel of `asinhf_p2`, `acoshf_p2` and `atanhf_p2` (`Mathri.Asinh.a2Ker`):

* `a2_lo2`: the low part `lo2 = fma(-w, c, lo + c)`, `c = RN(m1·R)`, `m1 ≈ V`, against
  `lo + V·R·(1 - w)`;
* `a2_kk`, `a2_kf`, `a2Sc_spec`: the exponent field, `K` as a binary32, and `2^(128 - kk)`.
-/
module

public import Mathri.Asinh.F32.P2.Fn
import Mathri.F32.EFT
import Mathri.Log2.F32.P1.Red

@[expose] public section

namespace Mathri.Asinh

open Mathri.F32 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The low part: `lo2 = fma(-w, c, lo + c)`, `c = m1·R`, `m1 ≈ V`, is within
`2u·|lo| + 2^-43` of `lo + V·R·(1 - w)`. -/
theorem a2_lo2 {lo w m1 r : Binary32} (flo : Fin32 lo) (fw : Fin32 w) (fm1 : Fin32 m1)
    (fr : Fin32 r) (hlo : |val lo| ≤ 1 / 64) (hw : |val w| ≤ 5 / 256) (hr : |val r| ≤ 3 / 2)
    {V : ℝ} (hV : |V| ≤ 1 / 2 ^ 22) (hcs : |V * val r| ≤ 1 / 2 ^ 22)
    (hm1 : |val m1 - V| ≤ 1 / 2 ^ 24 * |V| + 1 / 2 ^ 150) :
    Fin32 (ExecFloat.Binary.fma (-w) (m1 * r) (lo + m1 * r)) ∧
      |val (ExecFloat.Binary.fma (-w) (m1 * r) (lo + m1 * r)) -
        (val lo + V * val r * (1 - val w))| ≤ 2 / 2 ^ 24 * |val lo| + 1 / 2 ^ 43 := by
  have hr0 := abs_nonneg (val r)
  -- `m1·R`
  have hmr : |(val m1 - V) * val r| ≤ (1 / 2 ^ 24 * (1 / 2 ^ 22) + 1 / 2 ^ 150) * (3 / 2) := by
    rw [abs_mul]
    refine mul_le_mul ?_ hr (abs_nonneg _) (by positivity)
    have := mul_le_mul_of_nonneg_left hV (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 24)
    linarith only [this, hm1]
  have hp : |val m1 * val r| ≤ 1 / 2 ^ 21 := by
    have e : val m1 * val r = V * val r + (val m1 - V) * val r := by ring
    rw [e]; have := abs_add_le (V * val r) ((val m1 - V) * val r)
    linarith only [this, hcs, hmr]
  have fc : Fin32 (m1 * r) := mul_fin fm1 fr (big32 (by linarith only [hp]))
  have ec : |val (m1 * r) - val m1 * val r| ≤ 1 / 2 ^ 24 * |val m1 * val r| + 1 / 2 ^ 150 := by
    have := mul_err fc; rwa [uη32] at this
  set c := m1 * r
  have ecs : |val c - V * val r| ≤ 1 / 2 ^ 44 := by
    have e : val c - V * val r = (val c - val m1 * val r) + (val m1 - V) * val r := by ring
    rw [e]; have := abs_add_le (val c - val m1 * val r) ((val m1 - V) * val r)
    have h2 := mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 24)
    linarith only [this, ec, hmr, h2]
  have hcb : |val c| ≤ 1 / 2 ^ 22 + 1 / 2 ^ 44 := by
    have := abs_sub_abs_le_abs_sub (val c) (V * val r); linarith only [this, ecs, hcs]
  -- `lo + c`
  have hlc : |val lo + val c| ≤ |val lo| + (1 / 2 ^ 22 + 1 / 2 ^ 44) := by
    have := abs_add_le (val lo) (val c); linarith only [this, hcb]
  have fa : Fin32 (lo + c) := add_fin flo fc (big32 (by linarith only [hlc, hlo]))
  have ea : |val (lo + c) - (val lo + val c)| ≤ 1 / 2 ^ 24 * |val lo + val c| + 1 / 2 ^ 150 := by
    rw [add_val fa]; have := round_err (val lo + val c); rwa [uη32] at this
  have hab : |val (lo + c)| ≤ (|val lo| + (1 / 2 ^ 22 + 1 / 2 ^ 44)) * (1 + 1 / 2 ^ 24) +
      1 / 2 ^ 150 := by
    have := abs_sub_abs_le_abs_sub (val (lo + c)) (val lo + val c)
    have h2 := mul_le_mul_of_nonneg_left hlc (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 24)
    linarith only [this, ea, h2, hlc]
  -- `lo2`
  have fnw := neg_fin fw
  have vnw := val_neg fw
  have hwc : |val w * val c| ≤ 5 / 256 * (1 / 2 ^ 22 + 1 / 2 ^ 44) := by
    rw [abs_mul]; exact mul_le_mul hw hcb (abs_nonneg _) (by norm_num)
  have hX : |val (-w) * val c + val (lo + c)| ≤ |val w * val c| + |val (lo + c)| := by
    rw [vnw, neg_mul]
    have := abs_add_le (-(val w * val c)) (val (lo + c)); rwa [abs_neg] at this
  obtain ⟨fl2, el2, -⟩ := fma_step32 fnw fc fa (B := 1) (by
    linarith only [hX, hwc, hab, hlo, abs_nonneg (val lo)]) (by norm_num)
  refine ⟨fl2, ?_⟩
  rw [vnw] at el2 hX
  have e : val (ExecFloat.Binary.fma (-w) c (lo + c)) - (val lo + V * val r * (1 - val w)) =
      (val (ExecFloat.Binary.fma (-w) c (lo + c)) - (-val w * val c + val (lo + c))) +
        (val (lo + c) - (val lo + val c)) + (val c - V * val r) * (1 - val w) := by ring
  rw [e]
  have a1 := abs_add_le ((val (ExecFloat.Binary.fma (-w) c (lo + c)) -
    (-val w * val c + val (lo + c))) + (val (lo + c) - (val lo + val c)))
    ((val c - V * val r) * (1 - val w))
  have a2 := abs_add_le (val (ExecFloat.Binary.fma (-w) c (lo + c)) -
    (-val w * val c + val (lo + c))) (val (lo + c) - (val lo + val c))
  have a3 : |(val c - V * val r) * (1 - val w)| ≤ 1 / 2 ^ 44 * (1 + 5 / 256) := by
    rw [abs_mul]
    have : |1 - val w| ≤ 1 + 5 / 256 := by
      have := abs_sub (1 : ℝ) (val w); rw [abs_one] at this; linarith only [this, hw]
    exact mul_le_mul ecs this (abs_nonneg _) (by norm_num)
  have m1' := mul_le_mul_of_nonneg_left hX (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 24)
  have m2 := mul_le_mul_of_nonneg_left hlc (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 24)
  have m3 := mul_le_mul_of_nonneg_left hab (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 24)
  have m4 := mul_le_mul_of_nonneg_left hwc (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 24)
  have hl0 := abs_nonneg (val lo)
  have hlo' : 1 / 2 ^ 24 * (|val lo| * (1 / 2 ^ 24)) ≤ 1 / 2 ^ 24 * (1 / 64 * (1 / 2 ^ 24)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlo (by norm_num)) (by norm_num)
  linarith only [a1, a2, a3, el2, ea, m1', m2, m3, m4, hl0, hlo']

/-- The exponent field, for a word below `0x7f800000`. -/
theorem a2_kk (ix : ℕ) (h2 : ix < 0x7f800000) :
    ((BitVec.ofNat 32 ix + wAdd32) >>> 23).toNat = (ix + 0xcc8000) / 2 ^ 23 := by
  have hu : (BitVec.ofNat 32 ix + wAdd32).toNat = ix + 0xcc8000 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show wAdd32.toNat = 0xcc8000 from rfl]; omega
  rw [BitVec.toNat_ushiftRight, hu, Nat.shiftRight_eq_div_pow]

/-- `kk - 128`, exactly, for `kk = q ≤ 512` (`Mathri.Log2` has it for `q ≤ 256`, private). -/
theorem a2_kf {kk : BitVec 32} {q : ℕ} (hq : kk.toNat = q) (hq2 : q ≤ 512) :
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
    have : (q : ℝ) ≤ 512 := by exact_mod_cast hq2
    have h0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have h3 : |(q : ℝ) - 128| ≤ 384 := abs_le.2 ⟨by linarith only [h0], by linarith only [this]⟩
    exact h3.trans (by norm_num)
  have f := sub_fin fc fa hd
  refine ⟨f, ?_⟩
  rw [sub_exact f ?_, hqv, va]
  rw [hqv, va, show (q : ℝ) - 128 = (((q : ℤ) - 128 : ℤ) : ℝ) * 2 ^ (0 : ℤ) by push_cast; ring]
  exact onGrid_of_int _ _ (by rw [abs_lt]; constructor <;> omega) (by norm_num)

set_option maxRecDepth 8000 in
/-- `a2Sc kk = 2^(128 - kk)`. -/
theorem a2Sc_spec {kk : BitVec 32} {q : ℕ} (hq : kk.toNat = q) (h1 : 128 ≤ q) (h2 : q ≤ 254) :
    Fin32 (a2Sc kk) ∧ val (a2Sc kk) = 2 ^ ((128 : ℤ) - q) := by
  have hw : ((0xff#32 - kk) <<< 23).toNat = (255 - q) * 2 ^ 23 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_sub, hq, Nat.shiftLeft_eq,
      show (0xff#32).toNat = 255 from rfl]
    have e : (2 ^ 32 - q + 255) % 2 ^ 32 = 255 - q := by omega
    rw [e]; exact Nat.mod_eq_of_lt (by omega)
  have e : a2Sc kk = (ExecFloat.Binary.ofNatBits ((255 - q) * 2 ^ 23) : Binary32) :=
    congrArg ExecFloat.Binary.ofNatBits hw
  rw [e]
  obtain ⟨f, v⟩ := f32_word (a := (255 - q) * 2 ^ 23) (by omega) (by omega)
  refine ⟨f, ?_⟩
  rw [v]
  unfold Log2.wordAbs32
  have e1 : (255 - q) * 2 ^ 23 % 2 ^ 23 = 0 := Nat.mul_mod_left _ _
  have e2 : (255 - q) * 2 ^ 23 / 2 ^ 23 = 255 - q := Nat.mul_div_cancel _ (by norm_num)
  rw [e1, e2, Nat.cast_sub (by omega)]
  push_cast
  rw [show (8388608 : ℝ) = 2 ^ (23 : ℤ) by norm_num, ← zpow_add₀ (by norm_num),
    show (23 : ℤ) + (255 - (q : ℤ) - 150) = 128 - q by ring]

end Mathri.Asinh
