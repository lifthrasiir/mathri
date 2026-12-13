/-
The reduction of the binary32 `atan` core in a rounding mode `m` (`Mathri.Atan.atKM`): for a
finite binary64 `q` in `[0, 1]`,

    s = q·64 + SH  is  SH + i  with  i = ⌊64q⌋ or ⌈64q⌉, 0 ≤ i ≤ 64
    t = (s - SH)·2^-6  is exactly  i/64

so `|q - i/64| ≤ 1/64` (`1/128` in round-to-nearest), `i = 0` at `q = 0`, and the low bits of the
word of `s` are `i`. `q - t` is no longer exact: the kernel rounds it as any other operation.
-/
module

public import Mathri.Atan.F32.Red
public import Mathri.Atan.F32.AnyMode.Fn
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- `64·q` is exact. -/
private theorem at_mul64M (m : Mode) {q : Binary64} (hq : Fin64 q) (h0 : 0 ≤ val q) (h1 : val q ≤ 1) :
    Fin64 (mul64M m q (f64w w64)) ∧ val (mul64M m q (f64w w64)) = 64 * val q := by
  obtain ⟨h64f, h64v⟩ := w64_spec
  have hg : OnGrid (val q * val (f64w w64)) := by
    obtain ⟨mm, e, hX, hm, he⟩ := onGrid_val hq
    refine ⟨mm, e + 6, ?_, hm, by omega⟩
    rw [h64v, hX, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
  obtain ⟨f, v⟩ := mulM_exact m hq h64f (by
    rw [h64v, abs_of_nonneg (by linarith), big1023]; norm_num; linarith) hg
  exact ⟨f, by rw [v, h64v, mul_comm]⟩

set_option maxHeartbeats 1000000 in
/-- **The reduction in any mode.** -/
theorem at_redM (m : Mode) {q : Binary64} (hq : Fin64 q) (h0 : 0 ≤ val q) (h1 : val q ≤ 1) :
    ∃ i : ℕ, i ≤ 64 ∧
      Fin64 (mul64M m (sub64M m (add64M m (mul64M m q (f64w w64)) (f64w wSH)) (f64w wSH))
        (f64w wI64)) ∧
      val (mul64M m (sub64M m (add64M m (mul64M m q (f64w w64)) (f64w wSH)) (f64w wSH))
        (f64w wI64)) = i / 64 ∧
      |val q - i / 64| ≤ 1 / 64 ∧ (val q = 0 → i = 0) ∧
      ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
        (add64M m (mul64M m q (f64w w64)) (f64w wSH)))).setWidth 32).toNat % 128 = i := by
  set X := val q with hXd
  obtain ⟨hmf, hmv⟩ := at_mul64M m hq h0 h1
  obtain ⟨hSf, hSv⟩ := wSH_spec
  obtain ⟨hIf, hIv⟩ := wI64_spec
  set SH : ℝ := 6755399441055744 with hSHd
  set s := add64M m (mul64M m q (f64w w64)) (f64w wSH) with hs
  obtain ⟨hsf, hsv⟩ := addM_spec m hmf hSf (by
    rw [hmv, hSv, abs_of_nonneg (by rw [hSHd]; linarith), big1023]; norm_num; linarith)
  rw [hmv, hSv] at hsv
  -- `s` between the integers around `64X + SH`
  set k0 : ℤ := ⌊64 * X⌋ with hk0
  have hk0a : (k0 : ℝ) ≤ 64 * X := Int.floor_le _
  have hk0b : 64 * X < k0 + 1 := Int.lt_floor_add_one _
  have gi : ∀ j : ℤ, 0 ≤ j → j ≤ 65 → OnGrid (SH + j) := fun j hj0 hj1 => by
    refine ⟨6755399441055744 + j, 0, ?_, ?_, by norm_num⟩
    · rw [hSHd]; push_cast; ring
    · rw [abs_lt]; constructor <;> omega
  have hk0lo : 0 ≤ k0 := by
    have : (-1 : ℝ) < k0 := by linarith
    have : (-1 : ℤ) < k0 := by exact_mod_cast this
    omega
  have hk0hi : k0 ≤ 64 := by
    have : (k0 : ℝ) < 65 := by linarith
    have : k0 < (65 : ℤ) := by exact_mod_cast this
    omega
  obtain ⟨hb1, hb2⟩ :=
    roundAtM_between m (gi k0 hk0lo (by omega)) (gi (k0 + 1) (by omega) (by omega))
    (show SH + (k0 : ℝ) ≤ 64 * X + SH by linarith)
    (show 64 * X + SH ≤ SH + ((k0 + 1 : ℤ) : ℝ) by push_cast; linarith)
  obtain ⟨hr1, hr2⟩ :=
    roundAtM_between m (gi 0 le_rfl (by norm_num)) (gi 64 (by norm_num) (by norm_num))
    (show SH + ((0 : ℤ) : ℝ) ≤ 64 * X + SH by push_cast; linarith)
    (show 64 * X + SH ≤ SH + ((64 : ℤ) : ℝ) by push_cast; linarith)
  rw [← hsv] at hb1 hb2 hr1 hr2
  push_cast at hb1 hb2 hr1 hr2
  -- `s` is an integer
  have hsbig : (2 : ℝ) ^ (52 : ℤ) ≤ |val s| := by
    have h52 : (2 : ℝ) ^ (52 : ℤ) = 4503599627370496 := by norm_num
    rw [h52, abs_of_nonneg (by rw [hSHd] at hr1; linarith)]
    rw [hSHd] at hr1; linarith
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val hsf) 52 hsbig
  rw [show (52 : ℤ) - 52 = 0 by norm_num, zpow_zero, mul_one] at hn
  set k : ℤ := n - 6755399441055744 with hkd
  have hsk : val s = SH + k := by rw [hn, hkd, hSHd]; push_cast; ring
  rw [hsk] at hb1 hb2 hr1 hr2
  have hk1 : 0 ≤ k := by
    have : (0 : ℝ) ≤ k := by linarith
    exact_mod_cast this
  have hk2 : k ≤ 64 := by
    have : (k : ℝ) ≤ 64 := by linarith
    exact_mod_cast this
  have hkX : |64 * X - k| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  -- `q = 0` gives `s = SH`
  have hz : X = 0 → k = 0 := by
    intro hX0
    have : val s = SH := by
      rw [hsv, ← hXd, hX0, mul_zero, zero_add]
      have := roundAtM_of_onGrid m (gi 0 le_rfl (by norm_num))
      push_cast at this; rwa [add_zero] at this
    rw [hsk] at this
    have : (k : ℝ) = 0 := by linarith
    exact_mod_cast this
  -- s - SH = k, exactly
  have hkd' : val s - val (f64w wSH) = k := by rw [hsk, hSv, hSHd]; ring
  obtain ⟨hkdf, hkdv⟩ := subM_exact m hsf hSf (by
    rw [hkd', big1023, abs_le]
    have : (0 : ℝ) ≤ k := by exact_mod_cast hk1
    have : (k : ℝ) ≤ 64 := by exact_mod_cast hk2
    constructor <;> norm_num <;> linarith)
    (by rw [hkd']; exact onGrid_int k (by rw [abs_lt]; constructor <;> omega))
  rw [hkd'] at hkdv
  -- t = k/64, exactly
  obtain ⟨htf, htv⟩ := mulM_exact m hkdf hIf (by
    rw [hkdv, hIv, big1023]
    have : (0 : ℝ) ≤ k := by exact_mod_cast hk1
    have : (k : ℝ) ≤ 64 := by exact_mod_cast hk2
    rw [abs_of_nonneg (by positivity)]; norm_num; linarith)
    (by
      rw [hkdv, hIv]
      exact ⟨k, -6, by norm_num, by rw [abs_lt]; constructor <;> omega, by norm_num⟩)
  rw [hkdv, hIv] at htv
  -- the low bits of s
  have hbits := toNatBits_mod_normal s hsf (6755399441055744 + k) 0
    (by rw [hsk, hSHd]; push_cast; ring) (by omega) (by omega) (by norm_num)
  have hw : ExecFloat.Binary.toNatBits s < 2 ^ 64 :=
    (ExecFloat.Binary.toModel _).toNatBits_lt_two_pow
  have e : (k.toNat : ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg hk1
  refine ⟨k.toNat, by omega, htf, ?_, ?_, ?_, ?_⟩
  · rw [htv, e]; ring
  · rw [e, show X - k / 64 = (64 * X - k) / 64 by ring, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 64)]
    linarith
  · intro hX0; have := hz hX0; omega
  · rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
      Nat.mod_mod_of_dvd _ (by norm_num : 128 ∣ 2 ^ 32)]
    omega

end Mathri.Atan
