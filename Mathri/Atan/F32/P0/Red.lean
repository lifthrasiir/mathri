/-
The reduction of the binary32 `atan` core with FMA (`Mathri.Atan.atKFmaM`) in a rounding mode `m`:
for a finite binary64 `q` in `[0, 1]`,

    s = fma(q, 64, SH)  is  SH + i  with  i = ⌊64q⌋ or ⌈64q⌉, 0 ≤ i ≤ 64
    t = (s - SH)·2^-6   is exactly  i/64

as `Mathri.Atan.at_redM` has it for `s = RM(RM(64q) + SH)`: `64q` is exact, so both `s` are the
rounding in `m` of `64q + SH` (`at_redS`). `atFmaM_spec`: an FMA in the mode `m` is the rounding
of its exact result.
-/
module

public import Mathri.Atan.F32.Red
public import Mathri.F64.Mode
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- An FMA in the mode `m` up to `2^1023`: finite, the rounding in `m` of `a·b + c`. -/
theorem atFmaM_spec (m : Mode) {a b c : Binary64} (ha : Fin64 a) (hb : Fin64 b) (hc : Fin64 c)
    (hr : |val a * val b + val c| ≤ 2 ^ (1023 : ℤ)) :
    Fin64 (fma64M m a b c) ∧
      val (fma64M m a b c) = Model.roundAt fmt (val a * val b + val c) m := by
  unfold Fin64 val ExecFloat.Binary.isFinite ExecFloat.Binary.toReal fma64M
  rw [ExecFloat.Binary.toModel_fma]
  exact Model.fma_finite_roundAt fmt_ieee ha hb hc (hr.trans big_le_posMax)

set_option maxHeartbeats 1000000 in
/-- The reduction from any `s` that is the rounding in `m` of `64q + SH`. -/
private theorem at_redS (m : Mode) {q s : Binary64} (h0 : 0 ≤ val q) (h1 : val q ≤ 1) (hsf : Fin64 s)
    (hsv : val s = Model.roundAt fmt (64 * val q + 6755399441055744) m) :
    ∃ i : ℕ, i ≤ 64 ∧
      Fin64 (mul64M m (sub64M m s (f64w wSH)) (f64w wI64)) ∧
      val (mul64M m (sub64M m s (f64w wSH)) (f64w wI64)) = i / 64 ∧
      |val q - i / 64| ≤ 1 / 64 ∧ (val q = 0 → i = 0) ∧
      ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)).setWidth 32).toNat % 128 = i := by
  set X := val q with hXd
  obtain ⟨hSf, hSv⟩ := wSH_spec
  obtain ⟨hIf, hIv⟩ := wI64_spec
  set SH : ℝ := 6755399441055744 with hSHd
  -- `s` between the integers around `64X + SH`
  set k0 : ℤ := ⌊64 * X⌋ with hk0
  have hk0a : (k0 : ℝ) ≤ 64 * X := Int.floor_le _
  have hk0b : 64 * X < k0 + 1 := Int.lt_floor_add_one _
  have gi : ∀ j : ℤ, 0 ≤ j → j ≤ 65 → OnGrid (SH + j) := fun j hj0 hj1 => by
    refine ⟨6755399441055744 + j, 0, ?_, ?_, by norm_num⟩
    · rw [hSHd]; push_cast; ring
    · rw [abs_lt]; constructor <;> omega
  have hk0lo : 0 ≤ k0 := by
    have : (-1 : ℝ) < k0 := by linarith only [h0, hk0b]
    have : (-1 : ℤ) < k0 := by exact_mod_cast this
    omega
  have hk0hi : k0 ≤ 64 := by
    have : (k0 : ℝ) < 65 := by linarith only [h1, hk0a]
    have : k0 < (65 : ℤ) := by exact_mod_cast this
    omega
  obtain ⟨hb1, hb2⟩ :=
    roundAtM_between m (gi k0 hk0lo (by omega)) (gi (k0 + 1) (by omega) (by omega))
    (show SH + (k0 : ℝ) ≤ 64 * X + SH by linarith only [hk0a])
    (show 64 * X + SH ≤ SH + ((k0 + 1 : ℤ) : ℝ) by push_cast; linarith only [hk0b])
  obtain ⟨hr1, hr2⟩ :=
    roundAtM_between m (gi 0 le_rfl (by norm_num)) (gi 64 (by norm_num) (by norm_num))
    (show SH + ((0 : ℤ) : ℝ) ≤ 64 * X + SH by push_cast; linarith only [h0])
    (show 64 * X + SH ≤ SH + ((64 : ℤ) : ℝ) by push_cast; linarith only [h1])
  rw [← hsv] at hb1 hb2 hr1 hr2
  push_cast at hb1 hb2 hr1 hr2
  -- `s` is an integer
  have hsbig : (2 : ℝ) ^ (52 : ℤ) ≤ |val s| := by
    have h52 : (2 : ℝ) ^ (52 : ℤ) = 4503599627370496 := by norm_num
    rw [h52, abs_of_nonneg (by rw [hSHd] at hr1; linarith only [hr1])]
    rw [hSHd] at hr1; linarith only [hr1]
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val hsf) 52 hsbig
  rw [show (52 : ℤ) - 52 = 0 by norm_num, zpow_zero, mul_one] at hn
  set k : ℤ := n - 6755399441055744 with hkd
  have hsk : val s = SH + k := by rw [hn, hkd, hSHd]; push_cast; ring
  rw [hsk] at hb1 hb2 hr1 hr2
  have hk1 : 0 ≤ k := by
    have : (0 : ℝ) ≤ k := by linarith only [hr1]
    exact_mod_cast this
  have hk2 : k ≤ 64 := by
    have : (k : ℝ) ≤ 64 := by linarith only [hr2]
    exact_mod_cast this
  have hkX : |64 * X - k| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [hk0a, hb2, hk0b, hb1]
  -- `q = 0` gives `s = SH`
  have hz : X = 0 → k = 0 := by
    intro hX0
    have : val s = SH := by
      rw [hsv, hX0, mul_zero, zero_add]
      have := roundAtM_of_onGrid m (gi 0 le_rfl (by norm_num))
      push_cast at this; rwa [add_zero] at this
    rw [hsk] at this
    have : (k : ℝ) = 0 := by linarith only [this]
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
    rw [abs_of_nonneg (by positivity)]; norm_num; linarith only [this])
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
    linarith only [hkX]
  · intro hX0; have := hz hX0; omega
  · rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
      Nat.mod_mod_of_dvd _ (by norm_num : 128 ∣ 2 ^ 32)]
    omega

/-- **The reduction with FMA in any mode**: `s = fma(q, 64, SH)`. -/
theorem at_redFmaM (m : Mode) {q : Binary64} (hq : Fin64 q) (h0 : 0 ≤ val q) (h1 : val q ≤ 1) :
    ∃ i : ℕ, i ≤ 64 ∧
      Fin64 (mul64M m (sub64M m (fma64M m q (f64w w64) (f64w wSH)) (f64w wSH)) (f64w wI64)) ∧
      val (mul64M m (sub64M m (fma64M m q (f64w w64) (f64w wSH)) (f64w wSH)) (f64w wI64)) =
        i / 64 ∧
      |val q - i / 64| ≤ 1 / 64 ∧ (val q = 0 → i = 0) ∧
      ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
        (fma64M m q (f64w w64) (f64w wSH)))).setWidth 32).toNat % 128 = i := by
  obtain ⟨h64f, h64v⟩ := w64_spec
  obtain ⟨hSf, hSv⟩ := wSH_spec
  obtain ⟨hsf, hsv⟩ := atFmaM_spec m hq h64f hSf (by
    rw [h64v, hSv, abs_of_nonneg (by nlinarith), big1023]; norm_num; linarith only [h1])
  rw [h64v, hSv, mul_comm] at hsv
  exact at_redS m h0 h1 hsf hsv

end Mathri.Atan
