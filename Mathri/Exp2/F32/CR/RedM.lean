/-
The reduction of the binary32 exponentials and hyperbolics on a table of `N = 2^b` steps, in
binary32 arithmetic and any rounding mode (docs/expf.md). With `B = 1.5·2^(23-b)`,

    s  = x + B   or   s = fma(x, C, B)        s = B + k/N: the word of s ends in k
    kd = s - B                               k/N, exactly

`k/N` is within `1/N` of `x` (or `x·C`), whichever way the mode rounds (`big_round`). From `2^-b` up
`x - k/N` is exact in binary32 (`redAdd_spec`).
-/
module

public import Mathri.F64.Mode
public import Mathri.IR.Mode
import Mathri.F32.Bits
import Mathri.F32.Decode
import Mathri.F32.EFT
import Mathri.F32.Ops
import Mathri.F64.Err

@[expose] public section

namespace Mathri.FastM

open Mathri.IR (Mode)
open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (Fin32 OnGrid)

abbrev f32w (w : Nat) : Binary32 := ExecFloat.Binary.ofNatBits w

/-! ## The operations of binary32 in the mode `m` -/

section
variable (m : Mode) {a b c : Binary32}

theorem addM32_spec (ha : Fin32 a) (hb : Fin32 b) (hr : |F32.val a + F32.val b| ≤ 2 ^ (127 : ℤ)) :
    Fin32 (ExecFloat.Binary.add a b m) ∧ F32.val (ExecFloat.Binary.add a b m) =
      Model.roundAt F32.fmt (F32.val a + F32.val b) m := by
  unfold Fin32 F32.val ExecFloat.Binary.isFinite ExecFloat.Binary.toReal
  rw [ExecFloat.Binary.toModel_add]
  exact Model.add_finite_roundAt F32.fmt_ieee ha hb (hr.trans F32.big_le_posMax)

theorem subM32_spec (ha : Fin32 a) (hb : Fin32 b) (hr : |F32.val a - F32.val b| ≤ 2 ^ (127 : ℤ)) :
    Fin32 (ExecFloat.Binary.sub a b m) ∧ F32.val (ExecFloat.Binary.sub a b m) =
      Model.roundAt F32.fmt (F32.val a - F32.val b) m := by
  unfold Fin32 F32.val ExecFloat.Binary.isFinite ExecFloat.Binary.toReal
  rw [ExecFloat.Binary.toModel_sub]
  exact Model.sub_finite_roundAt F32.fmt_ieee ha hb (hr.trans F32.big_le_posMax)

theorem fmaM32_spec (ha : Fin32 a) (hb : Fin32 b) (hc : Fin32 c)
    (hr : |F32.val a * F32.val b + F32.val c| ≤ 2 ^ (127 : ℤ)) :
    Fin32 (ExecFloat.Binary.fma a b c m) ∧ F32.val (ExecFloat.Binary.fma a b c m) =
      Model.roundAt F32.fmt (F32.val a * F32.val b + F32.val c) m := by
  unfold Fin32 F32.val ExecFloat.Binary.isFinite ExecFloat.Binary.toReal
  rw [ExecFloat.Binary.toModel_fma]
  exact Model.fma_finite_roundAt F32.fmt_ieee ha hb hc (hr.trans F32.big_le_posMax)

end

theorem roundM32_of_onGrid (m : Mode) {x : ℝ} (h : OnGrid x) : Model.roundAt F32.fmt x m = x :=
  Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff x).2 h) m

/-! ## The constant `1.5·2^(23-b)` -/

/-- The word of `1.5·2^(23-b)`. -/
def wBig (b : ℕ) : ℕ := (150 - b) * 2 ^ 23 + 2 ^ 22

theorem big_spec {b : ℕ} (hb : b ≤ 10) :
    Fin32 (f32w (wBig b)) ∧ F32.val (f32w (wBig b)) = 12582912 * (2 : ℝ) ^ (-(b : ℤ)) := by
  have h := F32.val32_ofNatBits_normal false (150 - b) (2 ^ 22) (by omega) (by omega) (by norm_num)
  simp only [Bool.false_eq_true, ite_false, Nat.zero_add, one_mul] at h
  refine ⟨h.1, h.2.trans ?_⟩
  rw [show (((150 - b : ℕ) : ℤ) - 150) = -(b : ℤ) by omega]
  norm_num

/-- The word of a binary32 `(12582912 + k)/2^b`. -/
private theorem word_big {b : ℕ} (hb : b ≤ 10) {s : Binary32} {k : ℤ} (hk1 : -4194304 ≤ k)
    (hk2 : k < 4194304) (hv : F32.val s = (12582912 + k : ℤ) * (2 : ℝ) ^ (-(b : ℤ))) :
    (ExecFloat.Binary.toNatBits s : ℤ) = wBig b + k := by
  have hp : (0 : ℝ) < 2 ^ (-(b : ℤ)) := by positivity
  obtain ⟨F, hF⟩ : ∃ F : ℕ, (F : ℤ) = 4194304 + k := ⟨(4194304 + k).toNat, by omega⟩
  have h := F32.val32_ofNatBits_normal false (150 - b) F (by omega) (by omega) (by omega)
  simp only [Bool.false_eq_true, ite_false, Nat.zero_add, one_mul] at h
  have hF' : ((2 ^ 23 + F : ℕ) : ℝ) = ((12582912 + k : ℤ) : ℝ) := by
    have : ((2 ^ 23 + F : ℕ) : ℤ) = 12582912 + k := by push_cast; omega
    exact_mod_cast this
  have hv' : F32.val s = F32.val (f32w ((150 - b) * 2 ^ 23 + F)) := by
    rw [hv, h.2, hF', show (((150 - b : ℕ) : ℤ) - 150) = -(b : ℤ) by omega]
  have h0 : F32.val (f32w ((150 - b) * 2 ^ 23 + F)) ≠ 0 := by
    rw [← hv', hv]
    have : (0 : ℝ) < ((12582912 + k : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 < 12582912 + k)
    positivity
  have e := Model.eq_of_toReal_eq_of_nonzero (x := ExecFloat.Binary.toModel s)
    (y := ExecFloat.Binary.toModel (f32w ((150 - b) * 2 ^ 23 + F))) hv'
    (fun h => h0 (by rw [← hv']; exact h))
  have e' : ExecFloat.Binary.toNatBits s =
      ExecFloat.Binary.toNatBits (f32w ((150 - b) * 2 ^ 23 + F)) := by
    show (ExecFloat.Binary.toModel s).bits.toNat = (ExecFloat.Binary.toModel _).bits.toNat
    rw [e]
  rw [e', F32.toNatBits_ofNatBits32 _ (by omega)]
  unfold wBig
  push_cast
  omega

/-- **Rounding `z + 1.5·2^(23-b)` in any mode**: `s = B + k/2^b` with `k/2^b` within `2^-b` of `z`
(`k = z·2^b` when that is an integer), and the word of `s` is that of `B` plus `k`. -/
theorem big_round (m : Mode) {b : ℕ} (hb : b ≤ 10) {z : ℝ} (hz : |z| * 2 ^ b ≤ 2097152)
    {s : Binary32} (hs : F32.val s =
      Model.roundAt F32.fmt (z + 12582912 * (2 : ℝ) ^ (-(b : ℤ))) m) :
    ∃ k : ℤ, |k| ≤ 2097153 ∧ |z * 2 ^ b - k| ≤ 1 ∧ (∀ i : ℤ, z * 2 ^ b = i → k = i) ∧
      F32.val s = (12582912 + k : ℤ) * (2 : ℝ) ^ (-(b : ℤ)) ∧
      (ExecFloat.Binary.toNatBits s : ℤ) = wBig b + k := by
  have hN : (0 : ℝ) < 2 ^ b := by positivity
  have hp : (0 : ℝ) < 2 ^ (-(b : ℤ)) := by positivity
  have hpN : (2 : ℝ) ^ b * 2 ^ (-(b : ℤ)) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; simp
  set y := z * 2 ^ b with hy
  have hya : |y| ≤ 2097152 := by rw [hy, abs_mul, abs_of_pos hN]; exact hz
  have hy1 := abs_le.1 hya
  have hzy : z + 12582912 * (2 : ℝ) ^ (-(b : ℤ)) = (12582912 + y) * 2 ^ (-(b : ℤ)) := by
    have : z = y * 2 ^ (-(b : ℤ)) := by rw [hy, mul_assoc, hpN, mul_one]
    rw [add_mul, ← this]; ring
  rw [hzy] at hs
  set k0 : ℤ := ⌊y⌋ with hk0
  have a0 : (k0 : ℝ) ≤ y := Int.floor_le _
  have a1 : y < k0 + 1 := Int.lt_floor_add_one _
  have b0 : -2097153 < k0 := by
    have : (-2097153 : ℝ) < k0 := by linarith only [a1, hy1.1]
    exact_mod_cast this
  have b1 : k0 ≤ 2097152 := by
    have : (k0 : ℝ) ≤ 2097152 := by linarith only [a0, hy1.2]
    exact_mod_cast this
  have g : ∀ j : ℤ, |j| ≤ 2097153 → OnGrid (((12582912 + j : ℤ) : ℝ) * 2 ^ (-(b : ℤ))) := by
    intro j hj
    have := abs_le.1 hj
    exact F32.onGrid_of_int _ _ (by rw [abs_lt]; constructor <;> omega) (by omega)
  have g0 := roundM32_of_onGrid m (g k0 (by rw [abs_le]; constructor <;> omega))
  have g1 := roundM32_of_onGrid m (g (k0 + 1) (by rw [abs_le]; constructor <;> omega))
  have l0 := Model.roundAt_mono F32.fmt (mul_le_mul_of_nonneg_right
    (show ((12582912 + k0 : ℤ) : ℝ) ≤ 12582912 + y by push_cast; linarith only [a0]) hp.le) m
  have l1 := Model.roundAt_mono F32.fmt (mul_le_mul_of_nonneg_right
    (show 12582912 + y ≤ ((12582912 + (k0 + 1) : ℤ) : ℝ) by push_cast; linarith only [a1]) hp.le) m
  rw [g0, ← hs] at l0
  rw [g1, ← hs] at l1
  -- `s` is a multiple of `2^-b`
  have hsg : OnGrid (F32.val s) := by
    rw [hs]
    exact (F32.onGrid_iff _).1 (Model.genericFormat_roundAt F32.fmt _ m)
  have hbig : (2 : ℝ) ^ (23 - (b : ℤ)) ≤ |F32.val s| := by
    have h1 : (8388608 : ℝ) ≤ ((12582912 + k0 : ℤ) : ℝ) := by
      exact_mod_cast (by omega : 8388608 ≤ 12582912 + k0)
    have h2 := mul_le_mul_of_nonneg_right h1 hp.le
    rw [sub_eq_add_neg, zpow_add₀ (by norm_num), show (2 : ℝ) ^ (23 : ℤ) = 8388608 by norm_num]
    exact (h2.trans l0).trans (le_abs_self _)
  obtain ⟨n, hn⟩ := F32.exists_int_of_le hsg _ hbig
  rw [show 23 - (b : ℤ) - 23 = -(b : ℤ) by ring] at hn
  rw [hn] at l0 l1
  have n0 : 12582912 + k0 ≤ n := by exact_mod_cast le_of_mul_le_mul_right l0 hp
  have n1 : n ≤ 12582912 + (k0 + 1) := by exact_mod_cast le_of_mul_le_mul_right l1 hp
  refine ⟨n - 12582912, by rw [abs_le]; constructor <;> omega, ?_, fun i hi => ?_, ?_, ?_⟩
  · have e0 : (k0 : ℝ) ≤ ((n - 12582912 : ℤ) : ℝ) := by exact_mod_cast (by omega)
    have e1 : ((n - 12582912 : ℤ) : ℝ) ≤ k0 + 1 := by exact_mod_cast (by omega)
    rw [abs_le]; constructor <;> linarith only [e0, e1, a0, a1]
  · -- an integer is on the grid: the sum is exact
    have hi' : y = i := hi
    have hki : k0 = i := by rw [hk0, hi', Int.floor_intCast]
    rw [hi', show (12582912 : ℝ) + i = ((12582912 + i : ℤ) : ℝ) by push_cast; ring, ← hki, g0,
      hn] at hs
    have h2 : (n : ℝ) = ((12582912 + k0 : ℤ) : ℝ) := mul_right_cancel₀ hp.ne' hs
    have h3 : n = 12582912 + k0 := by exact_mod_cast h2
    omega
  · rw [hn]; congr 2; ring
  · exact word_big hb (by omega) (by omega) (by rw [hn]; congr 2; ring)

/-- `s - B` is `k/2^b`, exactly. -/
theorem big_sub (m : Mode) {b : ℕ} (hb : b ≤ 10) {s : Binary32} (hsf : Fin32 s) {k : ℤ}
    (hk : |k| ≤ 2097153) (hs : F32.val s = (12582912 + k : ℤ) * (2 : ℝ) ^ (-(b : ℤ))) :
    Fin32 (ExecFloat.Binary.sub s (f32w (wBig b)) m) ∧
      F32.val (ExecFloat.Binary.sub s (f32w (wBig b)) m) = k * (2 : ℝ) ^ (-(b : ℤ)) := by
  obtain ⟨hBf, hBv⟩ := big_spec hb
  have hk' := abs_le.1 hk
  have e : F32.val s - F32.val (f32w (wBig b)) = k * (2 : ℝ) ^ (-(b : ℤ)) := by
    rw [hs, hBv]; push_cast; ring
  have hp1 : (2 : ℝ) ^ (-(b : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have hp : (0 : ℝ) < 2 ^ (-(b : ℤ)) := by positivity
  obtain ⟨hf, hv⟩ := subM32_spec m hsf hBf (by
    rw [e, abs_mul, abs_of_pos hp]
    have h1 : |(k : ℝ)| ≤ 2097153 := by rw [← Int.cast_abs]; exact_mod_cast hk
    calc |(k : ℝ)| * 2 ^ (-(b : ℤ)) ≤ 2097153 * 1 := mul_le_mul h1 hp1 hp.le (by norm_num)
      _ ≤ 2 ^ (127 : ℤ) := by norm_num)
  refine ⟨hf, hv.trans ?_⟩
  rw [e]
  exact roundM32_of_onGrid m (F32.onGrid_of_int _ _ (by rw [abs_lt]; constructor <;> omega) (by omega))

/-! ## `s = x + B`, `r = x - (s - B)` -/

/-- `s = x + B`. -/
noncomputable def redS (m : Mode) (b : ℕ) (x : Binary32) : Binary32 :=
  ExecFloat.Binary.add x (f32w (wBig b)) m

/-- `x - (s - B)`. -/
noncomputable def redR (m : Mode) (b : ℕ) (x : Binary32) : Binary32 :=
  ExecFloat.Binary.sub x (ExecFloat.Binary.sub (redS m b x) (f32w (wBig b)) m) m

/-- **The exact reduction**: for `2^-b ≤ |x|`, `r = x - k/2^b` with `|r| ≤ 2^-b`. -/
theorem redAdd_spec (m : Mode) {b : ℕ} (hb : b ≤ 10) {x : Binary32} (hx : Fin32 x)
    (hlo : (2 : ℝ) ^ (-(b : ℤ)) ≤ |F32.val x|) (hhi : |F32.val x| * 2 ^ b ≤ 2097152) :
    ∃ k : ℤ, |k| ≤ 2097153 ∧ (ExecFloat.Binary.toNatBits (redS m b x) : ℤ) = wBig b + k ∧
      Fin32 (redR m b x) ∧ F32.val (redR m b x) = F32.val x - k * (2 : ℝ) ^ (-(b : ℤ)) ∧
      |F32.val (redR m b x)| ≤ (2 : ℝ) ^ (-(b : ℤ)) ∧
      (∀ i : ℤ, F32.val x * 2 ^ b = i → k = i) := by
  obtain ⟨hBf, hBv⟩ := big_spec hb
  have hN : (0 : ℝ) < 2 ^ b := by positivity
  have hN1 : (1 : ℝ) ≤ 2 ^ b := one_le_pow₀ (by norm_num)
  have hp : (0 : ℝ) < 2 ^ (-(b : ℤ)) := by positivity
  have hp1 : (2 : ℝ) ^ (-(b : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have hpN : (2 : ℝ) ^ b * 2 ^ (-(b : ℤ)) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; simp
  have hxa : |F32.val x| ≤ 2097152 := by
    have := mul_le_mul_of_nonneg_left hN1 (abs_nonneg (F32.val x))
    linarith only [this, hhi]
  obtain ⟨hsf, hsv⟩ := addM32_spec m hx hBf (by
    rw [hBv]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hp, abs_of_pos (by norm_num : (0 : ℝ) < 12582912)]
    have : (14680064 : ℝ) ≤ 2 ^ (127 : ℤ) := by norm_num
    linarith only [hxa, hp1, this])
  rw [hBv] at hsv
  obtain ⟨k, hk, hkx, hki, hs, hbits⟩ := big_round m hb hhi hsv
  obtain ⟨hdf, hdv⟩ := big_sub m hb hsf hk hs
  have hd : |F32.val x - k * (2 : ℝ) ^ (-(b : ℤ))| ≤ 2 ^ (-(b : ℤ)) := by
    have e : F32.val x - k * (2 : ℝ) ^ (-(b : ℤ)) =
        (F32.val x * 2 ^ b - k) * 2 ^ (-(b : ℤ)) := by
      rw [sub_mul, mul_assoc, hpN, mul_one]
    rw [e, abs_mul, abs_of_pos hp]
    have := mul_le_mul_of_nonneg_right hkx hp.le
    linarith only [this]
  obtain ⟨hrf, hrv⟩ := subM32_spec m hx hdf (by
    rw [hdv]
    exact hd.trans (hp1.trans (by norm_num)))
  rw [hdv] at hrv
  -- on the grid of `2^(-b-23)`
  obtain ⟨n, hn⟩ := F32.exists_int_of_le (F32.onGrid_val hx) (-(b : ℤ)) hlo
  have e : F32.val x - k * (2 : ℝ) ^ (-(b : ℤ)) =
      ((n - k * 8388608 : ℤ) : ℝ) * 2 ^ (-(b : ℤ) - 23) := by
    rw [hn, show (2 : ℝ) ^ (-(b : ℤ)) = 8388608 * 2 ^ (-(b : ℤ) - 23) by
      rw [show (8388608 : ℝ) = 2 ^ (23 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; congr 1; ring]
    push_cast; ring
  have hn1 : |n - k * 8388608| ≤ 8388608 := by
    have hq : (0 : ℝ) < 2 ^ (-(b : ℤ) - 23) := by positivity
    have h1 := hd
    rw [e, abs_mul, abs_of_pos hq, show (2 : ℝ) ^ (-(b : ℤ)) = 8388608 * 2 ^ (-(b : ℤ) - 23) by
      rw [show (8388608 : ℝ) = 2 ^ (23 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; congr 1; ring]
      at h1
    have h2 := le_of_mul_le_mul_right h1 hq
    rw [← Int.cast_abs] at h2
    exact_mod_cast h2
  have hg : OnGrid (F32.val x - k * (2 : ℝ) ^ (-(b : ℤ))) := by
    rw [e]; exact F32.onGrid_of_int _ _ (by omega) (by omega)
  rw [roundM32_of_onGrid m hg] at hrv
  exact ⟨k, hk, hbits, hrf, hrv, by unfold redR redS; rw [hrv]; exact hd, hki⟩

/-- In round-to-nearest `big_round`'s `k` is the nearest one. -/
private theorem near_mult {b : ℕ} (hb : b ≤ 10) {z : ℝ} (hz : |z| * 2 ^ b ≤ 2097152) {s : Binary32} {k : ℤ}
    (hsv : F32.val s = Model.roundAt F32.fmt (z + 12582912 * (2 : ℝ) ^ (-(b : ℤ))))
    (hs : F32.val s = (12582912 + k : ℤ) * (2 : ℝ) ^ (-(b : ℤ))) :
    |z - k * (2 : ℝ) ^ (-(b : ℤ))| ≤ 2 ^ (-(b : ℤ)) / 2 := by
  have hN : (0 : ℝ) < 2 ^ b := by positivity
  have hp : (0 : ℝ) < 2 ^ (-(b : ℤ)) := by positivity
  have hpN : (2 : ℝ) ^ b * 2 ^ (-(b : ℤ)) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; simp
  set j : ℤ := round (z * 2 ^ b)
  have hj := abs_sub_round (z * 2 ^ b)
  have hy := abs_le.1 (show |z * 2 ^ b| ≤ 2097152 by rwa [abs_mul, abs_of_pos hN])
  have hj' := abs_le.1 hj
  have j1 : j ≤ 2097153 := by
    have : (j : ℝ) ≤ 2097153 := by linarith only [hj'.1, hy.2]
    exact_mod_cast this
  have j2 : -2097153 ≤ j := by
    have : (-2097153 : ℝ) ≤ j := by linarith only [hj'.2, hy.1]
    exact_mod_cast this
  have g : OnGrid (((12582912 + j : ℤ) : ℝ) * 2 ^ (-(b : ℤ))) :=
    F32.onGrid_of_int _ _ (by rw [abs_lt]; constructor <;> omega) (by omega)
  have h1 := F32.round_nearest g (z + 12582912 * (2 : ℝ) ^ (-(b : ℤ)))
  rw [← hsv, hs] at h1
  have e1 : ((12582912 + k : ℤ) : ℝ) * 2 ^ (-(b : ℤ)) - (z + 12582912 * (2 : ℝ) ^ (-(b : ℤ))) =
      -(z - k * (2 : ℝ) ^ (-(b : ℤ))) := by push_cast; ring
  have e2 : ((12582912 + j : ℤ) : ℝ) * 2 ^ (-(b : ℤ)) - (z + 12582912 * (2 : ℝ) ^ (-(b : ℤ))) =
      -((z * 2 ^ b - j) * (2 : ℝ) ^ (-(b : ℤ))) := by
    rw [sub_mul, mul_assoc z, hpN]; push_cast; ring
  rw [e1, e2, abs_neg, abs_neg, abs_mul, abs_of_pos hp] at h1
  have := mul_le_mul_of_nonneg_right hj hp.le
  linarith only [h1, this]

set_option maxRecDepth 4000 in
/-- **The exact reduction in round-to-nearest**, for any `x` down to `0`: `k = 0` below `2^-b/2`, and
from there `x - k/2^b` is exact. -/
theorem redAdd_near {b : ℕ} (hb : b ≤ 10) {x : Binary32} (hx : Fin32 x)
    (hhi : |F32.val x| * 2 ^ b ≤ 2097152) :
    ∃ k : ℤ, |k| ≤ 2097153 ∧ (ExecFloat.Binary.toNatBits (redS .nearest b x) : ℤ) = wBig b + k ∧
      Fin32 (redR .nearest b x) ∧ F32.val (redR .nearest b x) = F32.val x - k * (2 : ℝ) ^ (-(b : ℤ)) ∧
      |F32.val (redR .nearest b x)| ≤ (2 : ℝ) ^ (-(b : ℤ)) := by
  obtain ⟨hBf, hBv⟩ := big_spec hb
  have hN : (0 : ℝ) < 2 ^ b := by positivity
  have hN1 : (1 : ℝ) ≤ 2 ^ b := one_le_pow₀ (by norm_num)
  have hp : (0 : ℝ) < 2 ^ (-(b : ℤ)) := by positivity
  have hp1 : (2 : ℝ) ^ (-(b : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have hpN : (2 : ℝ) ^ b * 2 ^ (-(b : ℤ)) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; simp
  have hxa : |F32.val x| ≤ 2097152 := by
    have := mul_le_mul_of_nonneg_left hN1 (abs_nonneg (F32.val x))
    linarith only [this, hhi]
  obtain ⟨hsf, hsv⟩ := addM32_spec .nearest hx hBf (by
    rw [hBv]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hp, abs_of_pos (by norm_num : (0 : ℝ) < 12582912)]
    have : (14680064 : ℝ) ≤ 2 ^ (127 : ℤ) := by norm_num
    linarith only [hxa, hp1, this])
  rw [hBv] at hsv
  obtain ⟨k, hk, -, -, hs, hbits⟩ := big_round .nearest hb hhi hsv
  obtain ⟨hdf, hdv⟩ := big_sub .nearest hb hsf hk hs
  have hd := near_mult hb hhi hsv hs
  obtain ⟨hrf, hrv⟩ := subM32_spec .nearest hx hdf (by
    rw [hdv]
    exact hd.trans ((by linarith only [hp1, hp] : (2 : ℝ) ^ (-(b : ℤ)) / 2 ≤ 1).trans (by norm_num)))
  rw [hdv] at hrv
  have hg : OnGrid (F32.val x - k * (2 : ℝ) ^ (-(b : ℤ))) := by
    by_cases hk0 : k = 0
    · rw [hk0, Int.cast_zero, zero_mul, sub_zero]; exact F32.onGrid_val hx
    -- `|x| ≥ 2^-b/2`: on the grid of `2^(-b-24)`
    have e24 : (2 : ℝ) ^ (-(b : ℤ)) = 16777216 * 2 ^ (-(b : ℤ) - 24) := by
      rw [show (16777216 : ℝ) = 2 ^ (24 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; congr 1; ring
    have e1 : (2 : ℝ) ^ (-(b : ℤ) - 1) = 2 ^ (-(b : ℤ)) / 2 := by rw [zpow_sub₀ (by norm_num), zpow_one]
    have hlo : (2 : ℝ) ^ (-(b : ℤ) - 1) ≤ |F32.val x| := by
      have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
      have h2 := abs_sub_abs_le_abs_sub (k * (2 : ℝ) ^ (-(b : ℤ))) (F32.val x)
      rw [abs_sub_comm, abs_mul, abs_of_pos hp] at h2
      have h3 := mul_le_mul_of_nonneg_right h1 hp.le
      rw [e1]; linarith only [h2, h3, hd]
    obtain ⟨n, hn⟩ := F32.exists_int_of_le (F32.onGrid_val hx) (-(b : ℤ) - 1) hlo
    rw [show -(b : ℤ) - 1 - 23 = -(b : ℤ) - 24 by ring] at hn
    have e : F32.val x - k * (2 : ℝ) ^ (-(b : ℤ)) =
        ((n - k * 16777216 : ℤ) : ℝ) * 2 ^ (-(b : ℤ) - 24) := by
      rw [hn, e24]; push_cast; ring
    have hq : (0 : ℝ) < 2 ^ (-(b : ℤ) - 24) := by positivity
    have hn1 : |n - k * 16777216| ≤ 8388608 := by
      have h1 := hd
      rw [e, abs_mul, abs_of_pos hq, e24] at h1
      have h2 := le_of_mul_le_mul_right (h1.trans_eq (by ring :
        16777216 * (2 : ℝ) ^ (-(b : ℤ) - 24) / 2 = 8388608 * 2 ^ (-(b : ℤ) - 24))) hq
      rw [← Int.cast_abs] at h2
      exact_mod_cast h2
    rw [e]; exact F32.onGrid_of_int _ _ (by omega) (by omega)
  rw [roundM32_of_onGrid .nearest hg] at hrv
  exact ⟨k, hk, hbits, hrf, hrv, by unfold redR redS; rw [hrv]; exact hd.trans (by linarith only [hp])⟩

/-! ## `s = fma(x, C, B)`, `kd = s - B` -/

/-- `s = fma(x, C, B)`. -/
noncomputable def redFS (m : Mode) (b : ℕ) (wC : ℕ) (x : Binary32) : Binary32 :=
  ExecFloat.Binary.fma x (f32w wC) (f32w (wBig b)) m

/-- `s - B`, in binary64. -/
noncomputable def redKd (m : Mode) (b : ℕ) (s : Binary32) : Binary64 :=
  F64.extM m (ExecFloat.Binary.sub s (f32w (wBig b)) m)

/-- **The reduction by one FMA**: `kd = k/2^b` within `2^-b` of `x·C`. -/
theorem redFma_spec (m : Mode) {b : ℕ} (hb : b ≤ 10) {x : Binary32} (hx : Fin32 x) {wC : ℕ}
    (hCf : Fin32 (f32w wC)) (hhi : |F32.val x * F32.val (f32w wC)| * 2 ^ b ≤ 2097152) :
    ∃ k : ℤ, |k| ≤ 2097153 ∧ (ExecFloat.Binary.toNatBits (redFS m b wC x) : ℤ) = wBig b + k ∧
      F64.Fin64 (redKd m b (redFS m b wC x)) ∧
      F64.val (redKd m b (redFS m b wC x)) = k * (2 : ℝ) ^ (-(b : ℤ)) ∧
      |F32.val x * F32.val (f32w wC) - k * (2 : ℝ) ^ (-(b : ℤ))| ≤ (2 : ℝ) ^ (-(b : ℤ)) := by
  obtain ⟨hBf, hBv⟩ := big_spec hb
  have hN1 : (1 : ℝ) ≤ 2 ^ b := one_le_pow₀ (by norm_num)
  have hp : (0 : ℝ) < 2 ^ (-(b : ℤ)) := by positivity
  have hp1 : (2 : ℝ) ^ (-(b : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have hpN : (2 : ℝ) ^ b * 2 ^ (-(b : ℤ)) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; simp
  set z := F32.val x * F32.val (f32w wC) with hz
  have hza : |z| ≤ 2097152 := by
    have := mul_le_mul_of_nonneg_left hN1 (abs_nonneg z)
    linarith only [this, hhi]
  obtain ⟨hsf, hsv⟩ := fmaM32_spec m hx hCf hBf (by
    rw [hBv, ← hz]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (12582912 : ℝ), abs_of_pos hp, abs_of_pos (by norm_num : (0 : ℝ) < 12582912)]
    have : (14680064 : ℝ) ≤ 2 ^ (127 : ℤ) := by norm_num
    linarith only [hza, hp1, this])
  rw [hBv, ← hz] at hsv
  obtain ⟨k, hk, hkx, -, hs, hbits⟩ := big_round m hb hhi hsv
  obtain ⟨hdf, hdv⟩ := big_sub m hb hsf hk hs
  obtain ⟨hef, hev⟩ := F64.extM_spec m hdf
  refine ⟨k, hk, hbits, hef, hev.trans hdv, ?_⟩
  have e : z - k * (2 : ℝ) ^ (-(b : ℤ)) = (z * 2 ^ b - k) * 2 ^ (-(b : ℤ)) := by
    rw [sub_mul, mul_assoc, hpN, mul_one]
  rw [e, abs_mul, abs_of_pos hp]
  have := mul_le_mul_of_nonneg_right hkx hp.le
  linarith only [this]

/-- **The reduction by one FMA in round-to-nearest**: `k/2^b` is the multiple of `2^-b` nearest to `x·C`. -/
theorem redFma_near {b : ℕ} (hb : b ≤ 10) {x : Binary32} (hx : Fin32 x) {wC : ℕ}
    (hCf : Fin32 (f32w wC)) (hhi : |F32.val x * F32.val (f32w wC)| * 2 ^ b ≤ 2097152) :
    ∃ k : ℤ, (ExecFloat.Binary.toNatBits (redFS .nearest b wC x) : ℤ) = wBig b + k ∧
      F64.Fin64 (redKd .nearest b (redFS .nearest b wC x)) ∧
      F64.val (redKd .nearest b (redFS .nearest b wC x)) = k * (2 : ℝ) ^ (-(b : ℤ)) ∧
      |F32.val x * F32.val (f32w wC) - k * (2 : ℝ) ^ (-(b : ℤ))| ≤ (2 : ℝ) ^ (-(b : ℤ)) / 2 := by
  obtain ⟨hBf, hBv⟩ := big_spec hb
  have hp : (0 : ℝ) < 2 ^ (-(b : ℤ)) := by positivity
  have hp1 : (2 : ℝ) ^ (-(b : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have hza : |F32.val x * F32.val (f32w wC)| ≤ 2097152 := by
    have := mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 2 ^ b)
      (abs_nonneg (F32.val x * F32.val (f32w wC)))
    linarith only [this, hhi]
  obtain ⟨hsf, hsv⟩ := fmaM32_spec .nearest hx hCf hBf (by
    rw [hBv]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (12582912 : ℝ), abs_of_pos hp, abs_of_pos (by norm_num : (0 : ℝ) < 12582912)]
    have : (14680064 : ℝ) ≤ 2 ^ (127 : ℤ) := by norm_num
    linarith only [hza, hp1, this])
  rw [hBv] at hsv
  obtain ⟨k, hk, -, -, hs, hbits⟩ := big_round .nearest hb hhi hsv
  obtain ⟨hdf, hdv⟩ := big_sub .nearest hb hsf hk hs
  obtain ⟨hef, hev⟩ := F64.extM_spec .nearest hdf
  exact ⟨k, hbits, hef, hev.trans hdv, near_mult hb hhi hsv hs⟩

/-- `2^-24`, added to `x` for the choice of `k` alone: no subnormal `x` then reaches the FMA, where it
would cost a hundred cycles or more on x86-64. -/
def wShift : ℕ := 0x33800000

/-- `x + 2^-24`. -/
def shiftF (x : Binary32) : Binary32 := x + f32w wShift

theorem shiftF_spec {x : Binary32} (hx : Fin32 x) (hhi : |F32.val x| < 104) :
    Fin32 (shiftF x) ∧ |F32.val (shiftF x) - F32.val x| ≤ 1 / 2 ^ 17 := by
  obtain ⟨sf, sv⟩ := F32.of_decodes (w := wShift) (q := 1 / 2 ^ 24) (by decide +kernel)
  have sv' : F32.val (f32w wShift) = 1 / 2 ^ 24 := by rw [f32w, sv]; push_cast; norm_num
  have h1 : |F32.val x + 1 / 2 ^ 24| ≤ 105 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 24)]
    linarith only [hhi]
  have hf : Fin32 (shiftF x) := F32.add_fin hx sf (by
    rw [sv']; exact h1.trans (by norm_num))
  refine ⟨hf, ?_⟩
  have h2 := (Model.abs_roundAt_sub_le F32.fmt (F32.val x + 1 / 2 ^ 24)).trans (F32.halfUlp_le _)
  have e : F32.val (shiftF x) = Model.roundAt F32.fmt (F32.val x + 1 / 2 ^ 24) := by
    rw [← sv']; exact F32.add_val hf
  rw [← e, F32.u_eq, F32.η_eq] at h2
  have h3 := abs_add_le (F32.val (shiftF x) - (F32.val x + 1 / 2 ^ 24)) (1 / 2 ^ 24)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 24),
    show F32.val (shiftF x) - (F32.val x + 1 / 2 ^ 24) + 1 / 2 ^ 24 = F32.val (shiftF x) - F32.val x by ring] at h3
  linarith only [h1, h2, h3]

end Mathri.FastM
