/-
The last rounding of `mathri_logcoshf_p0` with FMA, on the word of a positive binary64 in the range of the normal
binary32 (`rnW`): to nearest in every rounding mode, as `Mathri.F32.rndWF`, whose branch for the subnormal
results it has not (`rnW_ok`). A result `y` below `2^-126` is rounded as `y + 2^-126`, whose last binary32 place
is that of the subnormal numbers, and the word less `2^23` (`rnW_tiny`).
-/
module

public import Mathri.F32.RndW
public import Mathri.F32.Directed
public import Mathri.F32.Grid
public import Mathri.F64.Word
import Mathri.F32.Class
import Mathri.F32.EFT
import Mathri.F32.Interval
import Mathri.F32.CellIn
import Mathri.F64.Bits
import Mathri.F64.EndsZ
import Mathri.F64.Interval
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.Special.Logcosh.Tab

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The word of the binary32 nearest to a binary64, ties to even. -/
def rnW (b : BitVec 64) : BitVec 32 :=
  ((b + 0xfffffff#64 + ((b >>> 29) &&& 1#64)) >>> 29).setWidth 32 + 0x40000000#32

private theorem shift_nat (q : ℕ) :
    q % 2 ^ 32 = ((q + 896 * 2 ^ 23) % 2 ^ 32 + 0x40000000) % 2 ^ 32 := by omega

private theorem sub_shift {s : BitVec 64} (h : 896 * 2 ^ 52 ≤ s.toNat) :
    ((s - 0x3800000000000000#64) >>> 29).setWidth 32 = (s >>> 29).setWidth 32 + 0x40000000#32 := by
  have hlt := s.isLt
  have e : (s - 0x3800000000000000#64).toNat = s.toNat - 896 * 2 ^ 52 := by
    rw [BitVec.toNat_sub, show (0x3800000000000000#64).toNat = 896 * 2 ^ 52 from rfl]; omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_ushiftRight, e, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    show (0x40000000#32).toNat = 0x40000000 from rfl]
  generalize s.toNat = S at h
  have h1 : S / 2 ^ 29 = (S - 896 * 2 ^ 52) / 2 ^ 29 + 896 * 2 ^ 23 := by omega
  rw [h1]
  exact shift_nat _

private theorem rnW_word {b : BitVec 64} (h0 : b.toNat < 2 ^ 63) (h1 : 897 * 2 ^ 52 ≤ b.toNat) :
    F32.rndWB b = rnW b := by
  have hA : b &&& 0x7fffffffffffffff#64 = b := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h0]
  have hS : b >>> 63 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (0#64).toNat = 0 from rfl]; omega
  have hE : ¬ (b >>> 52).toNat < (897#64).toNat := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (897#64).toNat = 897 from rfl]; omega
  unfold F32.rndWB rnW
  dsimp only
  rw [hA, hS, ite_eq_right (by rw [decide_eq_true_eq]; exact hE)]
  rw [show (0#64) <<< 31 = 0#64 from rfl, BitVec.add_zero]
  have hq : ((b >>> 29) &&& 1#64).toNat ≤ 1 := by
    rw [BitVec.toNat_and, show (1#64).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have := Nat.mod_lt (b >>> 29).toNat (show 0 < 2 ^ 1 by norm_num)
    omega
  have hs : 896 * 2 ^ 52 ≤ (b + 0xfffffff#64 + ((b >>> 29) &&& 1#64)).toNat := by
    generalize (b >>> 29) &&& 1#64 = q at hq
    rw [BitVec.toNat_add, BitVec.toNat_add, show (0xfffffff#64).toNat = 0xfffffff from rfl]
    clear hA hS hE
    omega
  exact sub_shift hs

private theorem min_val : wordVal (897 * 2 ^ 52) = 2 ^ (-126 : ℤ) := by
  unfold wordVal wordAbs; norm_num

/-- It is `rndWF` from `2^-126` up. -/
theorem rnW_eq {y : Binary64} (fy : Fin64 y) (h : 2 ^ (-126 : ℤ) ≤ val y) :
    (ExecFloat.Binary.ofNatBits (rnW (bits64 y)).toNat : Binary32) = F32.rndWF y := by
  have p : (0 : ℝ) < 2 ^ (-126 : ℤ) := zpow_pos (by norm_num) _
  have hs : ExecFloat.Binary.toNatBits y < 2 ^ 63 := by
    by_contra hc
    have := (val_word_sign y fy).2.1 (not_lt.1 hc)
    linarith only [this, h, p]
  have hn : 897 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits y := by
    by_contra hc
    have := wordVal_lt (not_le.1 hc)
    rw [min_val, ← val_eq_wordVal fy hs] at this
    linarith only [this, h]
  unfold F32.rndWF
  rw [← rnW_word (by rw [sp64_bits]; exact hs) (by rw [sp64_bits]; exact hn)]

/-- **The rounding of a normal result.** -/
theorem rnW_ok {y : Binary64} {F : ℝ} (fy : Fin64 y) (h1 : 2 ^ (-126 : ℤ) ≤ val y) (h2 : val y ≤ F32.maxR)
    (h : |val y - F| ≤ 1 / 2 ^ 25 * |F|) :
    F32.Fin32 (ExecFloat.Binary.ofNatBits (rnW (bits64 y)).toNat) ∧
      |F32.val (ExecFloat.Binary.ofNatBits (rnW (bits64 y)).toNat) - F| ≤ F32.ulp F := by
  have p : (0 : ℝ) < 2 ^ (-126 : ℤ) := zpow_pos (by norm_num) _
  rw [rnW_eq fy h1]
  refine F32.rndWF_faithful fy ?_ (by rw [show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num]; exact h)
  rw [abs_of_nonneg (by linarith only [h1, p])]
  rwa [F32.maxR, F32.posMax_eq] at h2

/-- The values of the words up to `2^24`. -/
private theorem low_word {r : ℕ} (h : r ≤ 2 ^ 24) : F32.wordVal r = r * 2 ^ (-149 : ℤ) := by
  unfold F32.wordVal F32.wordAbs32
  split_ifs with h1
  · rfl
  · rcases h.eq_or_lt with e | h2
    · rw [e]; norm_num
    · rw [show 2 ^ 23 + r % 2 ^ 23 = r by omega, show r / 2 ^ 23 = 1 by omega]; norm_num

private theorem val_word {r : ℕ} (h : r ≤ 2 ^ 24) :
    F32.Fin32 (ExecFloat.Binary.ofNatBits r : Binary32) ∧
      F32.val (ExecFloat.Binary.ofNatBits r : Binary32) = r * 2 ^ (-149 : ℤ) := by
  have f := F32.fin_of_word (n := r) (by omega)
  have b := F32.bits_lt32 r (by omega)
  exact ⟨f, by rw [F32.val_eq_wordVal f (by rw [b]; omega), b, low_word h]⟩

/-- **The rounding of a subnormal result** `F`, `y` near `F + 2^-126`. -/
theorem rnW_tiny {y : Binary64} {F : ℝ} (fy : Fin64 y) (h1 : 2 ^ (-126 : ℤ) ≤ val y)
    (h2 : val y < 2 ^ (-125 : ℤ)) (h : |val y - (F + 2 ^ (-126 : ℤ))| ≤ 2 ^ (-150 : ℤ)) :
    F32.Fin32 (ExecFloat.Binary.ofNatBits (rnW (bits64 y) - 0x800000#32).toNat) ∧
      |F32.val (ExecFloat.Binary.ofNatBits (rnW (bits64 y) - 0x800000#32).toNat) - F| ≤ F32.ulp F := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = 2 ^ (-149 : ℤ) := ⟨_, rfl⟩
  have g0 : 0 < g := hg ▸ zpow_pos (by norm_num) _
  have e126 : (2 : ℝ) ^ (-126 : ℤ) = 2 ^ 23 * g := by
    rw [hg, show (-126 : ℤ) = 23 + -149 by norm_num, zpow_add₀ (by norm_num)]; norm_num
  have e125 : (2 : ℝ) ^ (-125 : ℤ) = 2 ^ 24 * g := by
    rw [hg, show (-125 : ℤ) = 24 + -149 by norm_num, zpow_add₀ (by norm_num)]; norm_num
  have e150 : (2 : ℝ) ^ (-150 : ℤ) = g / 2 := by
    rw [hg, show (-150 : ℤ) = -149 - 1 by norm_num, zpow_sub_one₀ (by norm_num)]; ring
  rw [e126] at h1 h
  rw [e125] at h2
  rw [e150] at h
  have hmax : 2 ^ 24 * g ≤ F32.maxR := by
    rw [← e125, F32.maxR, F32.posMax_eq]
    have : (2 : ℝ) ^ (-125 : ℤ) ≤ 2 ^ (0 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact this.trans (by norm_num)
  have y0 : 0 < val y := by linarith only [h1, g0]
  obtain ⟨fr, hr⟩ := F32.rndWF_spec fy (by
    rw [abs_of_pos y0]; exact h2.le.trans hmax)
  rw [← rnW_eq fy (by rw [e126]; exact h1)] at fr hr
  -- the rounding to nearest is within half a step
  have hN := abs_sub_round (val y / g)
  generalize round (val y / g) = N at hN
  have hNg : |(N : ℝ) * g - val y| ≤ g / 2 := by
    rw [show (N : ℝ) * g - val y = -((val y / g - N) * g) by field_simp; ring, abs_neg, abs_mul, abs_of_pos g0]
    have := mul_le_mul_of_nonneg_right hN g0.le; linarith only [this]
  have hNb : |N| ≤ 2 ^ 24 := by
    obtain ⟨a, b⟩ := abs_le.1 hNg
    have u1 : (N : ℝ) * g < (2 ^ 24 + 1) * g := by linarith only [b, h2, g0]
    have u2 : 0 < (N : ℝ) * g := by linarith only [a, h1, g0]
    have v1 : (N : ℝ) < 2 ^ 24 + 1 := lt_of_mul_lt_mul_right u1 g0.le
    have v2 : (0 : ℝ) < N := (pos_iff_pos_of_mul_pos u2).2 g0
    have w1 : N < 2 ^ 24 + 1 := by exact_mod_cast v1
    have w2 : 0 < N := by exact_mod_cast v2
    rw [abs_of_pos w2]; omega
  have hn := (F32.round_nearest (hg ▸ F32.onGrid_of_int_le N (-149) hNb le_rfl) (val y)).trans hNg
  have hR := hr.trans hn
  have hr32 := (rnW (bits64 y)).isLt
  obtain ⟨r, hrd⟩ : ∃ r, r = (rnW (bits64 y)).toNat := ⟨_, rfl⟩
  rw [← hrd] at hR fr hr32
  obtain ⟨R1, R2⟩ := abs_le.1 hR
  have hpos : 0 < F32.val (ExecFloat.Binary.ofNatBits r : Binary32) := by linarith only [R1, h1, g0]
  have hw := F32.word_pos fr hpos
  rw [F32.bits_lt32 r hr32] at hw
  have hv : F32.val (ExecFloat.Binary.ofNatBits r : Binary32) = F32.wordVal r := by
    rw [F32.val_eq_wordVal fr (by rw [F32.bits_lt32 r hr32]; omega), F32.bits_lt32 r hr32]
  rw [hv] at R1 R2
  have r1 : r ≤ 2 ^ 24 := by
    by_contra hc
    have := F32.wordVal_le (show 2 ^ 24 + 1 ≤ r by omega)
    rw [show F32.wordVal (2 ^ 24 + 1) = (2 ^ 24 + 2) * g by
      rw [hg]; unfold F32.wordVal F32.wordAbs32; norm_num] at this
    linarith only [this, R2, h2, g0]
  have hvr := low_word r1
  rw [← hg] at hvr
  rw [hvr] at R1 R2
  have r0 : 2 ^ 23 ≤ r := by
    by_contra hc
    have : (r : ℝ) ≤ 2 ^ 23 - 1 := by
      have : r + 1 ≤ 2 ^ 23 := by omega
      have : (r : ℝ) + 1 ≤ 2 ^ 23 := by exact_mod_cast this
      linarith only [this]
    have := mul_le_mul_of_nonneg_right this g0.le
    linarith only [this, R1, h1, g0]
  have hs : (rnW (bits64 y) - 0x800000#32).toNat = r - 2 ^ 23 := by
    rw [BitVec.toNat_sub, ← hrd, show (0x800000#32).toNat = 2 ^ 23 from rfl]; omega
  obtain ⟨f, v⟩ := val_word (r := r - 2 ^ 23) (by omega)
  rw [hs]
  refine ⟨f, ?_⟩
  obtain ⟨c, hc, hu, -, -⟩ := F32.ulp_spec F
  have : g ≤ F32.ulp F := by rw [hu, hg]; exact zpow_le_zpow_right₀ (by norm_num) hc
  refine le_trans ?_ this
  rw [v, ← hg, Nat.cast_sub r0]
  push_cast
  obtain ⟨k1, k2⟩ := abs_le.1 h
  rw [abs_le]; constructor <;> linarith only [k1, k2, R1, R2]

end Mathri.Special.Logcosh.Tab
