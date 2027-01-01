/-
The last rounding of a binary32 program computed in binary64, to nearest in every rounding mode:
`near24 y` rounds the significand of a binary64 `y` to 24 bits on its word (add half a unit, clear the
low 29 bits; a tie goes away from zero), and the conversion to binary32 after it is exact, whatever the
mode. In place of `Mathri.F32.rndWF`, which takes the subnormal results too, for `|y| ≥ 2^-126` alone.
-/
module

public import Mathri.IR.Prims
public import Mathri.F64.Mode
public import Mathri.F32.RndW
import Mathri.F32.RoundNear
import Mathri.F32.EFT
import Mathri.F32.RoundUlp
import Mathri.F64.Class
import Mathri.F64.Sign
import Mathri.F64.Bits
import Mathri.F64.Abs
import Mathri.F64.Interval

@[expose] public section

namespace Mathri.F32

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode Prim wordD doubleW)

/-- `y` rounded to 24 bits. -/
def near24 (y : Binary64) : Binary64 :=
  doubleW ((wordD y + 0x10000000#64) &&& 0xffffffffe0000000#64)

/-- `mathri_near24(y)`. -/
def near24P : Prim [.f64] .f64 where
  name := "near24"
  cheap := true
  sem := fun (y, _) => near24 y

private theorem mask29 (u : BitVec 64) : (u &&& 0xffffffffe0000000#64).toNat = u.toNat / 2 ^ 29 * 2 ^ 29 := by
  have h : u &&& 0xffffffffe0000000#64 = (u >>> 29) <<< 29 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    have : (0xffffffffe0000000#64).getLsbD i = decide (29 ≤ i) := by
      interval_cases i <;> rfl
    rw [this]
    by_cases hi2 : 29 ≤ i
    · simp [hi2, hi, show 29 + (i - 29) = i by omega]
    · simp [hi2]
  rw [h, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have := u.isLt
  omega

private theorem magVal {y : Binary64} (hy : F64.Fin64 y) :
    |F64.val y| = F64.wordVal (ExecFloat.Binary.toNatBits y % 2 ^ 63) := by
  rw [← F64.val_abs hy, F64.val_eq_wordVal (F64.abs_fin hy), F64.toNatBits_abs64]
  rw [F64.toNatBits_abs64]; omega

private theorem normVal {A : ℕ} (hA : 2 ^ 52 ≤ A) :
    F64.wordVal A = ((A % 2 ^ 52 + 2 ^ 52 : ℕ) : ℝ) * 2 ^ (((A / 2 ^ 52 : ℕ) : ℤ) - 1075) := by
  unfold F64.wordVal F64.wordAbs
  rw [ite_eq_right (by omega), add_comm (2 ^ 52) (A % 2 ^ 52)]

/-- The magnitude words. -/
private theorem mag {A : ℕ} (hE : 897 ≤ A / 2 ^ 52) (hA : A ≤ 0x47efffffe0000000) :
    ∃ (N : ℕ) (K : ℤ), -149 ≤ K ∧ N ≤ 2 ^ 24 ∧
      F64.wordVal ((A + 2 ^ 28) / 2 ^ 29 * 2 ^ 29) = N * 2 ^ K ∧
      |F64.wordVal A - N * 2 ^ K| ≤ 2 ^ K / 2 ∧
      ∃ m : ℤ, Model.roundAt fmt (F64.wordVal A) = m * 2 ^ K := by
  obtain ⟨E, hEd⟩ : ∃ E, E = A / 2 ^ 52 := ⟨_, rfl⟩
  obtain ⟨Y, hYd⟩ : ∃ Y, Y = A % 2 ^ 52 + 2 ^ 52 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = (Y + 2 ^ 28) / 2 ^ 29 := ⟨_, rfl⟩
  have hz : F64.wordVal A = (Y : ℝ) * 2 ^ ((E : ℤ) - 1075) := by rw [normVal (by omega), ← hYd, ← hEd]
  have hN1 : 2 ^ 23 ≤ N ∧ N ≤ 2 ^ 24 := by omega
  have e : (2 : ℝ) ^ ((E : ℤ) - 1046) = 2 ^ 29 * 2 ^ ((E : ℤ) - 1075) := by
    rw [show (E : ℤ) - 1046 = 29 + ((E : ℤ) - 1075) by ring, zpow_add₀ (by norm_num)]; norm_num
  refine ⟨N, (E : ℤ) - 1046, by omega, hN1.2, ?_, ?_, ?_⟩
  · have hM : (A + 2 ^ 28) / 2 ^ 29 * 2 ^ 29 = (E - 1) * 2 ^ 52 + N * 2 ^ 29 := by omega
    rw [hM, normVal (by omega)]
    rcases Nat.lt_or_ge N (2 ^ 24) with h | h
    · rw [show ((E - 1) * 2 ^ 52 + N * 2 ^ 29) % 2 ^ 52 + 2 ^ 52 = N * 2 ^ 29 by omega,
        show ((E - 1) * 2 ^ 52 + N * 2 ^ 29) / 2 ^ 52 = E by omega, e]
      push_cast; ring
    · rw [show ((E - 1) * 2 ^ 52 + N * 2 ^ 29) % 2 ^ 52 + 2 ^ 52 = 2 ^ 52 by omega,
        show ((E - 1) * 2 ^ 52 + N * 2 ^ 29) / 2 ^ 52 = E + 1 by omega, e,
        show N = 2 ^ 24 by omega]
      push_cast
      rw [show (E : ℤ) + 1 - 1075 = 1 + ((E : ℤ) - 1075) by ring, zpow_add₀ (by norm_num)]
      ring
  · rw [hz]
    have hYb : -(2 ^ 28 : ℤ) ≤ (Y : ℤ) - 2 ^ 29 * (N : ℤ) ∧ (Y : ℤ) - 2 ^ 29 * (N : ℤ) ≤ 2 ^ 28 := by omega
    have hb' : |(Y : ℝ) - 2 ^ 29 * (N : ℝ)| ≤ 2 ^ 28 := by
      rw [abs_le]; exact ⟨by exact_mod_cast hYb.1, by exact_mod_cast hYb.2⟩
    rw [e, show (Y : ℝ) * 2 ^ ((E : ℤ) - 1075) - (N : ℝ) * (2 ^ 29 * 2 ^ ((E : ℤ) - 1075)) =
        ((Y : ℝ) - 2 ^ 29 * (N : ℝ)) * 2 ^ ((E : ℤ) - 1075) by ring,
      abs_mul, abs_of_pos (two_zpow_pos _)]
    calc |(Y : ℝ) - 2 ^ 29 * (N : ℝ)| * 2 ^ ((E : ℤ) - 1075)
        ≤ 2 ^ 28 * 2 ^ ((E : ℤ) - 1075) := mul_le_mul_of_nonneg_right hb' (two_zpow_pos _).le
      _ = 2 ^ 29 * 2 ^ ((E : ℤ) - 1075) / 2 := by ring
  · rcases Nat.lt_or_ge E 898 with h | h
    · exact roundAt_mul_of_le _ (by omega)
    · obtain ⟨h1, h2⟩ := F64.wordAbs_bounds A
      have hw : F64.wordVal A = F64.wordAbs A := by
        unfold F64.wordVal; rw [ite_eq_right (by omega)]
      rw [← hw, ← hEd] at h1 h2
      refine roundAt_mul_of_binade (by omega) ?_ ?_
      · rw [show (E : ℤ) - 1046 + 23 = (E : ℤ) - 1023 by ring]; exact h1
      · rw [show (E : ℤ) - 1046 + 25 = (E : ℤ) - 1021 by ring]
        exact h2.trans (zpow_lt_zpow_right₀ (by norm_num) (by omega))

/-- A multiple of a step that `RN(z)` is a multiple of too, within half a step of `z`, is at least as close as
`RN(z)`. -/
private theorem near_le {z : ℝ} {N : ℕ} {K : ℤ} (hb : |z - N * 2 ^ K| ≤ 2 ^ K / 2)
    (h : ∃ m : ℤ, Model.roundAt fmt z = m * 2 ^ K) :
    |N * 2 ^ K - z| ≤ |Model.roundAt fmt z - z| := by
  obtain ⟨m, hm⟩ := h
  have hK := two_zpow_pos K
  rw [hm]
  by_cases hmN : m = N
  · rw [hmN]; push_cast; rfl
  · have h1 : (1 : ℝ) ≤ |(m : ℝ) - N| := by
      have : (1 : ℤ) ≤ |m - N| := Int.one_le_abs (sub_ne_zero.2 hmN)
      exact_mod_cast this
    have h2 : 2 ^ K ≤ |((m : ℝ) - N) * 2 ^ K| := by
      rw [abs_mul, abs_of_pos hK]; exact le_mul_of_one_le_left hK.le h1
    have h3 := abs_sub_abs_le_abs_sub (((m : ℝ) - N) * 2 ^ K) (z - N * 2 ^ K)
    rw [show ((m : ℝ) - N) * 2 ^ K - (z - N * 2 ^ K) = (m : ℝ) * 2 ^ K - z by ring] at h3
    rw [abs_sub_comm]
    linarith only [h2, h3, hb]

private theorem rndM_fin (m : Mode) {a : Binary64} (ha : F64.Fin64 a)
    (hr : |F64.val a| ≤ (Model.posMaxFinite fmt).toReal) :
    Fin32 (F64.rndM m a) ∧ val (F64.rndM m a) = Model.roundAt fmt (F64.val a) m := by
  obtain ⟨h1, h2⟩ := Model.cast_finite_roundAt fmt_ieee m ha hr
  refine ⟨(congrArg Model.isFinite (ExecFloat.Binary.toModel_ofModel _)).trans h1, ?_⟩
  unfold F64.rndM val
  exact (ExecFloat.Binary.toReal_ofModel _).trans h2

private theorem wordVal_max : F64.wordVal 0x47efffffe0000000 = (Model.posMaxFinite fmt).toReal := by
  rw [posMax_eq]
  unfold F64.wordVal F64.wordAbs
  rw [ite_eq_right (by norm_num)]
  norm_num

/-- **The rounding in any mode of `near24 y`** is a finite binary32 at least as close to `y` as `RN(y)`,
from `2^-126` up to the largest finite binary32. -/
theorem near24_spec (m : Mode) {y : Binary64} (hy : F64.Fin64 y) (h0 : (2 : ℝ) ^ (-126 : ℤ) ≤ |F64.val y|)
    (hr : |F64.val y| ≤ (Model.posMaxFinite fmt).toReal) :
    Fin32 (F64.rndM m (near24 y)) ∧
      |val (F64.rndM m (near24 y)) - F64.val y| ≤ |Model.roundAt fmt (F64.val y) - F64.val y| := by
  obtain ⟨n, hnd⟩ : ∃ n, n = ExecFloat.Binary.toNatBits y := ⟨_, rfl⟩
  have hn : n < 2 ^ 64 := hnd ▸ F64.toNatBits_lt64 y
  obtain ⟨A, hAd⟩ : ∃ A, A = n % 2 ^ 63 := ⟨_, rfl⟩
  have hyA := magVal hy
  rw [← hnd, ← hAd] at hyA
  have hA : A ≤ 0x47efffffe0000000 := by
    by_contra h
    have := F64.wordVal_lt (not_le.1 h)
    rw [wordVal_max, ← hyA] at this
    linarith only [this, hr]
  have hE : 897 ≤ A / 2 ^ 52 := by
    by_contra h
    have h1 : A < 897 * 2 ^ 52 := by omega
    have h2 := F64.wordVal_lt h1
    rw [← hyA, normVal (by norm_num)] at h2
    norm_num at h2 h0
    linarith only [h2, h0]
  obtain ⟨N, K, hK, hN, hv, hb, hm⟩ := mag hE hA
  have hle := near_le hb hm
  have hwd : ExecFloat.Binary.toNatBits (near24 y) =
      (A + 2 ^ 28) / 2 ^ 29 * 2 ^ 29 + n / 2 ^ 63 * 2 ^ 63 := by
    unfold near24 doubleW wordD
    rw [← hnd, mask29, BitVec.toNat_add, BitVec.toNat_ofNat, show (0x10000000#64).toNat = 2 ^ 28 from rfl,
      ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by change _ < 2 ^ 64; omega)]
    omega
  have hmag : ExecFloat.Binary.toNatBits (near24 y) % 2 ^ 63 = (A + 2 ^ 28) / 2 ^ 29 * 2 ^ 29 := by
    rw [hwd]; omega
  have hf : F64.Fin64 (near24 y) := F64.fin_of_magword (by rw [hmag]; omega)
  have hav := magVal hf
  rw [hmag, hv] at hav
  have hg0 : OnGrid (((N : ℤ) : ℝ) * 2 ^ K) := onGrid_of_int_le N K (by rw [abs_of_nonneg (by omega)]; exact_mod_cast hN) hK
  push_cast at hg0
  have hp : (0 : ℝ) ≤ N * 2 ^ K := by positivity
  have hg : OnGrid (F64.val (near24 y)) := by
    rcases abs_choice (F64.val (near24 y)) with e | e <;> rw [e] at hav
    · rw [hav]; exact hg0
    · rw [show F64.val (near24 y) = -(N * 2 ^ K) by linarith only [hav]]; exact onGrid_neg hg0
  have hmx : |F64.val (near24 y)| ≤ (Model.posMaxFinite fmt).toReal := by
    rw [hav, ← hv, ← wordVal_max]
    rcases Nat.lt_or_ge ((A + 2 ^ 28) / 2 ^ 29 * 2 ^ 29) 0x47efffffe0000000 with h | h
    · exact (F64.wordVal_lt h).le
    · rw [show (A + 2 ^ 28) / 2 ^ 29 * 2 ^ 29 = 0x47efffffe0000000 by omega]
  obtain ⟨f, v⟩ := rndM_fin m hf hmx
  refine ⟨f, ?_⟩
  rw [v, Model.roundAt_of_genericFormat fmt ((onGrid_iff _).2 hg) m]
  have s0 := F64.val_word_sign y hy
  have s1 := F64.val_word_sign (near24 y) hf
  rcases Nat.lt_or_ge n (2 ^ 63) with hs | hs
  · have a0 := s0.1 (by rw [← hnd]; exact hs)
    have a1 := s1.1 (by rw [hwd]; omega)
    rw [abs_of_nonneg a0] at hyA
    rw [abs_of_nonneg a1] at hav
    rw [hav, hyA]; exact hle
  · have a0 := s0.2.1 (by rw [← hnd]; exact hs)
    have a1 := s1.2.1 (by rw [hwd]; omega)
    rw [abs_of_nonpos a0] at hyA
    rw [abs_of_nonpos a1] at hav
    have ey : F64.val y = -F64.wordVal A := by linarith only [hyA]
    have er : F64.val (near24 y) = -(N * 2 ^ K) := by linarith only [hav]
    rw [ey, er, Model.roundAt_neg, Model.IEEERoundingMode.negate_nearest,
      show -((N : ℝ) * 2 ^ K) - -F64.wordVal A = -(N * 2 ^ K - F64.wordVal A) by ring,
      show -Model.roundAt fmt (F64.wordVal A) - -F64.wordVal A =
        -(Model.roundAt fmt (F64.wordVal A) - F64.wordVal A) by ring, abs_neg, abs_neg]
    exact hle

/-- **A faithful result in any mode**: a binary64 within half an ulp of `F`, rounded. -/
theorem near24_faithful (m : Mode) {y : Binary64} {F : ℝ} (hy : F64.Fin64 y)
    (h0 : (2 : ℝ) ^ (-126 : ℤ) ≤ |F64.val y|) (hr : |F64.val y| ≤ (Model.posMaxFinite fmt).toReal)
    (hb : |F64.val y - F| ≤ ulp F / 2) :
    Fin32 (F64.rndM m (near24 y)) ∧ |val (F64.rndM m (near24 y)) - F| ≤ ulp F := by
  obtain ⟨f, e⟩ := near24_spec m hy h0 hr
  exact ⟨f, faithful_of_le e hb⟩

end Mathri.F32
