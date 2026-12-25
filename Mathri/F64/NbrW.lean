/-
The neighbour test (`Mathri.F64.Nbr`) with a width of its own for each value: the ends of
`V = t + t·q` are `t + (t·q - w)` and `t + (t·q + w)`, with `w = h - e·t` for `h` half a unit of `t`'s
binade and `e` the bound of the relative error of `V` that the kernel computed.

* `nbrWE t s e`: `w`, by FMA; `nbrWE_spec`: `e·t` below `h`, but for `2^-100·t`. The binade is that of `V`: for `s < 0`
  the one of the binary64 below `t`, the lower one where `t` is a power of two;
* `nbr_tqw`: the test (`nbrOK`) proves the ends.
-/
module

public import Mathri.F64.Nbr
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.Directed
import Mathri.F64.Interval
import Mathri.F64.Ovf

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The word of `t`, less one for a negative `s`. -/
def nbrD (t s : Binary64) : BitVec 64 :=
  BitVec.ofNat 64 (ExecFloat.Binary.toNatBits t) - BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s) >>> 63

/-- `w = RN(h - e·t)`, `h` half a unit of the binade of `nbrD t s` (less `2^-53` of itself). -/
def nbrWE (t s e : Binary64) : Binary64 :=
  ExecFloat.Binary.fma t (-e)
    (ExecFloat.Binary.ofNatBits ((nbrD t s &&& 0x7ff0000000000000#64) - 0x0350000000000001#64).toNat)

private theorem nbrWE_eq (t s e : Binary64) : nbrWE t s e = ExecFloat.Binary.fma t (-e)
    (nbrHalf 0x0350000000000001#64 (ExecFloat.Binary.ofNatBits (nbrD t s).toNat)) := by
  unfold nbrWE nbrHalf
  rw [toNatBits_ofNatBits64 _ (BitVec.isLt _), BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The binary64 of `nbrD t s` is `t` or the one below it: what the binade of the one says of the other. -/
theorem nbrD_spec {t s : Binary64} (ft : Fin64 t) (ht : (2 : ℝ) ^ (-899 : ℤ) ≤ val t) :
    Fin64 (ExecFloat.Binary.ofNatBits (nbrD t s).toNat : Binary64) ∧
      (2 : ℝ) ^ (-900 : ℤ) ≤ val (ExecFloat.Binary.ofNatBits (nbrD t s).toNat : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (nbrD t s).toNat : Binary64) ≤ val t ∧
      ∀ i : ℤ, -1074 ≤ i → val (ExecFloat.Binary.ofNatBits (nbrD t s).toNat : Binary64) < 2 ^ i → val t ≤ 2 ^ i := by
  have t0 : 0 < val t := (two_zpow_pos _).trans_le ht
  have le : (2 : ℝ) ^ (-900 : ℤ) < 2 ^ (-899 : ℤ) := zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨w0, w1⟩ := word_pos ft t0
  have hs := toNatBits_lt64 s
  have e : (nbrD t s).toNat = ExecFloat.Binary.toNatBits t ∨ (nbrD t s).toNat = ExecFloat.Binary.toNatBits t - 1 := by
    unfold nbrD
    rw [BitVec.toNat_sub, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs,
      Nat.shiftRight_eq_div_pow]
    omega
  rcases e with e | e
  · rw [e, ExecFloat.Binary.ofNatBits_toNatBits]
    exact ⟨ft, le.le.trans ht, le_rfl, fun _ _ h => h.le⟩
  · rw [e]
    obtain ⟨fp, -, p1, p2⟩ := prev_spec (.inl ⟨ft, t0⟩)
    have grid : ∀ i : ℤ, -1074 ≤ i → i ≤ 1023 → ∃ z : Binary64, Fin64 z ∧ val z = 2 ^ i := fun i h1 h2 => by
      have o := onGrid_of_int 1 i (by norm_num) h1
      rw [Int.cast_one, one_mul] at o
      refine exists_of_grid o ?_
      rw [abs_of_pos (two_zpow_pos i)]
      unfold maxR
      rw [posMax_eq]
      refine (zpow_le_zpow_right₀ (by norm_num) h2).trans ?_
      rw [show (1023 : ℤ) = 52 + 971 by norm_num, zpow_add₀ (by norm_num)]
      exact mul_le_mul_of_nonneg_right (by norm_num) (two_zpow_pos _).le
    refine ⟨fp, ?_, (p1 ft).le, fun i hi h => ?_⟩
    · obtain ⟨z, fz, vz⟩ := grid (-900) (by norm_num) (by norm_num)
      rw [← vz]; exact p2 z fz (.inr (by rw [vz]; exact le.trans_le ht))
    · by_contra hc
      rcases le_or_gt i 1023 with g | g
      · obtain ⟨z, fz, vz⟩ := grid i hi g
        have := p2 z fz (.inr (by rw [vz]; exact not_le.1 hc))
        rw [vz] at this
        exact absurd h (not_lt.2 this)
      · have m := (le_abs_self _).trans (abs_val_le_max ft)
        rw [posMax_eq] at m
        have a := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : (1024 : ℤ) ≤ i)
        have b : (9007199254740991 : ℝ) * 2 ^ (971 : ℤ) < 2 ^ (1024 : ℤ) := by
          rw [show (1024 : ℤ) = 53 + 971 by norm_num, zpow_add₀ (by norm_num)]
          exact mul_lt_mul_of_pos_right (by norm_num) (two_zpow_pos _)
        linarith only [m, a, b, not_le.1 hc]

/-- The ends. -/
def nbrTQW (t q w : Binary64) : Binary64 × Binary64 :=
  (t + ExecFloat.Binary.fma t q (-w), t + ExecFloat.Binary.fma t q w)

theorem nbrWE_spec {t s e : Binary64} (ft : Fin64 t) (fe : Fin64 e) (ht' : (2 : ℝ) ^ (-899 : ℤ) ≤ val t)
    (ht2 : val t ≤ 2 ^ (1001 : ℤ)) (e0 : 0 ≤ val e) (e1 : val e ≤ 1 / 2 ^ 56 - 1 / 2 ^ 90) :
    Fin64 (nbrWE t s e) ∧ ∃ i : ℤ, 2 ^ i * 2 ^ 53 ≤ val t ∧ 3 / 4 * 2 ^ i ≤ val (nbrWE t s e) ∧
      val (nbrWE t s e) + (val e - 1 / 2 ^ 100) * val t ≤ 2 ^ i := by
  have ht : (2 : ℝ) ^ (-900 : ℤ) ≤ val t := (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans ht'
  have t0 : 0 < val t := (two_zpow_pos _).trans_le ht
  obtain ⟨fd, d0, d1, d2⟩ := nbrD_spec (s := s) ft ht'
  have dp := (two_zpow_pos (-900)).trans_le d0
  obtain ⟨fh, i, vh, j1, j2⟩ := nbrHalf_spec (K := 0x0350000000000001#64) (D := 1) (by decide)
    (by norm_num) (by norm_num) fd (by rwa [abs_of_pos dp])
  rw [abs_of_pos dp] at j1 j2
  have i1 := j1.trans d1
  have e54 : (2 : ℝ) ^ i * 2 ^ 54 = 2 ^ (i + 54) := by rw [zpow_add₀ (by norm_num)]; norm_cast
  have i2 : val t ≤ 2 ^ i * 2 ^ 54 := by
    rw [e54] at j2 ⊢
    refine d2 _ ?_ j2
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (d0.trans_lt j2)
    omega
  rw [nbrWE_eq]
  generalize ExecFloat.Binary.ofNatBits (nbrD t s).toNat = t' at *
  have hi := two_zpow_pos i
  push_cast at vh
  have hη : η ≤ val t / 2 ^ 170 := by
    have h1 : η = 2 ^ (-900 : ℤ) / 2 ^ 175 := by unfold η; norm_num
    rw [h1]
    exact (div_le_div_of_nonneg_right ht (by norm_num)).trans
      (div_le_div_of_nonneg_left t0.le (by norm_num) (by norm_num))
  have m0 : 0 ≤ val t * val e := mul_nonneg t0.le e0
  have m1 : val t * val e ≤ val t * (1 / 2 ^ 56 - 1 / 2 ^ 90) := mul_le_mul_of_nonneg_left e1 t0.le
  have z1 : 0 ≤ val t * -val e + 2 ^ i * (1 - 1 / 2 ^ 53) := by linarith only [m1, i2, hi]
  have z2 : val t * -val e + 2 ^ i * (1 - 1 / 2 ^ 53) ≤ 2 ^ i := by linarith only [m0, hi]
  have hb : (2 : ℝ) ^ i ≤ 2 ^ (1023 : ℤ) := by
    have h1 : (2 : ℝ) ^ (1001 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith only [h1, ht2, i1, hi]
  have ff : Fin64 (ExecFloat.Binary.fma t (-e) (nbrHalf 0x0350000000000001#64 t')) := fma_fin ft (neg_fin fe) fh (by
    rw [val_neg fe, vh, abs_of_nonneg z1]; exact z2.trans hb)
  have vf := fma_val ff
  have ef := roundAt_err (val t * val (-e) + val (nbrHalf 0x0350000000000001#64 t'))
  rw [← vf, u_val, val_neg fe, vh, abs_of_nonneg z1] at ef
  obtain ⟨e2, e3⟩ := abs_le.1 ef
  refine ⟨ff, i, i1, ?_, ?_⟩
  · show 3 / 4 * 2 ^ i ≤ val (ExecFloat.Binary.fma t (-e) (nbrHalf 0x0350000000000001#64 t'))
    linarith only [e2, m1, i1, i2, hη, z2, hi]
  · show val (ExecFloat.Binary.fma t (-e) (nbrHalf 0x0350000000000001#64 t')) + _ ≤ _
    linarith only [e3, z2, hη, hi, i1, t0]

/-- The test on the ends `RN(A)` and `RN(B)`, `A` and `B` within `δ·t` of `t + t·q ∓ w`. -/
theorem nbr_of_ends {t lo hi : Binary64} {Y ε δ v w A B : ℝ} {i : ℤ} (ht1 : (2 : ℝ) ^ (-900 : ℤ) ≤ val t)
    (w1 : 3 / 4 * 2 ^ i ≤ w) (hV : |v + val t - Y| ≤ ε * val t) (w2 : w + (ε + δ) * val t < 2 ^ i)
    (fl : Fin64 lo) (vl : val lo = Model.roundAt fmt A) (hA : |A - (v + val t + -w)| ≤ δ * val t)
    (hl : val t / 4 ≤ val lo) (fh : Fin64 hi) (vh : val hi = Model.roundAt fmt B)
    (hB : |B - (v + val t + w)| ≤ δ * val t) (h : nbrOK lo hi) : EnclX lo hi Y := by
  have ht0 : 0 < val t := (two_zpow_pos _).trans_le ht1
  have hi' := two_zpow_pos i
  have hl0 : 0 < val lo := by linarith only [hl, ht0]
  obtain ⟨-, w1'⟩ := word_pos fl hl0
  have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits lo := by
    by_contra hc
    have h1 := abs_val_lt_of_word (x := lo) (by omega)
    rw [abs_of_pos hl0] at h1
    have h2 : (2 : ℝ) ^ (-1022 : ℤ) * 4 ≤ 2 ^ (-900 : ℤ) := by
      rw [show (-900 : ℤ) = -1022 + 122 by norm_num, zpow_add₀ (by norm_num)]
      exact mul_le_mul_of_nonneg_left (by norm_num) (two_zpow_pos _).le
    linarith only [h1, h2, hl, ht1]
  have e1 : w = 2 ^ i * (1 - (1 - w / 2 ^ i)) := by field_simp; ring
  have e2 : (1 - w / 2 ^ i) * 2 ^ i = 2 ^ i - w := by field_simp
  refine (nbr_core (δ := 1 - w / 2 ^ i) fl fh hn (by omega) h vl vh
    (by rwa [sub_eq_add_neg]) hB e1 ?_ hV (by rw [e2]; linarith only [w2])).1
  have := (le_div_iff₀ hi').2 w1
  linarith only [this]

/-- **The test** encloses strictly, for `t + t·q` within `ε·t` of `Y`. -/
theorem nbr_tqw {t q w : Binary64} {Y ε κ : ℝ} {i : ℤ} (ft : Fin64 t) (fq : Fin64 q) (fw : Fin64 w)
    (ht1 : (2 : ℝ) ^ (-900 : ℤ) ≤ val t) (ht2 : val t ≤ 2 ^ (1001 : ℤ)) (hκ : κ ≤ 1 / 2)
    (hq : |val q| ≤ κ) (i1 : 2 ^ i * 2 ^ 53 ≤ val t) (w1 : 3 / 4 * 2 ^ i ≤ val w)
    (hV : |val t * val q + val t - Y| ≤ ε * val t)
    (w2 : val w + (ε + (κ / 2 ^ 53 + 1 / 2 ^ 100)) * val t < 2 ^ i)
    (h : nbrOK (nbrTQW t q w).1 (nbrTQW t q w).2) :
    EnclX (nbrTQW t q w).1 (nbrTQW t q w).2 Y := by
  have ht0 : 0 < val t := (two_zpow_pos _).trans_le ht1
  have ht9 : (2 : ℝ) ^ (-960 : ℤ) ≤ val t := (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans ht1
  have hi := two_zpow_pos i
  have hκ0 : 0 ≤ κ := (abs_nonneg _).trans hq
  have hε0 : 0 ≤ ε * val t := (abs_nonneg _).trans hV
  have s0 : 0 ≤ (κ / 2 ^ 53 + 1 / 2 ^ 100) * val t := by positivity
  have hw2 : val w ≤ 2 ^ i := by linarith only [w2, hε0, s0]
  have hwa : |val w| ≤ val t / 2 ^ 53 := by
    rw [abs_of_nonneg (by linarith only [w1, hi])]; linarith only [hw2, i1]
  obtain ⟨fl, A, vl, hA, hl⟩ := nbr_end ft fq (neg_fin fw) ht9 ht2 hκ hq
    (by rw [val_neg fw, abs_neg]; exact hwa)
  obtain ⟨fh, B, vh, hB, -⟩ := nbr_end ft fq fw ht9 ht2 hκ hq hwa
  rw [val_neg fw] at hA
  unfold nbrTQW at h ⊢
  dsimp only at h ⊢
  exact nbr_of_ends ht1 w1 hV w2 fl vl hA hl fh vh hB h

end Mathri.F64
