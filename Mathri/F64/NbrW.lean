/-
The neighbour test (`Mathri.F64.Nbr`) with a width of its own for each value: the ends of
`V = t + t·q` are `t + (t·q - w)` and `t + (t·q + w)`, with `w = h - e·t` for `h` half a unit of `t`'s
binade and `e` the bound of the relative error of `V` that the kernel computed.

* `nbrWE K t e`: `w`, by FMA; `nbrWE_spec`: `e·t` below `h`, but for `2^-100·t`;
* `nbr_tqw`: the test (`nbrOK`) proves the ends.
-/
module

public import Mathri.F64.Nbr
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `w = RN(h - e·t)`, `h` half a unit of `t`'s binade (less `2^-53` of itself). -/
def nbrWE (t e : Binary64) : Binary64 :=
  ExecFloat.Binary.fma t (-e) (nbrHalf 0x0350000000000001#64 t)

/-- The ends. -/
def nbrTQW (t q w : Binary64) : Binary64 × Binary64 :=
  (t + ExecFloat.Binary.fma t q (-w), t + ExecFloat.Binary.fma t q w)

theorem nbrWE_spec {t e : Binary64} (ft : Fin64 t) (fe : Fin64 e) (ht : (2 : ℝ) ^ (-900 : ℤ) ≤ val t)
    (ht2 : val t ≤ 2 ^ (1001 : ℤ)) (e0 : 0 ≤ val e) (e1 : val e ≤ 1 / 2 ^ 56 - 1 / 2 ^ 90) :
    Fin64 (nbrWE t e) ∧ ∃ i : ℤ, 2 ^ i * 2 ^ 53 ≤ val t ∧ 3 / 4 * 2 ^ i ≤ val (nbrWE t e) ∧
      val (nbrWE t e) + (val e - 1 / 2 ^ 100) * val t ≤ 2 ^ i := by
  have t0 : 0 < val t := (two_zpow_pos _).trans_le ht
  obtain ⟨fh, i, vh, i1, i2⟩ := nbrHalf_spec (K := 0x0350000000000001#64) (D := 1) (by decide)
    (by norm_num) (by norm_num) ft (by rwa [abs_of_pos t0])
  rw [abs_of_pos t0] at i1 i2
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
  have ff : Fin64 (nbrWE t e) := fma_fin ft (neg_fin fe) fh (by
    rw [val_neg fe, vh, abs_of_nonneg z1]; exact z2.trans hb)
  have vf := fma_val ff
  have ef := roundAt_err (val t * val (-e) + val (nbrHalf 0x0350000000000001#64 t))
  rw [← vf, u_val, val_neg fe, vh, abs_of_nonneg z1] at ef
  obtain ⟨e2, e3⟩ := abs_le.1 ef
  refine ⟨ff, i, i1, ?_, ?_⟩
  · show 3 / 4 * 2 ^ i ≤ val (ExecFloat.Binary.fma t (-e) (nbrHalf 0x0350000000000001#64 t))
    linarith only [e2, m1, i1, i2, hη, z2, hi]
  · show val (ExecFloat.Binary.fma t (-e) (nbrHalf 0x0350000000000001#64 t)) + _ ≤ _
    linarith only [e3, z2, hη, hi, i1, t0]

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
  have hl0 : 0 < val (t + ExecFloat.Binary.fma t q (-w)) := by linarith only [hl, ht0]
  obtain ⟨-, w1'⟩ := word_pos fl hl0
  have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits (t + ExecFloat.Binary.fma t q (-w)) := by
    by_contra hc
    have h1 := abs_val_lt_of_word (x := t + ExecFloat.Binary.fma t q (-w)) (by omega)
    rw [abs_of_pos hl0] at h1
    have h2 : (2 : ℝ) ^ (-1022 : ℤ) * 4 ≤ 2 ^ (-900 : ℤ) := by
      rw [show (-900 : ℤ) = -1022 + 122 by norm_num, zpow_add₀ (by norm_num)]
      exact mul_le_mul_of_nonneg_left (by norm_num) (two_zpow_pos _).le
    linarith only [h1, h2, hl, ht1]
  have e1 : val w = 2 ^ i * (1 - (1 - val w / 2 ^ i)) := by field_simp; ring
  have e2 : (1 - val w / 2 ^ i) * 2 ^ i = 2 ^ i - val w := by field_simp
  refine (nbr_core (δ := 1 - val w / 2 ^ i) fl fh hn (by omega) h vl vh
    (by rwa [sub_eq_add_neg]) hB e1 ?_ hV (by rw [e2]; linarith only [w2])).1
  have := (le_div_iff₀ hi).2 w1
  linarith only [this]

end Mathri.F64
