/-
The neighbour test with a width of its own (`Mathri.F64.NbrW`) with FMA or without (`nf`): without, `t·e` and `t·q`
are rounded first (`nbrWF`, `nbrTQF`), and the test allows for a second rounding of `t·q` (`nbr_tqf`).
-/
module

public import Mathri.F64.NbrW
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F64.Err

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `w = h - e·t`. -/
def nbrWF (nf : Bool) (t s e : Binary64) : Binary64 := match nf with
  | false => nbrWE t s e
  | true => ExecFloat.Binary.ofNatBits ((nbrD t s &&& 0x7ff0000000000000#64) - 0x0350000000000001#64).toNat - t * e

/-- The ends. -/
def nbrTQF (nf : Bool) (t q w : Binary64) : Binary64 × Binary64 := match nf with
  | false => nbrTQW t q w
  | true => (t + (t * q - w), t + (t * q + w))

private theorem eta_le {t : ℝ} (ht : (2 : ℝ) ^ (-900 : ℤ) ≤ t) : η ≤ t / 2 ^ 170 := by
  have h1 : η = 2 ^ (-900 : ℤ) / 2 ^ 175 := by unfold η; norm_num
  rw [h1]
  exact (div_le_div_of_nonneg_right ht (by norm_num)).trans
    (div_le_div_of_nonneg_left ((two_zpow_pos _).le.trans ht) (by norm_num) (by norm_num))

theorem nbrWF_spec (nf : Bool) {t s e : Binary64} (ft : Fin64 t) (fe : Fin64 e) (ht' : (2 : ℝ) ^ (-899 : ℤ) ≤ val t)
    (ht2 : val t ≤ 2 ^ (1001 : ℤ)) (e0 : 0 ≤ val e) (e1 : val e ≤ 1 / 2 ^ 56 - 1 / 2 ^ 90) :
    Fin64 (nbrWF nf t s e) ∧ ∃ i : ℤ, 2 ^ i * 2 ^ 53 ≤ val t ∧ 3 / 4 * 2 ^ i ≤ val (nbrWF nf t s e) ∧
      val (nbrWF nf t s e) + (val e - 1 / 2 ^ 100) * val t ≤ 2 ^ i := by
  cases nf
  · exact nbrWE_spec ft fe ht' ht2 e0 e1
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
  have eq : nbrWF true t s e = nbrHalf 0x0350000000000001#64 (ExecFloat.Binary.ofNatBits (nbrD t s).toNat) - t * e := by
    unfold nbrWF nbrHalf
    rw [toNatBits_ofNatBits64 _ (BitVec.isLt _), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [eq]
  generalize nbrHalf 0x0350000000000001#64 (ExecFloat.Binary.ofNatBits (nbrD t s).toNat) = h at *
  have hi := two_zpow_pos i
  push_cast at vh
  have hη := eta_le ht
  have m0 : 0 ≤ val t * val e := mul_nonneg t0.le e0
  have m1 : val t * val e ≤ val t * (1 / 2 ^ 56 - 1 / 2 ^ 90) := mul_le_mul_of_nonneg_left e1 t0.le
  have hb : (2 : ℝ) ^ (1001 : ℤ) * 4 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (1023 : ℤ) = 1001 + 22 by norm_num, zpow_add₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_left (by norm_num) (two_zpow_pos _).le
  have fp := mul_fin ft fe (by rw [abs_of_nonneg m0]; linarith only [m1, ht2, hb, t0])
  have ep := roundAt_err (val t * val e)
  rw [← mul_val fp, u_val, abs_of_nonneg m0] at ep
  have ep' : |val (t * e) - val t * val e| ≤ val t / 2 ^ 107 := by linarith only [ep, m1, hη, t0]
  obtain ⟨p1, p2⟩ := abs_le.1 ep'
  have z1 : 0 ≤ val h - val (t * e) := by rw [vh]; linarith only [m1, i2, hi, p2, t0]
  have z2 : val h - val (t * e) ≤ 2 ^ i := by rw [vh]; linarith only [m0, hi, p1, i2]
  have ff := sub_fin fh fp (by rw [abs_of_nonneg z1]; linarith only [z2, i1, ht2, hb, hi, t0])
  have ef := roundAt_err (val h - val (t * e))
  rw [← sub_val ff, u_val, abs_of_nonneg z1] at ef
  obtain ⟨e2, e3⟩ := abs_le.1 ef
  rw [vh] at e2 e3 z2
  exact ⟨ff, i, i1, by linarith only [e2, m1, i1, i2, hη, z2, hi, p2, t0],
    by linarith only [e3, z2, hη, hi, i1, t0, p1]⟩

/-- One end, `t + RN(p + c)` for `p = RN(t·q)` and `c = ±w`. -/
private theorem end_of {t p c f : Binary64} {κ v : ℝ} (ft : Fin64 t) (ht1 : (2 : ℝ) ^ (-900 : ℤ) ≤ val t)
    (ht2 : val t ≤ 2 ^ (1001 : ℤ)) (hκ : κ ≤ 1 / 100) (hv : |v| ≤ κ * val t)
    (ep : |val p - v| ≤ 1 / 2 ^ 53 * |v| + η) (hc : |val c| ≤ val t / 2 ^ 53)
    (hf : |val p + val c| ≤ 2 ^ (1023 : ℤ) → Fin64 f ∧ val f = Model.roundAt fmt (val p + val c)) :
    Fin64 (t + f) ∧ val (t + f) = Model.roundAt fmt (val t + val f) ∧
      |val t + val f - (v + val t + val c)| ≤ (κ / 2 ^ 52 + 1 / 2 ^ 100) * val t ∧ val t / 4 ≤ val (t + f) := by
  have ht0 : 0 < val t := (two_zpow_pos _).trans_le ht1
  have hη := eta_le ht1
  have hb : (2 : ℝ) ^ (1001 : ℤ) * 4 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (1023 : ℤ) = 1001 + 22 by norm_num, zpow_add₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_left (by norm_num) (two_zpow_pos _).le
  have hκt : κ * val t ≤ 1 / 100 * val t := mul_le_mul_of_nonneg_right hκ ht0.le
  have bp := abs_le_of_sub ep
  have hs := abs_add_le (val p) (val c)
  obtain ⟨ff, vf⟩ := hf (by linarith only [hs, bp, hv, hc, hκt, ht0, ht2, hb, hη])
  have ef := roundAt_err (val p + val c)
  rw [← vf, u_val] at ef
  have t1 := abs_add_le (val f - (val p + val c)) (val p - v)
  rw [show val f - (val p + val c) + (val p - v) = val f - (v + val c) by ring] at t1
  have ef' : |val f - (v + val c)| ≤ (κ / 2 ^ 52 + 1 / 2 ^ 100) * val t := by
    linarith only [t1, ef, ep, hs, bp, hv, hc, hκt, hη, ht0]
  have b1 := abs_le_of_sub ef'
  have b2 := abs_add_le v (val c)
  obtain ⟨f1, f2⟩ := abs_le.1 (show |val f| ≤ 1 / 10 * val t by linarith only [b1, b2, hv, hc, hκt, ht0])
  have fs := add_fin ft ff (by rw [abs_le]; constructor <;> linarith only [f1, f2, ht0, ht2, hb])
  have vs := add_val fs
  refine ⟨fs, vs, by rwa [show val t + val f - (v + val t + val c) = val f - (v + val c) by ring], ?_⟩
  have := (abs_le.1 (roundAt_err (val t + val f))).1
  rw [← vs, u_val, abs_of_pos (by linarith only [f1, ht0])] at this
  linarith only [this, f1, f2, hη, ht0]

/-- **The test** encloses strictly, for `t + t·q` within `ε·t` of `Y`. -/
theorem nbr_tqf (nf : Bool) {t q w : Binary64} {Y ε κ : ℝ} {i : ℤ} (ft : Fin64 t) (fq : Fin64 q) (fw : Fin64 w)
    (ht1 : (2 : ℝ) ^ (-900 : ℤ) ≤ val t) (ht2 : val t ≤ 2 ^ (1001 : ℤ)) (hκ : κ ≤ 1 / 100)
    (hq : |val q| ≤ κ) (i1 : 2 ^ i * 2 ^ 53 ≤ val t) (w1 : 3 / 4 * 2 ^ i ≤ val w)
    (hV : |val t * val q + val t - Y| ≤ ε * val t)
    (w2 : val w + (ε + (κ / 2 ^ (if nf then 52 else 53) + 1 / 2 ^ 100)) * val t < 2 ^ i)
    (h : nbrOK (nbrTQF nf t q w).1 (nbrTQF nf t q w).2) :
    EnclX (nbrTQF nf t q w).1 (nbrTQF nf t q w).2 Y := by
  cases nf
  · exact nbr_tqw ft fq fw ht1 ht2 (hκ.trans (by norm_num)) hq i1 w1 hV w2 h
  rw [ite_eq_left rfl] at w2
  have ht0 : 0 < val t := (two_zpow_pos _).trans_le ht1
  have hκ0 : 0 ≤ κ := (abs_nonneg _).trans hq
  have hε0 : 0 ≤ ε * val t := (abs_nonneg _).trans hV
  have s0 : 0 ≤ (κ / 2 ^ 52 + 1 / 2 ^ 100) * val t := by positivity
  have hwa : |val w| ≤ val t / 2 ^ 53 := by
    rw [abs_of_nonneg (by linarith only [w1, two_zpow_pos i])]; linarith only [w2, hε0, s0, i1]
  have hv : |val t * val q| ≤ κ * val t := by
    rw [abs_mul, abs_of_pos ht0, mul_comm κ]; exact mul_le_mul_of_nonneg_left hq ht0.le
  have big : val t ≤ 2 ^ (1023 : ℤ) := ht2.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have fp := mul_fin ft fq (hv.trans (by
    linarith only [mul_le_mul_of_nonneg_right hκ ht0.le, big, ht0]))
  have ep := roundAt_err (val t * val q)
  rw [← mul_val fp, u_val] at ep
  unfold nbrTQF at h ⊢
  dsimp only at h ⊢
  obtain ⟨fl, vl, hA, hl⟩ := end_of (c := -w) (f := t * q - w) ft ht1 ht2 hκ hv ep (by rw [val_neg fw, abs_neg]; exact hwa)
    fun b => by
      rw [val_neg fw, ← sub_eq_add_neg] at b ⊢
      have := sub_fin fp fw b; exact ⟨this, sub_val this⟩
  obtain ⟨fh, vh, hB, -⟩ := end_of (c := w) (f := t * q + w) ft ht1 ht2 hκ hv ep hwa
    fun b => by have := add_fin fp fw b; exact ⟨this, add_val this⟩
  rw [val_neg fw] at hA
  exact nbr_of_ends ht1 w1 hV w2 fl vl hA hl fh vh hB h

end Mathri.F64
