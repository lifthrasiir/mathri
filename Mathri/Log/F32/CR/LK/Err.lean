/-
The error of the kernel `LK` (`Mathri.Log.LK.lkKerM`) in any rounding mode, from what its words
promise (`Mathri.Log.LK.OK`): for a finite `v` with `2^-150 ≤ v < 2^129`,

    r + 2^-42 ≤ λ·log v ≤ r + 2^-38 - 2^-42

(`lkKerM_spec`), and `λ·log v ≤ rnd64(r + 2^-38)` in any mode (`lkHiM_spec`). The parts:

* the reduction `v = 2^(E-1023)·z` is read off the word of `v` (`lk_word`), and with `ω = z·R - 1`

      λ·log v = E·λ·log 2 + (-λ·log R - 1023·λ·log 2) + λ·log (1 + ω);

* `w` is within `2^-50` of `λ·ω` (`lk_w`), the polynomial within `2^-47` of `λ` times the cubic of
  `Mathri.Log.LK.cubic_err` (`lk_poly`), and `T` within `2^-41.9` of the first two terms less
  `2^-39` (`lk_T`).
-/
module

public import Mathri.Log.F32.CR.LK.Fn
public import Mathri.Log.F32.CR.LK.Real
public import Mathri.F64.Bits
import Mathri.F64.Scale
import Mathri.F64.Err
import Mathri.Log2.Red
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Log.LK

open Mathri.IR Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-! ## What the words promise -/

/-- The row `j`: `R`, `P ≈ λ·R` and `L ≈ -λ·log R - 1023·λ·log 2 - 2^-39`. -/
def RowOK (lam : ℝ) (j : ℕ) (p l : Binary64) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
    (∀ z : ℝ, 1 + (j : ℝ) / 256 ≤ z → z ≤ 1 + ((j : ℝ) + 1) / 256 → |z * r - 1| ≤ 1 / 509) ∧
    Fin64 p ∧ |val p - lam * r| ≤ 1 / 2 ^ 52 ∧
    Fin64 l ∧ |val l - (-(lam * Real.log r) - 1023 * (lam * Real.log 2) - 1 / 2 ^ 39)| ≤ 1 / 2 ^ 43

/-- The words of a base with `λ = 1 / log b`. -/
structure OK (lam : ℝ) (W : Words) : Prop where
  lam0 : 2 / 5 ≤ lam
  lam1 : lam ≤ 3 / 2
  nlam : Fin64 (f64w W.nlam) ∧ |val (f64w W.nlam) + lam| ≤ 1 / 2 ^ 52
  k : Fin64 (f64w W.k) ∧ |val (f64w W.k) - lam * Real.log 2| ≤ 1 / 2 ^ 53
  q0 : Fin64 (f64w W.q0) ∧ |lam * val (f64w W.q0) - (-1 / 2 - cA)| ≤ 1 / 2 ^ 50
  q1 : Fin64 (f64w W.q1) ∧ |lam ^ 2 * val (f64w W.q1) - (1 / 3 + cB)| ≤ 1 / 2 ^ 50
  len : W.tab.length = 512
  row : ∀ j < 256, RowOK lam j (ExecFloat.Binary.ofNatBits (W.tab.getD (2 * j) 0).toNat)
    (ExecFloat.Binary.ofNatBits (W.tab.getD (2 * j + 1) 0).toNat)

/-! ## The word -/

/-- The bits the kernel takes from the word `iv < 2^63`. -/
private theorem lk_bits {iv : ℕ} (h : iv < 2 ^ 63) :
    ((BitVec.ofNat 64 iv) >>> 52).toNat = iv / 2 ^ 52 ∧
      (rowIx (BitVec.ofNat 64 iv)).toNat = 2 * (iv % 2 ^ 52 / 2 ^ 44) ∧
      (rowIx (BitVec.ofNat 64 iv) ||| 1#32).toNat = 2 * (iv % 2 ^ 52 / 2 ^ 44) + 1 ∧
      ((BitVec.ofNat 64 iv &&& 0x000fffffffffffff#64) ||| 0x3ff0000000000000#64).toNat =
        iv % 2 ^ 52 + 1023 * 2 ^ 52 := by
  have hiv : (BitVec.ofNat 64 iv).toNat = iv := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hr : (rowIx (BitVec.ofNat 64 iv)).toNat = 2 * (iv % 2 ^ 52 / 2 ^ 44) := by
    unfold rowIx
    have e : (510#32).toNat = (2 ^ 8 - 1) <<< 1 := by decide
    rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hiv,
      Nat.shiftRight_eq_div_pow, e]
    have : iv / 2 ^ 43 % 2 ^ 32 &&& (2 ^ 8 - 1) <<< 1 =
        ((iv / 2 ^ 43 % 2 ^ 32) >>> 1 &&& (2 ^ 8 - 1)) <<< 1 := by
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
      rcases Nat.lt_or_ge i 1 with h | h
      · simp [show ¬ 1 ≤ i by omega]
      · simp [h, show 1 + (i - 1) = i by omega]
    rw [this, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    omega
  refine ⟨by rw [BitVec.toNat_ushiftRight, hiv, Nat.shiftRight_eq_div_pow], hr, ?_, ?_⟩
  · rw [BitVec.toNat_or, hr, show (1#32).toNat = 1 from rfl, mul_comm,
      ← Nat.pow_one 2, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (by norm_num)]
  · rw [BitVec.toNat_or, BitVec.toNat_and, hiv,
      show (0x000fffffffffffff#64).toNat = 2 ^ 52 - 1 by decide,
      show (0x3ff0000000000000#64).toNat = 1023 <<< 52 by decide, Nat.and_two_pow_sub_one_eq_mod,
      Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by norm_num)), Nat.shiftLeft_eq]
    omega

/-- **The reduction**, on the word `iv` of a finite `v` with `2^-150 ≤ v < 2^129`. -/
theorem lk_word {v : Binary64} (fv : Fin64 v) (h1 : (2 : ℝ) ^ (-150 : ℤ) ≤ val v)
    (h2 : val v < (2 : ℝ) ^ (129 : ℤ)) :
    ∃ (E j : ℕ), 873 ≤ E ∧ E ≤ 1151 ∧ j < 256 ∧ (bits64 v >>> 52).toNat = E ∧
      (rowIx (bits64 v)).toNat = 2 * j ∧ (rowIx (bits64 v) ||| 1#32).toNat = 2 * j + 1 ∧
      Fin64 (sigF (bits64 v)) ∧ 1 ≤ val (sigF (bits64 v)) ∧ val (sigF (bits64 v)) ≤ 2 ∧
      1 + (j : ℝ) / 256 ≤ val (sigF (bits64 v)) ∧
      val (sigF (bits64 v)) ≤ 1 + ((j : ℝ) + 1) / 256 ∧
      val v = 2 ^ ((E : ℤ) - 1023) * val (sigF (bits64 v)) := by
  have hpos : 0 < val v := lt_of_lt_of_le (by positivity) h1
  obtain ⟨w1, w2, w3⟩ := pos_word fv (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) h1)
  set iv := ExecFloat.Binary.toNatBits v with hiv
  obtain ⟨b1, b2⟩ := wordAbs_bounds iv
  rw [← w3] at b1 b2
  have e1 : (873 : ℤ) ≤ ((iv / 2 ^ 52 : ℕ) : ℤ) := by
    by_contra h
    push Not at h
    have : (2 : ℝ) ^ (((iv / 2 ^ 52 : ℕ) : ℤ) - 1022) ≤ 2 ^ (-150 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact absurd h1 (not_le.2 (b2.trans_le this))
  have e2 : ((iv / 2 ^ 52 : ℕ) : ℤ) ≤ 1151 := by
    by_contra h
    push Not at h
    have : (2 : ℝ) ^ (129 : ℤ) ≤ 2 ^ (((iv / 2 ^ 52 : ℕ) : ℤ) - 1023) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact absurd h2 (not_lt.2 (this.trans b1))
  have h63 : iv < 2 ^ 63 := by omega
  obtain ⟨k1, k2, k3, k4⟩ := lk_bits h63
  set f := iv % 2 ^ 52 with hf
  have hf52 : f < 2 ^ 52 := Nat.mod_lt _ (by norm_num)
  obtain ⟨fz, vz⟩ := Mathri.Log2.f64_word (a := f + 1023 * 2 ^ 52) (by omega) (by omega)
  have ez : wordAbs (f + 1023 * 2 ^ 52) = 1 + (f : ℝ) / 2 ^ 52 := by
    unfold wordAbs
    rw [show (f + 1023 * 2 ^ 52) % 2 ^ 52 = f by omega, show (f + 1023 * 2 ^ 52) / 2 ^ 52 = 1023 by omega]
    push_cast
    norm_num; ring
  have ev : val v = 2 ^ (((iv / 2 ^ 52 : ℕ) : ℤ) - 1023) * (1 + (f : ℝ) / 2 ^ 52) := by
    rw [w3]; unfold wordAbs
    rw [← hf, show (((iv / 2 ^ 52 : ℕ) : ℤ) - 1075) = (((iv / 2 ^ 52 : ℕ) : ℤ) - 1023) + (-52) by ring,
      zpow_add₀ (by norm_num), zpow_neg]
    push_cast; norm_num; ring
  have hj : f / 2 ^ 44 * 2 ^ 44 ≤ f ∧ f < (f / 2 ^ 44 + 1) * 2 ^ 44 := by omega
  have hj1 : ((f / 2 ^ 44 : ℕ) : ℝ) * 2 ^ 44 ≤ f := by exact_mod_cast hj.1
  have hj2 : (f : ℝ) < (((f / 2 ^ 44 : ℕ) : ℝ) + 1) * 2 ^ 44 := by exact_mod_cast hj.2
  have hf0 : (0 : ℝ) ≤ f := Nat.cast_nonneg f
  have hf1 : (f : ℝ) ≤ 2 ^ 52 := by exact_mod_cast hf52.le
  have hs : val (sigF (bits64 v)) = 1 + (f : ℝ) / 2 ^ 52 := by
    unfold sigF; rw [k4, vz, ez]
  refine ⟨iv / 2 ^ 52, f / 2 ^ 44, by omega, by omega, by omega, k1, k2, k3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold sigF; rw [k4]; exact fz
  · rw [hs]; linarith only [show 0 ≤ (f : ℝ) / 2 ^ 52 by positivity]
  · rw [hs]
    have : (f : ℝ) / 2 ^ 52 ≤ 1 := by rw [div_le_iff₀ (by norm_num)]; linarith only [hf1]
    linarith only [this]
  · rw [hs]
    have : ((f / 2 ^ 44 : ℕ) : ℝ) / 256 ≤ (f : ℝ) / 2 ^ 52 := by
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
      linarith only [hj1]
    linarith only [this]
  · rw [hs]
    have : (f : ℝ) / 2 ^ 52 ≤ (((f / 2 ^ 44 : ℕ) : ℝ) + 1) / 256 := by
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
      linarith only [hj2]
    linarith only [this]
  · rw [hs]; exact ev

/-! ## The operations -/

/-- One rounding in any mode, with the numbers of this file: `|z| ≤ B`. -/
theorem rnd_le {r z B : ℝ} (h : |r - z| ≤ 2 * u * |z| + 2 * η) (hz : |z| ≤ B) :
    |r - z| ≤ B / 2 ^ 52 + 1 / 2 ^ 190 := by
  have hη := η_le
  have e : 2 * u * |z| = |z| / 2 ^ 52 := by rw [u_val]; ring
  have h1 : |z| / 2 ^ 52 ≤ B / 2 ^ 52 := div_le_div_of_nonneg_right hz (by norm_num)
  rw [e] at h
  linarith only [h, h1, hη, show 2 * ((1 : ℝ) / 2 ^ 200) ≤ 1 / 2 ^ 190 by norm_num]

/-- `w = fma(z, P, -λ)` against `λ·ω`, `ω = z·R - 1`. -/
theorem lk_w (m : Mode) {Z P N : Binary64} {lam r : ℝ} (l1 : lam ≤ 3 / 2) (l0 : 0 < lam)
    (fZ : Fin64 Z) (z1 : 1 ≤ val Z) (z2 : val Z ≤ 2) (r0 : 0 < r) (r1 : r ≤ 1)
    (hω : |val Z * r - 1| ≤ 1 / 509)
    (fP : Fin64 P) (hP : |val P - lam * r| ≤ 1 / 2 ^ 52)
    (fN : Fin64 N) (hN : |val N + lam| ≤ 1 / 2 ^ 52) :
    Fin64 (fma64M m Z P N) ∧ |val (fma64M m Z P N) - lam * (val Z * r - 1)| ≤ 1 / 2 ^ 50 := by
  have hlr : lam * r ≤ 3 / 2 := by nlinarith only [l1, l0, r0, r1]
  have hlr0 : 0 < lam * r := mul_pos l0 r0
  have aZ : |val Z| ≤ 2 := abs_le.2 ⟨by linarith only [z1], z2⟩
  have aP : |val P| ≤ 2 := by
    rw [abs_le] at hP ⊢; constructor <;> linarith only [hP.1, hP.2, hlr, hlr0,
      show (1 : ℝ) / 2 ^ 52 ≤ 1 / 2 by norm_num]
  have aN : |val N| ≤ 2 := by
    rw [abs_le] at hN ⊢; constructor <;> linarith only [hN.1, hN.2, l0, l1,
      show (1 : ℝ) / 2 ^ 52 ≤ 1 / 2 by norm_num]
  obtain ⟨f, e, -⟩ := rm_fma m fZ fP fN aZ aP aN (by norm_num)
  refine ⟨f, ?_⟩
  have hd : |val Z * (val P - lam * r)| ≤ 2 * (1 / 2 ^ 52) := pm aZ hP
  have hl : |lam * (val Z * r - 1)| ≤ 3 / 2 * (1 / 509) :=
    pm (abs_le.2 ⟨by linarith only [l0], l1⟩) hω
  have ez : val Z * val P + val N =
      lam * (val Z * r - 1) + (val Z * (val P - lam * r) + (val N + lam)) := by ring
  have hz : |val Z * val P + val N - lam * (val Z * r - 1)| ≤ 3 / 2 ^ 52 := by
    rw [ez, add_sub_cancel_left]
    exact (abs_add_le _ _).trans (by linarith only [hd, hN])
  have hzb : |val Z * val P + val N| ≤ 1 / 100 :=
    (abs_le_of_sub hz).trans (by linarith only [hl,
      show (3 : ℝ) / 2 * (1 / 509) + 3 / 2 ^ 52 ≤ 1 / 100 by norm_num])
  have h1 := rnd_le e hzb
  rw [abs_le] at h1 hz ⊢
  constructor <;> linarith only [h1.1, h1.2, hz.1, hz.2,
    show (1 : ℝ) / 100 / 2 ^ 52 + 1 / 2 ^ 190 + 3 / 2 ^ 52 ≤ 1 / 2 ^ 50 by norm_num]

/-- The exact polynomial at `w`, within `ε` of `λ·ω`, against `λ` times the cubic at `ω`. -/
theorem poly_near {w lam o Q0 Q1 C2 C3 ε : ℝ} (hε : ε ≤ 1 / 2 ^ 40) (l0 : 0 < lam) (l1 : lam ≤ 3 / 2)
    (ho : |o| ≤ 1 / 509) (hw : |w - lam * o| ≤ ε) (b0 : |Q0| ≤ 2) (b1 : |Q1| ≤ 3)
    (h0 : |lam * Q0 - C2| ≤ 1 / 2 ^ 50) (h1 : |lam ^ 2 * Q1 - C3| ≤ 1 / 2 ^ 50) :
    |w * w * (w * Q1 + Q0) + w - lam * (o + C2 * o ^ 2 + C3 * o ^ 3)| ≤ ε * (11 / 10) + 1 / 2 ^ 50 := by
  have al : |lam| ≤ 3 / 2 := abs_le.2 ⟨by linarith only [l0], l1⟩
  have aW : |lam * o| ≤ 1 / 339 := (pm al ho).trans (by norm_num)
  have aw : |w| ≤ 1 / 338 := (abs_le_of_sub hw).trans (by
    linarith only [aW, hε, show (1 : ℝ) / 339 + 1 / 2 ^ 40 ≤ 1 / 338 by norm_num])
  set W := lam * o with hWd
  have e : w * w * (w * Q1 + Q0) + w - lam * (o + C2 * o ^ 2 + C3 * o ^ 3) =
      (w - W) * (1 + Q0 * (w + W) + Q1 * (w * w + w * W + W * W)) +
        lam * (o * o) * (lam * Q0 - C2) + lam * (o * (o * o)) * (lam ^ 2 * Q1 - C3) := by
    rw [hWd]; ring
  have s1 : |w + W| ≤ 1 / 338 + 1 / 339 := (abs_add_le _ _).trans (add_le_add aw aW)
  have s2 : |w * w + w * W + W * W| ≤ 3 * (1 / 338 * (1 / 338)) := by
    have t1 := pm aw aw
    have t2 := pm aw aW
    have t3 := pm aW aW
    refine (abs_add_le _ _).trans ?_
    have := abs_add_le (w * w) (w * W)
    linarith only [t1, t2, t3, this, show (1 : ℝ) / 338 * (1 / 339) + 1 / 339 * (1 / 339) ≤
      2 * (1 / 338 * (1 / 338)) by norm_num]
  have f1 : |1 + Q0 * (w + W) + Q1 * (w * w + w * W + W * W)| ≤ 11 / 10 := by
    have t1 := pm b0 s1
    have t2 := pm b1 s2
    refine (abs_add_le _ _).trans ?_
    have := abs_add_le 1 (Q0 * (w + W))
    rw [abs_one] at this
    linarith only [t1, t2, this, show 1 + (2 : ℝ) * (1 / 338 + 1 / 339) +
      3 * (3 * (1 / 338 * (1 / 338))) ≤ 11 / 10 by norm_num]
  have g1 := pm hw f1
  have g2 := pm (pm al (pm ho ho)) h0
  have g3 := pm (pm al (pm ho (pm ho ho))) h1
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have := abs_add_le ((w - W) * (1 + Q0 * (w + W) + Q1 * (w * w + w * W + W * W)))
    (lam * (o * o) * (lam * Q0 - C2))
  linarith only [this, g1, g2, g3, show
    3 / 2 * (1 / 509 * (1 / 509)) * (1 / 2 ^ 50) +
    3 / 2 * (1 / 509 * (1 / 509 * (1 / 509))) * (1 / 2 ^ 50) ≤ (1 : ℝ) / 2 ^ 50 by norm_num]

/-- The polynomial in any mode against `λ·log (1 + ω)`. -/
theorem lk_poly (m : Mode) {W : Words} {lam : ℝ} (h : OK lam W) {w : Binary64} {o : ℝ}
    (fw : Fin64 w) (ho : |o| ≤ 1 / 509) (hw : |val w - lam * o| ≤ 1 / 2 ^ 50) :
    Fin64 (lkPM m W w) ∧ |val (lkPM m W w) - lam * Real.log (1 + o)| ≤ 98 / 10 ^ 14 ∧
      |val (lkPM m W w)| ≤ 1 / 100 := by
  obtain ⟨l0, l1, -, -, ⟨f0, h0⟩, ⟨f1, h1⟩, -, -⟩ := h
  have lp : 0 < lam := by linarith only [l0]
  have al : |lam| ≤ 3 / 2 := abs_le.2 ⟨by linarith only [l0], l1⟩
  have b0 : |val (f64w W.q0)| ≤ 2 := by
    have : |lam * val (f64w W.q0)| ≤ 2 / 5 * 2 := by
      refine (abs_le_of_sub h0).trans ?_
      rw [abs_of_neg (by unfold cA; norm_num)]; unfold cA; norm_num
    rw [abs_mul, abs_of_pos lp] at this
    nlinarith only [this, l0, abs_nonneg (val (f64w W.q0))]
  have b1 : |val (f64w W.q1)| ≤ 3 := by
    have l2 : (2 / 5) ^ 2 ≤ lam ^ 2 := pow_le_pow_left₀ (by norm_num) l0 2
    have : |lam ^ 2 * val (f64w W.q1)| ≤ (2 / 5) ^ 2 * 3 := by
      refine (abs_le_of_sub h1).trans ?_
      rw [abs_of_pos (by unfold cB; norm_num)]; unfold cB; norm_num
    rw [abs_mul, abs_of_pos (pow_pos lp 2)] at this
    nlinarith only [this, l2, abs_nonneg (val (f64w W.q1))]
  have aw : |val w| ≤ 1 / 338 := (abs_le_of_sub hw).trans (by
    linarith only [pm al ho, show (3 : ℝ) / 2 * (1 / 509) + 1 / 2 ^ 50 ≤ 1 / 338 by norm_num])
  obtain ⟨fs, es, bs⟩ := rm_mul m fw fw aw aw (by norm_num)
  obtain ⟨fq, eq, bq⟩ := rm_fma m fw f1 f0 aw b1 b0 (by norm_num)
  have es' := rnd_le es (pm aw aw)
  have zq : |val w * val (f64w W.q1) + val (f64w W.q0)| ≤ 3 :=
    (abs_add_le _ _).trans (by linarith only [pm aw b1, b0, show (1 : ℝ) / 338 * 3 + 2 ≤ 3 by norm_num])
  have eq' := rnd_le eq zq
  set s := val (mul64M m w w) with hs
  set q := val (fma64M m w (f64w W.q1) (f64w W.q0)) with hq
  have as' : |s| ≤ 1 / 50000 := (abs_le_of_sub es').trans (by
    linarith only [pm aw aw, show (1 : ℝ) / 338 * (1 / 338) + (1 / 338 * (1 / 338) / 2 ^ 52 +
      1 / 2 ^ 190) ≤ 1 / 50000 by norm_num])
  have aq : |q| ≤ 4 := (abs_le_of_sub eq').trans (by
    linarith only [zq, show (3 : ℝ) + (3 / 2 ^ 52 + 1 / 2 ^ 190) ≤ 4 by norm_num])
  obtain ⟨fp, ep, -⟩ := rm_fma m fs fq fw as' aq aw (by norm_num)
  have zp : |s * q + val w| ≤ 1 / 200 := (abs_add_le _ _).trans (by
    linarith only [pm as' aq, aw, show (1 : ℝ) / 50000 * 4 + 1 / 338 ≤ 1 / 200 by norm_num])
  have ep' := rnd_le ep zp
  have hsq : |s * q - val w * val w * (val w * val (f64w W.q1) + val (f64w W.q0))| ≤ 1 / 2 ^ 60 := by
    refine (err_mul es' eq' (pm aw aw) aq).trans ?_
    norm_num
  have hn := (poly_near (by norm_num) lp l1 ho hw b0 b1 h0 h1).trans
    (by norm_num : (1 : ℝ) / 2 ^ 50 * (11 / 10) + 1 / 2 ^ 50 ≤ 3 / 2 ^ 50)
  have hc := pm al (cubic_err ho)
  have e2 : lam * (o + (-1 / 2 - (cA : ℝ)) * o ^ 2 + (1 / 3 + (cB : ℝ)) * o ^ 3 - Real.log (1 + o)) =
      lam * (o + (-1 / 2 - (cA : ℝ)) * o ^ 2 + (1 / 3 + (cB : ℝ)) * o ^ 3) -
        lam * Real.log (1 + o) := by ring
  rw [e2] at hc
  have hp : lkPM m W w = fma64M m (mul64M m w w) (fma64M m w (f64w W.q1) (f64w W.q0)) w := rfl
  rw [hp]
  refine ⟨fp, ?_, (abs_le_of_sub ep').trans (by
    linarith only [zp, show (1 : ℝ) / 200 + (1 / 200 / 2 ^ 52 + 1 / 2 ^ 190) ≤ 1 / 100 by norm_num])⟩
  rw [abs_le] at ep' hsq hn hc ⊢
  constructor <;> linarith only [ep'.1, ep'.2, hsq.1, hsq.2, hn.1, hn.2, hc.1, hc.2,
    show (1 : ℝ) / 200 / 2 ^ 52 + 1 / 2 ^ 190 + 1 / 2 ^ 60 + 3 / 2 ^ 50 + 3 / 2 * (65 / 10 ^ 14) ≤
      98 / 10 ^ 14 by norm_num]

/-- `T = fma(E, λ·log 2, L)`. -/
theorem lk_T (m : Mode) {W : Words} {lam : ℝ} (h : OK lam W) {E : ℕ} (hE1 : 873 ≤ E)
    (hE2 : E ≤ 1151) {A L : Binary64} {r : ℝ} (fA : Fin64 A) (vA : val A = E)
    (fL : Fin64 L)
    (hL : |val L - (-(lam * Real.log r) - 1023 * (lam * Real.log 2) - 1 / 2 ^ 39)| ≤ 1 / 2 ^ 43)
    (hr : |lam * Real.log r| ≤ 2) :
    Fin64 (fma64M m A (f64w W.k) L) ∧
      |val (fma64M m A (f64w W.k) L) -
        (((E : ℝ) - 1023) * (lam * Real.log 2) - lam * Real.log r - 1 / 2 ^ 39)| ≤ 32 / 10 ^ 14 ∧
      |val (fma64M m A (f64w W.k) L)| ≤ 170 := by
  obtain ⟨l0, l1, -, ⟨fk, hk⟩, -, -, -, -⟩ := h
  have hln := Mathri.Real.log2_lt
  have hln0 := Mathri.Real.log2_pos
  have hE1' : (873 : ℝ) ≤ E := by exact_mod_cast hE1
  have hE2' : (E : ℝ) ≤ 1151 := by exact_mod_cast hE2
  set c := lam * Real.log 2 with hc
  have c0 : 0 < c := mul_pos (by linarith only [l0]) hln0
  have c1 : c ≤ 21 / 20 := by
    have := mul_le_mul l1 hln.le hln0.le (by norm_num)
    linarith only [this, hc]
  have aA : |val A| ≤ 1151 := by rw [vA, abs_of_nonneg (by linarith only [hE1'])]; exact hE2'
  have aK : |val (f64w W.k)| ≤ 2 := (abs_le_of_sub hk).trans (by
    rw [abs_of_pos c0]; linarith only [c1, show (21 : ℝ) / 20 + 1 / 2 ^ 53 ≤ 2 by norm_num])
  have aL : |val L| ≤ 1100 := by
    rw [abs_le] at hL hr ⊢
    constructor <;> linarith only [hL.1, hL.2, hr.1, hr.2, c0, c1,
      show (0 : ℝ) < 1 / 2 ^ 39 by norm_num, show (1 : ℝ) / 2 ^ 39 + 1 / 2 ^ 43 ≤ 1 by norm_num]
  obtain ⟨f, e, -⟩ := rm_fma m fA fk fL aA aK aL (by norm_num)
  have d1 : |(E : ℝ) * (val (f64w W.k) - c)| ≤ 1151 * (1 / 2 ^ 53) := pm (vA ▸ aA) hk
  have e0 : val A * val (f64w W.k) + val L = ((E : ℝ) - 1023) * c - lam * Real.log r - 1 / 2 ^ 39 +
      ((E : ℝ) * (val (f64w W.k) - c) + (val L - (-(lam * Real.log r) - 1023 * c - 1 / 2 ^ 39))) := by
    rw [vA]; ring
  have d2 : |val A * val (f64w W.k) + val L -
      (((E : ℝ) - 1023) * c - lam * Real.log r - 1 / 2 ^ 39)| ≤ 1151 * (1 / 2 ^ 53) + 1 / 2 ^ 43 := by
    rw [e0, add_sub_cancel_left]
    exact (abs_add_le _ _).trans (add_le_add d1 hL)
  have d3 : |((E : ℝ) - 1023) * c - lam * Real.log r - 1 / 2 ^ 39| ≤ 165 := by
    have t : |((E : ℝ) - 1023) * c| ≤ 150 * (21 / 20) :=
      pm (abs_le.2 ⟨by linarith only [hE1'], by linarith only [hE2']⟩)
        (abs_le.2 ⟨by linarith only [c0], c1⟩)
    rw [abs_le] at t hr ⊢
    constructor <;> linarith only [t.1, t.2, hr.1, hr.2,
      show (0 : ℝ) < 1 / 2 ^ 39 by norm_num, show (1 : ℝ) / 2 ^ 39 ≤ 1 by norm_num]
  have d4 : |val A * val (f64w W.k) + val L| ≤ 166 := (abs_le_of_sub d2).trans (by
    linarith only [d3, show (1151 : ℝ) * (1 / 2 ^ 53) + 1 / 2 ^ 43 ≤ 1 by norm_num])
  have h1 := rnd_le e d4
  refine ⟨f, ?_, (abs_le_of_sub h1).trans (by
    linarith only [d4, show (166 : ℝ) / 2 ^ 52 + 1 / 2 ^ 190 ≤ 1 by norm_num])⟩
  rw [abs_le] at h1 d2 ⊢
  constructor <;> linarith only [h1.1, h1.2, d2.1, d2.2, show (166 : ℝ) / 2 ^ 52 + 1 / 2 ^ 190 +
    (1151 * (1 / 2 ^ 53) + 1 / 2 ^ 43) ≤ 32 / 10 ^ 14 by norm_num]

/-! ## The kernel -/

/-- **The kernel in any mode**: `r ≤ λ·log v ≤ r + 2^-38`, with `2^-42` to spare on both sides. -/
theorem lkKerM_spec (m : Mode) {W : Words} {lam : ℝ} (h : OK lam W) {v : Binary64}
    (fv : Fin64 v) (h1 : (2 : ℝ) ^ (-150 : ℤ) ≤ val v) (h2 : val v < (2 : ℝ) ^ (129 : ℤ)) :
    Fin64 (lkKerM m W v) ∧ |val (lkKerM m W v)| ≤ 180 ∧
      val (lkKerM m W v) + 1 / 2 ^ 42 ≤ lam * Real.log (val v) ∧
      lam * Real.log (val v) ≤ val (lkKerM m W v) + 1 / 2 ^ 38 - 1 / 2 ^ 42 := by
  obtain ⟨E, j, hE1, hE2, hj, kE, kj, kj1, fZ, z1, z2, zl, zh, hv⟩ := lk_word fv h1 h2
  obtain ⟨r, r0, r1, hω, fP, hP, fL, hL⟩ := h.row j hj
  set Z := sigF (bits64 v) with hZ
  have hw0 := hω _ zl zh
  have lp : 0 < lam := by linarith only [h.lam0]
  have tP : tabAt W.tab (rowIx (bits64 v)) =
      ExecFloat.Binary.ofNatBits (W.tab.getD (2 * j) 0).toNat := by
    unfold tabAt; rw [kj, h.len, Nat.mod_eq_of_lt (by omega)]
  have tL : tabAt W.tab (rowIx (bits64 v) ||| 1#32) =
      ExecFloat.Binary.ofNatBits (W.tab.getD (2 * j + 1) 0).toNat := by
    unfold tabAt; rw [kj1, h.len, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨fw, ew⟩ := lk_w m h.lam1 lp fZ z1 z2 r0 r1 hw0 fP hP h.nlam.1 h.nlam.2
  obtain ⟨fp, ep, bp⟩ := lk_poly m h fw hw0 ew
  -- `log R`
  have hr2 : 249 / 500 ≤ r := by
    have a := (abs_le.1 hw0).1
    have b := mul_le_mul_of_nonneg_right z2 r0.le
    linarith only [a, b]
  have hlr : |lam * Real.log r| ≤ 2 := by
    obtain ⟨a, b⟩ := Mathri.Real.log_bounds r0
    have c : 1 / r ≤ 500 / 249 := by rw [div_le_div_iff₀ r0 (by norm_num)]; linarith only [hr2]
    have d : |Real.log r| ≤ 4 / 3 := by
      rw [abs_le]; constructor <;> linarith only [a, b, c, r1]
    exact (pm (abs_le.2 ⟨by linarith only [lp], h.lam1⟩) d).trans (by norm_num)
  obtain ⟨fA, vA⟩ := cvt64M_small m (a := bits64 v >>> 52) (by rw [kE]; omega)
  rw [kE] at vA
  obtain ⟨fT, eT, bT⟩ := lk_T m h hE1 hE2 fA vA fL hL hlr
  have hT : lkTM m W (bits64 v) = fma64M m (cvt64M m (bits64 v >>> 52)) (f64w W.k)
      (ExecFloat.Binary.ofNatBits (W.tab.getD (2 * j + 1) 0).toNat) := by
    unfold lkTM; rw [tL]
  have hK : lkKerM m W v = add64M m (lkTM m W (bits64 v)) (lkPM m W (fma64M m Z
      (ExecFloat.Binary.ofNatBits (W.tab.getD (2 * j) 0).toNat) (f64w W.nlam))) := by
    unfold lkKerM; rw [tP]
  rw [← hT] at fT eT bT
  obtain ⟨f, e, -⟩ := rm_add m fT fp bT bp (by norm_num)
  have ds := (abs_add_le _ _).trans (add_le_add bT bp)
  have e' := rnd_le e (ds.trans (show (170 : ℝ) + 1 / 100 ≤ 171 by norm_num))
  -- the logarithm
  have hz0 : 0 < val Z := by linarith only [z1]
  have hlog : lam * Real.log (val v) = ((E : ℝ) - 1023) * (lam * Real.log 2) - lam * Real.log r +
      lam * Real.log (1 + (val Z * r - 1)) := by
    rw [hv, Real.log_mul (by positivity) hz0.ne', Real.log_zpow,
      show 1 + (val Z * r - 1) = val Z * r by ring, Real.log_mul hz0.ne' r0.ne']
    push_cast; ring
  have f : Fin64 (lkKerM m W v) := by rw [hK]; exact f
  have e' : |val (lkKerM m W v) - (val (lkTM m W (bits64 v)) + val (lkPM m W (fma64M m Z
      (ExecFloat.Binary.ofNatBits (W.tab.getD (2 * j) 0).toNat) (f64w W.nlam))))| ≤
        171 / 2 ^ 52 + 1 / 2 ^ 190 := by rw [hK]; exact e'
  refine ⟨f, (abs_le_of_sub e').trans (by
    linarith only [ds, show (171 : ℝ) / 2 ^ 52 + 1 / 2 ^ 190 ≤ 1 by norm_num]), ?_, ?_⟩ <;>
  · rw [hlog]
    rw [abs_le] at e' eT ep
    linarith only [e'.1, e'.2, eT.1, eT.2, ep.1, ep.2, show (98 : ℝ) / 10 ^ 14 + 32 / 10 ^ 14 +
      (171 / 2 ^ 52 + 1 / 2 ^ 190) + 1 / 2 ^ 42 ≤ 1 / 2 ^ 39 by norm_num,
      show (1 : ℝ) / 2 ^ 38 = 2 * (1 / 2 ^ 39) by norm_num]

/-- The upper end `rnd64(r + 2^-38)` in any mode. -/
theorem lkHiM_spec (m : Mode) {r : Binary64} (fr : Fin64 r) (hr : |val r| ≤ 180) :
    Fin64 (lkHiM m r) ∧ |val (lkHiM m r) - (val r + 1 / 2 ^ 38)| ≤ 1 / 2 ^ 44 := by
  obtain ⟨fb, vb⟩ := of_decodes (w := wBr) (q := 1 / 2 ^ 38) (by decide +kernel)
  have vb' : val (f64w wBr) = 1 / 2 ^ 38 := by rw [vb]; push_cast; ring
  obtain ⟨f, e, -⟩ := rm_add m fr fb hr (show |val (f64w wBr)| ≤ 1 by rw [vb']; norm_num) (by norm_num)
  rw [vb'] at e
  refine ⟨f, (rnd_le e (B := 181) ((abs_add_le _ _).trans ?_)).trans (by norm_num)⟩
  have : |(1 : ℝ) / 2 ^ 38| ≤ 1 := by norm_num
  linarith only [hr, this]

/-- **The bracket test on the kernel**: where the roundings of the two ends are not apart, that of
the kernel is the rounding of any `g` within `2^-43` of `λ·log v`. -/
theorem lk_isRound (m : Mode) {W : Words} {lam : ℝ} (h : OK lam W) {v : Binary64} {g : ℝ}
    (hg : |g - lam * Real.log (val v)| ≤ 1 / 2 ^ 43)
    (fv : Fin64 v) (h1 : (2 : ℝ) ^ (-150 : ℤ) ≤ val v) (h2 : val v < (2 : ℝ) ^ (129 : ℤ))
    (ht : ¬ rndM m (lkKerM m W v) < rndM m (lkHiM m (lkKerM m W v))) :
    F32.IsRound m g (rndM m (lkKerM m W v)) := by
  have hg' := abs_le.1 hg
  obtain ⟨f, b, lo, hi⟩ := lkKerM_spec m h fv h1 h2
  obtain ⟨fh, eh⟩ := lkHiM_spec m f b
  have b127 : (200 : ℝ) ≤ 2 ^ (127 : ℤ) := by norm_num
  have p149 : (2 : ℝ) ^ (-149 : ℤ) ≤ 1 / 2 ^ 40 := by
    rw [zpow_neg, one_div]
    exact inv_anti₀ (by norm_num) (by norm_num)
  have eh' := abs_le.1 eh
  refine isRound_of_bracket m f fh (by linarith only [lo, hg'.1, show (1 : ℝ) / 2 ^ 43 ≤ 1 / 2 ^ 42 by norm_num])
    (by linarith only [hi, hg'.2, eh'.1, show (1 : ℝ) / 2 ^ 44 + 1 / 2 ^ 43 ≤ 1 / 2 ^ 42 by norm_num])
    (b.trans (by linarith only [b127])) ((abs_le_of_sub eh).trans ?_) ?_ ht
  · have := abs_add_le (val (lkKerM m W v)) (1 / 2 ^ 38)
    have t : |(1 : ℝ) / 2 ^ 38| ≤ 1 := by norm_num
    linarith only [this, t, b, b127, show (1 : ℝ) / 2 ^ 44 ≤ 1 by norm_num]
  · generalize (2 : ℝ) ^ (-149 : ℤ) = ε at p149 ⊢
    rcases le_total (val (lkKerM m W v)) (-(1 / 2 ^ 39)) with hc | hc
    · left; linarith only [hc, p149, show (1 : ℝ) / 2 ^ 40 ≤ 1 / 2 ^ 39 by norm_num]
    · right; linarith only [hc, eh'.1, p149, show (1 : ℝ) / 2 ^ 38 = 4 * (1 / 2 ^ 40) by norm_num,
        show (1 : ℝ) / 2 ^ 39 = 2 * (1 / 2 ^ 40) by norm_num,
        show (1 : ℝ) / 2 ^ 44 ≤ 1 / 2 ^ 40 by norm_num]

end Mathri.Log.LK
