/-
**The programs of `Mathri.Log1p.F64.DDTinyFn`** on their domain, `2^-1018 ≤ |x| < 2^-40`, against
`log(1 + x)/L`: `lpTnCr` rounds correctly and `lpTnIn` encloses strictly, if the slow path does.

`X = x·2^K` with `1 ≤ |X| < 2` (`lpTnDom_spec`), `h + l` is within `2^-67` of `Y·2^K`, `Y = log(1 + x)/L`
(`lpTnHL_spec`), and the results, near `Y·2^K` between `2/5` and `4`, go back by `2^-K` within the normal range,
where rounding (`Mathri.F64.roundAt_mul_two_zpow`) and strict enclosures (`enclX_scale`) scale.
-/
module

public import Mathri.Log1p.F64.DDTinyFn
public import Mathri.Log1p.F64.DDTiny
import Mathri.F64.Exact
import Mathri.F64.Scale
import Mathri.F64.Bits
import Mathri.F64.EndsX
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.Log1p.Real

@[expose] public section

namespace Mathri.Log1p

open Mathri.F64 Mathri.Log Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The word -/

/-- The exponent field of a word. -/
private theorem and_exp {n : ℕ} (hw : n < 2 ^ 64) :
    (BitVec.ofNat 64 n &&& 0x7ff0000000000000#64).toNat = n % 2 ^ 63 / 2 ^ 52 * 2 ^ 52 := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
    show (0x7ff0000000000000#64).toNat = (2 ^ 11 - 1) <<< 52 from rfl]
  have : n &&& ((2 ^ 11 - 1) <<< 52) = ((n >>> 52) &&& (2 ^ 11 - 1)) <<< 52 := by
    rw [Nat.shiftLeft_and_distrib]
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    by_cases hj : 52 ≤ j
    · simp [hj, Nat.add_sub_cancel' hj]
    · simp [hj]
  rw [this, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

/-- `k·2^52` more in the word of a normal number is a factor `2^k`, within the normal range. -/
private theorem word_mul {y r : Binary64} (fy : Fin64 y) {k : ℤ}
    (h0 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits y % 2 ^ 63)
    (hr : (ExecFloat.Binary.toNatBits r : ℤ) = ExecFloat.Binary.toNatBits y + k * 2 ^ 52)
    (h1 : (2 : ℤ) ^ 52 ≤ (ExecFloat.Binary.toNatBits y % 2 ^ 63 : ℕ) + k * 2 ^ 52)
    (h2 : ((ExecFloat.Binary.toNatBits y % 2 ^ 63 : ℕ) : ℤ) + k * 2 ^ 52 < 2047 * 2 ^ 52) :
    Fin64 r ∧ val r = val y * 2 ^ k := by
  have wy := toNatBits_lt64 y
  have fr : Fin64 r := (fin_iff_word64 r).2 (by omega)
  refine ⟨fr, ?_⟩
  rw [val_word fr (by omega), val_word fy h0]
  have hs : (ExecFloat.Binary.toNatBits r < 2 ^ 63) = (ExecFloat.Binary.toNatBits y < 2 ^ 63) := by
    apply propext; omega
  simp only [hs]
  unfold wordAbs
  rw [show ExecFloat.Binary.toNatBits r % 2 ^ 63 % 2 ^ 52 = ExecFloat.Binary.toNatBits y % 2 ^ 63 % 2 ^ 52 by omega,
    show ((ExecFloat.Binary.toNatBits r % 2 ^ 63 / 2 ^ 52 : ℕ) : ℤ) - 1075 =
      ((ExecFloat.Binary.toNatBits y % 2 ^ 63 / 2 ^ 52 : ℕ) : ℤ) - 1075 + k by omega,
    zpow_add₀ (by norm_num)]
  ring

/-- **The domain**: `X = x·2^K` in `[1, 2)`, and `K` as a word. -/
theorem lpTnDom_spec {x : Binary64} (h : lpTnDom x) : Fin64 x ∧ ∃ K : ℕ, 41 ≤ K ∧ K ≤ 1018 ∧
    (lpTnD x).toNat = K * 2 ^ 52 ∧ Fin64 (lpTnX x) ∧ val (lpTnX x) = val x * 2 ^ (K : ℤ) ∧
      1 ≤ |val (lpTnX x)| ∧ |val (lpTnX x)| < 2 ∧ |val x| ≤ 1 / 2 ^ 40 := by
  unfold lpTnDom at h
  have hw := toNatBits_lt64 x
  rw [BitVec.toNat_sub, BitVec.toNat_and, show (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat =
      ExecFloat.Binary.toNatBits x by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw],
    show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    show (0x0050000000000000#64).toNat = 5 * 2 ^ 52 from rfl,
    show (0x3d20000000000000#64).toNat = 978 * 2 ^ 52 from rfl] at h
  have fx : Fin64 x := (fin_iff_word64 x).2 (by omega)
  have hD : (lpTnD x).toNat = (1023 - ExecFloat.Binary.toNatBits x % 2 ^ 63 / 2 ^ 52) * 2 ^ 52 := by
    unfold lpTnD
    rw [BitVec.toNat_sub, and_exp hw, show (0x3ff0000000000000#64).toNat = 1023 * 2 ^ 52 from rfl]
    omega
  obtain ⟨K, hK⟩ : ∃ K, K = 1023 - ExecFloat.Binary.toNatBits x % 2 ^ 63 / 2 ^ 52 := ⟨_, rfl⟩
  rw [← hK] at hD
  have hr : ExecFloat.Binary.toNatBits (lpTnX x) = ExecFloat.Binary.toNatBits x + K * 2 ^ 52 := by
    unfold lpTnX
    rw [toNatBits_ofNatBits_lt _ (BitVec.isLt _), BitVec.toNat_add, BitVec.toNat_ofNat, hD]
    omega
  obtain ⟨fX, vX⟩ := word_mul (r := lpTnX x) fx (k := K) (by omega) (by omega) (by omega) (by omega)
  have hE : ExecFloat.Binary.toNatBits (lpTnX x) % 2 ^ 63 / 2 ^ 52 = 1023 := by omega
  have hav : ∀ {y : Binary64}, Fin64 y → 2 ^ 52 ≤ ExecFloat.Binary.toNatBits y % 2 ^ 63 →
      |val y| = wordAbs (ExecFloat.Binary.toNatBits y % 2 ^ 63) := fun fy h0 =>
    (word_cmp fy h0).2.1 rfl
  obtain ⟨b1, b2⟩ := wordAbs_bounds (ExecFloat.Binary.toNatBits (lpTnX x) % 2 ^ 63)
  rw [← hav fX (by omega), hE] at b1 b2
  obtain ⟨-, b3⟩ := wordAbs_bounds (ExecFloat.Binary.toNatBits x % 2 ^ 63)
  rw [← hav fx (by omega)] at b3
  refine ⟨fx, K, by omega, by omega, hD, fX, vX, by simpa using b1, by norm_num at b2; exact b2, ?_⟩
  refine b3.le.trans ?_
  rw [show (1 : ℝ) / 2 ^ 40 = 2 ^ (-40 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- The domain is in `(-1, ∞)`, without `0`. -/
theorem lpTnDom_in {x : Binary64} (h : lpTnDom x) : Fin64 x ∧ -1 < val x ∧ val x ≠ 0 := by
  obtain ⟨fx, K, -, -, -, -, vX, h1, -, hx⟩ := lpTnDom_spec h
  refine ⟨fx, by linarith only [(abs_le.1 hx).1], fun h0 => ?_⟩
  rw [vX, h0, zero_mul, abs_zero] at h1; norm_num at h1

/-- **Back**: `y·2^-K` for `y` near `1`. -/
theorem lpTnS_spec {x y : Binary64} {K : ℕ} (hK : K ≤ 1018) (hD : (lpTnD x).toNat = K * 2 ^ 52)
    (fy : Fin64 y) (h1 : 1 / 4 ≤ |val y|) (h2 : |val y| ≤ 8) :
    Fin64 (lpTnS x y) ∧ val (lpTnS x y) = val y * 2 ^ (-(K : ℤ)) ∧
      ExecFloat.Binary.toNatBits (lpTnS x y) + K * 2 ^ 52 = ExecFloat.Binary.toNatBits y := by
  have hw := toNatBits_lt64 y
  have w1 : wordAbs 0x3fd0000000000000 = 1 / 4 := by unfold wordAbs; norm_num
  have w2 : wordAbs 0x4020000000000000 = 8 := by unfold wordAbs; norm_num
  have c1 : 0x3fd0000000000000 ≤ ExecFloat.Binary.toNatBits y % 2 ^ 63 := by
    by_contra hh
    have := (word_cmp fy (c := 0x3fd0000000000000) (by norm_num)).1 (by omega)
    rw [w1] at this; linarith only [this, h1]
  have c2 : ExecFloat.Binary.toNatBits y % 2 ^ 63 ≤ 0x4020000000000000 := by
    by_contra hh
    have := (word_cmp fy (c := 0x4020000000000000) (by norm_num)).2.2 (by omega)
    rw [w2] at this; linarith only [this, h2]
  have hr : ExecFloat.Binary.toNatBits (lpTnS x y) + K * 2 ^ 52 = ExecFloat.Binary.toNatBits y := by
    unfold lpTnS
    rw [toNatBits_ofNatBits_lt _ (BitVec.isLt _), BitVec.toNat_sub, BitVec.toNat_ofNat, hD]
    omega
  obtain ⟨f, v⟩ := word_mul (r := lpTnS x y) fy (k := -(K : ℤ)) (by omega) (by omega) (by omega) (by omega)
  exact ⟨f, v, hr⟩

/-! ## Scaling a strict enclosure -/

private theorem m1022_of {v : ℝ} (h : 1 / 4 ≤ |v|) : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v| :=
  (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -2)).trans (by norm_num; linarith only [h])

private theorem m1022_scale {v : ℝ} {K : ℕ} (hK : K ≤ 1018) (h : 1 / 4 ≤ |v|) :
    (2 : ℝ) ^ (-1022 : ℤ) ≤ |v * 2 ^ (-(K : ℤ))| := by
  have hp := two_zpow_pos (-(K : ℤ))
  rw [abs_mul, abs_of_pos hp]
  have h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 4 * 2 ^ (-(K : ℤ)) := by
    rw [show (1 : ℝ) / 4 = 2 ^ (-2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  exact h1.trans (mul_le_mul_of_nonneg_right h hp.le)

/-- A binary64 `t·2^-K` comes from the binary64 `t`. -/
private theorem unscale {z : Binary64} {t : ℝ} {K : ℕ} (hK : K ≤ 1018) (fz : Fin64 z)
    (h1 : 1 / 4 ≤ |t|) (h2 : |t| ≤ 8) (h : val z = t * 2 ^ (-(K : ℤ))) : ∃ c : Binary64, Fin64 c ∧ val c = t := by
  have hw := toNatBits_lt64 z
  have hp := two_zpow_pos (-(K : ℤ))
  have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits z % 2 ^ 63 := by
    by_contra hh
    have k1 := abs_val_lt_of_word (x := z) (by omega)
    have k2 := m1022_scale hK h1
    rw [h] at k1; exact absurd k1 (not_lt.2 k2)
  have hu : ExecFloat.Binary.toNatBits z % 2 ^ 63 / 2 ^ 52 + K < 2047 := by
    by_contra hh
    have k1 := (wordAbs_bounds (ExecFloat.Binary.toNatBits z % 2 ^ 63)).1
    rw [← (word_cmp fz hn).2.1 rfl, h, abs_mul, abs_of_pos hp] at k1
    have k2 : (2 : ℝ) ^ (4 : ℤ) * 2 ^ (-(K : ℤ)) ≤
        2 ^ (((ExecFloat.Binary.toNatBits z % 2 ^ 63 / 2 ^ 52 : ℕ) : ℤ) - 1023) := by
      rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have k3 := le_of_mul_le_mul_right (k2.trans k1) hp
    norm_num at k3; linarith only [k3, h2]
  obtain ⟨fc, vc⟩ := word_mul (r := ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits z + K * 2 ^ 52)) fz
    (k := K) hn (by rw [toNatBits_ofNatBits_lt _ (by omega)]; push_cast; ring) (by omega) (by omega)
  refine ⟨_, fc, ?_⟩
  rw [vc, h, mul_assoc, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero, mul_one]

/-- **A strict enclosure scales** by `2^-K`, for ends of one sign near `1`. -/
theorem enclX_scale {x lo hi : Binary64} {K : ℕ} {Y : ℝ} (hK : K ≤ 1018) (hD : (lpTnD x).toNat = K * 2 ^ 52)
    (fl : Fin64 lo) (fh : Fin64 hi) (l1 : 1 / 4 ≤ |val lo|) (l2 : |val lo| ≤ 8) (u1 : 1 / 4 ≤ |val hi|)
    (u2 : |val hi| ≤ 8) (hs : 0 < val lo * val hi) (h : EnclX lo hi Y) :
    EnclX (lpTnS x lo) (lpTnS x hi) (Y * 2 ^ (-(K : ℤ))) := by
  have hp := two_zpow_pos (-(K : ℤ))
  obtain ⟨gl, vl, wl⟩ := lpTnS_spec hK hD fl l1 l2
  obtain ⟨gh, vh, wh⟩ := lpTnS_spec hK hD fh u1 u2
  obtain ⟨⟨e1, e2, e3⟩, hn, -, -⟩ := h
  have a1 : val lo ≤ Y := by
    rcases e1 with e | e
    · exact absurd (e ▸ fl) ninf_not_fin
    · exact e.2
  have a2 : Y ≤ val hi := by
    rcases e2 with e | e
    · exact absurd (e ▸ fh) pinf_not_fin
    · exact e.2
  -- a point between the ends is as far from `0` as one of them
  have far : ∀ {t : ℝ}, val lo ≤ t → t ≤ val hi → 1 / 4 ≤ |t| := fun {t} h1 h2 => by
    rcases lt_or_ge 0 (val lo) with p | p
    · rw [abs_of_pos p] at l1; exact l1.trans (h1.trans (le_abs_self t))
    · have q : val hi < 0 := by
        by_contra q
        have := mul_nonpos_of_nonpos_of_nonneg p (not_lt.1 q); linarith only [this, hs]
      rw [abs_of_neg q] at u1; rw [abs_of_neg (h2.trans_lt q)]; linarith only [u1, h2]
  have ne0 : ∀ {t : Binary64}, 1 / 4 ≤ |val t| → val t * 2 ^ (-(K : ℤ)) ≠ 0 := fun h0 =>
    mul_ne_zero (fun h => by rw [h, abs_zero] at h0; norm_num at h0) hp.ne'
  refine ⟨⟨.inr ⟨gl, by rw [vl]; exact mul_le_mul_of_nonneg_right a1 hp.le⟩,
    .inr ⟨gh, by rw [vh]; exact mul_le_mul_of_nonneg_right a2 hp.le⟩, fun z fz h1 h2 => ?_⟩, fun hne z fz hz => ?_,
    fun _ _ h0 => absurd (vl ▸ h0) (ne0 l1), fun _ _ h0 => absurd (vh ▸ h0) (ne0 u1)⟩
  · replace h1 : val (lpTnS x lo) < val z := by
      rcases h1 with e | e
      · exact absurd (e ▸ gl) ninf_not_fin
      · exact e.2
    replace h2 : val z < val (lpTnS x hi) := by
      rcases h2 with e | e
      · exact absurd (e ▸ gh) pinf_not_fin
      · exact e.2
    rw [vl] at h1; rw [vh] at h2
    set t := val z / 2 ^ (-(K : ℤ)) with ht
    have et : val z = t * 2 ^ (-(K : ℤ)) := by rw [ht, div_mul_cancel₀ _ hp.ne']
    rw [et] at h1 h2
    have t1 := lt_of_mul_lt_mul_right h1 hp.le
    have t2 := lt_of_mul_lt_mul_right h2 hp.le
    obtain ⟨c, fc, vc⟩ := unscale hK fz (far t1.le t2.le)
      ((abs_le_max_abs_abs t1.le t2.le).trans (max_le l2 u2)) et
    exact e3 c fc (.inr ⟨fl, by rw [vc]; exact t1⟩) (.inr ⟨fh, by rw [vc]; exact t2⟩)
  · obtain ⟨c, fc, vc⟩ := unscale hK fz (far a1 a2) ((abs_le_max_abs_abs a1 a2).trans (max_le l2 u2)) hz
    exact hn (fun e => hne (by rw [e])) c fc vc

/-! ## The kernel -/

/-- `h + l` against `Y·2^K` on real numbers: `P1`, `q`, `P2` and `l` with their roundings. -/
private theorem tn_real {L c0 c1 p x X G P1 q P2 h l : ℝ} (hL1 : 69 / 100 ≤ L)
    (h1 : 4 / 10 ≤ c0) (h2 : c0 ≤ 3 / 2) (h3 : |c1| ≤ 1 / 2 ^ 53) (h4 : |(c0 + c1) * L - 1| ≤ 1 / 2 ^ 99)
    (hp : |p| ≤ 1) (hx : |x| ≤ 1 / 2 ^ 40) (hX1 : 1 ≤ |X|) (hX2 : |X| < 2)
    (hG : |X * x * p - G| ≤ 1 / 2 ^ 29 * (|X| * |x|))
    (r1 : |P1 - x * p| ≤ |x * p| / 2 ^ 53 + 1 / 2 ^ 200) (r2 : |q - (P1 + c1)| ≤ |P1 + c1| / 2 ^ 53 + 1 / 2 ^ 200)
    (r3 : |P2 - X * q| ≤ |X * q| / 2 ^ 53 + 1 / 2 ^ 200) (rh : |h - X * c0| ≤ |X * c0| / 2 ^ 53 + 1 / 2 ^ 200)
    (r4 : |l - (P2 + (X * c0 - h))| ≤ |P2 + (X * c0 - h)| / 2 ^ 53 + 1 / 2 ^ 200) :
    |h + l - (X / L + G)| ≤ 1 / 2 ^ 67 ∧ |l| ≤ 1 / 2 ^ 37 ∧ 39 / 100 ≤ |h| ∧ |h| ≤ 31 / 10 ∧
      39 / 100 ≤ |X / L + G| ∧ |X / L + G| ≤ 31 / 10 := by
  have hL0 : 0 < L := by linarith only [hL1]
  have x0 := abs_nonneg x
  have X0 := abs_nonneg X
  have b1 : |x * p| ≤ 1 / 2 ^ 40 := by
    rw [abs_mul]; exact (mul_le_mul hx hp (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have t1 := abs_sub_abs_le_abs_sub P1 (x * p)
  have t2 := abs_add_le P1 c1
  have t3 := abs_sub_abs_le_abs_sub q (P1 + c1)
  have bq : |q| ≤ 1 / 2 ^ 39 := by linarith only [t1, t2, t3, r1, r2, b1, h3]
  have mX : ∀ {a b : ℝ}, |a| ≤ b → |X * a| ≤ 2 * b := fun {a b} hab => by
    rw [abs_mul]; exact mul_le_mul hX2.le hab (abs_nonneg _) (by norm_num)
  have b2 := mX bq
  have b3 : |X * c0| ≤ 3 := by
    have := mX (a := c0) (b := 3 / 2) (by rw [abs_of_nonneg (by linarith only [h1])]; exact h2)
    linarith only [this]
  have b3' : 4 / 10 ≤ |X * c0| := by
    rw [abs_mul, abs_of_nonneg (by linarith only [h1] : 0 ≤ c0)]
    exact (by norm_num : (4 : ℝ) / 10 ≤ 1 * (4 / 10)).trans (mul_le_mul hX1 h1 (by norm_num) X0)
  have t4 := abs_sub_abs_le_abs_sub P2 (X * q)
  have t5 := abs_add_le P2 (X * c0 - h)
  rw [abs_sub_comm (X * c0) h] at t5
  have t6 := abs_sub_abs_le_abs_sub l (P2 + (X * c0 - h))
  have bl : |l| ≤ 1 / 2 ^ 37 := by linarith only [t4, t5, t6, r3, r4, rh, b2, b3, abs_nonneg h]
  have t7 := abs_sub_abs_le_abs_sub h (X * c0)
  have t8 := abs_sub_abs_le_abs_sub (X * c0) h
  rw [abs_sub_comm (X * c0) h] at t8
  have key : h + l - (X / L + G) = (l - (P2 + (X * c0 - h))) + (P2 - X * q) + X * (q - (P1 + c1)) +
      X * (P1 - x * p) + X * ((c0 + c1) - 1 / L) + (X * x * p - G) := by ring
  have hcL : |(c0 + c1) - 1 / L| ≤ 1 / 2 ^ 98 := by
    rw [show (c0 + c1) - 1 / L = ((c0 + c1) * L - 1) / L by field_simp, abs_div, abs_of_pos hL0,
      div_le_iff₀ hL0]
    exact h4.trans (by linarith only [hL1])
  have k2 := mX (r2.trans (show |P1 + c1| / 2 ^ 53 + 1 / 2 ^ 200 ≤ 1 / 2 ^ 92 by
    linarith only [t1, t2, r1, b1, h3]))
  have k3 := mX (r1.trans (show |x * p| / 2 ^ 53 + 1 / 2 ^ 200 ≤ 1 / 2 ^ 92 by linarith only [b1]))
  have k4 := mX hcL
  have k5 : 1 / 2 ^ 29 * (|X| * |x|) ≤ 1 / 2 ^ 68 := by
    have := mul_le_mul hX2.le hx x0 (by norm_num); linarith only [this]
  have k0 : |h + l - (X / L + G)| ≤ 1 / 2 ^ 67 := by
    rw [key]
    have a1 := abs_add_le ((l - (P2 + (X * c0 - h))) + (P2 - X * q) + X * (q - (P1 + c1)) +
      X * (P1 - x * p) + X * ((c0 + c1) - 1 / L)) (X * x * p - G)
    have a2 := abs_add_le ((l - (P2 + (X * c0 - h))) + (P2 - X * q) + X * (q - (P1 + c1)) +
      X * (P1 - x * p)) (X * ((c0 + c1) - 1 / L))
    have a3 := abs_add_le ((l - (P2 + (X * c0 - h))) + (P2 - X * q) + X * (q - (P1 + c1))) (X * (P1 - x * p))
    have a4 := abs_add_le ((l - (P2 + (X * c0 - h))) + (P2 - X * q)) (X * (q - (P1 + c1)))
    have a5 := abs_add_le (l - (P2 + (X * c0 - h))) (P2 - X * q)
    linarith only [a1, a2, a3, a4, a5, k2, k3, k4, k5, hG, r3, r4, b2, t4, t5, rh, b3]
  have t9 := abs_sub_abs_le_abs_sub (h + l) (X / L + G)
  have t10 := abs_sub_abs_le_abs_sub (X / L + G) (h + l)
  rw [abs_sub_comm] at t10
  have t11 := abs_add_le h l
  have t12 := abs_sub_abs_le_abs_sub h (-l)
  rw [abs_neg, sub_neg_eq_add] at t12
  exact ⟨k0, bl, by linarith only [t8, rh, b3, b3'], by linarith only [t7, rh, b3],
    by linarith only [t9, t12, k0, bl, t8, rh, b3, b3'], by linarith only [t10, t11, k0, bl, t7, rh, b3]⟩

/-- **The kernel**: `h + l` within `2^-67` of `Y·2^K`. -/
theorem lpTnHL_spec (nf : Bool) {e : Bool} {P : LFWords} {L : ℝ} (hP : TinyOK e P L) {x : Binary64} {K : ℕ}
    (fx : Fin64 x) (fX : Fin64 (lpTnX x)) (vX : val (lpTnX x) = val x * 2 ^ (K : ℤ))
    (hX1 : 1 ≤ |val (lpTnX x)|) (hX2 : |val (lpTnX x)| < 2) (hx : |val x| ≤ 1 / 2 ^ 40) :
    Fin64 (lpTnHL nf P x).1 ∧ Fin64 (lpTnHL nf P x).2 ∧
      |val (lpTnHL nf P x).1 + val (lpTnHL nf P x).2 - Real.log (1 + val x) / L * 2 ^ (K : ℤ)| ≤ 1 / 2 ^ 67 ∧
      |val (lpTnHL nf P x).2| ≤ 1 / 2 ^ 37 ∧ 39 / 100 ≤ |val (lpTnHL nf P x).1| ∧
      |val (lpTnHL nf P x).1| ≤ 31 / 10 ∧ 39 / 100 ≤ |Real.log (1 + val x) / L * 2 ^ (K : ℤ)| ∧
      |Real.log (1 + val x) / L * 2 ^ (K : ℤ)| ≤ 31 / 10 := by
  obtain ⟨-, hL1, -, -, ⟨fc0, fc1, c1, c2, c3, c4⟩, fp, hp, hG⟩ := hP
  have hL0 : L ≠ 0 := by linarith only [hL1] |> fun h : 0 < L => h.ne'
  have hu := u_eq
  have hη := η_le
  have B : (2 : ℝ) ^ (64 : ℕ) ≤ 2 ^ (1000 : ℤ) := by
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have rnd : ∀ {a z : ℝ}, |a - z| ≤ u * |z| + η → |a - z| ≤ |z| / 2 ^ 53 + 1 / 2 ^ 200 := fun {a z} h => by
    rw [hu] at h; linarith only [h, hη]
  have big : ∀ {z : ℝ}, |z| ≤ 4 → |z| ≤ 2 ^ (1000 : ℤ) := fun h => (h.trans (by norm_num)).trans B
  have ph := two_zpow_pos (K : ℤ)
  have hxp : |val x * val (d64 P.p0)| ≤ 1 := by
    rw [abs_mul]
    have := mul_le_mul hx hp (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨fq, P1, r1, r2⟩ := fmaN_spec nf fx fp fc1 (big (by linarith only [hxp])) (big (by linarith only [c3]))
  replace r1 := rnd r1
  replace r2 := rnd r2
  have bq : |val (fmaN nf x (d64 P.p0) (d64 P.c0l))| ≤ 2 := by
    have t1 := abs_sub_abs_le_abs_sub P1 (val x * val (d64 P.p0))
    have t2 := abs_add_le P1 (val (d64 P.c0l))
    have t3 := abs_sub_abs_le_abs_sub (val (fmaN nf x (d64 P.p0) (d64 P.c0l))) (P1 + val (d64 P.c0l))
    linarith only [t1, t2, t3, r1, r2, hxp, c3]
  have m : ∀ {a b : ℝ}, |a| ≤ b → |val (lpTnX x) * a| ≤ 2 * b := fun {a b} h => by
    rw [abs_mul]; exact mul_le_mul hX2.le h (abs_nonneg _) (by norm_num)
  have sm : (2 : ℝ) ^ (-484 : ℤ) ≤ 1 / 4 := by
    rw [show (1 : ℝ) / 4 = 2 ^ (-2 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have lg : (2 : ℝ) ≤ 2 ^ (500 : ℤ) := by
    have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℤ) ≤ 500)
    rwa [zpow_one] at this
  have ac : |val (d64 P.c0h)| = val (d64 P.c0h) := abs_of_nonneg (by linarith only [c1])
  have bXc := m (a := val (d64 P.c0h)) (b := 3 / 2) (by rw [ac]; exact c2)
  obtain ⟨fh, fe, ve⟩ := fmsN_spec nf fX fc0 (sm.trans (by linarith only [hX1])) (hX2.le.trans lg)
    (by rw [ac]; exact sm.trans (by linarith only [c1])) (by rw [ac]; exact (by linarith only [c2] : _ ≤ (2 : ℝ)).trans lg)
    (big (by linarith only [bXc]))
  have rh := roundAt_err (val (lpTnX x) * val (d64 P.c0h))
  rw [← mul_val fh] at rh
  replace rh := rnd rh
  obtain ⟨fl, P2, r3, r4⟩ := fmaN_spec nf fX fq fe (big (by linarith only [m bq]))
    (big (by rw [ve, abs_sub_comm]; linarith only [rh, bXc]))
  replace r3 := rnd r3
  replace r4 := rnd r4
  rw [ve] at r4
  have eY : Real.log (1 + val x) / L * 2 ^ (K : ℤ) = val (lpTnX x) / L + lfG L (val x) * 2 ^ (K : ℤ) := by
    rw [vX, lfG]; field_simp; ring
  rw [eY]
  refine ⟨fh, fl, tn_real hL1 c1 c2 c3 c4 hp hx hX1 hX2 ?_ r1 r2 r3 rh r4⟩
  have g := mul_le_mul_of_nonneg_right (hG (val x) (hx.trans (by norm_num))) ph.le
  rw [← abs_of_pos ph, ← abs_mul, abs_of_pos ph] at g
  rw [show val (lpTnX x) * val x * val (d64 P.p0) - lfG L (val x) * 2 ^ (K : ℤ) =
    (val x * val x * val (d64 P.p0) - lfG L (val x)) * 2 ^ (K : ℤ) by rw [vX]; ring]
  refine g.trans (le_of_eq ?_)
  rw [vX, abs_mul, abs_of_pos ph, ← abs_mul_abs_self (val x)]; ring

/-! ## The programs -/

/-- **`lpTnCr` rounds correctly**, if the slow path does. -/
theorem lpTnCr_spec (nf : Bool) {e : Bool} {P : LFWords} {L : ℝ} (hP : TinyOK e P L) {x slow : Binary64}
    (hd : lpTnDom x) (hs : Fin64 slow ∧ val slow = Model.roundAt fmt (Real.log (1 + val x) / L)) :
    Fin64 (lpTnCr nf P x slow) ∧ val (lpTnCr nf P x slow) = Model.roundAt fmt (Real.log (1 + val x) / L) := by
  obtain ⟨fx, K, -, hK, hD, fX, vX, hX1, hX2, hx⟩ := lpTnDom_spec hd
  obtain ⟨fh, fl, he, hl, h1, h2, y1, y2⟩ := lpTnHL_spec nf hP fx fX vX hX1 hX2 hx
  obtain ⟨fE, vE⟩ := Log2p1.e62_spec
  unfold lpTnCr
  dsimp only
  generalize lpTnHL nf P x = r at fh fl he hl h1 h2 ⊢
  set Y := Real.log (1 + val x) / L with hYd
  split_ifs with ht
  · exact hs
  · have hb : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (r.1 + (r.2 - r.1 * d64 Log2p1.wE62))) =
        BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (r.1 + (r.2 + r.1 * d64 Log2p1.wE62))) := by
      refine BitVec.xor_eq_zero_iff.1 (BitVec.eq_of_toNat_eq ?_)
      rw [show (0#64).toNat = 0 from rfl]; omega
    have hw := congrArg BitVec.toNat hb
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _),
      Nat.mod_eq_of_lt (toNatBits_lt64 _)] at hw
    have heq : r.1 + (r.2 - r.1 * d64 Log2p1.wE62) = r.1 + (r.2 + r.1 * d64 Log2p1.wE62) := by
      rw [← ExecFloat.Binary.ofNatBits_toNatBits (r.1 + (r.2 - r.1 * d64 Log2p1.wE62)), hw,
        ExecFloat.Binary.ofNatBits_toNatBits]
    obtain ⟨fb, vb⟩ := Log2p1.lp_ziv fh fl fE vE (he.trans (by linarith only [y1])) (hl.trans (by linarith only [y1]))
      (by linarith only [y1]) (by linarith only [y2]) (congrArg val heq)
    generalize r.1 + (r.2 - r.1 * d64 Log2p1.wE62) = b at fb vb ⊢
    have rr := rn_err (Y * 2 ^ (K : ℤ))
    rw [← vb] at rr
    have t1 := abs_sub_abs_le_abs_sub (val b) (Y * 2 ^ (K : ℤ))
    have t2 := abs_sub_abs_le_abs_sub (Y * 2 ^ (K : ℤ)) (val b)
    rw [abs_sub_comm] at t2
    obtain ⟨f, v, -⟩ := lpTnS_spec hK hD fb (by linarith only [t2, rr, y1, y2]) (by linarith only [t1, rr, y2])
    refine ⟨f, ?_⟩
    have y4 : 1 / 4 ≤ |Y * 2 ^ (K : ℤ)| := by linarith only [y1]
    have ed : Y * 2 ^ (K : ℤ) * 2 ^ (-(K : ℤ)) = Y := by
      rw [mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, mul_one]
    have := roundAt_mul_two_zpow (v := Y * 2 ^ (K : ℤ)) (-(K : ℤ)) (m1022_of y4) (m1022_scale hK y4)
    rw [v, vb, ← this, ed]

/-- **`lpTnIn` encloses strictly**, if the slow path does. -/
theorem lpTnIn_spec (nf : Bool) {e : Bool} {P : LFWords} {L : ℝ} (hP : TinyOK e P L) {x : Binary64}
    {slow : Binary64 × Binary64} (hd : lpTnDom x) (hs : EnclX slow.1 slow.2 (Real.log (1 + val x) / L)) :
    EnclX (lpTnIn nf P x slow).1 (lpTnIn nf P x slow).2 (Real.log (1 + val x) / L) := by
  obtain ⟨fx, K, -, hK, hD, fX, vX, hX1, hX2, hx⟩ := lpTnDom_spec hd
  obtain ⟨fh, fl, he, hl, h1, h2, y1, y2⟩ := lpTnHL_spec nf hP fx fX vX hX1 hX2 hx
  unfold lpTnIn
  generalize (lpTnHL nf P x).1 = h at fh he h1 h2 ⊢
  generalize (lpTnHL nf P x).2 = l at fl he hl ⊢
  set Y := Real.log (1 + val x) / L with hYd
  unfold lpTnInR
  split_ifs with ht
  · have h900 : (2 : ℝ) ^ (-900 : ℤ) ≤ |val h| := by
      have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-900 : ℤ) ≤ -2)
      refine this.trans ?_
      norm_num; linarith only [h1]
    have h1001 : (4 : ℝ) ≤ 2 ^ (1001 : ℤ) := by
      have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (2 : ℤ) ≤ 1001)
      norm_num at this ⊢
    have hE := nbr_ab (K := wNbrD) (D := 2 ^ 43) (by decide) (by norm_num) (by norm_num) (Y := Y * 2 ^ (K : ℤ))
      (ε := 1 / 2 ^ 65) (κ := 1 / 2 ^ 35) fh fh fl h900 (by linarith only [abs_nonneg (val h)])
      (by linarith only [h2, h1001]) (by norm_num) (by linarith only [hl, h1]) (by linarith only [he, h1])
      (by push_cast; linarith only [h1]) ht
    unfold nbrAB at hE
    dsimp only at hE ⊢
    -- the ends are near `h`
    obtain ⟨fw, i, vw, i1, -⟩ := nbrHalf_spec (K := wNbrD) (D := 2 ^ 43) (by decide) (by norm_num) (by norm_num) fh h900
    have pi := two_zpow_pos i
    have bw : |val (nbrHalf wNbrD h)| ≤ 1 / 100 := by
      rw [vw, abs_of_nonneg (mul_nonneg pi.le (by norm_num))]; push_cast; linarith only [i1, h2, pi]
    have b4 : ∀ {z : ℝ}, |z| ≤ 4 → |z| ≤ 2 ^ 64 := fun h => h.trans (by norm_num)
    have near : ∀ {t : Binary64}, Fin64 t → |val t| ≤ 2 / 100 → Fin64 (h + t) ∧ 1 / 4 ≤ |val (h + t)| ∧
        |val (h + t)| ≤ 8 ∧ 0 < val h * val (h + t) := fun {t} ft bt => by
      have a1 := abs_add_le (val h) (val t)
      obtain ⟨f, v⟩ := add_ok fh ft (b4 (by linarith only [a1, bt, h2]))
      have r := rn_err (val h + val t)
      rw [← v] at r
      have a2 : |val (h + t) - val h| ≤ 3 / 100 := by
        have := abs_add_le (val (h + t) - (val h + val t)) (val t)
        rw [show val (h + t) - (val h + val t) + val t = val (h + t) - val h by ring] at this
        linarith only [this, r, a1, bt, h2]
      have a3 := abs_sub_abs_le_abs_sub (val (h + t)) (val h)
      have a4 := abs_sub_abs_le_abs_sub (val h) (val (h + t))
      rw [abs_sub_comm] at a4
      refine ⟨f, by linarith only [a4, a2, h1], by linarith only [a3, a2, h2], ?_⟩
      obtain ⟨a5, a6⟩ := abs_le.1 a2
      rcases le_total 0 (val h) with s | s
      · rw [abs_of_nonneg s] at h1
        exact mul_pos (by linarith only [h1]) (by linarith only [h1, a5])
      · rw [abs_of_nonpos s] at h1
        exact mul_pos_of_neg_of_neg (by linarith only [h1]) (by linarith only [h1, a6])
    have c1 := abs_sub (val l) (val (nbrHalf wNbrD h))
    have c2 := abs_add_le (val l) (val (nbrHalf wNbrD h))
    obtain ⟨f1, v1⟩ := sub_ok fl fw (b4 (by linarith only [c1, hl, bw]))
    obtain ⟨f2, v2⟩ := add_ok fl fw (b4 (by linarith only [c2, hl, bw]))
    have r1 := rn_abs (val l - val (nbrHalf wNbrD h))
    have r2 := rn_abs (val l + val (nbrHalf wNbrD h))
    rw [← v1] at r1
    rw [← v2] at r2
    obtain ⟨g1, l1, l2, s1⟩ := near f1 (by linarith only [r1, c1, hl, bw])
    obtain ⟨g2, u1, u2, s2⟩ := near f2 (by linarith only [r2, c2, hl, bw])
    have ss : 0 < val (h + (l - nbrHalf wNbrD h)) * val (h + (l + nbrHalf wNbrD h)) := by
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos s1 with ⟨a, b⟩ | ⟨a, b⟩
      · exact mul_pos b (by
          by_contra hh
          have := mul_nonpos_of_nonneg_of_nonpos a.le (not_lt.1 hh); linarith only [this, s2])
      · exact mul_pos_of_neg_of_neg b (by
          by_contra hh
          have := mul_nonpos_of_nonpos_of_nonneg a.le (not_lt.1 hh); linarith only [this, s2])
    have key := enclX_scale hK hD g1 g2 l1 l2 u1 u2 ss hE
    rwa [mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, mul_one] at key
  · exact hs

end Mathri.Log1p
