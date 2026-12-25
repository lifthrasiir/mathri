/-
**The programs of `Mathri.Atanpi.F64.TnFn`** on their domain, `2^-1018 ≤ |x| < 2^-32`, against a function `G`
within `2^-66·|t|` of `t/π` there (`TnReal`: `atanpi` and `asinpi`): `tnCr` rounds correctly and `tnIn` encloses
strictly, if the slow path does, and so do `tnAccF` and `tnSlowF`. No axiom of their own.

`X = x·2^K` with `1 ≤ |X| < 2` (`tnDom_spec`), `h + l` is next to `Y·2^K`, `Y = G x` (`tnHL_spec`), and the
results go back by `2^-K` within the normal range, where rounding (`Mathri.F64.roundAt_mul_two_zpow`) and
strict enclosures (`enclX_scale`) scale. The proofs follow those of `Mathri.Log1p`.
-/
module

public import Mathri.Atanpi.F64.TnFn
public import Mathri.Atanpi.Spec64
import Mathri.Atanpi.F64.CR.ZKerF
import Mathri.Atan.F64.SpecWord
import Mathri.F64.Exact
import Mathri.F64.Scale
import Mathri.F64.Bits
import Mathri.F64.EndsX
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.Log2p1.F64.CR.Ziv
import Mathri.Real.ArcTiny

@[expose] public section

namespace Mathri.Atanpi

open Mathri.F64 Mathri.Atan FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The word -/

/-- The exponent field of a word. -/
private theorem tn_and_exp {n : ℕ} (hw : n < 2 ^ 64) :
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
private theorem tnDom_spec {x : Binary64} (h : tnDom x) : Fin64 x ∧ ∃ K : ℕ, 33 ≤ K ∧ K ≤ 1018 ∧
    (tnD x).toNat = K * 2 ^ 52 ∧ Fin64 (tnX x) ∧ val (tnX x) = val x * 2 ^ (K : ℤ) ∧
      1 ≤ |val (tnX x)| ∧ |val (tnX x)| < 2 ∧ |val x| ≤ 1 / 2 ^ 32 := by
  unfold tnDom at h
  have hw := toNatBits_lt64 x
  rw [BitVec.toNat_sub, BitVec.toNat_and, show (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat =
      ExecFloat.Binary.toNatBits x by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw],
    show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    show (0x0050000000000000#64).toNat = 5 * 2 ^ 52 from rfl,
    show (0x3da0000000000000#64).toNat = 986 * 2 ^ 52 from rfl] at h
  have fx : Fin64 x := (fin_iff_word64 x).2 (by omega)
  have hD : (tnD x).toNat = (1023 - ExecFloat.Binary.toNatBits x % 2 ^ 63 / 2 ^ 52) * 2 ^ 52 := by
    unfold tnD
    rw [BitVec.toNat_sub, tn_and_exp hw, show (0x3ff0000000000000#64).toNat = 1023 * 2 ^ 52 from rfl]
    omega
  obtain ⟨K, hK⟩ : ∃ K, K = 1023 - ExecFloat.Binary.toNatBits x % 2 ^ 63 / 2 ^ 52 := ⟨_, rfl⟩
  rw [← hK] at hD
  have hr : ExecFloat.Binary.toNatBits (tnX x) = ExecFloat.Binary.toNatBits x + K * 2 ^ 52 := by
    unfold tnX
    rw [toNatBits_ofNatBits_lt _ (BitVec.isLt _), BitVec.toNat_add, BitVec.toNat_ofNat, hD]
    omega
  obtain ⟨fX, vX⟩ := word_mul (r := tnX x) fx (k := K) (by omega) (by omega) (by omega) (by omega)
  have hE : ExecFloat.Binary.toNatBits (tnX x) % 2 ^ 63 / 2 ^ 52 = 1023 := by omega
  have hav : ∀ {y : Binary64}, Fin64 y → 2 ^ 52 ≤ ExecFloat.Binary.toNatBits y % 2 ^ 63 →
      |val y| = wordAbs (ExecFloat.Binary.toNatBits y % 2 ^ 63) := fun fy h0 =>
    (word_cmp fy h0).2.1 rfl
  obtain ⟨b1, b2⟩ := wordAbs_bounds (ExecFloat.Binary.toNatBits (tnX x) % 2 ^ 63)
  rw [← hav fX (by omega), hE] at b1 b2
  obtain ⟨-, b3⟩ := wordAbs_bounds (ExecFloat.Binary.toNatBits x % 2 ^ 63)
  rw [← hav fx (by omega)] at b3
  refine ⟨fx, K, by omega, by omega, hD, fX, vX, by simpa using b1, by norm_num at b2; exact b2, ?_⟩
  refine b3.le.trans ?_
  rw [show (1 : ℝ) / 2 ^ 32 = 2 ^ (-32 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- The domain is in `[-1, 1]`. -/
theorem tnDom_in {x : Binary64} (h : tnDom x) : Fin64 x ∧ |val x| ≤ 1 := by
  obtain ⟨fx, K, -, -, -, -, -, -, -, hx⟩ := tnDom_spec h
  exact ⟨fx, hx.trans (by norm_num)⟩

/-- **Back**: `y·2^-K` for `y` near `1`. -/
private theorem tnS_spec {x y : Binary64} {K : ℕ} (hK : K ≤ 1018) (hD : (tnD x).toNat = K * 2 ^ 52)
    (fy : Fin64 y) (h1 : 1 / 4 ≤ |val y|) (h2 : |val y| ≤ 8) :
    Fin64 (tnS x y) ∧ val (tnS x y) = val y * 2 ^ (-(K : ℤ)) ∧
      ExecFloat.Binary.toNatBits (tnS x y) + K * 2 ^ 52 = ExecFloat.Binary.toNatBits y := by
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
  have hr : ExecFloat.Binary.toNatBits (tnS x y) + K * 2 ^ 52 = ExecFloat.Binary.toNatBits y := by
    unfold tnS
    rw [toNatBits_ofNatBits_lt _ (BitVec.isLt _), BitVec.toNat_sub, BitVec.toNat_ofNat, hD]
    omega
  obtain ⟨f, v⟩ := word_mul (r := tnS x y) fy (k := -(K : ℤ)) (by omega) (by omega) (by omega) (by omega)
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
private theorem enclX_scale {x lo hi : Binary64} {K : ℕ} {Y : ℝ} (hK : K ≤ 1018) (hD : (tnD x).toNat = K * 2 ^ 52)
    (fl : Fin64 lo) (fh : Fin64 hi) (l1 : 1 / 4 ≤ |val lo|) (l2 : |val lo| ≤ 8) (u1 : 1 / 4 ≤ |val hi|)
    (u2 : |val hi| ≤ 8) (hs : 0 < val lo * val hi) (h : EnclX lo hi Y) :
    EnclX (tnS x lo) (tnS x hi) (Y * 2 ^ (-(K : ℤ))) := by
  have hp := two_zpow_pos (-(K : ℤ))
  obtain ⟨gl, vl, wl⟩ := tnS_spec hK hD fl l1 l2
  obtain ⟨gh, vh, wh⟩ := tnS_spec hK hD fh u1 u2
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
  · replace h1 : val (tnS x lo) < val z := by
      rcases h1 with e | e
      · exact absurd (e ▸ gl) ninf_not_fin
      · exact e.2
    replace h2 : val z < val (tnS x hi) := by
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

/-- `G` is `t/π` for a tiny `t`. -/
def TnReal (G : ℝ → ℝ) : Prop := ∀ t, |t| ≤ 1 / 2 ^ 32 → |G t - t * (1 / Real.pi)| ≤ |t| / 2 ^ 66

theorem tnE_spec : Fin64 (d64 tnE) ∧ val (d64 tnE) = 1 / 2 ^ 62 := Log2p1.e62_spec

/-- `h + l` against `Y·2^K` on real numbers: `P` and `l` with their roundings. -/
private theorem tn_real {c0 c1 r X Y P h l : ℝ} (h1 : 31 / 100 ≤ c0) (h2 : c0 ≤ 1 / 3) (h3 : |c1| ≤ 1 / 2 ^ 54)
    (h4 : |c0 + c1 - r| ≤ 1 / 2 ^ 100) (hX1 : 1 ≤ |X|) (hX2 : |X| < 2) (hG : |Y - X * r| ≤ |X| / 2 ^ 66)
    (rP : |P - X * c1| ≤ |X * c1| / 2 ^ 53 + 1 / 2 ^ 200) (rh : |h - X * c0| ≤ |X * c0| / 2 ^ 53 + 1 / 2 ^ 200)
    (rl : |l - (P + (X * c0 - h))| ≤ |P + (X * c0 - h)| / 2 ^ 53 + 1 / 2 ^ 200) :
    |h + l - Y| ≤ 21 / 20 / 2 ^ 65 ∧ |l| ≤ 1 / 2 ^ 37 ∧ 30 / 100 ≤ |h| ∧ |h| ≤ 31 / 10 ∧
      30 / 100 ≤ |Y| ∧ |Y| ≤ 31 / 10 := by
  have X0 := abs_nonneg X
  have mX : ∀ {a b : ℝ}, |a| ≤ b → |X * a| ≤ 2 * b := fun {a b} hab => by
    rw [abs_mul]; exact mul_le_mul hX2.le hab (abs_nonneg _) (by norm_num)
  have b2 := mX h3
  have ac : |c0| = c0 := abs_of_nonneg (by linarith only [h1])
  have b3 := mX (a := c0) (b := 1 / 3) (by rw [ac]; exact h2)
  have b3' : 31 / 100 ≤ |X * c0| := by
    rw [abs_mul, ac]
    exact (by norm_num : (31 : ℝ) / 100 ≤ 1 * (31 / 100)).trans (mul_le_mul hX1 h1 (by norm_num) X0)
  have t4 := abs_sub_abs_le_abs_sub P (X * c1)
  have t5 := abs_add_le P (X * c0 - h)
  rw [abs_sub_comm (X * c0) h] at t5
  have t6 := abs_sub_abs_le_abs_sub l (P + (X * c0 - h))
  have bl : |l| ≤ 1 / 2 ^ 37 := by linarith only [t4, t5, t6, rP, rl, rh, b2, b3]
  have t7 := abs_sub_abs_le_abs_sub h (X * c0)
  have t8 := abs_sub_abs_le_abs_sub (X * c0) h
  rw [abs_sub_comm (X * c0) h] at t8
  have key : h + l - Y = (l - (P + (X * c0 - h))) + (P - X * c1) + X * (c0 + c1 - r) - (Y - X * r) := by ring
  have k0 : |h + l - Y| ≤ 21 / 20 / 2 ^ 65 := by
    rw [key]
    have a1 := abs_sub ((l - (P + (X * c0 - h))) + (P - X * c1) + X * (c0 + c1 - r)) (Y - X * r)
    have a2 := abs_add_le ((l - (P + (X * c0 - h))) + (P - X * c1)) (X * (c0 + c1 - r))
    have a3 := abs_add_le (l - (P + (X * c0 - h))) (P - X * c1)
    linarith only [a1, a2, a3, mX h4, hG, hX2, rP, rl, b2, t4, t5, rh, b3]
  have t9 := abs_sub_abs_le_abs_sub (h + l) Y
  have t10 := abs_sub_abs_le_abs_sub Y (h + l)
  rw [abs_sub_comm] at t10
  have t11 := abs_add_le h l
  have t12 := abs_sub_abs_le_abs_sub h (-l)
  rw [abs_neg, sub_neg_eq_add] at t12
  exact ⟨k0, bl, by linarith only [t8, rh, b3, b3'], by linarith only [t7, rh, b3],
    by linarith only [t9, t12, k0, bl, t8, rh, b3, b3'], by linarith only [t10, t11, k0, bl, t7, rh, b3]⟩

/-- **The kernel**: `h + l` within `2^-65` of `Y·2^K`. -/
private theorem tnHL_spec (nf : Bool) {G : ℝ → ℝ} (hP : TnReal G) {x : Binary64} {K : ℕ}
    (fX : Fin64 (tnX x)) (vX : val (tnX x) = val x * 2 ^ (K : ℤ))
    (hX1 : 1 ≤ |val (tnX x)|) (hX2 : |val (tnX x)| < 2) (hx : |val x| ≤ 1 / 2 ^ 32) :
    Fin64 (tnHL nf x).1 ∧ Fin64 (tnHL nf x).2 ∧
      |val (tnHL nf x).1 + val (tnHL nf x).2 - G (val x) * 2 ^ (K : ℤ)| ≤ 21 / 20 / 2 ^ 65 ∧
      |val (tnHL nf x).2| ≤ 1 / 2 ^ 37 ∧ 30 / 100 ≤ |val (tnHL nf x).1| ∧
      |val (tnHL nf x).1| ≤ 31 / 10 ∧ 30 / 100 ≤ |G (val x) * 2 ^ (K : ℤ)| ∧
      |G (val x) * 2 ^ (K : ℤ)| ≤ 31 / 10 := by
  obtain ⟨fc0, fc1, c2, c3, c4⟩ := ap64_K
  have c1 : 31 / 100 ≤ val (d64 wIPh) := by
    rw [(of_decodes (w := wIPh) (q := 5734161139222659 / 2 ^ 54) (by decide +kernel)).2]; norm_num
  have ac : |val (d64 wIPh)| = val (d64 wIPh) := abs_of_nonneg (by linarith only [c1])
  have hu := u_eq
  have hη := η_le
  have B : (2 : ℝ) ^ (64 : ℕ) ≤ 2 ^ (1000 : ℤ) := by
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have rnd : ∀ {a z : ℝ}, |a - z| ≤ u * |z| + η → |a - z| ≤ |z| / 2 ^ 53 + 1 / 2 ^ 200 := fun {a z} h => by
    rw [hu] at h; linarith only [h, hη]
  have big : ∀ {z : ℝ}, |z| ≤ 4 → |z| ≤ 2 ^ (1000 : ℤ) := fun h => (h.trans (by norm_num)).trans B
  have ph := two_zpow_pos (K : ℤ)
  have m : ∀ {a b : ℝ}, |a| ≤ b → |val (tnX x) * a| ≤ 2 * b := fun {a b} h => by
    rw [abs_mul]; exact mul_le_mul hX2.le h (abs_nonneg _) (by norm_num)
  have sm : (2 : ℝ) ^ (-484 : ℤ) ≤ 1 / 4 := by
    rw [show (1 : ℝ) / 4 = 2 ^ (-2 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have lg : (2 : ℝ) ≤ 2 ^ (500 : ℤ) := by
    have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℤ) ≤ 500)
    rwa [zpow_one] at this
  have bXc := m c2
  obtain ⟨fh, fe, ve⟩ := fmsN_spec nf fX fc0 (sm.trans (by linarith only [hX1])) (hX2.le.trans lg)
    (by rw [ac]; exact sm.trans (by linarith only [c1])) ((c2.trans (by norm_num)).trans lg)
    (big (by linarith only [bXc]))
  have rh := roundAt_err (val (tnX x) * val (d64 wIPh))
  rw [← mul_val fh] at rh
  replace rh := rnd rh
  obtain ⟨fl, P, r3, r4⟩ := fmaN_spec nf fX fc1 fe (big (by linarith only [m c3]))
    (big (by rw [ve, abs_sub_comm]; linarith only [rh, bXc]))
  replace r3 := rnd r3
  replace r4 := rnd r4
  rw [ve] at r4
  refine ⟨fh, fl, tn_real c1 (ac ▸ c2) c3 c4 hX1 hX2 ?_ r3 rh r4⟩
  have g := mul_le_mul_of_nonneg_right (hP (val x) hx) ph.le
  rw [← abs_of_pos ph, ← abs_mul, abs_of_pos ph] at g
  rw [show G (val x) * 2 ^ (K : ℤ) - val (tnX x) * (1 / Real.pi) =
    (G (val x) - val x * (1 / Real.pi)) * 2 ^ (K : ℤ) by rw [vX]; ring]
  refine g.trans (le_of_eq ?_)
  rw [vX, abs_mul, abs_of_pos ph]; ring

/-! ## The programs -/

/-- **`tnCr` rounds correctly**, if the slow path does. -/
theorem tnCr_spec (nf : Bool) {G : ℝ → ℝ} (hP : TnReal G) {x slow : Binary64}
    (hd : tnDom x) (hs : Fin64 slow ∧ val slow = Model.roundAt fmt (G (val x))) :
    Fin64 (tnCr nf x slow) ∧ val (tnCr nf x slow) = Model.roundAt fmt (G (val x)) := by
  obtain ⟨fx, K, -, hK, hD, fX, vX, hX1, hX2, hx⟩ := tnDom_spec hd
  obtain ⟨fh, fl, he, hl, h1, h2, y1, y2⟩ := tnHL_spec nf hP fX vX hX1 hX2 hx
  obtain ⟨fE, vE⟩ := tnE_spec
  unfold tnCr
  dsimp only
  generalize tnHL nf x = r at fh fl he hl h1 h2 ⊢
  set Y := G (val x) with hYd
  split_ifs with ht
  · exact hs
  · have hb : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (r.1 + (r.2 - r.1 * d64 tnE))) =
        BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (r.1 + (r.2 + r.1 * d64 tnE))) := by
      refine BitVec.xor_eq_zero_iff.1 (BitVec.eq_of_toNat_eq ?_)
      rw [show (0#64).toNat = 0 from rfl]; omega
    have hw := congrArg BitVec.toNat hb
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _),
      Nat.mod_eq_of_lt (toNatBits_lt64 _)] at hw
    have heq : r.1 + (r.2 - r.1 * d64 tnE) = r.1 + (r.2 + r.1 * d64 tnE) := by
      rw [← ExecFloat.Binary.ofNatBits_toNatBits (r.1 + (r.2 - r.1 * d64 tnE)), hw,
        ExecFloat.Binary.ofNatBits_toNatBits]
    obtain ⟨fb, vb⟩ := Log2p1.lp_ziv fh fl fE vE (he.trans (by linarith only [y1])) (hl.trans (by linarith only [y1]))
      (by linarith only [y1]) (by linarith only [y2]) (congrArg val heq)
    generalize r.1 + (r.2 - r.1 * d64 tnE) = b at fb vb ⊢
    have rr := rn_err (Y * 2 ^ (K : ℤ))
    rw [← vb] at rr
    have t1 := abs_sub_abs_le_abs_sub (val b) (Y * 2 ^ (K : ℤ))
    have t2 := abs_sub_abs_le_abs_sub (Y * 2 ^ (K : ℤ)) (val b)
    rw [abs_sub_comm] at t2
    obtain ⟨f, v, -⟩ := tnS_spec hK hD fb (by linarith only [t2, rr, y1, y2]) (by linarith only [t1, rr, y2])
    refine ⟨f, ?_⟩
    have y4 : 1 / 4 ≤ |Y * 2 ^ (K : ℤ)| := by linarith only [y1]
    have ed : Y * 2 ^ (K : ℤ) * 2 ^ (-(K : ℤ)) = Y := by
      rw [mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, mul_one]
    have := roundAt_mul_two_zpow (v := Y * 2 ^ (K : ℤ)) (-(K : ℤ)) (m1022_of y4) (m1022_scale hK y4)
    rw [v, vb, ← this, ed]

/-- **`tnIn` encloses strictly**, if the slow path does. -/
theorem tnIn_spec (nf : Bool) {G : ℝ → ℝ} (hP : TnReal G) {x : Binary64}
    {slow : Binary64 × Binary64} (hd : tnDom x) (hs : EnclX slow.1 slow.2 (G (val x))) :
    EnclX (tnIn nf x slow).1 (tnIn nf x slow).2 (G (val x)) := by
  obtain ⟨fx, K, -, hK, hD, fX, vX, hX1, hX2, hx⟩ := tnDom_spec hd
  obtain ⟨fh, fl, he, hl, h1, h2, y1, y2⟩ := tnHL_spec nf hP fX vX hX1 hX2 hx
  unfold tnIn
  generalize (tnHL nf x).1 = h at fh he h1 h2 ⊢
  generalize (tnHL nf x).2 = l at fl he hl ⊢
  set Y := G (val x) with hYd
  unfold tnInR
  split_ifs with ht
  · have h900 : (2 : ℝ) ^ (-900 : ℤ) ≤ |val h| := by
      have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-900 : ℤ) ≤ -2)
      refine this.trans ?_
      norm_num; linarith only [h1]
    have h1001 : (4 : ℝ) ≤ 2 ^ (1001 : ℤ) := by
      have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (2 : ℤ) ≤ 1001)
      norm_num at this ⊢
    have hE := nbr_ab (K := tnW) (D := 2 ^ 44) (by decide) (by norm_num) (by norm_num) (Y := Y * 2 ^ (K : ℤ))
      (ε := 36 / 10 / 2 ^ 65) (κ := 1 / 2 ^ 35) fh fh fl h900 (by linarith only [abs_nonneg (val h)])
      (by linarith only [h2, h1001]) (by norm_num) (by linarith only [hl, h1]) (by linarith only [he, h1])
      (by push_cast; linarith only [h1]) ht
    unfold nbrAB at hE
    dsimp only at hE ⊢
    -- the ends are near `h`
    obtain ⟨fw, i, vw, i1, -⟩ := nbrHalf_spec (K := tnW) (D := 2 ^ 44) (by decide) (by norm_num) (by norm_num) fh h900
    have pi := two_zpow_pos i
    have bw : |val (nbrHalf tnW h)| ≤ 1 / 100 := by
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
    have c1 := abs_sub (val l) (val (nbrHalf tnW h))
    have c2 := abs_add_le (val l) (val (nbrHalf tnW h))
    obtain ⟨f1, v1⟩ := sub_ok fl fw (b4 (by linarith only [c1, hl, bw]))
    obtain ⟨f2, v2⟩ := add_ok fl fw (b4 (by linarith only [c2, hl, bw]))
    have r1 := rn_abs (val l - val (nbrHalf tnW h))
    have r2 := rn_abs (val l + val (nbrHalf tnW h))
    rw [← v1] at r1
    rw [← v2] at r2
    obtain ⟨g1, l1, l2, s1⟩ := near f1 (by linarith only [r1, c1, hl, bw])
    obtain ⟨g2, u1, u2, s2⟩ := near f2 (by linarith only [r2, c2, hl, bw])
    have ss : 0 < val (h + (l - nbrHalf tnW h)) * val (h + (l + nbrHalf tnW h)) := by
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

/-! ## In front of a slow path -/

/-- `tnAccF` on the word of `x`. -/
theorem tnAccF_spec (nf : Bool) {G : ℝ → ℝ} (hP : TnReal G) {acc : BitVec 64 → Binary64} {x : Binary64}
    (h : Fin64 (acc (bits64 x)) ∧ val (acc (bits64 x)) = Model.roundAt fmt (G (val x))) :
    Fin64 (tnAccF nf acc (bits64 x)) ∧ val (tnAccF nf acc (bits64 x)) = Model.roundAt fmt (G (val x)) := by
  unfold tnAccF
  rw [show ExecFloat.Binary.ofNatBits (bits64 x).toNat = x by
    rw [sp64_bits, ExecFloat.Binary.ofNatBits_toNatBits]]
  split_ifs with hd
  · exact tnCr_spec nf hP hd h
  · exact h

/-- Off the domain nothing changes. -/
theorem tnDom_out {x : Binary64} (h : ¬ (2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
    ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3df0000000000000)) : ¬ tnDom x := by
  unfold tnDom
  have hw := toNatBits_lt64 x
  rw [BitVec.toNat_sub, BitVec.toNat_and, show (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat =
      ExecFloat.Binary.toNatBits x by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw],
    show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    show (0x0050000000000000#64).toNat = 5 * 2 ^ 52 from rfl,
    show (0x3da0000000000000#64).toNat = 986 * 2 ^ 52 from rfl]
  omega

theorem tnAccF_zero (nf : Bool) {acc : BitVec 64 → Binary64} {x : Binary64} (hx : Fin64 x) (h0 : val x = 0)
    (h : acc (bits64 x) = x) : tnAccF nf acc (bits64 x) = x := by
  unfold tnAccF
  rw [show ExecFloat.Binary.ofNatBits (bits64 x).toNat = x by
    rw [sp64_bits, ExecFloat.Binary.ofNatBits_toNatBits],
    ite_eq_right (tnDom_out (by rw [sp64_zero hx h0]; omega))]
  exact h

theorem tnSlowF_spec (nf : Bool) {G : ℝ → ℝ} (hP : TnReal G) {slow : Binary64 → Binary64 × Binary64}
    {x : Binary64} (h : EnclX (slow x).1 (slow x).2 (G (val x))) :
    EnclX (tnSlowF nf slow x).1 (tnSlowF nf slow x).2 (G (val x)) := by
  unfold tnSlowF
  split_ifs with hd
  · exact tnIn_spec nf hP hd h
  · exact h

theorem tnSlowF_out (nf : Bool) (slow : Binary64 → Binary64 × Binary64) {x : Binary64}
    (h : ¬ (2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3df0000000000000)) : tnSlowF nf slow x = slow x :=
  ite_eq_right (tnDom_out h)

/-! ## `atanpi` and `asinpi` -/

/-- An odd `G = F/π` with `F` next to `t`. -/
private theorem tnReal_of {F : ℝ → ℝ} (h0 : F 0 = 0) (hodd : ∀ t, F (-t) = -F t)
    (hF : ∀ t, 0 < t → t < 1 / 4096 → |F t - t| ≤ t ^ 3 / 2) : TnReal (fun t => F t / Real.pi) := by
  have hp := Real.pi_gt_three
  have i1 : 1 / Real.pi ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hp.le
  have i0 : 0 < 1 / Real.pi := by positivity
  have pos : ∀ t, 0 < t → t ≤ 1 / 2 ^ 32 → |F t / Real.pi - t * (1 / Real.pi)| ≤ t / 2 ^ 66 := fun t t0 t1 => by
    have h := hF t t0 (by linarith only [t1])
    have h2 : t ^ 2 ≤ (1 / 2 ^ 32) ^ 2 := pow_le_pow_left₀ t0.le t1 2
    have h3 : t ^ 3 ≤ t * (1 / 2 ^ 64) := by
      rw [show t ^ 3 = t * t ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left (h2.trans (by norm_num)) t0.le
    rw [show F t / Real.pi - t * (1 / Real.pi) = (F t - t) * (1 / Real.pi) by ring, abs_mul, abs_of_pos i0]
    have := mul_le_mul (h.trans (by linarith only [h3] : _ ≤ t * (1 / 2 ^ 65))) i1 i0.le (by positivity)
    linarith only [this, t0]
  intro t ht
  rcases lt_trichotomy t 0 with h | h | h
  · have := pos (-t) (by linarith only [h]) (by rwa [abs_of_neg h] at ht)
    rw [hodd] at this
    rw [abs_of_neg h, ← abs_neg]
    dsimp only
    rwa [show -(F t / Real.pi - t * (1 / Real.pi)) = -F t / Real.pi - -t * (1 / Real.pi) by ring]
  · subst h; simp [h0]
  · rw [abs_of_pos h] at ht ⊢; exact pos t h ht

theorem tnReal_atanpi : TnReal atanpiR := by
  refine tnReal_of Real.arctan_zero Real.arctan_neg fun t t0 t1 => ?_
  obtain ⟨a, b⟩ := Mathri.Real.arctan_tiny t0 t1
  rw [abs_le]; constructor <;> linarith only [a, b, pow_pos t0 3]

theorem tnReal_asinpi : TnReal asinpiR := by
  refine tnReal_of Real.arcsin_zero Real.arcsin_neg fun t t0 t1 => ?_
  obtain ⟨a, b⟩ := Mathri.Real.arcsin_tiny t0 t1
  rw [abs_le]; constructor <;> linarith only [a, b, pow_pos t0 3]

end Mathri.Atanpi
