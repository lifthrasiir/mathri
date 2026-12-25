/-
The neighbour test for binary32 results of either sign (`Mathri.F64.NbrS` for binary64): the ends of
a binary32 interval version from a binary64 kernel value `y` of known error, in round-to-nearest,
with no integer steps and no table-maker's dilemma.

`w = nbrHalf K y` is a little less than half a binary32 unit of `y`'s binade, `2^i·(1 - δ)` with
`K = 24·2^52 + δ·2^53`; `lo = (float)(y - w)`, `hi = (float)(y + w)`. When their words differ by one,
with the same sign and exponent (`nbrOK32`), the exact value is strictly between them
(`nbr_enclX32`). About `δ` of the inputs fail, for a slow path: `δ` can be as small as the kernel's
error allows, `2^25` times its relative error and `2^-27` more.
-/
module

public import Mathri.F32.Directed
public import Mathri.F64.Cvt
public import Mathri.F64.Nbr
import Mathri.F32.Cmp
import Mathri.F32.Sign
import Mathri.F32.EFT
import Mathri.F32.EndsX
import Mathri.F32.Interval
import Mathri.F64.Err
import Mathri.Real.Nbr

@[expose] public section

namespace Mathri.F32

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F64 (rndF nbrHalf)

set_option exponentiation.threshold 2000
set_option maxRecDepth 8000

/-- The test: the words of `lo` and `hi` differ by one, with the same sign and exponent. -/
def nbrOK32 (lo hi : Binary32) : Prop :=
  ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits hi) -
      BitVec.ofNat 32 (ExecFloat.Binary.toNatBits lo) + 1#32) &&& 0xfffffffd#32) |||
    ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits lo) ^^^
      BitVec.ofNat 32 (ExecFloat.Binary.toNatBits hi)) >>> 23) = 0#32

instance (lo hi : Binary32) : Decidable (nbrOK32 lo hi) := by unfold nbrOK32; infer_instance

private theorem nbr32_mask {x : BitVec 32} (h : x &&& 0xfffffffd#32 = 0#32) :
    x.toNat = 0 ∨ x.toNat = 2 := by
  have e : x = x &&& 2#32 := by
    have h1 : x &&& (0xfffffffd#32 ||| 2#32) = x := by
      rw [show (0xfffffffd#32 ||| 2#32) = BitVec.allOnes 32 by decide, BitVec.and_allOnes]
    rw [BitVec.and_or_distrib_left, h, BitVec.zero_or] at h1
    exact h1.symm
  have e2 := congrArg BitVec.toNat e
  rw [BitVec.toNat_and, show (2#32).toNat = 2 ^ 1 from rfl, Nat.and_two_pow] at e2
  rcases Bool.eq_false_or_eq_true (x.toNat.testBit 1) with t | t <;> rw [t] at e2 <;>
    simp at e2 <;> omega

/-- The words that pass: one exponent and sign, one apart. -/
theorem nbrOK32_words {lo hi : Binary32} (h : nbrOK32 lo hi) :
    ExecFloat.Binary.toNatBits lo / 2 ^ 23 = ExecFloat.Binary.toNatBits hi / 2 ^ 23 ∧
      (ExecFloat.Binary.toNatBits hi = ExecFloat.Binary.toNatBits lo + 1 ∨
        ExecFloat.Binary.toNatBits lo = ExecFloat.Binary.toNatBits hi + 1) := by
  obtain ⟨h1, h2⟩ := BitVec.or_eq_zero_iff.1 h
  have hl := bits32_lt lo
  have hh := bits32_lt hi
  set a := ExecFloat.Binary.toNatBits lo
  set b := ExecFloat.Binary.toNatBits hi
  rw [BitVec.ushiftRight_xor_distrib, BitVec.xor_eq_zero_iff] at h2
  have h4 := congrArg BitVec.toNat h2
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hh] at h4
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at h4
  have h5 := nbr32_mask h1
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h5
  rw [show (1#32).toNat = 1 from rfl] at h5
  omega

/-- Two words that pass, as neighbours `M·2^J` and `(M+1)·2^J` in some order. -/
private theorem nbrOK32_vals {lo hi : Binary32} (h : nbrOK32 lo hi) (fl : Fin32 lo) (fh : Fin32 hi)
    (hn : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits lo % 2 ^ 31) :
    ∃ M J : ℤ, -149 ≤ J ∧ ((2 ^ 23 ≤ M ∧ M + 1 < 2 ^ 24) ∨ (-2 ^ 24 < M ∧ M + 1 ≤ -2 ^ 23)) ∧
      ((val lo = M * 2 ^ J ∧ val hi = (M + 1) * 2 ^ J) ∨
        (val hi = M * 2 ^ J ∧ val lo = (M + 1) * 2 ^ J)) := by
  obtain ⟨he, hd⟩ := nbrOK32_words h
  have ll := bits32_lt lo
  have hl := val_of_word lo fl (by omega)
  have hh := val_of_word hi fh (by omega)
  set a := ExecFloat.Binary.toNatBits lo
  set b := ExecFloat.Binary.toNatBits hi
  rw [← he, show b / 2 ^ 31 = a / 2 ^ 31 by omega] at hh
  obtain ⟨J, hJ⟩ : ∃ J : ℤ, J = ((a / 2 ^ 23 % 256 : ℕ) : ℤ) - 150 := ⟨_, rfl⟩
  rw [← hJ] at hl hh
  obtain ⟨m, hm⟩ : ∃ m, m = 2 ^ 23 + a % 2 ^ 23 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = 2 ^ 23 + b % 2 ^ 23 := ⟨_, rfl⟩
  rw [← hm] at hl
  rw [← hk] at hh
  have hJ1 : -149 ≤ J := by omega
  by_cases hs : a / 2 ^ 31 = 1
  · rw [ite_eq_left hs] at hl hh
    rcases hd with hd | hd
    · have e : k = m + 1 := by omega
      refine ⟨-(k : ℤ), J, hJ1, .inr (by omega), .inr ⟨by rw [hh]; push_cast; ring, by
        rw [hl, e]; push_cast; ring⟩⟩
    · have e : m = k + 1 := by omega
      refine ⟨-(m : ℤ), J, hJ1, .inr (by omega), .inl ⟨by rw [hl]; push_cast; ring, by
        rw [hh, e]; push_cast; ring⟩⟩
  · rw [ite_eq_right hs, one_mul] at hl hh
    rcases hd with hd | hd
    · have e : k = m + 1 := by omega
      refine ⟨m, J, hJ1, .inl (by omega), .inl ⟨by rw [hl]; norm_cast, by rw [hh, e]; push_cast; ring⟩⟩
    · have e : m = k + 1 := by omega
      refine ⟨k, J, hJ1, .inl (by omega), .inr ⟨by rw [hh]; norm_cast, by rw [hl, e]; push_cast; ring⟩⟩

/-- **The neighbour test over reals**: `lo` and `hi`, the roundings of values within `ε` of `V - w`
and `V + w`, pass it; then a `Y` within `e` of `V` is strictly between them. -/
theorem nbr32_core {lo hi : Binary32} {A B V w Y e ε δ : ℝ} {i : ℤ} (fl : Fin32 lo) (fh : Fin32 hi)
    (hn : (2 : ℝ) ^ (-126 : ℤ) ≤ |val lo|) (ht : nbrOK32 lo hi)
    (vl : val lo = Model.roundAt fmt A) (vh : val hi = Model.roundAt fmt B)
    (hA : |A - (V - w)| ≤ ε) (hB : |B - (V + w)| ≤ ε) (hw : w = 2 ^ i * (1 - δ))
    (hδ : δ ≤ 1 / 4) (hV : |V - Y| ≤ e) (he : e + ε < δ * 2 ^ i) :
    EnclX lo hi Y ∧ val lo < Y ∧ Y < val hi := by
  obtain ⟨M, J, hJ, hM, hv⟩ := nbrOK32_vals ht fl fh (by
    by_contra hc
    exact absurd (abs_val_lt_of_word32 (x := lo) (by omega)) (not_lt.2 hn))
  have hU := two_zpow_pos J
  have G : ∀ n : ℤ, |n| ≤ 2 ^ 24 → OnGrid ((n : ℝ) * 2 ^ J) := fun n hn => onGrid_of_int_le n J hn hJ
  obtain ⟨hl, hh, h1, h2⟩ := Mathri.Real.nbr_real (rd := Model.roundAt fmt) (G := OnGrid)
    (fun g hg z => round_nearest hg z) (G _ (by rw [abs_le]; omega)) (G _ (by rw [abs_le]; omega))
    (G _ (by rw [abs_le]; omega)) (G _ (by rw [abs_le]; omega)) hv vl vh hA hB hw hδ hV he
  have hgap : ∀ z : Binary32, Fin32 z → val lo < val z → val z < val hi → False := by
    intro z fz hz1 hz2
    rw [hl] at hz1
    rw [hh] at hz2
    have hz : (2 : ℝ) ^ (J + 23) ≤ |val z| := by
      rw [zpow_add₀ (by norm_num), show (2 : ℝ) ^ (23 : ℤ) = 2 ^ 23 by norm_cast]
      rcases hM with ⟨m1, -⟩ | ⟨-, m2⟩
      · have : (2 : ℝ) ^ 23 ≤ M := by exact_mod_cast m1
        have := mul_le_mul_of_nonneg_right this hU.le
        exact le_abs.2 (.inl (by linarith only [this, hz1]))
      · have : (M : ℝ) + 1 ≤ -2 ^ 23 := by exact_mod_cast m2
        have := mul_le_mul_of_nonneg_right this hU.le
        exact le_abs.2 (.inr (by linarith only [this, hz2]))
    obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fz) (J + 23) hz
    rw [add_sub_cancel_right] at hn
    rw [hn] at hz1 hz2
    have k1 : M < n := by exact_mod_cast lt_of_mul_lt_mul_right hz1 hU.le
    have k2 : n < M + 1 := by exact_mod_cast lt_of_mul_lt_mul_right hz2 hU.le
    omega
  have hl0 : val lo ≠ 0 := by
    rw [hl]; refine mul_ne_zero ?_ hU.ne'; exact_mod_cast (by omega : M ≠ 0)
  have hh0 : val hi ≠ 0 := by
    rw [hh]; refine mul_ne_zero ?_ hU.ne'; exact_mod_cast (by omega : M + 1 ≠ 0)
  refine ⟨enclX_of ⟨.inr ⟨fl, h1.le⟩, .inr ⟨fh, h2.le⟩, fun z fz k1 k2 => ?_⟩
    (fun z fz k => hgap z fz (by rw [k]; exact h1) (by rw [k]; exact h2))
    (fun _ _ k => absurd k hl0) (fun _ _ k => absurd k hh0), h1, h2⟩
  rcases k1 with k1 | ⟨-, k1⟩
  · exact absurd (k1 ▸ fl) (by decide)
  rcases k2 with k2 | ⟨-, k2⟩
  · exact absurd (k2 ▸ fh) (by decide)
  exact hgap z fz k1 k2

/-- The ends of a binary64 kernel value `y`: `(float)(y - w)` and `(float)(y + w)`. -/
def nbrF32 (K : BitVec 64) (y : Binary64) : Binary32 × Binary32 :=
  (rndF (y - nbrHalf K y), rndF (y + nbrHalf K y))

/-- **The ends of `y`** enclose strictly when they pass the neighbour test, for `y` within `ε·|y|` of
`Y` and in the normal range of binary32, below `3·2^126`. -/
theorem nbr_enclX32 {K : BitVec 64} {D : ℕ} (hK : K.toNat = 24 * 2 ^ 52 + D) (hD0 : 0 < D)
    (hD : D ≤ 2 ^ 51) {y : Binary64} {Y ε : ℝ} (fy : F64.Fin64 y)
    (hy1 : (2 : ℝ) ^ (-125 : ℤ) ≤ |F64.val y|) (hy2 : |F64.val y| ≤ 3 * 2 ^ (126 : ℤ))
    (hV : |F64.val y - Y| ≤ ε * |F64.val y|) (hε : ε + 1 / 2 ^ 52 ≤ (D : ℝ) / 2 ^ 78)
    (h : nbrOK32 (nbrF32 K y).1 (nbrF32 K y).2) : EnclX (nbrF32 K y).1 (nbrF32 K y).2 Y := by
  obtain ⟨fw, i, vw, i1, i2⟩ := F64.nbrHalf_spec' (k := 24) (by norm_num) hK hD0 hD fy
    ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans hy1)
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD0
  have hDr' : (D : ℝ) ≤ 2 ^ 51 := by exact_mod_cast hD
  have hi := two_zpow_pos i
  have hy0 : 0 < |F64.val y| := (two_zpow_pos _).trans_le hy1
  have hw0 : 0 ≤ F64.val (nbrHalf K y) := by
    rw [vw]; exact mul_nonneg hi.le (by linarith only [hDr'])
  have hw1 : F64.val (nbrHalf K y) ≤ |F64.val y| / 2 ^ 24 := by
    have := mul_le_mul_of_nonneg_left (by linarith only [hDr] : 1 - (D : ℝ) / 2 ^ 53 ≤ 1) hi.le
    rw [← vw] at this
    linarith only [this, i1]
  have hw2 : |F64.val (nbrHalf K y)| ≤ |F64.val y| / 2 ^ 24 := by rwa [abs_of_nonneg hw0]
  have hbig : (3 : ℝ) * 2 ^ (126 : ℤ) * 2 ≤ 2 ^ (1023 : ℤ) := by norm_num
  have hη : F64.η ≤ |F64.val y| / 2 ^ 100 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right hy1 (by norm_num))
    unfold F64.η; norm_num
  have key : ∀ z : ℝ, |z| ≤ |F64.val y| + |F64.val y| / 2 ^ 24 →
      |Model.roundAt F64.fmt z - z| ≤ 1 / 2 ^ 52 * |F64.val y| := by
    intro z hz
    have e := F64.roundAt_err z
    rw [F64.u_val] at e
    exact e.trans (by linarith only [hz, hη, hy0])
  have a1 := (abs_sub (F64.val y) (F64.val (nbrHalf K y))).trans (add_le_add le_rfl hw2)
  have a2 := (abs_add_le (F64.val y) (F64.val (nbrHalf K y))).trans (add_le_add le_rfl hw2)
  have fl : F64.Fin64 (y - nbrHalf K y) := F64.sub_fin fy fw
    (a1.trans (by linarith only [hy2, hbig, hy0]))
  have fh : F64.Fin64 (y + nbrHalf K y) := F64.add_fin fy fw
    (a2.trans (by linarith only [hy2, hbig, hy0]))
  have e1 := key _ a1
  have e2 := key _ a2
  rw [← F64.sub_val fl] at e1
  rw [← F64.add_val fh] at e2
  have hmax : ∀ z : Binary64, F64.Fin64 z → |F64.val z| ≤ 4 * 2 ^ (125 : ℤ) * 7 / 4 →
      Fin32 (rndF z) ∧ val (rndF z) = Model.roundAt fmt (F64.val z) := fun z fz hz =>
    F64.rnd_spec_max fz (hz.trans (by rw [posMax_eq]; norm_num))
  have b1 := abs_sub_abs_le_abs_sub (F64.val (y - nbrHalf K y)) (F64.val y - F64.val (nbrHalf K y))
  have b2 := abs_sub_abs_le_abs_sub (F64.val (y + nbrHalf K y)) (F64.val y + F64.val (nbrHalf K y))
  have c126 : (2 : ℝ) ^ (126 : ℤ) = 2 * 2 ^ (125 : ℤ) := by norm_num
  obtain ⟨gl, vl⟩ := hmax _ fl (by linarith only [b1, e1, a1, hy2, hy0, c126])
  obtain ⟨gh, vh⟩ := hmax _ fh (by linarith only [b2, e2, a2, hy2, hy0, c126])
  unfold nbrF32 at h ⊢
  refine (nbr32_core (δ := (D : ℝ) / 2 ^ 53) (V := F64.val y) (w := F64.val (nbrHalf K y))
    (e := ε * |F64.val y|) (ε := 1 / 2 ^ 52 * |F64.val y|) (i := i) gl gh ?_ h vl vh e1 e2 vw
    (by linarith only [hDr']) hV ?_).1
  · -- `lo` is normal: a grid value of magnitude below `2^-126` is no nearest to one above it
    by_contra hc
    rw [not_le] at hc
    have d1 : |F64.val y| - |F64.val y| / 2 ^ 24 ≤ |F64.val y - F64.val (nbrHalf K y)| := by
      have := abs_sub_abs_le_abs_sub (F64.val y) (F64.val (nbrHalf K y))
      linarith only [this, hw2]
    have d2 := abs_sub_abs_le_abs_sub (F64.val y - F64.val (nbrHalf K y))
      (F64.val (y - nbrHalf K y))
    rw [abs_sub_comm (F64.val y - _)] at d2
    have c : (2 : ℝ) ^ (-125 : ℤ) = 2 * 2 ^ (-126 : ℤ) := by norm_num
    have h0 := round_nearest onGrid_zero (F64.val (y - nbrHalf K y))
    have hh := halfUlp_le (F64.val (y - nbrHalf K y))
    have hr := (Model.abs_roundAt_sub_le fmt (F64.val (y - nbrHalf K y))).trans hh
    rw [← vl, u_eq] at hr
    have hη32 : η = 2 ^ (-126 : ℤ) / 2 ^ 24 := by rw [η_eq]; norm_num
    rw [hη32] at hr
    have d3 := abs_sub_abs_le_abs_sub (F64.val (y - nbrHalf K y)) (val (rndF (y - nbrHalf K y)))
    rw [abs_sub_comm] at d3
    have hp := two_zpow_pos (-126)
    rw [c] at hy1
    generalize (2 : ℝ) ^ (-126 : ℤ) = p at hr hc hy1 hp
    linarith only [hr, d1, d2.trans e1, d3, hc, hy1, hp, hy0]
  · have h1 := mul_le_mul_of_nonneg_right hε hy0.le
    have h2 := mul_lt_mul_of_pos_left i2 (by positivity : 0 < (D : ℝ) / 2 ^ 78)
    norm_num at h2
    linarith only [h1, h2]

end Mathri.F32
