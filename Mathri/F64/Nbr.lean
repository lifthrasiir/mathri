/-
The neighbour test: the ends of a binary64 interval version from a kernel value `V` of known error,
with no integer steps and no table-maker's dilemma.

With `w` a little less than half a unit of `V`, take `lo = RN(V - w)` and `hi = RN(V + w)`. If they
are adjacent (`hi` the next binary64 after `lo`) and in one binade, then `V` lies strictly between
them, at least `δ·2^i` from both, for `w = 2^i·(1 - δ)`: a value within less than that of `V` is
enclosed strictly by `[lo, hi]` (`nbr_core`). The test needs no knowledge of the binade of `V`
against that of `w`: `2^j` is at least `δ·2^i` from `w` for every `j` (`Mathri.Real.half_sep`), and `2^j` is
half the gap that was found.

* `nbrHalf K a`: `w`, from the exponent of `a`; `K = 53·2^52 + δ·2^53`.
* `nbrOK lo hi`: the test on the words of positive ends, one comparison.
* `nbr_tq`: the ends of `V = t + t·q`, `lo = t + (t·q - w)` and `hi = t + (t·q + w)` by FMA.
-/
module

public import Mathri.F64.Directed
public import Mathri.F64.Ops
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F64.EndsX
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.Interval
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.Real.Nbr

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The word `δ·2^53`-shifted half unit: `2^i·(1 - δ)` with `2^i` half the unit of `a`'s binade. -/
def nbrHalf (K : BitVec 64) (a : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits
    ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a) &&& 0x7ff0000000000000#64) - K).toNat

/-- The test: the word of `hi` is that of `lo` plus one, with the same exponent. -/
def nbrOK (lo hi : Binary64) : Prop :=
  (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits hi) -
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits lo) - 1#64) |||
    ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits lo) ^^^
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits hi)) >>> 52) = 0#64

instance (lo hi : Binary64) : Decidable (nbrOK lo hi) := by unfold nbrOK; infer_instance

/-- The words of ends that pass the test. -/
theorem nbrOK_words {lo hi : Binary64} (h : nbrOK lo hi)
    (h0 : ExecFloat.Binary.toNatBits lo < 2 ^ 63) :
    ExecFloat.Binary.toNatBits hi = ExecFloat.Binary.toNatBits lo + 1 ∧
      ExecFloat.Binary.toNatBits lo % 2 ^ 52 + 1 < 2 ^ 52 := by
  obtain ⟨h1, h2⟩ := BitVec.or_eq_zero_iff.1 h
  have hl := toNatBits_lt64 lo
  have hh := toNatBits_lt64 hi
  set a := ExecFloat.Binary.toNatBits lo
  set b := ExecFloat.Binary.toNatBits hi
  have e : b = a + 1 := by
    have := congrArg BitVec.toNat h1
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this
    omega
  refine ⟨e, ?_⟩
  rw [BitVec.ushiftRight_xor_distrib, BitVec.xor_eq_zero_iff] at h2
  have h4 := congrArg BitVec.toNat h2
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hh] at h4
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at h4
  omega

/-- **The neighbour test**: `lo` and `hi`, the roundings of values within `ε` of `V - w` and
`V + w`, are adjacent in one binade; then a `Y` within `e` of `V` is strictly between them. -/
theorem nbr_core {lo hi : Binary64} {A B V w Y e ε δ : ℝ} {i : ℤ} (fl : Fin64 lo) (fh : Fin64 hi)
    (hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits lo) (hp : ExecFloat.Binary.toNatBits lo < 2 ^ 63)
    (ht : nbrOK lo hi) (vl : val lo = Model.roundAt fmt A) (vh : val hi = Model.roundAt fmt B)
    (hA : |A - (V - w)| ≤ ε) (hB : |B - (V + w)| ≤ ε) (hw : w = 2 ^ i * (1 - δ))
    (hδ : δ ≤ 1 / 4) (hV : |V - Y| ≤ e) (he : e + ε < δ * 2 ^ i) :
    EnclX lo hi Y ∧ val lo < Y ∧ Y < val hi := by
  obtain ⟨hb, hm⟩ := nbrOK_words ht hp
  have hfl := (fin_iff_word64 lo).1 fl
  have hlo := val_word fl (by omega)
  have hhi := val_word fh (by omega)
  rw [ite_eq_left hp, one_mul, Nat.mod_eq_of_lt hp] at hlo
  rw [ite_eq_left (by omega), one_mul, Nat.mod_eq_of_lt (by omega), hb] at hhi
  unfold wordAbs at hlo hhi
  set a := ExecFloat.Binary.toNatBits lo with had
  rw [show (a + 1) / 2 ^ 52 = a / 2 ^ 52 by omega, show (a + 1) % 2 ^ 52 = a % 2 ^ 52 + 1 by omega]
    at hhi
  obtain ⟨J, hJ⟩ : ∃ J : ℤ, J = ((a / 2 ^ 52 : ℕ) : ℤ) - 1075 := ⟨_, rfl⟩
  have hJ1 : -1074 ≤ J := by omega
  rw [← hJ] at hlo hhi
  obtain ⟨M, hM⟩ : ∃ M : ℤ, M = ((2 ^ 52 + a % 2 ^ 52 : ℕ) : ℤ) := ⟨_, rfl⟩
  have hM1 : 2 ^ 52 ≤ M := by omega
  have hM2 : M + 1 < 2 ^ 53 := by omega
  have hMr : (M : ℝ) = ((2 ^ 52 + a % 2 ^ 52 : ℕ) : ℝ) := by rw [hM, Int.cast_natCast]
  have hlo' : val lo = (M : ℝ) * 2 ^ J := by rw [hlo, hMr]
  have hhi' : val hi = ((M : ℝ) + 1) * 2 ^ J := by rw [hhi, hMr]; push_cast; ring
  have hU := two_zpow_pos J
  -- the grid points around
  have g1 : OnGrid (((M - 1 : ℤ) : ℝ) * 2 ^ J) := onGrid_of_int _ _ (by rw [abs_lt]; omega) hJ1
  have g2 : OnGrid (((M + 2 : ℤ) : ℝ) * 2 ^ J) := onGrid_of_int_le _ _ (by rw [abs_le]; omega) hJ1
  push_cast at g1 g2
  have hx : (2 : ℝ) ^ J = 2 * 2 ^ (J - 1) := by rw [zpow_sub₀ (by norm_num), zpow_one]; ring
  have hs := Mathri.Real.half_sep hδ i (J - 1)
  rw [← hw] at hs
  set s := (2 : ℝ) ^ (J - 1)
  -- `A` rounds to `lo`, `B` to `hi`
  have a1 := round_nearest g1 A
  have a2 := round_nearest (onGrid_val fh) A
  have b1 := round_nearest (onGrid_val fl) B
  have b2 := round_nearest g2 B
  rw [← vl] at a1 a2
  rw [← vh] at b1 b2
  have hA1 : val lo - s ≤ A := by
    by_contra hc
    rw [abs_of_pos (by linarith only [hc, hx, two_zpow_pos (J - 1)])] at a1
    rcases le_abs.1 a1 with h | h <;> linarith only [h, hc, hlo', hx, two_zpow_pos (J - 1)]
  have hA2 : A ≤ val lo + s := by
    by_contra hc
    rw [abs_of_neg (by linarith only [hc, two_zpow_pos (J - 1)])] at a2
    rcases le_abs.1 a2 with h | h <;>
      linarith only [h, hc, hlo', hhi', hx, two_zpow_pos (J - 1)]
  have hB1 : val hi - s ≤ B := by
    by_contra hc
    rw [abs_of_pos (by linarith only [hc, two_zpow_pos (J - 1)])] at b1
    rcases le_abs.1 b1 with h | h <;>
      linarith only [h, hc, hlo', hhi', hx, two_zpow_pos (J - 1)]
  have hB2 : B ≤ val hi + s := by
    by_contra hc
    rw [abs_of_neg (by linarith only [hc, two_zpow_pos (J - 1)])] at b2
    rcases le_abs.1 b2 with h | h <;>
      linarith only [h, hc, hhi', hx, two_zpow_pos (J - 1)]
  have hd : val hi = val lo + 2 * s := by rw [hhi', hlo', hx]; ring
  obtain ⟨A1, A2⟩ := abs_le.1 hA
  obtain ⟨B1, B2⟩ := abs_le.1 hB
  obtain ⟨V1, V2⟩ := abs_le.1 hV
  have hY1 : val lo < Y := by
    rcases le_abs.1 hs with h | h
    · linarith only [h, he, hB1, hd, B2, V2]
    · linarith only [h, he, hA1, A2, V2]
  have hY2 : Y < val hi := by
    rcases le_abs.1 hs with h | h
    · linarith only [h, he, hA2, hd, A1, V1]
    · linarith only [h, he, hB2, B1, V1]
  have hl0 : 0 < val lo := by
    rw [hlo']; exact mul_pos (by exact_mod_cast (by omega : 0 < M)) hU
  -- nothing in between
  have hgap : ∀ z : Binary64, Fin64 z → val lo < val z → val hi ≤ val z := by
    intro z fz hz
    obtain ⟨-, h2⟩ := next_spec fl hl0
    obtain ⟨-, h3⟩ := h2 z fz hz
    rwa [← had, ← hb, ExecFloat.Binary.ofNatBits_toNatBits] at h3
  refine ⟨enclX_of ⟨.inr ⟨fl, hY1.le⟩, .inr ⟨fh, hY2.le⟩, fun z fz h1 h2 => ?_⟩ (fun z fz h => ?_)
    (fun _ _ h => absurd h hl0.ne') (fun h => absurd h (by linarith only [hl0, hY1])), hY1, hY2⟩
  · rcases h1 with h1 | ⟨-, h1⟩
    · exact absurd (h1 ▸ fl) ninf_not_fin
    rcases h2 with h2 | ⟨-, h2⟩
    · exact absurd (h2 ▸ fh) pinf_not_fin
    exact absurd (hgap z fz h1) (not_le.2 h2)
  · have := hgap z fz (by rw [h]; exact hY1)
    rw [h] at this
    exact absurd this (not_le.2 hY2)

/-- **`w`**: for `|a|` from `2^-960` up, `2^i·(1 - δ)` with `2^i = 2^-k·2^E` for `a` in the binade
of `2^E`: half its unit for `k = 53`, half its binary32 unit for `k = 24`. -/
theorem nbrHalf_specW' {k : ℕ} (hk1 : k ≤ 53) {K : BitVec 64} {D : ℕ}
    (hK : K.toNat = k * 2 ^ 52 + D) (hD0 : 0 < D)
    (hD : D ≤ 2 ^ 51) {a : Binary64} (fa : Fin64 a) (ha : (2 : ℝ) ^ (-960 : ℤ) ≤ |val a|) :
    Fin64 (nbrHalf K a) ∧ ∃ i : ℤ, val (nbrHalf K a) = 2 ^ i * (1 - (D : ℝ) / 2 ^ 53) ∧
      2 ^ i * 2 ^ k ≤ |val a| ∧ |val a| < 2 ^ i * 2 ^ (k + 1) := by
  have hf := (fin_iff_word64 a).1 fa
  have hw := toNatBits_lt64 a
  have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits a % 2 ^ 63 := by
    by_contra h
    have h1 := abs_val_lt_of_word (x := a) (by omega)
    have h2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-960 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith only [h1, h2, ha]
  have hv := val_word fa hn
  set n := ExecFloat.Binary.toNatBits a
  obtain ⟨b1, b2⟩ := wordAbs_bounds (n % 2 ^ 63)
  have hav : |val a| = wordAbs (n % 2 ^ 63) := by
    rw [hv, abs_mul, abs_of_nonneg (a := wordAbs _) ((two_zpow_pos _).le.trans b1)]
    split_ifs <;> simp
  obtain ⟨E, hE⟩ : ∃ E, E = n % 2 ^ 63 / 2 ^ 52 := ⟨_, rfl⟩
  rw [← hav, ← hE] at b1 b2
  have hE1 : 62 ≤ E := by
    by_contra h
    have h2 : (2 : ℝ) ^ ((E : ℤ) - 1022) ≤ 2 ^ (-960 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith only [h2, b2, ha]
  have hE2 : E < 2047 := by omega
  have hm : (BitVec.ofNat 64 n &&& 0x7ff0000000000000#64).toNat = E * 2 ^ 52 := by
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
  have hz : ((BitVec.ofNat 64 n &&& 0x7ff0000000000000#64) - K).toNat =
      (E - (k + 1)) * 2 ^ 52 + (2 ^ 52 - D) := by
    rw [BitVec.toNat_sub, hm, hK]; omega
  unfold nbrHalf
  rw [hz]
  set z := (E - (k + 1)) * 2 ^ 52 + (2 ^ 52 - D) with hzd
  have hz1 : z < 0x7ff0000000000000 := by omega
  have fz := fin_of_word hz1
  have bz := bits_lt64 z (by omega)
  refine ⟨fz, (E : ℤ) - 1023 - k, ?_, ?_, ?_⟩
  · rw [val_eq_wordVal fz (by rw [bz]; omega), bz]
    unfold wordVal wordAbs
    rw [ite_eq_right (by omega), show z / 2 ^ 52 = E - (k + 1) by omega,
      show 2 ^ 52 + z % 2 ^ 52 = 2 ^ 53 - D by omega, Nat.cast_sub (by omega),
      show (((E - (k + 1) : ℕ) : ℤ) - 1075) = ((E : ℤ) - 1023 - k) + (-53) by omega,
      zpow_add₀ (by norm_num), zpow_neg]
    push_cast
    norm_num
    ring
  · rw [← zpow_natCast (2 : ℝ) k, ← zpow_add₀ (by norm_num)]
    convert b1 using 2; ring
  · rw [← zpow_natCast (2 : ℝ) (k + 1), ← zpow_add₀ (by norm_num)]
    convert b2 using 2; push_cast; ring

/-- `nbrHalf_specW'` from `2^-900` up. -/
theorem nbrHalf_spec' {k : ℕ} (hk1 : k ≤ 53) {K : BitVec 64} {D : ℕ}
    (hK : K.toNat = k * 2 ^ 52 + D) (hD0 : 0 < D)
    (hD : D ≤ 2 ^ 51) {a : Binary64} (fa : Fin64 a) (ha : (2 : ℝ) ^ (-900 : ℤ) ≤ |val a|) :
    Fin64 (nbrHalf K a) ∧ ∃ i : ℤ, val (nbrHalf K a) = 2 ^ i * (1 - (D : ℝ) / 2 ^ 53) ∧
      2 ^ i * 2 ^ k ≤ |val a| ∧ |val a| < 2 ^ i * 2 ^ (k + 1) :=
  nbrHalf_specW' hk1 hK hD0 hD fa ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans ha)

/-- `w` for `k = 53`: `2^i` is half the unit of `a`'s binade. -/
theorem nbrHalf_specW {K : BitVec 64} {D : ℕ} (hK : K.toNat = 53 * 2 ^ 52 + D) (hD0 : 0 < D)
    (hD : D ≤ 2 ^ 51) {a : Binary64} (fa : Fin64 a) (ha : (2 : ℝ) ^ (-960 : ℤ) ≤ |val a|) :
    Fin64 (nbrHalf K a) ∧ ∃ i : ℤ, val (nbrHalf K a) = 2 ^ i * (1 - (D : ℝ) / 2 ^ 53) ∧
      2 ^ i * 2 ^ 53 ≤ |val a| ∧ |val a| < 2 ^ i * 2 ^ 54 :=
  nbrHalf_specW' (k := 53) le_rfl hK hD0 hD fa ha

/-- `nbrHalf_specW` from `2^-900` up. -/
theorem nbrHalf_spec {K : BitVec 64} {D : ℕ} (hK : K.toNat = 53 * 2 ^ 52 + D) (hD0 : 0 < D)
    (hD : D ≤ 2 ^ 51) {a : Binary64} (fa : Fin64 a) (ha : (2 : ℝ) ^ (-900 : ℤ) ≤ |val a|) :
    Fin64 (nbrHalf K a) ∧ ∃ i : ℤ, val (nbrHalf K a) = 2 ^ i * (1 - (D : ℝ) / 2 ^ 53) ∧
      2 ^ i * 2 ^ 53 ≤ |val a| ∧ |val a| < 2 ^ i * 2 ^ 54 :=
  nbrHalf_specW hK hD0 hD fa ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans ha)

/-- The ends of `t + t·q`: `t + (t·q - w)` and `t + (t·q + w)`. -/
def nbrTQ (K : BitVec 64) (t q : Binary64) : Binary64 × Binary64 :=
  (t + ExecFloat.Binary.fma t q (-nbrHalf K t), t + ExecFloat.Binary.fma t q (nbrHalf K t))

/-- One end, `t + RN(t·q + c)` for `c = ±w`. -/
private theorem nbr_end {t q c : Binary64} {κ : ℝ} (ft : Fin64 t) (fq : Fin64 q) (fc : Fin64 c)
    (ht1 : (2 : ℝ) ^ (-960 : ℤ) ≤ val t) (ht2 : val t ≤ 2 ^ (1001 : ℤ)) (hκ : κ ≤ 1 / 2)
    (hq : |val q| ≤ κ) (hc : |val c| ≤ val t / 2 ^ 53) :
    Fin64 (t + ExecFloat.Binary.fma t q c) ∧ ∃ A : ℝ,
      val (t + ExecFloat.Binary.fma t q c) = Model.roundAt fmt A ∧
      |A - (val t * val q + val t + val c)| ≤ (κ / 2 ^ 53 + 1 / 2 ^ 100) * val t ∧
      val t / 4 ≤ val (t + ExecFloat.Binary.fma t q c) := by
  have ht0 : 0 < val t := (two_zpow_pos _).trans_le ht1
  have hη : η ≤ val t / 2 ^ 110 := by
    have h1 : η = 2 ^ (-960 : ℤ) / 2 ^ 115 := by unfold η; norm_num
    rw [h1]
    exact (div_le_div_of_nonneg_right ht1 (by norm_num)).trans
      (div_le_div_of_nonneg_left ht0.le (by norm_num) (by norm_num))
  have hb : (2 : ℝ) ^ (1001 : ℤ) * 4 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (1023 : ℤ) = 1001 + 22 by norm_num, zpow_add₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_left (by norm_num) (two_zpow_pos _).le
  have hm : |val t * val q| ≤ κ * val t := by
    rw [abs_mul, abs_of_pos ht0, mul_comm κ]; exact mul_le_mul_of_nonneg_left hq ht0.le
  have hκt : κ * val t ≤ 1 / 2 * val t := mul_le_mul_of_nonneg_right hκ ht0.le
  have hs : |val t * val q + val c| ≤ κ * val t + val t / 2 ^ 53 :=
    (abs_add_le _ _).trans (add_le_add hm hc)
  have ff : Fin64 (ExecFloat.Binary.fma t q c) := fma_fin ft fq fc (by
    linarith only [hs, hκt, ht0, ht2, hb])
  have vf := fma_val ff
  have ef := roundAt_err (val t * val q + val c)
  rw [← vf, u_val] at ef
  set f := ExecFloat.Binary.fma t q c
  have ef' : |val f - (val t * val q + val c)| ≤ (κ / 2 ^ 53 + 1 / 2 ^ 100) * val t := by
    refine ef.trans ?_
    linarith only [hs, hη, ht0]
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  obtain ⟨e1, e2⟩ := abs_le.1 ef'
  have hf1 : -(6 / 10 * val t) ≤ val f := by linarith only [s1, e1, hκt, ht0]
  have hf2 : val f ≤ 6 / 10 * val t := by linarith only [s2, e2, hκt, ht0]
  have fs : Fin64 (t + f) := add_fin ft ff (by
    rw [abs_le]; constructor <;> linarith only [hf1, hf2, ht0, ht2, hb])
  have vs := add_val fs
  refine ⟨fs, val t + val f, vs, ?_, ?_⟩
  · rw [show val t + val f - (val t * val q + val t + val c) =
      val f - (val t * val q + val c) by ring]
    exact ef'
  · have := (abs_le.1 (roundAt_err (val t + val f))).1
    rw [← vs, u_val, abs_of_pos (by linarith only [hf1, ht0])] at this
    linarith only [this, hf1, hf2, hη, ht0]

/-- **The ends of `t + t·q`** enclose strictly when they pass the neighbour test, for `t + t·q`
within `ε·t` of `Y` and any `w = 2^i·(1 - δ)` whose errors are below `δ·2^i`. -/
theorem nbr_tqC {w : Binary64} {D : ℕ} {i : ℤ} (hD0 : 0 < D) (hD : D ≤ 2 ^ 51) (fw : Fin64 w)
    (vw : val w = 2 ^ i * (1 - (D : ℝ) / 2 ^ 53)) {t q : Binary64} {Y ε κ : ℝ} (ft : Fin64 t) (fq : Fin64 q)
    (i1 : 2 ^ i * 2 ^ 53 ≤ val t)
    (ht1 : (2 : ℝ) ^ (-960 : ℤ) ≤ val t) (ht2 : val t ≤ 2 ^ (1001 : ℤ)) (hκ : κ ≤ 1 / 2)
    (hq : |val q| ≤ κ) (hV : |val t * val q + val t - Y| ≤ ε * val t)
    (he : ε * val t + (κ / 2 ^ 53 + 1 / 2 ^ 100) * val t < (D : ℝ) / 2 ^ 53 * 2 ^ i)
    (h : nbrOK (t + ExecFloat.Binary.fma t q (-w)) (t + ExecFloat.Binary.fma t q w)) :
    EnclX (t + ExecFloat.Binary.fma t q (-w)) (t + ExecFloat.Binary.fma t q w) Y := by
  have ht0 : 0 < val t := (two_zpow_pos _).trans_le ht1
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD0
  have hDr' : (D : ℝ) ≤ 2 ^ 51 := by exact_mod_cast hD
  have hi := two_zpow_pos i
  have hwa : |val w| ≤ val t / 2 ^ 53 := by
    have h1 : 0 ≤ 1 - (D : ℝ) / 2 ^ 53 := by linarith only [hDr']
    rw [vw, abs_of_nonneg (mul_nonneg hi.le h1)]
    have := mul_le_mul_of_nonneg_left (by linarith only [hDr] : 1 - (D : ℝ) / 2 ^ 53 ≤ 1) hi.le
    linarith only [this, i1]
  obtain ⟨fl, A, vl, hA, hl⟩ := nbr_end ft fq (neg_fin fw) ht1 ht2 hκ hq
    (by rw [val_neg fw, abs_neg]; exact hwa)
  obtain ⟨fh, B, vh, hB, -⟩ := nbr_end ft fq fw ht1 ht2 hκ hq hwa
  rw [val_neg fw] at hA
  have hl0 : 0 < val (t + ExecFloat.Binary.fma t q (-w)) := by linarith only [hl, ht0]
  obtain ⟨-, w1⟩ := word_pos fl hl0
  have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits (t + ExecFloat.Binary.fma t q (-w)) := by
    by_contra hc
    have h1 := abs_val_lt_of_word (x := t + ExecFloat.Binary.fma t q (-w)) (by omega)
    rw [abs_of_pos hl0] at h1
    have h2 : (2 : ℝ) ^ (-1022 : ℤ) * 4 ≤ 2 ^ (-960 : ℤ) := by
      rw [show (-960 : ℤ) = -1022 + 62 by norm_num, zpow_add₀ (by norm_num)]
      exact mul_le_mul_of_nonneg_left (by norm_num) (two_zpow_pos _).le
    linarith only [h1, h2, hl, ht1]
  exact (nbr_core (δ := (D : ℝ) / 2 ^ 53) fl fh hn (by omega) h vl vh
    (by rwa [sub_eq_add_neg]) hB vw (by linarith only [hDr']) hV he).1

/-- `nbr_tqC` for `w` from the binade of `t`. -/
theorem nbr_tqW {K : BitVec 64} {D : ℕ} (hK : K.toNat = 53 * 2 ^ 52 + D) (hD0 : 0 < D)
    (hD : D ≤ 2 ^ 51) {t q : Binary64} {Y ε κ : ℝ} (ft : Fin64 t) (fq : Fin64 q)
    (ht1 : (2 : ℝ) ^ (-960 : ℤ) ≤ val t) (ht2 : val t ≤ 2 ^ (1001 : ℤ)) (hκ : κ ≤ 1 / 2)
    (hq : |val q| ≤ κ) (hV : |val t * val q + val t - Y| ≤ ε * val t)
    (hε : ε + (κ / 2 ^ 53 + 1 / 2 ^ 100) ≤ (D : ℝ) / 2 ^ 107)
    (h : nbrOK (nbrTQ K t q).1 (nbrTQ K t q).2) :
    EnclX (nbrTQ K t q).1 (nbrTQ K t q).2 Y := by
  have ht0 : 0 < val t := (two_zpow_pos _).trans_le ht1
  obtain ⟨fw, i, vw, i1, i2⟩ := nbrHalf_specW hK hD0 hD ft (by rwa [abs_of_pos ht0])
  rw [abs_of_pos ht0] at i1 i2
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD0
  refine nbr_tqC hD0 hD fw vw ft fq i1 ht1 ht2 hκ hq hV ?_ h
  have h1 := mul_le_mul_of_nonneg_right hε ht0.le
  have h2 := mul_lt_mul_of_pos_left i2 (by positivity : 0 < (D : ℝ) / 2 ^ 107)
  linarith only [h1, h2]

/-! ## `w` from the side of the correction -/

/-- `w`: `nbrHalf K t`, or, for `r < 0`, of the number before `t`. For `t = 2^k` and `q < 0` the result
lies in the binade below `t`'s, where the ends are half as far apart. -/
def nbrHalfR (K : BitVec 64) (t r : Binary64) : Binary64 := ExecFloat.Binary.ofNatBits
  (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits t) - BitVec.ofNat 64 (ExecFloat.Binary.toNatBits r) >>> 63) &&&
    0x7ff0000000000000#64) - K).toNat

theorem nbrHalfR_spec {K : BitVec 64} {D : ℕ} (hK : K.toNat = 53 * 2 ^ 52 + D) (hD0 : 0 < D)
    (hD : D ≤ 2 ^ 51) {t : Binary64} (r : Binary64) (ft : Fin64 t) (ht : (2 : ℝ) ^ (-959 : ℤ) ≤ val t) :
    Fin64 (nbrHalfR K t r) ∧ ∃ i : ℤ, val (nbrHalfR K t r) = 2 ^ i * (1 - (D : ℝ) / 2 ^ 53) ∧
      2 ^ i * 2 ^ 53 ≤ val t ∧ val t ≤ 2 ^ i * 2 ^ 54 := by
  have ht0 : 0 < val t := (two_zpow_pos _).trans_le ht
  obtain ⟨-, w1⟩ := word_pos ft ht0
  have hr := toNatBits_lt64 r
  have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits t := by
    by_contra hc
    have h3 := abs_val_lt_of_word (x := t) (by omega)
    rw [abs_of_pos ht0] at h3
    have h4 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-959 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith only [ht, h3, h4]
  have vt := val_word ft (by omega)
  rw [ite_eq_left (by omega), one_mul, Nat.mod_eq_of_lt (by omega)] at vt
  set n := ExecFloat.Binary.toNatBits t with hnd
  obtain ⟨t1, t2⟩ := wordAbs_bounds n
  rw [← vt] at t1 t2
  have hE : 64 ≤ n / 2 ^ 52 := by
    by_contra hc
    have h4 : (2 : ℝ) ^ (((n / 2 ^ 52 : ℕ) : ℤ) - 1022) ≤ 2 ^ (-959 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact lt_irrefl _ (ht.trans_lt (t2.trans_le h4))
  -- the number before `t`, or `t`
  obtain ⟨σ, hσ, e⟩ : ∃ σ ≤ 1, nbrHalfR K t r = nbrHalf K (ExecFloat.Binary.ofNatBits (n - σ)) := by
    refine ⟨ExecFloat.Binary.toNatBits r / 2 ^ 63, by omega, ?_⟩
    unfold nbrHalfR nbrHalf
    rw [toNatBits_ofNatBits_lt _ (by omega)]
    congr 4
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, ← hnd]
    omega
  set a : Binary64 := ExecFloat.Binary.ofNatBits (n - σ)
  have ba : ExecFloat.Binary.toNatBits a = n - σ := toNatBits_ofNatBits_lt _ (by omega)
  have fa : Fin64 a := (fin_iff_word64 _).2 (by rw [ba]; omega)
  have va := val_word fa (by rw [ba]; omega)
  rw [ba, ite_eq_left (by omega), one_mul, Nat.mod_eq_of_lt (by omega)] at va
  obtain ⟨b1, b2⟩ := wordAbs_bounds (n - σ)
  rw [← va] at b1 b2
  obtain ⟨c, hc, hc1, hc2⟩ : ∃ c : ℤ, (((n - σ) / 2 ^ 52 : ℕ) : ℤ) - 1023 = c ∧ (2 : ℝ) ^ c ≤ val t ∧
      val t ≤ 2 ^ (c + 1) := by
    refine ⟨_, rfl, (zpow_le_zpow_right₀ (by norm_num) (by omega)).trans t1, ?_⟩
    rcases Nat.lt_or_ge (n % 2 ^ 52) σ with h0 | h0
    · refine le_of_eq ?_
      rw [vt]; unfold wordAbs
      rw [show n % 2 ^ 52 = 0 by omega, Nat.add_zero, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast,
        ← zpow_add₀ (by norm_num)]
      congr 1; omega
    · exact t2.le.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
  rw [hc] at b1
  rw [show (((n - σ) / 2 ^ 52 : ℕ) : ℤ) - 1022 = c + 1 by omega] at b2
  have ha0 : 0 < val a := (two_zpow_pos _).trans_le b1
  obtain ⟨fw, i, vw, i1, i2⟩ := nbrHalf_specW hK hD0 hD fa (by
    rw [abs_of_pos ha0]
    exact (zpow_le_zpow_right₀ (by norm_num) (by omega)).trans b1)
  rw [abs_of_pos ha0] at i1 i2
  have e54 : (2 : ℝ) ^ i * 2 ^ 54 = 2 ^ (i + 54) := by
    rw [zpow_add₀ (by norm_num)]; norm_cast
  have e53 : (2 : ℝ) ^ i * 2 ^ 53 = 2 ^ (i + 53) := by
    rw [zpow_add₀ (by norm_num)]; norm_cast
  have j1 : c < i + 54 := by
    have := b1.trans_lt i2
    rw [e54] at this
    exact (zpow_lt_zpow_iff_right₀ (by norm_num)).1 this
  have j2 : i + 53 < c + 1 := by
    have := i1.trans_lt b2
    rw [e53] at this
    exact (zpow_lt_zpow_iff_right₀ (by norm_num)).1 this
  rw [e]
  refine ⟨fw, i, vw, ?_, ?_⟩
  · rw [e53]; exact (zpow_le_zpow_right₀ (by norm_num) (by omega)).trans hc1
  · rw [e54]; exact hc2.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))

/-- The ends of `t + t·q` with `w = nbrHalfR K t r`. -/
def nbrTQR (K : BitVec 64) (t r q : Binary64) : Binary64 × Binary64 :=
  (t + ExecFloat.Binary.fma t q (-nbrHalfR K t r), t + ExecFloat.Binary.fma t q (nbrHalfR K t r))

/-- `nbr_tqC` for `w = nbrHalfR K t r`, whatever `r` is. -/
theorem nbr_tqR {K : BitVec 64} {D : ℕ} (hK : K.toNat = 53 * 2 ^ 52 + D) (hD0 : 0 < D)
    (hD : D ≤ 2 ^ 51) {t q : Binary64} (r : Binary64) {Y ε κ : ℝ} (ft : Fin64 t) (fq : Fin64 q)
    (ht1 : (2 : ℝ) ^ (-959 : ℤ) ≤ val t) (ht2 : val t ≤ 2 ^ (1001 : ℤ)) (hκ : κ ≤ 1 / 2)
    (hq : |val q| ≤ κ) (hV : |val t * val q + val t - Y| ≤ ε * val t)
    (hε : ε + (κ / 2 ^ 53 + 1 / 2 ^ 100) < (D : ℝ) / 2 ^ 107)
    (h : nbrOK (nbrTQR K t r q).1 (nbrTQR K t r q).2) :
    EnclX (nbrTQR K t r q).1 (nbrTQR K t r q).2 Y := by
  have ht0 : 0 < val t := (two_zpow_pos _).trans_le ht1
  obtain ⟨fw, i, vw, i1, i2⟩ := nbrHalfR_spec hK hD0 hD r ft ht1
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD0
  refine nbr_tqC hD0 hD fw vw ft fq i1 ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans ht1) ht2
    hκ hq hV ?_ h
  have h1 := mul_lt_mul_of_pos_right hε ht0
  have h2 := mul_le_mul_of_nonneg_left i2 (by positivity : 0 ≤ (D : ℝ) / 2 ^ 107)
  linarith only [h1, h2]

/-- `nbr_tqW` from `2^-900` up. -/
theorem nbr_tq {K : BitVec 64} {D : ℕ} (hK : K.toNat = 53 * 2 ^ 52 + D) (hD0 : 0 < D)
    (hD : D ≤ 2 ^ 51) {t q : Binary64} {Y ε κ : ℝ} (ft : Fin64 t) (fq : Fin64 q)
    (ht1 : (2 : ℝ) ^ (-900 : ℤ) ≤ val t) (ht2 : val t ≤ 2 ^ (1001 : ℤ)) (hκ : κ ≤ 1 / 2)
    (hq : |val q| ≤ κ) (hV : |val t * val q + val t - Y| ≤ ε * val t)
    (hε : ε + (κ / 2 ^ 53 + 1 / 2 ^ 100) ≤ (D : ℝ) / 2 ^ 107)
    (h : nbrOK (nbrTQ K t q).1 (nbrTQ K t q).2) :
    EnclX (nbrTQ K t q).1 (nbrTQ K t q).2 Y :=
  nbr_tqW hK hD0 hD ft fq ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans ht1) ht2 hκ hq hV hε h

end Mathri.F64
