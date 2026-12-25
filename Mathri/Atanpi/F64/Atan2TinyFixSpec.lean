/-
**The fast tiny branch of the binary64 `atan2pi` locates `arctan(Q)/π`** (`a2pFix_btw`), on finite
`0 < a`, `b ≥ 2^-967`, `Q = a/b ≤ 2^-55`: where the branch does not take `slow`, it lies strictly
between `t` and `t + 1` units of `2^(K - 1074 - d)`, for the constant `C = 1087 - d`.

* `fix_pair`: `(p, s)` is within `2^-66` of `V = (A/B)/π`, relatively;
* `fixU_val`: `U` is within `1` of `V'·2^65` for a `V'` within `2^-65` of `p + s`, relatively
  (`RN(s·2^65)` read off the word of `s + 1.5·2^-13`).
-/
module

public import Mathri.Atanpi.F64.Atan2TinyFixWord
public import Mathri.Atanpi.F64.Atan2TinyWord
import Mathri.Atanpi.F64.Atan2TinyErr
import Mathri.Atanpi.F64.MulZ
import Mathri.Atanpi.F64.MulReal
import Mathri.Atan.F64.RedDivS
import Mathri.Atan.F64.Comb
import Mathri.F64.Ops
import Mathri.F64.Scale
import Mathri.F64.Bits
import Mathri.F64.Special
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Atanpi

open Mathri.Atan Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- **The double-double** `(A/B)·(1/π)`. -/
private theorem fix_pair (fm : Bool) {A B : Binary64} (fA : Fin64 A) (fB : Fin64 B)
    (hA1 : 1 / 4 ≤ val A) (hA2 : val A < 1 / 2) (hB1 : 1 / 2 ≤ val B) (hB2 : val B < 1)
    {k : Binary64 × Binary64}
    (hk : k = ap64MulS fm ((a64DivS fm A (d64 wZero64) B).1, (a64DivS fm A (d64 wZero64) B).2)) :
    Fin64 k.1 ∧ Fin64 k.2 ∧ 1 / 16 ≤ val k.1 ∧ val k.1 < 1 / 2 ∧ |val k.2| ≤ 1 / 2 ^ 20 ∧
      |val k.1 + val k.2 - val A / val B * (1 / Real.pi)| ≤
        val A / val B * (1 / Real.pi) / 2 ^ 66 ∧
      1 / 13 ≤ val A / val B * (1 / Real.pi) ∧ val A / val B * (1 / Real.pi) ≤ 1 / 3 := by
  have hBp : 0 < val B := by linarith only [hB1]
  set T := val A / val B with hTd
  have hT1 : 1 / 4 < T := by
    rw [hTd, lt_div_iff₀ hBp]; linarith only [hA1, hB2]
  have hT2 : T < 1 := by rw [hTd, div_lt_one hBp]; linarith only [hA2, hB1]
  obtain ⟨fz0, vz0⟩ := sp64_zero64
  obtain ⟨fq1, fq2, -, -, -, hqe⟩ := a64DivS_spec67 (fm := fm) fA fz0 fB
    (by linarith only [hA2]) (by rw [vz0, abs_zero]; linarith only [hA1]) hB1
    (by linarith only [hB2]) (by rw [← hTd]; linarith only [hT1]) (by linarith only [hA2, hB1])
  rw [vz0, add_zero, ← hTd] at hqe
  obtain ⟨-, vq⟩ := div_ok fA fB hBp.ne' (by
    rw [← hTd, abs_of_pos (by linarith only [hT1])]; linarith only [hT2])
  have hq : |val (a64DivS fm A (d64 wZero64) B).1 - T| ≤ T / 2 ^ 53 + 1 / 2 ^ 200 := by
    have h := rn_err T
    rw [abs_of_pos (by linarith only [hT1] : 0 < T)] at h
    rw [show (a64DivS fm A (d64 wZero64) B).1 = A / B from rfl, vq, ← hTd]
    linarith only [h]
  set q := a64DivS fm A (d64 wZero64) B
  have q' := abs_le.1 hq
  have e' := abs_le.1 hqe
  obtain ⟨f1, f2, hM, hs⟩ := ap64MulS_spec2 fm (k := (q.1, q.2)) (T := T) (ε := 1 / 2 ^ 67) fq1 fq2
    (by linarith only [hT1]) (by linarith only [hT2]) (by linarith only [q'.1, hT1])
    (by linarith only [q'.2, hT1]) (by linarith only [q'.1, hT1])
    (by rw [abs_le]; constructor <;> linarith only [q'.1, q'.2, e'.1, e'.2, hT1])
    (by linarith only [hqe])
  rw [← hk] at f1 f2 hM hs
  obtain ⟨-, hip0, hip1⟩ := ip_close
  have hV1 : 1 / 13 ≤ T * (1 / Real.pi) := by
    have := mul_le_mul hT1.le hip0 (by norm_num) (by linarith only [hT1]); linarith only [this]
  have hV2 : T * (1 / Real.pi) ≤ 1 / 3 := by
    have := mul_le_mul hT2.le hip1 (by linarith only [hip0]) (by norm_num); linarith only [this]
  set V := T * (1 / Real.pi)
  have hs2 : |val k.2| ≤ 1 / 2 ^ 20 := by linarith only [hs, hT2]
  have s' := abs_le.1 hs2
  have M' := abs_le.1 hM
  refine ⟨f1, f2, ?_, ?_, hs2, by linarith only [hM, hV1], hV1, hV2⟩
  · linarith only [M'.1, s'.2, hV1, hV2]
  · linarith only [M'.2, s'.1, hV1, hV2]

/-- The fraction of a normal word of the binade `[2^(E - 1023), 2^(E - 1022))`. -/
private theorem word_binade {t : Binary64} (ft : Fin64 t) {E : ℕ} (hE : 1 ≤ E)
    (h1 : (2 : ℝ) ^ ((E : ℤ) - 1023) ≤ val t) (h2 : val t < 2 ^ ((E : ℤ) - 1022)) :
    ∃ m : ℕ, m < 2 ^ 52 ∧ ExecFloat.Binary.toNatBits t = E * 2 ^ 52 + m ∧
      val t = ((2 ^ 52 + m : ℕ) : ℝ) * 2 ^ ((E : ℤ) - 1075) := by
  obtain ⟨-, -, v⟩ := pos_word ft (le_trans (zpow_le_zpow_right₀ (by norm_num) (by omega)) h1)
  obtain ⟨b1, b2⟩ := wordAbs_bounds (ExecFloat.Binary.toNatBits t)
  rw [← v] at b1 b2
  have c1 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (h1.trans_lt b2)
  have c2 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (b1.trans_lt h2)
  have hE' : ExecFloat.Binary.toNatBits t / 2 ^ 52 = E := by omega
  refine ⟨ExecFloat.Binary.toNatBits t % 2 ^ 52, Nat.mod_lt _ (by norm_num), ?_, ?_⟩
  · rw [← hE', mul_comm]; exact (Nat.div_add_mod _ _).symm
  · rw [v, wordAbs, hE']

/-- `p·2^65` as a word, `p ∈ [1/16, 1/2)`. -/
private theorem fix_p {p : Binary64} (fp : Fin64 p) (h1 : 1 / 16 ≤ val p) (h2 : val p < 1 / 2) :
    ((((bits64 p &&& 0x000fffffffffffff#64) ||| 0x0010000000000000#64) <<<
      (((bits64 p >>> 52) - 1010#64).toNat % 64)).toNat : ℝ) = val p * 2 ^ 65 := by
  obtain ⟨E, hE1, hE2, hE3, hE4⟩ : ∃ E : ℕ, 1019 ≤ E ∧ E ≤ 1021 ∧
      (2 : ℝ) ^ ((E : ℤ) - 1023) ≤ val p ∧ val p < 2 ^ ((E : ℤ) - 1022) := by
    rcases lt_or_ge (val p) (1 / 8) with h | h
    · exact ⟨1019, by norm_num, by norm_num, by norm_num; linarith only [h1], by norm_num; linarith only [h]⟩
    rcases lt_or_ge (val p) (1 / 4) with h' | h'
    · exact ⟨1020, by norm_num, by norm_num, by norm_num; linarith only [h], by norm_num; linarith only [h']⟩
    · exact ⟨1021, by norm_num, by norm_num, by norm_num; linarith only [h'], by norm_num; linarith only [h2]⟩
  obtain ⟨m, hm, hw, hv⟩ := word_binade fp (by omega) hE3 hE4
  have b : (bits64 p).toNat = E * 2 ^ 52 + m := by rw [sp64_bits, hw]
  have e1 : (bits64 p &&& 0x000fffffffffffff#64).toNat = m := by
    rw [BitVec.toNat_and, b, show (0x000fffffffffffff#64).toNat = 2 ^ 52 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    omega
  have e2 : ((bits64 p &&& 0x000fffffffffffff#64) ||| 0x0010000000000000#64).toNat = 2 ^ 52 + m := by
    rw [BitVec.toNat_or, e1, show (0x0010000000000000#64).toNat = 2 ^ 52 from rfl,
      Nat.or_two_pow_eq_add_of_lt hm, add_comm]
  have e3 : ((bits64 p >>> 52) - 1010#64).toNat = E - 1010 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ushiftRight, b, Nat.shiftRight_eq_div_pow,
      show (1010#64).toNat = 1010 from rfl]
    omega
  rw [BitVec.toNat_shiftLeft, e2, e3, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : E - 1010 < 64), hv]
  interval_cases E <;> norm_num <;> rw [Nat.mod_eq_of_lt (by omega)] <;> push_cast <;> ring

/-- `RN(s·2^65)` from the word of `s + 1.5·2^-13`. -/
private theorem fix_s {s : Binary64} (fs : Fin64 s) (h : |val s| ≤ 1 / 2 ^ 20) :
    ∃ w : ℕ, (bits64 (s + d64 wFixM)).toNat = w ∧ w < 2 ^ 63 ∧
      |(w : ℝ) - wFixM - val s * 2 ^ 65| ≤ 1 / 2 := by
  obtain ⟨fM, vM⟩ := of_decodes (w := wFixM) (q := 3 / 2 ^ 14) (by decide +kernel)
  have vM' : val (d64 wFixM) = 3 / 2 ^ 14 := by rw [vM]; push_cast; ring
  have s' := abs_le.1 h
  have ft : Fin64 (s + d64 wFixM) := add_fin fs fM (by
    rw [vM', abs_le]
    have : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
    constructor <;> linarith only [this, s'.1, s'.2])
  have vt := add_val ft
  rw [vM'] at vt
  have g1 : OnGrid (1 / 2 ^ 13 : ℝ) := by
    have h := onGrid_of_int 1 (-13) (by norm_num) (by norm_num)
    rwa [show ((1 : ℤ) : ℝ) * 2 ^ (-13 : ℤ) = 1 / 2 ^ 13 by norm_num] at h
  have b1 : 1 / 2 ^ 13 ≤ val (s + d64 wFixM) := by
    rw [vt]; exact rn_ge g1 (by linarith only [s'.1])
  -- the grid of `2^-65`
  obtain ⟨z, hz0⟩ : ∃ z, z = val s + 3 / 2 ^ 14 := ⟨_, rfl⟩
  rw [← hz0] at vt
  obtain ⟨j, hj⟩ : ∃ j : ℤ, j = round (z * 2 ^ 65) := ⟨_, rfl⟩
  have hjr := abs_le.1 (abs_sub_round (z * 2 ^ 65))
  rw [← hj] at hjr
  have j1 : (j : ℝ) < 2 ^ 53 := by linarith only [hjr.1, s'.2, hz0]
  have j0 : (0 : ℝ) < j := by linarith only [hjr.2, s'.1, hz0]
  have hg : OnGrid ((j : ℝ) * 2 ^ (-65 : ℤ)) := onGrid_of_int j (-65) (by
    rw [abs_of_pos (by exact_mod_cast j0)]; exact_mod_cast j1) (by norm_num)
  have hz : (2 : ℝ) ^ (-65 : ℤ) = 1 / 2 ^ 65 := by norm_num
  have hn := round_nearest hg z
  rw [← vt, hz] at hn
  have hd : |(j : ℝ) * (1 / 2 ^ 65) - z| ≤ 1 / 2 / 2 ^ 65 := by
    rw [abs_le]; constructor <;> linarith only [hjr.1, hjr.2]
  have hE := abs_le.1 (hn.trans hd)
  obtain ⟨m, hm, hw, hv⟩ := word_binade (E := 1010) ft (by norm_num)
    (by norm_num; linarith only [b1]) (by norm_num; linarith only [hE.2, s'.2, hz0])
  refine ⟨_, sp64_bits _, by rw [hw]; omega, ?_⟩
  have hv' : val (s + d64 wFixM) * 2 ^ 65 = ((2 ^ 52 + m : ℕ) : ℝ) := by
    rw [hv, show ((1010 : ℕ) : ℤ) - 1075 = -65 by norm_num, hz, mul_assoc, one_div,
      inv_mul_cancel₀ (by norm_num), mul_one]
  rw [hw, show (wFixM : ℕ) = 1010 * 2 ^ 52 + 2 ^ 51 by norm_num [wFixM]]
  push_cast at hv' ⊢
  rw [abs_le]; constructor <;> linarith only [hv', hE.1, hE.2, hz0]

/-- **`U`** is within `1` of `V·2^65`. -/
private theorem fixU_val {k : Binary64 × Binary64} {V : ℝ} (f1 : Fin64 k.1) (f2 : Fin64 k.2)
    (h1 : 1 / 16 ≤ val k.1) (h2 : val k.1 < 1 / 2) (h3 : |val k.2| ≤ 1 / 2 ^ 20)
    (hV : |val k.1 + val k.2 - V| ≤ 1 / 3 / 2 ^ 65) (hV1 : 1 / 14 ≤ V) (hV2 : V ≤ 7 / 20) :
    |((a2pFixU k).toNat : ℝ) - V * 2 ^ 65| < 1 ∧ 2 ^ 61 ≤ (a2pFixU k).toNat ∧
      (a2pFixU k).toNat < 3 * 2 ^ 62 := by
  have hp := fix_p f1 h1 h2
  obtain ⟨w, hw, hw2, hs⟩ := fix_s f2 h3
  unfold a2pFixU
  set P := ((bits64 k.1 &&& 0x000fffffffffffff#64) ||| 0x0010000000000000#64) <<<
      (((bits64 k.1 >>> 52) - 1010#64).toNat % 64)
  have hM : (BitVec.ofNat 64 wFixM).toNat = wFixM := rfl
  have v' := abs_le.1 hV
  have t' := abs_le.1 hs
  have r1 : |(P.toNat : ℝ) + w - wFixM - V * 2 ^ 65| < 1 := by
    rw [abs_lt]; constructor <;> linarith only [hp, v'.1, v'.2, t'.1, t'.2]
  have r1' := abs_lt.1 r1
  have n1 : 2 ^ 61 + wFixM ≤ P.toNat + w := by
    have : ((2 ^ 61 + wFixM : ℕ) : ℝ) ≤ (P.toNat + w : ℕ) := by push_cast; linarith only [r1'.1, hV1]
    exact_mod_cast this
  have n2 : P.toNat + w < 3 * 2 ^ 62 + wFixM := by
    have : ((P.toNat + w : ℕ) : ℝ) < (3 * 2 ^ 62 + wFixM : ℕ) := by push_cast; linarith only [r1'.2, hV2]
    exact_mod_cast this
  have hU : (P + bits64 (k.2 + d64 wFixM) - BitVec.ofNat 64 wFixM).toNat = P.toNat + w - wFixM := by
    rw [BitVec.toNat_sub, BitVec.toNat_add, hw, hM]
    unfold wFixM at n1 n2 ⊢
    omega
  rw [hU]
  refine ⟨?_, by omega, by omega⟩
  rw [Nat.cast_sub (by omega)]; push_cast; exact r1

/-- **The branch's integer** in units of `σ`: `U` is within `1` of `arctan(Q)/π = Z·σ`, and `t` is
`U >> n`, `2^n·σ` one unit of `t`. -/
theorem fix_core (fm : Bool) {C : BitVec 64} {d : ℕ} (hd : d ≤ 1) (hC : C.toNat + d = 1087)
    {A B : Binary64} {f : BitVec 64} {Q : ℝ} (hn : TinyNorm A B f Q) (hQ0 : 0 < Q)
    (hQ : Q ≤ 1 / 2 ^ 55) {W : A2pFix} (hW : W = a2pFixW C (a2pFixU (ap64MulS fm
      ((a64DivS fm A (d64 wZero64) B).1, (a64DivS fm A (d64 wZero64) B).2))) f) :
    ∃ (K t n U : ℕ) (Z σ : ℝ), W.K.toNat = K ∧ W.t.toNat = t ∧ K ≤ 966 ∧
      t < 2 ^ (53 + d) ∧ (K = 0 ∨ 2 ^ (52 + d) ≤ t) ∧ t = U / 2 ^ n ∧
      (W.bad = false → U % 2 ^ n ≠ 0) ∧ 0 < σ ∧ |(U : ℝ) - Z| < 1 ∧
      Real.arctan Q / Real.pi = Z * σ ∧ (2 : ℝ) ^ ((K : ℤ) - 1074 - d) = 2 ^ n * σ := by
  obtain ⟨fA, fB, A1, A2, B1, B2, hf1, hQe⟩ := hn
  obtain ⟨k, hk⟩ : ∃ k, k = ap64MulS fm ((a64DivS fm A (d64 wZero64) B).1,
    (a64DivS fm A (d64 wZero64) B).2) := ⟨_, rfl⟩
  rw [← hk] at hW
  subst hW
  obtain ⟨f1, f2, h1, h2, h3, hV, hV1, hV2⟩ := fix_pair fm fA fB A1 A2 B1 B2 hk
  set T := val A / val B with hT
  -- the exponent
  obtain ⟨e, he⟩ : ∃ e : ℤ, e = (f.toNat : ℤ) - 2097 := ⟨_, rfl⟩
  rw [← he] at hQe
  have hep := two_zpow_pos e
  have hf2 : f.toNat ≤ 2043 := by
    by_contra hc
    have g1 : (2 : ℝ) ^ (-53 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have g2 : (2 : ℝ) ^ (-53 : ℤ) = 4 / 2 ^ 55 := by norm_num
    have hT1 : 1 / 4 < T := by
      rw [hT, lt_div_iff₀ (by linarith only [B1])]; linarith only [A1, B2]
    rw [g2] at g1
    have := mul_lt_mul hT1 g1 (by norm_num) (by linarith only [hT1])
    rw [hQe] at hQ; linarith only [this, hQ]
  -- `F·2^-e` against `T/π`
  have hF := atan_tiny100 hQ0.le hQ
  set F := Real.arctan Q / Real.pi with hFd
  have hF0 : 0 < F := div_pos (Real.arctan_pos.2 hQ0) Real.pi_pos
  obtain ⟨Y, hY⟩ : ∃ Y, Y = F * 2 ^ (-e) := ⟨_, rfl⟩
  have hFY : F = Y * 2 ^ e := by
    rw [hY, mul_assoc, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero, mul_one]
  have hY0 : 0 < Y := by rw [hY]; exact mul_pos hF0 (two_zpow_pos _)
  have hYV : |T * (1 / Real.pi) - Y| ≤ Y / 2 ^ 100 := by
    have g1 : |Q / Real.pi - F| ≤ F / 2 ^ 100 := by
      rw [hFd, ← sub_div, abs_div, abs_of_pos Real.pi_pos, div_div, mul_comm Real.pi, ← div_div]
      exact div_le_div_of_nonneg_right hF Real.pi_pos.le
    have g2 : Q / Real.pi - F = (T * (1 / Real.pi) - Y) * 2 ^ e := by rw [hQe, hFY]; ring
    rw [g2, abs_mul, abs_of_pos hep, hFY, mul_div_right_comm] at g1
    exact le_of_mul_le_mul_right g1 hep
  have y' := abs_le.1 hYV
  have hY1 : 1 / 14 ≤ Y := by linarith only [y'.2, hV1, hY0]
  have hY2 : Y ≤ 7 / 20 := by linarith only [y'.1, hV2, hY0]
  have v' := abs_le.1 hV
  obtain ⟨hU, hU1, hU2⟩ := fixU_val (V := Y) f1 f2 h1 h2 h3
    (by rw [abs_le]; constructor <;> linarith only [y'.1, y'.2, v'.1, v'.2, hV2, hY2]) hY1 hY2
  obtain ⟨n, K, t, hK, ht, hnK, htn, hK2, ht2, hKt, hb'⟩ := fixW_spec hd hC hU1 hU2 hf2
  refine ⟨K, t, n, _, Y * 2 ^ 65, 2 ^ (e - 65), hK, ht, hK2, ht2, hKt, htn, hb', two_zpow_pos _, hU,
    ?_, ?_⟩
  · rw [hFY, mul_assoc, show (2 : ℝ) ^ 65 = 2 ^ (65 : ℤ) by norm_cast, ← zpow_add₀ (by norm_num)]
    congr 2; ring
  · rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; omega

/-- **The fast tiny branch locates `arctan(Q)/π`**, where it does not take `slow`. -/
theorem a2pFix_btw (fm : Bool) {C : BitVec 64} {d : ℕ} (hd : d ≤ 1) (hC : C.toNat + d = 1087)
    {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (ha : 0 < val a)
    (hb : (2 : ℝ) ^ (-967 : ℤ) ≤ val b) (hQ : val a / val b ≤ 1 / 2 ^ 55)
    (hbad : (a2pFix fm C a b).bad = false) :
    ∃ K t : ℕ, (a2pFix fm C a b).K.toNat = K ∧ (a2pFix fm C a b).t.toNat = t ∧ K ≤ 966 ∧
      t < 2 ^ (53 + d) ∧ (K = 0 ∨ 2 ^ (52 + d) ≤ t) ∧
      (t : ℝ) * 2 ^ ((K : ℤ) - 1074 - d) < Real.arctan (val a / val b) / Real.pi ∧
      Real.arctan (val a / val b) / Real.pi < ((t : ℝ) + 1) * 2 ^ ((K : ℤ) - 1074 - d) := by
  obtain ⟨K, t, n, U, Z, σ, hK, ht, hK2, ht2, hKt, htn, hb', hσ, hU, e2, e1⟩ :=
    fix_core fm hd hC (a2pTiny_norm fa fb ha hb) (div_pos ha ((two_zpow_pos _).trans_le hb)) hQ rfl
  refine ⟨K, t, hK, ht, hK2, ht2, hKt, ?_⟩
  obtain ⟨g1, g2⟩ := fixW_btw (hb' hbad) hU
  rw [← htn] at g1 g2
  rw [e1, e2, ← mul_assoc, ← mul_assoc]
  exact ⟨mul_lt_mul_of_pos_right g1 hσ, mul_lt_mul_of_pos_right g2 hσ⟩

/-- The word `Mathri.Atanpi.A2pFix.rn`. -/
theorem A2pFix.rn_word {W : A2pFix} {K t : ℕ} (hK : W.K.toNat = K) (ht : W.t.toNat = t)
    (hK2 : K ≤ 966) (ht2 : t < 2 ^ 54) : W.rn = d64 (K * 2 ^ 52 + (t + 1) / 2) := by
  have e1 : ((W.K <<< 52) + ((W.t + 1#64) >>> 1)).toNat = K * 2 ^ 52 + (t + 1) / 2 := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_add, hK, ht,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, show (1#64).toNat = 1 from rfl]
    omega
  unfold A2pFix.rn
  rw [e1]

end Mathri.Atanpi
