/-
`pow_in`'s steps from `th`, `tl` on (`Mathri.Pow.pcBodyInW`) under the weaker bounds of
`Mathri.Pow.pcBody_crB`: `th + tl` within `1185·2^-74·|X| + 2^-76` of `X`, `|tl| ≤ 4500·2^-53`.
-/
module

public import Mathri.Pow.F64.IN.Core
import all Mathri.Pow.F64.IN.Core
import all Mathri.Pow.F64.IN.Fast
import Mathri.Pow.F64.CR.Core
import Mathri.Pow.F64.CR.Fast
import Mathri.Pow.F64.CR.Ziv
import Mathri.Pow.F64.CR.Edge
import Mathri.Pow.F64.P0.Spec
import Mathri.Pow.F64.Kernel
import Mathri.Pow.F64.Err
import Mathri.F64.Ends

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 Mathri.Exp2 FloatLib.Floats

variable {nf : Bool}

set_option exponentiation.threshold 2000

set_option maxRecDepth 100000 in
/-- **The fast path encloses `2^X` when its test passes**, for `-1021 ≤ th ≤ 1023`, on any `th`,
`tl` within `2^-39` and `1185·2^-74·|X| + 2^-76` of the exponent `X`. -/
private theorem pcFastIn_genB {nf : Bool} {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2
    c3 c4)
    {th tl : Binary64} {X : ℝ} (fth : Fin64 th) (ftl : Fin64 tl) (hlo : -1021 ≤ val th)
    (hhi : val th ≤ 1023) (hthX : |X - val th| ≤ 1 / 2 ^ 39) (htl : |val tl| ≤ 4500 / 2 ^ 53)
    (het : |val th + val tl - X| ≤ 1185 / 2 ^ 74 * |X| + 1 / 2 ^ 76)
    (ht : (pdEK nf E th).1 * pcWid nf th <
      absF ((pdEK nf E th).1 - ((pdEK nf E th).1 + pdFl nf E th tl) + pdFl nf E th tl)) :
    InN64 (word64 ((pdEK nf E th).1 + pdFl nf E th tl) + (((pdEK nf E th).2.2 >>> 12) <<< 52) -
      (word64 ((pdEK nf E th).1 - ((pdEK nf E th).1 + pdFl nf E th tl) + pdFl nf E th tl) >>>
          63)).toNat
      ((2 : ℝ) ^ X) := by
  have hth : |val th| ≤ 1023 := abs_le.2 ⟨by linarith only [hlo], hhi⟩
  obtain ⟨ie, hi1, hi2, hsc, fk, ffl, hK, hfl⟩ := pdKer_spec (nf :=
      nf) hE fth (by linarith only [hlo])
    (by linarith only [hhi]) ftl (htl.trans (by norm_num))
  obtain ⟨hX1, hX2⟩ := abs_le.1 hthX
  have hXa : |X| ≤ 1024 := abs_le.2 ⟨by linarith only [hX1, hlo], by linarith only [hX2, hhi]⟩
  set d := 1185 / 2 ^ 74 * |X| + 1 / 2 ^ 76 with hdd
  have hd1 : d ≤ 1 / 2 ^ 40 := by
    have : 1185 / 2 ^ 74 * |X| ≤ 1185 / 2 ^ 74 * 1024 := mul_le_mul_of_nonneg_left hXa (by norm_num)
    linarith only [this, hdd]
  have hdX : |val th + val tl - X| ≤ d := by rw [hdd]; exact het
  have hie1 : X - 1 + 1 / 16384 ≤ ie := by linarith only [hi1, hX2]
  have hie2 : ie ≤ X + 1 / 4096 := by linarith only [hi2, hX1]
  obtain ⟨hT1, hT2, -⟩ := e64T hie1 hie2
  set T := (2 : ℝ) ^ (X - ie) with hTd
  set S := (2 : ℝ) ^ (val th + val tl - ie) with hSd
  have hA := pc_comp (A := val (pdEK nf E th).1 + val (pdFl nf E th tl)) hSd hTd hK hdX hd1
  have hd2 : d ≤ 1 / 2 ^ 53 := by
    have : 1185 / 2 ^ 74 * |X| ≤ 1185 / 2 ^ 74 * 1024 := mul_le_mul_of_nonneg_left hXa (by norm_num)
    linarith only [this, hdd]
  have hT0 : 0 ≤ T := by linarith only [hT1]
  have hAT : |val (pdEK nf E th).1 + val (pdFl nf E th tl) - T| ≤ T / 2 ^ 52 := by
    have := mul_le_mul_of_nonneg_right (show 56 / 2 ^ 69 + 7 / 10 * d ≤ 1 / 2 ^ 52 by
      linarith only [hd2]) hT0
    linarith only [this, hA]
  have hS0 : 0 ≤ S := by rw [hSd]; exact (Mathri.Real.two_rpow_pos _).le
  have hST : S ≤ T * (1 + 1 / 2 ^ 51) := by
    obtain ⟨k1, -⟩ := abs_le.1 hK
    obtain ⟨-, k2⟩ := abs_le.1 hAT
    linarith only [k1, k2, hT0, hS0]
  have hl : |val (pdFl nf E th tl)| ≤ T / 2 ^ 11 := by linarith only [hfl, hST, hT0]
  obtain ⟨fW, hW1, hW2⟩ := pcWid_spec' (nf := nf) fth (hth.trans (by norm_num))
  have hE1 : 1 / 2 ^ 63 ≤ val (pcWid nf th) := by
    have : 0 ≤ |val th| / 2 ^ 63 * (1 - 3 / 2 ^ 53) := by positivity
    linarith only [hW1, this]
  have hXth : |X| ≤ |val th| + 1 / 2 ^ 39 := by
    have := abs_sub_abs_le_abs_sub X (val th)
    linarith only [this, hthX]
  have hδ : (56 / 2 ^ 69 + 7 / 10 * d) * T ≤ val (pcWid nf th) * T / 2 := by
    have h1 : 56 / 2 ^ 69 + 7 / 10 * d ≤ val (pcWid nf th) / 2 := by
      rw [hdd]; linarith only [hW1, hXth, abs_nonneg (val th)]
    have := mul_le_mul_of_nonneg_right h1 hT0
    linarith only [this]
  obtain ⟨hen, hfd, hd0, fc, hc0⟩ := inFast_encl hie1 hie2 hsc fk ffl fW hE1 hW2 (hA.trans hδ) hl
    (by linarith only [hX1, hlo]) (by linarith only [hX2, hhi]) ht
  have hw := inN_of_endsF fc hc0 (by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _)]
    intro h0; exact hd0 ((val_word_sign _ hfd).2.2.2 h0)) hen
  have hcw : word64 (scaleF ((pdEK nf E th).1 + pdFl nf E th tl) (pdEK nf E th).2.2) =
      word64 ((pdEK nf E th).1 + pdFl nf E th tl) + (((pdEK nf E th).2.2 >>> 12) <<< 52) := by
    unfold scaleF; exact word64_ofW64 _
  rwa [hcw] at hw

set_option maxRecDepth 100000 in
/-- **`pcBodyIn_in` under the weaker bounds.** -/
theorem pcBodyIn_inB {E : E64Words} {c1 c2 c3 c4 : ℚ}
    (hE : E64Inst E c1 c2 c3 c4) {th tl : Binary64}
    {X : ℝ} {acW : BitVec 64} {acF : Bool} (fth : Fin64 th)
    (hcr : |X - val th| ≤ 1 / 2 ^ 40 * |val th| + 1 / 2 ^ 90)
    (ht : |val th| ≤ 1023 → Fin64 tl ∧ |val tl| ≤ 4500 / 2 ^ 53 ∧
      |val th + val tl - X| ≤ 1185 / 2 ^ 74 * |X| + 1 / 2 ^ 76)
    (hacc : -1076 < val th → val th < 1025 → acF = false → InN64 acW.toNat ((2 : ℝ) ^ X))
    (hf : pcBodyInFails nf E acF th tl = false) :
    InN64 (pcBodyInW nf E acW th tl).toNat ((2 : ℝ) ^ X) := by
  obtain ⟨⟨fa, va⟩, ⟨fb, vb⟩, ⟨fc, vc⟩, ⟨fd, vd⟩⟩ := pcConst_spec
  obtain ⟨n1, n2⟩ := pc_X_near' hcr
  unfold pcBodyInW
  unfold pcBodyInFails at hf
  by_cases c1 : val th < 1025
  · rw [ite_eq_left ((lt_dec fth fa).2 (by rw [va]; exact c1))] at hf ⊢
    by_cases c2 : -1076 < val th
    · rw [ite_eq_left ((lt_dec fb fth).2 (by rw [vb]; exact c2))] at hf ⊢
      by_cases c3 : -1021 < val th
      · rw [ite_eq_left ((lt_dec fc fth).2 (by rw [vc]; exact c3))] at hf ⊢
        by_cases c4 : val th < 1023
        · rw [ite_eq_left ((lt_dec fth fd).2 (by rw [vd]; exact c4))] at hf ⊢
          have hth : |val th| ≤ 1023 := abs_le.2 ⟨by linarith only [c3], c4.le⟩
          obtain ⟨ftl, htl, het⟩ := ht hth
          have hX : |X| ≤ 1024 := by
            have h1 : 1 / 2 ^ 40 * |val th| ≤ 1 / 2 ^ 40 * 1023 :=
              mul_le_mul_of_nonneg_left hth (by norm_num)
            have := abs_sub_abs_le_abs_sub X (val th)
            linarith only [this, hcr, h1, hth]
          have hthX : |X - val th| ≤ 1 / 2 ^ 39 := by
            have h1 : 1185 / 2 ^ 74 * |X| ≤ 1185 / 2 ^ 74 * 1024 :=
                mul_le_mul_of_nonneg_left hX (by norm_num)
            have h2 : |X - val th| ≤ |val tl| + |val th + val tl - X| := by
              have := abs_add_le (val tl) (-(val th + val tl - X))
              rw [abs_neg] at this
              have e : val tl + -(val th + val tl - X) = X - val th := by ring
              rwa [e] at this
            linarith only [h1, h2, htl, het]
          unfold pcFastInW
          simp only at hf ⊢
          by_cases hT : (pdEK nf E th).1 * pcWid nf th <
              absF ((pdEK nf E th).1 - ((pdEK nf E th).1 + pdFl nf E th tl) + pdFl nf E th tl)
          · rw [ite_eq_left (decide_eq_true hT)]
            exact pcFastIn_genB hE fth ftl c3.le c4.le hthX htl het hT
          · rw [ite_eq_right (by simpa using hT)] at hf ⊢
            exact hacc c2 c1 hf
        · rw [ite_eq_right (fun h => c4 (by have := (lt_dec fth fd).1 h; rwa [vd] at this))] at hf ⊢
          exact hacc c2 c1 hf
      · rw [ite_eq_right (fun h => c3 (by have := (lt_dec fc fth).1 h; rwa [vc] at this))] at hf ⊢
        exact hacc c2 c1 hf
    · rw [ite_eq_right (fun h => c2 (by have := (lt_dec fb fth).1 h; rwa [vb] at this))]
      have hth := not_lt.1 c2
      rw [abs_of_neg (by linarith only [hth])] at n2
      have hX : X ≤ ((-1075 : ℤ) : ℝ) := by push_cast; linarith only [n2, hth]
      have h1 := Mathri.Real.two_rpow_le hX
      rw [Mathri.Real.two_rpow_int] at h1
      have h2 : (2 : ℝ) ^ (-1075 : ℤ) < 2 ^ (-1074 : ℤ) :=
          zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
      exact inN_zero (Mathri.Real.two_rpow_pos X) (h1.trans_lt h2)
  · rw [ite_eq_right (fun h => c1 (by have := (lt_dec fth fa).1 h; rwa [va] at this))]
    have hth := not_lt.1 c1
    rw [abs_of_pos (by linarith only [hth])] at n1
    have hX : ((1024 : ℤ) : ℝ) ≤ X := by push_cast; linarith only [n1, hth]
    have h1 := Mathri.Real.two_rpow_le hX
    rw [Mathri.Real.two_rpow_int] at h1
    exact inN_top (lt_of_lt_of_le (by norm_num) h1)

end Mathri.Pow
