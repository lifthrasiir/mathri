/-
`pow_cr`'s steps from `th`, `tl` on (`Mathri.Pow.pcBodyW`) under weaker bounds on `th + tl`: within
`1185·2^-74·|X| + 2^-76` of the exponent `X`, `|tl| ≤ 4500·2^-53` (`pcBody_crB`), as `rootn`'s
quotient (`Mathri.Rootn.rt_t`: `37·2^-69·|X| + 2^-78`, `4500·2^-53`) and `compoundn`'s split
exponent (`Mathri.Compoundn.gt`: `1185·2^-74·|X| + 2^-80`, `4208·2^-53`) give; `pcBody_cr` asks
`37·2^-69 = 1184·2^-74`, `2^-80` and `4208·2^-53`. Ziv's width (`|th|·2^-63 + 2^-62`) leaves
room: the extra error is below `2^-74·|X| + 2^-76 ≤ 2^-63.9·|th| + 2^-75.9`.
-/
module

public import Mathri.Pow.F64.CR.Core
import all Mathri.Pow.F64.CR.Fast
import Mathri.Pow.F64.CR.Ziv
import Mathri.Pow.F64.CR.Edge
import Mathri.Pow.F64.P0.Spec

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 Mathri.Exp2 FloatLib.Floats

variable {nf : Bool}

set_option exponentiation.threshold 2000

set_option maxRecDepth 100000 in
/-- **The fast path is correctly rounded when its test passes**, for `-1021 ≤ th ≤ 1023`, on any
`th`, `tl` within `2^-39` and `1185·2^-74·|X| + 2^-76` of the exponent `X`. -/
private theorem pcFast_genB {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4) {th tl :
    Binary64}
    {X : ℝ} (fth : Fin64 th) (ftl : Fin64 tl) (hlo : -1021 ≤ val th) (hhi : val th ≤ 1023)
    (hthX : |X - val th| ≤ 1 / 2 ^ 39) (htl : |val tl| ≤ 4500 / 2 ^ 53)
    (het : |val th + val tl - X| ≤ 1185 / 2 ^ 74 * |X| + 1 / 2 ^ 76)
    (heq : val (pcLo nf E th tl) = val (pcHi nf E th tl)) :
    RN64 (ofW64 (pcW nf E th tl)) ((2 : ℝ) ^ X) := by
  have hth : |val th| ≤ 1023 := abs_le.2 ⟨by linarith only [hlo], hhi⟩
  obtain ⟨ie, hi1, hi2, hsc, fk, ffl, hK, hfl⟩ := pdKer_spec hE fth (by linarith only [hlo])
    (by linarith only [hhi]) ftl (htl.trans (by norm_num))
  obtain ⟨hX1, hX2⟩ := abs_le.1 hthX
  have hXa : |X| ≤ 1024 := abs_le.2 ⟨by linarith only [hX1, hlo], by linarith only [hX2, hhi]⟩
  -- the exponent's error `d`
  set d := 1185 / 2 ^ 74 * |X| + 1 / 2 ^ 76 with hdd
  have hd1 : d ≤ 1 / 2 ^ 40 := by
    have : 1185 / 2 ^ 74 * |X| ≤ 1185 / 2 ^ 74 * 1024 := mul_le_mul_of_nonneg_left hXa (by norm_num)
    linarith only [this, hdd]
  have hdX : |val th + val tl - X| ≤ d := by rw [hdd]; exact het
  obtain ⟨ht1, ht2⟩ := abs_le.1 htl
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
  -- `|fl'| ≤ T/2^11`, as `S ≤ T·(1 + 2^-51)`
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
  -- the width
  obtain ⟨fW, hW1, hW2⟩ := pcWid_spec (nf := nf) fth (hth.trans (by norm_num))
  have hE1 : 1 / 2 ^ 62 - 1 / 2 ^ 110 ≤ val (pcWid nf th) := by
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
  obtain ⟨flb, vlb⟩ := pc_ziv fk ffl fW hE1 hW2 hA hδ hl (by linarith only [hT1])
    (by linarith only [hT2]) heq
  obtain ⟨fr, vr⟩ := cr_scale (by linarith only [hX2, hhi]) (by linarith only [hX1, hlo]) hie1 hie2
    flb vlb
  have hw : ofW64 (pcW nf E th tl) = ExecFloat.Binary.ofNatBits
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (pcLo nf E th tl)) + BitVec.ofInt 64 (ie * 2 ^
          52)).toNat := by
    unfold pcW; rw [hsc]
  rw [hw]
  have h2X := two_rpow_hi (X := X) (by linarith only [hX2, hhi])
  have hov : (2 : ℝ) ^ (1024 : ℤ) * (1 - 1 / 2 ^ 48) < ovf64 := by rw [ovf64_def]; norm_num
  have hpos2 : 0 < (2 : ℝ) ^ X := Mathri.Real.two_rpow_pos X
  refine ⟨fun _ => ⟨fr, vr⟩, fun h => absurd h (not_le.2 ?_)⟩
  rw [abs_of_pos hpos2]; linarith only [h2X, hov]

set_option maxRecDepth 100000 in
/-- **`pcBody_cr` under the weaker bounds.** -/
theorem pcBody_crB {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4) {th tl : Binary64}
    {X : ℝ} {acW : BitVec 64} {acF : Bool} (fth : Fin64 th)
    (hcr : |X - val th| ≤ 1 / 2 ^ 40 * |val th| + 1 / 2 ^ 90)
    (ht : |val th| ≤ 1023 → Fin64 tl ∧ |val tl| ≤ 4500 / 2 ^ 53 ∧
      |val th + val tl - X| ≤ 1185 / 2 ^ 74 * |X| + 1 / 2 ^ 76)
    (hacc : -1076 < val th → val th < 1025 → acF = false → RN64 (ofW64 acW) ((2 : ℝ) ^ X))
    (hf : pcBodyFails nf E acF th tl = false) :
    RN64 (ofW64 (pcBodyW nf E acW th tl)) ((2 : ℝ) ^ X) := by
  obtain ⟨⟨fa, va⟩, ⟨fb, vb⟩, ⟨fc, vc⟩, ⟨fd, vd⟩⟩ := pcConst_spec
  unfold pcBodyW
  unfold pcBodyFails at hf
  by_cases c1 : val th < 1025
  · have e1 := (lt_dec fth fa).2 (by rw [va]; exact c1)
    rw [ite_eq_left e1] at hf ⊢
    by_cases c2 : -1076 < val th
    · have e2 := (lt_dec fb fth).2 (by rw [vb]; exact c2)
      rw [ite_eq_left e2] at hf ⊢
      by_cases c3 : -1021 < val th
      · have e3 := (lt_dec fc fth).2 (by rw [vc]; exact c3)
        rw [ite_eq_left e3] at hf ⊢
        by_cases c4 : val th < 1023
        · have e4 := (lt_dec fth fd).2 (by rw [vd]; exact c4)
          rw [ite_eq_left e4] at hf ⊢
          by_cases c5 : decide (word64 (pcLo nf E th tl) = word64 (pcHi nf E th tl)) = true
          · rw [ite_eq_left c5]
            have hw := of_decide_eq_true c5
            have heq : pcLo nf E th tl = pcHi nf E th tl := by
              rw [← ofW64_word64 (pcLo nf E _ _), hw, ofW64_word64]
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
            exact pcFast_genB hE fth ftl c3.le c4.le hthX htl het (by rw [heq])
          · rw [ite_eq_right c5] at hf ⊢
            exact hacc c2 c1 hf
        · have e4 : ¬ decide (th < d64 w1023) = true :=
            fun h => c4 (by have := (lt_dec fth fd).1 h; rwa [vd] at this)
          rw [ite_eq_right e4] at hf ⊢
          exact hacc c2 c1 hf
      · have e3 : ¬ decide (d64 wM1021 < th) = true :=
          fun h => c3 (by have := (lt_dec fc fth).1 h; rwa [vc] at this)
        rw [ite_eq_right e3] at hf ⊢
        exact hacc c2 c1 hf
    · have e2 : ¬ decide (d64 wM1076 < th) = true :=
        fun h => c2 (by have := (lt_dec fb fth).1 h; rwa [vb] at this)
      rw [ite_eq_right e2]
      exact pc_zero hcr (by linarith only [not_lt.1 c2])
  · have e1 : ¬ decide (th < d64 w1025) = true :=
      fun h => c1 (by have := (lt_dec fth fa).1 h; rwa [va] at this)
    rw [ite_eq_right e1]
    exact pc_inf hcr (not_lt.1 c1)

end Mathri.Pow
