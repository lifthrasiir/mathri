/-
What `rootn_cr`'s core needs of its words and of the fast path's exponent: the crude bound
`|log2 a/n - th| ≤ 2^-40·|th| + 2^-90` (`rt_crude`), and that `RN(|n|)` with `q0 = 2/m` are
`RtWords` (`rt_words1`).
-/
module

public import Mathri.Rootn.F64.CR.Fn
public import Mathri.Rootn.F64.CR.Acc
import Mathri.Rootn.F64.Core
import Mathri.F64.Ovf
import Mathri.F64.Sign
import Mathri.F64.Bits
import Mathri.F64.Cvt

@[expose] public section

namespace Mathri.Rootn

variable {nf : Bool}

open Mathri.Pow Mathri.IR Mathri.IR.Lin Mathri.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2 (L64Words L64Inst)

/-! ## The exponent's crude bound -/

/-- `nh ≠ 0` of the split exponent has `|nh| ≥ 1/2`. -/
theorem rt_nh_half {nh nl : ℝ} {N : ℤ} (hs : nh + nl = N) (hN : N ≠ 0)
    (hrel : |nl| ≤ 1 / 2 ^ 43 * |nh|) : 1 / 2 ≤ |nh| := by
  have h1 : (1 : ℝ) ≤ |(N : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hN
  have h2 := abs_add_le nh nl
  rw [hs] at h2
  linarith only [h1, h2, hrel, abs_nonneg nh]

/-- `|X - th| ≤ 2^-40·|th| + 2^-90` in reals: `X = Λ/N`, `th` the rounded `hn/nh`. -/
private theorem rt_crude_real {Λ hn ln nh nl th η' : ℝ} (hη : 0 ≤ η') (hηs : η' ≤ 1 / 2 ^ 200)
    (hK : |hn + ln - Λ| ≤ 37 / 2 ^ 69 * |Λ|)
    (hln : |ln| ≤ 1 / 9007199254740992 * |hn + ln| + η')
    (hnh1 : 1 / 2 ≤ |nh|) (hrel : |nl| ≤ 1 / 2 ^ 43 * |nh|) (hN : nh + nl ≠ 0)
    (hth : |th - hn / nh| ≤ 1 / 9007199254740992 * |hn / nh| + 1 / 2 ^ 200) :
    |Λ / (nh + nl) - th| ≤ 1 / 2 ^ 40 * |th| + 1 / 2 ^ 90 := by
  have hnh0 : 0 < |nh| := lt_of_lt_of_le (by norm_num) hnh1
  have hnhne : nh ≠ 0 := abs_pos.1 hnh0
  -- `Λ` against `hn`
  have hS : |hn + ln| ≤ 2 * |Λ| := by
    have h1 := abs_sub_abs_le_abs_sub (hn + ln) Λ
    have h2 : (37 : ℝ) / 2 ^ 69 * |Λ| ≤ 1 * |Λ| :=
      mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
    linarith only [h1, h2, hK]
  have hd : |Λ - hn| ≤ 1 / 2 ^ 51 * |Λ| + η' := by
    have e : Λ - hn = ln - (hn + ln - Λ) := by ring
    have h1 := abs_sub ln (hn + ln - Λ)
    rw [← e] at h1
    have h2 : (0 : ℝ) ≤ |Λ| := abs_nonneg _
    linarith only [h1, hln, hK, hS, h2]
  have hL : |Λ| ≤ 2 * |hn| + 2 * η' := by
    have h1 := abs_sub_abs_le_abs_sub Λ hn
    have h2 : (1 : ℝ) / 2 ^ 51 * |Λ| ≤ 1 / 2 * |Λ| :=
      mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
    linarith only [h1, h2, hd]
  have hd' : |Λ - hn| ≤ 1 / 2 ^ 50 * |hn| + 2 * η' := by
    have h1 := mul_le_mul_of_nonneg_left hL (show (0 : ℝ) ≤ 1 / 2 ^ 51 by norm_num)
    have h2 : (1 : ℝ) / 2 ^ 51 * (2 * η') ≤ η' := by
      have := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ^ 51 * 2 ≤ 1 by norm_num) hη
      linarith only [this]
    linarith only [hd, h1, h2]
  -- the quotient
  have hNl : |nh| / 2 ≤ |nh + nl| := by
    have h1 := abs_sub_abs_le_abs_add nh nl
    have h2 : (1 : ℝ) / 2 ^ 43 * |nh| ≤ 1 / 2 * |nh| :=
      mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
    linarith only [h1, h2, hrel]
  have hNpos : 0 < |nh + nl| := abs_pos.2 hN
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = hn / nh := ⟨_, rfl⟩
  have htn : |hn| = |t| * |nh| := by rw [ht, abs_div, div_mul_cancel₀ _ hnh0.ne']
  have hX : |Λ / (nh + nl) - t| ≤ 1 / 2 ^ 41 * |t| + 8 * η' := by
    have e : Λ / (nh + nl) - t = (Λ - hn - t * nl) / (nh + nl) := by
      have : t * nh = hn := by rw [ht, div_mul_cancel₀ _ hnhne]
      rw [← this]; field_simp; ring
    rw [e, abs_div, div_le_iff₀ hNpos]
    have h1 := abs_sub (Λ - hn) (t * nl)
    rw [abs_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left hrel (abs_nonneg t)
    have h3 : 1 / 2 ^ 41 * |t| * (|nh| / 2) + 8 * η' * (|nh| / 2) ≤
        (1 / 2 ^ 41 * |t| + 8 * η') * |nh + nl| := by
      have h0 : 0 ≤ 1 / 2 ^ 41 * |t| + 8 * η' := by positivity
      have := mul_le_mul_of_nonneg_left hNl h0
      linarith only [this]
    have h4 : 2 * η' ≤ 8 * η' * (|nh| / 2) := by
      have := mul_le_mul_of_nonneg_left hnh1 (show 0 ≤ 4 * η' by positivity)
      linarith only [this]
    have h5 : 1 / 2 ^ 50 * (|t| * |nh|) + |t| * (1 / 2 ^ 43 * |nh|) ≤
        1 / 2 ^ 41 * |t| * (|nh| / 2) := by
      have h6 : 0 ≤ |t| * |nh| := by positivity
      have h7 := mul_le_mul_of_nonneg_right
        (show (1 : ℝ) / 2 ^ 50 + 1 / 2 ^ 43 ≤ 1 / 2 ^ 41 * (1 / 2) by norm_num) h6
      linarith only [h7]
    rw [htn] at hd'
    linarith only [h1, h2, h3, h4, h5, hd']
  -- against `th`
  rw [← ht] at hth
  have htt : |t| ≤ 5 / 4 * |th| + 1 / 2 ^ 198 := by
    have h1 := abs_sub_abs_le_abs_sub t th
    rw [abs_sub_comm] at h1
    have h2 : (1 : ℝ) / 9007199254740992 * |t| ≤ 1 / 5 * |t| :=
      mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
    have h3 : 5 / 4 * ((1 : ℝ) / 2 ^ 200) ≤ 1 / 2 ^ 198 := by norm_num
    linarith only [h1, h2, h3, hth]
  have h1 : |Λ / (nh + nl) - th| ≤ |Λ / (nh + nl) - t| + |th - t| := by
    rw [abs_sub_comm th]; exact abs_sub_le _ _ _
  have h2 : (1 : ℝ) / 2 ^ 41 * |t| + 1 / 9007199254740992 * |t| ≤
      1 / 2 ^ 41 * (1 + 1 / 2) * |t| := by
    have := mul_le_mul_of_nonneg_right
      (show (1 : ℝ) / 2 ^ 41 + 1 / 9007199254740992 ≤ 1 / 2 ^ 41 * (1 + 1 / 2) by norm_num)
      (abs_nonneg t)
    linarith only [this]
  have h3 := mul_le_mul_of_nonneg_left htt
    (show (0 : ℝ) ≤ 1 / 2 ^ 41 * (1 + 1 / 2) by norm_num)
  have h4 : (1 : ℝ) / 2 ^ 41 * (1 + 1 / 2) * (5 / 4 * |th|) ≤ 1 / 2 ^ 40 * |th| := by
    have := mul_le_mul_of_nonneg_right
      (show (1 : ℝ) / 2 ^ 41 * (1 + 1 / 2) * (5 / 4) ≤ 1 / 2 ^ 40 by norm_num) (abs_nonneg th)
    linarith only [this]
  have h5 : 1 / 2 ^ 41 * (1 + 1 / 2) * (1 / 2 ^ 198) + 8 * (1 / 2 ^ 200) + 1 / 2 ^ 200 ≤
      (1 : ℝ) / 2 ^ 90 := by norm_num
  linarith only [h1, h2, h3, h4, h5, hX, hth, hηs]

/-- **The fast path's crude bound**: `th` within `2^-40·|th| + 2^-90` of `log2 a/n`. -/
theorem rt_crude {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {ax : BitVec 64}
    (hx : Fin64 (ofW64 ax)) (hpos : 0 < val (ofW64 ax)) {nh : Binary64} {nl : ℝ} (fh : Fin64 nh)
    (fth : Fin64 (rtTh nf L ax nh)) (hnh1 : 1 / 2 ≤ |val nh|)
    (hrel : |nl| ≤ 1 / 2 ^ 43 * |val nh|) (hN : val nh + nl ≠ 0) :
    |Real.logb 2 (val (ofW64 ax)) / (val nh + nl) - val (rtTh nf L ax nh)| ≤
      1 / 2 ^ 40 * |val (rtTh nf L ax nh)| + 1 / 2 ^ 90 := by
  obtain ⟨-, -, hK, hln, -⟩ := pd_hn (nf := nf) hI hx hpos
  have hη0 : (0 : ℝ) ≤ η := le_of_lt (by positivity)
  refine rt_crude_real (η' := η) hη0 η_le hK hln hnh1 hrel hN ?_
  have hv : val (rtTh nf L ax nh) = Model.roundAt fmt (val (pdHn nf L ax) / val nh) :=
    div_val fh fth
  rw [hv]
  refine (roundAt_err _).trans ?_
  rw [u_eq]
  exact add_le_add le_rfl η_le

/-! ## The words of the accurate path -/

/-- `RN(|n|)` has the magnitude `RN(N)`, `N = |n|` (`2^63` for `INT64_MIN`). -/
private theorem val_rtDN (n : BitVec 64) :
    Fin64 (rtDN n) ∧ |val (rtDN n)| = Model.roundAt fmt (rtN n.toNat : ℝ) := by
  have hlt := n.isLt
  have h7 : (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 := rfl
  obtain ⟨m, hm⟩ : ∃ m : BitVec 64,
      m = if decide ((0x7fffffffffffffff#64).toNat < n.toNat) = true then 0#64 - n else n :=
    ⟨_, rfl⟩
  have key : |(m.toInt : ℝ)| = (rtN n.toNat : ℝ) ∧ (0 ≤ m.toInt ∨ m.toInt = -2 ^ 63) := by
    unfold rtN
    by_cases h : (0x7fffffffffffffff#64).toNat < n.toNat
    · rw [ite_eq_left (decide_eq_true h)] at hm
      rw [ite_eq_left (by omega : 2 ^ 63 ≤ n.toNat), hm]
      have hy : (0#64 - n).toNat = 2 ^ 64 - n.toNat := by
        rw [BitVec.toNat_sub, show (0#64).toNat = 0 from rfl, Nat.add_zero,
          Nat.mod_eq_of_lt (by omega)]
      by_cases hm : n.toNat = 2 ^ 63
      · have ht : (0#64 - n).toInt = -2 ^ 63 := by
          rw [BitVec.toInt_eq_toNat_cond, hy]; split_ifs <;> omega
        rw [ht, hm]
        refine ⟨by norm_num, Or.inr (by norm_num)⟩
      · have ht : (0#64 - n).toInt = ((2 ^ 64 - n.toNat : ℕ) : ℤ) := by
          rw [BitVec.toInt_eq_toNat_cond, hy]; split_ifs <;> omega
        rw [ht]
        refine ⟨?_, Or.inl (Int.natCast_nonneg _)⟩
        rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    · rw [ite_eq_right (fun e => h (of_decide_eq_true e))] at hm
      rw [ite_eq_right (by omega : ¬ 2 ^ 63 ≤ n.toNat), hm]
      have ht : n.toInt = (n.toNat : ℤ) := by
        rw [BitVec.toInt_eq_toNat_cond]; split_ifs <;> omega
      rw [ht]
      refine ⟨?_, Or.inl (Int.natCast_nonneg _)⟩
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
  obtain ⟨fh, vh⟩ := cvt64_spec m
  have e : rtDN n = cvt64F m := by rw [hm]; rfl
  refine ⟨e ▸ fh, ?_⟩
  rw [e, vh]
  obtain ⟨h1, h2⟩ := key
  rcases h2 with h2 | h2
  · have h0 : (0 : ℝ) ≤ (m.toInt : ℝ) := by exact_mod_cast h2
    rw [abs_of_nonneg h0] at h1
    rw [h1, abs_of_nonneg (roundAt_nonneg (Nat.cast_nonneg _))]
  · have e : (m.toInt : ℝ) = -(2 ^ 63) := by rw [h2]; norm_num
    rw [e, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 63)] at h1
    rw [e, Model.roundAt_neg_nearest, abs_neg, h1,
      abs_of_nonneg (roundAt_nonneg (by rw [← h1]; positivity))]

set_option maxRecDepth 20000 in
set_option exponentiation.threshold 2000 in
/-- **The words of `rootn_accurate`** for any `N = |n| ≥ 1`. -/
theorem rt_words1 {n : BitVec 64} (hn : 1 ≤ |n.toInt|) :
    RtWords (rtN n.toNat) (word64 (rtDN n)).toNat (word64 (rtQ0 n)).toNat := by
  unfold RtWords
  obtain ⟨fd, hv⟩ := val_rtDN n
  have hlt := n.isLt
  have hN1 : 1 ≤ rtN n.toNat := by
    unfold rtN
    rw [BitVec.toInt_eq_toNat_cond] at hn
    split_ifs at hn ⊢
    all_goals first
      | omega
      | (rw [abs_of_nonneg (by omega)] at hn; omega)
  have hN63 : rtN n.toNat ≤ 2 ^ 63 := by unfold rtN; split_ifs <;> omega
  generalize hN : rtN n.toNat = N at hv hN1 hN63 ⊢
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hgr : ∀ k : ℕ, k ≤ 63 → OnGrid ((2 : ℝ) ^ (k : ℤ)) := fun k hk => by
    have := onGrid_of_int 1 (k : ℤ) (by norm_num) (by omega)
    rwa [Int.cast_one, one_mul] at this
  have hmono : ∀ k : ℕ, k ≤ 63 → (2 : ℝ) ^ (k : ℤ) ≤ N →
      (2 : ℝ) ^ (k : ℤ) ≤ Model.roundAt fmt (N : ℝ) := fun k hk h => by
    have := Model.roundAt_mono fmt h
    rwa [roundAt_of_onGrid (hgr k hk)] at this
  have hRle : Model.roundAt fmt (N : ℝ) ≤ 2 ^ (63 : ℤ) := by
    have h1 : (N : ℝ) ≤ 2 ^ (63 : ℤ) := by
      rw [show (2 : ℝ) ^ (63 : ℤ) = ((2 ^ 63 : ℕ) : ℝ) by norm_num]; exact_mod_cast hN63
    have := Model.roundAt_mono fmt h1
    have g := hgr 63 le_rfl
    rw [Nat.cast_ofNat] at g
    rwa [roundAt_of_onGrid g] at this
  have hR1 : (1 : ℝ) ≤ Model.roundAt fmt (N : ℝ) := by
    have := hmono 0 (by norm_num) (by simpa using hNr)
    simpa using this
  have herr : |Model.roundAt fmt (N : ℝ) - N| ≤ 3 / 4 * ((N : ℝ) / 2 ^ 52) := by
    have h := roundAt_err (N : ℝ)
    rw [u_eq, abs_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N)] at h
    have h2 := η_le
    have h3 : (1 : ℝ) / 2 ^ 200 ≤ N / 2 ^ 60 := by
      refine le_trans ?_ (div_le_div_of_nonneg_right hNr (by positivity))
      exact one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h4 : (1 : ℝ) / 9007199254740992 * N + N / 2 ^ 60 ≤ 3 / 4 * (N / 2 ^ 52) := by
      have h5 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      linarith only [h5]
    linarith only [h, h2, h3, h4]
  -- the word of `RN(N)`
  have hB := toNatBits_lt64 (rtDN n)
  have hw : (word64 (rtDN n)).toNat = ExecFloat.Binary.toNatBits (rtDN n) := by
    show (BitVec.ofNat 64 _).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hB]
  have hE0 : ExecFloat.Binary.toNatBits (rtDN n) / 2 ^ 52 % 2048 ≠ 0 := by
    intro h
    have h1 := abs_val_lt_of_word (x := rtDN n) (by
      rw [val_of_word_sub _ h] at hv
      by_contra hc
      have : (2 : ℕ) ^ 52 ≤ ExecFloat.Binary.toNatBits (rtDN n) % 2 ^ 63 := not_lt.1 hc
      omega)
    have h2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 := by
      have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-1022 : ℤ) ≤ -1)
      simpa using this
    rw [hv] at h1
    have h4 : (1 : ℝ) / 2 < 1 := by norm_num
    exact absurd ((h1.trans_le h2).trans h4) (not_lt.2 hR1)
  have hval := val_of_word (rtDN n) fd hE0
  generalize hEd : ExecFloat.Binary.toNatBits (rtDN n) / 2 ^ 52 % 2048 = E at hE0 hval
  generalize hFd : ExecFloat.Binary.toNatBits (rtDN n) % 2 ^ 52 = F at hval
  have hF : F < 2 ^ 52 := by omega
  have hEw : rtEw (word64 (rtDN n)).toNat = E := by unfold rtEw; rw [hw]; exact hEd
  obtain ⟨R, hRd⟩ : ∃ R : ℝ, R = Model.roundAt fmt (N : ℝ) := ⟨_, rfl⟩
  rw [← hRd] at hv hmono hRle hR1 herr
  have hRv : R = ((2 ^ 52 + F : ℕ) : ℝ) * 2 ^ ((E : ℤ) - 1075) := by
    rw [← hv, hval, abs_mul, abs_mul]
    have h1 : |(if ExecFloat.Binary.toNatBits (rtDN n) / 2 ^ 63 = 1 then (-1 : ℝ) else 1)| = 1 := by
      split_ifs <;> norm_num
    rw [h1, one_mul, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)]
  have hm1 : (2 : ℝ) ^ (52 : ℤ) ≤ ((2 ^ 52 + F : ℕ) : ℝ) := by
    rw [show (2 : ℝ) ^ (52 : ℤ) = ((2 ^ 52 : ℕ) : ℝ) by norm_num]
    exact_mod_cast Nat.le_add_right _ _
  have hm2 : ((2 ^ 52 + F : ℕ) : ℝ) < 2 ^ (53 : ℤ) := by
    rw [show (2 : ℝ) ^ (53 : ℤ) = ((2 ^ 53 : ℕ) : ℝ) by norm_num]
    exact_mod_cast (by omega : 2 ^ 52 + F < 2 ^ 53)
  have hlo : (2 : ℝ) ^ ((E : ℤ) - 1023) ≤ R := by
    rw [hRv, show (E : ℤ) - 1023 = 52 + ((E : ℤ) - 1075) by ring,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact mul_le_mul_of_nonneg_right hm1 (zpow_nonneg (by norm_num) _)
  have hhi : R < (2 : ℝ) ^ ((E : ℤ) - 1022) := by
    rw [hRv, show (E : ℤ) - 1022 = 53 + ((E : ℤ) - 1075) by ring,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact mul_lt_mul_of_pos_right hm2 (zpow_pos (by norm_num) _)
  have hE1 : 1023 ≤ E := by
    have h1 : (2 : ℝ) ^ (0 : ℤ) < 2 ^ ((E : ℤ) - 1022) := by
      rw [zpow_zero]; exact lt_of_le_of_lt hR1 hhi
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h1
    omega
  have hE2 : E ≤ 1086 := by
    have := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (hlo.trans hRle)
    omega
  have hsh : rtSh (word64 (rtDN n)).toNat = 1086 - E := by unfold rtSh; rw [hEw]; omega
  obtain ⟨e, he⟩ : ∃ e : ℕ, E = 1023 + e := ⟨E - 1023, by omega⟩
  have hsh' : 1086 - E = 63 - e := by omega
  have he63 : e ≤ 63 := by omega
  have hNhi : N < 2 ^ (e + 1) := by
    by_contra hc
    have h1 : e + 1 ≤ 63 := by
      by_contra h2
      have h4 : (2 : ℕ) ^ 64 ≤ 2 ^ (e + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have h2 := hmono (e + 1) h1 (by
      rw [zpow_natCast]; exact_mod_cast not_lt.1 hc)
    rw [show (E : ℤ) - 1022 = ((e + 1 : ℕ) : ℤ) by rw [he]; push_cast; ring] at hhi
    exact absurd hhi (not_lt.2 h2)
  have hDhi : N * 2 ^ (63 - e) < 2 ^ 64 := by
    calc N * 2 ^ (63 - e) < 2 ^ (e + 1) * 2 ^ (63 - e) :=
          Nat.mul_lt_mul_of_pos_right hNhi (Nat.two_pow_pos _)
      _ = 2 ^ 64 := by rw [← pow_add, show e + 1 + (63 - e) = 64 by omega]
  have hR2 : (2 : ℝ) ^ e ≤ R := by
    have := hlo
    rwa [show (E : ℤ) - 1023 = (e : ℤ) by rw [he]; push_cast; ring, zpow_natCast] at this
  have hsmall : (N : ℝ) / 2 ^ 52 ≤ N / 4 :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by norm_num) (by norm_num)
  have hNlo : (2 : ℝ) ^ e ≤ 2 * N := by
    have h1 := (abs_le.1 herr).2
    linarith only [h1, hsmall, hR2, hNr]
  have hDlo : 2 ^ 62 ≤ N * 2 ^ (63 - e) := by
    have h1 : 2 ^ e ≤ 2 * N := by exact_mod_cast hNlo
    have h2 : 2 ^ 63 ≤ 2 * (N * 2 ^ (63 - e)) := by
      calc 2 ^ 63 = 2 ^ e * 2 ^ (63 - e) := by rw [← pow_add, show e + (63 - e) = 63 by omega]
        _ ≤ 2 * N * 2 ^ (63 - e) := Nat.mul_le_mul_right _ h1
        _ = 2 * (N * 2 ^ (63 - e)) := Nat.mul_assoc _ _ _
    omega
  refine ⟨hN1, hN63, by rw [hEw]; exact hE1,
    by rw [hEw]; exact hE2, by rw [hsh, hsh']; exact hDlo, by rw [hsh, hsh']; exact hDhi, ?_⟩
  rw [hsh, hsh']
  -- `q0 = RN(2/m)`
  have hmw : (word64 (rtDN n) &&& 0xfffffffffffff#64 ||| 0x3ff0000000000000#64).toNat =
      1023 * 2 ^ 52 + F := by
    rw [BitVec.toNat_or, BitVec.toNat_and, hw,
      show (0xfffffffffffff#64).toNat = 2 ^ 52 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, hFd,
      show (0x3ff0000000000000#64).toNat = 2 ^ 52 * 1023 from rfl, Nat.or_comm,
      ← Nat.two_pow_add_eq_or_of_lt hF, Nat.mul_comm]
  obtain ⟨fm, vm⟩ := val_ofNatBits_normal false 1023 F (by norm_num) (by norm_num) hF
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, one_mul] at fm vm
  obtain ⟨f2, v2⟩ := val_ofNatBits_normal false 1024 0 (by norm_num) (by norm_num) (by norm_num)
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, one_mul] at f2 v2
  have h2v : val (d64 0x4000000000000000) = 2 := by
    rw [show d64 0x4000000000000000 = ExecFloat.Binary.ofNatBits (1024 * 2 ^ 52 + 0) from
      congrArg d64 (by norm_num), v2]
    norm_num
  have h2f : Fin64 (d64 0x4000000000000000) := by
    rw [show d64 0x4000000000000000 = ExecFloat.Binary.ofNatBits (1024 * 2 ^ 52 + 0) from
      congrArg d64 (by norm_num)]
    exact f2
  obtain ⟨m, hmd⟩ : ∃ m : ℝ, m = ((2 ^ 52 + F : ℕ) : ℝ) * 2 ^ (-52 : ℤ) := ⟨_, rfl⟩
  obtain ⟨hmv, hmf⟩ :
      val (ofW64 (word64 (rtDN n) &&& 0xfffffffffffff#64 ||| 0x3ff0000000000000#64)) = m ∧
      Fin64 (ofW64 (word64 (rtDN n) &&& 0xfffffffffffff#64 ||| 0x3ff0000000000000#64)) := by
    unfold ofW64
    rw [hmw]
    exact ⟨by rw [vm, hmd]; norm_num, fm⟩
  have hm1' : 1 ≤ m := by
    have h := mul_le_mul_of_nonneg_right hm1 (show (0 : ℝ) ≤ 2 ^ (-52 : ℤ) by positivity)
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)] at h
    simpa [hmd] using h
  have hm2' : m ≤ 2 := by
    have h := mul_le_mul_of_nonneg_right hm2.le (show (0 : ℝ) ≤ 2 ^ (-52 : ℤ) by positivity)
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)] at h
    rw [hmd]
    exact h.trans (le_of_eq (by norm_num))
  have hm0 : 0 < m := lt_of_lt_of_le one_pos hm1'
  have hq1 : 1 ≤ 2 / m := by rw [le_div_iff₀ hm0, one_mul]; exact hm2'
  have hq2 : 2 / m ≤ 2 := by rw [div_le_iff₀ hm0]; linarith only [hm1']
  have hqf : Fin64 (rtQ0 n) := by
    unfold rtQ0
    refine div_fin h2f hmf (by rw [hmv]; exact hm0.ne') ?_
    rw [h2v, hmv, abs_of_nonneg (by positivity)]
    exact hq2.trans (le_trans (by norm_num : (2 : ℝ) ≤ 2 ^ (1 : ℤ))
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have hqv : val (rtQ0 n) = Model.roundAt fmt (2 / m) := by
    have := div_val hmf (show Fin64 (rtQ0 n) from hqf)
    rwa [h2v, hmv] at this
  have hq1' : 1 ≤ val (rtQ0 n) := by
    have := Model.roundAt_mono fmt hq1
    have h1 := hgr 0 (by norm_num)
    rw [Nat.cast_zero, zpow_zero] at h1
    rw [hqv]
    rwa [roundAt_of_onGrid h1] at this
  have hq2' : val (rtQ0 n) ≤ 2 := by
    have := Model.roundAt_mono fmt hq2
    have h1 := hgr 1 (by norm_num)
    rw [Nat.cast_one, zpow_one] at h1
    rw [hqv]
    rwa [roundAt_of_onGrid h1] at this
  have hqerr : |val (rtQ0 n) - 2 / m| ≤ 3 / 4 * ((2 / m) / 2 ^ 52) := by
    have h := roundAt_err (2 / m)
    rw [← hqv, u_eq, abs_of_nonneg (show (0 : ℝ) ≤ 2 / m by positivity)] at h
    have h2 := η_le
    have h3 : (1 : ℝ) / 2 ^ 200 ≤ (2 / m) / 2 ^ 60 := by
      refine le_trans ?_ (div_le_div_of_nonneg_right hq1 (by positivity))
      exact one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h5 : (0 : ℝ) ≤ 2 / m := by positivity
    linarith only [h, h2, h3, h5]
  -- the word of `q0`
  have hQB := toNatBits_lt64 (rtQ0 n)
  have hQw : (word64 (rtQ0 n)).toNat = ExecFloat.Binary.toNatBits (rtQ0 n) := by
    show (BitVec.ofNat 64 _).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hQB]
  have hQ63 : ExecFloat.Binary.toNatBits (rtQ0 n) < 2 ^ 63 := by
    by_contra h
    have := ((val_word_sign (rtQ0 n) hqf).2.1) (by omega)
    linarith only [this, hq1']
  have hQE0 : ExecFloat.Binary.toNatBits (rtQ0 n) / 2 ^ 52 % 2048 ≠ 0 := by
    intro h
    have h1 := abs_val_lt_of_word (x := rtQ0 n) (by omega)
    have h2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 := by
      have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-1022 : ℤ) ≤ -1)
      simpa using this
    have h3 := le_abs_self (val (rtQ0 n))
    have h4 : (1 : ℝ) / 2 < 1 := by norm_num
    exact absurd (h3.trans_lt ((h1.trans_le h2).trans h4)) (not_lt.2 hq1')
  have hQv := val_of_word (rtQ0 n) hqf hQE0
  have hQs : ¬ ExecFloat.Binary.toNatBits (rtQ0 n) / 2 ^ 63 = 1 := by omega
  rw [ite_eq_right hQs, one_mul,
    show ExecFloat.Binary.toNatBits (rtQ0 n) / 2 ^ 52 % 2048 =
      ExecFloat.Binary.toNatBits (rtQ0 n) / 2 ^ 52 by omega] at hQv
  unfold RcpQ0
  rw [hQw]
  have hFq := Nat.mod_lt (ExecFloat.Binary.toNatBits (rtQ0 n)) (Nat.two_pow_pos 52)
  generalize ExecFloat.Binary.toNatBits (rtQ0 n) / 2 ^ 52 = Eq' at hQv ⊢
  generalize ExecFloat.Binary.toNatBits (rtQ0 n) % 2 ^ 52 = Fq at hQv hFq ⊢
  have hQm1 : (2 : ℝ) ^ (52 : ℤ) ≤ ((2 ^ 52 + Fq : ℕ) : ℝ) := by
    rw [show (2 : ℝ) ^ (52 : ℤ) = ((2 ^ 52 : ℕ) : ℝ) by norm_num]
    exact_mod_cast Nat.le_add_right _ _
  have hQm2 : ((2 ^ 52 + Fq : ℕ) : ℝ) < 2 ^ (53 : ℤ) := by
    rw [show (2 : ℝ) ^ (53 : ℤ) = ((2 ^ 53 : ℕ) : ℝ) by norm_num]
    exact_mod_cast (by omega : 2 ^ 52 + Fq < 2 ^ 53)
  have hQlo : 1023 ≤ Eq' := by
    have h1 : (2 : ℝ) ^ (0 : ℤ) < 2 ^ (53 + ((Eq' : ℤ) - 1075)) := by
      rw [zpow_zero, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      refine lt_of_le_of_lt hq1' ?_
      rw [hQv]
      exact mul_lt_mul_of_pos_right hQm2 (zpow_pos (by norm_num) _)
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h1
    omega
  have hQhi : Eq' ≤ 1025 := by
    have h1 : (2 : ℝ) ^ (52 + ((Eq' : ℤ) - 1075)) ≤ 2 ^ (1 : ℤ) := by
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      refine le_trans ?_ hq2'
      rw [hQv]
      exact mul_le_mul_of_nonneg_right hQm1 (zpow_nonneg (by norm_num) _)
    have := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h1
    omega
  refine ⟨hQlo, hQhi, ?_⟩
  have eq : ((2 ^ 52 + Fq : ℕ) : ℝ) * 2 ^ (Eq' : ℤ) / 2 ^ (1075 : ℤ) = val (rtQ0 n) := by
    rw [hQv, mul_div_assoc, ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [eq]
  -- the product
  have hRm : R = m * 2 ^ e := by
    rw [hRv, hmd, mul_assoc, ← zpow_natCast (2 : ℝ) e, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 2; omega
  obtain ⟨P, hPd⟩ : ∃ P : ℝ, P = 2 ^ e * 2 ^ (63 - e) := ⟨_, rfl⟩
  have hP0 : 0 < P := by rw [hPd]; positivity
  have h64 : (2 : ℝ) ^ 64 = 2 * P := by
    rw [hPd, ← pow_add, show e + (63 - e) = 63 by omega, ← pow_succ']
  obtain ⟨D, hDd⟩ : ∃ D : ℝ, D = ((N * 2 ^ (63 - e) : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hDd]
  have hDr : D = N * 2 ^ (63 - e) := by
    rw [hDd, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hDm : |D - m * P| ≤ 3 / 4 * (D / 2 ^ 52) := by
    have e1 : D - m * P = (N - R) * 2 ^ (63 - e) := by rw [hDr, hPd, hRm]; ring
    have e2 : 3 / 4 * (D / 2 ^ 52) = 3 / 4 * (N / 2 ^ 52) * 2 ^ (63 - e) := by rw [hDr]; ring
    rw [e1, e2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (63 - e)), abs_sub_comm]
    exact mul_le_mul_of_nonneg_right herr (by positivity)
  have hD0 : 0 ≤ D := by rw [hDr]; positivity
  have hmP : 0 < m * P := mul_pos hm0 hP0
  obtain ⟨δ, hδ, hDe⟩ : ∃ δ : ℝ, |δ| ≤ 1 / 2 ^ 52 ∧ D = m * P * (1 + δ) := by
    have h1 := (abs_le.1 hDm)
    have hsm : D / 2 ^ 52 ≤ D / 4 := div_le_div_of_nonneg_left hD0 (by norm_num) (by norm_num)
    have hDle : D ≤ 5 / 4 * (m * P) := by linarith only [h1.2, hsm, hmP]
    refine ⟨(D - m * P) / (m * P), ?_, by field_simp; ring⟩
    rw [abs_div, abs_of_pos hmP, div_le_iff₀ hmP]
    have h2 : D / 2 ^ 52 ≤ 5 / 4 * (m * P) / 2 ^ 52 :=
      div_le_div_of_nonneg_right hDle (by positivity)
    have h3 : 1 / 2 ^ 52 * (m * P) = m * P / 2 ^ 52 := by ring
    have h4 : 5 / 4 * (m * P) / 2 ^ 52 = 5 / 4 * (m * P / 2 ^ 52) := by ring
    have h5 : 0 ≤ m * P / 2 ^ 52 := by positivity
    rw [h3]
    linarith only [hDm, h2, h4, h5]
  obtain ⟨δ2, hδ2, hqe⟩ : ∃ δ2 : ℝ, |δ2| ≤ 3 / 4 / 2 ^ 52 ∧ val (rtQ0 n) = 2 / m * (1 + δ2) := by
    have h2m : 0 < 2 / m := by positivity
    refine ⟨(val (rtQ0 n) - 2 / m) / (2 / m), ?_, by field_simp; ring⟩
    rw [abs_div, abs_of_pos h2m, div_le_iff₀ h2m]
    exact hqerr.trans (le_of_eq (by ring))
  have hprod : val (rtQ0 n) * D / 2 ^ 64 - 1 = δ + δ2 + δ * δ2 := by
    rw [h64, hDe, hqe]; field_simp; ring
  rw [hprod]
  have h1 := abs_add_le (δ + δ2) (δ * δ2)
  have h2 := abs_add_le δ δ2
  have h3 : |δ * δ2| ≤ 1 / 2 ^ 52 * (3 / 4 / 2 ^ 52) := by
    rw [abs_mul]; exact mul_le_mul hδ hδ2 (abs_nonneg _) (by positivity)
  have h4 : (1 : ℝ) / 2 ^ 52 + 3 / 4 / 2 ^ 52 + 1 / 2 ^ 52 * (3 / 4 / 2 ^ 52) ≤ 1 / 2 ^ 51 := by
    norm_num
  linarith only [h1, h2, h3, h4, hδ, hδ2]

end Mathri.Rootn
