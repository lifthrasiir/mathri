/-
The square root of the subnormal path of the correctly rounded binary64 `hypot`
(`Mathri.Hypot.F64.CR.Tiny`): the program `denK`, and its root `K = round(√(A·A + B·B))` within
1.42 of `H = √(a² + b²)` (`den_th`), with `roundW`, the integer nearest a binary64 `th ≥ 0` read
off its word (`roundW_spec`).
-/
module

public import Mathri.Hypot.F64.CR.Test
public import Mathri.F64.Cvt
import Mathri.F64.Next
import Mathri.Hypot.F64.CR.Err
import Mathri.F64.Ovf
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Hypot.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The word of `2^52`. -/
def w52 : BitVec 64 := 0x4330000000000000#64

/-- The integer nearest `th ≥ 0` (below `2^53`), as a word. -/
def roundW (th : Binary64) : BitVec 64 :=
  if th < ExecFloat.Binary.ofNatBits w52.toNat then
    BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (th + ExecFloat.Binary.ofNatBits w52.toNat)) - w52
  else BitVec.ofNat 64 (ExecFloat.Binary.toNatBits th) - 0x4320000000000000#64

/-- The subnormal path. -/
def denK (wM wm : BitVec 64) : Binary64 :=
  if (4#64 * wM * wM + 4#64 * wm * wm -
        (roundW (ExecFloat.Binary.sqrt (cvt64F wM * cvt64F wM + cvt64F wm * cvt64F wm)) +
          roundW (ExecFloat.Binary.sqrt (cvt64F wM * cvt64F wM + cvt64F wm * cvt64F wm)) + 1#64) *
        (roundW (ExecFloat.Binary.sqrt (cvt64F wM * cvt64F wM + cvt64F wm * cvt64F wm)) +
          roundW (ExecFloat.Binary.sqrt (cvt64F wM * cvt64F wM + cvt64F wm * cvt64F wm)) + 1#64)).toNat <
      (0x8000000000000000#64).toNat then
    ExecFloat.Binary.ofNatBits
      (roundW (ExecFloat.Binary.sqrt (cvt64F wM * cvt64F wM + cvt64F wm * cvt64F wm)) + 1#64).toNat
  else if (4#64 * wM * wM + 4#64 * wm * wm -
        (roundW (ExecFloat.Binary.sqrt (cvt64F wM * cvt64F wM + cvt64F wm * cvt64F wm)) +
          roundW (ExecFloat.Binary.sqrt (cvt64F wM * cvt64F wM + cvt64F wm * cvt64F wm)) - 1#64) *
        (roundW (ExecFloat.Binary.sqrt (cvt64F wM * cvt64F wM + cvt64F wm * cvt64F wm)) +
          roundW (ExecFloat.Binary.sqrt (cvt64F wM * cvt64F wM + cvt64F wm * cvt64F wm)) - 1#64)).toNat <
      (0x8000000000000000#64).toNat then
    ExecFloat.Binary.ofNatBits
      (roundW (ExecFloat.Binary.sqrt (cvt64F wM * cvt64F wM + cvt64F wm * cvt64F wm))).toNat
  else ExecFloat.Binary.ofNatBits
    (roundW (ExecFloat.Binary.sqrt (cvt64F wM * cvt64F wM + cvt64F wm * cvt64F wm)) - 1#64).toNat

/-- A word below `2^53`: `n·2^-1074`. -/
theorem val_int_word {n : ℕ} (hn : n < 2 ^ 53) :
    Fin64 (ExecFloat.Binary.ofNatBits n : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits n : Binary64) = (n : ℝ) * 2 ^ (-1074 : ℤ) := by
  by_cases h52 : n < 2 ^ 52
  · exact val_sub_word h52
  have ht : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits n : Binary64) = n :=
    toNatBits_ofNatBits_lt n (by omega)
  have hf : Fin64 (ExecFloat.Binary.ofNatBits n : Binary64) := by
    unfold Fin64; rw [fin_iff_word64, ht]; omega
  refine ⟨hf, ?_⟩
  rw [val_word hf (by rw [ht]; omega), ht, ite_eq_left (by omega), one_mul, Nat.mod_eq_of_lt (by omega),
    wordAbs, show n / 2 ^ 52 = 1 by omega, show 2 ^ 52 + n % 2 ^ 52 = n by omega]
  norm_num

set_option maxRecDepth 8000 in
/-- **Rounding to the nearest multiple of `2^-1074`**: a grid point within `2^-1075`. -/
theorem rn_near {c v : ℝ} (hc : OnGrid c) (hv : |v - c| < 2 ^ (-1075 : ℤ)) :
    Model.roundAt fmt v = c := by
  have h1 := round_nearest hc v
  rw [abs_sub_comm c v] at h1
  have h2 : |Model.roundAt fmt v - c| < 2 ^ (-1074 : ℤ) := by
    have e : (2 : ℝ) ^ (-1074 : ℤ) = 2 * 2 ^ (-1075 : ℤ) := by
      rw [show (-1074 : ℤ) = -1075 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring
    have := abs_sub_le (Model.roundAt fmt v) v c
    rw [e]; linarith only [this, h1, hv]
  obtain ⟨m, e, hm, -, he⟩ := onGrid_roundAt v
  obtain ⟨m', e', hm', -, he'⟩ := hc
  -- both are multiples of `2^-1074`
  have hmul : ∀ (k : ℤ) (f : ℤ), -1074 ≤ f → ∃ j : ℤ, (k : ℝ) * 2 ^ f = j * 2 ^ (-1074 : ℤ) := by
    intro k f hf
    refine ⟨k * 2 ^ (f + 1074).toNat, ?_⟩
    push_cast
    rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
    congr 2; omega
  obtain ⟨j, hj⟩ := hmul m e he
  obtain ⟨j', hj'⟩ := hmul m' e' he'
  rw [hm, hj] at h2 ⊢
  rw [hm', hj'] at h2 ⊢
  have hp := two_zpow_pos (-1074 : ℤ)
  rw [← sub_mul, abs_mul, abs_of_pos hp] at h2
  have : |((j - j' : ℤ) : ℝ)| < 1 := by
    push_cast; exact lt_of_mul_lt_mul_right (by linarith only [h2]) hp.le
  rw [← Int.cast_abs] at this
  have : j = j' := by
    have : |j - j'| < 1 := by exact_mod_cast this
    rw [abs_lt] at this; omega
  rw [this]

set_option maxRecDepth 8000 in
private theorem w52_val : Fin64 (ExecFloat.Binary.ofNatBits w52.toNat : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits w52.toNat : Binary64) = 2 ^ 52 := by
  obtain ⟨f, v⟩ := of_decodes (show decodes w52.toNat (2 ^ 52) = true by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

set_option maxRecDepth 8000 in
/-- The value of a positive word in the binade `[2^52, 2^53]`: field `1075` or `1076`. -/
private theorem word_52 {t : Binary64} (ft : Fin64 t) (h1 : (2 : ℝ) ^ 52 ≤ val t) (h2 : val t ≤ 2 ^ 53) :
    ExecFloat.Binary.toNatBits t < 2 ^ 63 ∧
      ((ExecFloat.Binary.toNatBits t / 2 ^ 52 = 1075 ∧
          val t = ((ExecFloat.Binary.toNatBits t - 1075 * 2 ^ 52 : ℕ) : ℝ) + 2 ^ 52) ∨
        (ExecFloat.Binary.toNatBits t = 1076 * 2 ^ 52 ∧ val t = 2 ^ 53)) := by
  have hn : (2 : ℝ) ^ (-1022 : ℤ) ≤ val t :=
    le_trans (by rw [show (2 : ℝ) ^ 52 = 2 ^ (52 : ℤ) by norm_num]
                 exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)) h1
  obtain ⟨w63, w52', wv⟩ := pos_word ft hn
  have hb := wordAbs_bounds (ExecFloat.Binary.toNatBits t)
  rw [← wv] at hb
  generalize ExecFloat.Binary.toNatBits t = w at w63 w52' wv hb ⊢
  have hlt : ∀ {a b : ℤ}, (2 : ℝ) ^ a < 2 ^ b → a < b := fun h =>
    (zpow_lt_zpow_iff_right₀ (by norm_num)).1 h
  have f1 : (w / 2 ^ 52 : ℕ) ≤ 1076 := by
    have := hlt (hb.1.trans_lt (h2.trans_lt (show (2 : ℝ) ^ 53 < 2 ^ (54 : ℤ) by norm_num)))
    omega
  have f2 : 1075 ≤ (w / 2 ^ 52 : ℕ) := by
    have h1' : (2 : ℝ) ^ (52 : ℤ) ≤ val t := by
      rw [show (2 : ℝ) ^ (52 : ℤ) = 2 ^ 52 by norm_num]; exact h1
    have := hlt (h1'.trans_lt hb.2)
    omega
  refine ⟨w63, ?_⟩
  rw [wv, wordAbs]
  rcases (show w / 2 ^ 52 = 1075 ∨ w / 2 ^ 52 = 1076 by omega) with hf | hf
  · refine .inl ⟨hf, ?_⟩
    rw [hf, show w - 1075 * 2 ^ 52 = w % 2 ^ 52 by omega]
    push_cast; norm_num; ring
  · have hr : w % 2 ^ 52 = 0 := by
      by_contra hr
      have : (1 : ℝ) ≤ (w % 2 ^ 52 : ℕ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hr
      rw [wv, wordAbs, hf] at h2
      push_cast at h2 this
      norm_num at h2
      linarith only [h2, this]
    refine .inr ⟨by omega, ?_⟩
    rw [hf, hr]; norm_num

set_option maxRecDepth 8000 in
/-- **`roundW`**: an integer `K` within `1/2` of `th ∈ [0, 3·2^51]`, equal to it from `2^52` up. -/
theorem roundW_spec {th : Binary64} (fth : Fin64 th) (h0 : 0 ≤ val th)
    (h1 : val th ≤ 3 * 2 ^ 51) :
    (roundW th).toNat < 2 ^ 53 ∧ |((roundW th).toNat : ℝ) - val th| ≤ 1 / 2 ∧
      (2 ^ 52 ≤ val th → ((roundW th).toNat : ℝ) = val th) := by
  obtain ⟨fc, vc⟩ := w52_val
  have hw52 : w52.toNat = 1075 * 2 ^ 52 := by decide
  unfold roundW
  by_cases hlt : th < (ExecFloat.Binary.ofNatBits w52.toNat : Binary64)
  · rw [ite_eq_left hlt]
    have hlt' := (lt_iff fth fc).1 hlt
    rw [vc] at hlt'
    have fs : Fin64 (th + ExecFloat.Binary.ofNatBits w52.toNat) := add_fin fth fc (by
      rw [vc, abs_of_nonneg (by positivity)]
      have : (2 : ℝ) ^ 53 ≤ 2 ^ (1023 : ℤ) := by
        rw [show (2 : ℝ) ^ 53 = 2 ^ (53 : ℤ) by norm_num]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      generalize (2 : ℝ) ^ (1023 : ℤ) = C at this ⊢
      linarith only [this, hlt'])
    have vs := add_val fs
    rw [vc] at vs
    obtain ⟨rn, -⟩ := round_near (val th + 2 ^ 52) 52 (by norm_num)
      (by rw [abs_of_nonneg (by positivity)]; norm_num; linarith only [h0])
      (by rw [abs_of_nonneg (by positivity)]; norm_num; linarith only [hlt'])
    rw [← vs] at rn
    have g52 : OnGrid ((2 : ℝ) ^ 52) := by simpa using onGrid_of_int 1 52 (by norm_num) (by norm_num)
    have g53 : OnGrid ((2 : ℝ) ^ 53) := by simpa using onGrid_of_int 1 53 (by norm_num) (by norm_num)
    have s1 : (2 : ℝ) ^ 52 ≤ val (th + ExecFloat.Binary.ofNatBits w52.toNat) :=
      calc (2 : ℝ) ^ 52 = Model.roundAt fmt (2 ^ 52) := (roundAt_of_onGrid g52).symm
        _ ≤ _ := Model.roundAt_mono fmt (by linarith only [h0])
        _ = _ := vs.symm
    have s2 : val (th + ExecFloat.Binary.ofNatBits w52.toNat) ≤ 2 ^ 53 :=
      calc val (th + ExecFloat.Binary.ofNatBits w52.toNat) = Model.roundAt fmt (val th + 2 ^ 52) := vs
        _ ≤ Model.roundAt fmt (2 ^ 53) := Model.roundAt_mono fmt (by linarith only [hlt'])
        _ = 2 ^ 53 := roundAt_of_onGrid g53
    obtain ⟨w63, hw⟩ := word_52 fs s1 s2
    generalize hW : ExecFloat.Binary.toNatBits (th + ExecFloat.Binary.ofNatBits w52.toNat) = W at w63 hw
    have hK : (BitVec.ofNat 64 W - w52).toNat = W - 1075 * 2 ^ 52 := by
      rw [BitVec.toNat_sub, hw52, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show W < 2 ^ 64 by omega)]
      rcases hw with ⟨hf, -⟩ | ⟨hf, -⟩ <;> omega
    rw [hK]
    rw [show (52 : ℤ) - 53 = -1 by norm_num, zpow_neg_one] at rn
    rcases hw with ⟨hf, hv⟩ | ⟨hf, hv⟩
    · refine ⟨by omega, ?_, fun h => absurd h (not_le.2 hlt')⟩
      have : ((W - 1075 * 2 ^ 52 : ℕ) : ℝ) = val (th + ExecFloat.Binary.ofNatBits w52.toNat) - 2 ^ 52 := by
        rw [hv]; ring
      rw [this, abs_le]; rw [abs_le] at rn
      constructor <;> linarith only [rn.1, rn.2]
    · refine ⟨by omega, ?_, fun h => absurd h (not_le.2 hlt')⟩
      rw [hf, show 1076 * 2 ^ 52 - 1075 * 2 ^ 52 = 2 ^ 52 by norm_num]
      rw [hv, abs_le] at rn
      rw [abs_le]; push_cast
      constructor <;> linarith only [rn.1, rn.2]
  · rw [ite_eq_right hlt]
    have hge : (2 : ℝ) ^ 52 ≤ val th := by
      have := not_lt.1 (fun h => hlt ((lt_iff fth fc).2 h)); rwa [vc] at this
    obtain ⟨w63, hw⟩ := word_52 fth hge (by linarith only [h1])
    generalize hW : ExecFloat.Binary.toNatBits th = W at w63 hw
    rcases hw with ⟨hf, hv⟩ | ⟨-, hv⟩
    swap
    · exfalso; rw [hv] at h1; norm_num at h1
    have hK : (BitVec.ofNat 64 W - 0x4320000000000000#64).toNat = W - 1074 * 2 ^ 52 := by
      rw [BitVec.toNat_sub, show (0x4320000000000000#64).toNat = 1074 * 2 ^ 52 by decide,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show W < 2 ^ 64 by omega)]
      omega
    have hK' : ((W - 1074 * 2 ^ 52 : ℕ) : ℝ) = val th := by
      rw [hv, show W - 1074 * 2 ^ 52 = (W - 1075 * 2 ^ 52) + 2 ^ 52 by omega]; push_cast; ring
    rw [hK, hK']
    refine ⟨?_, by simp, fun _ => rfl⟩
    have : (W - 1074 * 2 ^ 52 : ℕ) ≤ 3 * 2 ^ 51 := by
      have := hK'.trans_le h1
      exact_mod_cast this
    omega

set_option maxRecDepth 8000 in
/-- `cvt` of a word below `2^52`: exact. -/
private theorem cvt_small {w : BitVec 64} (h : w.toNat < 2 ^ 52) :
    Fin64 (cvt64F w) ∧ val (cvt64F w) = (w.toNat : ℝ) := by
  obtain ⟨f, v⟩ := cvt64_spec w
  rw [BitVec.toInt_eq_toNat_of_lt (by omega)] at v
  refine ⟨f, ?_⟩
  rw [v]
  have g := onGrid_of_int (w.toNat : ℤ) 0 (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast
    (show w.toNat < 2 ^ 53 by omega)) (by norm_num)
  simp only [zpow_zero, mul_one] at g
  push_cast at g ⊢
  exact roundAt_of_onGrid g

set_option maxRecDepth 8000 in
/-- **The square root of the subnormal path**, against `H = √(a² + b²)`. -/
theorem den_th {wM wm : BitVec 64} (h1 : 1 ≤ wm.toNat) (h2 : wm.toNat ≤ wM.toNat)
    (h3 : wM.toNat < 2 ^ 52) :
    Fin64 (ExecFloat.Binary.sqrt (cvt64F wM * cvt64F wM + cvt64F wm * cvt64F wm)) ∧
      0 ≤ val (ExecFloat.Binary.sqrt (cvt64F wM * cvt64F wM + cvt64F wm * cvt64F wm)) ∧
      val (ExecFloat.Binary.sqrt (cvt64F wM * cvt64F wM + cvt64F wm * cvt64F wm)) ≤ 3 * 2 ^ 51 ∧
      (val (ExecFloat.Binary.sqrt (cvt64F wM * cvt64F wM + cvt64F wm * cvt64F wm)) < 2 ^ 52 →
        |val (ExecFloat.Binary.sqrt (cvt64F wM * cvt64F wM + cvt64F wm * cvt64F wm)) -
          Real.sqrt ((wM.toNat : ℝ) ^ 2 + (wm.toNat : ℝ) ^ 2)| ≤ 79 / 100) ∧
      |val (ExecFloat.Binary.sqrt (cvt64F wM * cvt64F wM + cvt64F wm * cvt64F wm)) -
          Real.sqrt ((wM.toNat : ℝ) ^ 2 + (wm.toNat : ℝ) ^ 2)| ≤ 146 / 100 := by
  obtain ⟨fA, vA⟩ := cvt_small h3
  obtain ⟨fB, vB⟩ := cvt_small (show wm.toNat < 2 ^ 52 by omega)
  generalize cvt64F wM = A at fA vA ⊢
  generalize cvt64F wm = B at fB vB ⊢
  generalize ha : (wM.toNat : ℝ) = a at vA ⊢
  generalize hb : (wm.toNat : ℝ) = b at vB ⊢
  have ha1 : 1 ≤ a := by rw [← ha]; exact_mod_cast (show 1 ≤ wM.toNat by omega)
  have hb1 : 1 ≤ b := by rw [← hb]; exact_mod_cast h1
  have hab : b ≤ a := by rw [← ha, ← hb]; exact_mod_cast h2
  have ha2 : a ≤ 2 ^ 52 := by rw [← ha]; exact_mod_cast h3.le
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  have hη : η ≤ 1 / 2 ^ 200 := by
    show (2 : ℝ) ^ (-1075 : ℤ) ≤ _
    rw [show (1 : ℝ) / 2 ^ 200 = 2 ^ (-200 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hη0 : 0 ≤ η := (two_zpow_pos _).le
  have hC : (2 : ℝ) ^ 106 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ 106 = 2 ^ (106 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have haa : a * a ≤ 2 ^ 104 := by nlinarith only [ha2, ha1]
  have hbb : b * b ≤ a * a := by nlinarith only [hab, hb1]
  -- the squares and their sum
  have fP : Fin64 (A * A) := mul_fin fA fA (by
    rw [vA, abs_of_nonneg (by positivity)]
    generalize (2 : ℝ) ^ (1023 : ℤ) = C at hC ⊢; linarith only [haa, hC])
  have fQ : Fin64 (B * B) := mul_fin fB fB (by
    rw [vB, abs_of_nonneg (by positivity)]
    generalize (2 : ℝ) ^ (1023 : ℤ) = C at hC ⊢; linarith only [haa, hbb, hC])
  have rP := round_err (a * a)
  have rQ := round_err (b * b)
  rw [← vA, ← mul_val fP, vA, abs_of_nonneg (mul_self_nonneg a), hu] at rP
  rw [← vB, ← mul_val fQ, vB, abs_of_nonneg (mul_self_nonneg b), hu] at rQ
  have rP' := abs_le.1 rP
  have rQ' := abs_le.1 rQ
  have fS : Fin64 (A * A + B * B) := add_fin fP fQ (by
    rw [abs_le]
    generalize (2 : ℝ) ^ (1023 : ℤ) = C at hC ⊢
    constructor <;> linarith only [haa, hbb, hC, rP'.1, rP'.2, rQ'.1, rQ'.2, hη, hη0])
  have rS := round_err (val (A * A) + val (B * B))
  rw [← add_val fS, hu] at rS
  set T := a ^ 2 + b ^ 2 with hT
  have hT1 : 1 ≤ T := by nlinarith only [ha1, hb1]
  have hTs : T = a * a + b * b := by rw [hT]; ring
  set s := val (A * A + B * B) with hs
  have hsT : |s - T| ≤ 21 / 10 / 2 ^ 53 * T := by
    have rS' := abs_le.1 rS
    have e2 : |val (A * A) + val (B * B)| ≤ (1 + 1 / 2 ^ 40) * T := by
      rw [abs_le]; constructor <;> linarith only [rP'.1, rP'.2, rQ'.1, rQ'.2, hTs, hη, hη0, hT1,
        mul_self_nonneg a, mul_self_nonneg b]
    rw [abs_le]; constructor <;>
      linarith only [rS'.1, rS'.2, rP'.1, rP'.2, rQ'.1, rQ'.2, hTs, hη, hη0, hT1, e2]
  have hsT' := abs_le.1 hsT
  have hs0 : 0 ≤ s := by linarith only [hsT'.1, hT1]
  -- `H`
  set H := Real.sqrt T with hH
  have hH0 : 0 < H := Real.sqrt_pos.2 (by linarith only [hT1])
  have hH2 : H ^ 2 = T := Real.sq_sqrt (by linarith only [hT1])
  have hHb : H ≤ 7072 / 10000 * 2 ^ 53 := by
    have hT2 : T ≤ 2 * 2 ^ 104 := by rw [hTs]; linarith only [haa, hbb]
    nlinarith only [hH2, hT2, hH0]
  have hH1 : 1 ≤ H := by nlinarith only [hH2, hT1, hH0]
  -- `√s`
  have hq := sqrt_close hH0 hH2 (Real.sqrt_nonneg s) (Real.sq_sqrt hs0) hsT
  have hq' := abs_le.1 hq
  have fth := sqrt_fin fS hs0
  have vth := sqrt_val fS hs0
  rw [← hs] at vth
  set q := Real.sqrt s with hqdef
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have rth := round_err q
  rw [← vth, abs_of_nonneg hq0, hu] at rth
  have rth' := abs_le.1 rth
  have th0 : 0 ≤ val (ExecFloat.Binary.sqrt (A * A + B * B)) := by
    rw [vth]; exact roundAt_nonneg hq0
  refine ⟨fth, th0, ?_, fun hlt => ?_, ?_⟩
  · linarith only [rth'.2, hq'.2, hHb, hη, hH0]
  · -- `q < 2^52`, and a binade of `q` below `2^52`
    have hq52 : q < 2 ^ 52 := by
      by_contra hc
      push Not at hc
      have g52 : OnGrid ((2 : ℝ) ^ 52) := by simpa using onGrid_of_int 1 52 (by norm_num) (by norm_num)
      have := Model.roundAt_mono fmt hc
      rw [roundAt_of_onGrid g52, ← vth] at this
      linarith only [this, hlt]
    have hqpos : 0 < q := by linarith only [hq'.1, hH1]
    obtain ⟨E, hE1, hE2⟩ := exists_binade hqpos.ne'
    rw [abs_of_pos hqpos] at hE1 hE2
    have hE51 : E ≤ 51 := by
      have : (2 : ℝ) ^ E < 2 ^ (52 : ℤ) := by
        rw [show (2 : ℝ) ^ (52 : ℤ) = 2 ^ 52 by norm_num]; linarith only [hE1, hq52]
      have := (zpow_lt_zpow_iff_right₀ (by norm_num)).1 this
      omega
    have hEm : -1021 ≤ E := by
      have : (2 : ℝ) ^ (-2 : ℤ) < 2 ^ (E + 1) := by
        rw [show (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 by norm_num]; linarith only [hE2, hq'.1, hH1]
      have := (zpow_lt_zpow_iff_right₀ (by norm_num)).1 this
      omega
    obtain ⟨r1, -⟩ := round_near q E hEm (by rw [abs_of_pos hqpos]; exact hE1)
      (by rw [abs_of_pos hqpos]; exact hE2)
    rw [← vth] at r1
    have : (2 : ℝ) ^ (E - 53) ≤ 1 / 4 := by
      rw [show (1 : ℝ) / 4 = 2 ^ (-2 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have r1' := abs_le.1 r1
    have hHq : H ≤ 2 ^ 52 + 1 := by linarith only [hq'.2, hq'.1, hq52, hHb]
    rw [abs_le]; constructor <;> linarith only [r1'.1, r1'.2, this, hq'.1, hq'.2, hHq, hH0]
  · rw [abs_le]; constructor <;> linarith only [rth'.1, rth'.2, hq'.1, hq'.2, hHb, hη, hη0, hH0]

end Mathri.Hypot.F64
