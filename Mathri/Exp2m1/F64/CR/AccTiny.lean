/-
**The tiny accurate path of the correctly rounded binary64 `2^x - 1` keeps its promise** (axiom
`Mathri.TMD.exp2m1_tmd`): on `0 < |x| < 2^-53`, `accTF` gives `RN(2^x - 1)` (`accT_good`).

- `|x| < 2^-1021`: the result is on the grid of `2^-1074`, `y = |x|·log 2` rounded half up at it
  (a two-sided copy of `Mathri.Sinh.rn_of_halfUp123`);
- above: `atan`'s output of `V ≈ |2^x - 1|·2^(1023-e)·2^190` is `RN(V/2^190)` in `[1/2, 4)`, and taking
  `(1023 - e)·2^52` off its word scales it back exactly (`tOut_spec`).
-/
module

public import Mathri.Exp2m1.F64.CR.AccEval
public import Mathri.Exp2m1.F64.CR.Spec
import Mathri.Atan.F64.CR.AccOut
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.F64.Sign
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.Exp2.F64.CR.AccOut

@[expose] public section

namespace Mathri.Exp2m1

open Mathri.F64 Mathri.Expm1 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR.Lin (ow ow_toNat)
open Mathri.Atan (aF arcE arcM arcS arcOut)

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- Taking `k·2^52` off a normal word divides its value by `2^k` (a copy of `Atan2`'s private
lemma). -/
theorem wordAbs_subK (w k : ℕ) (h : (k + 1) * 2 ^ 52 ≤ w) :
    wordAbs (w - k * 2 ^ 52) = wordAbs w * 2 ^ (-(k : ℤ)) := by
  unfold wordAbs
  have e1 : (w - k * 2 ^ 52) % 2 ^ 52 = w % 2 ^ 52 := by omega
  have e2 : (((w - k * 2 ^ 52) / 2 ^ 52 : ℕ) : ℤ) = ((w / 2 ^ 52 : ℕ) : ℤ) - k := by omega
  rw [e1, e2, mul_assoc, ← zpow_add₀ (by norm_num)]
  congr 2; ring

private theorem wa1022 : wordAbs (1022 * 2 ^ 52) = 1 / 2 := by unfold wordAbs; norm_num

set_option maxHeartbeats 400000 in
/-- **The scaled output**: for `V/2^190` in `[1/2, 4)` and `E ≥ 2`, the word `arcOut V s` less
`(1023 - E)·2^52` is `RN(y)` when `V/2^190·2^(E-1023)` is within the axiom's width of `|y|`. -/
theorem tOut_spec {V E : ℕ} {s : Bool} {y : ℝ} (hV1 : 2 ^ 189 ≤ V) (hV2 : V < 2 ^ 192) (hE1 : 2 ≤ E)
    (hE2 : E ≤ 1023) (hs : (if s then -1 else 1) * y = |y|)
    (htmd : Model.roundAt fmt (y - |y| / 2 ^ 118) = Model.roundAt fmt (y + |y| / 2 ^ 118))
    (hv : abs ((V : ℝ) / 2 ^ 190 * 2 ^ ((E : ℤ) - 1023) - |y|) ≤ |y| / 2 ^ 118) :
    (1023 - E) * 2 ^ 52 ≤ arcOut V s ∧
      Fin64 (ExecFloat.Binary.ofNatBits (arcOut V s - (1023 - E) * 2 ^ 52) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (arcOut V s - (1023 - E) * 2 ^ 52) : Binary64) =
        Model.roundAt fmt y := by
  obtain ⟨fo, vo⟩ := Mathri.Atan.arcOut_spec (le_trans (by norm_num) hV1) hV2 s
  have ho := Mathri.Atan.arcOut_lt (le_trans (by norm_num) hV1) hV2 s
  set o := arcOut V s with hod
  clear_value o
  set v : ℝ := (V : ℝ) / 2 ^ 190 with hvd
  have hv12 : 1 / 2 ≤ v := by
    rw [hvd, le_div_iff₀ (by positivity)]
    have : ((2 ^ 189 : ℕ) : ℝ) ≤ V := by exact_mod_cast hV1
    push_cast at this; linarith only [this]
  have hR : 1 / 2 ≤ Model.roundAt fmt v := by
    have h1 := Model.roundAt_mono fmt hv12
    rwa [roundAt_of_onGrid (by
      have := onGrid_of_int_le (1 : ℤ) (-1) (by norm_num) (by norm_num)
      simpa using this)] at h1
  have hto := toNatBits_ofNatBits_lt o ho
  -- the word of `o` is at least that of `1/2`
  have hoA : 1022 * 2 ^ 52 ≤ o % 2 ^ 63 := by
    by_contra hc
    have := (word_cmp fo (c := 1022 * 2 ^ 52) (by norm_num)).1 (by rw [hto]; omega)
    rw [wa1022, vo, abs_mul] at this
    have h1 : |(if s then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> norm_num
    rw [h1, one_mul, abs_of_pos (by linarith only [hR])] at this
    linarith only [this, hR]
  have hfo := sp64_fin_lt fo
  rw [hto] at hfo
  set k := 1023 - E with hkd
  have hk1 : k ≤ 1021 := by omega
  clear_value k
  have hk : (k + 1) * 2 ^ 52 ≤ o % 2 ^ 63 := le_trans (Nat.mul_le_mul_right _ (by omega)) hoA
  have hko : k * 2 ^ 52 ≤ o := le_trans (le_trans (Nat.mul_le_mul_right _ (Nat.le_succ k)) hk) (Nat.mod_le _ _)
  refine ⟨hko, ?_⟩
  set o' := o - k * 2 ^ 52 with ho'd
  have ho'e : o' = o - k * 2 ^ 52 := ho'd
  clear_value o'
  have ho' : o' < 2 ^ 64 := by omega
  have hto' := toNatBits_ofNatBits_lt o' ho'
  have hm' : o' % 2 ^ 63 = o % 2 ^ 63 - k * 2 ^ 52 := by omega
  have hd' : (o' < 2 ^ 63) ↔ (o < 2 ^ 63) := by omega
  have fo' : Fin64 (ExecFloat.Binary.ofNatBits o' : Binary64) := by
    unfold Fin64; rw [fin_iff_word64, hto']; omega
  refine ⟨fo', ?_⟩
  have vw := val_word fo (by rw [hto]; omega)
  have vw' := val_word fo' (by rw [hto']; omega)
  rw [hto] at vw
  rw [hto', hm', wordAbs_subK _ _ hk] at vw'
  have hsc : val (ExecFloat.Binary.ofNatBits o' : Binary64) =
      val (ExecFloat.Binary.ofNatBits o : Binary64) * 2 ^ (-(k : ℤ)) := by
    rw [vw', vw]
    by_cases h : o < 2 ^ 63
    · rw [ite_eq_left (hd'.2 h), ite_eq_left h]; ring
    · rw [ite_eq_right (fun h' => h (hd'.1 h')), ite_eq_right h]; ring
  have hkE : (-(k : ℤ)) = (E : ℤ) - 1023 := by rw [hkd]; push_cast [hE2]; ring
  rw [hsc, vo, hkE, mul_assoc, ← roundAt_mul_two_zpow _ (by
      rw [abs_of_pos (by linarith only [hv12])]
      exact le_trans (by norm_num) hv12) (by
      rw [abs_of_pos (by positivity)]
      calc (2 : ℝ) ^ (-1022 : ℤ) = 1 / 2 * 2 ^ ((2 : ℤ) - 1023) := by norm_num
        _ ≤ v * 2 ^ ((E : ℤ) - 1023) := by
          gcongr
          · norm_num
          · exact_mod_cast hE1)]
  exact e2_round_sgn s hs htmd hv

/-- `⌊log 2·2^192⌋` within `2` of `log 2·2^192`. -/
theorem wL192T_real : (wL192T : ℝ) ≤ Real.log 2 * 2 ^ 192 ∧ Real.log 2 * 2 ^ 192 < wL192T + 2 := by
  obtain ⟨hL1, hL2⟩ := Mathri.Real.ln2_256
  have n1 : wL192T * 2 ^ 64 ≤ Mathri.Real.ln2N256 := Nat.div_mul_le_self _ _
  have n2 : Mathri.Real.ln2N256 < (wL192T + 1) * 2 ^ 64 := by
    unfold wL192T; rw [Nat.add_mul, one_mul]
    have := Nat.mod_add_div Mathri.Real.ln2N256 (2 ^ 64)
    have := Nat.mod_lt Mathri.Real.ln2N256 (show 0 < 2 ^ 64 by norm_num)
    rw [Nat.mul_comm]; omega
  have r1 : (wL192T : ℝ) * 2 ^ 64 ≤ Mathri.Real.ln2N256 := by exact_mod_cast n1
  have r2 : (Mathri.Real.ln2N256 : ℝ) < (wL192T + 1) * 2 ^ 64 := by exact_mod_cast n2
  constructor <;> nlinarith only [r1, r2, hL1, hL2]

/-- `V0/2^190` within `2^-189` below `M·log 2/2^52`. -/
theorem tV0_real (w : ℕ) :
    (tV0 w : ℝ) / 2 ^ 190 ≤ arcM w * Real.log 2 / 2 ^ 52 ∧
      arcM w * Real.log 2 / 2 ^ 52 - 1 / 2 ^ 189 ≤ (tV0 w : ℝ) / 2 ^ 190 := by
  obtain ⟨w1, w2⟩ := wL192T_real
  have hM : (arcM w : ℝ) < 2 ^ 53 := by exact_mod_cast Mathri.Atan.arcM_lt w
  have hM0 : (0 : ℝ) ≤ arcM w := by positivity
  have m1 : tV0 w * 2 ^ 54 ≤ arcM w * wL192T := Nat.div_mul_le_self _ _
  have m2 : arcM w * wL192T < (tV0 w + 1) * 2 ^ 54 := by
    calc arcM w * wL192T < arcM w * wL192T / 2 ^ 54 * 2 ^ 54 + 2 ^ 54 := Nat.lt_div_mul_add (by norm_num)
      _ = (tV0 w + 1) * 2 ^ 54 := by unfold tV0; ring
  have q1 : (tV0 w : ℝ) * 2 ^ 54 ≤ arcM w * wL192T := by exact_mod_cast m1
  have q2 : (arcM w : ℝ) * wL192T < (tV0 w + 1) * 2 ^ 54 := by exact_mod_cast m2
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [q1, w1, hM0]
  · rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    nlinarith only [q2, w2, hM0, hM]

/-- `|2^X - 1|` within `b²` of `b = |X|·log 2`. -/
theorem y_close {X : ℝ} (h : |X| ≤ 1) :
    abs (|(2 : ℝ) ^ X - 1| - |X| * Real.log 2) ≤ (|X| * Real.log 2) ^ 2 ∧
      ((if X < 0 then -1 else 1) * ((2 : ℝ) ^ X - 1) = |(2 : ℝ) ^ X - 1|) := by
  have hl0 := Real.log_two_gt_d9
  have hl1 := Real.log_two_lt_d9
  have e : (2 : ℝ) ^ X = Real.exp (Real.log 2 * X) := Real.rpow_def_of_pos (by norm_num) X
  have hb : |Real.log 2 * X| = |X| * Real.log 2 := by
    rw [abs_mul, abs_of_pos (by linarith only [hl0])]; ring
  have hb1 : |Real.log 2 * X| ≤ 1 := by rw [hb]; nlinarith only [h, hl1, abs_nonneg X]
  have hq := Real.abs_exp_sub_one_sub_id_le hb1
  rw [← e] at hq
  have hsq : (Real.log 2 * X) ^ 2 = (|X| * Real.log 2) ^ 2 := by rw [← sq_abs, hb]
  rw [hsq] at hq
  rcases lt_or_ge X 0 with hn | hp
  · have hy : (2 : ℝ) ^ X - 1 < 0 := by
      rw [e]; have := Real.exp_lt_one_iff.2 (show Real.log 2 * X < 0 by nlinarith only [hn, hl0])
      linarith only [this]
    rw [abs_of_neg hy, ite_eq_left hn, abs_of_neg hn]
    refine ⟨?_, by ring⟩
    rw [show -((2 : ℝ) ^ X - 1) - -X * Real.log 2 = -((2 : ℝ) ^ X - 1 - Real.log 2 * X) by ring,
      abs_neg]
    rw [abs_of_neg hn] at hq; exact hq
  · have hy : 0 ≤ (2 : ℝ) ^ X - 1 := by
      rw [e]; have := Real.add_one_le_exp (Real.log 2 * X); nlinarith only [this, hp, hl0]
    rw [abs_of_nonneg hy, ite_eq_right (not_lt.2 hp), abs_of_nonneg hp, one_mul]
    refine ⟨?_, rfl⟩
    rw [show (2 : ℝ) ^ X - 1 - X * Real.log 2 = (2 : ℝ) ^ X - 1 - Real.log 2 * X by ring]
    rw [abs_of_nonneg hp] at hq; exact hq

/-- A normal `x` from its word: `|x| = M/2^52·2^(E-1023)`, and its sign. -/
theorem tiny_word {x : Binary64} (hx : Fin64 x)
    (h0 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    |val x| = (arcM (ExecFloat.Binary.toNatBits x) : ℝ) / 2 ^ 52 *
        2 ^ ((arcE (ExecFloat.Binary.toNatBits x) : ℤ) - 1023) ∧
      (if arcS (ExecFloat.Binary.toNatBits x) then (-1 : ℝ) else 1) =
        (if val x < 0 then -1 else 1) := by
  set W := ExecFloat.Binary.toNatBits x with hWd
  have hv := val_word hx h0
  rw [← hWd] at hv
  have hpos := wordAbs_pos (W % 2 ^ 63)
  have hwa : wordAbs (W % 2 ^ 63) = (arcM W : ℝ) / 2 ^ 52 * 2 ^ ((arcE W : ℤ) - 1023) := by
    unfold wordAbs
    rw [Nat.mod_mod_of_dvd _ (by norm_num : 2 ^ 52 ∣ 2 ^ 63)]
    rw [show ((W % 2 ^ 63 / 2 ^ 52 : ℕ) : ℤ) - 1075 = ((arcE W : ℕ) : ℤ) - 1023 + (-52) by
      unfold arcE; ring, zpow_add₀ (by norm_num)]
    push_cast; ring
  by_cases hp : W < 2 ^ 63
  · rw [ite_eq_left hp, one_mul] at hv
    have hs : arcS W = false := by unfold arcS; simp; omega
    rw [hv, abs_of_pos hpos, hs, ite_eq_right (not_lt.2 hpos.le), hwa]
    exact ⟨rfl, rfl⟩
  · rw [ite_eq_right hp, neg_one_mul] at hv
    have hs : arcS W = true := by unfold arcS; simp; omega
    rw [hv, abs_neg, abs_of_pos hpos, hs,
      ite_eq_left (show -wordAbs (W % 2 ^ 63) < 0 by linarith only [hpos]), hwa]
    exact ⟨rfl, rfl⟩

set_option maxHeartbeats 400000 in
/-- **The value on `2^-1021 ≤ |x| < 2^-128`**: `V0/2^190·2^(e-1023)` within `2^-118·|2^x - 1|` of
`|2^x - 1|`, and the sign. -/
theorem accT1_val {x : Binary64} (hx : Fin64 x)
    (ha0 : 2 ^ 53 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (ha1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x37f0000000000000) :
    2 ≤ arcE (ExecFloat.Binary.toNatBits x) ∧ arcE (ExecFloat.Binary.toNatBits x) ≤ 894 ∧
      2 ^ 189 ≤ tV0 (ExecFloat.Binary.toNatBits x) ∧
      (if arcS (ExecFloat.Binary.toNatBits x) then -1 else 1) * ((2 : ℝ) ^ val x - 1) =
        |(2 : ℝ) ^ val x - 1| ∧ |val x| ≤ 1 ∧
      abs ((tV0 (ExecFloat.Binary.toNatBits x) : ℝ) / 2 ^ 190 *
          2 ^ ((arcE (ExecFloat.Binary.toNatBits x) : ℤ) - 1023) - |(2 : ℝ) ^ val x - 1|) ≤
        |(2 : ℝ) ^ val x - 1| / 2 ^ 118 := by
  have hl0 := Real.log_two_gt_d9
  have hl1 := Real.log_two_lt_d9
  set W := ExecFloat.Binary.toNatBits x with hWd
  have hW := toNatBits_lt64 x
  obtain ⟨ht, hsg⟩ := tiny_word hx (by omega)
  rw [← hWd] at ht hsg
  have hE2 : 2 ≤ arcE W := by unfold arcE; omega
  have hE3 : arcE W ≤ 894 := by unfold arcE; omega
  set c : ℝ := (2 : ℝ) ^ ((arcE W : ℤ) - 1023) with hcd
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 / 2 ^ 129 := by
    rw [hcd, show (1 : ℝ) / 2 ^ 129 = 2 ^ (-129 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hM1 : (2 : ℝ) ^ 52 ≤ arcM W := by exact_mod_cast (show 2 ^ 52 ≤ arcM W by unfold arcM; omega)
  have hM2 : (arcM W : ℝ) < 2 ^ 53 := by exact_mod_cast Mathri.Atan.arcM_lt W
  set yh : ℝ := (arcM W : ℝ) * Real.log 2 / 2 ^ 52 with hyhd
  have hyh0 : 0.69 ≤ yh := by
    rw [hyhd, le_div_iff₀ (by positivity)]; nlinarith only [hM1, hl0]
  have hyh1 : yh ≤ 1.39 := by
    rw [hyhd, div_le_iff₀ (by positivity)]; nlinarith only [hM2, hl1, hM1]
  set b := |val x| * Real.log 2 with hbd
  have hb : b = yh * c := by rw [hbd, ht, hyhd]; ring
  have hX1 : |val x| ≤ 1 := by
    rw [ht]; nlinarith only [hc1, hM2, hc0, show (0 : ℝ) ≤ (arcM W : ℝ) / 2 ^ 52 by positivity]
  obtain ⟨hyb, hsy⟩ := y_close hX1
  rw [← hbd] at hyb
  set y := (2 : ℝ) ^ val x - 1 with hyd
  -- the bound on `V0`
  obtain ⟨v1, v2⟩ := tV0_real W
  rw [← hyhd] at v1 v2
  have hbb : b ^ 2 ≤ b * (1.39 / 2 ^ 129) := by
    rw [sq]; apply mul_le_mul_of_nonneg_left _ (by rw [hb]; positivity)
    rw [hb]; nlinarith only [hyh1, hc1, hc0, hyh0]
  have hyl : b / 2 ≤ |y| := by
    have := (abs_le.1 hyb).1
    nlinarith only [this, hbb, hb, hyh0, hc0]
  have hv : abs ((tV0 W : ℝ) / 2 ^ 190 * c - |y|) ≤ |y| / 2 ^ 118 := by
    have e1 : abs ((tV0 W : ℝ) / 2 ^ 190 * c - b) ≤ c / 2 ^ 189 := by
      have e0 : |(tV0 W : ℝ) / 2 ^ 190 - yh| ≤ 1 / 2 ^ 189 :=
        abs_le.2 ⟨by linarith only [v2], by linarith only [v1]⟩
      rw [hb, ← sub_mul, abs_mul, abs_of_pos hc0]
      calc |(tV0 W : ℝ) / 2 ^ 190 - yh| * c ≤ 1 / 2 ^ 189 * c := mul_le_mul_of_nonneg_right e0 hc0.le
        _ = c / 2 ^ 189 := by ring
    have := abs_sub_le ((tV0 W : ℝ) / 2 ^ 190 * c) b |y|
    rw [abs_sub_comm b] at this
    have hcb : c / 2 ^ 189 ≤ b / 2 ^ 188 := by rw [hb]; nlinarith only [hyh0, hc0]
    nlinarith only [this, e1, hyb, hbb, hyl, hcb, hb, hyh0, hc0]
  have hV1 : 2 ^ 189 ≤ tV0 W := by
    have : (2 : ℝ) ^ 189 ≤ tV0 W := by
      have : (1 / 2 : ℝ) ≤ (tV0 W : ℝ) / 2 ^ 190 := by linarith only [v2, hyh0]
      rw [le_div_iff₀ (by positivity)] at this; linarith only [this]
    exact_mod_cast this
  have hs : (if arcS W then -1 else 1) * y = |y| := by
    rw [hsg]; exact hsy
  exact ⟨hE2, hE3, hV1, hs, hX1, hv⟩

/-- **`2^-1021 ≤ |x| < 2^-128`**. -/
theorem accT1_spec {x : Binary64} (hx : Fin64 x)
    (ha0 : 2 ^ 53 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (ha1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x37f0000000000000) :
    Fin64 (accTF (wordOf x)) ∧ val (accTF (wordOf x)) = Model.roundAt fmt ((2 : ℝ) ^ val x - 1) := by
  obtain ⟨hE2, hE3, hV1, hs, hX1, hv⟩ := accT1_val hx ha0 ha1
  set W := ExecFloat.Binary.toNatBits x with hWd
  have hW := toNatBits_lt64 x
  have htmd := e2_tmd hx (by have := neg_abs_le (val x); linarith only [this, hX1])
    (by have := le_abs_self (val x); linarith only [this, hX1])
    (by intro h; rw [h] at hX1; norm_num at hX1)
  obtain ⟨hk, fo, vo⟩ := tOut_spec (s := arcS W) hV1 (tV0_lt W |>.trans (by norm_num)) hE2
    (by omega) hs htmd hv
  have hok : TOutOK W (tV0 W) := ⟨hW, le_trans (by norm_num) hV1, tV0_lt W |>.trans (by norm_num), hk⟩
  rw [show wordOf x = ow W from rfl, accTF_eval1 hok (by omega) ha1]
  exact ⟨fo, vo⟩

/-- A floor division on reals. -/
theorem fl_real (a d : ℕ) (hd : 0 < d) :
    ((a / d : ℕ) : ℝ) ≤ (a : ℝ) / d ∧ (a : ℝ) / d - 1 < ((a / d : ℕ) : ℝ) := by
  refine ⟨Nat.cast_div_le, ?_⟩
  have h := Nat.lt_div_mul_add (a := a) hd
  have h' : (a : ℝ) < ((a / d : ℕ) : ℝ) * d + d := by exact_mod_cast h
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [sub_lt_iff_lt_add, div_lt_iff₀ hd']; linarith only [h']

/-- `e^z` to the third order. -/
theorem taylor3 {z : ℝ} (h : |z| ≤ 1) :
    |Real.exp z - 1 - (z + z ^ 2 / 2 + z ^ 3 / 6)| ≤ |z| ^ 4 / 18 := by
  have := Real.exp_bound h (n := 4) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
  norm_num at this
  have e : Real.exp z - 1 - (z + z ^ 2 / 2 + z ^ 3 / 6) = Real.exp z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6) := by
    ring
  rw [e]
  refine this.trans ?_
  have : 0 ≤ |z| ^ 4 := by positivity
  nlinarith only [this]

/-- The chain of floors of `T2`, on reals. -/
theorem t2_chain {V c T1 R Q K T2 : ℝ} (hV0 : 0 ≤ V) (hV1 : V < 2 ^ 191) (hc0 : 0 < c)
    (hc1 : c ≤ 1 / 2 ^ 54) (hT1a : V * V * c / 2 ^ 191 - 3 ≤ T1) (hT1b : T1 ≤ V * V * c / 2 ^ 191)
    (hRa : V * c - 1 < R) (hRb : R ≤ V * c) (hR0 : 0 ≤ R) (hQa : T1 * R / 2 ^ 190 - 1 < Q)
    (hQb : Q ≤ T1 * R / 2 ^ 190) (hKa : 2 ^ 64 / 3 - 1 < K) (hKb : K ≤ 2 ^ 64 / 3)
    (hTa : Q * K / 2 ^ 64 - 1 < T2) (hTb : T2 ≤ Q * K / 2 ^ 64) :
    abs (T2 / 2 ^ 190 * c - (V / 2 ^ 190 * c) ^ 3 / 6) ≤ c / 2 ^ 150 := by
  set A := V * V * c / 2 ^ 191 with hAd
  set B := V * c with hBd
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hVV : V * V ≤ 2 ^ 382 := by nlinarith only [hV0, hV1]
  have hA1 : A ≤ 2 ^ 137 := by
    rw [hAd, div_le_iff₀ (by positivity)]
    have : V * V * c ≤ 2 ^ 382 * (1 / 2 ^ 54) := mul_le_mul hVV hc1 hc0.le (by positivity)
    linarith only [this]
  have hB1 : B ≤ 2 ^ 137 := by
    rw [hBd]
    have : V * c ≤ 2 ^ 191 * (1 / 2 ^ 54) := mul_le_mul hV1.le hc1 hc0.le (by positivity)
    linarith only [this]
  have hR1 : R ≤ 2 ^ 137 := le_trans hRb hB1
  have hd : |T1 * R - A * B| ≤ 2 ^ 139 := by
    have e : T1 * R - A * B = (T1 - A) * R + A * (R - B) := by ring
    rw [e]
    have h1 : |(T1 - A) * R| ≤ 3 * 2 ^ 137 := by
      rw [abs_mul, abs_of_nonneg hR0]
      exact mul_le_mul (abs_le.2 ⟨by linarith only [hT1a], by linarith only [hT1b]⟩) hR1 hR0 (by norm_num)
    have h2 : |A * (R - B)| ≤ 2 ^ 137 * 1 := by
      rw [abs_mul, abs_of_nonneg hA0]
      exact mul_le_mul hA1 (abs_le.2 ⟨by linarith only [hRa], by linarith only [hRb]⟩) (abs_nonneg _)
        (by norm_num)
    have := abs_add_le ((T1 - A) * R) (A * (R - B))
    linarith only [this, h1, h2]
  have hAB : A * B ≤ 2 ^ 274 := by
    have := mul_le_mul hA1 hB1 hB0 (by norm_num); linarith only [this]
  have hQ : |Q - A * B / 2 ^ 190| ≤ 2 := by
    have := abs_le.1 hd
    rw [abs_le]; constructor
    · have : T1 * R / 2 ^ 190 - A * B / 2 ^ 190 = (T1 * R - A * B) / 2 ^ 190 := by ring
      have h3 : -(2 ^ 139 : ℝ) / 2 ^ 190 ≤ (T1 * R - A * B) / 2 ^ 190 :=
        div_le_div_of_nonneg_right (by linarith only [(abs_le.1 hd).1]) (by positivity)
      linarith only [hQa, h3, this]
    · have : T1 * R / 2 ^ 190 - A * B / 2 ^ 190 = (T1 * R - A * B) / 2 ^ 190 := by ring
      have h3 : (T1 * R - A * B) / 2 ^ 190 ≤ (2 ^ 139 : ℝ) / 2 ^ 190 :=
        div_le_div_of_nonneg_right (by linarith only [(abs_le.1 hd).2]) (by positivity)
      linarith only [hQb, h3, this]
  have hT2 : |T2 - A * B / 2 ^ 190 / 3| ≤ 2 ^ 22 := by
    have e : Q * K / 2 ^ 64 - A * B / 2 ^ 190 / 3 =
        (Q - A * B / 2 ^ 190) * (K / 2 ^ 64) + A * B / 2 ^ 190 * (K / 2 ^ 64 - 1 / 3) := by ring
    have hk1 : |K / 2 ^ 64| ≤ 1 := by
      rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]; linarith only [hKb]
    have hk2 : |K / 2 ^ 64 - 1 / 3| ≤ 1 / 2 ^ 64 := by
      rw [abs_le]; constructor
      · have : (2 ^ 64 / 3 - 1 : ℝ) / 2 ^ 64 ≤ K / 2 ^ 64 :=
          div_le_div_of_nonneg_right hKa.le (by positivity)
        linarith only [this]
      · have : K / 2 ^ 64 ≤ (2 ^ 64 / 3 : ℝ) / 2 ^ 64 := div_le_div_of_nonneg_right hKb (by positivity)
        linarith only [this]
    have h1 : |(Q - A * B / 2 ^ 190) * (K / 2 ^ 64)| ≤ 2 * 1 := by
      rw [abs_mul]; exact mul_le_mul hQ hk1 (abs_nonneg _) (by norm_num)
    have hab : |A * B / 2 ^ 190| ≤ 2 ^ 84 := by
      rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]; linarith only [hAB]
    have h2 : |A * B / 2 ^ 190 * (K / 2 ^ 64 - 1 / 3)| ≤ 2 ^ 84 * (1 / 2 ^ 64) := by
      rw [abs_mul]; exact mul_le_mul hab hk2 (abs_nonneg _) (by norm_num)
    have := abs_add_le ((Q - A * B / 2 ^ 190) * (K / 2 ^ 64)) (A * B / 2 ^ 190 * (K / 2 ^ 64 - 1 / 3))
    rw [← e] at this
    rw [abs_le]; constructor
    · linarith only [hTa, this, h1, h2, (abs_le.1 (this.trans (by linarith only [h1, h2] :
        |(Q - A * B / 2 ^ 190) * (K / 2 ^ 64)| + |A * B / 2 ^ 190 * (K / 2 ^ 64 - 1 / 3)| ≤ 2 ^ 21))).1]
    · linarith only [hTb, (abs_le.1 (this.trans (by linarith only [h1, h2] :
        |(Q - A * B / 2 ^ 190) * (K / 2 ^ 64)| + |A * B / 2 ^ 190 * (K / 2 ^ 64 - 1 / 3)| ≤ 2 ^ 21))).2]
  have e : (V / 2 ^ 190 * c) ^ 3 / 6 = A * B / 2 ^ 190 / 3 / 2 ^ 190 * c := by
    rw [hAd, hBd]; ring
  rw [e, ← sub_mul, abs_mul, abs_of_pos hc0, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 190)]
  calc |T2 - A * B / 2 ^ 190 / 3| / 2 ^ 190 * c ≤ 2 ^ 22 / 2 ^ 190 * c := by gcongr
    _ ≤ c / 2 ^ 150 := by linarith only [hc0]

/-- The terms `T1`, `T2` against `b'²/2` and `b'³/6`, for `b' = V0/2^190·c`. -/
theorem tT_real {w : ℕ} (hE1 : 895 ≤ arcE w) (hE2 : arcE w ≤ 969) :
    let c : ℝ := (2 : ℝ) ^ ((arcE w : ℤ) - 1023)
    let b' : ℝ := (tV0 w : ℝ) / 2 ^ 190 * c
    abs ((tT1 w : ℝ) / 2 ^ 190 * c - b' ^ 2 / 2) ≤ c / 2 ^ 188 ∧
      abs ((tT2 w : ℝ) / 2 ^ 190 * c - b' ^ 3 / 6) ≤ c / 2 ^ 150 := by
  intro c b'
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 / 2 ^ 54 := by
    show (2 : ℝ) ^ ((arcE w : ℤ) - 1023) ≤ 1 / 2 ^ 54
    rw [show (1 : ℝ) / 2 ^ 54 = 2 ^ (-54 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hP : ((2 ^ (arcE w - 895) : ℕ) : ℝ) = c * 2 ^ 128 := by
    show ((2 ^ (arcE w - 895) : ℕ) : ℝ) = (2 : ℝ) ^ ((arcE w : ℤ) - 1023) * 2 ^ 128
    rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_natCast (n := 128), ← zpow_add₀ (by norm_num)]
    congr 1; push_cast [hE1]; ring
  set V : ℝ := (tV0 w : ℝ) with hVd
  have hV0 : 0 ≤ V := by positivity
  have hV1 : V < 2 ^ 191 := by rw [hVd]; exact_mod_cast tV0_lt w
  -- `U`
  obtain ⟨u1, u2⟩ := fl_real (tV0 w * tV0 w) (2 ^ 192) (by positivity)
  set U : ℝ := ((tV0 w * tV0 w / 2 ^ 192 : ℕ) : ℝ) with hUd
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at u1 u2
  rw [← hVd] at u1 u2
  -- `T1`
  obtain ⟨t1, t2⟩ := fl_real (tV0 w * tV0 w / 2 ^ 192 * 2 ^ (arcE w - 895)) (2 ^ 127) (by positivity)
  have hT1d : ((tT1 w : ℕ) : ℝ) = ((tV0 w * tV0 w / 2 ^ 192 * 2 ^ (arcE w - 895) / 2 ^ 127 : ℕ) : ℝ) := rfl
  rw [Nat.cast_mul, hP, ← hUd] at t1 t2
  simp only [Nat.cast_pow, Nat.cast_ofNat] at t1 t2
  rw [← hT1d] at t1 t2
  set T1 : ℝ := ((tT1 w : ℕ) : ℝ) with hT1r
  have hU0 : 0 ≤ U := by positivity
  have hUV : U ≤ V * V / 2 ^ 192 := u1
  have e1 : abs (T1 / 2 ^ 190 * c - b' ^ 2 / 2) ≤ c / 2 ^ 188 := by
    have hb' : b' ^ 2 / 2 = V * V / 2 ^ 192 * (c * 2 ^ 128) / 2 ^ 127 / 2 ^ 190 * c := by
      show ((tV0 w : ℝ) / 2 ^ 190 * c) ^ 2 / 2 = _; rw [← hVd]; ring
    rw [hb', ← sub_mul, abs_mul, abs_of_pos hc0]
    have hcc : c * 2 ^ 128 / 2 ^ 127 ≤ 1 := by
      have : c * 2 ^ 128 / 2 ^ 127 = c * 2 := by ring
      rw [this]; linarith only [hc1]
    have k1 : V * V / 2 ^ 192 * (c * 2 ^ 128) / 2 ^ 127 - U * (c * 2 ^ 128) / 2 ^ 127 ≤ 2 := by
      have : V * V / 2 ^ 192 * (c * 2 ^ 128) / 2 ^ 127 - U * (c * 2 ^ 128) / 2 ^ 127 =
          (V * V / 2 ^ 192 - U) * (c * 2 ^ 128 / 2 ^ 127) := by ring
      rw [this]
      have : V * V / 2 ^ 192 - U ≤ 1 := by linarith only [u2]
      have h2 : 0 ≤ V * V / 2 ^ 192 - U := by linarith only [hUV]
      nlinarith only [this, hcc, h2, hc0]
    have k2 : 0 ≤ V * V / 2 ^ 192 * (c * 2 ^ 128) / 2 ^ 127 - U * (c * 2 ^ 128) / 2 ^ 127 := by
      have : V * V / 2 ^ 192 * (c * 2 ^ 128) / 2 ^ 127 - U * (c * 2 ^ 128) / 2 ^ 127 =
          (V * V / 2 ^ 192 - U) * (c * 2 ^ 128 / 2 ^ 127) := by ring
      rw [this]; apply mul_nonneg (by linarith only [hUV]); positivity
    have k3 : |T1 / 2 ^ 190 - V * V / 2 ^ 192 * (c * 2 ^ 128) / 2 ^ 127 / 2 ^ 190| ≤ 3 / 2 ^ 190 := by
      rw [abs_le]; constructor
      · have : T1 / 2 ^ 190 - V * V / 2 ^ 192 * (c * 2 ^ 128) / 2 ^ 127 / 2 ^ 190 =
            (T1 - V * V / 2 ^ 192 * (c * 2 ^ 128) / 2 ^ 127) / 2 ^ 190 := by ring
        rw [this, le_div_iff₀ (by positivity)]; linarith only [t2, k1]
      · have : T1 / 2 ^ 190 - V * V / 2 ^ 192 * (c * 2 ^ 128) / 2 ^ 127 / 2 ^ 190 =
            (T1 - V * V / 2 ^ 192 * (c * 2 ^ 128) / 2 ^ 127) / 2 ^ 190 := by ring
        rw [this, div_le_iff₀ (by positivity)]; linarith only [t1, k2]
    calc |T1 / 2 ^ 190 - V * V / 2 ^ 192 * (c * 2 ^ 128) / 2 ^ 127 / 2 ^ 190| * c
        ≤ 3 / 2 ^ 190 * c := mul_le_mul_of_nonneg_right k3 hc0.le
      _ ≤ c / 2 ^ 188 := by linarith only [hc0]
  refine ⟨e1, ?_⟩
  have hTa : V * V * c / 2 ^ 191 - 3 ≤ T1 := by
    have e : U * (c * 2 ^ 128) / 2 ^ 127 = U * (2 * c) := by ring
    have : (V * V / 2 ^ 192 - 1) * (2 * c) ≤ U * (2 * c) :=
      mul_le_mul_of_nonneg_right u2.le (by positivity)
    have e2 : (V * V / 2 ^ 192 - 1) * (2 * c) = V * V * c / 2 ^ 191 - 2 * c := by ring
    linarith only [t2, e, this, e2, hc1]
  have hTb : T1 ≤ V * V * c / 2 ^ 191 := by
    have e : U * (c * 2 ^ 128) / 2 ^ 127 = U * (2 * c) := by ring
    have : U * (2 * c) ≤ V * V / 2 ^ 192 * (2 * c) := mul_le_mul_of_nonneg_right hUV (by positivity)
    have e2 : V * V / 2 ^ 192 * (2 * c) = V * V * c / 2 ^ 191 := by ring
    linarith only [t1, e, this, e2]
  -- `R`, `Q`, `K`, `T2`
  obtain ⟨r1, r2⟩ := fl_real (tV0 w * 2 ^ (arcE w - 895)) (2 ^ 128) (by positivity)
  rw [Nat.cast_mul, hP, ← hVd] at r1 r2
  simp only [Nat.cast_pow, Nat.cast_ofNat] at r1 r2
  have er : V * (c * 2 ^ 128) / 2 ^ 128 = V * c := by ring
  rw [er] at r1 r2
  set Rn := tV0 w * 2 ^ (arcE w - 895) / 2 ^ 128 with hRn
  obtain ⟨q1, q2⟩ := fl_real (tT1 w * Rn) (2 ^ 190) (by positivity)
  rw [Nat.cast_mul, ← hT1r] at q1 q2
  simp only [Nat.cast_pow, Nat.cast_ofNat] at q1 q2
  set Qn := tT1 w * Rn / 2 ^ 190 with hQn
  obtain ⟨k1, k2⟩ := fl_real (2 ^ 64) 3 (by norm_num)
  simp only [Nat.cast_pow, Nat.cast_ofNat] at k1 k2
  obtain ⟨z1, z2⟩ := fl_real (Qn * (2 ^ 64 / 3)) (2 ^ 64) (by positivity)
  rw [Nat.cast_mul] at z1 z2
  simp only [Nat.cast_pow, Nat.cast_ofNat] at z1 z2
  have hT2 : (tT2 w : ℝ) = ((Qn * (2 ^ 64 / 3) / 2 ^ 64 : ℕ) : ℝ) := rfl
  rw [hT2]
  exact t2_chain hV0 hV1 hc0 hc1 hTa hTb r2 r1 (by positivity) q2 q1 k2 k1 z2 z1

/-- The sum `V0 ± T1 + T2` against `|2^x - 1|`, on reals. -/
theorem t2_final {b b' c τ1 τ2 Y σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hc0 : 0 < c) (hc1 : c ≤ 1 / 2 ^ 54)
    (hb0 : 0.69 * c ≤ b) (hb1 : b ≤ 1.39 * c) (hbb : |b' - b| ≤ c / 2 ^ 189)
    (hτ1 : |τ1 - b' ^ 2 / 2| ≤ c / 2 ^ 188) (hτ2 : |τ2 - b' ^ 3 / 6| ≤ c / 2 ^ 150)
    (hY : |Y - (b + σ * (b ^ 2 / 2) + b ^ 3 / 6)| ≤ b ^ 4 / 18) :
    b / 2 ≤ Y ∧ |(b' + σ * τ1 + τ2) - Y| ≤ Y / 2 ^ 118 := by
  have hσa : |σ| = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hb : 0 < b := by linarith only [hb0, hc0]
  have hbs : b ≤ 1 / 2 ^ 53 := by linarith only [hb1, hc1]
  have hb2 : b ^ 2 ≤ b / 2 ^ 53 := by rw [sq]; exact mul_le_mul_of_nonneg_left hbs hb.le |>.trans_eq (by ring)
  have hb3 : b ^ 3 ≤ b / 2 ^ 106 := by
    have : b ^ 3 = b ^ 2 * b := by ring
    rw [this]; nlinarith only [hb2, hbs, hb, sq_nonneg b]
  have hb4 : b ^ 4 ≤ b / 2 ^ 159 := by
    have : b ^ 4 = b ^ 3 * b := by ring
    rw [this]; nlinarith only [hb3, hbs, hb, pow_pos hb 3]
  have hYl : b / 2 ≤ Y := by
    have h1 := (abs_le.1 hY).1
    have h2 : -(b ^ 2 / 2) ≤ σ * (b ^ 2 / 2) := by
      rcases hσ with h | h <;> rw [h] <;> nlinarith only [sq_nonneg b]
    nlinarith only [h1, h2, hb2, hb3, hb4, pow_pos hb 3]
  refine ⟨hYl, ?_⟩
  have hb'1 : |b'| ≤ 2 * c := by
    have := abs_sub_abs_le_abs_sub b' b; rw [abs_of_pos hb] at this
    linarith only [this, hbb, hb1, hc0]
  have hd2 : |b' ^ 2 - b ^ 2| ≤ c / 2 ^ 180 := by
    have e : b' ^ 2 - b ^ 2 = (b' - b) * (b' + b) := by ring
    rw [e, abs_mul]
    have : |b' + b| ≤ 4 * c := by
      have := abs_add_le b' b; rw [abs_of_pos hb] at this; linarith only [this, hb'1, hb1, hc0]
    calc |b' - b| * |b' + b| ≤ c / 2 ^ 189 * (4 * c) := mul_le_mul hbb this (abs_nonneg _) (by positivity)
      _ ≤ c / 2 ^ 180 := by nlinarith only [hc0, hc1]
  have hd3 : |b' ^ 3 - b ^ 3| ≤ c / 2 ^ 180 := by
    have e : b' ^ 3 - b ^ 3 = (b' - b) * (b' ^ 2 + b' * b + b ^ 2) := by ring
    rw [e, abs_mul]
    have : |b' ^ 2 + b' * b + b ^ 2| ≤ 12 * c ^ 2 := by
      have h1 : |b' ^ 2| ≤ 4 * c ^ 2 := by
        rw [abs_pow]; nlinarith only [hb'1, abs_nonneg b']
      have h2 : |b' * b| ≤ 4 * c ^ 2 := by
        rw [abs_mul, abs_of_pos hb]; nlinarith only [hb'1, hb1, abs_nonneg b', hb]
      have h3 : |b ^ 2| ≤ 4 * c ^ 2 := by
        rw [abs_of_nonneg (sq_nonneg b)]; nlinarith only [hb1, hb]
      have := abs_add_le (b' ^ 2 + b' * b) (b ^ 2)
      have := abs_add_le (b' ^ 2) (b' * b)
      linarith only [h1, h2, h3, ‹|b' ^ 2 + b' * b + b ^ 2| ≤ _›, ‹|b' ^ 2 + b' * b| ≤ _›]
    have hcc : 12 * c ^ 2 ≤ 1 := by nlinarith only [hc0, hc1]
    calc |b' - b| * |b' ^ 2 + b' * b + b ^ 2| ≤ c / 2 ^ 189 * 1 :=
          mul_le_mul hbb (this.trans hcc) (abs_nonneg _) (by positivity)
      _ ≤ c / 2 ^ 180 := by linarith only [hc0]
  have e : (b' + σ * τ1 + τ2) - Y = (b' - b) + σ * (τ1 - b' ^ 2 / 2) + σ * ((b' ^ 2 - b ^ 2) / 2) +
      (τ2 - b' ^ 3 / 6) + (b' ^ 3 - b ^ 3) / 6 - (Y - (b + σ * (b ^ 2 / 2) + b ^ 3 / 6)) := by ring
  rw [e]
  have a1 : |σ * (τ1 - b' ^ 2 / 2)| ≤ c / 2 ^ 188 := by rw [abs_mul, hσa, one_mul]; exact hτ1
  have a2 : |σ * ((b' ^ 2 - b ^ 2) / 2)| ≤ c / 2 ^ 180 := by
    rw [abs_mul, hσa, one_mul, abs_div, abs_two]; linarith only [hd2, abs_nonneg (b' ^ 2 - b ^ 2)]
  have a3 : |(b' ^ 3 - b ^ 3) / 6| ≤ c / 2 ^ 180 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]; linarith only [hd3, abs_nonneg (b' ^ 3 - b ^ 3)]
  have t1 := abs_sub ((b' - b) + σ * (τ1 - b' ^ 2 / 2) + σ * ((b' ^ 2 - b ^ 2) / 2) +
      (τ2 - b' ^ 3 / 6) + (b' ^ 3 - b ^ 3) / 6) (Y - (b + σ * (b ^ 2 / 2) + b ^ 3 / 6))
  have t2 := abs_add_le ((b' - b) + σ * (τ1 - b' ^ 2 / 2) + σ * ((b' ^ 2 - b ^ 2) / 2) +
      (τ2 - b' ^ 3 / 6)) ((b' ^ 3 - b ^ 3) / 6)
  have t3 := abs_add_le ((b' - b) + σ * (τ1 - b' ^ 2 / 2) + σ * ((b' ^ 2 - b ^ 2) / 2)) (τ2 - b' ^ 3 / 6)
  have t4 := abs_add_le ((b' - b) + σ * (τ1 - b' ^ 2 / 2)) (σ * ((b' ^ 2 - b ^ 2) / 2))
  have t5 := abs_add_le (b' - b) (σ * (τ1 - b' ^ 2 / 2))
  have S : |(b' - b) + σ * (τ1 - b' ^ 2 / 2) + σ * ((b' ^ 2 - b ^ 2) / 2) +
      (τ2 - b' ^ 3 / 6) + (b' ^ 3 - b ^ 3) / 6 - (Y - (b + σ * (b ^ 2 / 2) + b ^ 3 / 6))| ≤
      c / 2 ^ 149 + b ^ 4 / 18 := by
    linarith only [t1, t2, t3, t4, t5, hbb, a1, a2, a3, hτ2, hY, hc0]
  have hcb : c ≤ b * 2 := by linarith only [hb0, hc0]
  linarith only [S, hb4, hcb, hYl, hb]

/-- `|2^X - 1|` to the third order in `b = |X|·log 2`. -/
theorem y_taylor {X : ℝ} (h : |X| ≤ 1) :
    |(|(2 : ℝ) ^ X - 1|) - (|X| * Real.log 2 + (if X < 0 then -1 else 1) * ((|X| * Real.log 2) ^ 2 / 2) +
      (|X| * Real.log 2) ^ 3 / 6)| ≤ (|X| * Real.log 2) ^ 4 / 18 := by
  have hl0 := Real.log_two_gt_d9
  have hl1 := Real.log_two_lt_d9
  obtain ⟨-, hs⟩ := y_close h
  have e : (2 : ℝ) ^ X = Real.exp (Real.log 2 * X) := Real.rpow_def_of_pos (by norm_num) X
  have hz : |Real.log 2 * X| ≤ 1 := by
    rw [abs_mul, abs_of_pos (by linarith only [hl0])]; nlinarith only [h, hl1, abs_nonneg X]
  have ht := taylor3 hz
  rw [← e] at ht
  rw [← hs]
  have hz4 : |Real.log 2 * X| ^ 4 = (|X| * Real.log 2) ^ 4 := by
    rw [abs_mul, abs_of_pos (by linarith only [hl0])]; ring
  rw [hz4] at ht
  rcases lt_or_ge X 0 with hn | hp
  · rw [ite_eq_left hn, abs_of_neg hn]
    rw [abs_of_neg hn] at ht
    have : -1 * ((2 : ℝ) ^ X - 1) - (-X * Real.log 2 + -1 * ((-X * Real.log 2) ^ 2 / 2) +
        (-X * Real.log 2) ^ 3 / 6) = -((2 : ℝ) ^ X - 1 - (Real.log 2 * X + (Real.log 2 * X) ^ 2 / 2 +
        (Real.log 2 * X) ^ 3 / 6)) := by ring
    rw [this, abs_neg]; exact ht
  · rw [ite_eq_right (not_lt.2 hp), abs_of_nonneg hp]
    rw [abs_of_nonneg hp] at ht
    have : 1 * ((2 : ℝ) ^ X - 1) - (X * Real.log 2 + 1 * ((X * Real.log 2) ^ 2 / 2) +
        (X * Real.log 2) ^ 3 / 6) = (2 : ℝ) ^ X - 1 - (Real.log 2 * X + (Real.log 2 * X) ^ 2 / 2 +
        (Real.log 2 * X) ^ 3 / 6) := by ring
    rw [this]; exact ht

set_option maxHeartbeats 800000 in
/-- **The value on `2^-128 ≤ |x| < 2^-53`**: `V/2^190·2^(e-1023)` within `2^-118·|2^x - 1|` of
`|2^x - 1|`, and the sign. -/
theorem accT2_val {x : Binary64} (hx : Fin64 x)
    (ha0 : 0x37f0000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (ha1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 970 * 2 ^ 52) :
    895 ≤ arcE (ExecFloat.Binary.toNatBits x) ∧ arcE (ExecFloat.Binary.toNatBits x) ≤ 969 ∧
      2 ^ 189 ≤ tV2 (ExecFloat.Binary.toNatBits x) ∧ tV2 (ExecFloat.Binary.toNatBits x) < 2 ^ 192 ∧
      (if arcS (ExecFloat.Binary.toNatBits x) then -1 else 1) * ((2 : ℝ) ^ val x - 1) =
        |(2 : ℝ) ^ val x - 1| ∧ |val x| ≤ 1 ∧
      abs ((tV2 (ExecFloat.Binary.toNatBits x) : ℝ) / 2 ^ 190 *
          2 ^ ((arcE (ExecFloat.Binary.toNatBits x) : ℤ) - 1023) - |(2 : ℝ) ^ val x - 1|) ≤
        |(2 : ℝ) ^ val x - 1| / 2 ^ 118 := by
  have hl0 := Real.log_two_gt_d9
  have hl1 := Real.log_two_lt_d9
  set W := ExecFloat.Binary.toNatBits x with hWd
  have hW := toNatBits_lt64 x
  obtain ⟨ht, hsg⟩ := tiny_word hx (by omega)
  rw [← hWd] at ht hsg
  have hE1 : 895 ≤ arcE W := by unfold arcE; omega
  have hE2 : arcE W ≤ 969 := by unfold arcE; omega
  obtain ⟨hτ1, hτ2⟩ := tT_real hE1 hE2
  set c : ℝ := (2 : ℝ) ^ ((arcE W : ℤ) - 1023) with hcd
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 / 2 ^ 54 := by
    rw [hcd, show (1 : ℝ) / 2 ^ 54 = 2 ^ (-54 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hM1 : (2 : ℝ) ^ 52 ≤ arcM W := by exact_mod_cast (show 2 ^ 52 ≤ arcM W by unfold arcM; omega)
  have hM2 : (arcM W : ℝ) < 2 ^ 53 := by exact_mod_cast Mathri.Atan.arcM_lt W
  set yh : ℝ := (arcM W : ℝ) * Real.log 2 / 2 ^ 52 with hyhd
  have hyh0 : 0.69 ≤ yh := by
    rw [hyhd, le_div_iff₀ (by positivity)]; nlinarith only [hM1, hl0]
  have hyh1 : yh ≤ 1.39 := by
    rw [hyhd, div_le_iff₀ (by positivity)]; nlinarith only [hM2, hl1, hM1]
  set b := |val x| * Real.log 2 with hbd
  have hb : b = yh * c := by rw [hbd, ht, hyhd]; ring
  have hX1 : |val x| ≤ 1 := by
    rw [ht]; nlinarith only [hc1, hM2, hc0, show (0 : ℝ) ≤ (arcM W : ℝ) / 2 ^ 52 by positivity]
  have hY := y_taylor hX1
  obtain ⟨-, hsy⟩ := y_close hX1
  rw [← hbd] at hY
  set y := (2 : ℝ) ^ val x - 1 with hyd
  obtain ⟨v1, v2⟩ := tV0_real W
  rw [← hyhd] at v1 v2
  have hbb : |(tV0 W : ℝ) / 2 ^ 190 * c - b| ≤ c / 2 ^ 189 := by
    have e0 : |(tV0 W : ℝ) / 2 ^ 190 - yh| ≤ 1 / 2 ^ 189 :=
      abs_le.2 ⟨by linarith only [v2], by linarith only [v1]⟩
    rw [hb, ← sub_mul, abs_mul, abs_of_pos hc0]
    calc |(tV0 W : ℝ) / 2 ^ 190 - yh| * c ≤ 1 / 2 ^ 189 * c := mul_le_mul_of_nonneg_right e0 hc0.le
      _ = c / 2 ^ 189 := by ring
  set σ : ℝ := if val x < 0 then -1 else 1 with hσd
  have hσ : σ = 1 ∨ σ = -1 := by rw [hσd]; split_ifs <;> simp
  obtain ⟨hYl, hfin⟩ := t2_final hσ hc0 hc1 (by rw [hb]; nlinarith only [hyh0, hc0])
    (by rw [hb]; nlinarith only [hyh1, hc0]) hbb hτ1 hτ2 hY
  -- `V = V0 ± T1 + T2`
  have hV0b : (2 : ℝ) ^ 189 * 1.3 ≤ tV0 W := by
    have : (0.65 : ℝ) ≤ (tV0 W : ℝ) / 2 ^ 190 := by linarith only [v2, hyh0]
    rw [le_div_iff₀ (by positivity)] at this; linarith only [this]
  have hT1b : (tT1 W : ℝ) < 2 ^ 138 := by exact_mod_cast tT1_lt (by omega : arcE W < 970)
  have hT2b : (tT2 W : ℝ) < 2 ^ 86 := by exact_mod_cast tT2_lt (by omega : arcE W < 970)
  have hT1n : tT1 W ≤ tV0 W := by
    have : (tT1 W : ℝ) ≤ tV0 W := by linarith only [hT1b, hV0b]
    exact_mod_cast this
  have hV : (tV2 W : ℝ) = tV0 W + σ * tT1 W + tT2 W := by
    unfold tV2
    by_cases hs : arcS W = true
    · have : σ = -1 := by rw [← hsg, ite_eq_left hs]
      rw [ite_eq_left hs, this, Nat.cast_sub (by omega), Nat.cast_add]; ring
    · have : σ = 1 := by rw [← hsg, ite_eq_right hs]
      rw [ite_eq_right hs, this, Nat.cast_add, Nat.cast_add]; ring
  have hvw : abs ((tV2 W : ℝ) / 2 ^ 190 * c - |y|) ≤ |y| / 2 ^ 118 := by
    rw [hV, show ((tV0 W : ℝ) + σ * tT1 W + tT2 W) / 2 ^ 190 * c =
      (tV0 W : ℝ) / 2 ^ 190 * c + σ * ((tT1 W : ℝ) / 2 ^ 190 * c) + (tT2 W : ℝ) / 2 ^ 190 * c by ring]
    exact hfin
  have hV1 : 2 ^ 189 ≤ tV2 W := by
    have : (2 : ℝ) ^ 189 ≤ tV2 W := by
      rw [hV]; rcases hσ with h | h <;> rw [h] <;>
        nlinarith only [hV0b, hT1b, hT2b, show (0 : ℝ) ≤ tT1 W by positivity,
          show (0 : ℝ) ≤ tT2 W by positivity]
    exact_mod_cast this
  have hV2 : tV2 W < 2 ^ 192 := by
    have : (tV2 W : ℝ) < 2 ^ 192 := by
      have := tV0_lt W
      have h3 : (tV0 W : ℝ) < 2 ^ 191 := by exact_mod_cast this
      rw [hV]; rcases hσ with h | h <;> rw [h] <;>
        nlinarith only [h3, hT1b, hT2b, show (0 : ℝ) ≤ tT1 W by positivity,
          show (0 : ℝ) ≤ tT2 W by positivity]
    exact_mod_cast this
  have hs : (if arcS W then -1 else 1) * y = |y| := by rw [hsg]; exact hsy
  exact ⟨hE1, hE2, hV1, hV2, hs, hX1, hvw⟩

/-- **`2^-128 ≤ |x| < 2^-53`**. -/
theorem accT2_spec {x : Binary64} (hx : Fin64 x)
    (ha0 : 0x37f0000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (ha1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 970 * 2 ^ 52) :
    Fin64 (accTF (wordOf x)) ∧ val (accTF (wordOf x)) = Model.roundAt fmt ((2 : ℝ) ^ val x - 1) := by
  obtain ⟨hE1, hE2, hV1, hV2, hs, hX1, hvw⟩ := accT2_val hx ha0 ha1
  set W := ExecFloat.Binary.toNatBits x with hWd
  have hW := toNatBits_lt64 x
  have htmd := e2_tmd hx (by have := neg_abs_le (val x); linarith only [this, hX1])
    (by have := le_abs_self (val x); linarith only [this, hX1])
    (by intro h; rw [h] at hX1; norm_num at hX1)
  obtain ⟨hk, fo, vo⟩ := tOut_spec (s := arcS W) hV1 hV2 (by omega) (by omega) hs htmd hvw
  have hok : T2OK W := ⟨⟨hW, le_trans (by norm_num) hV1, hV2, hk⟩, by omega⟩
  rw [show wordOf x = ow W from rfl, accTF_eval2 hok ha0]
  exact ⟨fo, vo⟩

set_option maxHeartbeats 400000 in
/-- **Rounding half up gives `RN`** on the grid of `2^-1074`, for `z = N·2^-1202` within `2^-123·s`
of `s` on either side (a two-sided copy of `Mathri.Sinh.rn_of_halfUp123` at `e = -1074`, `k = 128`). -/
theorem rn_halfUp_sub {s : ℝ} {N Q : ℕ} (hs0 : 0 < s)
    (hz : |(N : ℝ) * 2 ^ ((-1074 : ℤ) - 128) - s| ≤ s / 2 ^ 123)
    (hQ : Q = (N + 2 ^ 127) / 2 ^ 128) (hQ53 : Q ≤ 2 ^ 53) (hsg : s < 2 ^ ((-1074 : ℤ) + 54))
    (htmd : Model.roundAt fmt (s - s / 2 ^ 118) = Model.roundAt fmt (s + s / 2 ^ 118)) :
    Model.roundAt fmt s = (Q : ℝ) * 2 ^ (-1074 : ℤ) := by
  set e : ℤ := -1074 with hed
  set k : ℕ := 128 with hkd
  set z := (N : ℝ) * 2 ^ (e - k) with hzd
  have hzz : (N : ℝ) * 2 ^ (e - 128) = z := by rw [hzd, hkd]; norm_num
  rw [hzz] at hz
  set g : ℝ := 2 ^ e with hg
  have hg0 : 0 < g := by positivity
  clear_value g z
  have hq1 : Q * 2 ^ k ≤ N + 2 ^ (k - 1) := by rw [hQ]; exact Nat.div_mul_le_self _ _
  have hq2 : N + 2 ^ (k - 1) < (Q + 1) * 2 ^ k := by
    rw [hQ, add_mul, one_mul]; exact Nat.lt_div_mul_add (by positivity)
  have hkk : (2 : ℝ) ^ (k - 1) * 2 = 2 ^ k := by rw [← pow_succ]; congr 1
  have hc : (2 : ℝ) ^ (e - k) * 2 ^ k = g := by
    rw [hg, ← zpow_natCast, ← zpow_add₀ (by norm_num), sub_add_cancel]
  have hc0 : (0 : ℝ) < 2 ^ (e - k) := by positivity
  have hq1' : (Q : ℝ) * 2 ^ k ≤ N + 2 ^ (k - 1) := by exact_mod_cast hq1
  have hq2' : (N : ℝ) + 2 ^ (k - 1) < (Q + 1) * 2 ^ k := by exact_mod_cast hq2
  have hd1 : (Q : ℝ) * g - g / 2 ≤ z := by
    have := mul_le_mul_of_nonneg_left hq1' hc0.le
    have e1 : (2 : ℝ) ^ (e - k) * ((Q : ℝ) * 2 ^ k) = Q * g := by rw [← hc]; ring
    have e2 : (2 : ℝ) ^ (e - k) * ((N : ℝ) + 2 ^ (k - 1)) = z + g / 2 := by rw [← hc, ← hkk, hzd]; ring
    rw [e1, e2] at this; linarith only [this]
  have hd2 : z < (Q : ℝ) * g + g / 2 := by
    have := mul_lt_mul_of_pos_left hq2' hc0
    have e1 : (2 : ℝ) ^ (e - k) * (((Q : ℝ) + 1) * 2 ^ k) = Q * g + g := by rw [← hc]; ring
    have e2 : (2 : ℝ) ^ (e - k) * ((N : ℝ) + 2 ^ (k - 1)) = z + g / 2 := by rw [← hc, ← hkk, hzd]; ring
    rw [e1, e2] at this; linarith only [this]
  have hsg' : s / 2 ^ 120 < g := by
    have : (2 : ℝ) ^ (e + 54) = g * 2 ^ 54 := by rw [hg, zpow_add₀ (by norm_num)]; norm_num
    rw [div_lt_iff₀ (by positivity)]
    linarith only [hsg, this, hg0]
  have hb0 : 0 < s / 2 ^ 120 := by positivity
  obtain ⟨y, hy1, hy2⟩ : ∃ y : ℝ, |y - Q * g| < g / 2 ∧ |y - s| ≤ s / 2 ^ 118 := by
    have hB1 : s / 2 ^ 123 ≤ s / 2 ^ 120 := div_le_div_of_nonneg_left hs0.le (by positivity) (by norm_num)
    have hB2 : s / 2 ^ 120 + s / 2 ^ 120 ≤ s / 2 ^ 118 := by
      have : s / 2 ^ 120 + s / 2 ^ 120 = s / 2 ^ 119 := by ring
      rw [this]; exact div_le_div_of_nonneg_left hs0.le (by positivity) (by norm_num)
    have hz' := abs_le.1 hz
    by_cases ht : z = Q * g - g / 2
    · refine ⟨z + s / 2 ^ 120, ?_, ?_⟩
      · rw [abs_lt]; constructor <;> linarith only [ht, hb0, hsg']
      · rw [abs_le]; constructor <;> linarith only [hz'.1, hz'.2, hB1, hB2, hb0]
    · refine ⟨z, ?_, ?_⟩
      · rw [abs_lt]; constructor
        · exact lt_of_le_of_ne (by linarith only [hd1]) (fun h => ht (by linarith only [h]))
        · linarith only [hd2]
      · rw [abs_le]; constructor <;> linarith only [hz'.1, hz'.2, hB1, hB2, hb0]
  have hrs := round_eq_of_tmd64 (by positivity) htmd hy2
  rw [← hrs]
  obtain ⟨n, hn⟩ := Mathri.Exp2.roundAt_mul_of_step (y := y) (le_refl e) (Or.inl rfl)
  have hgrid : OnGrid ((Q : ℝ) * g) := by
    have := onGrid_of_int_le (Q : ℤ) e (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hQ53)
      (le_refl _)
    rw [hg]; simpa using this
  have hnear := round_nearest hgrid y
  rw [← hg] at hn
  rw [hn] at hnear ⊢
  have hlt : |((n - Q : ℤ) : ℝ)| * g < 1 * g := by
    rw [← abs_of_pos hg0, ← abs_mul, abs_of_pos hg0]
    have e3 : ((n - Q : ℤ) : ℝ) * g = n * g - Q * g := by push_cast; ring
    rw [e3]
    have h4 := abs_sub_le ((n : ℝ) * g) y (Q * g)
    have h5 : |(Q : ℝ) * g - y| = |y - Q * g| := abs_sub_comm _ _
    linarith only [hnear, h4, hy1, h5]
  have h1 : |((n - Q : ℤ) : ℝ)| < 1 := lt_of_mul_lt_mul_right hlt hg0.le
  rw [← Int.cast_abs] at h1
  have h2 : |n - (Q : ℤ)| < 1 := by exact_mod_cast h1
  have h3 : n = Q := by rw [abs_lt] at h2; omega
  rw [h3]
  push_cast
  ring

/-- A word of magnitude at most `2^53` is `±(its magnitude)·2^-1074`. -/
theorem small_word (x : Binary64) (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≤ 2 ^ 53) :
    Fin64 x ∧ val x = (if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 1 else -1) *
      (((ExecFloat.Binary.toNatBits x % 2 ^ 63 : ℕ) : ℝ) * 2 ^ (-1074 : ℤ)) := by
  set W := ExecFloat.Binary.toNatBits x with hWd
  have hW := toNatBits_lt64 x
  rw [← hWd] at hW
  have hfin : Fin64 x := by unfold Fin64; rw [fin_iff_word64, ← hWd]; omega
  refine ⟨hfin, ?_⟩
  by_cases h52 : W % 2 ^ 63 < 2 ^ 52
  · rw [val_of_word_sub x (by rw [← hWd]; omega), ← hWd]
    have e1 : W % 2 ^ 52 = W % 2 ^ 63 := by omega
    rw [e1]
    by_cases hp : W < 2 ^ 63
    · rw [ite_eq_left hp, ite_eq_right (by omega)]; ring
    · rw [ite_eq_right hp, ite_eq_left (by omega)]; ring
  · have vw := val_word hfin (by rw [← hWd]; omega)
    rw [← hWd] at vw
    rw [vw]
    congr 1
    unfold wordAbs
    rw [Nat.mod_mod_of_dvd _ (by norm_num : 2 ^ 52 ∣ 2 ^ 63)]
    rcases (by omega : W % 2 ^ 63 / 2 ^ 52 = 1 ∧ 2 ^ 52 + W % 2 ^ 52 = W % 2 ^ 63 ∨
        W % 2 ^ 63 = 2 ^ 53 ∧ W % 2 ^ 52 = 0) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; norm_num
    · rw [h1, h2]; norm_num

/-- `⌊⌊N/2^127⌋ + 1⌋/2 = ⌊(N + 2^127)/2^128⌋`. -/
theorem halfUp_nat (N : ℕ) : (N / 2 ^ 127 + 1) / 2 = (N + 2 ^ 127) / 2 ^ 128 := by
  rw [← Nat.add_div_right _ (by positivity : 0 < 2 ^ 127), Nat.div_div_eq_div_mul]; norm_num

/-- `⌊log 2·2^128⌋` within `2` of `log 2·2^128`. -/
theorem wL128_real : (wL128 : ℝ) ≤ Real.log 2 * 2 ^ 128 ∧ Real.log 2 * 2 ^ 128 < wL128 + 2 := by
  obtain ⟨hL1, hL2⟩ := Mathri.Real.ln2_256
  have n1 : wL128 * 2 ^ 128 ≤ Mathri.Real.ln2N256 := Nat.div_mul_le_self _ _
  have n2 : Mathri.Real.ln2N256 < (wL128 + 1) * 2 ^ 128 := by
    rw [add_mul, one_mul]; exact Nat.lt_div_mul_add (by positivity)
  have r1 : (wL128 : ℝ) * 2 ^ 128 ≤ Mathri.Real.ln2N256 := by exact_mod_cast n1
  have r2 : (Mathri.Real.ln2N256 : ℝ) + 1 ≤ ((wL128 : ℝ) + 1) * 2 ^ 128 := by exact_mod_cast n2
  constructor <;> nlinarith only [hL1, hL2, r1, r2]

set_option maxHeartbeats 800000 in
/-- **The value on `0 < |x| < 2^-1021`**: `A·⌊log 2·2^128⌋·2^-1202` within `2^-123·|2^x - 1|` of
`|2^x - 1|` (`A` the magnitude of the word), and the sign. -/
theorem accT0_val {x : Binary64} (_hx : Fin64 x) (ha0 : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 0)
    (ha1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 53) :
    0 < |(2 : ℝ) ^ val x - 1| ∧
      abs (((ExecFloat.Binary.toNatBits x % 2 ^ 63 * wL128 : ℕ) : ℝ) * 2 ^ ((-1074 : ℤ) - 128) -
        |(2 : ℝ) ^ val x - 1|) ≤ |(2 : ℝ) ^ val x - 1| / 2 ^ 123 ∧
      |(2 : ℝ) ^ val x - 1| < 2 ^ ((-1074 : ℤ) + 54) ∧ |val x| ≤ 1 ∧
      (if val x < 0 then -1 else 1) * ((2 : ℝ) ^ val x - 1) = |(2 : ℝ) ^ val x - 1| ∧
      (ExecFloat.Binary.toNatBits x < 2 ^ 63 → 0 < val x) ∧
      (¬ ExecFloat.Binary.toNatBits x < 2 ^ 63 → val x < 0) := by
  have hl0 := Real.log_two_gt_d9
  have hl1 := Real.log_two_lt_d9
  set W := ExecFloat.Binary.toNatBits x with hWd
  have hW := toNatBits_lt64 x
  rw [← hWd] at hW
  set A := W % 2 ^ 63 with hAd
  have hA53 : W % 2 ^ 53 = A := by omega
  obtain ⟨-, vx⟩ := small_word x (by rw [← hWd]; omega)
  rw [← hWd] at vx
  set u : ℝ := (A : ℝ) * 2 ^ (-1074 : ℤ) with hud
  have hu0 : 0 < u := by
    have : (0 : ℝ) < A := by exact_mod_cast Nat.pos_of_ne_zero ha0
    positivity
  have hu1 : u ≤ 1 / 2 ^ 1021 := by
    have : (A : ℝ) ≤ 2 ^ 53 := by exact_mod_cast ha1.le
    rw [hud]; calc (A : ℝ) * 2 ^ (-1074 : ℤ) ≤ 2 ^ 53 * 2 ^ (-1074 : ℤ) := by gcongr
      _ ≤ 1 / 2 ^ 1021 := by norm_num
  have hax : |val x| = u := by
    rw [vx]; split_ifs <;> simp [abs_of_pos hu0]
  have hX1 : |val x| ≤ 1 := by rw [hax]; linarith only [hu1]
  obtain ⟨hyc, hsy⟩ := y_close hX1
  rw [hax] at hyc
  set y := (2 : ℝ) ^ val x - 1 with hyd
  set b := u * Real.log 2 with hbd
  have hb0 : 0 < b := by positivity
  have hb1 : b ≤ 0.7 / 2 ^ 1021 := by nlinarith only [hu1, hu0, hl1]
  have hbb : b ^ 2 ≤ b / 2 ^ 1020 := by rw [sq]; nlinarith only [hb1, hb0]
  set sy := |y| with hsyd
  have hsl : b / 2 ≤ sy := by have := (abs_le.1 hyc).1; nlinarith only [this, hbb, hb0]
  have hsh : sy ≤ 2 * b := by have := (abs_le.1 hyc).2; nlinarith only [this, hbb, hb0]
  have hs0 : 0 < sy := by linarith only [hsl, hb0]
  -- `z = A·L·2^-1202`
  set N := A * wL128 with hNd
  obtain ⟨w1, w2⟩ := wL128_real
  have hz : |(N : ℝ) * 2 ^ ((-1074 : ℤ) - 128) - sy| ≤ sy / 2 ^ 123 := by
    have e : (N : ℝ) * 2 ^ ((-1074 : ℤ) - 128) = u * ((wL128 : ℝ) / 2 ^ 128) := by
      have h2 : (2 : ℝ) ^ ((-1074 : ℤ) - 128) = 2 ^ (-1074 : ℤ) / 2 ^ 128 := by
        rw [zpow_sub₀ (by norm_num)]; norm_num
      rw [h2, hNd, hud]; push_cast; ring
    rw [e]
    have d1 : |u * ((wL128 : ℝ) / 2 ^ 128) - b| ≤ u * (2 / 2 ^ 128) := by
      rw [hbd, ← mul_sub, abs_mul, abs_of_pos hu0]
      apply mul_le_mul_of_nonneg_left _ hu0.le
      rw [abs_le]; constructor
      · have : Real.log 2 < (wL128 : ℝ) / 2 ^ 128 + 2 / 2 ^ 128 := by
          rw [← add_div, lt_div_iff₀ (by positivity)]; linarith only [w2]
        linarith only [this]
      · have : (wL128 : ℝ) / 2 ^ 128 ≤ Real.log 2 := by
          rw [div_le_iff₀ (by positivity)]; linarith only [w1]
        linarith only [this]
    have d2 : u * (2 / 2 ^ 128) ≤ b / 2 ^ 126 := by rw [hbd]; nlinarith only [hu0, hl0]
    have := abs_sub_le (u * ((wL128 : ℝ) / 2 ^ 128)) b sy
    have h3 : |b - sy| ≤ b / 2 ^ 1020 := by rw [abs_sub_comm]; linarith only [hyc, hbb]
    linarith only [this, d1, d2, h3, hsl, hb0]
  have hsg : sy < 2 ^ ((-1074 : ℤ) + 54) := by
    have : (2 : ℝ) ^ ((-1074 : ℤ) + 54) = 2 / 2 ^ 1021 := by norm_num
    rw [this]; linarith only [hsh, hb1]
  refine ⟨hs0, hz, hsg, hX1, hsy, fun hp => ?_, fun hp => ?_⟩
  · rw [vx, ite_eq_left hp]; linarith only [hu0]
  · rw [vx, ite_eq_right hp]; linarith only [hu0]

set_option maxHeartbeats 800000 in
/-- **`0 < |x| < 2^-1021`**: the result is `|x|·log 2` rounded half up on the grid of `2^-1074`. -/
theorem accT0_spec {x : Binary64} (hx : Fin64 x) (ha0 : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 0)
    (ha1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 53) :
    Fin64 (accTF (wordOf x)) ∧ val (accTF (wordOf x)) = Model.roundAt fmt ((2 : ℝ) ^ val x - 1) := by
  obtain ⟨hs0, hz, hsg, hX1, hsy, hpos, hneg⟩ := accT0_val hx ha0 ha1
  set W := ExecFloat.Binary.toNatBits x with hWd
  have hW := toNatBits_lt64 x
  rw [← hWd] at hW
  set A := W % 2 ^ 63 with hAd
  have hA53 : W % 2 ^ 53 = A := by omega
  set y := (2 : ℝ) ^ val x - 1 with hyd
  set sy := |y| with hsyd
  set N := A * wL128 with hNd
  have hQ53 : (N + 2 ^ 127) / 2 ^ 128 ≤ 2 ^ 53 := by
    apply Nat.div_le_of_le_mul
    have : N ≤ (2 ^ 53 - 1) * (2 ^ 128 - 1) := Nat.mul_le_mul (by omega) (by
      have := wL128_lt; omega)
    norm_num at this ⊢; omega
  -- the tmd property at `|y|`, and the sign
  have htmd0 := e2_tmd hx (by have := neg_abs_le (val x); linarith only [this, hX1])
    (by have := le_abs_self (val x); linarith only [this, hX1])
    (by intro h; rw [h] at hX1; norm_num at hX1)
  rw [← hyd, ← hsyd] at htmd0
  set σ : ℝ := if val x < 0 then -1 else 1 with hσd
  have hσ2 : σ * σ = 1 := by rw [hσd]; split_ifs <;> norm_num
  have hyσ : y = σ * sy := by
    calc y = (σ * σ) * y := by rw [hσ2, one_mul]
      _ = σ * (σ * y) := by ring
      _ = σ * sy := by rw [hsy]
  have hR : ∀ t, Model.roundAt fmt (σ * t) = σ * Model.roundAt fmt t := by
    intro t; rw [hσd]; split_ifs
    · rw [neg_one_mul, neg_one_mul, Model.roundAt_neg_nearest]
    · rw [one_mul, one_mul]
  have htmd : Model.roundAt fmt (sy - sy / 2 ^ 118) = Model.roundAt fmt (sy + sy / 2 ^ 118) := by
    have e1 : y - sy / 2 ^ 118 = σ * (sy - σ * (sy / 2 ^ 118)) := by
      rw [hyσ]; linear_combination (sy / 2 ^ 118) * hσ2
    have e2 : y + sy / 2 ^ 118 = σ * (sy + σ * (sy / 2 ^ 118)) := by
      rw [hyσ]; linear_combination (-(sy / 2 ^ 118)) * hσ2
    rw [e1, e2, hR, hR] at htmd0
    have hσ0 : σ ≠ 0 := by intro h; rw [h] at hσ2; norm_num at hσ2
    have := mul_left_cancel₀ hσ0 htmd0
    rw [hσd] at this; split_ifs at this
    · simpa only [neg_one_mul, sub_neg_eq_add, ← sub_eq_add_neg] using this.symm
    · simpa only [one_mul] using this
  have hRs := rn_halfUp_sub hs0 hz rfl hQ53 hsg htmd
  -- the output word
  set Q := (N + 2 ^ 127) / 2 ^ 128 with hQd
  have htw : tw0 W = (if arcS W then 2 ^ 63 else 0) + Q := by
    unfold tw0; rw [hA53, halfUp_nat]
  have htw' : tw0 W < 2 ^ 64 := tw0_lt W
  have hto := toNatBits_ofNatBits_lt (tw0 W) htw'
  obtain ⟨fo, vo⟩ := small_word (ExecFloat.Binary.ofNatBits (tw0 W) : Binary64) (by
    rw [hto, htw]; split_ifs <;> omega)
  rw [show wordOf x = ow W from rfl, accTF_eval0 hW (by omega)]
  refine ⟨fo, ?_⟩
  rw [vo, hyσ, hR, hRs, hto, htw]
  have hmQ : ((if arcS W then 2 ^ 63 else 0) + Q) % 2 ^ 63 = Q := by split_ifs <;> omega
  rw [hmQ, hσd]
  by_cases hp : W < 2 ^ 63
  · have hs : arcS W = false := by unfold arcS; simp; omega
    have hv : ¬ val x < 0 := not_lt.2 (hpos hp).le
    rw [hs, ite_eq_right hv]; simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    rw [ite_eq_left (by omega)]
  · have hs : arcS W = true := by unfold arcS; simp; omega
    have hv : val x < 0 := hneg hp
    rw [hs, ite_eq_left hv]; simp only [↓reduceIte]
    rw [ite_eq_right (by omega)]

/-- **The tiny accurate path**, `0 < |x| < 2^-53`. -/
theorem accT_good : TinyGood accTF := by
  intro x hx h0 h1
  have hfin : ExecFloat.Binary.isFinite x = true := hx
  have hA0 : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 0 := fun h => h0 ((val_word_sign x hfin).2.2.2 h)
  have hA1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 970 * 2 ^ 52 := by
    by_contra hc
    have := word_ge hx (c := 970 * 2 ^ 52) (by norm_num) hc
    have e : wordAbs (970 * 2 ^ 52) = 1 / 2 ^ 53 := by unfold wordAbs; norm_num
    rw [e] at this; linarith only [this, h1]
  by_cases t0 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 53
  · exact accT0_spec hx hA0 t0
  by_cases t1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x37f0000000000000
  · exact accT1_spec hx (by omega) t1
  · exact accT2_spec hx (by omega) hA1

end Mathri.Exp2m1
