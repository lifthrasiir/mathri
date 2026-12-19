/-
The binary64 `log1p_pN` (`Mathri.Log1p.l1p64F`) against its promise: within `2^(p+2)` ulp of
`log(1 + x)` around a fast path of `log` within `2^p` ulp, `p = 26` (`l1p64F_spec`).

On `2^-20 ≤ |x| < 2^1022`, `x > -1`: `X = RN(1 + x)` is within `2^-52·(1 + x)` of `1 + x`, so
`|log X - log(1 + x)| ≤ 2^-51` while `|log(1 + x)| ≥ 2^-21` (`Mathri.Log1p.log1p_abs_ge`); with
`ulp(log X) ≤ 2^-52·|log X|`, the fast path is within `2^-26·|log(1 + x)| + 2^-50`, below
`2^-25·|log(1 + x)| ≤ 2^28·ulp(log(1 + x))`.
-/
module

public import Mathri.Log1p.F64.PnFn
public import Mathri.Log1p.Spec
import Mathri.Log1p.Real
import Mathri.F64.Exact
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Word
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Log1p

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem ifT {c : Prop} [Decidable c] (h : c) {α : Sort _} (a b : α) :
    (if c then a else b) = a := ite_eq_left_of_eq_true a b (eq_true h)

private theorem ifF {c : Prop} [Decidable c] (h : ¬ c) {α : Sort _} (a b : α) :
    (if c then a else b) = b := ite_eq_right_of_eq_false a b (eq_false h)

/-- The test on the words of `x`. -/
theorem l1p64Test_iff (x : Binary64) :
    l1p64Test x = 1#64 ↔
      (0x3eb0000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7fd0000000000000 ∧
        ExecFloat.Binary.toNatBits x < 0xbff0000000000000) := by
  have hax := sp64_absW x
  have hux := sp64_bits x
  have hsub : (absW x - 0x3eb0000000000000#64).toNat < (0x4120000000000000#64).toNat ↔
      0x3eb0000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7fd0000000000000 := by
    rw [BitVec.toNat_sub, hax, show (0x3eb0000000000000#64).toNat = 0x3eb0000000000000 from rfl,
      show (0x4120000000000000#64).toNat = 0x4120000000000000 from rfl]
    have : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 63 := Nat.mod_lt _ (by norm_num)
    omega
  have hux_lt : (bits64 x).toNat < (0xbff0000000000000#64).toNat ↔
      ExecFloat.Binary.toNatBits x < 0xbff0000000000000 := by
    rw [hux, show (0xbff0000000000000#64).toNat = 0xbff0000000000000 from rfl]
  unfold l1p64Test
  change ((if (absW x - 0x3eb0000000000000#64).toNat < (0x4120000000000000#64).toNat then
      1#64 else 0#64) &&& (if (bits64 x).toNat < (0xbff0000000000000#64).toNat then 1#64 else 0#64)) =
      1#64 ↔ _
  by_cases h1 : 0x3eb0000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7fd0000000000000
  · by_cases h2 : ExecFloat.Binary.toNatBits x < 0xbff0000000000000
    · simp only [ifT (hsub.2 h1), ifT (hux_lt.2 h2), h1, h2, and_self, iff_true]; decide
    · simp only [ifT (hsub.2 h1), ifF (mt hux_lt.1 h2), h1, h2, and_false, iff_false]; decide
  · have hf : ¬ (0x3eb0000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7fd0000000000000 ∧
        ExecFloat.Binary.toNatBits x < 0xbff0000000000000) := fun ⟨a, b, _⟩ => h1 ⟨a, b⟩
    simp only [ifF (mt hsub.1 h1), hf, iff_false]
    split_ifs <;> decide

/-- Where the test holds: `x` finite, `2^-20 ≤ |x| < 2^1022`, `-1 + 2^-53 ≤ x`. -/
theorem l1p64_dom {x : Binary64} (h : l1p64Test x = 1#64) :
    Fin64 x ∧ 1 / 2 ^ 20 ≤ |val x| ∧ |val x| < 2 ^ 1022 ∧ -1 + 1 / 2 ^ 53 ≤ val x := by
  obtain ⟨h1, h2, h3⟩ := (l1p64Test_iff x).1 h
  have hb := toNatBits_lt64 x
  have hx : Fin64 x := by
    show ExecFloat.Binary.isFinite x = true
    rw [fin_iff_word64]; omega
  have w1 : wordAbs 0x3eb0000000000000 = 1 / 2 ^ 20 := by unfold wordAbs; norm_num
  have w2 : wordAbs 0x7fd0000000000000 = 2 ^ 1022 := by unfold wordAbs; norm_num
  have w3 : wordAbs 0x3fefffffffffffff = 1 - 1 / 2 ^ 53 := by unfold wordAbs; norm_num
  have hlo : 1 / 2 ^ 20 ≤ |val x| := by
    rcases Nat.lt_or_ge 0x3eb0000000000000 (ExecFloat.Binary.toNatBits x % 2 ^ 63) with k | k
    · have := (word_cmp hx (c := 0x3eb0000000000000) (by norm_num)).2.2 k; rw [w1] at this
      exact this.le
    · have := (word_cmp hx (c := 0x3eb0000000000000) (by norm_num)).2.1 (by omega); rw [w1] at this
      exact this.ge
  have hhi : |val x| < 2 ^ 1022 := by
    have := (word_cmp hx (c := 0x7fd0000000000000) (by norm_num)).1 h2; rwa [w2] at this
  refine ⟨hx, hlo, hhi, ?_⟩
  obtain ⟨s0, -, -, -⟩ := val_word_sign x hx
  rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 63) with k | k
  · linarith only [s0 k]
  · have hle := sp64_le (a := ExecFloat.Binary.toNatBits x % 2 ^ 63) (c := 0x3fefffffffffffff)
      (by omega) (by omega)
    obtain ⟨-, -, -, hv⟩ := sp64_abs hx (by omega)
    rw [w3, ← hv] at hle
    linarith only [(abs_le.1 hle).1]

/-- `ulp v ≤ 2^-52·|v|` from `2^-1021` up. -/
private theorem ulp_le_rel {v : ℝ} (hv : 1 / 2 ^ 1021 ≤ |v|) : ulp v ≤ |v| / 2 ^ 52 := by
  have hp : 0 < |v| := lt_of_lt_of_le (by norm_num) hv
  have hv0 : v ≠ 0 := abs_pos.1 hp
  set e := Int.log 2 |v|
  have h1 : |v| < (2 : ℝ) ^ (e + 1) := by
    have := Int.lt_zpow_succ_log_self (R := ℝ) (b := 2) (by norm_num) |v|
    exact_mod_cast this
  have h2 : (2 : ℝ) ^ e ≤ |v| := by
    have := Int.zpow_log_le_self (R := ℝ) (b := 2) (by norm_num) hp
    exact_mod_cast this
  have he : -1021 ≤ e := by
    have : ((2 : ℕ) : ℝ) ^ (-1021 : ℤ) ≤ |v| := by
      rw [show ((2 : ℕ) : ℝ) ^ (-1021 : ℤ) = 1 / 2 ^ 1021 by norm_num]; exact hv
    exact (Int.zpow_le_iff_le_log (by norm_num) hp).1 this
  have hu := ulp_le_of_lt hv0 (by omega) h1
  rw [show e + 1 - 53 = e - 52 by ring, zpow_sub₀ (by norm_num)] at hu
  calc ulp v ≤ 2 ^ e / 2 ^ (52 : ℤ) := hu
    _ ≤ |v| / 2 ^ 52 := by
      rw [show (2 : ℝ) ^ (52 : ℤ) = 2 ^ 52 by norm_num]
      exact div_le_div_of_nonneg_right h2 (by norm_num)

/-- `|log X - log s| ≤ 2^-51` for `X` within `2^-52·s` of `s > 0`. -/
private theorem log_close {X s : ℝ} (hs : 0 < s) (h : |X - s| ≤ s / 2 ^ 52) :
    |Real.log X - Real.log s| ≤ 1 / 2 ^ 51 := by
  obtain ⟨a1, a2⟩ := abs_le.1 h
  have hX : s / 2 ≤ X := by linarith only [a1, hs]
  have hX0 : 0 < X := by linarith only [hX, hs]
  have k1 := Real.log_le_sub_one_of_pos (div_pos hX0 hs)
  have k2 := Real.log_le_sub_one_of_pos (div_pos hs hX0)
  rw [Real.log_div hX0.ne' hs.ne'] at k1
  rw [Real.log_div hs.ne' hX0.ne'] at k2
  have e1 : X / s - 1 ≤ 1 / 2 ^ 52 := by
    rw [div_sub_one hs.ne', div_le_iff₀ hs]; linarith only [a2]
  have e2 : s / X - 1 ≤ 1 / 2 ^ 51 := by
    rw [div_sub_one hX0.ne', div_le_iff₀ hX0]; linarith only [a1, hX]
  rw [abs_le]; constructor <;> linarith only [k1, k2, e1, e2]

set_option maxRecDepth 8000 in
/-- **The fast path**: `K(1 + x)` within `2^28` ulp of `log(1 + x)` where the test holds, for a
`K` within `2^26` ulp of `log` on positive normal inputs. -/
theorem l1p64_fast {K : Binary64 → Binary64}
    (hK : ∀ X : Binary64, Fin64 X → 2 ^ (-1022 : ℤ) ≤ val X →
      Fin64 (K X) ∧ |val (K X) - Real.log (val X)| ≤ 2 ^ (26 : ℤ) * ulp (Real.log (val X)))
    {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 20 ≤ |val x|) (hhi : |val x| < 2 ^ 1022)
    (h1 : -1 + 1 / 2 ^ 53 ≤ val x) :
    Fin64 (K (d64 wOne64 + x)) ∧
      |val (K (d64 wOne64 + x)) - Real.log (1 + val x)| ≤
        2 ^ (28 : ℤ) * ulp (Real.log (1 + val x)) := by
  obtain ⟨f1, v1⟩ := wOne64_spec
  set s := 1 + val x with hsd
  have hs : 1 / 2 ^ 53 ≤ s := by linarith only [h1]
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) hs
  have hsb : |val (d64 wOne64) + val x| ≤ 2 ^ (1023 : ℤ) := by
    rw [v1, abs_le]; have := abs_lt.1 hhi
    constructor <;> norm_num <;> linarith only [this.1, this.2]
  have fX := add_fin f1 hx hsb
  have vX := add_val fX
  rw [v1] at vX
  set X := d64 wOne64 + x
  have eX := round_err s
  rw [← vX, abs_of_pos hs0] at eX
  have heX : |val X - s| ≤ s / 2 ^ 52 := by
    have : (2 : ℝ) ^ (-1075 : ℤ) ≤ s / 2 ^ 53 := by
      rw [le_div_iff₀ (by norm_num)]
      have : (2 : ℝ) ^ (-1075 : ℤ) * 2 ^ 53 = 1 / 2 ^ 1022 := by norm_num
      rw [this]; linarith only [hs]
    have hu : (u : ℝ) = 1 / 2 ^ 53 := by norm_num
    rw [hu] at eX
    have : η = (2 : ℝ) ^ (-1075 : ℤ) := rfl
    linarith only [eX, this, ‹(2 : ℝ) ^ (-1075 : ℤ) ≤ s / 2 ^ 53›, hs0]
  have hXlo : 2 ^ (-1022 : ℤ) ≤ val X := by
    have := (abs_le.1 heX).1
    have : (2 : ℝ) ^ (-1022 : ℤ) = 1 / 2 ^ 1022 := by norm_num
    rw [this]; nlinarith only [‹-(s / 2 ^ 52) ≤ val X - s›, hs]
  obtain ⟨fy, ey⟩ := hK X fX hXlo
  refine ⟨fy, ?_⟩
  set Y := Real.log s
  set Y' := Real.log (val X)
  have hY : 1 / 2 ^ 20 / 2 ≤ |Y| :=
    log1p_abs_ge (by linarith only [h1]) (by norm_num) hlo (by norm_num)
  have hYY := log_close hs0 heX
  have hY'lo : 1 / 2 ^ 1021 ≤ |Y'| := by
    have := abs_sub_abs_le_abs_sub Y Y'
    rw [abs_sub_comm] at hYY
    linarith only [this, hYY, hY]
  have hu' := ulp_le_rel hY'lo
  have hY'Y : |Y'| ≤ |Y| + 1 / 2 ^ 51 := by
    have := abs_sub_abs_le_abs_sub Y' Y; linarith only [this, hYY]
  have hulY := ulp_ge Y
  have k : |val (K X) - Y| ≤ |val (K X) - Y'| + |Y' - Y| := abs_sub_le _ _ _
  have k2 : (2 : ℝ) ^ (26 : ℤ) * ulp Y' ≤ 2 ^ 26 * ((|Y| + 1 / 2 ^ 51) / 2 ^ 52) := by
    rw [show (2 : ℝ) ^ (26 : ℤ) = 2 ^ 26 by norm_num]
    exact mul_le_mul_of_nonneg_left (hu'.trans (div_le_div_of_nonneg_right hY'Y (by norm_num)))
      (by norm_num)
  have k3 : (2 : ℝ) ^ (28 : ℤ) * (2 ^ (-53 : ℤ) * |Y|) ≤ 2 ^ (28 : ℤ) * ulp Y :=
    mul_le_mul_of_nonneg_left hulY (by positivity)
  have k4 : (2 : ℝ) ^ (28 : ℤ) * (2 ^ (-53 : ℤ) * |Y|) = |Y| / 2 ^ 25 := by
    rw [← mul_assoc, ← zpow_add₀ (by norm_num)]; norm_num; ring
  rw [k4] at k3
  linarith only [k, ey, k2, k3, hYY, hY]

/-- **`log1p_pN`**: the fast path where the test holds, within `2^28` ulp, and a faithful `slow`
elsewhere: `Log1pSpec64`. -/
theorem l1p64F_spec {K slow : Binary64 → Binary64}
    (hK : ∀ X : Binary64, Fin64 X → 2 ^ (-1022 : ℤ) ≤ val X →
      Fin64 (K X) ∧ |val (K X) - Real.log (val X)| ≤ 2 ^ (26 : ℤ) * ulp (Real.log (val X)))
    (hs : Log1pSpec64 slow 0) : Log1pSpec64 (l1p64F K slow) 28 := by
  have hslow : ∀ x, ¬ l1p64Test x = 1#64 → l1p64F K slow x = slow x := fun x h => by
    unfold l1p64F; rw [ite_eq_right h]
  obtain ⟨hs1, hinf, hm1, hnan, hz⟩ := hs
  refine ⟨fun x hx h1 => ?_, ?_, ?_, fun x h hi => ?_, fun x hx h0 => ?_⟩
  · by_cases ht : l1p64Test x = 1#64
    · obtain ⟨-, hlo, hhi, h1'⟩ := l1p64_dom ht
      unfold l1p64F; rw [ite_eq_left ht]
      exact l1p64_fast hK hx hlo hhi h1'
    · rw [hslow x ht]
      obtain ⟨f, e⟩ := hs1 x hx h1
      refine ⟨f, e.trans ?_⟩
      exact mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
        ((mul_nonneg (by norm_num) (abs_nonneg _)).trans (ulp_ge _))
  · rw [hslow _ (by rw [l1p64Test_iff]; decide)]; exact hinf
  · rw [hslow _ (by rw [l1p64Test_iff]; decide)]; exact hm1
  · rw [hslow x (fun ht => h (by
      obtain ⟨f, -, -, g⟩ := l1p64_dom ht
      exact ⟨f, by linarith only [g]⟩))]
    exact hnan x h hi
  · rw [hslow x (fun ht => by
      obtain ⟨-, hlo, -, -⟩ := l1p64_dom ht
      rw [h0, abs_zero] at hlo; norm_num at hlo)]
    exact hz x hx h0

end Mathri.Log1p
