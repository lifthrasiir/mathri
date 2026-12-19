/-
The binary64 `log2p1_pN`: the program of `log1p_pN` (`Mathri.Log1p.l1p64F`, a fast path of `log2`
on `X = RN(1 + x)` where `2^-20 ≤ |x| < 2^1022`, `x > -1`, and a faithful program elsewhere) against
the promise of `log2p1` (`Log2p1Spec64`), with no axiom: within `2^28` ulp of `log2(1 + x)` around
a kernel within `2^26` ulp of `log2` (`l2p1_64F_spec`).

`|X - (1 + x)| ≤ 2^-52·(1 + x)`, so `|log2 X - log2(1 + x)| ≤ 2^-51/log 2 ≤ 2^-50` while
`|log2(1 + x)| ≥ 2^-21`; with `ulp(log2 X) ≤ 2^-52·|log2 X|` the fast path is within
`2^-26·|log2(1 + x)| + 2^-49`, below `2^-25·|log2(1 + x)| ≤ 2^28·ulp(log2(1 + x))`.
-/
module

public import Mathri.Log1p.F64.PnFn
public import Mathri.Log2p1.Spec
import Mathri.Log1p.F64.PnSpec
import Mathri.Log1p.Real
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Class

@[expose] public section

namespace Mathri.Log2p1

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Log1p

set_option exponentiation.threshold 2000

/-- `ulp v ≤ 2^-52·|v|` from `2^-1021` up. -/
theorem ulp_le_rel {v : ℝ} (hv : 1 / 2 ^ 1021 ≤ |v|) : ulp v ≤ |v| / 2 ^ 52 := by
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

/-- `|log2 X - log2 s| ≤ 2^-50` for `X` within `2^-52·s` of `s > 0`. -/
private theorem log2_close {X s : ℝ} (hs : 0 < s) (h : |X - s| ≤ s / 2 ^ 52) :
    |Real.logb 2 X - Real.logb 2 s| ≤ 1 / 2 ^ 50 := by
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
  have hl : |Real.log X - Real.log s| ≤ 1 / 2 ^ 51 := by
    rw [abs_le]; constructor <;> linarith only [k1, k2, e1, e2]
  have hl2 := Real.log_two_gt_d9
  have hL0 : (0 : ℝ) < Real.log 2 := by linarith only [hl2]
  rw [Real.logb, Real.logb, ← sub_div, abs_div, abs_of_pos hL0, div_le_iff₀ hL0]
  nlinarith only [hl, hl2]

set_option maxRecDepth 8000 in
/-- **The fast path**: `K(1 + x)` within `2^28` ulp of `log2(1 + x)` where the test holds, for a
`K` within `2^26` ulp of `log2` on positive normal inputs. -/
theorem l2p1_64_fast {K : Binary64 → Binary64}
    (hK : ∀ X : Binary64, Fin64 X → 2 ^ (-1022 : ℤ) ≤ val X →
      Fin64 (K X) ∧ |val (K X) - Real.logb 2 (val X)| ≤ 2 ^ (26 : ℤ) * ulp (Real.logb 2 (val X)))
    {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 20 ≤ |val x|) (hhi : |val x| < 2 ^ 1022)
    (h1 : -1 + 1 / 2 ^ 53 ≤ val x) :
    Fin64 (K (d64 wOne64 + x)) ∧
      |val (K (d64 wOne64 + x)) - log2p1R (val x)| ≤ 2 ^ (28 : ℤ) * ulp (log2p1R (val x)) := by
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
  set Y := Real.logb 2 s
  set Y' := Real.logb 2 (val X)
  have hl2 := Real.log_two_lt_d9
  have hL0 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hY : 1 / 2 ^ 21 ≤ |Y| := by
    have h := log1p_abs_ge (by linarith only [h1]) (by norm_num) hlo (by norm_num)
    rw [show Y = Real.log s / Real.log 2 from rfl, abs_div, abs_of_pos hL0, le_div_iff₀ hL0]
    nlinarith only [h, hl2]
  have hYY := log2_close hs0 heX
  have hY'lo : 1 / 2 ^ 1021 ≤ |Y'| := by
    have := abs_sub_abs_le_abs_sub Y Y'
    rw [abs_sub_comm] at hYY
    linarith only [this, hYY, hY]
  have hu' := ulp_le_rel hY'lo
  have hY'Y : |Y'| ≤ |Y| + 1 / 2 ^ 50 := by
    have := abs_sub_abs_le_abs_sub Y' Y; linarith only [this, hYY]
  have hulY := ulp_ge Y
  have k : |val (K X) - Y| ≤ |val (K X) - Y'| + |Y' - Y| := abs_sub_le _ _ _
  have k2 : (2 : ℝ) ^ (26 : ℤ) * ulp Y' ≤ 2 ^ 26 * ((|Y| + 1 / 2 ^ 50) / 2 ^ 52) := by
    rw [show (2 : ℝ) ^ (26 : ℤ) = 2 ^ 26 by norm_num]
    exact mul_le_mul_of_nonneg_left (hu'.trans (div_le_div_of_nonneg_right hY'Y (by norm_num)))
      (by norm_num)
  have k3 : (2 : ℝ) ^ (28 : ℤ) * (2 ^ (-53 : ℤ) * |Y|) ≤ 2 ^ (28 : ℤ) * ulp Y :=
    mul_le_mul_of_nonneg_left hulY (by positivity)
  have k4 : (2 : ℝ) ^ (28 : ℤ) * (2 ^ (-53 : ℤ) * |Y|) = |Y| / 2 ^ 25 := by
    rw [← mul_assoc, ← zpow_add₀ (by norm_num)]; norm_num; ring
  rw [k4] at k3
  show |val (K X) - Y| ≤ 2 ^ (28 : ℤ) * ulp Y
  linarith only [k, ey, k2, k3, hYY, hY]

/-- `fast` where `log1p_p28`'s test holds, `slow` elsewhere. -/
def l2p1Sel (fast slow : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if l1p64Test x = 1#64 then fast x else slow x

/-- **The shell of `log2p1_pN`**: `fast` where `log1p_p28`'s test holds, within `2^N` ulp there,
and a faithful `slow` elsewhere: `Log2p1Spec64`. -/
theorem l2p1_64Shell_spec {fast slow : Binary64 → Binary64} {N : ℕ}
    (hf : ∀ x : Binary64, Fin64 x → 1 / 2 ^ 20 ≤ |val x| → |val x| < 2 ^ 1022 →
      -1 + 1 / 2 ^ 53 ≤ val x → 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 →
      Fin64 (fast x) ∧ |val (fast x) - log2p1R (val x)| ≤ 2 ^ (N : ℤ) * ulp (log2p1R (val x)))
    (hs : Log2p1Spec64 slow 0) :
    Log2p1Spec64 (l2p1Sel fast slow) N := by
  have hslow : ∀ x, ¬ l1p64Test x = 1#64 → l2p1Sel fast slow x = slow x := fun x h => by
    unfold l2p1Sel; rw [ite_eq_right h]
  obtain ⟨hs1, hz, hm1, hlt, hnan, hinf, hninf⟩ := hs
  refine ⟨fun x hx h1 h0 => ?_, fun x hx h0 => ?_, fun x hx h1 => ?_, fun x hx h1 => ?_,
    fun x h => ?_, ?_, ?_⟩
  · by_cases ht : l1p64Test x = 1#64
    · obtain ⟨-, hlo, hhi, h1'⟩ := l1p64_dom ht
      have hn := ((l1p64Test_iff x).1 ht).1
      unfold l2p1Sel; rw [ite_eq_left ht]
      exact hf x hx hlo hhi h1' (by omega)
    · rw [hslow x ht]
      obtain ⟨f, e⟩ := hs1 x hx h1 h0
      refine ⟨f, e.trans ?_⟩
      exact mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by omega))
        ((mul_nonneg (by norm_num) (abs_nonneg _)).trans (ulp_ge _))
  · rw [hslow x (fun ht => by
      obtain ⟨-, hlo, -, -⟩ := l1p64_dom ht
      rw [h0, abs_zero] at hlo; norm_num at hlo)]
    exact hz x hx h0
  · rw [hslow x (fun ht => by
      obtain ⟨-, -, -, g⟩ := l1p64_dom ht
      linarith only [g, h1])]
    exact hm1 x hx h1
  · rw [hslow x (fun ht => by
      obtain ⟨-, -, -, g⟩ := l1p64_dom ht
      linarith only [g, h1])]
    exact hlt x hx h1
  · rw [hslow x (fun ht => F64.nan_not_fin h (l1p64_dom ht).1)]
    exact hnan x h
  · rw [hslow inf64 (by rw [l1p64Test_iff]; decide)]; exact hinf
  · rw [hslow ninf64 (by rw [l1p64Test_iff]; decide)]; exact hninf

/-- **`log2p1_pN`**: the fast path where the test holds, within `2^28` ulp, and a faithful `slow`
elsewhere: `Log2p1Spec64`. -/
theorem l2p1_64F_spec {K slow : Binary64 → Binary64}
    (hK : ∀ X : Binary64, Fin64 X → 2 ^ (-1022 : ℤ) ≤ val X →
      Fin64 (K X) ∧ |val (K X) - Real.logb 2 (val X)| ≤ 2 ^ (26 : ℤ) * ulp (Real.logb 2 (val X)))
    (hs : Log2p1Spec64 slow 0) : Log2p1Spec64 (l1p64F K slow) 28 :=
  l2p1_64Shell_spec (fun _ hx hlo hhi h1 _ => l2p1_64_fast hK hx hlo hhi h1) hs

end Mathri.Log2p1
