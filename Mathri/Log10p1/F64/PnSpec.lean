/-
The binary64 `log10p1_pN` (`Mathri.Log10p1.F64.PnFn`) against the promise of `log10p1`
(`Log10p1Spec64`), with no axiom: within `2^28` ulp of `log10(1 + x)` around a kernel within
`2^26` ulp of `log` (`l10p1_64F_spec`).

Where the test holds, `X = RN(1 + x)` is within `2^-52·(1 + x)` of `1 + x`, so
`|log X - log(1 + x)| ≤ 2^-51` while `|log(1 + x)| ≥ 2^-21`; with `ulp(log X) ≤ 2^-52·|log X|`
the kernel `y` is within `1.07·2^-26·|Y|` of `Y = log(1 + x)`, relatively (as in
`Mathri.Log1p.l1p64_fast`, before its bound in ulps). Then with `C = RN(1/ln 10)`,
`|C - 1/ln 10| ≤ 2^-56`, and `Z = log10(1 + x) = Y/ln 10`:

    |RN(y·C) - Z| ≤ 2^-53·|y·C| + C·|y - Y| + |Y|·|C - 1/ln 10| ≤ 1.08·2^-26·|Z|

below `2^-25·|Z| ≤ 2^28·ulp(Z)`. Elsewhere the faithful `slow` (`log10p1_p0`) owns every special
input.
-/
module

public import Mathri.Log10p1.F64.PnFn
public import Mathri.Log10p1.Spec
import Mathri.Log10p1.Real
import Mathri.Log1p.F64.PnSpec
import Mathri.Log1p.Real
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Ovf
import Mathri.F64.Class

@[expose] public section

namespace Mathri.Log10p1

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Log1p

set_option exponentiation.threshold 2000

theorem wInvLn10D_dec :
    F64.decodes wInvLn10D (7823553867474190 / 18014398509481984) = true := by decide +kernel

/-- `|C - 1/ln 10| ≤ 2^-56`, and `1/ln 10 > 0.4342`. -/
theorem wInvLn10D_err :
    |((7823553867474190 / 18014398509481984 : ℚ) : ℝ) - 1 / Real.log 10| ≤ 1 / 2 ^ 56 ∧
    4342 / 10000 < 1 / Real.log 10 := by
  have h := invLn10_near
  rw [abs_le] at h
  unfold invLn10Q at h
  push_cast at h ⊢
  rw [abs_le]
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith only [h.1, h.2]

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
/-- **The kernel on `RN(1 + x)`, relatively**: within `1.07·2^-26·|log(1 + x)|` where the test
holds, for a `K` within `2^26` ulp of `log` on positive normal inputs. -/
private theorem kernel_rel {K : Binary64 → Binary64}
    (hK : ∀ X : Binary64, Fin64 X → 2 ^ (-1022 : ℤ) ≤ val X →
      Fin64 (K X) ∧ |val (K X) - Real.log (val X)| ≤ 2 ^ (26 : ℤ) * ulp (Real.log (val X)))
    {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 20 ≤ |val x|) (hhi : |val x| < 2 ^ 1022)
    (h1 : -1 + 1 / 2 ^ 53 ≤ val x) :
    Fin64 (K (d64 wOne64 + x)) ∧
      |val (K (d64 wOne64 + x)) - Real.log (1 + val x)| ≤
        107 / 100 / 2 ^ 26 * |Real.log (1 + val x)| := by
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
  have k : |val (K X) - Y| ≤ |val (K X) - Y'| + |Y' - Y| := abs_sub_le _ _ _
  have k2 : (2 : ℝ) ^ (26 : ℤ) * ulp Y' ≤ 2 ^ 26 * ((|Y| + 1 / 2 ^ 51) / 2 ^ 52) := by
    rw [show (2 : ℝ) ^ (26 : ℤ) = 2 ^ 26 by norm_num]
    exact mul_le_mul_of_nonneg_left (hu'.trans (div_le_div_of_nonneg_right hY'Y (by norm_num)))
      (by norm_num)
  linarith only [k, ey, k2, hYY, hY]

set_option maxRecDepth 8000 in
/-- **The fast path**: `RN(K(1 + x)·C)` within `2^28` ulp of `log10(1 + x)` where the test holds,
for a `K` within `2^26` ulp of `log` on positive normal inputs. -/
theorem l10p1_64_fast {K : Binary64 → Binary64}
    (hK : ∀ X : Binary64, Fin64 X → 2 ^ (-1022 : ℤ) ≤ val X →
      Fin64 (K X) ∧ |val (K X) - Real.log (val X)| ≤ 2 ^ (26 : ℤ) * ulp (Real.log (val X)))
    {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 20 ≤ |val x|) (hhi : |val x| < 2 ^ 1022)
    (h1 : -1 + 1 / 2 ^ 53 ≤ val x) :
    Fin64 (K (d64 wOne64 + x) * d64 wInvLn10D) ∧
      |val (K (d64 wOne64 + x) * d64 wInvLn10D) - l10p1 (val x)| ≤
        2 ^ (28 : ℤ) * ulp (l10p1 (val x)) := by
  obtain ⟨fy, ey⟩ := kernel_rel hK hx hlo hhi h1
  set y := K (d64 wOne64 + x)
  obtain ⟨fC, vC⟩ := F64.of_decodes wInvLn10D_dec
  obtain ⟨hcl0, hl1⟩ := wInvLn10D_err
  set c : ℝ := ((7823553867474190 / 18014398509481984 : ℚ) : ℝ) with hcd
  have hcp : (0 : ℝ) < c := by rw [hcd]; norm_num
  have hcl : c ≤ 4343 / 10000 := by rw [hcd]; norm_num
  set Y := Real.log (1 + val x)
  set lam := 1 / Real.log 10
  have hZ : l10p1 (val x) = Y * lam := l10p1_eq _
  have hY : 1 / 2 ^ 20 / 2 ≤ |Y| :=
    log1p_abs_ge (by linarith only [h1]) (by norm_num) hlo (by norm_num)
  have hlam0 : (0 : ℝ) < lam := by linarith only [hl1]
  have hYZ : |l10p1 (val x)| = |Y| * lam := by rw [hZ, abs_mul, abs_of_pos hlam0]
  have hYb : |Y| ≤ 2304 / 1000 * |l10p1 (val x)| := by
    have := mul_le_mul_of_nonneg_left hl1.le (abs_nonneg Y)
    linarith only [this, hYZ, abs_nonneg Y]
  have hfr : |val y * val (d64 wInvLn10D)| ≤ (Model.posMaxFinite fmt).toReal := by
    rw [vC, abs_mul, abs_of_pos hcp]
    have hm := abs_val_le_max fy
    have := mul_le_mul_of_nonneg_left (hcl.trans (by norm_num : (4343 / 10000 : ℝ) ≤ 1))
      (abs_nonneg (val y))
    linarith only [this, hm]
  have fr := mul_fin_max fy fC hfr
  have er := roundAt_err (val y * val (d64 wInvLn10D))
  rw [← mul_val fr, vC] at er
  refine ⟨fr, ?_⟩
  simp only [d64] at er ⊢
  clear_value y Y lam c
  -- the terms, in `|Y|` and `|Z|`
  have e1 : |val y * c - Y * c| ≤ 4343 / 10000 * (107 / 100 / 2 ^ 26 * |Y|) := by
    rw [← sub_mul, abs_mul, abs_of_pos hcp, mul_comm (4343 / 10000 : ℝ)]
    exact mul_le_mul ey hcl hcp.le (by positivity)
  have e2 : |Y * c - l10p1 (val x)| ≤ |Y| / 2 ^ 56 := by
    rw [hZ, ← mul_sub, abs_mul]
    have := mul_le_mul_of_nonneg_left hcl0 (abs_nonneg Y)
    linarith only [this]
  have hyc : |val y * c| ≤ |l10p1 (val x)| + 4343 / 10000 * (107 / 100 / 2 ^ 26 * |Y|) +
      |Y| / 2 ^ 56 := by
    have h1 := abs_sub_le (val y * c) (Y * c) (l10p1 (val x))
    have h2 := abs_sub_abs_le_abs_sub (val y * c) (l10p1 (val x))
    have h3 := h2.trans (h1.trans (add_le_add e1 e2))
    linarith only [h3]
  have hu : (u : ℝ) = 1 / 2 ^ 53 := by norm_num
  have hη : η = (2 : ℝ) ^ (-1075 : ℤ) := rfl
  have hη' : (2 : ℝ) ^ (-1075 : ℤ) ≤ 1 / 2 ^ 60 * |Y| := by
    have : (2 : ℝ) ^ (-1075 : ℤ) = 1 / 2 ^ 1075 := by norm_num
    rw [this]; norm_num at hY ⊢; linarith only [hY]
  rw [hu, hη] at er
  have hulZ := ulp_ge (l10p1 (val x))
  have k4 : (2 : ℝ) ^ (28 : ℤ) * (2 ^ (-53 : ℤ) * |l10p1 (val x)|) =
      |l10p1 (val x)| / 2 ^ 25 := by
    rw [← mul_assoc, ← zpow_add₀ (by norm_num)]; norm_num; ring
  have k3 : (2 : ℝ) ^ (28 : ℤ) * (2 ^ (-53 : ℤ) * |l10p1 (val x)|) ≤
      2 ^ (28 : ℤ) * ulp (l10p1 (val x)) :=
    mul_le_mul_of_nonneg_left hulZ (by positivity)
  rw [k4] at k3
  have t1 := abs_sub_le (val (y * ExecFloat.Binary.ofNatBits wInvLn10D)) (val y * c) (l10p1 (val x))
  have t2 := abs_sub_le (val y * c) (Y * c) (l10p1 (val x))
  linarith only [t1, t2, er, e1, e2, hyc, hη', hYb, k3, abs_nonneg Y]

/-- **`log10p1_pN`**: the fast path where the test holds, within `2^28` ulp, and a faithful
`slow` elsewhere: `Log10p1Spec64`. -/
theorem l10p1_64F_spec {K slow : Binary64 → Binary64}
    (hK : ∀ X : Binary64, Fin64 X → 2 ^ (-1022 : ℤ) ≤ val X →
      Fin64 (K X) ∧ |val (K X) - Real.log (val X)| ≤ 2 ^ (26 : ℤ) * ulp (Real.log (val X)))
    (hs : Log10p1Spec64 slow 0) :
    Log10p1Spec64 (l1p64F (fun X => K X * d64 wInvLn10D) slow) 28 := by
  have hslow : ∀ x, ¬ l1p64Test x = 1#64 →
      l1p64F (fun X => K X * d64 wInvLn10D) slow x = slow x := fun x h => by
    unfold l1p64F; rw [ite_eq_right h]
  obtain ⟨hs1, hm1, hlt, hinf, hz⟩ := hs
  refine ⟨fun x hx h1 => ?_, ?_, fun x h hi => ?_, ?_, fun x hx h0 => ?_⟩
  · by_cases ht : l1p64Test x = 1#64
    · obtain ⟨-, hlo, hhi, h1'⟩ := l1p64_dom ht
      unfold l1p64F; rw [ite_eq_left ht]
      exact l10p1_64_fast hK hx hlo hhi h1'
    · rw [hslow x ht]
      obtain ⟨f, e⟩ := hs1 x hx h1
      refine ⟨f, e.trans ?_⟩
      exact mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
        ((mul_nonneg (by norm_num) (abs_nonneg _)).trans (ulp_ge _))
  · rw [hslow _ (by rw [l1p64Test_iff]; decide)]; exact hm1
  · rw [hslow x (fun ht => by
      obtain ⟨hf, -, -, g⟩ := l1p64_dom ht
      exact h ⟨hf, by linarith only [g]⟩)]
    exact hlt x h hi
  · rw [hslow _ (by rw [l1p64Test_iff]; decide)]; exact hinf
  · rw [hslow x (fun ht => by
      obtain ⟨-, hlo, -, -⟩ := l1p64_dom ht
      rw [h0, abs_zero] at hlo; norm_num at hlo)]
    exact hz x hx h0

end Mathri.Log10p1
