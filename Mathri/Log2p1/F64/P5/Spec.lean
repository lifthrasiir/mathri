/-
The binary64 `log2p1_p5` (`Mathri.Log2p1.l2p5F`) against its promise: within `2^5` ulp of
`log2(1 + x)` around a kernel within `2^3` ulp of `log2` (`l2p5F_spec`).

On `2^-20 ≤ |x| < 2^1022`, `x > -1`: `X + T = 1 + x` exactly, `|T| ≤ 2^-52·X`, so with `w = T/X`,
`log2(1 + x) = log2 X + log2(1 + w)` and `c·Kc` is within `2^-101` of the second term. The kernel
is within `2^3·ulp(log2 X) ≤ 2^-49·|log2 X|`, the last rounding adds `2^-52·|y|`, and
`|log2(1 + x)| ≥ 2^-21`: in all within `2^-48·|log2(1 + x)| ≤ 2^5·ulp` (`l2p5_real`).
-/
module

public import Mathri.Log2p1.F64.P5.Fn
public import Mathri.Log2p1.Spec
import Mathri.Log2p1.F64.PnSpec
public import Mathri.Log2p1.F64.Consts
import Mathri.Log2p1.Real
import Mathri.Log1p.F64.P0.Red
import Mathri.Log1p.F64.PnSpec
import Mathri.Log1p.Real
import Mathri.F64.EFT
import Mathri.Log2.F64.Spec

@[expose] public section

namespace Mathri.Log2p1

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `|log(1 + w) - w| ≤ w²` for `|w| ≤ 2^-52`. -/
private theorem log_lin {w : ℝ} (hw : |w| ≤ 1 / 2 ^ 52) : |Real.log (1 + w) - w| ≤ w ^ 2 := by
  have hw1 : |w| < 1 := lt_of_le_of_lt hw (by norm_num)
  have h := log_one_add_taylor2 hw1
  have ha := abs_nonneg w
  have hw2 : w ^ 2 = |w| ^ 2 := (sq_abs w).symm
  have h3 : |w| ^ 3 / 3 ≤ |w| ^ 2 / 4 := by
    have : |w| ^ 3 = |w| * |w| ^ 2 := by ring
    rw [this]; nlinarith only [hw, ha, sq_nonneg |w|]
  have h4 : |w| ^ 4 / (1 - |w|) ≤ |w| ^ 2 / 4 := by
    rw [div_le_iff₀ (by linarith only [hw])]
    have : |w| ^ 4 = |w| ^ 2 * |w| ^ 2 := by ring
    rw [this]
    have hs : |w| ^ 2 ≤ 1 / 8 := by nlinarith only [hw, ha]
    nlinarith only [hs, sq_nonneg |w|, hw, ha]
  have e : Real.log (1 + w) - w = (Real.log (1 + w) - (w - w ^ 2 / 2)) - w ^ 2 / 2 := by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ w ^ 2 / 2)]
  linarith only [h, h3, h4, hw2]

set_option maxHeartbeats 1000000 in
/-- **The error before the last rounding**: a kernel `k` within `2^3` ulp of `log2 X`, `m` within a
rounding of `c·Kv`, `c` within a rounding of `T/X`: `m + k` within `2^-49·|log2 s| + 2^-98`. -/
theorem l2p5_pre {s X T c Kv m k : ℝ} (hX0 : 0 < X) (hsum : X + T = s)
    (hT : |T| ≤ X / 2 ^ 52) (hYlo : 1 / 2 ^ 21 ≤ |Real.logb 2 s|)
    (hc : |c - T / X| ≤ |T / X| / 2 ^ 53 + 1 / 2 ^ 1075)
    (hKv : |Kv - iL2| ≤ 1 / 2 ^ 55) (hKv2 : |Kv| ≤ 2)
    (hm : |m - c * Kv| ≤ |c * Kv| / 2 ^ 53 + 1 / 2 ^ 1075)
    (hk : |k - Real.logb 2 X| ≤ 2 ^ (3 : ℤ) * ulp (Real.logb 2 X)) :
    |(m + k) - Real.logb 2 s| ≤ |Real.logb 2 s| / 2 ^ 49 + 1 / 2 ^ 98 ∧
      |Real.logb 2 s| ≤ |Real.logb 2 X| + 1 / 2 ^ 50 ∧ |c * Kv| ≤ 1 / 2 ^ 50 := by
  obtain ⟨-, -, -, -, -, -, -, -, l1, l2⟩ := kConsts
  set Y := Real.logb 2 s
  set Y' := Real.logb 2 X
  set w := T / X with hwd
  have hw : |w| ≤ 1 / 2 ^ 52 := by
    rw [hwd, abs_div, abs_of_pos hX0, div_le_iff₀ hX0]; linarith only [hT]
  have hw0 := abs_nonneg w
  have hw1 : 0 < 1 + w := by linarith only [(abs_le.1 hw).1]
  -- `Y = Y' + d`
  have hs : s = X * (1 + w) := by rw [← hsum, hwd]; field_simp
  set d := Real.log (1 + w) * iL2 with hdd
  have hYd : Y = Y' + d := by
    simp only [Y, Y', hs, hdd, iL2, Real.logb, Real.log_mul hX0.ne' hw1.ne']; ring
  -- `m` against `d`
  have hlw := log_lin hw
  have hw2 : w ^ 2 ≤ 1 / 2 ^ 104 := by
    rw [← sq_abs]; nlinarith only [hw, hw0]
  have hcw : |c - w| ≤ 1 / 2 ^ 104 := by
    have : |w| / 2 ^ 53 ≤ 1 / 2 ^ 105 := by rw [div_le_iff₀ (by norm_num)]; linarith only [hw]
    linarith only [hc, this]
  have e1 : |c * Kv - w * iL2| ≤ 1 / 2 ^ 102 := by
    have k1 : |(c - w) * Kv| ≤ 1 / 2 ^ 104 * 2 := by
      rw [abs_mul]; exact mul_le_mul hcw hKv2 (abs_nonneg _) (by norm_num)
    have k2 : |w * (Kv - iL2)| ≤ 1 / 2 ^ 52 * (1 / 2 ^ 55) := by
      rw [abs_mul]; exact mul_le_mul hw hKv (abs_nonneg _) (by norm_num)
    have : c * Kv - w * iL2 = (c - w) * Kv + w * (Kv - iL2) := by ring
    rw [this]
    have := abs_add_le ((c - w) * Kv) (w * (Kv - iL2))
    linarith only [this, k1, k2]
  have e2 : |w * iL2 - d| ≤ 1 / 2 ^ 103 := by
    rw [hdd, ← sub_mul, abs_mul, abs_of_pos (by linarith only [l1] : (0 : ℝ) < iL2), abs_sub_comm]
    have := mul_le_mul hlw l2 (by linarith only [l1]) (sq_nonneg w)
    nlinarith only [this, hw2]
  have hwL : |w * iL2| ≤ 1 / 2 ^ 52 * 2 := by
    rw [abs_mul, abs_of_pos (by linarith only [l1] : (0 : ℝ) < iL2)]
    exact mul_le_mul hw (by linarith only [l2]) (by linarith only [l1]) (by norm_num)
  have hcK : |c * Kv| ≤ 1 / 2 ^ 50 := by
    have := abs_sub_abs_le_abs_sub (c * Kv) (w * iL2)
    linarith only [this, e1, hwL]
  have e3 : |m - c * Kv| ≤ 1 / 2 ^ 102 := by
    have : |c * Kv| / 2 ^ 53 ≤ 1 / 2 ^ 103 := by
      rw [div_le_iff₀ (by norm_num)]; linarith only [hcK]
    linarith only [hm, this]
  have hmd : |m - d| ≤ 1 / 2 ^ 100 := by
    have : m - d = (m - c * Kv) + (c * Kv - w * iL2) + (w * iL2 - d) := by ring
    rw [this]
    have k1 := abs_add_le ((m - c * Kv) + (c * Kv - w * iL2)) (w * iL2 - d)
    have k2 := abs_add_le (m - c * Kv) (c * Kv - w * iL2)
    linarith only [k1, k2, e1, e2, e3]
  have hd : |d| ≤ 1 / 2 ^ 50 := by
    have := abs_sub_abs_le_abs_sub d (w * iL2)
    rw [abs_sub_comm] at this
    linarith only [this, e2, hwL]
  -- the kernel
  have hY'Y : |Y'| ≤ |Y| + 1 / 2 ^ 50 := by
    have := abs_sub_abs_le_abs_sub Y' Y
    rw [show Y' - Y = -d by rw [hYd]; ring, abs_neg] at this
    linarith only [this, hd]
  have hYY' : |Y| ≤ |Y'| + 1 / 2 ^ 50 := by
    have := abs_add_le Y' d
    rw [← hYd] at this
    linarith only [this, hd]
  have hY'lo : 1 / 2 ^ 1021 ≤ |Y'| := by
    have := abs_sub_abs_le_abs_sub Y Y'
    rw [show Y - Y' = d by rw [hYd]; ring] at this
    linarith only [this, hd, hYlo]
  have hu := ulp_le_rel hY'lo
  have ek : |k - Y'| ≤ |Y| / 2 ^ 49 + 1 / 2 ^ 99 := by
    have : (2 : ℝ) ^ (3 : ℤ) * ulp Y' ≤ 8 * ((|Y| + 1 / 2 ^ 50) / 2 ^ 52) := by
      rw [show (2 : ℝ) ^ (3 : ℤ) = 8 by norm_num]
      exact mul_le_mul_of_nonneg_left (hu.trans (div_le_div_of_nonneg_right hY'Y (by norm_num)))
        (by norm_num)
    linarith only [hk, this]
  refine ⟨?_, hYY', hcK⟩
  rw [hYd, show m + k - (Y' + d) = (m - d) + (k - Y') by ring, ← hYd]
  have := abs_add_le (m - d) (k - Y')
  linarith only [this, hmd, ek]

/-- **The last rounding**: `y` within a rounding of `z`, `z` within `2^-49·|Y| + 2^-98` of `Y`,
`|Y| ≥ 2^-21`: `y` within `2^5` ulp of `Y`. -/
theorem l2p5_post {y z Y : ℝ} (hYlo : 1 / 2 ^ 21 ≤ |Y|)
    (hz : |z - Y| ≤ |Y| / 2 ^ 49 + 1 / 2 ^ 98)
    (hy : |y - z| ≤ |z| / 2 ^ 53 + 1 / 2 ^ 1075) : |y - Y| ≤ 2 ^ (5 : ℤ) * ulp Y := by
  have hmk : |z| ≤ 2 * |Y| := by
    have := abs_sub_abs_le_abs_sub z Y
    linarith only [this, hz, hYlo]
  have hfin : |y - Y| ≤ |Y| / 2 ^ 48 := by
    have := abs_sub_le y z Y
    have h1 : |z| / 2 ^ 53 ≤ 2 * |Y| / 2 ^ 53 := div_le_div_of_nonneg_right hmk (by norm_num)
    linarith only [this, hy, hz, h1, hYlo]
  have hul := ulp_ge Y
  have : |Y| / 2 ^ 48 ≤ 2 ^ (5 : ℤ) * ulp Y := by
    have := mul_le_mul_of_nonneg_left hul (by norm_num : (0 : ℝ) ≤ 2 ^ (5 : ℤ))
    have e : (2 : ℝ) ^ (5 : ℤ) * (2 ^ (-53 : ℤ) * |Y|) = |Y| / 2 ^ 48 := by
      rw [← mul_assoc, ← zpow_add₀ (by norm_num)]; norm_num; ring
    rw [← e]; exact this
  linarith only [hfin, this]

/-- `|log2(1 + x)| ≥ 2^-21` for `2^-20 ≤ |x|`, `x > -1`. -/
private theorem lg2_ge {x : ℝ} (h1 : -1 < x) (hlo : 1 / 2 ^ 20 ≤ |x|) :
    1 / 2 ^ 21 ≤ |Real.logb 2 (1 + x)| := by
  have h := Mathri.Log1p.log1p_abs_ge h1 (by norm_num) hlo (by norm_num)
  have hl2 := Real.log_two_lt_d9
  have hL0 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.logb, abs_div, abs_of_pos hL0, le_div_iff₀ hL0]
  nlinarith only [h, hl2]

/-- A rounding, in the form of `l2p5_pre` and `l2p5_post`. -/
private theorem rnd_form (z : ℝ) : |Model.roundAt fmt z - z| ≤ |z| / 2 ^ 53 + 1 / 2 ^ 1075 := by
  have e := round_err z
  have hu : (u : ℝ) = 1 / 2 ^ 53 := by norm_num
  have hη : (η : ℝ) = 1 / 2 ^ 1075 := by norm_num
  rw [hu, hη] at e
  linarith only [e]

set_option maxRecDepth 8000 in
/-- **The fast path**: within `2^5` ulp of `log2(1 + x)` where the test holds, for a kernel `Kf`
within `2^3` ulp of `log2` on positive normal inputs. -/
theorem l2p5Fast_spec (nf : Bool) {Kf : Binary64 → Binary64}
    (hK : ∀ X : Binary64, Fin64 X → 2 ^ (-1022 : ℤ) ≤ val X →
      Fin64 (Kf X) ∧ |val (Kf X) - Real.logb 2 (val X)| ≤ 2 ^ (3 : ℤ) * ulp (Real.logb 2 (val X)))
    {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 20 ≤ |val x|)
    (h1 : -1 + 1 / 2 ^ 53 ≤ val x) (hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    Fin64 (l2p5Fast nf Kf x) ∧
      |val (l2p5Fast nf Kf x) - log2p1R (val x)| ≤ 2 ^ (5 : ℤ) * ulp (log2p1R (val x)) := by
  obtain ⟨fKc, vKc, -, -, -, -, -, k2, -, -⟩ := kConsts
  obtain ⟨fX, fT, hsum, hX0, hT⟩ := Mathri.Log1p.log1pT_spec hx h1 hn
  unfold l2p5Fast
  dsimp only
  set X := (Mathri.Log1p.log1pT x).1
  set T := (Mathri.Log1p.log1pT x).2
  have hXp : 0 < val X := lt_of_lt_of_le (by norm_num) hX0
  have hTX : |val T / val X| ≤ 1 / 2 ^ 52 := by
    rw [abs_div, abs_of_pos hXp, div_le_iff₀ hXp]; linarith only [hT]
  have fc := div_fin fT fX hXp.ne' (hTX.trans (by norm_num))
  have ec := rnd_form (val T / val X)
  rw [← div_val fX fc] at ec
  set c := T / X
  have hXn : 2 ^ (-1022 : ℤ) ≤ val X := by
    have : (2 : ℝ) ^ (-1022 : ℤ) = 1 / 2 ^ 1022 := by norm_num
    rw [this]; linarith only [hX0]
  obtain ⟨fk, ek⟩ := hK X fX hXn
  set k := Kf X
  have hKv : |val (d64 wKh) - iL2| ≤ 1 / 2 ^ 55 := by rw [vKc]; exact k2
  have hKv2 : |val (d64 wKh)| ≤ 2 := by rw [vKc, abs_le]; constructor <;> norm_num
  have hY := lg2_ge (by linarith only [h1]) hlo
  have hlam := Mathri.Log2.abs_logb2_le64 fX hXp
  rw [log2p1R]
  cases nf
  · -- with FMA: `m = c·Kc` exactly
    simp only [l2p5Fin, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hz, hYb, -⟩ := l2p5_pre hXp hsum hT hY ec hKv hKv2
      (m := val c * val (d64 wKh)) (by rw [sub_self, abs_zero]; positivity) ek
    have hzb : |val c * val (d64 wKh) + val k| ≤ 2 ^ (1023 : ℤ) := by
      have := abs_sub_abs_le_abs_sub (val c * val (d64 wKh) + val k) (Real.logb 2 (1 + val x))
      have h3 : |Real.logb 2 (1 + val x)| / 2 ^ 49 ≤ 1 := by
        rw [div_le_iff₀ (by norm_num)]; linarith only [hYb, hlam]
      have h4 : (2200 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
      linarith only [this, hz, hYb, hlam, h3, h4]
    have fy := fma_fin fc fKc fk hzb
    refine ⟨fy, l2p5_post hY hz ?_⟩
    rw [fma_val fy]; exact rnd_form _
  · -- without FMA: `m = RN(c·Kc)`
    simp only [l2p5Fin, ↓reduceIte]
    have hc4 : |val c| ≤ 1 / 4 := by
      have k1 : |val T / val X| / 2 ^ 53 ≤ 1 / 2 ^ 53 := by
        rw [div_le_div_iff_of_pos_right (by norm_num)]; linarith only [hTX]
      have := abs_sub_abs_le_abs_sub (val c) (val T / val X)
      linarith only [this, ec, k1, hTX]
    have hcK : |val c * val (d64 wKh)| ≤ 1 := by
      rw [abs_mul]
      have := mul_le_mul hc4 hKv2 (abs_nonneg _) (by norm_num)
      linarith only [this]
    have fm := mul_fin fc fKc (hcK.trans (by norm_num))
    have em := rnd_form (val c * val (d64 wKh))
    rw [← mul_val fm] at em
    obtain ⟨hz, hYb, -⟩ := l2p5_pre hXp hsum hT hY ec hKv hKv2 em ek
    have hzb : |val (c * d64 wKh) + val k| ≤ 2 ^ (1023 : ℤ) := by
      have := abs_sub_abs_le_abs_sub (val (c * d64 wKh) + val k) (Real.logb 2 (1 + val x))
      have h3 : |Real.logb 2 (1 + val x)| / 2 ^ 49 ≤ 1 := by
        rw [div_le_iff₀ (by norm_num)]; linarith only [hYb, hlam]
      have h4 : (2200 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
      linarith only [this, hz, hYb, hlam, h3, h4]
    have fy := add_fin fm fk hzb
    refine ⟨fy, l2p5_post hY hz ?_⟩
    rw [add_val fy]; exact rnd_form _

/-- **`log2p1_p5`**: the fast path where the test holds, within `2^5` ulp, and a faithful `slow`
elsewhere: `Log2p1Spec64`. -/
theorem l2p5F_spec (nf : Bool) {Kf slow : Binary64 → Binary64}
    (hK : ∀ X : Binary64, Fin64 X → 2 ^ (-1022 : ℤ) ≤ val X →
      Fin64 (Kf X) ∧ |val (Kf X) - Real.logb 2 (val X)| ≤ 2 ^ (3 : ℤ) * ulp (Real.logb 2 (val X)))
    (hs : Log2p1Spec64 slow 0) : Log2p1Spec64 (l2p5F nf Kf slow) 5 :=
  l2p1_64Shell_spec (fun _ hx hlo _ h1 hn => l2p5Fast_spec nf hK hx hlo h1 hn) hs

end Mathri.Log2p1
