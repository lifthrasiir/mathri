/-
The last steps of the binary64 `exp2` program of every rounding mode: with FMA,
`fixFma m t q = fixR m (t·q + t)`, and without, `fixNoFma m t q = fixR m (t + a)` for `a` the
product `t·q` rounded in `m` (`fixFma_val`, `fixNoFma_val`), for `t` a positive binary64 in
`[2^-1000, 2^1001]` and `|q| ≤ 1/499`: `t - y` is exact (Sterbenz) and so is `e + e`.
-/
module

public import Mathri.Exp2.F64.AnyMode.Fn
public import Mathri.F64.ModeFix
import Mathri.F64.FastSum
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Exp2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

private theorem fmaM_val (m : Mode) {a b c : Binary64} (ha : Fin64 a) (hb : Fin64 b) (hc : Fin64 c)
    (hr : |val a * val b + val c| ≤ 2 ^ (1023 : ℤ)) :
    Fin64 (ExecFloat.Binary.fma a b c m) ∧
      val (ExecFloat.Binary.fma a b c m) = Model.roundAt fmt (val a * val b + val c) m := by
  unfold Fin64 val ExecFloat.Binary.isFinite ExecFloat.Binary.toReal
  rw [ExecFloat.Binary.toModel_fma]
  exact Model.fma_finite_roundAt fmt_ieee ha hb hc (hr.trans big_le_posMax)

private theorem two_eta_le {t : ℝ} (ht : (2 : ℝ) ^ (-1000 : ℤ) ≤ t) : 2 * η ≤ t / 2 ^ 70 := by
  have : 2 * η = 2 ^ (-1000 : ℤ) / 2 ^ 74 := by
    unfold η
    rw [show (2 : ℝ) ^ (-1000 : ℤ) = 2 ^ (-1075 : ℤ) * 2 ^ (75 : ℤ) by
      rw [← zpow_add₀ (by norm_num)]; norm_num]
    norm_num
  rw [this]
  have h0 : (0 : ℝ) < 2 ^ (-1000 : ℤ) := two_zpow_pos _
  have : (2 : ℝ) ^ (-1000 : ℤ) / 2 ^ 74 ≤ 2 ^ (-1000 : ℤ) / 2 ^ 70 :=
    div_le_div_of_nonneg_left h0.le (by norm_num) (by norm_num)
  exact this.trans (div_le_div_of_nonneg_right ht (by norm_num))

private theorem big1001 : (2 : ℝ) ^ (1001 : ℤ) * 3 ≤ 2 ^ (1023 : ℤ) := by
  rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1001 : ℤ) * 2 ^ (22 : ℤ) by
    rw [← zpow_add₀ (by norm_num)]; norm_num]
  have := two_zpow_pos 1001
  have h22 : (3 : ℝ) ≤ 2 ^ (22 : ℤ) := by norm_num
  exact mul_le_mul_of_nonneg_left h22 this.le

/-- Where `y` rounds `V ≈ t·(1 + q)`: `t - y` is exact. -/
private theorem y_near {m : Mode} {t V : ℝ} (ht : (2 : ℝ) ^ (-1000 : ℤ) ≤ t)
    (hV1 : t * (1 - 1 / 400) ≤ V) (hV2 : V ≤ t * (1 + 1 / 400)) :
    t * (99 / 100) ≤ Model.roundAt fmt V m ∧ Model.roundAt fmt V m ≤ t * (101 / 100) := by
  have he := roundAtM_err m V
  have hη := two_eta_le ht
  have hV0 : 0 ≤ V := by have := two_zpow_pos (-1000); nlinarith only [hV1, ht, this]
  rw [abs_of_nonneg hV0, u_val] at he
  have ht0 : 0 ≤ t := (two_zpow_pos _).le.trans ht
  obtain ⟨a, b⟩ := abs_le.1 he
  constructor <;> nlinarith only [a, b, hV1, hV2, hη, ht0]

/-- **The correction with FMA** computes `fixR m (t·q + t)`. -/
theorem fixFma_val (m : Mode) {t q : Binary64} (ft : Fin64 t) (fq : Fin64 q)
    (ht1 : (2 : ℝ) ^ (-1000 : ℤ) ≤ val t) (ht2 : val t ≤ 2 ^ (1001 : ℤ)) (hq : |val q| ≤ 1 / 499) :
    Fin64 (fixFma m t q) ∧ val (fixFma m t q) = fixR m (val t * val q + val t) := by
  set T := val t
  set V := T * val q + T with hVd
  have ht0 : 0 < T := lt_of_lt_of_le (two_zpow_pos _) ht1
  have hq' := abs_le.1 hq
  have hV1 : T * (1 - 1 / 400) ≤ V := by nlinarith only [hq'.1, ht0]
  have hV2 : V ≤ T * (1 + 1 / 400) := by nlinarith only [hq'.2, ht0]
  have hbig := big1001
  have hVb : |V| ≤ 2 ^ (1023 : ℤ) := by
    rw [abs_le]; constructor <;> nlinarith only [hV1, hV2, ht2, ht0, hbig]
  obtain ⟨fy, vy⟩ := fmaM_val m ft fq ft hVb
  set y := ExecFloat.Binary.fma t q t m
  obtain ⟨hy1, hy2⟩ := y_near (m := m) ht1 hV1 hV2
  rw [← vy] at hy1 hy2
  -- d = t - y, exactly
  have hg : OnGrid (T - val y) := by
    have := sterbenz (onGrid_val ft) (onGrid_val fy) (by linarith only [hy1, ht0])
      (by linarith only [hy2, ht0])
    rw [← this]; exact onGrid_roundAt _
  obtain ⟨fd, vd⟩ := subM_exact m ft fy (by
    rw [abs_le]; constructor <;> linarith only [hy1, hy2, ht0, ht2, hbig, two_zpow_pos 1001]) hg
  set d := ExecFloat.Binary.sub t y m
  -- e = RM(V - y)
  have hVy : |V - val y| ≤ T / 100 := by
    have he := roundAtM_err m V
    rw [← vy, abs_of_nonneg (a := V) (by linarith only [hV1, ht0]), u_val] at he
    have hη := two_eta_le ht1
    rw [abs_sub_comm]
    have : 0 ≤ V := by linarith only [hV1, ht0]
    nlinarith only [he, hη, hV2, ht0, this]
  have hfe : |T * val q + val d| ≤ 2 ^ (1023 : ℤ) := by
    rw [vd, show T * val q + (T - val y) = V - val y by rw [hVd]; ring]
    exact hVy.trans (by linarith only [ht2, ht0, hbig, two_zpow_pos 1001])
  obtain ⟨fe, ve⟩ := fmaM_val m ft fq fd hfe
  rw [vd, show T * val q + (T - val y) = V - val y by rw [hVd]; ring] at ve
  set e := ExecFloat.Binary.fma t q d m
  -- |e| ≤ T/100
  have hea : |val e| ≤ T / 50 := by
    have he := roundAtM_err m (V - val y)
    rw [← ve, u_val] at he
    have hη := two_eta_le ht1
    have := abs_le_of_sub he
    have h2 := mul_le_mul_of_nonneg_left hVy (by norm_num : (0 : ℝ) ≤ 2 * (1 / 2 ^ 53))
    linarith only [this, h2, hη, hVy, ht0]
  have two := of_decodes (w := wTwo) (q := 2) (by decide +kernel)
  have v2 : val (d64 wTwo) = 2 := by exact_mod_cast two.2
  obtain ⟨fr, vr⟩ := fmaM_val m two.1 fe fy (by
    rw [v2]
    have := abs_add_le (2 * val e) (val y)
    rw [abs_mul, abs_two] at this
    rw [abs_of_pos (by linarith only [hy1, ht0] : 0 < val y)] at this
    linarith only [this, hea, hy2, ht0, ht2, hbig, two_zpow_pos 1001])
  refine ⟨fr, ?_⟩
  change val (ExecFloat.Binary.fma (d64 wTwo) e y m) = _
  rw [vr, v2, ve, vy]
  unfold fixR
  rw [add_comm]

/-- **The correction without FMA** computes `fixR m (t + a)` for `a = t·q` rounded in `m`, within
`2u·|t·q| + 2η` of it. -/
theorem fixNoFma_val (m : Mode) {t q : Binary64} (ft : Fin64 t) (fq : Fin64 q)
    (ht1 : (2 : ℝ) ^ (-1000 : ℤ) ≤ val t) (ht2 : val t ≤ 2 ^ (1001 : ℤ)) (hq : |val q| ≤ 1 / 499) :
    Fin64 (fixNoFma m t q) ∧ ∃ a : ℝ, |a - val t * val q| ≤ 2 * u * |val t * val q| + 2 * η ∧
      val (fixNoFma m t q) = fixR m (val t + a) := by
  set T := val t
  have ht0 : 0 < T := lt_of_lt_of_le (two_zpow_pos _) ht1
  have hbig := big1001
  have h1001 := two_zpow_pos 1001
  have htq : |T * val q| ≤ T / 499 := by
    rw [abs_mul, abs_of_pos ht0]; nlinarith only [hq, ht0]
  obtain ⟨fa, va⟩ := mulM_spec m ft fq (htq.trans (by linarith only [ht0, ht2, hbig, h1001]))
  set a := ExecFloat.Binary.mul t q m
  have hae := roundAtM_err m (T * val q)
  rw [← va] at hae
  have hη := two_eta_le ht1
  have haa : |val a| ≤ T / 400 := by
    have := abs_le_of_sub hae
    have h2 := mul_le_mul_of_nonneg_left htq (by rw [u_val]; norm_num : (0 : ℝ) ≤ 2 * u)
    rw [u_val] at h2 this
    linarith only [this, h2, hη, htq, ht0]
  set V := T + val a with hVd
  have hV1 : T * (1 - 1 / 400) ≤ V := by linarith only [(abs_le.1 haa).1]
  have hV2 : V ≤ T * (1 + 1 / 400) := by linarith only [(abs_le.1 haa).2]
  obtain ⟨fy, vy⟩ := addM_spec m ft fa (by
    rw [abs_le]; constructor <;> linarith only [hV1, hV2, ht0, ht2, hbig, h1001])
  set y := ExecFloat.Binary.add t a m
  obtain ⟨hy1, hy2⟩ := y_near (m := m) ht1 hV1 hV2
  rw [← vy] at hy1 hy2
  have hg : OnGrid (T - val y) := by
    have := sterbenz (onGrid_val ft) (onGrid_val fy) (by linarith only [hy1, ht0])
      (by linarith only [hy2, ht0])
    rw [← this]; exact onGrid_roundAt _
  obtain ⟨fd, vd⟩ := subM_exact m ft fy (by
    rw [abs_le]; constructor <;> linarith only [hy1, hy2, ht0, ht2, hbig, h1001]) hg
  set d := ExecFloat.Binary.sub t y m
  have hVy : |V - val y| ≤ T / 100 := by
    have he := roundAtM_err m V
    rw [← vy, abs_of_nonneg (a := V) (by linarith only [hV1, ht0]), u_val] at he
    rw [abs_sub_comm]
    have : 0 ≤ V := by linarith only [hV1, ht0]
    nlinarith only [he, hη, hV2, ht0, this]
  obtain ⟨fe, ve⟩ := addM_spec m fd fa (by
    rw [vd, show T - val y + val a = V - val y by rw [hVd]; ring]
    exact hVy.trans (by linarith only [ht2, ht0, hbig, h1001]))
  rw [vd, show T - val y + val a = V - val y by rw [hVd]; ring] at ve
  set e := ExecFloat.Binary.add d a m
  have hea : |val e| ≤ T / 50 := by
    have he := roundAtM_err m (V - val y)
    rw [← ve, u_val] at he
    have := abs_le_of_sub he
    have h2 := mul_le_mul_of_nonneg_left hVy (by norm_num : (0 : ℝ) ≤ 2 * (1 / 2 ^ 53))
    linarith only [this, h2, hη, hVy, ht0]
  obtain ⟨fee, vee⟩ := addM_exact m fe fe (by
    rw [abs_le]; constructor <;> linarith only [(abs_le.1 hea).1, (abs_le.1 hea).2, ht0, ht2,
      hbig, h1001])
    (by rw [← two_mul]; exact onGrid_two_mul (onGrid_val fe))
  obtain ⟨fr, vr⟩ := addM_spec m fy fee (by
    rw [vee]
    rw [abs_le]; constructor <;> linarith only [(abs_le.1 hea).1, (abs_le.1 hea).2, hy1, hy2,
      ht0, ht2, hbig, h1001])
  refine ⟨fr, val a, hae, ?_⟩
  change val (ExecFloat.Binary.add y (ExecFloat.Binary.add e e m) m) = _
  rw [vr, vee, ve, vy]
  unfold fixR
  rw [← two_mul]

end Mathri.Exp2
