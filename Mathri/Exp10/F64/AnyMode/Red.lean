/-
The reduction of the binary64 `exp10` program of every rounding mode (`Mathri.Exp10.e10Z`): for
a finite binary64 `x` with `|x| < 300` and any mode `m`, with FMA or without, and `λ = log10 2`,

    s = x·LG + SH  is  SH + n/512  with  |x/λ - n/512| ≤ 1/511
    z  is within  2^-60  of  x - n·λ/512,  and  |z| ≤ 1/1698

(`e10Red_spec`), as `Mathri.Exp.expRed_spec` for `exp`; `k·L10H` is exact (`512k` has 19 bits,
`L10H` 32).
-/
module

public import Mathri.Exp10.F64.AnyMode.Fn
import Mathri.Exp.F64.AnyMode.Red
import Mathri.Exp10m1.Real
public import Mathri.Exp2.F64.AnyMode.Red
import Mathri.Exp2.F64.AnyMode.Poly
import Mathri.F64.Err
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp10

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open Mathri.Exp2 (wSH43 wSH43_spec grid_red weakM)
open Mathri.Exp (fmaM_val)

set_option exponentiation.threshold 2000

theorem wLg_spec : Fin64 (d64 wLg10) ∧ val (d64 wLg10) = 7480317065143153 / 2 ^ 51 := by
  obtain ⟨f, v⟩ := of_decodes (w := wLg10) (q := 7480317065143153 / 2 ^ 51) (by decide +kernel)
  refine ⟨f, ?_⟩
  simp only [d64]
  rw [v]; push_cast; ring

theorem wNL10H_spec : Fin64 (d64 wNL10H) ∧ val (d64 wNL10H) = -(2585827973 / 2 ^ 33) := by
  obtain ⟨f, v⟩ := of_decodes (w := wNL10H) (q := -(2585827973 / 2 ^ 33)) (by decide +kernel)
  refine ⟨f, ?_⟩
  simp only [d64]
  rw [v]; push_cast; ring

theorem wNL10L_spec : Fin64 (d64 wNL10L) ∧ val (d64 wNL10L) = -(-4714850240551577 / 2 ^ 91) := by
  obtain ⟨f, v⟩ := of_decodes (w := wNL10L) (q := -(-4714850240551577 / 2 ^ 91)) (by decide +kernel)
  refine ⟨f, ?_⟩
  simp only [d64]
  rw [v]; push_cast; ring

/-- `λ = log 2/log 10`. -/
noncomputable def lam : ℝ := Real.log 2 / Real.log 10

/-- The bounds of `λ` used here. -/
theorem lam_bounds : (30102 / 100000 : ℝ) ≤ lam ∧ lam ≤ 30104 / 100000 ∧
    |(7480317065143153 / 2 ^ 51 : ℝ) * lam - 1| ≤ 1 / 2 ^ 54 ∧
    |lam - 2585827973 / 2 ^ 33| ≤ 1 / 2 ^ 33 ∧
    |2585827973 / 2 ^ 33 + -4714850240551577 / 2 ^ 91 - lam| ≤ 1 / 2 ^ 90 := by
  obtain ⟨hlo, hhi⟩ := Mathri.Real.ln2_mem
  obtain ⟨tlo, thi⟩ := Mathri.Exp10m1.ln10_mem
  unfold Mathri.Real.ln2Lo at hlo
  unfold Mathri.Real.ln2Hi at hhi
  unfold Mathri.Exp10m1.ln10Lo Mathri.Exp10m1.l10N Mathri.Real.ln2N256 Mathri.Exp10m1.l54N at tlo
  unfold Mathri.Exp10m1.ln10Hi Mathri.Exp10m1.l10N Mathri.Real.ln2N256 Mathri.Exp10m1.l54N at thi
  push_cast at hlo hhi tlo thi
  have t0 : 0 < Real.log 10 := by linarith only [tlo]
  have key : ∀ a c e : ℝ, |a - c * Real.log 10| ≤ e * Real.log 10 → |a / Real.log 10 - c| ≤ e := by
    intro a c e h
    rw [show a / Real.log 10 - c = (a - c * Real.log 10) / Real.log 10 by field_simp, abs_div,
      abs_of_pos t0, div_le_iff₀ t0]
    exact h
  unfold lam
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ t0]; linarith only [hlo, thi]
  · rw [div_le_iff₀ t0]; linarith only [hhi, tlo]
  · rw [show (7480317065143153 / 2 ^ 51 : ℝ) * (Real.log 2 / Real.log 10) =
      7480317065143153 / 2 ^ 51 * Real.log 2 / Real.log 10 by ring]
    refine key _ _ _ ?_
    rw [abs_le]; constructor <;> linarith only [hlo, hhi, tlo, thi]
  · refine key _ _ _ ?_
    rw [abs_le]; constructor <;> linarith only [hlo, hhi, tlo, thi]
  · rw [abs_sub_comm]
    refine key _ _ _ ?_
    rw [abs_le]; constructor <;> linarith only [hlo, hhi, tlo, thi]

/-- `x/λ` against `x·LG`. -/
private theorem xinv_err {x : ℝ} (hx : |x| < 300) :
    |x / lam - x * (7480317065143153 / 2 ^ 51)| ≤ 1 / 2 ^ 44 := by
  obtain ⟨hl1, -, hinv, -, -⟩ := lam_bounds
  have hl0 : 0 < lam := by linarith only [hl1]
  have e : x / lam - x * (7480317065143153 / 2 ^ 51) =
      -(x * ((7480317065143153 / 2 ^ 51 : ℝ) * lam - 1)) / lam := by
    field_simp; ring
  rw [e, abs_div, abs_neg, abs_of_pos hl0, div_le_iff₀ hl0]
  have := pm hx.le hinv
  have h2 : (300 : ℝ) * (1 / 2 ^ 54) ≤ 1 / 2 ^ 44 * (30102 / 100000) := by norm_num
  nlinarith only [this, h2, hl1]

/-- `ρ` and `x - n·log 2/512` from `|x/log 2 - X| ≤ 2^-40` and `|X - n/512| ≤ 1/512`. -/
private theorem rho_bound {x X N : ℝ} (hxX : |x / lam - X| ≤ 1 / 2 ^ 40)
    (hXn : |X - N| ≤ 1 / 512) :
    |x / lam - N| ≤ 1 / 511 ∧ |x - N * lam| ≤ 1 / 1700 := by
  obtain ⟨hl1, hl2, -, -, -⟩ := lam_bounds
  have hl0 : 0 < lam := by linarith only [hl1]
  have hr : |x / lam - N| ≤ 1 / 512 + 1 / 2 ^ 40 := by
    have := abs_add_le (x / lam - X) (X - N)
    rw [show x / lam - X + (X - N) = x / lam - N by ring] at this
    linarith only [this, hxX, hXn]
  refine ⟨hr.trans (by norm_num), ?_⟩
  have e : x - N * lam = lam * (x / lam - N) := by field_simp
  rw [e, abs_mul, abs_of_pos hl0]
  have := mul_le_mul hl2 hr (abs_nonneg _) (by norm_num)
  linarith only [this]

/-- The last two roundings of `z`, with numbers. -/
private theorem z_real {x zh ml z N : ℝ} (hN : |N| ≤ 1000)
    (hzt : |x - N * lam| ≤ 1 / 1700)
    (hzh : |zh - (x - N * (2585827973 / 2 ^ 33))| ≤
      1 / 4503599627370496 * |x - N * (2585827973 / 2 ^ 33)| + 1 / 2 ^ 199)
    (hml : |ml - -(N * (-4714850240551577 / 2 ^ 91))| ≤ 1 / 2 ^ 76)
    (hz : |z - (zh + ml)| ≤ 1 / 4503599627370496 * |zh + ml| + 1 / 2 ^ 199) :
    |z| ≤ 1 / 1698 ∧ |z - (x - N * lam)| ≤ 2 / 2 ^ 60 := by
  obtain ⟨-, -, -, hLH, hL⟩ := lam_bounds
  have m1 := pm hN hLH
  have m2 := pm (show |-N| ≤ 1000 by rwa [abs_neg]) hL
  have e1 : x - N * (2585827973 / 2 ^ 33) =
      (x - N * lam) + N * (lam - 2585827973 / 2 ^ 33) := by ring
  have hzhe : |x - N * (2585827973 / 2 ^ 33)| ≤ 1 / 1699 := by
    rw [e1]; refine (abs_add_le _ _).trans ?_; linarith only [hzt, m1]
  have hzh' : |zh - (x - N * (2585827973 / 2 ^ 33))| ≤ 1 / 4503599627370496 * (1 / 1699) +
      1 / 2 ^ 199 := by
    have := mul_le_mul_of_nonneg_left hzhe (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [hzh, this]
  have e2 : zh + ml - (x - N * lam) = (zh - (x - N * (2585827973 / 2 ^ 33))) +
      (ml - -(N * (-4714850240551577 / 2 ^ 91))) +
      -N * (2585827973 / 2 ^ 33 + -4714850240551577 / 2 ^ 91 - lam) := by ring
  have hze : |zh + ml - (x - N * lam)| ≤ 1 / 4503599627370496 * (1 / 1699) +
      1 / 2 ^ 199 + 1 / 2 ^ 76 + 1000 * (1 / 2 ^ 90) := by
    rw [e2]
    have a1 := abs_add_le ((zh - (x - N * (2585827973 / 2 ^ 33))) +
      (ml - -(N * (-4714850240551577 / 2 ^ 91))))
      (-N * (2585827973 / 2 ^ 33 + -4714850240551577 / 2 ^ 91 - lam))
    have a2 := abs_add_le (zh - (x - N * (2585827973 / 2 ^ 33)))
      (ml - -(N * (-4714850240551577 / 2 ^ 91)))
    linarith only [a1, a2, hzh', hml, m2]
  have hzm : |zh + ml| ≤ 1 / 1699 := by
    have := abs_le_of_sub hze; linarith only [this, hzt]
  have hz' : |z - (zh + ml)| ≤ 1 / 4503599627370496 * (1 / 1699) + 1 / 2 ^ 199 := by
    have := mul_le_mul_of_nonneg_left hzm (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [hz, this]
  have hd : |z - (x - N * lam)| ≤ 2 / 2 ^ 60 := by
    have := abs_add_le (z - (zh + ml)) (zh + ml - (x - N * lam))
    rw [show z - (zh + ml) + (zh + ml - (x - N * lam)) = z - (x - N * lam) by ring]
      at this
    linarith only [this, hz', hze]
  refine ⟨?_, hd⟩
  have := abs_le_of_sub hd
  linarith only [this, hzt]

private theorem big1023 {a : ℝ} (h : |a| ≤ 2000) : |a| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (by norm_num)

set_option maxHeartbeats 1000000 in
/-- **The reduction**, in any mode, with FMA (`nf = false`) or without. -/
theorem e10Red_spec (nf : Bool) (m : Mode) {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 300) :
    ∃ n : ℤ, -512000 ≤ n ∧ n ≤ 512000 ∧
      (ExecFloat.Binary.toNatBits (e10S nf m x) : ℤ) % 4503599627370496 = 2251799813685248 + n ∧
      |val x / lam - n / 512| ≤ 1 / 511 ∧
      Fin64 (e10Z nf m x) ∧ |val (e10Z nf m x)| ≤ 1 / 1698 ∧
      |val (e10Z nf m x) - (val x - n / 512 * lam)| ≤ 2 / 2 ^ 60 := by
  obtain ⟨fI, vI⟩ := wLg_spec
  obtain ⟨fH, vH⟩ := wNL10H_spec
  obtain ⟨fL, vL⟩ := wNL10L_spec
  obtain ⟨fS, vS⟩ := wSH43_spec
  have hxi := xinv_err hxa
  have hXI : |val x * (7480317065143153 / 2 ^ 51)| ≤ 997 := by
    rw [abs_mul]; have := hxa.le
    have : (0 : ℝ) ≤ 7480317065143153 / 2 ^ 51 := by norm_num
    rw [abs_of_nonneg this]; nlinarith only [hxa.le, this]
  -- `s`: a real `X` within `2^-40` of `x/log 2`, rounded with `SH`
  obtain ⟨X, hXx, hX1000, fs, vs⟩ : ∃ X : ℝ, |val x / lam - X| ≤ 1 / 2 ^ 40 ∧
      |X| < 1000 ∧ Fin64 (e10S nf m x) ∧
      val (e10S nf m x) = Model.roundAt fmt (X + 13194139533312) m := by
    cases nf
    · obtain ⟨f, v⟩ := fmaM_val m hx fI fS (by
        rw [vI, vS]; refine (abs_add_le _ _).trans ?_
        rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 13194139533312)]
        exact (add_le_add hXI le_rfl).trans (by norm_num))
      refine ⟨val x * (7480317065143153 / 2 ^ 51), hxi.trans (by norm_num),
        by linarith only [hXI], f, ?_⟩
      rw [show e10S false m x = ExecFloat.Binary.fma x (d64 wLg10) (d64 wSH43) m from rfl, v,
        vI, vS]
    · obtain ⟨fp, ep⟩ := mulM_err m hx fI (by rw [vI]; exact big1023 (hXI.trans (by norm_num)))
      rw [vI] at ep
      set p := ExecFloat.Binary.mul x (d64 wLg10) m
      have ep' := weakM ep
      have hp : |val p - val x * (7480317065143153 / 2 ^ 51)| ≤ 1 / 2 ^ 41 := by
        have := mul_le_mul_of_nonneg_left hXI (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
        linarith only [ep', this]
      have hpa : |val p| ≤ 998 := by have := abs_le_of_sub hp; linarith only [this, hXI]
      obtain ⟨f, v⟩ := addM_spec m fp fS (by
        rw [vS]; refine (abs_add_le _ _).trans ?_
        rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 13194139533312)]
        exact (add_le_add hpa le_rfl).trans (by norm_num))
      refine ⟨val p, ?_, by linarith only [hpa], f, ?_⟩
      · have := abs_add_le (val x / lam - val x * (7480317065143153 / 2 ^ 51))
          (val x * (7480317065143153 / 2 ^ 51) - val p)
        rw [show val x / lam - val x * (7480317065143153 / 2 ^ 51) +
          (val x * (7480317065143153 / 2 ^ 51) - val p) = val x / lam - val p by ring,
          abs_sub_comm (val x * _)] at this
        linarith only [this, hxi, hp]
      · rw [show e10S true m x = ExecFloat.Binary.add p (d64 wSH43) m from rfl, v, vS]
  obtain ⟨n, hn1, hn2, hXn, fk, vk, hbits⟩ := grid_red m hX1000 fs vs
  have hk : e10K nf m x = ExecFloat.Binary.sub (e10S nf m x) (d64 wSH43) m := rfl
  rw [← hk] at fk vk
  obtain ⟨hρ, hzt⟩ := rho_bound hXx hXn
  have hN : |(n : ℝ) / 512| ≤ 1000 := by
    have a : (-512000 : ℝ) ≤ n := by exact_mod_cast hn1
    have b : (n : ℝ) ≤ 512000 := by exact_mod_cast hn2
    rw [abs_le]; constructor <;> linarith only [a, b]
  have hxa1 : |val x| ≤ 300 := hxa.le
  have hKH : |(n : ℝ) / 512 * (2585827973 / 2 ^ 33)| ≤ 310 := by
    rw [abs_mul]; have : |(2585827973 / 2 ^ 33 : ℝ)| ≤ 31 / 100 := by norm_num
    nlinarith only [hN, this, abs_nonneg ((n : ℝ) / 512)]
  have hKL : |(n : ℝ) / 512 * (-4714850240551577 / 2 ^ 91)| ≤ 1 / 2 ^ 25 := by
    rw [abs_mul]; have : |(-4714850240551577 / 2 ^ 91 : ℝ)| ≤ 1 / 2 ^ 35 := by norm_num
    nlinarith only [hN, this, abs_nonneg ((n : ℝ) / 512)]
  refine ⟨n, hn1, hn2, hbits, hρ, ?_⟩
  cases nf
  · -- with FMA
    obtain ⟨fzh, vzh⟩ := fmaM_val m fk fH hx (by
      rw [vk, vH]; refine big1023 ((abs_add_le _ _).trans ?_)
      rw [show (n : ℝ) / 512 * -(2585827973 / 2 ^ 33) = -((n : ℝ) / 512 * (2585827973 / 2 ^ 33))
        by ring, abs_neg]
      linarith only [hKH, hxa1])
    set zh := ExecFloat.Binary.fma (e10K false m x) (d64 wNL10H) x m
    rw [vk, vH] at vzh
    have ezh := weakM (by
      have := roundAtM_err m ((n : ℝ) / 512 * -(2585827973 / 2 ^ 33) + val x)
      rw [← vzh] at this
      rwa [show (n : ℝ) / 512 * -(2585827973 / 2 ^ 33) + val x =
        val x - n / 512 * (2585827973 / 2 ^ 33) by ring] at this)
    have hzhb : |val zh| ≤ 1 := by
      have := abs_le_of_sub ezh
      have h2 : |val x - (n : ℝ) / 512 * (2585827973 / 2 ^ 33)| ≤ 1 / 1699 := by
        have e1 : val x - (n : ℝ) / 512 * (2585827973 / 2 ^ 33) =
            (val x - n / 512 * lam) + n / 512 * (lam - 2585827973 / 2 ^ 33) := by
          ring
        obtain ⟨-, -, -, hLH, -⟩ := lam_bounds
        rw [e1]; refine (abs_add_le _ _).trans ?_
        linarith only [hzt, pm hN hLH]
      linarith only [this, h2]
    obtain ⟨fz, vz⟩ := fmaM_val m fk fL fzh (by
      rw [vk, vL]; refine big1023 ((abs_add_le _ _).trans ?_)
      rw [show (n : ℝ) / 512 * -(-4714850240551577 / 2 ^ 91) =
        -((n : ℝ) / 512 * (-4714850240551577 / 2 ^ 91)) by ring, abs_neg]
      linarith only [hKL, hzhb])
    rw [vk, vL] at vz
    have hz : e10Z false m x = ExecFloat.Binary.fma (e10K false m x) (d64 wNL10L) zh m := rfl
    have ez := weakM (by
      have := roundAtM_err m ((n : ℝ) / 512 * -(-4714850240551577 / 2 ^ 91) + val zh)
      rw [← vz] at this
      rwa [show (n : ℝ) / 512 * -(-4714850240551577 / 2 ^ 91) + val zh =
        val zh + -((n : ℝ) / 512 * (-4714850240551577 / 2 ^ 91)) by ring] at this)
    obtain ⟨hza, hzd⟩ := z_real hN hzt ezh (by simp) ez
    rw [hz]
    exact ⟨fz, hza, hzd⟩
  · -- without FMA
    obtain ⟨fkh, vkh⟩ := mulM_exact m fk fH (by
      rw [vk, vH, show (n : ℝ) / 512 * -(2585827973 / 2 ^ 33) =
        -((n : ℝ) / 512 * (2585827973 / 2 ^ 33)) by ring, abs_neg]
      exact big1023 (hKH.trans (by norm_num))) (by
      rw [vk, vH]
      refine ⟨-(n * 2585827973), -42, ?_, ?_, by norm_num⟩
      · rw [show (2 : ℝ) ^ (-42 : ℤ) = 1 / 2 ^ 42 by norm_num]; push_cast; ring
      · rw [abs_lt]; constructor <;> omega)
    rw [vk, vH] at vkh
    set kh := ExecFloat.Binary.mul (e10K true m x) (d64 wNL10H) m
    obtain ⟨fzh, ezh0⟩ := addM_err m hx fkh (by
      rw [vkh]; refine big1023 ((abs_add_le _ _).trans ?_)
      rw [show (n : ℝ) / 512 * -(2585827973 / 2 ^ 33) =
        -((n : ℝ) / 512 * (2585827973 / 2 ^ 33)) by ring, abs_neg]
      linarith only [hKH, hxa1])
    rw [vkh, show val x + (n : ℝ) / 512 * -(2585827973 / 2 ^ 33) =
      val x - n / 512 * (2585827973 / 2 ^ 33) by ring] at ezh0
    have ezh := weakM ezh0
    set zh := ExecFloat.Binary.add x kh m
    have hzhb : |val zh| ≤ 1 := by
      have := abs_le_of_sub ezh
      have h2 : |val x - (n : ℝ) / 512 * (2585827973 / 2 ^ 33)| ≤ 1 / 1699 := by
        have e1 : val x - (n : ℝ) / 512 * (2585827973 / 2 ^ 33) =
            (val x - n / 512 * lam) + n / 512 * (lam - 2585827973 / 2 ^ 33) := by
          ring
        obtain ⟨-, -, -, hLH, -⟩ := lam_bounds
        rw [e1]; refine (abs_add_le _ _).trans ?_
        linarith only [hzt, pm hN hLH]
      linarith only [this, h2]
    obtain ⟨fml, eml0⟩ := mulM_err m fk fL (by
      rw [vk, vL, show (n : ℝ) / 512 * -(-4714850240551577 / 2 ^ 91) =
        -((n : ℝ) / 512 * (-4714850240551577 / 2 ^ 91)) by ring, abs_neg]
      exact big1023 (hKL.trans (by norm_num)))
    rw [vk, vL, show (n : ℝ) / 512 * -(-4714850240551577 / 2 ^ 91) =
      -((n : ℝ) / 512 * (-4714850240551577 / 2 ^ 91)) by ring] at eml0
    set ml := ExecFloat.Binary.mul (e10K true m x) (d64 wNL10L) m
    have hml : |val ml - -((n : ℝ) / 512 * (-4714850240551577 / 2 ^ 91))| ≤ 1 / 2 ^ 76 := by
      rw [abs_neg, u_val] at eml0
      have := mul_le_mul_of_nonneg_left hKL (by norm_num : (0 : ℝ) ≤ 2 * (1 / 2 ^ 53))
      linarith only [eml0, this, η_le]
    have hmla : |val ml| ≤ 1 := by
      have := abs_le_of_sub hml; rw [abs_neg] at this; linarith only [this, hKL]
    obtain ⟨fz, ez0⟩ := addM_err m fzh fml (big1023 ((abs_add_le _ _).trans
      (by linarith only [hzhb, hmla])))
    have hz : e10Z true m x = ExecFloat.Binary.add zh ml m := rfl
    obtain ⟨hza, hzd⟩ := z_real hN hzt ezh hml (weakM ez0)
    rw [hz]
    exact ⟨fz, hza, hzd⟩

end Mathri.Exp10
