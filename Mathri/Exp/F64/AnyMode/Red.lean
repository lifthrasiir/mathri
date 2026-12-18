/-
The reduction of the binary64 `exp` program of every rounding mode (`Mathri.Exp.expZ`): for a
finite binary64 `x` with `|x| < 690` and any mode `m`, with FMA or without,

    s = x·INV + SH  is  SH + n/512  with  |x/log 2 - n/512| ≤ 1/511
    z  is within  2·2^-60  of  x - n·log 2/512,  and  |z| ≤ 1/736

(`expRed_spec`). `s` lands on either neighbour of `x·INV` (rounded, without FMA) in the grid of
`1/512` (`Mathri.Exp2.grid_red`); `k·L2H` is exact (`512k` has 19 bits, `L2H` 34); the two other
roundings of `z` are within `2u·|z|` each.
-/
module

public import Mathri.Exp.F64.AnyMode.Fn
public import Mathri.Exp2.F64.AnyMode.Red
import Mathri.Exp2.F64.AnyMode.Poly
import Mathri.F64.Err
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open Mathri.Exp2 (wSH43 wSH43_spec grid_red weakM)

set_option exponentiation.threshold 2000

/-- `fma` in the mode `m`: one rounding. -/
theorem fmaM_val (m : Mode) {a b c : Binary64} (ha : Fin64 a) (hb : Fin64 b) (hc : Fin64 c)
    (hr : |val a * val b + val c| ≤ 2 ^ (1023 : ℤ)) :
    Fin64 (ExecFloat.Binary.fma a b c m) ∧
      val (ExecFloat.Binary.fma a b c m) = Model.roundAt fmt (val a * val b + val c) m := by
  unfold Fin64 val ExecFloat.Binary.isFinite ExecFloat.Binary.toReal
  rw [ExecFloat.Binary.toModel_fma]
  exact Model.fma_finite_roundAt fmt_ieee ha hb hc (hr.trans big_le_posMax)

theorem wInv_spec : Fin64 (d64 wInvLn2) ∧ val (d64 wInvLn2) = 3248660424278399 / 2 ^ 51 := by
  obtain ⟨f, v⟩ := of_decodes (w := wInvLn2) (q := 3248660424278399 / 2 ^ 51) (by decide +kernel)
  refine ⟨f, ?_⟩
  simp only [d64]
  rw [v]; push_cast; ring

theorem wNL2H_spec : Fin64 (d64 wNL2H) ∧ val (d64 wNL2H) = -(11908177887 / 2 ^ 34) := by
  obtain ⟨f, v⟩ := of_decodes (w := wNL2H) (q := -(11908177887 / 2 ^ 34)) (by decide +kernel)
  refine ⟨f, ?_⟩
  simp only [d64]
  rw [v]; push_cast; ring

theorem wNL2L_spec : Fin64 (d64 wNL2L) ∧ val (d64 wNL2L) = -(1253299021052141 / 2 ^ 86) := by
  obtain ⟨f, v⟩ := of_decodes (w := wNL2L) (q := -(1253299021052141 / 2 ^ 86)) (by decide +kernel)
  refine ⟨f, ?_⟩
  simp only [d64]
  rw [v]; push_cast; ring

/-- The bounds of `log 2` used here. -/
theorem lg_bounds : (6931 / 10000 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 6932 / 10000 ∧
    |(3248660424278399 / 2 ^ 51 : ℝ) * Real.log 2 - 1| ≤ 1 / 2 ^ 55 ∧
    |Real.log 2 - 11908177887 / 2 ^ 34| ≤ 1 / 2 ^ 34 ∧
    |11908177887 / 2 ^ 34 + 1253299021052141 / 2 ^ 86 - Real.log 2| ≤ 1 / 2 ^ 88 := by
  obtain ⟨hlo, hhi⟩ := Mathri.Real.ln2_mem
  unfold Mathri.Real.ln2Lo at hlo
  unfold Mathri.Real.ln2Hi at hhi
  push_cast at hlo hhi
  refine ⟨by linarith only [hlo], by linarith only [hhi], ?_, ?_, ?_⟩ <;> rw [abs_le] <;>
    constructor <;> nlinarith only [hlo, hhi]

/-- `x/log 2` against `x·INV`. -/
private theorem xinv_err {x : ℝ} (hx : |x| < 690) :
    |x / Real.log 2 - x * (3248660424278399 / 2 ^ 51)| ≤ 1 / 2 ^ 45 := by
  obtain ⟨hl1, -, hinv, -, -⟩ := lg_bounds
  have hl0 : 0 < Real.log 2 := by linarith only [hl1]
  have e : x / Real.log 2 - x * (3248660424278399 / 2 ^ 51) =
      -(x * ((3248660424278399 / 2 ^ 51 : ℝ) * Real.log 2 - 1)) / Real.log 2 := by
    field_simp; ring
  rw [e, abs_div, abs_neg, abs_of_pos hl0, div_le_iff₀ hl0]
  have := pm hx.le hinv
  have h2 : (690 : ℝ) * (1 / 2 ^ 55) ≤ 1 / 2 ^ 45 * (6931 / 10000) := by norm_num
  nlinarith only [this, h2, hl1]

/-- `ρ` and `x - n·log 2/512` from `|x/log 2 - X| ≤ 2^-40` and `|X - n/512| ≤ 1/512`. -/
private theorem rho_bound {x X N : ℝ} (hxX : |x / Real.log 2 - X| ≤ 1 / 2 ^ 40)
    (hXn : |X - N| ≤ 1 / 512) :
    |x / Real.log 2 - N| ≤ 1 / 511 ∧ |x - N * Real.log 2| ≤ 1 / 738 := by
  obtain ⟨hl1, hl2, -, -, -⟩ := lg_bounds
  have hl0 : 0 < Real.log 2 := by linarith only [hl1]
  have hr : |x / Real.log 2 - N| ≤ 1 / 512 + 1 / 2 ^ 40 := by
    have := abs_add_le (x / Real.log 2 - X) (X - N)
    rw [show x / Real.log 2 - X + (X - N) = x / Real.log 2 - N by ring] at this
    linarith only [this, hxX, hXn]
  refine ⟨hr.trans (by norm_num), ?_⟩
  have e : x - N * Real.log 2 = Real.log 2 * (x / Real.log 2 - N) := by field_simp
  rw [e, abs_mul, abs_of_pos hl0]
  have := mul_le_mul hl2 hr (abs_nonneg _) (by norm_num)
  linarith only [this]

/-- The last two roundings of `z`, with numbers. -/
private theorem z_real {x zh ml z N : ℝ} (hN : |N| ≤ 1000)
    (hzt : |x - N * Real.log 2| ≤ 1 / 738)
    (hzh : |zh - (x - N * (11908177887 / 2 ^ 34))| ≤
      1 / 4503599627370496 * |x - N * (11908177887 / 2 ^ 34)| + 1 / 2 ^ 199)
    (hml : |ml - -(N * (1253299021052141 / 2 ^ 86))| ≤ 1 / 2 ^ 76)
    (hz : |z - (zh + ml)| ≤ 1 / 4503599627370496 * |zh + ml| + 1 / 2 ^ 199) :
    |z| ≤ 1 / 736 ∧ |z - (x - N * Real.log 2)| ≤ 2 / 2 ^ 60 := by
  obtain ⟨-, -, -, hLH, hL⟩ := lg_bounds
  have m1 := pm hN hLH
  have m2 := pm (show |-N| ≤ 1000 by rwa [abs_neg]) hL
  have e1 : x - N * (11908177887 / 2 ^ 34) =
      (x - N * Real.log 2) + N * (Real.log 2 - 11908177887 / 2 ^ 34) := by ring
  have hzhe : |x - N * (11908177887 / 2 ^ 34)| ≤ 1 / 737 := by
    rw [e1]; refine (abs_add_le _ _).trans ?_; linarith only [hzt, m1]
  have hzh' : |zh - (x - N * (11908177887 / 2 ^ 34))| ≤ 1 / 4503599627370496 * (1 / 737) +
      1 / 2 ^ 199 := by
    have := mul_le_mul_of_nonneg_left hzhe (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [hzh, this]
  have e2 : zh + ml - (x - N * Real.log 2) = (zh - (x - N * (11908177887 / 2 ^ 34))) +
      (ml - -(N * (1253299021052141 / 2 ^ 86))) +
      -N * (11908177887 / 2 ^ 34 + 1253299021052141 / 2 ^ 86 - Real.log 2) := by ring
  have hze : |zh + ml - (x - N * Real.log 2)| ≤ 1 / 4503599627370496 * (1 / 737) +
      1 / 2 ^ 199 + 1 / 2 ^ 76 + 1000 * (1 / 2 ^ 88) := by
    rw [e2]
    have a1 := abs_add_le ((zh - (x - N * (11908177887 / 2 ^ 34))) +
      (ml - -(N * (1253299021052141 / 2 ^ 86))))
      (-N * (11908177887 / 2 ^ 34 + 1253299021052141 / 2 ^ 86 - Real.log 2))
    have a2 := abs_add_le (zh - (x - N * (11908177887 / 2 ^ 34)))
      (ml - -(N * (1253299021052141 / 2 ^ 86)))
    linarith only [a1, a2, hzh', hml, m2]
  have hzm : |zh + ml| ≤ 1 / 737 := by
    have := abs_le_of_sub hze; linarith only [this, hzt]
  have hz' : |z - (zh + ml)| ≤ 1 / 4503599627370496 * (1 / 737) + 1 / 2 ^ 199 := by
    have := mul_le_mul_of_nonneg_left hzm (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [hz, this]
  have hd : |z - (x - N * Real.log 2)| ≤ 2 / 2 ^ 60 := by
    have := abs_add_le (z - (zh + ml)) (zh + ml - (x - N * Real.log 2))
    rw [show z - (zh + ml) + (zh + ml - (x - N * Real.log 2)) = z - (x - N * Real.log 2) by ring]
      at this
    linarith only [this, hz', hze]
  refine ⟨?_, hd⟩
  have := abs_le_of_sub hd
  linarith only [this, hzt]

private theorem big1023 {a : ℝ} (h : |a| ≤ 2000) : |a| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (by norm_num)

set_option maxHeartbeats 1000000 in
/-- **The reduction**, in any mode, with FMA (`nf = false`) or without. -/
theorem expRed_spec (nf : Bool) (m : Mode) {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 690) :
    ∃ n : ℤ, -512000 ≤ n ∧ n ≤ 512000 ∧
      (ExecFloat.Binary.toNatBits (expS nf m x) : ℤ) % 4503599627370496 = 2251799813685248 + n ∧
      |val x / Real.log 2 - n / 512| ≤ 1 / 511 ∧
      Fin64 (expZ nf m x) ∧ |val (expZ nf m x)| ≤ 1 / 736 ∧
      |val (expZ nf m x) - (val x - n / 512 * Real.log 2)| ≤ 2 / 2 ^ 60 := by
  obtain ⟨fI, vI⟩ := wInv_spec
  obtain ⟨fH, vH⟩ := wNL2H_spec
  obtain ⟨fL, vL⟩ := wNL2L_spec
  obtain ⟨fS, vS⟩ := wSH43_spec
  have hxi := xinv_err hxa
  have hXI : |val x * (3248660424278399 / 2 ^ 51)| ≤ 996 := by
    rw [abs_mul]; have := hxa.le
    have : (0 : ℝ) ≤ 3248660424278399 / 2 ^ 51 := by norm_num
    rw [abs_of_nonneg this]; nlinarith only [hxa.le, this]
  -- `s`: a real `X` within `2^-40` of `x/log 2`, rounded with `SH`
  obtain ⟨X, hXx, hX1000, fs, vs⟩ : ∃ X : ℝ, |val x / Real.log 2 - X| ≤ 1 / 2 ^ 40 ∧
      |X| < 1000 ∧ Fin64 (expS nf m x) ∧
      val (expS nf m x) = Model.roundAt fmt (X + 13194139533312) m := by
    cases nf
    · obtain ⟨f, v⟩ := fmaM_val m hx fI fS (by
        rw [vI, vS]; refine (abs_add_le _ _).trans ?_
        rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 13194139533312)]
        exact (add_le_add hXI le_rfl).trans (by norm_num))
      refine ⟨val x * (3248660424278399 / 2 ^ 51), hxi.trans (by norm_num),
        by linarith only [hXI], f, ?_⟩
      rw [show expS false m x = ExecFloat.Binary.fma x (d64 wInvLn2) (d64 wSH43) m from rfl, v,
        vI, vS]
    · obtain ⟨fp, ep⟩ := mulM_err m hx fI (by rw [vI]; exact big1023 (hXI.trans (by norm_num)))
      rw [vI] at ep
      set p := ExecFloat.Binary.mul x (d64 wInvLn2) m
      have ep' := weakM ep
      have hp : |val p - val x * (3248660424278399 / 2 ^ 51)| ≤ 1 / 2 ^ 41 := by
        have := mul_le_mul_of_nonneg_left hXI (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
        linarith only [ep', this]
      have hpa : |val p| ≤ 997 := by have := abs_le_of_sub hp; linarith only [this, hXI]
      obtain ⟨f, v⟩ := addM_spec m fp fS (by
        rw [vS]; refine (abs_add_le _ _).trans ?_
        rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 13194139533312)]
        exact (add_le_add hpa le_rfl).trans (by norm_num))
      refine ⟨val p, ?_, by linarith only [hpa], f, ?_⟩
      · have := abs_add_le (val x / Real.log 2 - val x * (3248660424278399 / 2 ^ 51))
          (val x * (3248660424278399 / 2 ^ 51) - val p)
        rw [show val x / Real.log 2 - val x * (3248660424278399 / 2 ^ 51) +
          (val x * (3248660424278399 / 2 ^ 51) - val p) = val x / Real.log 2 - val p by ring,
          abs_sub_comm (val x * _)] at this
        linarith only [this, hxi, hp]
      · rw [show expS true m x = ExecFloat.Binary.add p (d64 wSH43) m from rfl, v, vS]
  obtain ⟨n, hn1, hn2, hXn, fk, vk, hbits⟩ := grid_red m hX1000 fs vs
  have hk : expK nf m x = ExecFloat.Binary.sub (expS nf m x) (d64 wSH43) m := rfl
  rw [← hk] at fk vk
  obtain ⟨hρ, hzt⟩ := rho_bound hXx hXn
  have hN : |(n : ℝ) / 512| ≤ 1000 := by
    have a : (-512000 : ℝ) ≤ n := by exact_mod_cast hn1
    have b : (n : ℝ) ≤ 512000 := by exact_mod_cast hn2
    rw [abs_le]; constructor <;> linarith only [a, b]
  have hxa1 : |val x| ≤ 690 := hxa.le
  have hKH : |(n : ℝ) / 512 * (11908177887 / 2 ^ 34)| ≤ 700 := by
    rw [abs_mul]; have : |(11908177887 / 2 ^ 34 : ℝ)| ≤ 7 / 10 := by norm_num
    nlinarith only [hN, this, abs_nonneg ((n : ℝ) / 512)]
  have hKL : |(n : ℝ) / 512 * (1253299021052141 / 2 ^ 86)| ≤ 1 / 2 ^ 25 := by
    rw [abs_mul]; have : |(1253299021052141 / 2 ^ 86 : ℝ)| ≤ 1 / 2 ^ 35 := by norm_num
    nlinarith only [hN, this, abs_nonneg ((n : ℝ) / 512)]
  refine ⟨n, hn1, hn2, hbits, hρ, ?_⟩
  cases nf
  · -- with FMA
    obtain ⟨fzh, vzh⟩ := fmaM_val m fk fH hx (by
      rw [vk, vH]; refine big1023 ((abs_add_le _ _).trans ?_)
      rw [show (n : ℝ) / 512 * -(11908177887 / 2 ^ 34) = -((n : ℝ) / 512 * (11908177887 / 2 ^ 34))
        by ring, abs_neg]
      linarith only [hKH, hxa1])
    set zh := ExecFloat.Binary.fma (expK false m x) (d64 wNL2H) x m
    rw [vk, vH] at vzh
    have ezh := weakM (by
      have := roundAtM_err m ((n : ℝ) / 512 * -(11908177887 / 2 ^ 34) + val x)
      rw [← vzh] at this
      rwa [show (n : ℝ) / 512 * -(11908177887 / 2 ^ 34) + val x =
        val x - n / 512 * (11908177887 / 2 ^ 34) by ring] at this)
    have hzhb : |val zh| ≤ 1 := by
      have := abs_le_of_sub ezh
      have h2 : |val x - (n : ℝ) / 512 * (11908177887 / 2 ^ 34)| ≤ 1 / 737 := by
        have e1 : val x - (n : ℝ) / 512 * (11908177887 / 2 ^ 34) =
            (val x - n / 512 * Real.log 2) + n / 512 * (Real.log 2 - 11908177887 / 2 ^ 34) := by
          ring
        obtain ⟨-, -, -, hLH, -⟩ := lg_bounds
        rw [e1]; refine (abs_add_le _ _).trans ?_
        linarith only [hzt, pm hN hLH]
      linarith only [this, h2]
    obtain ⟨fz, vz⟩ := fmaM_val m fk fL fzh (by
      rw [vk, vL]; refine big1023 ((abs_add_le _ _).trans ?_)
      rw [show (n : ℝ) / 512 * -(1253299021052141 / 2 ^ 86) =
        -((n : ℝ) / 512 * (1253299021052141 / 2 ^ 86)) by ring, abs_neg]
      linarith only [hKL, hzhb])
    rw [vk, vL] at vz
    have hz : expZ false m x = ExecFloat.Binary.fma (expK false m x) (d64 wNL2L) zh m := rfl
    have ez := weakM (by
      have := roundAtM_err m ((n : ℝ) / 512 * -(1253299021052141 / 2 ^ 86) + val zh)
      rw [← vz] at this
      rwa [show (n : ℝ) / 512 * -(1253299021052141 / 2 ^ 86) + val zh =
        val zh + -((n : ℝ) / 512 * (1253299021052141 / 2 ^ 86)) by ring] at this)
    obtain ⟨hza, hzd⟩ := z_real hN hzt ezh (by simp) ez
    rw [hz]
    exact ⟨fz, hza, hzd⟩
  · -- without FMA
    obtain ⟨fkh, vkh⟩ := mulM_exact m fk fH (by
      rw [vk, vH, show (n : ℝ) / 512 * -(11908177887 / 2 ^ 34) =
        -((n : ℝ) / 512 * (11908177887 / 2 ^ 34)) by ring, abs_neg]
      exact big1023 (hKH.trans (by norm_num))) (by
      rw [vk, vH]
      refine ⟨-(n * 11908177887), -43, ?_, ?_, by norm_num⟩
      · rw [show (2 : ℝ) ^ (-43 : ℤ) = 1 / 2 ^ 43 by norm_num]; push_cast; ring
      · rw [abs_lt]; constructor <;> omega)
    rw [vk, vH] at vkh
    set kh := ExecFloat.Binary.mul (expK true m x) (d64 wNL2H) m
    obtain ⟨fzh, ezh0⟩ := addM_err m hx fkh (by
      rw [vkh]; refine big1023 ((abs_add_le _ _).trans ?_)
      rw [show (n : ℝ) / 512 * -(11908177887 / 2 ^ 34) =
        -((n : ℝ) / 512 * (11908177887 / 2 ^ 34)) by ring, abs_neg]
      linarith only [hKH, hxa1])
    rw [vkh, show val x + (n : ℝ) / 512 * -(11908177887 / 2 ^ 34) =
      val x - n / 512 * (11908177887 / 2 ^ 34) by ring] at ezh0
    have ezh := weakM ezh0
    set zh := ExecFloat.Binary.add x kh m
    have hzhb : |val zh| ≤ 1 := by
      have := abs_le_of_sub ezh
      have h2 : |val x - (n : ℝ) / 512 * (11908177887 / 2 ^ 34)| ≤ 1 / 737 := by
        have e1 : val x - (n : ℝ) / 512 * (11908177887 / 2 ^ 34) =
            (val x - n / 512 * Real.log 2) + n / 512 * (Real.log 2 - 11908177887 / 2 ^ 34) := by
          ring
        obtain ⟨-, -, -, hLH, -⟩ := lg_bounds
        rw [e1]; refine (abs_add_le _ _).trans ?_
        linarith only [hzt, pm hN hLH]
      linarith only [this, h2]
    obtain ⟨fml, eml0⟩ := mulM_err m fk fL (by
      rw [vk, vL, show (n : ℝ) / 512 * -(1253299021052141 / 2 ^ 86) =
        -((n : ℝ) / 512 * (1253299021052141 / 2 ^ 86)) by ring, abs_neg]
      exact big1023 (hKL.trans (by norm_num)))
    rw [vk, vL, show (n : ℝ) / 512 * -(1253299021052141 / 2 ^ 86) =
      -((n : ℝ) / 512 * (1253299021052141 / 2 ^ 86)) by ring] at eml0
    set ml := ExecFloat.Binary.mul (expK true m x) (d64 wNL2L) m
    have hml : |val ml - -((n : ℝ) / 512 * (1253299021052141 / 2 ^ 86))| ≤ 1 / 2 ^ 76 := by
      rw [abs_neg, u_val] at eml0
      have := mul_le_mul_of_nonneg_left hKL (by norm_num : (0 : ℝ) ≤ 2 * (1 / 2 ^ 53))
      linarith only [eml0, this, η_le]
    have hmla : |val ml| ≤ 1 := by
      have := abs_le_of_sub hml; rw [abs_neg] at this; linarith only [this, hKL]
    obtain ⟨fz, ez0⟩ := addM_err m fzh fml (big1023 ((abs_add_le _ _).trans
      (by linarith only [hzhb, hmla])))
    have hz : expZ true m x = ExecFloat.Binary.add zh ml m := rfl
    obtain ⟨hza, hzd⟩ := z_real hN hzt ezh hml (weakM ez0)
    rw [hz]
    exact ⟨fz, hza, hzd⟩

end Mathri.Exp
