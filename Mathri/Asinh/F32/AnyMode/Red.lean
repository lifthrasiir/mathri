/-
The reduction of the FMA-free binary64 `log2` kernel in any rounding mode (`l64nRedM`): with every
rounding in the mode `m`, `wh` is within `2^-50` of `w = z·R - 1` and `|zl| ≤ 2^-58`. The error-free
steps of round-to-nearest are not needed: the bound is coarse, but far below what a faithful
binary32 result needs. `wh` stays zero or at least `2^-81` (every operand is a multiple of
`2^-81`, `roundM_isMul`), so that its high part can be split off.
-/
module

public import Mathri.Asinh.F32.AnyMode.Fn
public import Mathri.Log2.F64.P0.NoFma.Red
public import Mathri.Asinh.F32.Kernel

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 Mathri.Log2 Mathri.NoFma FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
/-- **The reduced argument in any mode.** -/
theorem l64nRedM_spec (m : Mode) {z r : Binary64} (fz : Fin64 z) (fr : Fin64 r)
    (hz7 : 7 / 10 ≤ val z) (hz15 : val z ≤ 3 / 2) (hr0 : 0 < val r)
    (hnr : ∃ n : ℤ, val r = n / 2 ^ 28) (hwb : |val z * val r - 1| ≤ 1 / 256) :
    Fin64 (l64nRedM m z r).1 ∧ Fin64 (l64nRedM m z r).2 ∧
      |val (l64nRedM m z r).1 - (val z * val r - 1)| ≤ 1 / 2 ^ 50 ∧
      |val (l64nRedM m z r).2| ≤ 1 / 2 ^ 58 ∧
      (val (l64nRedM m z r).1 = 0 ∨ 1 / 2 ^ 81 ≤ |val (l64nRedM m z r).1|) ∧
      (val z = 1 → val r = 1 → val (l64nRedM m z r).1 = 0 ∧ val (l64nRedM m z r).2 = 0) := by
  simp only [l64nRedM, add64M, sub64M, mul64M]
  have hzr := abs_le.1 hwb
  have hr1 : val r ≤ 1443 / 1000 := by
    by_contra h
    push Not at h
    have : 7 / 10 * (1443 / 1000) ≤ val z * val r := mul_le_mul hz7 h.le (by norm_num) (by linarith)
    linarith only [this, hzr.2]
  have hr6 : 66 / 100 ≤ val r := by
    by_contra h
    push Not at h
    have : val z * val r ≤ 3 / 2 * (66 / 100) := mul_le_mul hz15 h.le hr0.le (by norm_num)
    linarith only [this, hzr.1]
  obtain ⟨f1, v1⟩ := F64.of_decodes (w := F64.wOne64) (q := 1) (by decide +kernel)
  push_cast at v1
  have hza : |val z| = val z := abs_of_pos (by linarith only [hz7])
  have hra : |val r| = val r := abs_of_pos hr0
  have nrm : ∀ {v : ℝ}, 6 / 10 ≤ v → v = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |v| := fun h =>
    Or.inr (le_trans (by norm_num) (h.trans (le_abs_self _)))
  obtain ⟨fzh, ⟨M1, e1, hM1e, hM1, -⟩, gz, hzl, hzh⟩ :=
    hi_spec fz (nrm (by linarith only [hz7])) 29 ⟨by norm_num, by norm_num⟩
  obtain ⟨frh, -, gr, hrl, hrh⟩ :=
    hi_spec fr (nrm (by linarith only [hr6])) 31 ⟨by norm_num, by norm_num⟩
  rw [show (2 : ℝ) ^ (((29 : ℕ) : ℤ) - 52) = 1 / 2 ^ 23 by norm_num, hza] at hzl
  rw [show (2 : ℝ) ^ (((31 : ℕ) : ℤ) - 52) = 1 / 2 ^ 21 by norm_num, hra] at hrl
  rw [hza] at hzh
  rw [hra] at hrh
  set zh := hi z 29 with hzhd
  set rh := hi r 31 with hrhd
  have hzh0 : 69 / 100 ≤ val zh := by
    have := (abs_le.1 hzl).2; linarith only [this, hz7, hz15]
  have hzhb : val zh ≤ val z := (le_abs_self _).trans hzh
  -- multiples
  have mz : IsMul (-53) (val z) := isMul_half (onGrid_val fz) (by rw [hza]; linarith only [hz7])
  obtain ⟨nr, hnr⟩ := hnr
  have mr : IsMul (-28) (val r) :=
    ⟨nr, by rw [hnr, show (2 : ℝ) ^ (-28 : ℤ) = 1 / 2 ^ 28 by norm_num]; ring⟩
  have mzh : IsMul (-24) (val zh) := isMul_split hM1e (n := 24) (by simpa using hM1) (E := -1)
    (by rw [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num, abs_of_pos (by linarith only [hzh0])]
        linarith only [hzh0]) (by norm_num)
  -- `zo = z - zh`, `rl = r - rh`: exact
  have hzo : |val z - val zh| ≤ 3 / 2 ^ 24 := by linarith only [hzl, hz15]
  obtain ⟨fzo, vzo⟩ := subE m fz fzh (by linarith only [hzo]) gz
  set zo := ExecFloat.Binary.sub z zh m with hzod
  have mzo : IsMul (-53) (val zo) := by rw [vzo]; exact mz.sub (mzh.mono (by norm_num))
  have hzo' : |val zo| ≤ 3 / 2 ^ 24 := by rw [vzo]; exact hzo
  have hrl' : |val r - val rh| ≤ 1443 / 1000 / 2 ^ 21 := by
    have := mul_le_mul_of_nonneg_left hr1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 21)
    linarith only [hrl, this]
  obtain ⟨frl, vrl⟩ := subE m fr frh (by linarith only [hrl']) gr
  set rl := ExecFloat.Binary.sub r rh m with hrld
  have hrl'' : |val rl| ≤ 1443 / 1000 / 2 ^ 21 := by rw [vrl]; exact hrl'
  have hr1' : |val r| ≤ 1443 / 1000 := by rw [hra]; exact hr1
  have hrh1 : |val rh| ≤ 1443 / 1000 := by linarith only [hrh, hr1]
  have hzh1 : |val zh| ≤ 3 / 2 := by rw [abs_of_pos (by linarith only [hzh0])]; linarith only [hzhb, hz15]
  -- `P = zh·r`
  have hZR : |val zo * val r| ≤ 3 / 2 ^ 24 * (1443 / 1000) := pm hzo' hr1'
  have hzhr : val zh * val r - 1 = (val z * val r - 1) - val zo * val r := by rw [vzo]; ring
  have hP1 : |val zh * val r - 1| ≤ 1 / 255 := by
    rw [hzhr]; have := abs_sub (val z * val r - 1) (val zo * val r)
    linarith only [this, hwb, hZR]
  have hPb : |val zh * val r| ≤ 2 := by
    have := abs_le.1 hP1; exact abs_le.2 ⟨by linarith only [this.1], by linarith only [this.2]⟩
  obtain ⟨fP, vP⟩ := mulM_spec m fzh fr (hPb.trans (by norm_num))
  obtain ⟨-, eP, -⟩ := mulS m fzh fr hPb (by norm_num)
  set P := ExecFloat.Binary.mul zh r m with hPd
  have mP : IsMul (-52) (val P) := by
    rw [vP]; exact roundM_isMul m (by norm_num) ((mzh.mul mr).mono (by norm_num))
  -- `A = P - 1`
  have hA1 : |val P - val (d64 F64.wOne64)| ≤ 1 / 254 := by
    rw [v1]
    have e : val P - 1 = (val P - val zh * val r) + (val zh * val r - 1) := by ring
    rw [e]; have := abs_add_le (val P - val zh * val r) (val zh * val r - 1)
    linarith only [this, eP, hP1]
  obtain ⟨fA, vA⟩ := subM_spec m fP f1 (hA1.trans (by norm_num))
  obtain ⟨-, eA, bA⟩ := subS m fP f1 hA1 (by norm_num)
  set A := ExecFloat.Binary.sub P (d64 F64.wOne64) m with hAd
  have mA : IsMul (-52) (val A) := by
    rw [vA, v1]; exact roundM_isMul m (by norm_num) (mP.sub (IsMul.one (by norm_num)))
  rw [v1] at eA
  -- `B = zo·r`
  obtain ⟨fB, vB⟩ := mulM_spec m fzo fr (hZR.trans (by norm_num))
  obtain ⟨-, eB, bB⟩ := mulS m fzo fr hZR (by norm_num)
  set B := ExecFloat.Binary.mul zo r m with hBd
  have mB : IsMul (-81) (val B) := by
    rw [vB]; exact roundM_isMul m (by norm_num) ((mzo.mul mr).mono (by norm_num))
  -- `C = zo·rl`, `BH = zo·rh`, `D = B - BH`, `E = C - D`
  have hC : |val zo * val rl| ≤ 3 / 2 ^ 24 * (1443 / 1000 / 2 ^ 21) := pm hzo' hrl''
  obtain ⟨fC, eC, -⟩ := mulS m fzo frl hC (by norm_num)
  set C := ExecFloat.Binary.mul zo rl m with hCd
  have hBH : |val zo * val rh| ≤ 3 / 2 ^ 24 * (1443 / 1000) := pm hzo' hrh1
  obtain ⟨fBH, eBH, -⟩ := mulS m fzo frh hBH (by norm_num)
  set BH := ExecFloat.Binary.mul zo rh m with hBHd
  have hrlz : val zo * val rl = val zo * val r - val zo * val rh := by rw [vrl]; ring
  have hD : |val B - val BH| ≤ 1 / 2 ^ 42 := by
    have e : val B - val BH = (val B - val zo * val r) + val zo * val rl
        - (val BH - val zo * val rh) := by rw [hrlz]; ring
    rw [e]
    have h1 := abs_sub ((val B - val zo * val r) + val zo * val rl) (val BH - val zo * val rh)
    have h2 := abs_add_le (val B - val zo * val r) (val zo * val rl)
    linarith only [h1, h2, eB, eBH, hC]
  obtain ⟨fD, eD, -⟩ := subS m fB fBH hD (by norm_num)
  set D := ExecFloat.Binary.sub B BH m with hDd
  have hE : |val C - val D| ≤ 1 / 2 ^ 72 := by
    have e : val C - val D = (val C - val zo * val rl) - (val D - (val B - val BH))
        - (val B - val zo * val r) + (val BH - val zo * val rh) := by rw [hrlz]; ring
    rw [e]
    have h1 := abs_add_le ((val C - val zo * val rl) - (val D - (val B - val BH))
        - (val B - val zo * val r)) (val BH - val zo * val rh)
    have h2 := abs_sub ((val C - val zo * val rl) - (val D - (val B - val BH)))
        (val B - val zo * val r)
    have h3 := abs_sub (val C - val zo * val rl) (val D - (val B - val BH))
    linarith only [h1, h2, h3, eC, eD, eB, eBH]
  obtain ⟨fE, -, bE⟩ := subS m fC fD hE (by norm_num)
  set E := ExecFloat.Binary.sub C D m with hEd
  -- `wh = A + B`
  have hAB : |val A + val B| ≤ 1 / 253 := by
    have := abs_add_le (val A) (val B); linarith only [this, bA, bB]
  obtain ⟨fW, vW⟩ := addM_spec m fA fB (hAB.trans (by norm_num))
  obtain ⟨-, eW, -⟩ := addS m fA fB hAB (by norm_num)
  set wh := ExecFloat.Binary.add A B m with hwhd
  have mW : IsMul (-81) (val wh) := by
    rw [vW]; exact roundM_isMul m (by norm_num) ((mA.mono (by norm_num)).add mB)
  -- `zl = ((A - wh) + B) + E`
  have hAW : |val A - val wh| ≤ 1 / 2 ^ 21 := by
    have e : val A - val wh = -(val wh - (val A + val B)) - val B := by ring
    rw [e]; have := abs_sub (-(val wh - (val A + val B))) (val B)
    rw [abs_neg] at this; linarith only [this, eW, bB]
  obtain ⟨fS1, eS1, -⟩ := subS m fA fW hAW (by norm_num)
  set S1 := ExecFloat.Binary.sub A wh m with hS1d
  have hS2 : |val S1 + val B| ≤ 1 / 2 ^ 59 := by
    have e : val S1 + val B = (val S1 - (val A - val wh)) - (val wh - (val A + val B)) := by ring
    rw [e]; have := abs_sub (val S1 - (val A - val wh)) (val wh - (val A + val B))
    linarith only [this, eS1, eW]
  obtain ⟨fS2, -, bS2⟩ := addS m fS1 fB hS2 (by norm_num)
  set S2 := ExecFloat.Binary.add S1 B m with hS2d
  have hZl : |val S2 + val E| ≤ 1 / 2 ^ 58 * (1 - 1 / 2 ^ 50) := by
    have := abs_add_le (val S2) (val E); linarith only [this, bS2, bE]
  obtain ⟨fZl, -, bZl⟩ := addS m fS2 fE hZl (by norm_num)
  refine ⟨fW, fZl, ?_, by linarith only [bZl], ?_, ?_⟩
  · have e : val wh - (val z * val r - 1) = (val wh - (val A + val B)) + (val A - (val P - 1))
        + (val P - val zh * val r) + (val B - val zo * val r) := by rw [vzo]; ring
    rw [e]
    have h1 := abs_add_le ((val wh - (val A + val B)) + (val A - (val P - 1))
        + (val P - val zh * val r)) (val B - val zo * val r)
    have h2 := abs_add_le ((val wh - (val A + val B)) + (val A - (val P - 1)))
        (val P - val zh * val r)
    have h3 := abs_add_le (val wh - (val A + val B)) (val A - (val P - 1))
    linarith only [h1, h2, h3, eW, eA, eP, eB]
  · rcases mW.ge with h | h
    · exact Or.inl h
    · exact Or.inr (le_trans (by norm_num) h)
  · -- `z = R = 1`: `zh = z`, `rh = r`, and every rounding is of `0` or of `±1`
    intro hz1 hr1
    have g0 : Model.roundAt fmt 0 m = 0 := roundAtM_of_onGrid m onGrid_zero
    have ezh : zh = z := hi_one fz hz1 (by norm_num)
    have erh : rh = r := hi_one fr hr1 (by norm_num)
    have vzo0 : val zo = 0 := by rw [vzo, ezh, sub_self]
    have vrl0 : val rl = 0 := by rw [vrl, erh, sub_self]
    have vB0 : val B = 0 := by rw [vB, vzo0, zero_mul, g0]
    have vC0 : val C = 0 := by rw [(mulM_spec m fzo frl (by rw [vzo0, zero_mul, abs_zero]; positivity)).2, vzo0, zero_mul, g0]
    have vBH0 : val BH = 0 := by rw [(mulM_spec m fzo frh (by rw [vzo0, zero_mul, abs_zero]; positivity)).2, vzo0, zero_mul, g0]
    have vD0 : val D = 0 := by rw [(subM_spec m fB fBH (by rw [vB0, vBH0, sub_zero, abs_zero]; positivity)).2, vB0, vBH0, sub_zero, g0]
    have vE0 : val E = 0 := by rw [(subM_spec m fC fD (by rw [vC0, vD0, sub_zero, abs_zero]; positivity)).2, vC0, vD0, sub_zero, g0]
    have vP1 : val P = 1 := by
      rw [vP, ezh, hz1, hr1, mul_one]; exact roundAtM_of_onGrid m one_onGrid
    have vA0 : val A = 0 := by rw [vA, vP1, v1, sub_self, g0]
    have vW0 : val wh = 0 := by rw [vW, vA0, vB0, add_zero, g0]
    have vS10 : val S1 = 0 := by rw [(subM_spec m fA fW (by rw [vA0, vW0, sub_zero, abs_zero]; positivity)).2, vA0, vW0, sub_zero, g0]
    have vS20 : val S2 = 0 := by rw [(addM_spec m fS1 fB (by rw [vS10, vB0, add_zero, abs_zero]; positivity)).2, vS10, vB0, add_zero, g0]
    exact ⟨vW0, by rw [(addM_spec m fS2 fE (by rw [vS20, vE0, add_zero, abs_zero]; positivity)).2, vS20, vE0, add_zero, g0]⟩

end Mathri.Asinh
