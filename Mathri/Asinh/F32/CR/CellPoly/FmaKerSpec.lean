/-
The kernels with FMA of the CellPoly `asinhf`, `acoshf` and `atanhf` at `a = |x|`
(`cpKerAsF_spec`, `cpKerAcF_spec`, `cpKerAtF_spec`): within `3·2^-50·F(a)` of `F(a)`
(`Mathri.TMD.asinhfCellB`), as the kernels without FMA (`Mathri.Asinh.cpKerAs_spec` and the like,
whose proofs these are with `cpLogF_spec` for `cpLog_spec`).

The argument `u` of `log(1 + u)` (`Mathri.Asinh.asinhArgM_spec` and the like) has `log(1 + u)`
within `4`, `5` and `3·2^-52` (relative) of `arsinh a`, `arcosh a` and `2·artanh a`; the logarithm
adds `6.5·2^-52` (`cpLogF_spec`), and `atanh`'s halving is exact.
-/
module

public import Mathri.Asinh.F32.CR.CellPoly.FmaKer
public import Mathri.Asinh.F32.CR.CellPoly.TMD
import Mathri.Asinh.F32.AnyMode.Arg
import Mathri.Asinh.F32.AnyMode.ArgCosh
import Mathri.Asinh.F32.AnyMode.ArgTanh
import Mathri.F64.Ops
import Mathri.F64.Mode

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- The logarithm's error and the argument's, together. -/
private theorem cp_comb {y L G c : ℝ} (hc : c ≤ 5) (hG : 0 < G)
    (hy : |y - L| ≤ 13 / 2 / 2 ^ 52 * L) (hL : |L - G| ≤ c / 2 ^ 52 * G) :
    |y - G| ≤ 23 / 2 / 2 ^ 52 * G + 1 / 2 ^ 90 * G := by
  have hc' : c / 2 ^ 52 * G ≤ 5 / 2 ^ 52 * G :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc (by norm_num)) hG.le
  have h1 := abs_le.1 hL
  have h2 := abs_le.1 hy
  have t := abs_sub_le y L G
  have hLG : L ≤ G + 5 / 2 ^ 52 * G := by linarith only [h1.2, hc']
  have : 13 / 2 / 2 ^ 52 * L ≤ 13 / 2 / 2 ^ 52 * (G + 5 / 2 ^ 52 * G) :=
    mul_le_mul_of_nonneg_left hLG (by norm_num)
  linarith only [t, hy, hL, hc', this, hG]

private theorem cp_cellB {d G : ℝ} (hG : 0 < G) (h : d ≤ 23 / 2 / 2 ^ 52 * G + 1 / 2 ^ 90 * G) :
    d ≤ Mathri.TMD.asinhfCellB G := by
  unfold Mathri.TMD.asinhfCellB; linarith only [h, hG]

private theorem cp_abs {a : Binary32} (ha : F32.Fin32 a) : F32.val a < 2 ^ 128 := by
  have h := F32.abs_val_le_max ha
  have hm : F32.maxR < 2 ^ 128 := by rw [F32.maxR, F32.posMax_eq]; norm_num
  linarith only [(abs_le.1 h).2, hm]

/-- **asinh**: the kernel at `|x| ≥ 2^-12`. -/
theorem cpKerAsF_spec (m : Mode) {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ}
    (hF : CPWordsFacts W c2 c3 c4 c5 c6 c7) (hP : CPPolyOK c2 c3 c4 c5 c6 c7) {ax : BitVec 32}
    (ha : F32.Fin32 (ExecFloat.Binary.ofNatBits ax.toNat : Binary32))
    (h0 : 1 / 2 ^ 12 ≤ F32.val (ExecFloat.Binary.ofNatBits ax.toNat : Binary32)) :
    Fin64 (cpKerAsF m W ax) ∧
      |val (cpKerAsF m W ax) - Real.arsinh (F32.val (ExecFloat.Binary.ofNatBits ax.toNat))| ≤
        Mathri.TMD.asinhfCellB (Real.arsinh (F32.val (ExecFloat.Binary.ofNatBits ax.toNat))) := by
  obtain ⟨fa, va⟩ := extM_spec m ha
  have hA1 := cp_abs ha
  obtain ⟨fu, u0, u1, eu⟩ := asinhArgM_spec m fa (by rw [va]; exact h0) (by rw [va]; exact hA1)
  rw [va] at eu
  have e : cpKerAsF m W ax = cpLogFM m W (ExecFloat.Binary.add (extM m
      (ExecFloat.Binary.ofNatBits ax.toNat)) (ExecFloat.Binary.div (ExecFloat.Binary.mul
        (extM m (ExecFloat.Binary.ofNatBits ax.toNat)) (extM m (ExecFloat.Binary.ofNatBits ax.toNat))
          m) (ExecFloat.Binary.add (f64w wOne) (ExecFloat.Binary.sqrt (ExecFloat.Binary.add
            (f64w wOne) (ExecFloat.Binary.mul (extM m (ExecFloat.Binary.ofNatBits ax.toNat))
              (extM m (ExecFloat.Binary.ofNatBits ax.toNat)) m) m) m) m) m) m) := rfl
  rw [e]
  obtain ⟨fy, ey⟩ := cpLogF_spec m hF hP fu u0 u1
  have hG : 0 < Real.arsinh (F32.val (ExecFloat.Binary.ofNatBits ax.toNat : Binary32)) :=
    Real.arsinh_pos_iff.2 (by linarith only [h0])
  exact ⟨fy, cp_cellB hG (cp_comb (by norm_num) hG ey eu)⟩

/-- **acosh**: the kernel at `x > 1`. -/
theorem cpKerAcF_spec (m : Mode) {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ}
    (hF : CPWordsFacts W c2 c3 c4 c5 c6 c7) (hP : CPPolyOK c2 c3 c4 c5 c6 c7) {ax : BitVec 32}
    (ha : F32.Fin32 (ExecFloat.Binary.ofNatBits ax.toNat : Binary32))
    (h0 : 1 + 1 / 2 ^ 23 ≤ F32.val (ExecFloat.Binary.ofNatBits ax.toNat : Binary32)) :
    Fin64 (cpKerAcF m W ax) ∧
      |val (cpKerAcF m W ax) - Real.arcosh (F32.val (ExecFloat.Binary.ofNatBits ax.toNat))| ≤
        Mathri.TMD.asinhfCellB (Real.arcosh (F32.val (ExecFloat.Binary.ofNatBits ax.toNat))) := by
  obtain ⟨fa, va⟩ := extM_spec m ha
  have hA1 := cp_abs ha
  obtain ⟨fu, u0, u1, eu⟩ := acoshArgM_spec m fa (by rw [va]; exact h0) (by rw [va]; exact hA1)
  rw [va] at eu
  set X := extM m (ExecFloat.Binary.ofNatBits ax.toNat : Binary32)
  have e : cpKerAcF m W ax = cpLogFM m W (ExecFloat.Binary.add (ExecFloat.Binary.sub X (f64w wOne) m)
      (ExecFloat.Binary.sqrt (ExecFloat.Binary.mul (ExecFloat.Binary.sub X (f64w wOne) m)
        (ExecFloat.Binary.add (ExecFloat.Binary.sub X (f64w wOne) m) (f64w wTwo) m) m) m) m) := rfl
  rw [e]
  obtain ⟨fy, ey⟩ := cpLogF_spec m hF hP fu u0 u1
  have hG : 0 < Real.arcosh (F32.val (ExecFloat.Binary.ofNatBits ax.toNat : Binary32)) :=
    Real.arcosh_pos (by linarith only [h0])
  exact ⟨fy, cp_cellB hG (cp_comb (by norm_num) hG ey eu)⟩

/-- A binary64 of at least `2^-20` halves exactly. -/
private theorem cp_half {y : Binary64} (fy : Fin64 y) (hy : 1 / 2 ^ 20 ≤ val y)
    (hy1 : val y ≤ 2 ^ 1000) (m : Mode) :
    Fin64 (mul64M m y (f64w wHalf64)) ∧ val (mul64M m y (f64w wHalf64)) = val y / 2 := by
  obtain ⟨fh, vh⟩ := of_decodes (w := wHalf64) (q := 1 / 2) (by decide +kernel)
  have vh' : val (f64w wHalf64) = 1 / 2 := vh.trans (by norm_num)
  have hg : OnGrid (val y * val (f64w wHalf64)) := by
    obtain ⟨n, e, he, hn, he0⟩ := onGrid_val fy
    rw [vh', he]
    rcases eq_or_lt_of_le he0 with h | h
    · exfalso
      rw [← h] at he
      have : |val y| < 2 ^ 53 * 2 ^ (-1074 : ℤ) := by
        rw [he, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-1074 : ℤ))]
        exact mul_lt_mul_of_pos_right (by exact_mod_cast hn) (by positivity)
      rw [abs_of_pos (by linarith only [hy])] at this
      norm_num at this
      linarith only [this, hy]
    · have := onGrid_of_int n (e - 1) hn (by omega)
      convert this using 1
      rw [zpow_sub₀ (by norm_num), zpow_one]; ring
  have hb : |val y * val (f64w wHalf64)| ≤ 2 ^ (1023 : ℤ) := by
    rw [vh', abs_of_pos (by linarith only [hy])]
    calc val y * (1 / 2) ≤ 2 ^ 1000 * 1 := by linarith only [hy1]
      _ ≤ 2 ^ (1023 : ℤ) := by norm_num
  obtain ⟨f, v⟩ := mulM_exact m fy fh hb hg
  exact ⟨f, by rw [v, vh']; ring⟩

/-- **atanh**: the kernel at `2^-12 ≤ |x| < 1`. -/
theorem cpKerAtF_spec (m : Mode) {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ}
    (hF : CPWordsFacts W c2 c3 c4 c5 c6 c7) (hP : CPPolyOK c2 c3 c4 c5 c6 c7) {ax : BitVec 32}
    (ha : F32.Fin32 (ExecFloat.Binary.ofNatBits ax.toNat : Binary32))
    (h0 : 1 / 2 ^ 12 ≤ F32.val (ExecFloat.Binary.ofNatBits ax.toNat : Binary32))
    (h1 : F32.val (ExecFloat.Binary.ofNatBits ax.toNat : Binary32) < 1) :
    Fin64 (cpKerAtF m W ax) ∧
      |val (cpKerAtF m W ax) - Real.artanh (F32.val (ExecFloat.Binary.ofNatBits ax.toNat))| ≤
        Mathri.TMD.asinhfCellB (Real.artanh (F32.val (ExecFloat.Binary.ofNatBits ax.toNat))) := by
  obtain ⟨fa, va⟩ := extM_spec m ha
  obtain ⟨fu, u0, u1, eu⟩ := atanhArgM_spec m fa (by rw [va]; exact h0) (by rw [va]; exact h1)
  rw [va] at eu
  set X := extM m (ExecFloat.Binary.ofNatBits ax.toNat : Binary32)
  set y := cpLogFM m W (ExecFloat.Binary.div (ExecFloat.Binary.add X X m)
    (ExecFloat.Binary.sub (f64w wOne) X m) m)
  have e : cpKerAtF m W ax = mul64M m y (f64w wHalf64) := rfl
  rw [e]
  obtain ⟨fy, ey⟩ := cpLogF_spec m hF hP fu u0 u1
  set A := F32.val (ExecFloat.Binary.ofNatBits ax.toNat : Binary32)
  have hT : 0 < Real.artanh A := by
    exact Real.artanh_pos ⟨by linarith only [h0], h1⟩
  have hG : 0 < 2 * Real.artanh A := by linarith only [hT]
  set U := val (ExecFloat.Binary.div (ExecFloat.Binary.add X X m)
    (ExecFloat.Binary.sub (f64w wOne) X m) m)
  have hL0 := Real.log_nonneg (show (1 : ℝ) ≤ 1 + U by linarith only [u0])
  have hc := cp_comb (by norm_num) hG ey eu
  -- `y` is at least `2^-20` and at most `2^1000`
  have hLlo : 1 / 2 ^ 14 ≤ Real.log (1 + U) := by
    have := (Mathri.Real.log_bounds (show (0 : ℝ) < 1 + U by linarith only [u0])).1
    have h2 : 1 / (1 + U) ≤ 1 / (1 + 1 / 2 ^ 13) :=
      one_div_le_one_div_of_le (by norm_num) (by linarith only [u0])
    have h3 : (1 : ℝ) / 2 ^ 14 ≤ 1 - 1 / (1 + 1 / 2 ^ 13) := by norm_num
    linarith only [this, h2, h3]
  have hLhi : Real.log (1 + U) ≤ 2 ^ 131 := by
    have := (Mathri.Real.log_bounds (show (0 : ℝ) < 1 + U by linarith only [u0])).2
    linarith only [this, u1]
  have hey := abs_le.1 ey
  have hb : 13 / 2 / 2 ^ 52 * Real.log (1 + U) ≤ 13 / 2 / 2 ^ 52 * 2 ^ 131 :=
    mul_le_mul_of_nonneg_left hLhi (by norm_num)
  have hb' : 13 / 2 / 2 ^ 52 * Real.log (1 + U) ≤ 1 / 2 * Real.log (1 + U) := by
    linarith only [hL0]
  obtain ⟨fh, vh⟩ := cp_half fy (by linarith only [hey.1, hLlo, hb']) (by
    norm_num at hb ⊢; linarith only [hey.2, hLhi, hb]) m
  refine ⟨fh, cp_cellB hT ?_⟩
  rw [vh]
  have e2 : val y / 2 - Real.artanh A = (val y - 2 * Real.artanh A) / 2 := by ring
  rw [e2, abs_div, abs_two]
  linarith only [hc]

end Mathri.Asinh
