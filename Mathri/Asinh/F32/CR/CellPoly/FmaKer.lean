/-
**The CellPoly logarithm with FMA in any rounding mode** (`cpLogF_spec`): for
`2^-13 ≤ u ≤ 2^130`, `L(u)` (`Mathri.Asinh.cpLogFM`) is within `6.5·2^-52·log(1 + u)` of
`log(1 + u)`, as without FMA (`Mathri.Asinh.cpLog_spec`, whose proof this follows).

`A = fma(kd, L2H, LH[j])` is exact, `a2 = fma(kd, L2L, LL[j])` rounds once, and
`s = fma(r2, P, r)` is within `2.1·|r|·2^-52` of `log(1 + r)` (`cpSF_err`).
-/
module

public import Mathri.Asinh.F32.CR.CellPoly.RedM
public import Mathri.Asinh.F32.CR.CellPoly.FmaEst
import Mathri.Asinh.F32.CR.CellPoly.KerReal
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Mode

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 Mathri.NoFma FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- `A = fma(kd, L2H, LH[j])` is exact: multiples of `2^-44` below `132`. -/
private theorem cpf_A (m : Mode) {kd h l : Binary64} {k : ℕ} (fkd : Fin64 kd) (vkd : val kd = k)
    (hk : k ≤ 131) (fh : Fin64 h) (hh : ∃ n : ℤ, val h = n / 2 ^ 44) (hh1 : |val h| ≤ 1)
    (fl : Fin64 l) (hl : ∃ n : ℤ, val l = n / 2 ^ 44) (hl1 : |val l| ≤ 1) :
    Fin64 (fma64M m kd h l) ∧ val (fma64M m kd h l) = k * val h + val l := by
  obtain ⟨n2, h2n⟩ := hh
  obtain ⟨nl, hnl⟩ := hl
  have hk' : (k : ℝ) ≤ 131 := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hn2 := cp_int44 h2n (M := 1) (by simpa using hh1)
  have hnl' := cp_int44 hnl (M := 1) (by simpa using hl1)
  have hkn : |(k : ℤ) * n2| ≤ 131 * 2 ^ 44 := by
    rw [abs_mul]; push_cast at hn2
    have : |(k : ℤ)| ≤ 131 := by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hk
    nlinarith only [this, hn2, abs_nonneg (k : ℤ), abs_nonneg n2]
  have e2 : val kd * val h + val l = (((k : ℤ) * n2 + nl : ℤ) : ℝ) * 2 ^ (-44 : ℤ) := by
    rw [vkd, h2n, hnl]; push_cast; ring
  have hb : |val kd * val h + val l| ≤ 2 ^ (1023 : ℤ) := by
    rw [vkd, abs_le]
    have a1 := abs_le.1 hh1; have a2 := abs_le.1 hl1
    constructor <;> nlinarith only [a1, a2, hk', hk0]
  obtain ⟨f, v⟩ := cpf_fmaM m fkd fh fl hb
  have hg : OnGrid (val kd * val h + val l) := by
    rw [e2]
    have := abs_add_le ((k : ℤ) * n2) nl
    exact onGrid_of_int _ _ (by push_cast at hkn hnl' ⊢; omega) (by norm_num)
  refine ⟨f, ?_⟩
  rw [v, roundAtM_of_onGrid m hg, vkd]

/-- `a2 = fma(kd, L2L, LL[j])`, within `2^-87` of `k·L2L + LL[j]`. -/
private theorem cpf_a2 (m : Mode) {kd h l : Binary64} {k : ℕ} (fkd : Fin64 kd) (vkd : val kd = k)
    (hk : k ≤ 131) (fh : Fin64 h) (hh1 : |val h| ≤ 1 / 2 ^ 44) (fl : Fin64 l)
    (hl1 : |val l| ≤ 1 / 2 ^ 44) :
    Fin64 (fma64M m kd h l) ∧
      |val (fma64M m kd h l) - (k * val h + val l)| ≤ 1 / 2 ^ 87 ∧
      |val (fma64M m kd h l)| ≤ 134 / 2 ^ 44 := by
  have hk' : (k : ℝ) ≤ 131 := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hkl : |(k : ℝ) * val h| ≤ 131 / 2 ^ 44 := by
    rw [abs_mul, abs_of_nonneg hk0]
    calc (k : ℝ) * |val h| ≤ 131 * (1 / 2 ^ 44) := mul_le_mul hk' hh1 (abs_nonneg _) (by norm_num)
      _ = 131 / 2 ^ 44 := by ring
  have hs : |(k : ℝ) * val h + val l| ≤ 132 / 2 ^ 44 := by
    have := abs_add_le ((k : ℝ) * val h) (val l)
    have c : (131 : ℝ) / 2 ^ 44 + 1 / 2 ^ 44 = 132 / 2 ^ 44 := by norm_num
    linarith only [this, hkl, hl1, c]
  obtain ⟨f, v⟩ := cpf_fmaM m fkd fh fl (by rw [vkd]; exact hs.trans (by norm_num))
  have e := roundAtM_err m (val kd * val h + val l)
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num
  have hη : 2 * η ≤ 1 / 2 ^ 1000 := by norm_num
  rw [hu, ← v, vkd] at e
  have e' : |val (fma64M m kd h l) - ((k : ℝ) * val h + val l)| ≤ 132 / 2 ^ 44 / 2 ^ 52 + 1 / 2 ^ 1000 := by
    have : 1 / 2 ^ 52 * |(k : ℝ) * val h + val l| ≤ 132 / 2 ^ 44 / 2 ^ 52 := by
      have := mul_le_mul_of_nonneg_left hs (show (0 : ℝ) ≤ 1 / 2 ^ 52 by norm_num)
      linarith only [this]
    linarith only [e, this, hη]
  refine ⟨f, ?_, ?_⟩
  · have b : (132 : ℝ) / 2 ^ 44 / 2 ^ 52 + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 87 := by norm_num
    linarith only [e', b]
  · have t := abs_sub_abs_le_abs_sub (val (fma64M m kd h l)) ((k : ℝ) * val h + val l)
    have b : (132 : ℝ) / 2 ^ 44 + (132 / 2 ^ 44 / 2 ^ 52 + 1 / 2 ^ 1000) ≤ 134 / 2 ^ 44 := by norm_num
    linarith only [t, e', hs, b]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
/-- **The logarithm with FMA in any mode.** -/
theorem cpLogF_spec (m : Mode) {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ}
    (hF : CPWordsFacts W c2 c3 c4 c5 c6 c7) (hP : CPPolyOK c2 c3 c4 c5 c6 c7)
    {u : Binary64} (fu : Fin64 u) (hu0 : 1 / 2 ^ 13 ≤ val u) (hu1 : val u ≤ 2 ^ 130) :
    Fin64 (cpLogFM m W u) ∧
      |val (cpLogFM m W u) - Real.log (1 + val u)| ≤ 13 / 2 / 2 ^ 52 * Real.log (1 + val u) := by
  obtain ⟨k, j, ρ, eδ, hk, hj, hsh, eLH, eLL, hρ, hρ1, hρ2, he0, hek, he2, fr, er⟩ :=
    cpRedM_spec m hF fu hu0 hu1
  obtain ⟨fkd, vkd⟩ := cpKd m hsh hk
  obtain ⟨-, fLH, fLL, E⟩ := hF.tab j hj
  obtain ⟨f2H, f2L, ⟨n2, h2n⟩, h2H, h2L, h2E⟩ := hF.l2
  have hdef : cpLogFM m W u = add64M m (fma64M m (sub64M m (cvt64M m (cpVb m u >>> 52))
      (f64w w1023)) (f64w W.wL2H) (cpTab W.LH (cpVb m u)))
      (add64M m (fma64M m (sub64M m (cvt64M m (cpVb m u >>> 52)) (f64w w1023))
        (f64w W.wL2L) (cpTab W.LL (cpVb m u)))
        (cpSFM m W (cpRedM m W u (cpVb m u)))) := rfl
  rw [hdef, eLH, eLL]
  set r := cpRedM m W u (cpVb m u)
  set kd := sub64M m (cvt64M m (cpVb m u >>> 52)) (f64w w1023)
  set R := val r with hRd
  set U := val u with hUd
  set lh := val (ExecFloat.Binary.ofNatBits (W.LH.getD j 0).toNat : Binary64)
  set ll := val (ExecFloat.Binary.ofNatBits (W.LL.getD j 0).toNat : Binary64)
  set l2h := val (f64w W.wL2H)
  set l2l := val (f64w W.wL2L)
  -- `r` on the polynomial's interval
  have er' := abs_le.1 er
  have hρa : |ρ| ≤ 1 / 128 := by rw [abs_le]; constructor <;> linarith only [hρ1, hρ2]
  have hR1 : -(1 / 2 ^ 50 : ℝ) ≤ R := by linarith only [er'.1, hρ1, hρa, he2]
  have hR2 : R ≤ 1 / 128 + 1 / 2 ^ 50 := by linarith only [er'.2, hρ2, hρa, he2]
  obtain ⟨fs, es, bs⟩ := cpSF_err m hF.coef hP fr hR1 hR2
  set s := cpSFM m W r
  -- `A = k·L2H + LH`, exact; `a2 = kd·L2L + LL`
  obtain ⟨fA, vA⟩ := cpf_A m fkd vkd hk f2H ⟨n2, h2n⟩ h2H fLH E.lhM E.lhB
  obtain ⟨fa2, ea2', ha2⟩ := cpf_a2 m fkd vkd hk f2L h2L fLL E.llB
  set a2 := fma64M m kd (f64w W.wL2L) (ExecFloat.Binary.ofNatBits (W.LL.getD j 0).toNat)
  -- `B = a2 + s`
  have haS : |val a2 + val s| ≤ 134 / 2 ^ 44 + 102 / 100 * |R| + 1 / 2 ^ 990 := by
    have := abs_add_le (val a2) (val s); linarith only [this, ha2, bs]
  obtain ⟨fB, eB, -⟩ := addS m fa2 fs (S := |val a2 + val s|) le_rfl (by
    have : |R| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [hR1, hR2]
    linarith only [haS, this])
  set B := add64M m a2 s
  have eB' : |val B - (val a2 + val s)| ≤ |val a2 + val s| / 2 ^ 52 + 1 / 2 ^ 1000 := eB
  have hR1' : |R| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [hR1, hR2]
  -- `y = A + B`
  set A := fma64M m kd (f64w W.wL2H) (ExecFloat.Binary.ofNatBits (W.LH.getD j 0).toNat)
  have vA' : val A = (k : ℝ) * l2h + lh := vA
  have hk' : (k : ℝ) ≤ 131 := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hAB0 : |val A + val B| ≤ 2 ^ 1000 := by
    rw [vA']
    have h5 : |(k : ℝ) * l2h| ≤ 131 * 1 := by
      rw [abs_mul, abs_of_nonneg hk0]; exact mul_le_mul hk' h2H (abs_nonneg _) (by norm_num)
    have hB := abs_le_of_sub eB'
    have h6 := abs_add_le ((k : ℝ) * l2h) lh
    have h7 := abs_add_le ((k : ℝ) * l2h + lh) (val B)
    have h8 := E.lhB
    linarith only [hB, h5, h6, h7, h8, haS, hR1']
  obtain ⟨fy, ey, -⟩ := addS m fA fB (S := |val A + val B|) le_rfl hAB0
  refine ⟨fy, ?_⟩
  have ey' : |val (add64M m A B) - (val A + val B)| ≤ |val A + val B| / 2 ^ 52 + 1 / 2 ^ 1000 := ey
  -- `A + B` against `log(1 + u)`
  have hsplit := cp_log_split hρ hρ1
  have hlip := cp_log_lip (a := R) (b := ρ) (by linarith only [hR1]) (by linarith only [hρ1])
  have T1 : |(k : ℝ) * (l2h + l2l - Real.log 2)| ≤ 131 / 2 ^ 80 := by
    rw [abs_mul, abs_of_nonneg hk0]
    calc (k : ℝ) * |l2h + l2l - Real.log 2| ≤ 131 * (1 / 2 ^ 80) :=
          mul_le_mul hk' h2E (abs_nonneg _) (by norm_num)
      _ = 131 / 2 ^ 80 := by ring
  have T6 : |val B - (val a2 + val s)| ≤ (134 / 2 ^ 44 + 102 / 100 * |R| + 1 / 2 ^ 990) / 2 ^ 52 +
      1 / 2 ^ 1000 := by
    have : |val a2 + val s| / 2 ^ 52 ≤ (134 / 2 ^ 44 + 102 / 100 * |R| + 1 / 2 ^ 990) / 2 ^ 52 :=
      div_le_div_of_nonneg_right haS (by norm_num)
    linarith only [eB', this]
  have key : val A + val B - Real.log (1 + U) =
      (k : ℝ) * (l2h + l2l - Real.log 2) + (lh + ll - Real.log (1 + j / 128)) +
      (val a2 - ((k : ℝ) * l2l + ll)) + (val s - Real.log (1 + R)) +
      (Real.log (1 + R) - Real.log (1 + ρ)) + (val B - (val a2 + val s)) := by
    rw [vA', hsplit]; ring
  have hD : |val A + val B - Real.log (1 + U)| ≤ 132 / 2 ^ 80 + 1 / 2 ^ 87 +
      (21 / 10 * |R| / 2 ^ 52 + 1 / 2 ^ 990) + |R - ρ| * (1 + 1 / 2 ^ 48) +
      (134 / 2 ^ 44 + 102 / 100 * |R| + 1 / 2 ^ 990) / 2 ^ 52 + 1 / 2 ^ 1000 := by
    rw [key]
    have a1 := abs_le.1 T1
    have a2' := abs_le.1 E.logE
    have a3 := abs_le.1 ea2'
    have a4 := abs_le.1 es
    have a5 := abs_le.1 hlip
    have a6 := abs_le.1 T6
    rw [abs_le]; constructor <;> linarith only [a1, a2', a3, a4, a5, a6]
  exact cp_final ey' hD rfl er (cp_regime hj hu0 hρ hρ1 hρ2 he0 hek he2)

end Mathri.Asinh
