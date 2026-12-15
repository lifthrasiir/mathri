/-
**The CellPoly logarithm in any rounding mode** (`cpLog_spec`): for `2^-13 ≤ u ≤ 2^130`,
`L(u)` is within `6.5·2^-52·log(1 + u)` of `log(1 + u)`.

With `1 + u = 2^k·t_j·(1 + ρ)` and `r ≈ ρ` (`Mathri.Asinh.cpRedM_spec`), `log(1 + u) =
k·log 2 + log t_j + log(1 + ρ)`; `A = k·L2H + LH[j]` is exact (multiples of `2^-44`), the tables
are within `2^-80` of the logarithms, `s = r + q` within `2.1·|r|·2^-52` of `log(1 + r)`
(`cpS_err`), and the sums `kd·L2L + LL[j]`, `B` and `y` round once each. The bound is relative
because either `k = 0`, and then `r` is exact up to `3.1·2^-53·|ρ|` with `|ρ| ≤ 65/64·log(1 + u)`,
or `k ≥ 1` and `log(1 + u) ≥ 0.49`.
-/
module

public import Mathri.Asinh.F32.CR.CellPoly.RedM
public import Mathri.Asinh.F32.CR.CellPoly.Est
import Mathri.Asinh.F32.CR.CellPoly.KerReal
import Mathri.F64.Exact
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 Mathri.NoFma FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- `A = kd·L2H + LH[j]` is exact: multiples of `2^-44` below `132`. -/
private theorem cp_A (m : Mode) {kd h l : Binary64} {k : ℕ} (fkd : Fin64 kd) (vkd : val kd = k)
    (hk : k ≤ 131) (fh : Fin64 h) (hh : ∃ n : ℤ, val h = n / 2 ^ 44) (hh1 : |val h| ≤ 1)
    (fl : Fin64 l) (hl : ∃ n : ℤ, val l = n / 2 ^ 44) (hl1 : |val l| ≤ 1) :
    Fin64 (add64M m (mul64M m kd h) l) ∧ val (add64M m (mul64M m kd h) l) = k * val h + val l := by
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
  have e1 : val kd * val h = (((k : ℤ) * n2 : ℤ) : ℝ) * 2 ^ (-44 : ℤ) := by
    rw [vkd, h2n]; push_cast; ring
  obtain ⟨fm1, vm1⟩ := mulM_exact m fkd fh (by
      rw [vkd, abs_mul, abs_of_nonneg hk0]
      calc (k : ℝ) * |val h| ≤ 131 * 1 := mul_le_mul hk' hh1 (abs_nonneg _) (by norm_num)
        _ ≤ 2 ^ (1023 : ℤ) := by norm_num)
    (by rw [e1]; exact onGrid_of_int _ _ (by push_cast at hkn ⊢; omega) (by norm_num))
  rw [vkd] at vm1
  have e2 : (k : ℝ) * val h + val l = (((k : ℤ) * n2 + nl : ℤ) : ℝ) * 2 ^ (-44 : ℤ) := by
    rw [h2n, hnl]; push_cast; ring
  obtain ⟨fA, vA⟩ := addE m fm1 fl (by
      rw [vm1, abs_le]
      have a1 := abs_le.1 hh1; have a2 := abs_le.1 hl1
      constructor <;> nlinarith only [a1, a2, hk', hk0])
    (by
      rw [vm1, e2]
      have := abs_add_le ((k : ℤ) * n2) nl
      exact onGrid_of_int _ _ (by push_cast at hkn hnl' ⊢; omega) (by norm_num))
  rw [vm1] at vA
  exact ⟨fA, vA⟩

/-- `a2 = rnd(rnd(kd·L2L) + LL[j])`, within `2^-87` of `k·L2L + LL[j]`. -/
private theorem cp_a2 (m : Mode) {kd h l : Binary64} {k : ℕ} (fkd : Fin64 kd) (vkd : val kd = k)
    (hk : k ≤ 131) (fh : Fin64 h) (hh1 : |val h| ≤ 1 / 2 ^ 44) (fl : Fin64 l)
    (hl1 : |val l| ≤ 1 / 2 ^ 44) :
    Fin64 (add64M m (mul64M m kd h) l) ∧
      |val (add64M m (mul64M m kd h) l) - (k * val h + val l)| ≤ 1 / 2 ^ 87 ∧
      |val (add64M m (mul64M m kd h) l)| ≤ 134 / 2 ^ 44 := by
  have hk' : (k : ℝ) ≤ 131 := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hkl : |(k : ℝ) * val h| ≤ 131 / 2 ^ 44 := by
    rw [abs_mul, abs_of_nonneg hk0]
    calc (k : ℝ) * |val h| ≤ 131 * (1 / 2 ^ 44) := mul_le_mul hk' hh1 (abs_nonneg _) (by norm_num)
      _ = 131 / 2 ^ 44 := by ring
  obtain ⟨fm2, em2, bm2⟩ := mulS m fkd fh (S := 131 / 2 ^ 44) (by rw [vkd]; exact hkl)
    (by norm_num)
  rw [vkd] at em2
  have em2' : |val (mul64M m kd h) - (k : ℝ) * val h| ≤ 131 / 2 ^ 44 / 2 ^ 52 + 1 / 2 ^ 1000 := em2
  have bm2' : |val (mul64M m kd h)| ≤ 131 / 2 ^ 44 + 131 / 2 ^ 44 / 2 ^ 52 + 1 / 2 ^ 1000 := bm2
  have hm2ll : |val (mul64M m kd h) + val l| ≤ 133 / 2 ^ 44 := by
    have := abs_add_le (val (mul64M m kd h)) (val l)
    have b : (131 : ℝ) / 2 ^ 44 + 131 / 2 ^ 44 / 2 ^ 52 + 1 / 2 ^ 1000 ≤ 132 / 2 ^ 44 := by norm_num
    have c : (132 : ℝ) / 2 ^ 44 + 1 / 2 ^ 44 = 133 / 2 ^ 44 := by norm_num
    linarith only [this, bm2', hl1, b, c]
  obtain ⟨fa2, ea2, ba2⟩ := addS m fm2 fl hm2ll (by norm_num)
  have ea2'' : |val (add64M m (mul64M m kd h) l) - (val (mul64M m kd h) + val l)| ≤
      133 / 2 ^ 44 / 2 ^ 52 + 1 / 2 ^ 1000 := ea2
  have ba2' : |val (add64M m (mul64M m kd h) l)| ≤ 133 / 2 ^ 44 + 133 / 2 ^ 44 / 2 ^ 52 +
      1 / 2 ^ 1000 := ba2
  refine ⟨fa2, ?_, ?_⟩
  · have t := abs_sub_le (val (add64M m (mul64M m kd h) l)) (val (mul64M m kd h) + val l)
      ((k : ℝ) * val h + val l)
    have e : |val (mul64M m kd h) + val l - ((k : ℝ) * val h + val l)| =
        |val (mul64M m kd h) - (k : ℝ) * val h| := by congr 1; ring
    rw [e] at t
    have b : (133 : ℝ) / 2 ^ 44 / 2 ^ 52 + 1 / 2 ^ 1000 + (131 / 2 ^ 44 / 2 ^ 52 + 1 / 2 ^ 1000) ≤
        1 / 2 ^ 87 := by norm_num
    linarith only [t, ea2'', em2', b]
  · have b : (133 : ℝ) / 2 ^ 44 + 133 / 2 ^ 44 / 2 ^ 52 + 1 / 2 ^ 1000 ≤ 134 / 2 ^ 44 := by
      norm_num
    linarith only [ba2', b]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
/-- **The logarithm in any mode.** -/
theorem cpLog_spec (m : Mode) {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ}
    (hF : CPWordsFacts W c2 c3 c4 c5 c6 c7) (hP : CPPolyOK c2 c3 c4 c5 c6 c7)
    {u : Binary64} (fu : Fin64 u) (hu0 : 1 / 2 ^ 13 ≤ val u) (hu1 : val u ≤ 2 ^ 130) :
    Fin64 (cpLogM m W u) ∧
      |val (cpLogM m W u) - Real.log (1 + val u)| ≤ 13 / 2 / 2 ^ 52 * Real.log (1 + val u) := by
  obtain ⟨k, j, ρ, eδ, hk, hj, hsh, eLH, eLL, hρ, hρ1, hρ2, he0, hek, he2, fr, er⟩ :=
    cpRedM_spec m hF fu hu0 hu1
  obtain ⟨fkd, vkd⟩ := cpKd m hsh hk
  obtain ⟨-, fLH, fLL, E⟩ := hF.tab j hj
  obtain ⟨f2H, f2L, ⟨n2, h2n⟩, h2H, h2L, h2E⟩ := hF.l2
  have hdef : cpLogM m W u = add64M m (add64M m (mul64M m (sub64M m (cvt64M m (cpVb m u >>> 52))
      (f64w w1023)) (f64w W.wL2H)) (cpTab W.LH (cpVb m u)))
      (add64M m (add64M m (mul64M m (sub64M m (cvt64M m (cpVb m u >>> 52)) (f64w w1023))
        (f64w W.wL2L)) (cpTab W.LL (cpVb m u)))
        (add64M m (cpRedM m W u (cpVb m u)) (cpPolyM m W (cpRedM m W u (cpVb m u))))) := rfl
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
  obtain ⟨fs, es, bs⟩ := cpS_err m hF.coef hP fr hR1 hR2
  set s := add64M m r (cpPolyM m W r)
  -- `A = k·L2H + LH`, exact; `a2 = kd·L2L + LL`
  obtain ⟨fA, vA⟩ := cp_A m fkd vkd hk f2H ⟨n2, h2n⟩ h2H fLH E.lhM E.lhB
  obtain ⟨fa2, ea2', ha2⟩ := cp_a2 m fkd vkd hk f2L h2L fLL E.llB
  set a2 := add64M m (mul64M m kd (f64w W.wL2L)) (ExecFloat.Binary.ofNatBits (W.LL.getD j 0).toNat)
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
  set A := add64M m (mul64M m kd (f64w W.wL2H)) (ExecFloat.Binary.ofNatBits (W.LH.getD j 0).toNat)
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
