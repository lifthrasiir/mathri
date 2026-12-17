/-
The main arm of the correctly rounded binary64 `log2p1` (`Mathri.Log2p1.lpCRMain`), for
`|x| ≥ 2^-25`, `x ≥ -1 + 2^-53`: `X + T = 1 + x` exactly (`Mathri.Log1p.log1pT`), `(h, l)` from
log2's correctly rounded kernel on `X` (`Mathri.Log2.l64KerN`, within `37·2^-69·|log2 X|`), and
`l' = RN(l + RN(c·K))`, `c = RN(T/X)`. Then `h + l'` is within `2^-63·|log2(1 + x)|`, with
`|l'| ≤ 2^-11·|log2(1 + x)|` (`main_fast`): the kernel's `37·2^-69`, the rounding of `l + c·K`
(`2^-53·2^-12`, i.e. `16·2^-69`), and below `2^-100` from `c`.
-/
module

public import Mathri.Log2p1.F64.CR.Fn
public import Mathri.Log2p1.F64.Consts
import Mathri.Log2p1.F64.P0.Err
import Mathri.Log2p1.F64.P0.Main
import Mathri.Log2.F64.Spec
import Mathri.Log1p.F64.P0.Red
import Mathri.Log2p1.Real
import Mathri.F64.Exact
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Log2p1

open Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem lg_ge25 {x : ℝ} (hx : -1 < x) (h : 1 / 2 ^ 25 ≤ |x|) :
    1 / 2 ^ 26 ≤ |Real.log (1 + x)| := by
  refine le_trans ?_ (abs_log_one_add_ge hx)
  rw [le_div_iff₀ (by positivity)]
  linarith only [h]

/-- `c = RN(T/X)` (`0` from `2^1022`), within `2^-105 + 2^-200` of `T/X`. -/
private theorem c_spec {x : Binary64} (hx : Fin64 x) (h1 : -1 + 1 / 2 ^ 53 ≤ val x)
    (fX : Fin64 (Mathri.Log1p.log1pT x).1) (fT : Fin64 (Mathri.Log1p.log1pT x).2)
    (hXp : 0 < val (Mathri.Log1p.log1pT x).1)
    (hT : |val (Mathri.Log1p.log1pT x).2| ≤ val (Mathri.Log1p.log1pT x).1 / 2 ^ 52) :
    Fin64 ((if (absW x).toNat < 0x7fd0000000000000 then (Mathri.Log1p.log1pT x).2
        else d64 wZero64) / (Mathri.Log1p.log1pT x).1) ∧
      |val ((if (absW x).toNat < 0x7fd0000000000000 then (Mathri.Log1p.log1pT x).2
        else d64 wZero64) / (Mathri.Log1p.log1pT x).1) -
          val (Mathri.Log1p.log1pT x).2 / val (Mathri.Log1p.log1pT x).1| ≤
        1 / 2 ^ 52 / 2 ^ 53 + 1 / 2 ^ 200 := by
  set X := (Mathri.Log1p.log1pT x).1
  set T := (Mathri.Log1p.log1pT x).2
  have hε : |val T / val X| ≤ 1 / 2 ^ 52 := by
    rw [abs_div, abs_of_pos hXp, div_le_iff₀ hXp]; linarith only [hT]
  by_cases hb : (absW x).toNat < 0x7fd0000000000000
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hb)]
    obtain ⟨fc, vc⟩ := div_ok fT fX hXp.ne' (by linarith only [hε])
    refine ⟨fc, ?_⟩
    rw [vc]; exact (rnB hε).1
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hb)]
    obtain ⟨f0, v0⟩ := sp64_zero64
    obtain ⟨fc, vc⟩ := div_ok f0 fX hXp.ne' (by rw [v0]; norm_num)
    refine ⟨fc, ?_⟩
    rw [vc, v0, zero_div, Model.roundAt_zero fmt, zero_sub, abs_neg]
    rw [sp64_absW] at hb
    have hb' : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4340000000000000 := by omega
    have hXx : val X = val x := by
      show val (Mathri.Log1p.log1pT x).1 = val x
      unfold Mathri.Log1p.log1pT; simp only [sp64_absW, hb', ↓reduceIte]
    have hT1 : val T = 1 := by
      show val (Mathri.Log1p.log1pT x).2 = 1
      unfold Mathri.Log1p.log1pT; simp only [sp64_absW, hb', ↓reduceIte]
      exact wOne64_spec.2
    have k := word_ge hx (c := 0x7fd0000000000000) (by norm_num) hb
    have hw : wordAbs 0x7fd0000000000000 = 2 ^ 1022 := by unfold wordAbs; norm_num
    rw [hw] at k
    have hxp : 2 ^ 1022 ≤ val x := by
      rcases abs_cases (val x) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at k
      · exact k
      · nlinarith only [k, h1]
    rw [hT1, hXx, abs_div, abs_one, abs_of_pos (by linarith only [hxp]),
      div_le_iff₀ (by linarith only [hxp])]
    nlinarith only [hxp]

set_option maxRecDepth 8000 in
/-- **The main arm**: `h + l'` within `2^-63·|y|` of `y = log2(1 + x)`, `|l'| ≤ 2^-11·|y|`. -/
theorem main_fast (nf : Bool) {W : L64Words} (hM : L64MainOK (l64KerN nf W))
    {x : Binary64} (hx : Fin64 x) (h1 : -1 + 1 / 2 ^ 53 ≤ val x) (h25 : 1 / 2 ^ 25 ≤ |val x|)
    (hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    Fin64 (l64KerN nf W (Mathri.Log1p.log1pT x).1 (d64 w1024)).1 ∧
      Fin64 ((l64KerN nf W (Mathri.Log1p.log1pT x).1 (d64 w1024)).2 +
        (if (absW x).toNat < 0x7fd0000000000000 then (Mathri.Log1p.log1pT x).2
          else d64 wZero64) / (Mathri.Log1p.log1pT x).1 * d64 wKh) ∧
      |val (l64KerN nf W (Mathri.Log1p.log1pT x).1 (d64 w1024)).1 +
          val ((l64KerN nf W (Mathri.Log1p.log1pT x).1 (d64 w1024)).2 +
            (if (absW x).toNat < 0x7fd0000000000000 then (Mathri.Log1p.log1pT x).2
              else d64 wZero64) / (Mathri.Log1p.log1pT x).1 * d64 wKh) -
        log2p1R (val x)| ≤ 1 / 2 ^ 63 * |log2p1R (val x)| ∧
      |val ((l64KerN nf W (Mathri.Log1p.log1pT x).1 (d64 w1024)).2 +
          (if (absW x).toNat < 0x7fd0000000000000 then (Mathri.Log1p.log1pT x).2
            else d64 wZero64) / (Mathri.Log1p.log1pT x).1 * d64 wKh)| ≤
        1 / 2 ^ 11 * |log2p1R (val x)| ∧
      1 / 2 ^ 61 ≤ |log2p1R (val x)| ∧ |log2p1R (val x)| ≤ 2048 := by
  obtain ⟨fK, vK, -, -, -, -, -, kB, k1, k2⟩ := kConsts
  have cK : |val (d64 wKh)| ≤ 2 := by rw [vK, abs_le]; constructor <;> norm_num
  have hLg := lg_ge25 (by linarith only [h1]) h25
  obtain ⟨fX, fT, hsum, hX0, hT⟩ := Mathri.Log1p.log1pT_spec hx h1 hn
  have hXp : 0 < val (Mathri.Log1p.log1pT x).1 := lt_of_lt_of_le (by norm_num) hX0
  obtain ⟨fc, ec⟩ := c_spec hx h1 fX fT hXp hT
  set X := (Mathri.Log1p.log1pT x).1
  set T := (Mathri.Log1p.log1pT x).2
  obtain ⟨g1, g2, e1, e2, -⟩ := hM fX hXp
  have hlam := abs_logb2_le64 fX hXp
  rw [pre_norm fX hX0] at g1 g2 e1 e2
  set h := (l64KerN nf W X (d64 w1024)).1
  set l := (l64KerN nf W X (d64 w1024)).2
  set lb := Real.logb 2 (val X)
  have hl0 : 0 ≤ |lb| := abs_nonneg _
  set ε := val T / val X with hεd
  have hε : |ε| ≤ 1 / 2 ^ 52 := by
    rw [abs_div, abs_of_pos hXp, div_le_iff₀ hXp]; linarith only [hT]
  set T' := if (absW x).toNat < 0x7fd0000000000000 then T else d64 wZero64
  set c := val (T' / X)
  have bc : |c| ≤ 1 / 2 ^ 51 := by
    have := abs_sub_abs_le_abs_sub c ε; linarith only [this, ec, hε]
  -- `q = RN(c·K)`
  have bq0 : |c * val (d64 wKh)| ≤ 1 / 2 ^ 50 := by
    have := pmc (x := c) rfl cK; linarith only [this, bc]
  obtain ⟨fq, vq⟩ := mul_ok fc fK (by linarith only [bq0])
  obtain ⟨eq, bq⟩ := rnB bq0
  rw [← vq] at eq bq
  set q := val (T' / X * d64 wKh)
  -- `l' = RN(l + q)`
  have b5 : |val l + q| ≤ 1 / 2 ^ 12 * |lb| + (1 / 2 ^ 50 + 1 / 2 ^ 102) := by
    have := abs_add_le (val l) q; linarith only [this, e2, bq]
  obtain ⟨fm, vm⟩ := add_ok g2 fq (by linarith only [b5, hlam])
  obtain ⟨em, bm⟩ := rnB b5
  rw [← vm] at em bm
  set m := val (l + T' / X * d64 wKh)
  -- the real error
  have hε1 : 0 < 1 + ε := by have := abs_le.1 hε; linarith only [this.1]
  have hsplit : Real.log (1 + val x) = Real.log (val X) + Real.log (1 + ε) := by
    rw [← Real.log_mul hXp.ne' hε1.ne']
    congr 1
    rw [hεd, mul_add, mul_one, mul_div_cancel₀ _ hXp.ne', hsum]
  have hlb : lb = Real.log (val X) * iL2 := by unfold lb Real.logb iL2; ring
  have hL : log2p1R (val x) = lb + Real.log (1 + ε) * iL2 := by rw [lp_eq, hsplit, hlb]; ring
  have ht : |Real.log (1 + ε) - (ε - ε ^ 2 / 2)| ≤ |ε| * (1 / 2 ^ 103) :=
    ser2 (x := ε) (by linarith only [hε]) (rem_le (abs_nonneg _) hε (by norm_num))
  have hε2 : ε ^ 2 ≤ 1 / 2 ^ 104 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg ε) hε 2).trans (by norm_num)
  have hd : |Real.log (1 + ε) - ε| ≤ 1 / 2 ^ 104 := by
    have k := abs_le.1 ht
    have := abs_le.1 hε
    rw [abs_le]; constructor <;> linarith only [k.1, k.2, hε2, hε, sq_nonneg ε]
  have iL0 : 0 < iL2 := by linarith only [k1]
  have hl1 : |Real.log (1 + ε) * iL2| ≤ 1 / 2 ^ 50 := by
    rw [abs_mul, abs_of_pos iL0]
    have := abs_sub_abs_le_abs_sub (Real.log (1 + ε)) ε
    have hb : |Real.log (1 + ε)| ≤ 1 / 2 ^ 51 := by linarith only [this, hd, hε]
    have := mul_le_mul hb k2 iL0.le (by norm_num)
    linarith only [this]
  have hlam' : |lb| ≤ |log2p1R (val x)| + 1 / 2 ^ 50 := by
    have := abs_sub (log2p1R (val x)) (Real.log (1 + ε) * iL2)
    rw [show log2p1R (val x) - Real.log (1 + ε) * iL2 = lb by rw [hL]; ring] at this
    linarith only [this, hl1]
  have hL2 : 1 / 2 ^ 26 * (1442 / 1000) ≤ |log2p1R (val x)| := by
    rw [lp_eq, abs_mul, abs_of_pos iL0]
    exact mul_le_mul hLg k1 (by norm_num) (abs_nonneg _)
  have hyu : |log2p1R (val x)| ≤ 2048 := by
    have := abs_add_le lb (Real.log (1 + ε) * iL2)
    rw [← hL] at this
    linarith only [this, hlam, hl1]
  refine ⟨g1, fm, ?_, ?_, by linarith only [hL2], hyu⟩
  · have key : val h + m - log2p1R (val x) =
        (m - (val l + q)) + (val h + val l - lb) + (q - c * val (d64 wKh)) +
          c * (6497320848556798 / 2 ^ 52 - iL2) + (c - ε) * iL2 -
          (Real.log (1 + ε) - ε) * iL2 := by
      rw [hL, vK]; ring
    rw [key]
    have t4 : |c * (6497320848556798 / 2 ^ 52 - iL2)| ≤ |c| * (1 / 2 ^ 55) := pmc rfl kB
    have t5 : |(c - ε) * iL2| ≤ (1 / 2 ^ 52 / 2 ^ 53 + 1 / 2 ^ 200) * (1443 / 1000) := by
      rw [abs_mul, abs_of_pos iL0]; exact mul_le_mul ec k2 iL0.le (by positivity)
    have t6 : |(Real.log (1 + ε) - ε) * iL2| ≤ 1 / 2 ^ 104 * (1443 / 1000) := by
      rw [abs_mul, abs_of_pos iL0]; exact mul_le_mul hd k2 iL0.le (by positivity)
    have q1 := abs_le.1 em
    have q2 := abs_le.1 e1
    have q3 := abs_le.1 eq
    have q4 := abs_le.1 t4
    have q5 := abs_le.1 t5
    have q6 := abs_le.1 t6
    rw [abs_le]
    constructor <;>
      linarith only [q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2, q5.1, q5.2, q6.1, q6.2, bc,
        hlam', hL2, hl0]
  · linarith only [bm, hlam', hL2, hl0]

end Mathri.Log2p1
