/-
The main arm of the binary64 `compoundn` (`Mathri.Compoundn.cnMn`), for `|x| ≥ 2^-25`,
`x ≥ -1 + 2^-53`: `X + T = 1 + x` exactly (`Mathri.Log1p.log1pT`), `(h, l0)` `pown`'s renormalized
pair on `X` (`Mathri.Pow.pd_hn`, within `37·2^-69·|log2 X|`), and `l = RN(l0 + RN(c·K))`,
`c = RN(T/X)`. As in `log2p1_cr`'s main arm (`Mathri.Log2p1.main_fast`), but with `|l0| ≤ 2^-53·|h|`
the rounding of `l` is below `2^-100`: `h + l` is within `(37·2^-69 + 2^-74)·|log2(1 + x)|`
(`cn_main`), and renormalized a pair for the core (`cn_main_pair`).
-/
module

public import Mathri.Compoundn.F64.Fn
public import Mathri.Compoundn.F64.Core
public import Mathri.Log2.F64.Spec
import Mathri.Log2p1.F64.CR.FastMain
import Mathri.Log2p1.F64.P0.Err
import Mathri.Log2p1.F64.Consts
import Mathri.Log1p.F64.P0.Red
import Mathri.Pow.F64.Err
import Mathri.Pow.F64.P0.Spec
import Mathri.F64.Exact
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Compoundn

open Mathri.Pow
open Mathri.F64 Mathri.Log2p1 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2 (L64Words L64Inst abs_logb2_le64)

set_option exponentiation.threshold 2000

set_option maxRecDepth 8000 in
/-- **The main arm**: `h + l` within `1185·2^-74·|y|` of `y = log2(1 + x)`, `|l| ≤ |h|/4`,
`|h| ≥ 2^-1000` and `|y| ≤ 1099`. -/
theorem cn_main {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (nf : Bool) {x : Binary64} (hx : Fin64 x)
    (h1 : -1 + 1 / 2 ^ 53 ≤ val x) (h25 : 1 / 2 ^ 25 ≤ |val x|)
    (hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    Fin64 (cnMn nf L x).1 ∧ Fin64 (cnMn nf L x).2 ∧
      |val (cnMn nf L x).1 + val (cnMn nf L x).2 - log2p1R (val x)| ≤ 1185 / 2 ^ 74 * |log2p1R (val x)| ∧
      |val (cnMn nf L x).2| ≤ |val (cnMn nf L x).1| / 4 ∧ 1 / 2 ^ 1000 ≤ |val (cnMn nf L x).1| ∧
      |log2p1R (val x)| ≤ 1099 := by
  obtain ⟨fK, vK, -, -, -, -, -, kB, k1, k2⟩ := kConsts
  have cK : |val (d64 wKh)| ≤ 2 := by rw [vK, abs_le]; constructor <;> norm_num
  have hLg := lg_ge25 (by linarith only [h1]) h25
  obtain ⟨fX, fT, hsum, hX0, hT⟩ := Mathri.Log1p.log1pT_spec hx h1 hn
  have hXp : 0 < val (Mathri.Log1p.log1pT x).1 := lt_of_lt_of_le (by norm_num) hX0
  obtain ⟨fc, ec⟩ := c_spec hx h1 fX fT hXp hT
  have hu := u_eq
  have hη := η_le
  have hη0 : (0 : ℝ) ≤ η := by positivity
  set X := (Mathri.Log1p.log1pT x).1
  set T := (Mathri.Log1p.log1pT x).2
  have eX : ofW64 (word64 X) = X := ofW64_word64 X
  have fX' : Fin64 (ofW64 (word64 X)) := by rw [eX]; exact fX
  have hXp' : 0 < val (ofW64 (word64 X)) := by rw [eX]; exact hXp
  obtain ⟨fh, fl0, hK0, hln0, hH0, -, -⟩ := pd_hn (nf := nf) hI fX' hXp'
  rw [eX] at hK0
  have hlam := abs_logb2_le64 fX hXp
  have ec' : cnC x = (if (absW x).toNat < 0x7fd0000000000000 then T else d64 wZero64) / X := rfl
  have eh : (cnMn nf L x).1 = pdHn nf L (word64 X) := rfl
  have el : (cnMn nf L x).2 = pdLn nf L (word64 X) + cnC x * d64 wKh := rfl
  rw [eh, el]
  rw [← ec'] at fc ec
  set h := pdHn nf L (word64 X)
  set l0 := pdLn nf L (word64 X)
  set lb := Real.logb 2 (val X)
  have hl0 : 0 ≤ |lb| := abs_nonneg _
  set ε := val T / val X with hεd
  have hε : |ε| ≤ 1 / 2 ^ 52 := by
    rw [abs_div, abs_of_pos hXp, div_le_iff₀ hXp]; linarith only [hT]
  set c := val (cnC x)
  have bc : |c| ≤ 1 / 2 ^ 51 := by
    have := abs_sub_abs_le_abs_sub c ε; linarith only [this, ec, hε]
  -- `q = RN(c·K)`
  have bq0 : |c * val (d64 wKh)| ≤ 1 / 2 ^ 50 := by
    have := pmc (x := c) rfl cK; linarith only [this, bc]
  obtain ⟨fq, vq⟩ := mul_ok fc fK (by linarith only [bq0])
  obtain ⟨eq, bq⟩ := rnB bq0
  rw [← vq] at eq bq
  set q := val (cnC x * d64 wKh)
  -- `l = RN(l0 + q)`
  have hH0' : |val h + val l0| ≤ |lb| + 37 / 2 ^ 69 * |lb| := by
    have := abs_sub_abs_le_abs_sub (val h + val l0) lb; linarith only [this, hK0]
  have bl0 : |val l0| ≤ 1 / 2 ^ 52 * |lb| + 1 / 2 ^ 200 := by
    linarith only [hln0, hH0', hη, hl0]
  have b5 : |val l0 + q| ≤ 1 / 2 ^ 52 * |lb| + (1 / 2 ^ 49) := by
    have := abs_add_le (val l0) q; linarith only [this, bl0, bq]
  obtain ⟨fm, vm⟩ := add_ok fl0 fq (by linarith only [b5, hlam])
  obtain ⟨em, bm⟩ := rnB b5
  rw [← vm] at em bm
  set m := val (l0 + cnC x * d64 wKh)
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
  have hyu : |log2p1R (val x)| ≤ 1099 := by
    have := abs_add_le lb (Real.log (1 + ε) * iL2)
    rw [← hL] at this
    linarith only [this, hlam, hl1]
  -- `h` against `y`
  have hhy : |val h - log2p1R (val x)| ≤ 1 / 2 ^ 40 := by
    have e : val h - log2p1R (val x) = (val h + val l0 - lb) - val l0 - Real.log (1 + ε) * iL2 := by
      rw [hL]; ring
    rw [e]
    have g1 := abs_sub (val h + val l0 - lb - val l0) (Real.log (1 + ε) * iL2)
    have g2 := abs_sub (val h + val l0 - lb) (val l0)
    have g3 : 37 / 2 ^ 69 * |lb| ≤ 1 / 2 ^ 50 := by linarith only [hlam]
    linarith only [g1, g2, g3, hK0, bl0, hl1, hlam]
  have hh1 : 1 / 2 ^ 27 ≤ |val h| := by
    have := abs_sub_abs_le_abs_sub (log2p1R (val x)) (val h)
    rw [abs_sub_comm] at this
    linarith only [this, hhy, hL2]
  refine ⟨fh, fm, ?_, by linarith only [bm, hh1, hlam], by linarith only [hh1], hyu⟩
  have key : val h + m - log2p1R (val x) =
      (m - (val l0 + q)) + (val h + val l0 - lb) + (q - c * val (d64 wKh)) +
        c * (6497320848556798 / 2 ^ 52 - iL2) + (c - ε) * iL2 -
        (Real.log (1 + ε) - ε) * iL2 := by
    rw [hL, vK]; ring
  rw [key]
  have t4 : |c * (6497320848556798 / 2 ^ 52 - iL2)| ≤ |c| * (1 / 2 ^ 55) := pmc rfl kB
  have t5 : |(c - ε) * iL2| ≤ (1 / 2 ^ 52 / 2 ^ 53 + 1 / 2 ^ 200) * (1443 / 1000) := by
    rw [abs_mul, abs_of_pos iL0]; exact mul_le_mul ec k2 iL0.le (by positivity)
  have t6 : |(Real.log (1 + ε) - ε) * iL2| ≤ 1 / 2 ^ 104 * (1443 / 1000) := by
    rw [abs_mul, abs_of_pos iL0]; exact mul_le_mul hd k2 iL0.le (by positivity)
  have t7 : 37 / 2 ^ 69 * |lb| ≤ 37 / 2 ^ 69 * |log2p1R (val x)| + 37 / 2 ^ 119 := by
    linarith only [hlam']
  have q1 := abs_le.1 em
  have q2 := abs_le.1 hK0
  have q3 := abs_le.1 eq
  have q4 := abs_le.1 t4
  have q5 := abs_le.1 t5
  have q6 := abs_le.1 t6
  rw [abs_le]
  constructor <;>
    linarith only [q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2, q5.1, q5.2, q6.1, q6.2, bc,
      hlam', hL2, hl0, t7, hlam]

/-- **The main arm's pair**: `cnMn` renormalized, within `1185·2^-74·|y|` of `y = log2(1 + x)`. -/
theorem cn_main_pair {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) (nf : Bool) {x : Binary64} (hx : Fin64 x)
    (h1 : -1 + 1 / 2 ^ 53 ≤ val x) (h25 : 1 / 2 ^ 25 ≤ |val x|)
    (hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    CnPair ((cnMn nf L x).1 + (cnMn nf L x).2) (((cnMn nf L x).1 - ((cnMn nf L x).1 + (cnMn nf L x).2)) +
      (cnMn nf L x).2) (log2p1R (val x)) := by
  obtain ⟨fh, fl, hK, hl, hh, hy⟩ := cn_main hI nf hx h1 h25 hn
  exact cn_renorm fh fl hK hl (Or.inr hh) hy

end Mathri.Compoundn
