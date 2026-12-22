/-
The error of the binary64 `compoundn_p12`'s exponent (`Mathri.Compoundn.cqT`), with no axiom: for
`Lk + ck` within `4.0005u·|ℓ| + 2^-1072` of `ℓ = log2(1 + x)` and `|ck| ≤ |ℓ|/2^20`
(`cq_t_real`), `t = fma(nd, Lk, RN(nd·ck))` is within `5.001u·|nd·ℓ| + 2^-1000` of `nd·ℓ`, the
bound of `pow`'s `p12` exponent (`Mathri.Pow.pq_exp`). Both arms of `cqLK` keep it:

* `|x| < 2^-25`: `ck = 0`, `Lk = RN(h + l)` for `cn_small`'s pair, within `2^-72·|ℓ|`;
* above: `Lk` is `log2_p1`'s fast path on `X` (`pq_log`: `2^-51·|log2 X| + 2^-1072`), and
  `ck = RN(c·K)` for `c = RN(T/X)` (`X + T = 1 + x`, `|T| ≤ X/2^52`) within `2^-100` of
  `log2(1 + x) - log2 X` (`cq_main`).
-/
module

public import Mathri.Compoundn.F64.P12.Fn
public import Mathri.Log2p1.Spec
public import Mathri.Log2.F64.P1.Kernel
import Mathri.Compoundn.F64.Small
import Mathri.Compoundn.F64.Shell
import Mathri.Pow.F64.P0.Spec
import Mathri.Pow.F64.P12.Core
import Mathri.Log2p1.F64.CR.FastMain
import Mathri.Log2p1.F64.P0.Err
import Mathri.Log2p1.F64.Consts
import Mathri.Log1p.F64.P0.Red
import Mathri.Log2.F64.Spec
import Mathri.F64.Exact
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Compoundn

open Mathri.Pow
open Mathri.F64 Mathri.Log2p1 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2 (LQ64Words LQ64Inst abs_logb2_le64)

set_option exponentiation.threshold 2000

private theorem η_small : η ≤ 1 / 2 ^ 1072 := by
  rw [show (1 : ℝ) / 2 ^ 1072 = 2 ^ (-1072 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- **The exponent on real numbers**: `T` within one rounding of `Y·Lk + P`, `P` within one rounding
of `Y·q`, `Lk + q` within `4.0005u·|ℓ| + 2^-1072` of `ℓ`, `|q| ≤ |ℓ|/2^20`, `|Y| ≤ 2^64`: `T` is
within `5.001u·|Y·ℓ| + 2^-1000` of `Y·ℓ`. -/
theorem cq_t_real {Y Lk q ℓ P T : ℝ}
    (hL : |Lk + q - ℓ| ≤ 40005 / 10000 / 2 ^ 53 * |ℓ| + 1 / 2 ^ 1072) (hq : |q| ≤ |ℓ| / 2 ^ 20)
    (hy : |Y| ≤ 2 ^ 64) (hp : |P - Y * q| ≤ 1 / 2 ^ 53 * |Y * q| + η)
    (hT : |T - (Y * Lk + P)| ≤ 1 / 2 ^ 53 * |Y * Lk + P| + η) :
    |T - Y * ℓ| ≤ 5001 / 1000 / 2 ^ 53 * |Y * ℓ| + 1 / 2 ^ 1000 := by
  have hη := η_small
  have m0 : 0 ≤ |Y * ℓ| := abs_nonneg _
  have e1 : |Y * (Lk + q - ℓ)| ≤ 40005 / 10000 / 2 ^ 53 * |Y * ℓ| + 1 / 2 ^ 1008 := by
    rw [abs_mul]
    have h1 := mul_le_mul_of_nonneg_left hL (abs_nonneg Y)
    have h2 : |Y| * (1 / 2 ^ 1072) ≤ 2 ^ 64 * (1 / 2 ^ 1072) :=
      mul_le_mul_of_nonneg_right hy (by norm_num)
    have h3 : |Y| * (40005 / 10000 / 2 ^ 53 * |ℓ|) = 40005 / 10000 / 2 ^ 53 * |Y * ℓ| := by
      rw [abs_mul]; ring
    have h4 : |Y| * (40005 / 10000 / 2 ^ 53 * |ℓ| + 1 / 2 ^ 1072) =
        |Y| * (40005 / 10000 / 2 ^ 53 * |ℓ|) + |Y| * (1 / 2 ^ 1072) := by ring
    have h5 : (2 : ℝ) ^ 64 * (1 / 2 ^ 1072) = 1 / 2 ^ 1008 := by norm_num
    linarith only [h1, h2, h3, h4, h5]
  have e2 : |P - Y * q| ≤ 1 / 2 ^ 53 / 2 ^ 20 * |Y * ℓ| + 1 / 2 ^ 1072 := by
    have h1 : |Y * q| ≤ |Y * ℓ| / 2 ^ 20 := by
      rw [abs_mul, abs_mul]
      have := mul_le_mul_of_nonneg_left hq (abs_nonneg Y)
      linarith only [this, show |Y| * (|ℓ| / 2 ^ 20) = |Y| * |ℓ| / 2 ^ 20 by ring]
    linarith only [hp, h1, hη]
  have e3 : (Y * Lk + P) - Y * ℓ = Y * (Lk + q - ℓ) + (P - Y * q) := by ring
  have e4 : |(Y * Lk + P) - Y * ℓ| ≤
      (40005 / 10000 / 2 ^ 53 + 1 / 2 ^ 53 / 2 ^ 20) * |Y * ℓ| + (1 / 2 ^ 1008 + 1 / 2 ^ 1072) := by
    rw [e3]
    have := abs_add_le (Y * (Lk + q - ℓ)) (P - Y * q)
    linarith only [this, e1, e2]
  have e5 : |Y * Lk + P| ≤ |Y * ℓ| + |(Y * Lk + P) - Y * ℓ| := by
    have := abs_sub_abs_le_abs_sub (Y * Lk + P) (Y * ℓ)
    linarith only [this]
  have e6 : T - Y * ℓ = (T - (Y * Lk + P)) + ((Y * Lk + P) - Y * ℓ) := by ring
  rw [e6]
  have := abs_add_le (T - (Y * Lk + P)) ((Y * Lk + P) - Y * ℓ)
  have h8 : (1 : ℝ) / 2 ^ 1008 + 1 / 2 ^ 1072 + 1 / 2 ^ 1072 + 1 / 2 ^ 1008 ≤ 1 / 2 ^ 1000 := by
    norm_num
  linarith only [this, hT, e4, e5, hη, h8, m0]

/-! ## The pair -/

/-- The properties of `(Lk, ck)` for `ℓ = log2(1 + x)`. -/
def CqPair (Lk ck : Binary64) (ℓ : ℝ) : Prop :=
  Fin64 Lk ∧ Fin64 ck ∧ |val Lk + val ck - ℓ| ≤ 40005 / 10000 / 2 ^ 53 * |ℓ| + 1 / 2 ^ 1072 ∧
    |val ck| ≤ |ℓ| / 2 ^ 20 ∧ |ℓ| ≤ 2048

/-- `RN(h + l)` for a pair within `2^-72·|ℓ|` of `ℓ`. -/
private theorem cq_round {h l : Binary64} {ℓ : ℝ} (fh : Fin64 h) (fl : Fin64 l)
    (hhl : |val h + val l - ℓ| ≤ 1 / 2 ^ 72 * |ℓ|) (hℓ : |ℓ| ≤ 2048) :
    Fin64 (h + l) ∧ |val (h + l) - ℓ| ≤ 40005 / 10000 / 2 ^ 53 * |ℓ| + 1 / 2 ^ 1072 := by
  have hη := η_small
  have hb : |val h + val l| ≤ |ℓ| + 1 / 2 ^ 72 * |ℓ| := by
    have := abs_sub_abs_le_abs_sub (val h + val l) ℓ
    linarith only [this, hhl]
  have hb2 : |val h + val l| ≤ 2 ^ 64 := by
    have : 1 / 2 ^ 72 * |ℓ| ≤ 1 / 2 ^ 72 * 2048 :=
      mul_le_mul_of_nonneg_left hℓ (by norm_num)
    linarith only [hb, hℓ, this]
  obtain ⟨fs, vs⟩ := add_ok fh fl hb2
  refine ⟨fs, ?_⟩
  have he := roundAt_err (val h + val l)
  rw [u_eq] at he
  have e : val (h + l) - ℓ = (Model.roundAt fmt (val h + val l) - (val h + val l)) +
      ((val h + val l) - ℓ) := by rw [vs]; ring
  rw [e]
  have := abs_add_le (Model.roundAt fmt (val h + val l) - (val h + val l)) ((val h + val l) - ℓ)
  have h0 : 0 ≤ |ℓ| := abs_nonneg _
  linarith only [this, he, hb, hhl, hη, h0]

set_option maxRecDepth 8000 in
/-- **The small arm**: `2^-450 ≤ |x| < 2^-25`, `ck = 0`, `Lk = RN(h + l)`. -/
theorem cq_small (P : LQ64Words) {x : Binary64} (hx : Fin64 x) (h0 : 1 / 2 ^ 450 ≤ |val x|)
    (h1 : |val x| < 1 / 2 ^ 25) (hs : (absW x).toNat < (BitVec.ofNat 64 wSmall).toNat) :
    CqPair (cqLK P x).1 (cqLK P x).2 (log2p1R (val x)) := by
  have eq : cqLK P x = (x * d64 wKh + (fmsN false x (d64 wKh) (x * d64 wKh) +
      x * (d64 wKl + x * (d64 wK2 + x * d64 wK3))), d64 wZero64) := by
    unfold cqLK; simp only [decide_eq_true hs, ite_true]
  obtain ⟨fh, fl, hhl, -, -, hℓ⟩ := cn_small false hx h0 h1
  obtain ⟨f0, v0⟩ := sp64_zero64
  obtain ⟨fs, hr⟩ := cq_round fh fl hhl hℓ
  rw [eq]
  refine ⟨fs, f0, ?_, ?_, hℓ⟩
  · dsimp only; rw [v0, add_zero]; exact hr
  · dsimp only; rw [v0, abs_zero]; positivity

set_option maxRecDepth 8000 in
/-- **The main arm**: `2^-25 ≤ |x|`, `x ≥ -1 + 2^-53`. -/
theorem cq_main {P : LQ64Words} {ch cl c0 c1 c2 c3 c4 c5 c6 c7 : ℚ}
    (hI : LQ64Inst true P ch cl c0 c1 c2 c3 c4 c5 c6 c7) {x : Binary64} (hx : Fin64 x)
    (h1 : -1 + 1 / 2 ^ 53 ≤ val x) (h25 : 1 / 2 ^ 25 ≤ |val x|)
    (hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (hs : ¬ (absW x).toNat < (BitVec.ofNat 64 wSmall).toNat) :
    CqPair (cqLK P x).1 (cqLK P x).2 (log2p1R (val x)) := by
  obtain ⟨fK, vK, -, -, -, -, -, kB, k1, k2⟩ := kConsts
  have cK : |val (d64 wKh)| ≤ 2 := by rw [vK, abs_le]; constructor <;> norm_num
  have hLg := lg_ge25 (by linarith only [h1]) h25
  obtain ⟨fX, fT, hsum, hX0, hT⟩ := Mathri.Log1p.log1pT_spec hx h1 hn
  have hXp : 0 < val (Mathri.Log1p.log1pT x).1 := lt_of_lt_of_le (by norm_num) hX0
  obtain ⟨fc, ec⟩ := c_spec hx h1 fX fT hXp hT
  have hu := u_eq
  have hη := η_small
  set X := (Mathri.Log1p.log1pT x).1
  set T := (Mathri.Log1p.log1pT x).2
  have eX : ofW64 (word64 X) = X := ofW64_word64 X
  have fX' : Fin64 (ofW64 (word64 X)) := by rw [eX]; exact fX
  have hXp' : 0 < val (ofW64 (word64 X)) := by rw [eX]; exact hXp
  obtain ⟨fL, hLk⟩ := pq_log hI fX' hXp'
  rw [eX] at hLk
  have hlam := abs_logb2_le64 fX hXp
  have ec' : cnC x = (if (absW x).toNat < 0x7fd0000000000000 then T else d64 wZero64) / X := rfl
  have eq : cqLK P x = (p12Log P (word64 X), cnC x * d64 wKh) := by
    unfold cqLK; simp only [decide_eq_true_eq, hs, ite_false]; rfl
  rw [eq]; dsimp only
  rw [← ec'] at fc ec
  set Lk := p12Log P (word64 X)
  set lb := Real.logb 2 (val X)
  have hl0 : 0 ≤ |lb| := abs_nonneg _
  set ε := val T / val X with hεd
  have hε : |ε| ≤ 1 / 2 ^ 52 := by
    rw [abs_div, abs_of_pos hXp, div_le_iff₀ hXp]; linarith only [hT]
  set c := val (cnC x)
  have bc : |c| ≤ 1 / 2 ^ 51 := by
    have := abs_sub_abs_le_abs_sub c ε; linarith only [this, ec, hε]
  have bq0 : |c * val (d64 wKh)| ≤ 1 / 2 ^ 50 := by
    have := pmc (x := c) rfl cK; linarith only [this, bc]
  obtain ⟨fq, vq⟩ := mul_ok fc fK (by linarith only [bq0])
  have heq := roundAt_err (c * val (d64 wKh))
  rw [u_eq, ← vq] at heq
  set q := val (cnC x * d64 wKh)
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
  have bq : |q| ≤ 1 / 2 ^ 49 := by
    have := abs_sub_abs_le_abs_sub q (c * val (d64 wKh))
    linarith only [this, heq, bq0, hη]
  refine ⟨fL, fq, ?_, ?_, hyu.trans (by norm_num)⟩
  · have key : val Lk + q - log2p1R (val x) = (val Lk - lb) + (q - c * val (d64 wKh)) +
        c * (6497320848556798 / 2 ^ 52 - iL2) + (c - ε) * iL2 - (Real.log (1 + ε) - ε) * iL2 := by
      rw [hL, vK]; ring
    rw [key]
    have t4 : |c * (6497320848556798 / 2 ^ 52 - iL2)| ≤ |c| * (1 / 2 ^ 55) := pmc rfl kB
    have t5 : |(c - ε) * iL2| ≤ (1 / 2 ^ 52 / 2 ^ 53 + 1 / 2 ^ 200) * (1443 / 1000) := by
      rw [abs_mul, abs_of_pos iL0]; exact mul_le_mul ec k2 iL0.le (by positivity)
    have t6 : |(Real.log (1 + ε) - ε) * iL2| ≤ 1 / 2 ^ 104 * (1443 / 1000) := by
      rw [abs_mul, abs_of_pos iL0]; exact mul_le_mul hd k2 iL0.le (by positivity)
    have q1 := abs_le.1 hLk
    have q3 := abs_le.1 heq
    have q4 := abs_le.1 t4
    have q5 := abs_le.1 t5
    have q6 := abs_le.1 t6
    rw [abs_le]
    constructor <;>
      linarith only [q1.1, q1.2, q3.1, q3.2, q4.1, q4.2, q5.1, q5.2, q6.1, q6.2, bc, bq0, hlam',
        hL2, hl0, hη]
  · have : (1 : ℝ) / 2 ^ 49 ≤ |log2p1R (val x)| / 2 ^ 20 := by
      linarith only [hL2]
    linarith only [bq, this]

/-- **The pair** of a finite `x > -1`, `|x| ≥ 2^-450`: `Lk + ck` within `4.0005u·|ℓ| + 2^-1072` of
`ℓ = log2(1 + x)`, `ck` small. -/
theorem cq_pair {P : LQ64Words} {ch cl c0 c1 c2 c3 c4 c5 c6 c7 : ℚ}
    (hI : LQ64Inst true P ch cl c0 c1 c2 c3 c4 c5 c6 c7) {x : Binary64} (hx : Fin64 x)
    (hl : -1 < val x) (ht : ¬ (absW x).toNat < wTiny) :
    CqPair (cqLK P x).1 (cqLK P x).2 (log2p1R (val x)) := by
  rw [sp64_absW] at ht
  have h0 : 1 / 2 ^ 450 ≤ |val x| := by
    have k := word_cmp hx (c := wTiny) (by unfold wTiny; norm_num)
    have hw : wordAbs wTiny = 1 / 2 ^ 450 := by unfold wordAbs wTiny; norm_num
    rw [hw] at k
    rcases Nat.lt_or_ge wTiny (ExecFloat.Binary.toNatBits x % 2 ^ 63) with c | c
    · exact (k.2.2 c).le
    · exact (k.2.1 (by omega)).ge
  have hw : (BitVec.ofNat 64 wSmall).toNat = wSmall := by decide
  by_cases hs : (absW x).toNat < (BitVec.ofNat 64 wSmall).toNat
  · have hs' : (absW x).toNat < wSmall := by rwa [hw] at hs
    rw [sp64_absW] at hs'
    have h1 : |val x| < 1 / 2 ^ 25 := by
      have k := (word_cmp hx (c := wSmall) (by unfold wSmall; norm_num)).1 hs'
      have hw : wordAbs wSmall = 1 / 2 ^ 25 := by unfold wordAbs wSmall; norm_num
      rwa [hw] at k
    exact cq_small P hx h0 h1 hs
  · have hs' : ¬ (absW x).toNat < wSmall := by rwa [hw] at hs
    rw [sp64_absW] at hs'
    have h25 : 1 / 2 ^ 25 ≤ |val x| := by
      have k := word_cmp hx (c := wSmall) (by unfold wSmall; norm_num)
      have hw : wordAbs wSmall = 1 / 2 ^ 25 := by unfold wordAbs wSmall; norm_num
      rw [hw] at k
      rcases Nat.lt_or_ge wSmall (ExecFloat.Binary.toNatBits x % 2 ^ 63) with c | c
      · exact (k.2.2 c).le
      · exact (k.2.1 (by omega)).ge
    have hd := (cn_dom_iff x).1 ⟨hx, hl⟩
    have h1 := (Mathri.Log2p1.lp64_dom_of_word (x := x) (by omega) (word_fin hx)).2
    exact cq_main hI hx h1 h25 (by unfold wSmall at hs'; omega) hs

end Mathri.Compoundn
