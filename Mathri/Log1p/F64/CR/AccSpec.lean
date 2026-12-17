/-
**The accurate paths of the binary64 `log1p_cr` round right**, under the axiom
`Mathri.TMD.log1p_tmd`:

* `x ≥ 2^-26` (`lpAcc_spec`): `log2 (V/2^376) + K` is (nearly) `L = log2(1 + x)` (`lpV_log`), the
  kernel computes it within `2^-123·log2 (V/2^376)` (`Mathri.Asinh.asLogV_err`), together within
  `2^-122·L` (`lp_S_comb`), and `T'` is within `(2^-120 + 2^-180)·log(1 + x)` (`lpTo_err`);
* `-1 < x ≤ -2^-26` (`lpNAcc_spec`): the kernel on `u = (1 + a)/(1 - a)` (`atanh_cr`'s `V`,
  `Mathri.Asinh.atCRV_facts`) and on `1 + a`, `a = |x|`, each within `2^-122` of its logarithm;
  their difference within `6·2^-123·L`, `L = -log2(1 - a)` (`lp_N_comb`).

Then `log2`'s output (`Mathri.Log2.l64OutT_spec`) rounds a value within `2^-119·|log1p x|` of
`log1p x`. `LpPre`, `LpNPre` state what the word programs need, and every input meets them
(`lpPre_of`, `lpNPre_of`).
-/
module

public import Mathri.Log1p.F64.CR.AccV
public import Mathri.Log1p.F64.CR.TMD
public import Mathri.Log2.F64.CR.AccSpec
public import Mathri.Atan.F64.CR.AccInst
import Mathri.Log1p.F64.CR.AccErr
import Mathri.Log1p.F64.CR.FastArg
import Mathri.Asinh.F64.CR.AccLogV
import Mathri.Asinh.F64.CR.AccWord
import Mathri.Asinh.F64.CR.AtanhAccW
import Mathri.Asinh.F64.CR.LinPre
import Mathri.Atan.F64.CR.AccSpecWord
import Mathri.F64.Exact
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Log1p

open Mathri.F64 Mathri.Atan Mathri.Log2 Mathri.Asinh FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- The word of a finite `x` with `|x| ≥ 2^-26`. -/
theorem lp_word {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 26 ≤ |val x|) :
    997 ≤ arcE (ExecFloat.Binary.toNatBits x) ∧ arcE (ExecFloat.Binary.toNatBits x) ≤ 2046 ∧
      |val x| = (arcM (ExecFloat.Binary.toNatBits x) : ℝ) *
        2 ^ ((arcE (ExecFloat.Binary.toNatBits x) : ℤ) - 1075) ∧
      val x = (if arcS (ExecFloat.Binary.toNatBits x) then -1 else 1) * |val x| := by
  obtain ⟨-, -, hE2, hxa, -, hsg⟩ :=
    arc_word hx ((by norm_num : (1 : ℝ) / 2 ^ 55 ≤ 1 / 2 ^ 26).trans hlo)
  exact ⟨asE_ge hx hlo, hE2, hxa, hsg⟩

/-- Below `1` in magnitude, the exponent field is at most `1022`. -/
theorem lp_E_lt1 {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 26 ≤ |val x|) (h1 : |val x| < 1) :
    arcE (ExecFloat.Binary.toNatBits x) ≤ 1022 := by
  obtain ⟨-, -, hxa, -⟩ := lp_word hx hlo
  set w := ExecFloat.Binary.toNatBits x
  have hM1 : 2 ^ 52 ≤ arcM w := by unfold arcM; omega
  by_contra h
  have k1 : (2 : ℝ) ^ 52 * 2 ^ ((arcE w : ℤ) - 1075) ≤ |val x| := by
    rw [hxa]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hM1) (by positivity)
  have k2 : (1 : ℝ) ≤ 2 ^ 52 * 2 ^ ((arcE w : ℤ) - 1075) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
    have hb : (1023 : ℤ) ≤ arcE w := by exact_mod_cast (show 1023 ≤ arcE w by omega)
    exact one_le_zpow₀ (by norm_num) (by
      generalize ((arcE w : ℕ) : ℤ) = E at hb ⊢; push_cast; linarith only [hb])
  linarith only [k1, k2, h1]

/-! ## `x > 0` -/

/-- **`T'` against `log(1 + x)·2^256`** for `x ≥ 2^-26`, with `S2 ≤ S1` and `log(1 + x) ≤ 711`. -/
theorem lpTo_core {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 26 ≤ |val x|)
    (hpos : 0 < val x) :
    (asLogV D (lpK (ExecFloat.Binary.toNatBits x)) (lpV (ExecFloat.Binary.toNatBits x))).2 ≤
        (asLogV D (lpK (ExecFloat.Binary.toNatBits x)) (lpV (ExecFloat.Binary.toNatBits x))).1 ∧
      |(lpTo D (ExecFloat.Binary.toNatBits x) : ℝ) - Real.log (1 + val x) * 2 ^ 256| ≤
        Real.log (1 + val x) * 2 ^ 256 / 2 ^ 120 + Real.log (1 + val x) * 2 ^ 256 / 2 ^ 180 ∧
      1 / 2 ^ 27 ≤ Real.log (1 + val x) ∧ Real.log (1 + val x) ≤ 711 := by
  set w := ExecFloat.Binary.toNatBits x with hw
  obtain ⟨hE0, hE1, hxa, -⟩ := lp_word hx hlo
  rw [← hw] at hE0 hE1 hxa
  rw [abs_of_pos hpos] at hxa
  obtain ⟨r1, r2, -, -⟩ := lpV_range w hE0 hE1
  have hlog := lpV_log w hE0 hE1
  rw [← hxa] at hlog
  set V := lpV w with hVd
  set K := lpK w with hKd
  have hK := asLogV_err hI hD K (by omega : 2 ^ 376 ≤ V) r2 (Or.inr r1)
  set S := asLogV D K V with hSd
  set lv := Real.logb 2 ((V : ℝ) / 2 ^ 376) with hlvd
  set L := Real.logb 2 (1 + val x) with hLd
  have hL0 : 0 ≤ L := Real.logb_nonneg (by norm_num) (by linarith only [hpos])
  have hlog' : |lv + K - L| ≤ L / 2 ^ 142 :=
    hlog.trans (div_le_div_of_nonneg_left hL0 (by norm_num) (by norm_num))
  have hc := lp_S_comb (by positivity) hK hlog'
  have h1 : -1 + 1 / 2 ^ 53 ≤ val x := by linarith only [hpos]
  obtain ⟨hY, hY1, -, -⟩ := lp_ell hx h1 hlo
  have hYp : 0 < Real.log (1 + val x) := Real.log_pos (by linarith only [hpos])
  rw [abs_of_pos hYp] at hY hY1
  have hLY : L = Real.log (1 + val x) / Real.log 2 := Mathri.Real.logb2_eq _
  rw [hLY] at hc
  obtain ⟨hS21, hT⟩ := lpTo_err hY (hc.trans (by
    have : 0 ≤ Real.log (1 + val x) / Real.log 2 * 2 ^ 256 :=
      mul_nonneg (div_nonneg hYp.le Mathri.Real.log2_pos.le) (by positivity)
    rw [show 6 * (Real.log (1 + val x) / Real.log 2) * 2 ^ 256 / 2 ^ 123 =
      Real.log (1 + val x) / Real.log 2 * 2 ^ 256 * (6 / 2 ^ 123) by ring,
      show Real.log (1 + val x) / Real.log 2 * 2 ^ 256 / 2 ^ 122 =
      Real.log (1 + val x) / Real.log 2 * 2 ^ 256 * (1 / 2 ^ 122) by ring]
    exact mul_le_mul_of_nonneg_left (by norm_num) this))
  exact ⟨hS21, hT, hY, hY1⟩

/-- **The accurate path for `x ≥ 2^-26` is `RN(log1p x)`** (axiom `Mathri.TMD.log1p_tmd`). -/
theorem lpAcc_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 26 ≤ |val x|)
    (hpos : 0 < val x) :
    Fin64 (ExecFloat.Binary.ofNatBits (lpAcc D (ExecFloat.Binary.toNatBits x)) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (lpAcc D (ExecFloat.Binary.toNatBits x)) : Binary64) =
        Model.roundAt fmt (Real.log (1 + val x)) := by
  set w := ExecFloat.Binary.toNatBits x with hw
  obtain ⟨-, hT, hY27, hY1⟩ := lpTo_core hI hD hx hlo hpos
  rw [← hw] at hT
  obtain ⟨-, -, -, hsgn⟩ := lp_word hx hlo
  rw [← hw] at hsgn
  have hs : arcS w = false := by
    by_contra h
    rw [Bool.not_eq_false] at h
    rw [h, ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hsgn
    have := abs_nonneg (val x)
    linarith only [hsgn, hpos, this]
  set Y := Real.log (1 + val x) with hYd
  have hY0 : 0 ≤ Y := le_trans (by positivity) hY27
  have hDo : |(if arcS w then -1 else 1) * (lpTo D w : ℝ) - Y * 2 ^ 256| ≤
      |Y| * 2 ^ 256 / 2 ^ 120 + |Y| * 2 ^ 256 / 2 ^ 180 := by
    rw [hs, abs_of_nonneg hY0]; simp only [Bool.false_eq_true, ↓reduceIte, one_mul]; exact hT
  obtain ⟨hf, v, hv, hval⟩ := l64OutT_spec (by rw [abs_of_nonneg hY0]; linarith only [hY1])
    (Or.inr (by rw [abs_of_nonneg hY0]; exact le_trans (by norm_num) hY27)) hDo
  refine ⟨hf, ?_⟩
  unfold lpAcc
  rw [hval]
  refine round_eq_of_tmd64 (by unfold Mathri.TMD.log1pB; positivity)
    (Mathri.TMD.log1p_tmd x hx hlo (by linarith only [hpos])) ?_
  unfold Mathri.TMD.log1pB
  refine hv.trans ?_
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by norm_num)

/-! ## `x < 0` -/

/-- `log2 u - log2(1 + a) = -log2(1 - a) ≥ log2(1 + a)`, `u = (1 + a)/(1 - a)`. -/
private theorem lp_LuLp {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    Real.logb 2 ((1 + a) / (1 - a)) - Real.logb 2 (1 + a) = -Real.log (1 - a) / Real.log 2 ∧
      Real.logb 2 (1 + a) ≤ Real.logb 2 ((1 + a) / (1 - a)) - Real.logb 2 (1 + a) := by
  have hp : 0 < 1 + a := by linarith only [h0]
  have hm : 0 < 1 - a := by linarith only [h1]
  have e : Real.logb 2 ((1 + a) / (1 - a)) - Real.logb 2 (1 + a) = -Real.log (1 - a) / Real.log 2 := by
    rw [Real.logb_div hp.ne' hm.ne', Mathri.Real.logb2_eq (1 - a)]; ring
  refine ⟨e, ?_⟩
  rw [e, Mathri.Real.logb2_eq, div_le_div_iff_of_pos_right Mathri.Real.log2_pos,
    show -Real.log (1 - a) = Real.log ((1 - a)⁻¹) by rw [Real.log_inv]]
  refine Real.log_le_log hp ?_
  rw [le_inv_comm₀ hp hm]
  rw [inv_eq_one_div, le_div_iff₀ hp]
  nlinarith only [h0]

/-- **`T'` against `|log(1 + x)|·2^256`** for `-1 < x ≤ -2^-26`. -/
theorem lpNTo_core {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) {DA : ArcAccData} (hDA : ArcAccInst DA) {x : Binary64}
    (hx : Fin64 x) (hlo : 1 / 2 ^ 26 ≤ |val x|) (hneg : val x < 0) (h1 : -1 < val x) :
    (asLogV D (atCRK (ExecFloat.Binary.toNatBits x)) (atCRV DA (ExecFloat.Binary.toNatBits x))).2 ≤
        (asLogV D (atCRK (ExecFloat.Binary.toNatBits x)) (atCRV DA (ExecFloat.Binary.toNatBits x))).1 ∧
      (asLogV D (lpK (ExecFloat.Binary.toNatBits x)) (lpV (ExecFloat.Binary.toNatBits x))).2 ≤
        (asLogV D (lpK (ExecFloat.Binary.toNatBits x)) (lpV (ExecFloat.Binary.toNatBits x))).1 ∧
      (lpNS DA D (ExecFloat.Binary.toNatBits x)).2 ≤ (lpNS DA D (ExecFloat.Binary.toNatBits x)).1 ∧
      |(lpNTo DA D (ExecFloat.Binary.toNatBits x) : ℝ) - -Real.log (1 + val x) * 2 ^ 256| ≤
        -Real.log (1 + val x) * 2 ^ 256 / 2 ^ 120 + -Real.log (1 + val x) * 2 ^ 256 / 2 ^ 180 ∧
      1 / 2 ^ 27 ≤ -Real.log (1 + val x) ∧ -Real.log (1 + val x) ≤ 711 := by
  set w := ExecFloat.Binary.toNatBits x with hw
  have hlt1 : |val x| < 1 := by rw [abs_of_neg hneg]; linarith only [h1]
  have hE1 := lp_E_lt1 hx hlo hlt1
  obtain ⟨hE0, -, hxa, -⟩ := lp_word hx hlo
  rw [← hw] at hE0 hE1 hxa
  set a := |val x| with had
  have hxa' : val x = -a := by rw [had, abs_of_neg hneg]; ring
  have ha0 : 0 < a := by rw [had]; exact abs_pos.2 hneg.ne
  -- `u`
  obtain ⟨u1, u2, -, hlogu⟩ := atCRV_facts hDA (by omega) hE1
  rw [← hxa] at hlogu
  have hKu := asLogV_err hI hD (atCRK w) (by omega : 2 ^ 376 ≤ atCRV DA w) u2 (Or.inr u1)
  set Su := asLogV D (atCRK w) (atCRV DA w) with hSud
  set Lu := Real.logb 2 ((1 + a) / (1 - a)) with hLud
  have hcu := lp_S_comb (by positivity) hKu hlogu
  -- `1 + a`
  obtain ⟨p1, p2, -, hK0⟩ := lpV_range w hE0 (by omega)
  have hlogp := lpV_log w hE0 (by omega)
  rw [← hxa] at hlogp
  have hKp := asLogV_err hI hD (lpK w) (by omega : 2 ^ 376 ≤ lpV w) p2 (Or.inr p1)
  set Sp := asLogV D (lpK w) (lpV w) with hSpd
  set Lp := Real.logb 2 (1 + a) with hLpd
  have hLp0 : 0 ≤ Lp := Real.logb_nonneg (by norm_num) (by linarith only [ha0])
  have hcp := lp_S_comb (by positivity) hKp
    (hlogp.trans (div_le_div_of_nonneg_left hLp0 (by norm_num) (by norm_num)))
  obtain ⟨hLL, hLp⟩ := lp_LuLp ha0 hlt1
  have hN := lp_N_comb hcu hcp hLp
  rw [hLL] at hN
  -- `Y = -log(1 - a)`
  obtain ⟨hY27, hY1, -, hYn⟩ := lp_ell hx (lp_ge_m1 hx h1) hlo
  have hYneg := hYn hneg
  rw [abs_of_neg hYneg] at hY27 hY1
  rw [hxa', show 1 + -a = 1 - a by ring] at hY27 hY1 ⊢
  have hLu0 : 0 ≤ Lu := by linarith only [hLp0, hLp]
  have hu21 : Su.2 ≤ Su.1 := by
    have := (abs_le.1 hcu).1
    have k : Lu * 2 ^ 256 / 2 ^ 122 ≤ Lu * 2 ^ 256 := div_le_self (by positivity) (by norm_num)
    have : (Su.2 : ℝ) ≤ Su.1 := by linarith only [this, k]
    exact_mod_cast this
  have hp21 : Sp.2 ≤ Sp.1 := by
    have := (abs_le.1 hcp).1
    have k : Lp * 2 ^ 256 / 2 ^ 122 ≤ Lp * 2 ^ 256 := div_le_self (by positivity) (by norm_num)
    have : (Sp.2 : ℝ) ≤ Sp.1 := by linarith only [this, k]
    exact_mod_cast this
  have hS : ((lpNS DA D w).1 : ℝ) - (lpNS DA D w).2 = ((Su.1 : ℝ) - Su.2) - ((Sp.1 : ℝ) - Sp.2) := by
    simp only [lpNS, ← hSud, ← hSpd]; rw [Nat.cast_sub hu21, Nat.cast_sub hp21]
  rw [← hS] at hN
  obtain ⟨hS21, hT⟩ := lpTo_err hY27 hN
  exact ⟨hu21, hp21, hS21, hT, hY27, hY1⟩

/-- **The accurate path for `-1 < x ≤ -2^-26` is `RN(log1p x)`** (axiom `Mathri.TMD.log1p_tmd`). -/
theorem lpNAcc_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) {DA : ArcAccData} (hDA : ArcAccInst DA) {x : Binary64}
    (hx : Fin64 x) (hlo : 1 / 2 ^ 26 ≤ |val x|) (hneg : val x < 0) (h1 : -1 < val x) :
    Fin64 (ExecFloat.Binary.ofNatBits (lpNAcc DA D (ExecFloat.Binary.toNatBits x)) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (lpNAcc DA D (ExecFloat.Binary.toNatBits x)) : Binary64) =
        Model.roundAt fmt (Real.log (1 + val x)) := by
  set w := ExecFloat.Binary.toNatBits x with hw
  obtain ⟨-, -, -, hT, hY27, hY1⟩ := lpNTo_core hI hD hDA hx hlo hneg h1
  rw [← hw] at hT
  obtain ⟨-, -, -, hsgn⟩ := lp_word hx hlo
  rw [← hw] at hsgn
  have hs : arcS w = true := by
    by_contra h
    rw [Bool.not_eq_true] at h
    rw [h] at hsgn
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hsgn
    have := abs_nonneg (val x)
    linarith only [hsgn, hneg, this]
  set Y := Real.log (1 + val x) with hYd
  have hY0 : Y < 0 := by linarith only [hY27]
  have hDo : |(if arcS w then -1 else 1) * (lpNTo DA D w : ℝ) - Y * 2 ^ 256| ≤
      |Y| * 2 ^ 256 / 2 ^ 120 + |Y| * 2 ^ 256 / 2 ^ 180 := by
    rw [hs, abs_of_neg hY0, ite_eq_left_of_eq_true _ _ (eq_true rfl),
      show -1 * (lpNTo DA D w : ℝ) - Y * 2 ^ 256 = -((lpNTo DA D w : ℝ) - -Y * 2 ^ 256) by ring,
      abs_neg]
    exact hT
  obtain ⟨hf, v, hv, hval⟩ := l64OutT_spec (by rw [abs_of_neg hY0]; linarith only [hY1])
    (Or.inr (by rw [abs_of_neg hY0]; exact le_trans (by norm_num) hY27)) hDo
  refine ⟨hf, ?_⟩
  unfold lpNAcc
  rw [hval]
  refine round_eq_of_tmd64 (by unfold Mathri.TMD.log1pB; positivity)
    (Mathri.TMD.log1p_tmd x hx hlo h1) ?_
  unfold Mathri.TMD.log1pB
  refine hv.trans ?_
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by norm_num)

/-! ## What the word programs need -/

/-- What the word program for `x ≥ 2^-26` needs of the word `w`. -/
def LpPre (D : L64AccData) (w : ℕ) : Prop :=
  997 ≤ arcE w ∧ arcE w ≤ 2046 ∧ 2 ^ 376 ≤ lpV w ∧ lpV w < 2 ^ 381 ∧
    asWf (asP D (lpV w)) ≤ 2 ^ 184 ∧
    (asLogV D (lpK w) (lpV w)).2 ≤ (asLogV D (lpK w) (lpV w)).1 ∧ 2 ^ 194 ≤ lpTo D w

/-- `T' ≥ 2^194` from `T'` within `2^-119·Y·2^256` of `Y·2^256`, `Y ≥ 2^-27`. -/
private theorem lp_T194 {T : ℕ} {Y : ℝ} (hY : 1 / 2 ^ 27 ≤ Y)
    (hT : |(T : ℝ) - Y * 2 ^ 256| ≤ Y * 2 ^ 256 / 2 ^ 120 + Y * 2 ^ 256 / 2 ^ 180) : 2 ^ 194 ≤ T := by
  have h1 := (abs_le.1 hT).1
  have h2 : (2 : ℝ) ^ 194 ≤ T := by
    have h3 : (2 : ℝ) ^ 194 + (Y * 2 ^ 256 / 2 ^ 120 + Y * 2 ^ 256 / 2 ^ 180) ≤ Y * 2 ^ 256 := by
      have : (2 : ℝ) ^ 194 ≤ Y * (2 ^ 256 - 2 ^ 136 - 2 ^ 76) := by
        have := mul_le_mul_of_nonneg_right hY (by norm_num : (0 : ℝ) ≤ 2 ^ 256 - 2 ^ 136 - 2 ^ 76)
        refine le_trans ?_ this; norm_num
      linarith only [this]
    linarith only [h1, h3]
  exact_mod_cast h2

/-- **Every finite `x ≥ 2^-26` meets `LpPre`.** -/
theorem lpPre_of {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 26 ≤ |val x|)
    (hpos : 0 < val x) : LpPre D (ExecFloat.Binary.toNatBits x) := by
  obtain ⟨hE0, hE1, -, -⟩ := lp_word hx hlo
  obtain ⟨r1, r2, -, -⟩ := lpV_range _ hE0 hE1
  obtain ⟨hS, hT, hY, -⟩ := lpTo_core hI hD hx hlo hpos
  exact ⟨hE0, hE1, by omega, r2, asWf_le hI hD (by omega) r2, hS, lp_T194 hY hT⟩

/-- What the word program for `-1 < x ≤ -2^-26` needs of the word `w`. -/
def LpNPre (DA : ArcAccData) (D : L64AccData) (w : ℕ) : Prop :=
  997 ≤ arcE w ∧ arcE w ≤ 1022 ∧ 2 ^ 376 ≤ atCRV DA w ∧ atCRV DA w < 2 ^ 381 ∧
    asWf (asP D (atCRV DA w)) ≤ 2 ^ 184 ∧ 2 ^ 376 ≤ lpV w ∧ lpV w < 2 ^ 381 ∧
    asWf (asP D (lpV w)) ≤ 2 ^ 184 ∧
    (asLogV D (atCRK w) (atCRV DA w)).2 ≤ (asLogV D (atCRK w) (atCRV DA w)).1 ∧
    (asLogV D (lpK w) (lpV w)).2 ≤ (asLogV D (lpK w) (lpV w)).1 ∧
    (lpNS DA D w).2 ≤ (lpNS DA D w).1 ∧ 2 ^ 194 ≤ lpNTo DA D w

/-- **Every finite `-1 < x ≤ -2^-26` meets `LpNPre`.** -/
theorem lpNPre_of {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) {DA : ArcAccData} (hDA : ArcAccInst DA) {x : Binary64}
    (hx : Fin64 x) (hlo : 1 / 2 ^ 26 ≤ |val x|) (hneg : val x < 0) (h1 : -1 < val x) :
    LpNPre DA D (ExecFloat.Binary.toNatBits x) := by
  have hlt1 : |val x| < 1 := by rw [abs_of_neg hneg]; linarith only [h1]
  have hE1 := lp_E_lt1 hx hlo hlt1
  obtain ⟨hE0, -, -, -⟩ := lp_word hx hlo
  obtain ⟨u1, u2, -, -⟩ := atCRV_facts hDA (by omega) hE1
  obtain ⟨r1, r2, -, -⟩ := lpV_range _ hE0 (by omega)
  obtain ⟨hu, hp, hS, hT, hY, -⟩ := lpNTo_core hI hD hDA hx hlo hneg h1
  exact ⟨hE0, hE1, by omega, u2, asWf_le hI hD (by omega) u2, by omega, r2,
    asWf_le hI hD (by omega) r2, hu, hp, hS, lp_T194 hY hT⟩

end Mathri.Log1p
