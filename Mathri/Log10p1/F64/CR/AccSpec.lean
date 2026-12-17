/-
**The accurate paths of the binary64 `log10p1_cr` for `|x| ≥ 2^-26` round right**, under the axiom
`Mathri.TMD.log10p1_tmd`. As `log1p_cr`'s (`Mathri.Log1p.lpTo_core`, `lpNTo_core`), the kernel's
`S1 - S2` (or the difference of two runs, for `x < 0`) is within `2^-120·|L|·2^256` of `L·2^256`,
`L = log2(1 + x)`; then `log10`'s `Mathri.Log10.lgT_err` takes it to `T'` within
`(2^-120 + 2^-180)·|F|·2^256` of `|F|·2^256`, `F = L·log10 2 = log10(1 + x)`, and `log2`'s output
(`Mathri.Log2.l64OutT_spec`) rounds a value within `2^-119·|F|` of `F`.

`LgpPre`, `LgpNPre` state what the word programs need, and every input meets them.
-/
module

public import Mathri.Log10p1.F64.CR.Acc
public import Mathri.Log1p.F64.CR.AccSpec
import Mathri.Log1p.F64.CR.AccErr
import Mathri.Log1p.F64.CR.FastArg
import Mathri.Asinh.F64.CR.AccLogV
import Mathri.Asinh.F64.CR.AtanhAccW
import Mathri.F64.Exact
import Mathri.F64.Bits
import Mathri.Real.Log2
import Mathri.Log10.Real

@[expose] public section

namespace Mathri.Log10p1

open Mathri.F64 Mathri.Atan Mathri.Log2 Mathri.Asinh Mathri.Log1p FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- `L = log2(1 + x)` for `|x| ≥ 2^-26`: `2^-27 ≤ |L| ≤ 1075`. -/
theorem lgp_L {x : Binary64} (hx : Fin64 x) (h1 : -1 < val x) (hlo : 1 / 2 ^ 26 ≤ |val x|) :
    1 / 2 ^ 27 ≤ |Real.logb 2 (1 + val x)| ∧ |Real.logb 2 (1 + val x)| ≤ 1075 := by
  obtain ⟨hY, hY1, -, -⟩ := lp_ell hx (lp_ge_m1 hx h1) hlo
  have hl0 := Mathri.Real.log2_pos
  have hl1 := Mathri.Real.log2_lt
  have hl2 := Mathri.Real.log2_gt
  rw [Mathri.Real.logb2_eq, abs_div, abs_of_pos hl0]
  constructor
  · rw [le_div_iff₀ hl0]; nlinarith only [hY, hl1]
  · rw [div_le_iff₀ hl0]; nlinarith only [hY1, hl2]

/-- `F = L·log10 2`. -/
theorem lgp_F (x : ℝ) : l10p1 x = Real.logb 2 (1 + x) * Real.logb 10 2 := by
  unfold l10p1; exact Mathri.Log10.logb10_eq _

/-- `T'` from the bracket of `lgT_err`, through `log2`'s output, rounds right. -/
private theorem lgp_out {x : Binary64} {T : ℕ} {s : Bool} (hx : Fin64 x) (h1 : -1 < val x)
    (hlo : 1 / 2 ^ 26 ≤ |val x|)
    (hD : |(if s then -1 else 1) * (T : ℝ) - l10p1 (val x) * 2 ^ 256| ≤
      |l10p1 (val x)| * 2 ^ 256 / 2 ^ 120 + |l10p1 (val x)| * 2 ^ 256 / 2 ^ 180) :
    Fin64 (ExecFloat.Binary.ofNatBits (l64OutT T s) : Binary64) ∧ ∃ v : ℝ,
      |v - l10p1 (val x)| ≤ |l10p1 (val x)| / 2 ^ 119 ∧
      val (ExecFloat.Binary.ofNatBits (l64OutT T s) : Binary64) = Model.roundAt fmt v := by
  obtain ⟨hL0, hL1⟩ := lgp_L hx h1 hlo
  have hg1 := Mathri.Log10.lg2_gt
  have hg2 := Mathri.Log10.lg2_lt
  have hF : |l10p1 (val x)| = |Real.logb 2 (1 + val x)| * Real.logb 10 2 := by
    rw [lgp_F, abs_mul, abs_of_pos Mathri.Log10.lg2_pos]
  exact l64OutT_spec (by rw [hF]; nlinarith only [hL1, hg2, abs_nonneg (Real.logb 2 (1 + val x))])
    (Or.inr (by rw [hF]; nlinarith only [hL0, hg1])) hD

/-- The TMD axiom, or the exception, for an accurate path that rounds `v` near `F`. -/
private theorem lgp_tmd {x : Binary64} (hx : Fin64 x) (h1 : -1 < val x) {v : ℝ}
    (hne : ExecFloat.Binary.toNatBits x ≠ Mathri.TMD.log10p1HardX)
    (hv : |v - l10p1 (val x)| ≤ |l10p1 (val x)| / 2 ^ 119) :
    Model.roundAt fmt v = Model.roundAt fmt (l10p1 (val x)) := by
  refine round_eq_of_tmd64 (by unfold Mathri.TMD.log10p1B; positivity)
    (Mathri.TMD.log10p1_tmd.1 x hx h1 hne) (hv.trans ?_)
  unfold Mathri.TMD.log10p1B
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by norm_num)

/-! ## `x > 0` -/

/-- **`S1 - S2` against `L·2^256`** for `x ≥ 2^-26`. -/
theorem lgp_S {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 26 ≤ |val x|)
    (hpos : 0 < val x) :
    |((asLogV D (lpK (ExecFloat.Binary.toNatBits x)) (lpV (ExecFloat.Binary.toNatBits x))).1 : ℝ) -
        (asLogV D (lpK (ExecFloat.Binary.toNatBits x)) (lpV (ExecFloat.Binary.toNatBits x))).2 -
        Real.logb 2 (1 + val x) * 2 ^ 256| ≤ Real.logb 2 (1 + val x) * 2 ^ 256 / 2 ^ 122 := by
  set w := ExecFloat.Binary.toNatBits x with hw
  obtain ⟨hE0, hE1, hxa, -⟩ := lp_word hx hlo
  rw [← hw] at hE0 hE1 hxa
  rw [abs_of_pos hpos] at hxa
  obtain ⟨r1, r2, -, -⟩ := lpV_range w hE0 hE1
  have hlog := lpV_log w hE0 hE1
  rw [← hxa] at hlog
  have hK := asLogV_err hI hD (lpK w) (by omega : 2 ^ 376 ≤ lpV w) r2 (Or.inr r1)
  have hL0 : 0 ≤ Real.logb 2 (1 + val x) := Real.logb_nonneg (by norm_num) (by linarith only [hpos])
  exact lp_S_comb (by positivity) hK
    (hlog.trans (div_le_div_of_nonneg_left hL0 (by norm_num) (by norm_num)))

/-- **`T'` for `x ≥ 2^-26`**, with its sign `+`. -/
theorem lgpTo_err {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 26 ≤ |val x|)
    (hpos : 0 < val x) :
    arcS (ExecFloat.Binary.toNatBits x) = false ∧
      |(lgpTo D (ExecFloat.Binary.toNatBits x) : ℝ) - l10p1 (val x) * 2 ^ 256| ≤
        |l10p1 (val x)| * 2 ^ 256 / 2 ^ 120 + |l10p1 (val x)| * 2 ^ 256 / 2 ^ 180 := by
  set w := ExecFloat.Binary.toNatBits x with hw
  have hc := lgp_S hI hD hx hlo hpos
  rw [← hw] at hc
  set S := asLogV D (lpK w) (lpV w) with hSd
  have h1 : -1 < val x := by linarith only [hpos]
  obtain ⟨hL0, hL1⟩ := lgp_L hx h1 hlo
  have hLp : 0 < Real.logb 2 (1 + val x) := Real.logb_pos (by norm_num) (by linarith only [hpos])
  rw [abs_of_pos hLp] at hL0 hL1
  have hS21 : ¬ S.1 < S.2 := by
    intro h
    have : (S.1 : ℝ) < S.2 := by exact_mod_cast h
    have k : Real.logb 2 (1 + val x) * 2 ^ 256 / 2 ^ 122 < Real.logb 2 (1 + val x) * 2 ^ 256 := by
      have : 0 < Real.logb 2 (1 + val x) * 2 ^ 256 := by positivity
      linarith only [this]
    linarith only [(abs_le.1 hc).1, this, k]
  have e := Mathri.Log10.lgT_err (S1 := S.1) (S2 := S.2) (y := Real.logb 2 (1 + val x))
    (by rw [abs_of_pos hLp]; exact hL1) (Or.inr (by rw [abs_of_pos hLp]; linarith only [hL0]))
    (by rw [abs_of_pos hLp]; exact hc.trans (div_le_div_of_nonneg_left (by positivity)
      (by norm_num) (by norm_num)))
  simp only [hS21, decide_false, Bool.false_eq_true, ↓reduceIte, one_mul] at e
  rw [← lgp_F] at e
  obtain ⟨-, -, -, hsg⟩ := lp_word hx hlo
  rw [← hw] at hsg
  refine ⟨?_, e⟩
  by_contra h
  rw [Bool.not_eq_false] at h
  rw [h, ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hsg
  have := abs_nonneg (val x)
  linarith only [hsg, hpos, this]

/-- **The accurate path for `x ≥ 2^-26` is `RN(log10p1 x)`** (axiom `Mathri.TMD.log10p1_tmd`). -/
theorem lgpAcc_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 26 ≤ |val x|)
    (hpos : 0 < val x) :
    Fin64 (ExecFloat.Binary.ofNatBits (lgpAcc D (ExecFloat.Binary.toNatBits x)) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (lgpAcc D (ExecFloat.Binary.toNatBits x)) : Binary64) =
        Model.roundAt fmt (l10p1 (val x)) := by
  have h1 : -1 < val x := by linarith only [hpos]
  unfold lgpAcc
  by_cases hh : ExecFloat.Binary.toNatBits x = Mathri.TMD.log10p1HardX
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hh)]
    have hx' : x = ExecFloat.Binary.ofNatBits Mathri.TMD.log10p1HardX := by
      rw [← hh, ExecFloat.Binary.ofNatBits_toNatBits]
    obtain ⟨hf, -⟩ := val_ofNatBits_normal false 1030 0x02d4f53729e45 (by norm_num) (by norm_num)
      (by norm_num)
    have e0 : Mathri.TMD.log10p1HardY =
        (if false then 2 ^ 63 else 0) + 1030 * 2 ^ 52 + 0x02d4f53729e45 := by
      unfold Mathri.TMD.log10p1HardY; norm_num
    rw [hx', Mathri.TMD.log10p1_tmd.2]
    exact ⟨by rw [e0]; exact hf, rfl⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false hh)]
  obtain ⟨hs, hT⟩ := lgpTo_err hI hD hx hlo hpos
  unfold lgpAccM
  rw [hs]
  obtain ⟨hf, v, hv, hval⟩ := lgp_out (s := false) hx h1 hlo (by
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul]; exact hT)
  exact ⟨hf, by rw [hval]; exact lgp_tmd hx h1 hh hv⟩

/-! ## `x < 0` -/

/-- `log2 u - log2(1 + a) = -log2(1 - a) ≥ log2(1 + a)`, `u = (1 + a)/(1 - a)`. -/
private theorem lgp_LuLp {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    Real.logb 2 ((1 + a) / (1 - a)) - Real.logb 2 (1 + a) = -Real.logb 2 (1 - a) ∧
      Real.logb 2 (1 + a) ≤ Real.logb 2 ((1 + a) / (1 - a)) - Real.logb 2 (1 + a) := by
  have hp : 0 < 1 + a := by linarith only [h0]
  have hm : 0 < 1 - a := by linarith only [h1]
  have e : Real.logb 2 ((1 + a) / (1 - a)) - Real.logb 2 (1 + a) = -Real.logb 2 (1 - a) := by
    rw [Real.logb_div hp.ne' hm.ne']; ring
  refine ⟨e, ?_⟩
  rw [e, Mathri.Real.logb2_eq, Mathri.Real.logb2_eq, ← neg_div,
    div_le_div_iff_of_pos_right Mathri.Real.log2_pos,
    show -Real.log (1 - a) = Real.log ((1 - a)⁻¹) by rw [Real.log_inv]]
  refine Real.log_le_log hp ?_
  rw [le_inv_comm₀ hp hm]
  rw [inv_eq_one_div, le_div_iff₀ hp]
  nlinarith only [h0]

/-- **`T'` for `-1 < x ≤ -2^-26`**, with its sign `-`. -/
theorem lgpNTo_err {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) {DA : ArcAccData} (hDA : ArcAccInst DA) {x : Binary64}
    (hx : Fin64 x) (hlo : 1 / 2 ^ 26 ≤ |val x|) (hneg : val x < 0) (h1 : -1 < val x) :
    arcS (ExecFloat.Binary.toNatBits x) = true ∧
      |(-1) * (lgpNTo DA D (ExecFloat.Binary.toNatBits x) : ℝ) - l10p1 (val x) * 2 ^ 256| ≤
        |l10p1 (val x)| * 2 ^ 256 / 2 ^ 120 + |l10p1 (val x)| * 2 ^ 256 / 2 ^ 180 := by
  set w := ExecFloat.Binary.toNatBits x with hw
  have hlt1 : |val x| < 1 := by rw [abs_of_neg hneg]; linarith only [h1]
  have hE1 := lp_E_lt1 hx hlo hlt1
  obtain ⟨hE0, -, hxa, hsg⟩ := lp_word hx hlo
  rw [← hw] at hE0 hE1 hxa hsg
  set a := |val x| with had
  have hxa' : val x = -a := by rw [had, abs_of_neg hneg]; ring
  have ha0 : 0 < a := by rw [had]; exact abs_pos.2 hneg.ne
  -- `u`
  obtain ⟨u1, u2, -, hlogu⟩ := atCRV_facts hDA (by omega) hE1
  rw [← hxa] at hlogu
  have hKu := asLogV_err hI hD (atCRK w) (by omega : 2 ^ 376 ≤ atCRV DA w) u2 (Or.inr u1)
  set Su := asLogV D (atCRK w) (atCRV DA w) with hSud
  have hcu := lp_S_comb (by positivity) hKu hlogu
  -- `1 + a`
  obtain ⟨p1, p2, -, -⟩ := lpV_range w hE0 (by omega)
  have hlogp := lpV_log w hE0 (by omega)
  rw [← hxa] at hlogp
  have hKp := asLogV_err hI hD (lpK w) (by omega : 2 ^ 376 ≤ lpV w) p2 (Or.inr p1)
  set Sp := asLogV D (lpK w) (lpV w) with hSpd
  have hLp0 : 0 ≤ Real.logb 2 (1 + a) := Real.logb_nonneg (by norm_num) (by linarith only [ha0])
  have hcp := lp_S_comb (by positivity) hKp
    (hlogp.trans (div_le_div_of_nonneg_left hLp0 (by norm_num) (by norm_num)))
  obtain ⟨hLL, hLp⟩ := lgp_LuLp ha0 hlt1
  have hN := lp_N_comb hcu hcp hLp
  rw [hLL] at hN
  -- `y = -log2(1 + x) > 0`
  obtain ⟨hL0, hL1⟩ := lgp_L hx h1 hlo
  rw [hxa', show 1 + -a = 1 - a by ring] at hL0 hL1
  have hyn : Real.logb 2 (1 - a) < 0 := Real.logb_neg (by norm_num) (by linarith only [hlt1])
    (by linarith only [ha0])
  rw [abs_of_neg hyn] at hL0 hL1
  have hLu0 : 0 ≤ Real.logb 2 ((1 + a) / (1 - a)) := by linarith only [hLp0, hLp]
  have hu21 : Su.2 ≤ Su.1 := by
    have := (abs_le.1 hcu).1
    have k : Real.logb 2 ((1 + a) / (1 - a)) * 2 ^ 256 / 2 ^ 122 ≤
        Real.logb 2 ((1 + a) / (1 - a)) * 2 ^ 256 := div_le_self (by positivity) (by norm_num)
    have : (Su.2 : ℝ) ≤ Su.1 := by linarith only [this, k]
    exact_mod_cast this
  have hp21 : Sp.2 ≤ Sp.1 := by
    have := (abs_le.1 hcp).1
    have k : Real.logb 2 (1 + a) * 2 ^ 256 / 2 ^ 122 ≤ Real.logb 2 (1 + a) * 2 ^ 256 :=
      div_le_self (by positivity) (by norm_num)
    have : (Sp.2 : ℝ) ≤ Sp.1 := by linarith only [this, k]
    exact_mod_cast this
  have hS : ((lpNS DA D w).1 : ℝ) - (lpNS DA D w).2 = ((Su.1 : ℝ) - Su.2) - ((Sp.1 : ℝ) - Sp.2) := by
    simp only [lpNS, ← hSud, ← hSpd]; rw [Nat.cast_sub hu21, Nat.cast_sub hp21]
  rw [← hS] at hN
  have hS21 : ¬ (lpNS DA D w).1 < (lpNS DA D w).2 := by
    intro h
    have : ((lpNS DA D w).1 : ℝ) < (lpNS DA D w).2 := by exact_mod_cast h
    have k : 6 * -Real.logb 2 (1 - a) * 2 ^ 256 / 2 ^ 123 < -Real.logb 2 (1 - a) * 2 ^ 256 := by
      have : 0 < -Real.logb 2 (1 - a) * 2 ^ 256 := by
        have : 0 < -Real.logb 2 (1 - a) := by linarith only [hyn]
        positivity
      linarith only [this]
    linarith only [(abs_le.1 hN).1, this, k]
  have hyp : 0 < -Real.logb 2 (1 - a) := by linarith only [hyn]
  have hya : |-Real.logb 2 (1 - a)| = -Real.logb 2 (1 - a) := abs_of_pos hyp
  have e := Mathri.Log10.lgT_err (S1 := (lpNS DA D w).1) (S2 := (lpNS DA D w).2)
    (y := -Real.logb 2 (1 - a)) (by rw [hya]; exact hL1) (Or.inr (by rw [hya]; linarith only [hL0]))
    (by
      rw [hya]
      refine hN.trans ?_
      have : 0 ≤ -Real.logb 2 (1 - a) * 2 ^ 256 := by positivity
      rw [show 6 * -Real.logb 2 (1 - a) * 2 ^ 256 / 2 ^ 123 = -Real.logb 2 (1 - a) * 2 ^ 256 *
        (6 / 2 ^ 123) by ring, show -Real.logb 2 (1 - a) * 2 ^ 256 / 2 ^ 120 =
        -Real.logb 2 (1 - a) * 2 ^ 256 * (1 / 2 ^ 120) by ring]
      exact mul_le_mul_of_nonneg_left (by norm_num) this)
  simp only [hS21, decide_false, Bool.false_eq_true, ↓reduceIte, one_mul] at e
  have hF : l10p1 (val x) = -(-Real.logb 2 (1 - a) * Real.logb 10 2) := by
    rw [lgp_F, hxa', show 1 + -a = 1 - a by ring]; ring
  refine ⟨?_, ?_⟩
  · by_contra h
    rw [Bool.not_eq_true] at h
    rw [h] at hsg
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hsg
    linarith only [hsg, hneg, ha0]
  · rw [hF, abs_neg, show (-1) * (lgpNTo DA D w : ℝ) - -(-Real.logb 2 (1 - a) * Real.logb 10 2) * 2 ^ 256 =
      -((lgpNTo DA D w : ℝ) - -Real.logb 2 (1 - a) * Real.logb 10 2 * 2 ^ 256) by ring, abs_neg]
    exact e

/-- **The accurate path for `-1 < x ≤ -2^-26` is `RN(log10p1 x)`** (axiom `Mathri.TMD.log10p1_tmd`). -/
theorem lgpNAcc_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) {DA : ArcAccData} (hDA : ArcAccInst DA) {x : Binary64}
    (hx : Fin64 x) (hlo : 1 / 2 ^ 26 ≤ |val x|) (hneg : val x < 0) (h1 : -1 < val x) :
    Fin64 (ExecFloat.Binary.ofNatBits (lgpNAcc DA D (ExecFloat.Binary.toNatBits x)) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (lgpNAcc DA D (ExecFloat.Binary.toNatBits x)) : Binary64) =
        Model.roundAt fmt (l10p1 (val x)) := by
  obtain ⟨hs, hT⟩ := lgpNTo_err hI hD hDA hx hlo hneg h1
  have hh : ExecFloat.Binary.toNatBits x ≠ Mathri.TMD.log10p1HardX := by
    intro h
    have := toNatBits_lt64 x
    obtain ⟨s0, s1, -, -⟩ := val_word_sign x hx
    have : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by rw [h]; unfold Mathri.TMD.log10p1HardX; norm_num
    linarith only [s0 this, hneg]
  unfold lgpNAcc
  rw [hs]
  obtain ⟨hf, v, hv, hval⟩ := lgp_out (s := true) hx h1 hlo (by
    simp only [↓reduceIte]; exact hT)
  exact ⟨hf, by rw [hval]; exact lgp_tmd hx h1 hh hv⟩

/-! ## What the word programs need -/

/-- What the word program for `x ≥ 2^-26` needs of the word `w`. -/
def LgpPre (D : L64AccData) (w : ℕ) : Prop :=
  997 ≤ arcE w ∧ arcE w ≤ 2046 ∧ 2 ^ 376 ≤ lpV w ∧ lpV w < 2 ^ 381 ∧
    asWf (asP D (lpV w)) ≤ 2 ^ 184 ∧ 2 ^ 194 ≤ lgpTo D w

/-- `T' ≥ 2^194` from `±T'` near `F·2^256`, `|F| ≥ 2^-29`. -/
private theorem lgp_T194 {T : ℕ} {F σ : ℝ} (hσ : |σ| = 1) (hF : 1 / 2 ^ 29 ≤ |F|)
    (hT : |σ * (T : ℝ) - F * 2 ^ 256| ≤ |F| * 2 ^ 256 / 2 ^ 120 + |F| * 2 ^ 256 / 2 ^ 180) :
    2 ^ 194 ≤ T := by
  have k1 : |σ * (T : ℝ)| = T := by
    rw [abs_mul, hσ, one_mul]; exact abs_of_nonneg (Nat.cast_nonneg T)
  have k2 : |F * 2 ^ 256| = |F| * 2 ^ 256 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 256)]
  have k3 := abs_sub_abs_le_abs_sub (F * 2 ^ 256) (σ * (T : ℝ))
  have k4 : |F * 2 ^ 256 - σ * (T : ℝ)| = |σ * (T : ℝ) - F * 2 ^ 256| := abs_sub_comm _ _
  have h2 : (2 : ℝ) ^ 194 ≤ T := by
    have : (2 : ℝ) ^ 194 ≤ |F| * (2 ^ 256 - 2 ^ 136 - 2 ^ 76) := by
      have := mul_le_mul_of_nonneg_right hF (by norm_num : (0 : ℝ) ≤ 2 ^ 256 - 2 ^ 136 - 2 ^ 76)
      refine le_trans ?_ this; norm_num
    have e : |F| * (2 ^ 256 - 2 ^ 136 - 2 ^ 76) =
        |F| * 2 ^ 256 - (|F| * 2 ^ 256 / 2 ^ 120 + |F| * 2 ^ 256 / 2 ^ 180) := by ring
    rw [e] at this
    rw [k1, k2, k4] at k3
    have k5 : |F| * 2 ^ 256 - (|F| * 2 ^ 256 / 2 ^ 120 + |F| * 2 ^ 256 / 2 ^ 180) ≤ (T : ℝ) := by
      have k6 := k3.trans hT
      rw [sub_le_iff_le_add] at k6
      rw [sub_le_iff_le_add]; rwa [add_comm] at k6
    exact this.trans k5
  exact_mod_cast h2

/-- `|log10(1 + x)| ≥ 2^-29` for `|x| ≥ 2^-26`. -/
theorem lgp_F29 {x : Binary64} (hx : Fin64 x) (h1 : -1 < val x) (hlo : 1 / 2 ^ 26 ≤ |val x|) :
    1 / 2 ^ 29 ≤ |l10p1 (val x)| := by
  obtain ⟨hL0, -⟩ := lgp_L hx h1 hlo
  rw [lgp_F, abs_mul, abs_of_pos Mathri.Log10.lg2_pos]
  nlinarith only [hL0, Mathri.Log10.lg2_gt]

/-- **Every finite `x ≥ 2^-26` meets `LgpPre`.** -/
theorem lgpPre_of {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 26 ≤ |val x|)
    (hpos : 0 < val x) : LgpPre D (ExecFloat.Binary.toNatBits x) := by
  obtain ⟨h1, h2, h3, h4, h5, -, -⟩ := lpPre_of hI hD hx hlo hpos
  obtain ⟨-, hT⟩ := lgpTo_err hI hD hx hlo hpos
  exact ⟨h1, h2, h3, h4, h5, lgp_T194 (σ := 1) (by norm_num)
    (lgp_F29 hx (by linarith only [hpos]) hlo) (by rw [one_mul]; exact hT)⟩

/-- What the word program for `-1 < x ≤ -2^-26` needs of the word `w`. -/
def LgpNPre (DA : ArcAccData) (D : L64AccData) (w : ℕ) : Prop :=
  997 ≤ arcE w ∧ arcE w ≤ 1022 ∧ 2 ^ 376 ≤ atCRV DA w ∧ atCRV DA w < 2 ^ 381 ∧
    asWf (asP D (atCRV DA w)) ≤ 2 ^ 184 ∧ 2 ^ 376 ≤ lpV w ∧ lpV w < 2 ^ 381 ∧
    asWf (asP D (lpV w)) ≤ 2 ^ 184 ∧
    (asLogV D (atCRK w) (atCRV DA w)).2 ≤ (asLogV D (atCRK w) (atCRV DA w)).1 ∧
    (asLogV D (lpK w) (lpV w)).2 ≤ (asLogV D (lpK w) (lpV w)).1 ∧ 2 ^ 194 ≤ lgpNTo DA D w

/-- **Every finite `-1 < x ≤ -2^-26` meets `LgpNPre`.** -/
theorem lgpNPre_of {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) {DA : ArcAccData} (hDA : ArcAccInst DA) {x : Binary64}
    (hx : Fin64 x) (hlo : 1 / 2 ^ 26 ≤ |val x|) (hneg : val x < 0) (h1 : -1 < val x) :
    LgpNPre DA D (ExecFloat.Binary.toNatBits x) := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, -, -⟩ := lpNPre_of hI hD hDA hx hlo hneg h1
  obtain ⟨-, hT⟩ := lgpNTo_err hI hD hDA hx hlo hneg h1
  exact ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, lgp_T194 (σ := -1) (by norm_num)
    (lgp_F29 hx h1 hlo) hT⟩

end Mathri.Log10p1
