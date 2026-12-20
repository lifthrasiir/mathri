/-
The logarithm of `lgammaf` (`logM`, docs/lgamma.md): `log v` for every binary64
`2^-190 ≤ v ≤ 2^191`, every operation rounding in the caller's mode `m`, on the CellPoly logarithm of
`asinhf` (`Mathri.Asinh.cpLogM`, `L(u) ≈ log(1 + u)` for `u ≥ 2^-13`):

    w  = v < 1 ? 1/v : v                  log w ≈ |log v|
    w2 = w > 2^128 ? w·2^-64 : w          below cpLogM's 2^130
    w3 = w2 < 2 ? w2 + w2 : w2            w3 - 1 ≥ 1 - 2^-50, away from cpLogM's 2^-13
    r  = L(w3 - 1)
    r2 = r + 64·ln2 (big), r - ln2 (small), r
    result  v < 1 ? -r2 : r2

`logM_err`: within `(9·|log v| + 16)·2^-52` of `log v`.
-/
module

public import Mathri.Asinh.F32.CR.CellPoly.Tab
public import Mathri.Asinh.F32.CR.CellPoly.Poly
import Mathri.Asinh.F32.CR.CellPoly.Ker
import Mathri.F64.ModeDiv
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 Mathri.Asinh FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- `1`. -/
def wLOne : Nat := 0x3ff0000000000000
/-- `2`. -/
def wLTwo : Nat := 0x4000000000000000
/-- `2^128`. -/
def wP128 : Nat := 0x47f0000000000000
/-- `2^-64`. -/
def wM64 : Nat := 0x3bf0000000000000
/-- `log 2`, rounded to nearest. -/
def wLn2 : Nat := 0x3fe62e42fefa39ef
/-- `64·log 2`, rounded to nearest. -/
def w64Ln2 : Nat := 0x40462e42fefa39ef

/-- The logarithm of `w ≥ 1 - 2^-51` (`w2`, `w3`, `r` and `r2` above). -/
noncomputable def logTailM (m : Mode) (W : CPWords) (w : Binary64) : Binary64 :=
  let w2 := if decide (f64w wP128 < w) then mul64M m w (f64w wM64) else w
  let w3 := if decide (w2 < f64w wLTwo) then add64M m w2 w2 else w2
  let r := cpLogM m W (sub64M m w3 (f64w wLOne))
  if decide (f64w wP128 < w) then add64M m r (f64w w64Ln2)
  else if decide (w2 < f64w wLTwo) then sub64M m r (f64w wLn2) else r

/-- **The logarithm**, every operation rounding in the mode `m`. -/
noncomputable def logM (m : Mode) (W : CPWords) (v : Binary64) : Binary64 :=
  if decide (v < f64w wLOne) then -logTailM m W (div64M m (f64w wLOne) v) else logTailM m W v

/-! ## Constants -/

private theorem one_spec : Fin64 (f64w wLOne) ∧ val (f64w wLOne) = 1 := by
  simpa using of_decodes (w := wLOne) (q := 1) (by decide +kernel)
private theorem two_spec : Fin64 (f64w wLTwo) ∧ val (f64w wLTwo) = 2 := by
  simpa using of_decodes (w := wLTwo) (q := 2) (by decide +kernel)
private theorem p128_spec : Fin64 (f64w wP128) ∧ val (f64w wP128) = 2 ^ 128 := by
  obtain ⟨f, e⟩ := of_decodes (w := wP128) (q := 2 ^ 128) (by decide +kernel)
  exact ⟨f, by rw [e]; norm_num⟩
private theorem m64_spec : Fin64 (f64w wM64) ∧ val (f64w wM64) = 1 / 2 ^ 64 := by
  obtain ⟨f, e⟩ := of_decodes (w := wM64) (q := 1 / 2 ^ 64) (by decide +kernel)
  exact ⟨f, by rw [e]; norm_num⟩
private theorem ln2w_spec : Fin64 (f64w wLn2) ∧
    val (f64w wLn2) = (6243314768165359 / 9007199254740992 : ℚ) := of_decodes (by decide +kernel)
private theorem ln64w_spec : Fin64 (f64w w64Ln2) ∧
    val (f64w w64Ln2) = (6243314768165359 / 140737488355328 : ℚ) := of_decodes (by decide +kernel)

/-- The word of `log 2` is within `2^-55` of it. -/
private theorem ln2w_err : |val (f64w wLn2) - Real.log 2| ≤ 1 / 2 ^ 55 := by
  obtain ⟨h1, h2⟩ := Mathri.Real.ln2_mem
  rw [ln2w_spec.2]
  unfold Mathri.Real.ln2Lo at h1
  unfold Mathri.Real.ln2Hi at h2
  push_cast at h1 h2 ⊢
  rw [abs_le]
  constructor <;> linarith only [h1, h2]

/-- The word of `64·log 2` is within `2^-49` of it. -/
private theorem ln64w_err : |val (f64w w64Ln2) - 64 * Real.log 2| ≤ 1 / 2 ^ 49 := by
  obtain ⟨h1, h2⟩ := Mathri.Real.ln2_mem
  rw [ln64w_spec.2]
  unfold Mathri.Real.ln2Lo at h1
  unfold Mathri.Real.ln2Hi at h2
  push_cast at h1 h2 ⊢
  rw [abs_le]
  constructor <;> linarith only [h1, h2]

/-! ## Real facts -/

/-- `e₁ = 2^-52 + 2^-100`, the logarithm of a relative error `2^-52`. -/
noncomputable def e1 : ℝ := 1 / 2 ^ 52 + 1 / 2 ^ 100

theorem e1_le : e1 ≤ 101 / 100 / 2 ^ 52 := by unfold e1; norm_num
theorem e1_nonneg : 0 ≤ e1 := by unfold e1; norm_num

/-- A relative error `2^-52` moves the logarithm by at most `e₁`. -/
theorem log_near {a a' : ℝ} (ha : 0 < a) (h : |a' - a| ≤ (1 / 2 ^ 52 + 1 / 2 ^ 900) * a) :
    0 < a' ∧ |Real.log a' - Real.log a| ≤ e1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have ha' : 0 < a' := by nlinarith
  refine ⟨ha', ?_⟩
  rw [← Real.log_div ha'.ne' ha.ne']
  have hq : 0 < a' / a := div_pos ha' ha
  have hq1 : a' / a ≤ 1 + (1 / 2 ^ 52 + 1 / 2 ^ 900) := by
    rw [div_le_iff₀ ha]; linarith only [h2]
  have hq0 : 1 - (1 / 2 ^ 52 + 1 / 2 ^ 900) ≤ a' / a := by
    rw [le_div_iff₀ ha]; linarith only [h1]
  have u1 := Real.log_le_sub_one_of_pos hq
  have u2 := Real.one_sub_inv_le_log_of_pos hq
  have hinv : (a' / a)⁻¹ ≤ 1 + 1 / 2 ^ 52 + 1 / 2 ^ 100 := by
    refine (inv_anti₀ (by norm_num) hq0).trans ?_
    norm_num
  have h9 : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 100 := by norm_num
  unfold e1
  rw [abs_le]
  constructor <;> linarith only [u1, u2, hinv, hq1, h9]

/-- A rounding in the normal range is within `2^-52` relative. -/
private theorem rel52 {r z : ℝ} (h : |r - z| ≤ 2 * u * |z| + 2 * η) (hz : 1 / 2 ^ 60 ≤ |z|) :
    |r - z| ≤ (1 / 2 ^ 52 + 1 / 2 ^ 900) * |z| := by
  have e1' : (2 : ℝ) * u = 1 / 2 ^ 52 := by norm_num [u]
  have e2 : (2 : ℝ) * η ≤ 1 / 2 ^ 900 * (1 / 2 ^ 60) := by norm_num [η]
  have := mul_le_mul_of_nonneg_left hz (show (0 : ℝ) ≤ 1 / 2 ^ 900 by norm_num)
  rw [e1'] at h
  nlinarith

/-! ## The stages -/

/-- **`w`**: `log w` within `e₁` of `|log v|`, `1 - 2^-51 ≤ w ≤ 2^191`. -/
private theorem stage_w (m : Mode) {v : Binary64} (fv : Fin64 v) (h0 : 1 / 2 ^ 190 ≤ val v)
    (h1 : val v ≤ 2 ^ 191) :
    let w := if decide (v < f64w wLOne) then div64M m (f64w wLOne) v else v
    Fin64 w ∧ 1 - 1 / 2 ^ 51 ≤ val w ∧ val w ≤ 2 ^ 191 ∧
      |Real.log (val w) - abs (Real.log (val v))| ≤ e1 ∧
      (decide (v < f64w wLOne) = true ↔ val v < 1) := by
  intro w
  have hv0 : 0 < val v := lt_of_lt_of_le (by norm_num) h0
  have hlt : decide (v < f64w wLOne) = true ↔ val v < 1 := by
    rw [decide_eq_true_iff, F64.lt_iff fv one_spec.1, one_spec.2]
  refine ?_
  by_cases hv : val v < 1
  · have hw : w = div64M m (f64w wLOne) v := ite_eq_left_iff.2 (fun h => absurd (hlt.2 hv) h)
    have hq : 1 < 1 / val v := by rw [lt_div_iff₀ hv0]; linarith
    have hq2 : 1 / val v ≤ 2 ^ 190 := by
      rw [div_le_iff₀ hv0]
      have := mul_le_mul_of_nonneg_left h0 (show (0 : ℝ) ≤ 2 ^ 190 by positivity)
      linarith only [this]
    obtain ⟨f, e⟩ := divM_relErr m one_spec.1 fv hv0.ne'
      (by rw [one_spec.2, abs_of_pos (by linarith)]; exact le_trans (by norm_num) hq.le)
      (by rw [one_spec.2, abs_of_pos (by linarith)]; exact le_trans hq2 (by norm_num))
    have hq0 : (0 : ℝ) < 1 / val v := by positivity
    rw [one_spec.2, abs_of_pos hq0, show (2 : ℝ) * u = 1 / 2 ^ 52 by norm_num [u]] at e
    have hw' : w = ExecFloat.Binary.div (f64w wLOne) v m := hw
    rw [← hw'] at f e
    have e' : |val w - 1 / val v| ≤ (1 / 2 ^ 52 + 1 / 2 ^ 900) * (1 / val v) :=
      e.trans (mul_le_mul_of_nonneg_right (by norm_num) hq0.le)
    obtain ⟨hpos, hl⟩ := log_near (by linarith) e'
    obtain ⟨e1', e2'⟩ := abs_le.1 e
    refine ⟨f, by nlinarith, by nlinarith, ?_, hlt⟩
    have hl0 : Real.log (val v) < 0 := Real.log_neg hv0 hv
    rw [abs_of_neg hl0, one_div, Real.log_inv] at *
    exact hl
  · have hw : w = v := ite_eq_right_iff.2 (fun h => absurd (hlt.1 h) hv)
    rw [hw]
    have hl0 : 0 ≤ Real.log (val v) := Real.log_nonneg (not_lt.1 hv)
    refine ⟨fv, by linarith, by linarith, ?_, hlt⟩
    rw [abs_of_nonneg hl0, sub_self, abs_zero]
    unfold e1; positivity

/-- **`w2`**: scaled by `2^-64` above `2^128`. -/
private theorem stage_w2 (m : Mode) {w : Binary64} (fw : Fin64 w) (h0 : 1 - 1 / 2 ^ 51 ≤ val w)
    (h1 : val w ≤ 2 ^ 191) :
    let w2 := if decide (f64w wP128 < w) then mul64M m w (f64w wM64) else w
    Fin64 w2 ∧ (decide (f64w wP128 < w) = true ↔ 2 ^ 128 < val w) ∧
      (2 ^ 128 < val w → 2 ^ 63 ≤ val w2 ∧ val w2 ≤ 2 ^ 128 ∧
        |Real.log (val w2) - (Real.log (val w) - 64 * Real.log 2)| ≤ e1) ∧
      (val w ≤ 2 ^ 128 → w2 = w) := by
  intro w2
  have hlt : decide (f64w wP128 < w) = true ↔ 2 ^ 128 < val w := by
    rw [decide_eq_true_iff, F64.lt_iff p128_spec.1 fw, p128_spec.2]
  refine ⟨?_, hlt, fun hb => ?_, fun hb => ite_eq_right_iff.2 (fun h => absurd (hlt.1 h) (not_lt.2 hb))⟩
  · by_cases hb : 2 ^ 128 < val w
    · have e : w2 = mul64M m w (f64w wM64) := ite_eq_left_iff.2 (fun h => absurd (hlt.2 hb) h)
      rw [e]
      exact (mulM_err m fw m64_spec.1 (by
        rw [m64_spec.2, abs_of_pos (by positivity)]
        have := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 1 / 2 ^ 64 by norm_num)
        exact this.trans (by norm_num))).1
    · have e : w2 = w := ite_eq_right_iff.2 (fun h => absurd (hlt.1 h) hb)
      rw [e]; exact fw
  · have e : w2 = mul64M m w (f64w wM64) := ite_eq_left_iff.2 (fun h => absurd (hlt.2 hb) h)
    have hz : 2 ^ 64 < val w * val (f64w wM64) := by
      rw [m64_spec.2]
      have := mul_lt_mul_of_pos_right hb (show (0 : ℝ) < 1 / 2 ^ 64 by norm_num)
      exact lt_of_eq_of_lt (by norm_num) this
    have hz2 : val w * val (f64w wM64) ≤ 2 ^ 127 := by
      rw [m64_spec.2]
      have := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 1 / 2 ^ 64 by norm_num)
      exact this.trans (by norm_num)
    obtain ⟨-, er⟩ := mulM_err m fw m64_spec.1 (by rw [abs_of_pos (by linarith)]; linarith)
    have hzp : (0 : ℝ) < val w * val (f64w wM64) := by linarith
    have er' := rel52 er (by rw [abs_of_pos hzp]; linarith)
    rw [abs_of_pos hzp] at er'
    have e' : w2 = ExecFloat.Binary.mul w (f64w wM64) m := e
    rw [← e'] at er'
    obtain ⟨a1, a2⟩ := abs_le.1 er'
    have h900 : (1 / 2 ^ 52 + 1 / 2 ^ 900 : ℝ) ≤ 1 / 2 ^ 51 := by norm_num
    have m1 := mul_le_mul_of_nonneg_right h900 (show 0 ≤ val w * val (f64w wM64) by linarith)
    refine ⟨by linarith, by linarith, ?_⟩
    obtain ⟨-, hl⟩ := log_near (by linarith) er'
    rw [Real.log_mul (by linarith) (by rw [m64_spec.2]; norm_num), m64_spec.2] at hl
    rw [show (1 : ℝ) / 2 ^ 64 = 2⁻¹ ^ 64 by norm_num, Real.log_pow, Real.log_inv] at hl
    convert hl using 3
    push_cast; ring

/-- **`w3`**: doubled below `2`. -/
private theorem stage_w3 (m : Mode) {w2 : Binary64} (fw : Fin64 w2) (h0 : 1 - 1 / 2 ^ 51 ≤ val w2)
    (h1 : val w2 ≤ 2 ^ 128) :
    let w3 := if decide (w2 < f64w wLTwo) then add64M m w2 w2 else w2
    Fin64 w3 ∧ (decide (w2 < f64w wLTwo) = true ↔ val w2 < 2) ∧
      (val w2 < 2 → 2 - 1 / 2 ^ 49 ≤ val w3 ∧ val w3 ≤ 5 ∧
        |Real.log (val w3) - (Real.log (val w2) + Real.log 2)| ≤ e1) ∧
      (2 ≤ val w2 → w3 = w2) := by
  intro w3
  have hlt : decide (w2 < f64w wLTwo) = true ↔ val w2 < 2 := by
    rw [decide_eq_true_iff, F64.lt_iff fw two_spec.1, two_spec.2]
  have hsm : val w2 < 2 → Fin64 w3 ∧ 2 - 1 / 2 ^ 49 ≤ val w3 ∧ val w3 ≤ 5 ∧
      |Real.log (val w3) - (Real.log (val w2) + Real.log 2)| ≤ e1 := fun hb => by
    have e : w3 = ExecFloat.Binary.add w2 w2 m := ite_eq_left_iff.2 (fun h => absurd (hlt.2 hb) h)
    have hzp : (0 : ℝ) < val w2 + val w2 := by linarith
    obtain ⟨f, er⟩ := addM_err m fw fw (by rw [abs_of_pos hzp]; linarith)
    have er' := rel52 er (by rw [abs_of_pos hzp]; linarith)
    rw [abs_of_pos hzp, ← e] at er'
    rw [← e] at f
    obtain ⟨a1, a2⟩ := abs_le.1 er'
    have h900 : (1 / 2 ^ 52 + 1 / 2 ^ 900 : ℝ) ≤ 1 / 2 ^ 51 := by norm_num
    have m1 := mul_le_mul_of_nonneg_right h900 hzp.le
    refine ⟨f, by linarith, by linarith, ?_⟩
    obtain ⟨-, hl⟩ := log_near hzp er'
    rw [show val w2 + val w2 = 2 * val w2 by ring, Real.log_mul (by norm_num) (by linarith)] at hl
    convert hl using 3
    ring
  by_cases hb : val w2 < 2
  · exact ⟨(hsm hb).1, hlt, fun _ => (hsm hb).2, fun h => absurd h (not_le.2 hb)⟩
  · have e : w3 = w2 := ite_eq_right_iff.2 (fun h => absurd (hlt.1 h) hb)
    exact ⟨e ▸ fw, hlt, fun h => absurd h hb, fun _ => e⟩

/-- **`r = L(w3 - 1)`**: within `e₁ + 6.5·2^-52·(log w3 + e₁)` of `log w3`. -/
private theorem stage_r (m : Mode) {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ}
    (hF : CPWordsFacts W c2 c3 c4 c5 c6 c7) (hP : CPPolyOK c2 c3 c4 c5 c6 c7)
    {w3 : Binary64} (fw : Fin64 w3) (h0 : 2 - 1 / 2 ^ 49 ≤ val w3) (h1 : val w3 ≤ 2 ^ 128) :
    Fin64 (cpLogM m W (sub64M m w3 (f64w wLOne))) ∧
      |val (cpLogM m W (sub64M m w3 (f64w wLOne))) - Real.log (val w3)| ≤
        e1 + 13 / 2 / 2 ^ 52 * (Real.log (val w3) + e1) := by
  have hzp : (0 : ℝ) < val w3 - val (f64w wLOne) := by rw [one_spec.2]; linarith
  obtain ⟨fu, er⟩ := subM_err m fw one_spec.1 (by rw [abs_of_pos hzp, one_spec.2]; linarith)
  have er' := rel52 er (by rw [abs_of_pos hzp, one_spec.2]; linarith)
  rw [abs_of_pos hzp, one_spec.2] at er'
  set uu := ExecFloat.Binary.sub w3 (f64w wLOne) m with huu
  obtain ⟨a1, a2⟩ := abs_le.1 er'
  have h900 : (1 / 2 ^ 52 + 1 / 2 ^ 900 : ℝ) ≤ 1 / 2 ^ 51 := by norm_num
  have m1 := mul_le_mul_of_nonneg_right h900 (show (0 : ℝ) ≤ val w3 - 1 by linarith)
  have hu0 : 1 / 2 ^ 13 ≤ val uu := by linarith
  have hu1 : val uu ≤ 2 ^ 130 := by linarith
  obtain ⟨fr, hr⟩ := cpLog_spec m hF hP fu hu0 hu1
  -- `1 + u` is within `2^-52·w3` of `w3`
  have hw0 : (0 : ℝ) < val w3 := by linarith
  have e1u : |(1 + val uu) - val w3| ≤ (1 / 2 ^ 52 + 1 / 2 ^ 900) * val w3 := by
    have : (1 / 2 ^ 52 + 1 / 2 ^ 900) * (val w3 - 1) ≤ (1 / 2 ^ 52 + 1 / 2 ^ 900) * val w3 :=
      mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
    rw [abs_le]; constructor <;> linarith
  obtain ⟨-, hl⟩ := log_near hw0 e1u
  obtain ⟨l1, l2⟩ := abs_le.1 hl
  have hL0 : 0 ≤ Real.log (1 + val uu) := Real.log_nonneg (by linarith)
  show Fin64 (cpLogM m W uu) ∧ |val (cpLogM m W uu) - Real.log (val w3)| ≤ _
  refine ⟨fr, ?_⟩
  obtain ⟨r1, r2⟩ := abs_le.1 hr
  have m2 : 13 / 2 / 2 ^ 52 * Real.log (1 + val uu) ≤ 13 / 2 / 2 ^ 52 * (Real.log (val w3) + e1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
  have m3 : 0 ≤ 13 / 2 / 2 ^ 52 * Real.log (1 + val uu) := by positivity
  rw [abs_le]
  constructor
  · have s1 := add_le_add r1 l1
    have s2 : -(e1 + 13 / 2 / 2 ^ 52 * (Real.log (val w3) + e1)) ≤
        -(13 / 2 / 2 ^ 52 * Real.log (1 + val uu)) + -e1 := by linarith only [m2]
    have s3 : -(13 / 2 / 2 ^ 52 * Real.log (1 + val uu)) + -e1 ≤
        val (cpLogM m W uu) - Real.log (val w3) := by linarith only [s1]
    exact s2.trans s3
  · linarith only [r2, l1, l2, m2, m3]

/-! ## The logarithm -/


/-- The big case on reals: `r2 = rnd(r + C)`, `log w ≥ 88`. -/
private theorem big_real {L Lw2 r C r2 l2 : ℝ} (hL : 88 ≤ L) (hLu : L ≤ 134) (hl2 : 69 / 100 < l2)
    (hl2' : l2 < 7 / 10)
    (hr : |r - Lw2| ≤ e1 + 13 / 2 / 2 ^ 52 * (Lw2 + e1)) (hw2 : |Lw2 - (L - 64 * l2)| ≤ e1)
    (hC : |C - 64 * l2| ≤ 1 / 2 ^ 49) (h2 : |r2 - (r + C)| ≤ 1 / 2 ^ 52 * |r + C| + 1 / 2 ^ 1000) :
    |r2 - L| ≤ (17 / 2 * |L| + 14) / 2 ^ 52 := by
  have he := e1_le
  have he0 := e1_nonneg
  obtain ⟨r1, r2'⟩ := abs_le.1 hr
  obtain ⟨w1, w2⟩ := abs_le.1 hw2
  obtain ⟨c1, c2⟩ := abs_le.1 hC
  have hLw2 : Lw2 ≤ L := by linarith only [w2, hl2, he]
  have hLw20 : 0 ≤ Lw2 + e1 := by linarith only [w1, hL, hl2', he0, he]
  have m2 : 13 / 2 / 2 ^ 52 * (Lw2 + e1) ≤ 13 / 2 / 2 ^ 52 * (L + e1) :=
    mul_le_mul_of_nonneg_left (by linarith only [hLw2]) (by norm_num)
  have m3 : 0 ≤ 13 / 2 / 2 ^ 52 * (Lw2 + e1) := mul_nonneg (by norm_num) hLw20
  -- `r + C` within `E` of `L`
  have hs1 : r + C - L ≤ 2 * e1 + 13 / 2 / 2 ^ 52 * (L + e1) + 1 / 2 ^ 49 := by
    linarith only [r2', w2, c2, m2]
  have hs2 : -(2 * e1 + 13 / 2 / 2 ^ 52 * (L + e1) + 1 / 2 ^ 49) ≤ r + C - L := by
    linarith only [r1, w1, c1, m2, m3]
  have hsmall : 13 / 2 / 2 ^ 52 * (L + e1) ≤ L / 2 ^ 40 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith
  have hrC : |r + C| ≤ L + 1 := by
    rw [abs_le]; constructor <;> linarith only [hs1, hs2, hsmall, he, hL, hLu]
  have hm : 1 / 2 ^ 52 * |r + C| ≤ 1 / 2 ^ 52 * (L + 1) :=
    mul_le_mul_of_nonneg_left hrC (by norm_num)
  obtain ⟨t1, t2⟩ := abs_le.1 h2
  rw [abs_of_nonneg (by linarith : 0 ≤ L)]
  have hE : 2 * e1 + 13 / 2 / 2 ^ 52 * (L + e1) + 1 / 2 ^ 49 + 1 / 2 ^ 52 * (L + 1) + 1 / 2 ^ 1000 ≤
      (17 / 2 * L + 14) / 2 ^ 52 := by
    have h13 : 13 / 2 / 2 ^ 52 * e1 ≤ 1 / 2 ^ 52 := by
      have := mul_le_mul_of_nonneg_left he (show (0 : ℝ) ≤ 13 / 2 / 2 ^ 52 by norm_num)
      exact this.trans (by norm_num)
    have : 13 / 2 / 2 ^ 52 * (L + e1) = 13 / 2 / 2 ^ 52 * L + 13 / 2 / 2 ^ 52 * e1 := by ring
    rw [this]
    have h3 : (17 / 2 * L + 14) / 2 ^ 52 = 13 / 2 / 2 ^ 52 * L + 1 / 2 ^ 52 * L + 1 / 2 ^ 52 * L +
        14 / 2 ^ 52 := by ring
    rw [h3]
    have hL1 : 1 / 2 ^ 52 * 88 ≤ 1 / 2 ^ 52 * L := mul_le_mul_of_nonneg_left hL (by norm_num)
    linarith only [h13, he, hL1]
  rw [abs_le]; constructor <;> linarith only [hs1, hs2, t1, t2, hm, hE]

/-- The small case on reals: `w < 2`, `r2 = rnd(r - c)`. -/
private theorem sm_real {L Lw3 r c r2 l2 : ℝ} (hL0 : -(1 / 2 ^ 50) ≤ L) (hL1 : L < l2)
    (hl2 : 69 / 100 < l2) (hl2' : l2 < 7 / 10)
    (hr : |r - Lw3| ≤ e1 + 13 / 2 / 2 ^ 52 * (Lw3 + e1)) (hw3 : |Lw3 - (L + l2)| ≤ e1)
    (hc : |c - l2| ≤ 1 / 2 ^ 55) (h2 : |r2 - (r - c)| ≤ 1 / 2 ^ 52 * |r - c| + 1 / 2 ^ 1000) :
    |r2 - L| ≤ (17 / 2 * |L| + 14) / 2 ^ 52 := by
  have he := e1_le
  have he0 := e1_nonneg
  obtain ⟨r1, r2'⟩ := abs_le.1 hr
  obtain ⟨w1, w2⟩ := abs_le.1 hw3
  obtain ⟨c1, c2⟩ := abs_le.1 hc
  have hLw3 : Lw3 + e1 ≤ 3 / 2 := by linarith only [w2, hL1, hl2', he]
  have hLw30 : 0 ≤ Lw3 + e1 := by linarith only [w1, hL0, hl2, he0]
  have m2 : 13 / 2 / 2 ^ 52 * (Lw3 + e1) ≤ 13 / 2 / 2 ^ 52 * (3 / 2) :=
    mul_le_mul_of_nonneg_left hLw3 (by norm_num)
  have m3 : 0 ≤ 13 / 2 / 2 ^ 52 * (Lw3 + e1) := mul_nonneg (by norm_num) hLw30
  have hs1 : r - c - L ≤ 2 * e1 + 13 / 2 / 2 ^ 52 * (3 / 2) + 1 / 2 ^ 55 := by
    linarith only [r2', w2, c1, m2]
  have hs2 : -(2 * e1 + 13 / 2 / 2 ^ 52 * (3 / 2) + 1 / 2 ^ 55) ≤ r - c - L := by
    linarith only [r1, w1, c2, m2, m3]
  have hrc : |r - c| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith only [hs1, hs2, he, hL0, hL1, hl2']
  have hm : 1 / 2 ^ 52 * |r - c| ≤ 1 / 2 ^ 52 := by
    have := mul_le_mul_of_nonneg_left hrc (show (0 : ℝ) ≤ 1 / 2 ^ 52 by norm_num)
    linarith only [this]
  obtain ⟨t1, t2⟩ := abs_le.1 h2
  have hE : 2 * e1 + 13 / 2 / 2 ^ 52 * (3 / 2) + 1 / 2 ^ 55 + 1 / 2 ^ 52 + 1 / 2 ^ 1000 ≤
      (17 / 2 * |L| + 14) / 2 ^ 52 := by
    have : (14 : ℝ) / 2 ^ 52 ≤ (17 / 2 * |L| + 14) / 2 ^ 52 :=
      div_le_div_of_nonneg_right (by linarith only [abs_nonneg L]) (by norm_num)
    linarith only [this, he]
  rw [abs_le]; constructor <;> linarith only [hs1, hs2, t1, t2, hm, hE]

/-- The plain case on reals: `2 ≤ w ≤ 2^128`, `r2 = r`. -/
private theorem plain_real {L r : ℝ} (hL0 : 0 ≤ L) (hr : |r - L| ≤ e1 + 13 / 2 / 2 ^ 52 * (L + e1)) :
    |r - L| ≤ (17 / 2 * |L| + 14) / 2 ^ 52 := by
  have he := e1_le
  have he0 := e1_nonneg
  rw [abs_of_nonneg hL0]
  have h13 : 13 / 2 / 2 ^ 52 * e1 ≤ 1 / 2 ^ 52 := by
    have := mul_le_mul_of_nonneg_left he (show (0 : ℝ) ≤ 13 / 2 / 2 ^ 52 by norm_num)
    exact this.trans (by norm_num)
  have : e1 + 13 / 2 / 2 ^ 52 * (L + e1) ≤ (17 / 2 * L + 14) / 2 ^ 52 := by
    have e : 13 / 2 / 2 ^ 52 * (L + e1) = 13 / 2 / 2 ^ 52 * L + 13 / 2 / 2 ^ 52 * e1 := by ring
    have e' : (17 / 2 * L + 14) / 2 ^ 52 = 13 / 2 / 2 ^ 52 * L + 2 / 2 ^ 52 * L + 14 / 2 ^ 52 := by
      ring
    rw [e, e']
    have : 0 ≤ 2 / 2 ^ 52 * L := by positivity
    linarith only [this, h13, he]
  exact hr.trans this

/-- **The tail**: within `(8.5·|log w| + 14)·2^-52` of `log w`. -/
theorem logTail_err (m : Mode) {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ}
    (hF : CPWordsFacts W c2 c3 c4 c5 c6 c7) (hP : CPPolyOK c2 c3 c4 c5 c6 c7)
    {w : Binary64} (fw : Fin64 w) (h0 : 1 - 1 / 2 ^ 51 ≤ val w) (h1 : val w ≤ 2 ^ 191) :
    Fin64 (logTailM m W w) ∧
      |val (logTailM m W w) - Real.log (val w)| ≤ (17 / 2 * |Real.log (val w)| + 14) / 2 ^ 52 := by
  have hL2 := Mathri.Real.ln2_mem
  have hL2' : (69 / 100 : ℝ) < Real.log 2 ∧ Real.log 2 < 7 / 10 := by
    unfold Mathri.Real.ln2Lo Mathri.Real.ln2Hi at hL2
    push_cast at hL2
    constructor <;> linarith only [hL2.1, hL2.2]
  have hw0 : 0 < val w := by linarith
  have he := e1_le
  have he0 := e1_nonneg
  have h2u : (2 : ℝ) * u = 1 / 2 ^ 52 := by norm_num [u]
  have h2η : (2 : ℝ) * η ≤ 1 / 2 ^ 1000 := by norm_num [η]
  obtain ⟨fw2, hbig, hb1, hb2⟩ := stage_w2 m fw h0 h1
  unfold logTailM
  dsimp only
  set w2 := if decide (f64w wP128 < w) then mul64M m w (f64w wM64) else w with hw2d
  by_cases hB : 2 ^ 128 < val w
  · -- big: `w3 = w2`, `r2 = r + 64·log 2`
    obtain ⟨g0, g1, gl⟩ := hb1 hB
    obtain ⟨-, -, -, hs2⟩ := stage_w3 m fw2 (by linarith) (by linarith)
    rw [hs2 (by linarith)]
    simp only [hbig.2 hB, ↓reduceIte]
    obtain ⟨fr, hr⟩ := stage_r m hF hP fw2 (by linarith) (by linarith)
    set r := cpLogM m W (sub64M m w2 (f64w wLOne)) with hrd
    have hLw : 88 ≤ Real.log (val w) := by
      have := Real.log_lt_log (by positivity) hB
      rw [Real.log_pow] at this
      push_cast at this
      linarith only [this, hL2'.1]
    have hLu : Real.log (val w) ≤ 134 := by
      have := Real.log_le_log hw0 h1
      rw [Real.log_pow] at this
      push_cast at this
      linarith only [this, hL2'.2]
    have hrC : |val r + val (f64w w64Ln2)| ≤ 2 ^ (1023 : ℤ) := by
      have : |val r - Real.log (val w2)| ≤ 1 := by
        refine hr.trans ?_
        have : Real.log (val w2) ≤ 120 := by linarith only [abs_le.1 gl, hLu, hL2'.1, he]
        have : 13 / 2 / 2 ^ 52 * (Real.log (val w2) + e1) ≤ 13 / 2 / 2 ^ 52 * 121 :=
          mul_le_mul_of_nonneg_left (by linarith only [this, he]) (by norm_num)
        linarith only [this, he]
      have hc := abs_le.1 ln64w_err
      have hl := abs_le.1 gl
      have ha := abs_le.1 this
      rw [abs_le]
      constructor <;> norm_num <;> linarith only [hc.1, hc.2, hl.1, hl.2, ha.1, ha.2, hLw, hLu, he,
        hL2'.1, hL2'.2]
    obtain ⟨fa, ea⟩ := addM_err m fr ln64w_spec.1 hrC
    rw [h2u] at ea
    refine ⟨fa, big_real hLw hLu hL2'.1 hL2'.2 hr gl ln64w_err (ea.trans (by linarith only [h2η]))⟩
  · have hw2 := hb2 (not_lt.1 hB)
    rw [hw2]
    simp only [show decide (f64w wP128 < w) = false from by simpa using fun h => hB (hbig.1 h),
      Bool.false_eq_true, ↓reduceIte]
    obtain ⟨fw3, hsm, hs1, hs2⟩ := stage_w3 m fw h0 (not_lt.1 hB)
    by_cases hS : val w < 2
    · -- small: `w3 = 2w`, `r2 = r - log 2`
      obtain ⟨g0, g1, gl⟩ := hs1 hS
      simp only [hsm.2 hS, ↓reduceIte] at g0 g1 gl fw3 ⊢
      obtain ⟨fr, hr⟩ := stage_r m hF hP fw3 g0 (by linarith)
      have hL0 : -(1 / 2 ^ 50) ≤ Real.log (val w) := by
        have := Real.one_sub_inv_le_log_of_pos hw0
        have hi : (val w)⁻¹ ≤ 1 + 1 / 2 ^ 50 := by
          rw [inv_le_comm₀ hw0 (by norm_num)]
          refine le_trans ?_ h0
          norm_num
        linarith only [this, hi]
      have hL1 : Real.log (val w) < Real.log 2 := Real.log_lt_log hw0 hS
      have hrc : |val (cpLogM m W (sub64M m (add64M m w w) (f64w wLOne))) - val (f64w wLn2)| ≤
          2 ^ (1023 : ℤ) := by
        have : Real.log (val (add64M m w w)) ≤ 2 := by
          linarith only [abs_le.1 gl, hL1, hL2'.2, he]
        have hb := hr.trans (show e1 + 13 / 2 / 2 ^ 52 * (Real.log (val (add64M m w w)) + e1) ≤ 1 by
          have := mul_le_mul_of_nonneg_left (show Real.log (val (add64M m w w)) + e1 ≤ 3 by
            linarith only [this, he]) (show (0 : ℝ) ≤ 13 / 2 / 2 ^ 52 by norm_num)
          linarith only [this, he])
        have hc := abs_le.1 ln2w_err
        have hl := abs_le.1 gl
        have ha := abs_le.1 hb
        rw [abs_le]
        constructor <;> norm_num <;> linarith only [hc.1, hc.2, hl.1, hl.2, ha.1, ha.2, hL0, hL1, he,
          hL2'.1, hL2'.2]
      obtain ⟨fa, ea⟩ := subM_err m fr ln2w_spec.1 hrc
      rw [h2u] at ea
      exact ⟨fa, sm_real hL0 hL1 hL2'.1 hL2'.2 hr gl ln2w_err (ea.trans (by linarith only [h2η]))⟩
    · -- plain: `w3 = w`, `r2 = r`
      rw [hs2 (not_lt.1 hS)]
      simp only [show decide (w < f64w wLTwo) = false from by simpa using fun h => hS (hsm.1 h),
        Bool.false_eq_true, ↓reduceIte]
      obtain ⟨fr, hr⟩ := stage_r m hF hP fw (by linarith only [not_lt.1 hS]) (not_lt.1 hB)
      exact ⟨fr, plain_real (Real.log_nonneg (by linarith only [not_lt.1 hS])) hr⟩

/-- **The logarithm**: within `(9·|log v| + 16)·2^-52` of `log v`. -/
theorem logM_err (m : Mode) {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ}
    (hF : CPWordsFacts W c2 c3 c4 c5 c6 c7) (hP : CPPolyOK c2 c3 c4 c5 c6 c7)
    {v : Binary64} (fv : Fin64 v) (h0 : 1 / 2 ^ 190 ≤ val v) (h1 : val v ≤ 2 ^ 191) :
    Fin64 (logM m W v) ∧
      |val (logM m W v) - Real.log (val v)| ≤ (9 * |Real.log (val v)| + 16) / 2 ^ 52 := by
  obtain ⟨fw, hw0, hw1, hlw, hinv⟩ := stage_w m fv h0 h1
  obtain ⟨ft, ht⟩ := logTail_err m hF hP fw hw0 hw1
  set w := if decide (v < f64w wLOne) then div64M m (f64w wLOne) v else v with hwd
  have he := e1_le
  have hT0 : 0 ≤ |Real.log (val v)| := abs_nonneg _
  -- `|log w| ≤ T + e₁`
  have hlw' : |Real.log (val w)| ≤ |Real.log (val v)| + e1 := by
    have := abs_sub_abs_le_abs_sub (Real.log (val w)) |Real.log (val v)|
    rw [abs_abs] at this
    linarith only [this, hlw]
  have hm : 17 / 2 * |Real.log (val w)| ≤ 17 / 2 * (|Real.log (val v)| + 101 / 100 / 2 ^ 52) :=
    mul_le_mul_of_nonneg_left (hlw'.trans (by linarith only [he])) (by norm_num)
  have hb : abs (val (logTailM m W w) - |Real.log (val v)|) ≤
      (9 * |Real.log (val v)| + 16) / 2 ^ 52 := by
    have := abs_sub_le (val (logTailM m W w)) (Real.log (val w)) |Real.log (val v)|
    have h3 : (17 / 2 * |Real.log (val w)| + 14) / 2 ^ 52 + e1 ≤
        (9 * |Real.log (val v)| + 16) / 2 ^ 52 := by
      have : (0 : ℝ) ≤ 1 / 2 * |Real.log (val v)| := by positivity
      have h4 : (17 / 2 * |Real.log (val w)| + 14) / 2 ^ 52 ≤
          (17 / 2 * (|Real.log (val v)| + 101 / 100 / 2 ^ 52) + 14) / 2 ^ 52 :=
        div_le_div_of_nonneg_right (by linarith only [hm]) (by norm_num)
      have h5 : (17 / 2 * (|Real.log (val v)| + 101 / 100 / 2 ^ 52) + 14) / 2 ^ 52 + 101 / 100 / 2 ^ 52
          ≤ (9 * |Real.log (val v)| + 16) / 2 ^ 52 := by
        rw [← add_div, div_le_div_iff_of_pos_right (by norm_num)]
        linarith only [this]
      linarith only [h4, h5, he]
    linarith only [this, ht, hlw, h3]
  unfold logM
  by_cases hv : val v < 1
  · have hl0 : Real.log (val v) < 0 := Real.log_neg (by linarith) hv
    simp only [hinv.2 hv, ↓reduceIte]
    have e : w = div64M m (f64w wLOne) v := by simp only [hwd, hinv.2 hv, ↓reduceIte]
    rw [← e]
    refine ⟨F64.neg_fin ft, ?_⟩
    rw [abs_of_neg hl0] at hb
    rw [F64.val_neg ft]
    rw [abs_of_neg hl0]
    rw [show -val (logTailM m W w) - Real.log (val v) = -(val (logTailM m W w) - -Real.log (val v)) by ring,
      abs_neg]
    exact hb
  · have hl0 : 0 ≤ Real.log (val v) := Real.log_nonneg (not_lt.1 hv)
    have hf : decide (v < f64w wLOne) = false := by simpa using fun h => hv (hinv.1 h)
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    have e : w = v := by simp only [hwd, hf, Bool.false_eq_true, ↓reduceIte]
    rw [e] at hb ft
    rw [abs_of_nonneg hl0] at hb ⊢
    exact ⟨ft, hb⟩

/-- **The logarithm from `2` to `2^128`**: one CellPoly logarithm, within
`e₁ + 6.5·2^-52·(log v + e₁)` of `log v`. -/
theorem logM_err2 (m : Mode) {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ}
    (hF : CPWordsFacts W c2 c3 c4 c5 c6 c7) (hP : CPPolyOK c2 c3 c4 c5 c6 c7)
    {v : Binary64} (fv : Fin64 v) (h0 : 2 ≤ val v) (h1 : val v ≤ 2 ^ 128) :
    Fin64 (logM m W v) ∧
      |val (logM m W v) - Real.log (val v)| ≤ e1 + 13 / 2 / 2 ^ 52 * (Real.log (val v) + e1) := by
  have hinv : decide (v < f64w wLOne) = false := by
    simpa [F64.lt_iff fv one_spec.1, one_spec.2] using h0.trans' (by norm_num)
  have hbig : decide (f64w wP128 < v) = false := by
    simpa [F64.lt_iff p128_spec.1 fv, p128_spec.2] using h1
  have hsm : decide (v < f64w wLTwo) = false := by
    simpa [F64.lt_iff fv two_spec.1, two_spec.2] using h0
  unfold logM logTailM
  simp only [hinv, hbig, hsm, Bool.false_eq_true, ↓reduceIte]
  exact stage_r m hF hP fv (by linarith) h1

end Mathri.Lgamma
