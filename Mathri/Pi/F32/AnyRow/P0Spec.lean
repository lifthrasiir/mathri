/-
The fast paths of `mathri_{sin,cos,tan}pif_p0` in every rounding mode: the cubic is within half an ulp of binary32
and the quotient within `2^-26`, in any mode (`k3M_acc`, `k0TM_acc`), and the rounding to 24 bits after them is to
nearest, so the result is faithful (`Mathri.F32.near24_faithful`). No axiom.
-/
module

public import Mathri.Pi.F32.AnyRow.Shell
public import Mathri.Pi.F32.Spec
public import Mathri.Pi.F32.RowLowFn
import Mathri.Pi.F32.CR.CellPoly.CosSpec
import Mathri.Pi.F32.CR.CellPoly.Common
import Mathri.Pi.F32.Wide
import Mathri.Real.SinTaylor
import Mathri.Real.PiBounds
import Mathri.F32.Grid
import Mathri.F32.RoundUlp
import Mathri.F64.Cvt
import Mathri.Pi.F32.CR.CellPoly.Tiny
import Mathri.F32.EFT
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Pi.AnyRow

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (near24)

/-- Within an ulp: what `_p0` promises off the zeros and the poles. -/
abbrev Q0 (y : Binary32) (v : ℝ) : Prop := Acc32 (some 0) y v

private theorem q0_of {m : Mode} {y : Binary64} {v : ℝ} (fy : Fin64 y) (h0 : 1 / 2 ^ 126 ≤ |val y|)
    (h1 : |val y| ≤ 2 ^ 26) (he : |val y - v| ≤ F32.ulp v / 2) : Q0 (rndM m (near24 y)) v := by
  obtain ⟨f, e⟩ := F32.near24_faithful m fy (by
      rw [show (2 : ℝ) ^ (-126 : ℤ) = 1 / 2 ^ 126 by norm_num]; exact h0) (h1.trans (by
      rw [F32.posMax_eq, show (2 : ℝ) ^ (104 : ℤ) = 2 ^ (104 : ℕ) by norm_num]; norm_num)) he
  refine ⟨f, ?_⟩
  change |F32.val (rndM m (near24 y)) - v| ≤ (2 : ℝ) ^ (0 : ℤ) * F32.ulp v
  rw [zpow_zero, one_mul]; exact e

private theorem half_ulp {v : ℝ} : 1 / 2 ^ 25 * |v| ≤ F32.ulp v / 2 := by
  have := F32.half_ulp_rel v
  rwa [show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num] at this

/-- An ulp is less than a value that is not tiny. -/
private theorem ulp_le_self {v : ℝ} (h : 1 / 2 ^ 53 ≤ |v|) : F32.ulp v ≤ |v| := by
  have hv : 0 < |v| := lt_of_lt_of_le (by norm_num) h
  obtain ⟨E, h1, h2⟩ := exists_mem_Ico_zpow (y := (2 : ℝ)) hv (by norm_num)
  have hE : -126 ≤ E := by
    by_contra hc
    have : (2 : ℝ) ^ (E + 1) ≤ 2 ^ (-53 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at this
    linarith only [this, h, h2]
  exact (F32.ulp_le_pow (abs_pos.1 hv) h2 hE).trans
    ((zpow_le_zpow_right₀ (by norm_num) (by omega)).trans h1)

/-! ## The fast paths -/

private theorem sMain_p0 {fn : PiFn} (hfn : fn ≠ .tan) {d : Rd} {m : Mode} (hr : SRed fn (d.r m) (d.i m))
    {V : ℝ → ℝ} (hV : ∀ X, V X = Real.sin (Real.pi * (X + if fn = .cos then 1 / 2 else 0))) :
    MainOK Q0 V fn d kSin0 none m := by
  intro x h1 h2 h3 _ h4
  obtain ⟨hx, hb, j, hi, hj, ef, eb, e, hmin⟩ := sMain hfn hr h1 h2 h3
  obtain ⟨fy, he⟩ := k3M_acc m hi hj ef (eb.trans (by norm_num)) rfl (by rw [e]; exact le_trans (by norm_num) hmin)
  rw [e, ← hV] at he
  rw [← hV] at hmin
  have hv1 : |V (F32.val x)| ≤ 1 := by rw [hV]; exact Real.abs_sin_le_one _
  have hu : F32.ulp (V (F32.val x)) ≤ 1 / 2 ^ 21 * 1 := by
    have := F32.ulp_le_of_le_four (v := V (F32.val x)) (fun h => by rw [h, abs_zero] at hmin; norm_num at hmin)
      (hv1.trans (by norm_num))
    rw [show (2 : ℝ) ^ (-21 : ℤ) = 1 / 2 ^ 21 by norm_num] at this; linarith only [this]
  have a1 := abs_sub_abs_le_abs_sub (V (F32.val x)) (val (k3M m (d.i m x) (extM m (d.r m x))))
  have a2 := abs_le_of_sub he
  refine q0_of (m := m) fy ?_ (by linarith only [a2, hv1, hu]) he
  -- `|y| ≥ |v|/2`, as an ulp is small against `|v| ≥ 2^-53`
  have hul : F32.ulp (V (F32.val x)) ≤ |V (F32.val x)| := ulp_le_self hmin
  rw [abs_sub_comm (V (F32.val x))] at a1
  have : (1 : ℝ) / 2 ^ 126 ≤ 1 / 2 ^ 54 := by norm_num
  linarith only [a1, he, hul, hmin, this]

private theorem cos_eq (X : ℝ) : Real.cos (Real.pi * X) = Real.sin (Real.pi * (X + 1 / 2)) := by
  rw [show Real.pi * (X + 1 / 2) = Real.pi * X + Real.pi / 2 by ring, Real.sin_add_pi_div_two]

theorem sin_main_p0 {d : Rd} {m : Mode} (hr : SRed .sin (d.r m) (d.i m)) :
    MainOK Q0 (fun X => Real.sin (Real.pi * X)) .sin d kSin0 none m :=
  sMain_p0 (V := fun X => Real.sin (Real.pi * X)) (by decide) hr (fun X => by simp)

theorem cos_main_p0 {d : Rd} {m : Mode} (hr : SRed .cos (d.r m) (d.i m)) :
    MainOK Q0 (fun X => Real.cos (Real.pi * X)) .cos d kSin0 none m :=
  sMain_p0 (V := fun X => Real.cos (Real.pi * X)) (by decide) hr (fun X => by simp only [ite_true]; exact cos_eq X)

/-- What `tanpi`'s kernels ask for. -/
private theorem tMain_facts {d : Rd} {m : Mode} (hr : TRed (d.r m) (d.i m)) {x : Binary32}
    (h1 : (arLo .tan).toNat ≤ aw x) (h2 : aw x < (hiOf .tan).toNat) (h3 : RNe d m x)
    (h4 : ∀ n : ℤ, 2 * F32.val x ≠ n) : ∃ (j : ℕ) (A : ℝ), (d.i m x).toNat = 4 * j ∧ j < 128 ∧
      Fin64 (extM m (d.r m x)) ∧ |val (extM m (d.r m x))| ≤ 1 / 256 ∧
      A = Real.pi * (j / 128 + val (extM m (d.r m x))) ∧ Real.tan (Real.pi * F32.val x) = Real.tan A ∧
      1 / 2 ^ 149 ≤ |Real.sin A| ∧ 1 / 2 ^ 149 ≤ |Real.cos A| ∧
      |Real.tan (Real.pi * F32.val x)| ≤ 2 ^ 25 ∧ 1 / 2 ^ 53 ≤ |Real.tan (Real.pi * F32.val x)| := by
  obtain ⟨hx, hb, j, hi, hj, ef, eb, eT, eS, eC, hmin⟩ := tMain hr h1 h2 h3
  obtain ⟨-, w2, w3⟩ := wide_bounds (F32.onGrid_val hx)
  have hc0 := w2 fun n h => h4 (2 * n + 1) (by rw [h]; push_cast; ring)
  obtain ⟨-, hT1⟩ := w3 h4
  have hcp : 0 < |Real.cos (Real.pi * F32.val x)| := lt_of_lt_of_le (by norm_num) hc0
  have hTs : |Real.sin (Real.pi * F32.val x)| ≤ |Real.tan (Real.pi * F32.val x)| := by
    rw [Real.tan_eq_sin_div_cos, abs_div, le_div_iff₀ hcp]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  exact ⟨j, _, hi, hj, ef, eb, rfl, eT.symm, by rw [eS]; exact le_trans (by norm_num) hmin, by rw [eC]; exact hc0,
    hT1, hmin.trans hTs⟩

theorem tan_main_p0 {d : Rd} {m : Mode} (hr : TRed (d.r m) (d.i m)) :
    MainOK Q0 (fun X => Real.tan (Real.pi * X)) .tan d kTan0 none m := by
  intro x h1 h2 h3 _ h4
  obtain ⟨j, A, hi, hj, ef, eb, hA, hT, s0, c0, t1, t0⟩ := tMain_facts hr h1 h2 h3 h4
  obtain ⟨fy, he⟩ := k0TM_acc m hi hj ef eb hA hT s0 c0 t1 (le_trans (by norm_num) t0)
  have a1 := abs_sub_abs_le_abs_sub (Real.tan (Real.pi * F32.val x)) (val (k0TM m (d.i m x) (extM m (d.r m x))))
  have a2 := abs_le_of_sub he
  rw [abs_sub_comm (Real.tan (Real.pi * F32.val x))] at a1
  have hh := half_ulp (v := Real.tan (Real.pi * F32.val x))
  have : (1 : ℝ) / 2 ^ 126 ≤ 1 / 2 ^ 54 := by norm_num
  refine q0_of (m := m) fy (by linarith only [a1, he, t0, this]) (by linarith only [a2, t1]) (he.trans ?_)
  linarith only [hh, t0]

/-! ## The tiny inputs -/

/-- `x·π` against `V x` near `πx`. -/
private theorem tiny_val {fn : PiFn} (hfn : fn ≠ .cos) (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h0 : 0 < aw x)
    (h1 : aw x < (arLo fn).toNat) {v : ℝ}
    (hv : |v - Real.pi * F32.val x| ≤ 2 * |Real.pi * F32.val x| ^ 3) :
    Fin64 (arTinyV fn m x) ∧ 3 * |F32.val x| ≤ |val (arTinyV fn m x)| ∧ |val (arTinyV fn m x)| ≤ 1 ∧
      |val (arTinyV fn m x) - v| ≤ F32.ulp v / 2 := by
  have hX0 : F32.val x ≠ 0 := fun e => h0.ne' ((pc_zero_word hx).1 e)
  have hA1 : |F32.val x| < 1 / 2 ^ 29 := by
    have := pc_lt_word hx (c := 0x31000000) (by norm_num) (by cases fn <;> first | exact absurd rfl hfn | exact h1)
    rw [wordAbs_29] at this
    rwa [show (1 : ℝ) / 2 ^ 29 = 2 ^ (-29 : ℤ) by norm_num]
  have hAm := pc_min hx hX0
  rw [show (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 by norm_num] at hAm
  obtain ⟨ef, ev⟩ := extM_spec m hx
  obtain ⟨pf, pv⟩ := pc_pi64
  have hpe : |val (f64w wPCPi) - Real.pi| ≤ 1 / 2 ^ 50 := by
    rw [pv, abs_le]; push_cast
    have a := Real.pi_gt_d20
    have b := Real.pi_lt_d20
    constructor <;> norm_num at a b ⊢ <;> linarith only [a, b]
  have hp4 : |val (f64w wPCPi)| ≤ 4 := by rw [pv]; norm_num [abs_le]
  obtain ⟨fy, e, -⟩ := rm_mul m ef pf (A := 1) (B := 4) (by rw [ev]; linarith only [hA1]) hp4 (by norm_num)
  have hV : arTinyV fn m x = mul64M m (extM m x) (f64w wPCPi) := by
    cases fn
    · rfl
    · exact absurd rfl hfn
    · rfl
  rw [hV]
  rw [ev] at e
  obtain ⟨a, ha⟩ : ∃ a, a = |F32.val x| := ⟨_, rfl⟩
  have hη : 2 * η ≤ a * (1 / 2 ^ 60) := by
    have : η ≤ 1 / 2 ^ 230 :=
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1075 : ℤ) ≤ -230)).trans (by norm_num)
    rw [ha]; linarith only [this, hAm]
  rw [u_eq] at e
  have e1 : |F32.val x * val (f64w wPCPi)| ≤ a * 4 := by
    rw [abs_mul, ← ha]; exact mul_le_mul_of_nonneg_left hp4 (ha ▸ abs_nonneg _)
  have e2 : |F32.val x * val (f64w wPCPi) - Real.pi * F32.val x| ≤ a * (1 / 2 ^ 50) := by
    rw [show F32.val x * val (f64w wPCPi) - Real.pi * F32.val x = F32.val x * (val (f64w wPCPi) - Real.pi) by ring,
      abs_mul, ← ha]
    exact mul_le_mul_of_nonneg_left hpe (ha ▸ abs_nonneg _)
  have ha0 : 0 < a := by rw [ha]; exact abs_pos.2 hX0
  have hπ : |Real.pi * F32.val x| = Real.pi * a := by rw [abs_mul, abs_of_pos Real.pi_pos, ha]
  rw [hπ] at hv
  have hpa1 : 3.14 * a ≤ Real.pi * a := mul_le_mul_of_nonneg_right Real.pi_gt_d2.le ha0.le
  have hpa2 : Real.pi * a ≤ 3.15 * a := mul_le_mul_of_nonneg_right Real.pi_lt_d2.le ha0.le
  have ht3 : (Real.pi * a) ^ 3 ≤ a * (1 / 2 ^ 50) := by
    have q : Real.pi * a ≤ 1 / 2 ^ 27 := by rw [← ha] at hA1; linarith only [hpa2, hA1]
    have q0 : 0 ≤ Real.pi * a := by positivity
    calc (Real.pi * a) ^ 3 = Real.pi * a * (Real.pi * a * (Real.pi * a)) := by ring
      _ ≤ 3.15 * a * (1 / 2 ^ 27 * (1 / 2 ^ 27)) :=
          mul_le_mul hpa2 (mul_le_mul q q q0 (by norm_num)) (by positivity) (by positivity)
      _ ≤ _ := by linarith only [ha0]
  have t1 := abs_sub_le (val (mul64M m (extM m x) (f64w wPCPi))) (F32.val x * val (f64w wPCPi)) v
  have t2 := abs_sub_le (F32.val x * val (f64w wPCPi)) (Real.pi * F32.val x) v
  rw [abs_sub_comm (Real.pi * F32.val x) v] at t2
  have herr : |val (mul64M m (extM m x) (f64w wPCPi)) - v| ≤ a * (1 / 2 ^ 40) := by
    linarith only [t1, t2, e, e1, e2, hv, ht3, hη, ha0]
  have b1 := abs_sub_abs_le_abs_sub (Real.pi * F32.val x) v
  have b2 := abs_sub_abs_le_abs_sub v (Real.pi * F32.val x)
  have b3 := abs_sub_abs_le_abs_sub v (val (mul64M m (extM m x) (f64w wPCPi)))
  have b4 := abs_sub_abs_le_abs_sub (val (mul64M m (extM m x) (f64w wPCPi))) v
  rw [abs_sub_comm (Real.pi * F32.val x) v] at b1
  rw [abs_sub_comm v (val _)] at b3
  rw [hπ] at b1 b2
  have hh := half_ulp (v := v)
  rw [← ha] at hA1 ⊢
  refine ⟨fy, ?_, ?_, herr.trans ?_⟩
  · linarith only [b1, b3, herr, hv, ht3, hpa1, ha0]
  · linarith only [b2, b4, herr, hv, ht3, hpa2, ha0, hA1]
  · linarith only [hh, b1, hv, ht3, hpa1, ha0]

private theorem sin_near (X : ℝ) : |Real.sin (Real.pi * X) - Real.pi * X| ≤ 2 * |Real.pi * X| ^ 3 := by
  have := Mathri.Real.abs_sin_sub_self_le (Real.pi * X)
  have h := pow_nonneg (abs_nonneg (Real.pi * X)) 3
  linarith only [this, h]

private theorem tan_near {t : ℝ} (ht : |t| ≤ 1 / 2) : |Real.tan t - t| ≤ 2 * |t| ^ 3 := by
  have h0 := abs_nonneg t
  have hc := Real.one_sub_sq_div_two_le_cos (x := t)
  have hc1 := Real.cos_le_one t
  have hq : t ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; exact (pow_le_pow_left₀ h0 ht 2).trans (by norm_num)
  have hcp : 0 < Real.cos t := by linarith only [hc, hq]
  have hs := Mathri.Real.abs_sin_sub_self_le t
  have e : Real.tan t - Real.sin t = Real.sin t * (1 - Real.cos t) / Real.cos t := by
    rw [Real.tan_eq_sin_div_cos]; field_simp
  have h1 : |Real.tan t - Real.sin t| ≤ |t| ^ 3 := by
    rw [e, abs_div, abs_mul, abs_of_pos hcp, abs_of_nonneg (by linarith only [hc1] : 0 ≤ 1 - Real.cos t),
      div_le_iff₀ hcp]
    have a := mul_le_mul Real.abs_sin_le_abs (show 1 - Real.cos t ≤ t ^ 2 / 2 by linarith only [hc])
      (by linarith only [hc1]) h0
    have b := mul_le_mul_of_nonneg_left (show 1 / 2 ≤ Real.cos t by linarith only [hc, hq]) (pow_nonneg h0 3)
    have c : |t| * (t ^ 2 / 2) = |t| ^ 3 * (1 / 2) := by rw [← sq_abs]; ring
    linarith only [a, b, c]
  have t1 := abs_sub_le (Real.tan t) (Real.sin t) t
  linarith only [t1, h1, hs, pow_nonneg h0 3]

private theorem tiny_q0 {fn : PiFn} (hfn : fn ≠ .cos) (m : Mode) {V : ℝ → ℝ}
    (hV : ∀ X : ℝ, |X| ≤ 1 / 2 ^ 20 → |V X - Real.pi * X| ≤ 2 * |Real.pi * X| ^ 3) : TinyOK Q0 V fn true m := by
  intro x hx h0 h1 h2
  have hw := pc_lt_word hx (c := 0x35800000) (by norm_num)
    (lt_of_lt_of_le h1 (by cases fn <;> first | exact absurd rfl hfn | decide))
  obtain ⟨fy, a1, a2, a3⟩ := tiny_val hfn m hx h0 h1 (hV _ (hw.le.trans (by norm_num [F32.wordAbs32])))
  have hn := pc_ge_word hx (c := 2 ^ 23) (by norm_num) (h2 rfl)
  have hn' : 1 / 2 ^ 126 ≤ |F32.val x| := by norm_num [F32.wordAbs32] at hn ⊢; exact hn
  exact q0_of fy (by linarith only [a1, hn', abs_nonneg (F32.val x)]) (a2.trans (by norm_num)) a3

theorem sin_tiny_p0 (m : Mode) : TinyOK Q0 (fun X => Real.sin (Real.pi * X)) .sin true m :=
  tiny_q0 (by decide) m fun X _ => sin_near X

private theorem small_arg {X : ℝ} (h : |X| ≤ 1 / 2 ^ 20) : |Real.pi * X| ≤ 1 / 2 := by
  rw [abs_mul, abs_of_pos Real.pi_pos]
  exact (mul_le_mul Real.pi_lt_d2.le h (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem tan_tiny_p0 (m : Mode) : TinyOK Q0 (fun X => Real.tan (Real.pi * X)) .tan true m :=
  tiny_q0 (by decide) m fun _ h => tan_near (small_arg h)

/-- `cospi` below `2^-14` against the constant. -/
private theorem cos_tiny_val {x : Binary32} (hx : F32.Fin32 x) (h1 : aw x < (arLo .cos).toNat) :
    Fin64 (f64w wPCCos1) ∧ val (f64w wPCCos1) = 1 - 1 / 2 ^ 31 ∧
      |val (f64w wPCCos1) - Real.cos (Real.pi * F32.val x)| ≤ F32.ulp (Real.cos (Real.pi * F32.val x)) / 2 := by
  obtain ⟨zf, zv⟩ : Fin64 (f64w wPCCos1) ∧ val (f64w wPCCos1) = (2147483647 / 2147483648 : ℚ) :=
    of_decodes (by decide +kernel)
  have zv' : val (f64w wPCCos1) = 1 - 1 / 2 ^ 31 := by rw [zv]; norm_num
  refine ⟨zf, zv', ?_⟩
  have hA := pc_lt_word hx (c := 0x38800000) (by norm_num) h1
  rw [wordAbs_14, show (2 : ℝ) ^ (-14 : ℤ) = 1 / 2 ^ 14 by norm_num] at hA
  have hc := Real.one_sub_sq_div_two_le_cos (x := Real.pi * F32.val x)
  have hc1 := Real.cos_le_one (Real.pi * F32.val x)
  have hq : (Real.pi * F32.val x) ^ 2 ≤ 10 / 2 ^ 28 := by
    rw [← sq_abs, abs_mul, abs_of_pos Real.pi_pos]
    have : Real.pi * |F32.val x| ≤ 3.15 * (1 / 2 ^ 14) :=
      mul_le_mul Real.pi_lt_d2.le hA.le (abs_nonneg _) (by norm_num)
    exact (pow_le_pow_left₀ (by positivity) this 2).trans (by norm_num)
  have hh := half_ulp (v := Real.cos (Real.pi * F32.val x))
  rw [abs_of_nonneg (by linarith only [hc, hq])] at hh
  refine le_trans ?_ hh
  rw [zv', abs_le]
  constructor <;> linarith only [hc, hq, hc1]

theorem cos_tiny_p0 (m : Mode) : TinyOK Q0 (fun X => Real.cos (Real.pi * X)) .cos true m := by
  intro x hx _ h1 _
  obtain ⟨fz, zv, e⟩ := cos_tiny_val hx h1
  refine q0_of (y := f64w wPCCos1) fz ?_ ?_ e <;> rw [zv] <;> norm_num [abs_of_pos]

/-! ## In round-to-nearest, without the rounding to 24 bits -/

private theorem qp_of {y : Binary64} {v : ℝ} {p : ℤ} (hp : 0 ≤ p) (fy : Fin64 y) (h1 : |val y| ≤ 2 ^ 26)
    (he : |val y - v| ≤ F32.ulp v / 2) : Acc32 (some p) (rndM .nearest y) v := by
  obtain ⟨f, w⟩ := rnd_spec fy (h1.trans (by norm_num))
  refine ⟨f, ?_⟩
  change |F32.val (rndF y) - v| ≤ _
  rw [w]
  refine (F32.faithful he).trans ?_
  obtain ⟨c, -, hc, -⟩ := F32.ulp_spec v
  exact le_mul_of_one_le_left (by rw [hc]; positivity) (one_le_zpow₀ (by norm_num) hp)

theorem sin_tiny_rn {p : ℤ} (hp : 0 ≤ p) :
    TinyOK (fun y v => Acc32 (some p) y v) (fun X => Real.sin (Real.pi * X)) .sin false .nearest := by
  intro x hx h0 h1 _
  obtain ⟨fy, -, a2, a3⟩ := tiny_val (by decide) .nearest hx h0 h1 (sin_near _)
  exact qp_of hp fy (a2.trans (by norm_num)) a3

theorem tan_tiny_rn {p : ℤ} (hp : 0 ≤ p) :
    TinyOK (fun y v => Acc32 (some p) y v) (fun X => Real.tan (Real.pi * X)) .tan false .nearest := by
  intro x hx h0 h1 _
  have hw := pc_lt_word hx (c := 0x35800000) (by norm_num) (lt_of_lt_of_le h1 (by decide))
  obtain ⟨fy, -, a2, a3⟩ := tiny_val (by decide) .nearest hx h0 h1
    (tan_near (small_arg (hw.le.trans (by norm_num [F32.wordAbs32]))))
  exact qp_of hp fy (a2.trans (by norm_num)) a3

theorem cos_tiny_rn {p : ℤ} (hp : 0 ≤ p) :
    TinyOK (fun y v => Acc32 (some p) y v) (fun X => Real.cos (Real.pi * X)) .cos false .nearest := by
  intro x hx _ h1 _
  obtain ⟨fz, zv, e⟩ := cos_tiny_val hx h1
  exact qp_of (y := f64w wPCCos1) hp fz (by rw [zv]; norm_num [abs_of_pos]) e

/-- The fast paths from the accuracy of a kernel `f` in round-to-nearest (`Mathri.Pi.LowOK`, `LowTOK`). -/
theorem main_low {fn : PiFn} (hfn : fn ≠ .tan) {d : Rd} {k : Ker} {f : BitVec 32 → Binary64 → Binary64} {p : ℤ}
    (hk : k.val .nearest = f) (hf : LowOK f p) (hr : SRed fn (d.r .nearest) (d.i .nearest)) {V : ℝ → ℝ}
    (hV : ∀ X, V X = Real.sin (Real.pi * (X + if fn = .cos then 1 / 2 else 0))) :
    MainOK (fun y v => Acc32 (some p) y v) V fn d k none .nearest := by
  intro x h1 h2 h3 _ h4
  obtain ⟨hx, hb, j, hi, hj, ef, eb, e, hmin⟩ := sMain hfn hr h1 h2 h3
  unfold arF
  rw [hk, hV]
  exact hf hi hj ef (eb.trans (by norm_num)) e.symm (le_trans (by norm_num) hmin)

theorem sin_main_low {d : Rd} {k : Ker} {f : BitVec 32 → Binary64 → Binary64} {p : ℤ} (hk : k.val .nearest = f)
    (hf : LowOK f p) (hr : SRed .sin (d.r .nearest) (d.i .nearest)) :
    MainOK (fun y v => Acc32 (some p) y v) (fun X => Real.sin (Real.pi * X)) .sin d k none .nearest :=
  main_low (V := fun X => Real.sin (Real.pi * X)) (by decide) hk hf hr (fun X => by simp)

theorem cos_main_low {d : Rd} {k : Ker} {f : BitVec 32 → Binary64 → Binary64} {p : ℤ} (hk : k.val .nearest = f)
    (hf : LowOK f p) (hr : SRed .cos (d.r .nearest) (d.i .nearest)) :
    MainOK (fun y v => Acc32 (some p) y v) (fun X => Real.cos (Real.pi * X)) .cos d k none .nearest :=
  main_low (V := fun X => Real.cos (Real.pi * X)) (by decide) hk hf hr
    (fun X => by simp only [ite_true]; exact cos_eq X)

theorem tan_main_low {d : Rd} {k : Ker} {f : BitVec 32 → Binary64 → Binary64} {p : ℤ} (hk : k.val .nearest = f)
    (hf : LowTOK f p) (hr : TRed (d.r .nearest) (d.i .nearest)) :
    MainOK (fun y v => Acc32 (some p) y v) (fun X => Real.tan (Real.pi * X)) .tan d k none .nearest := by
  intro x h1 h2 h3 _ h4
  obtain ⟨j, A, hi, hj, ef, eb, hA, hT, s0, c0, t1, t0⟩ := tMain_facts hr h1 h2 h3 h4
  unfold arF
  rw [hk]
  exact hf hi hj ef eb hA hT s0 c0 t1 (le_trans (by norm_num) t0)

end Mathri.Pi.AnyRow
