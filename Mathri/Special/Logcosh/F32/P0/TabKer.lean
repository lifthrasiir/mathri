/-
The binary64 kernels of `mathri_logcoshf_p0` with FMA (`Mathri.Special.Logcosh.F32.P0.Tab`) in every rounding
mode, with `X = |x|`, each within `2^-26` of `log(cosh x)`, relatively:

    1/8 ≤ X < 44:  (X - log 2) + log(1 + e^(-2X))      the kernels of expf and of the binary32 logarithms (`mid_ok`)
    X ≥ 44:        X - log 2                           (`far_ok`)
    X < 1/8:       X²·(1/2 - X²/12 + X⁴/45 - 17X⁶/2520)        within `X²·2^-28` (`small_ok`)
-/
module

public import Mathri.Exp.F32.CR.TabSpec
public import Mathri.Log.F32.CR.LK.Data
public import Mathri.Special.Logcosh.Spec
import Mathri.F64.Mode
import Mathri.F64.Scale
import Mathri.F64.TwoSum
import Mathri.F32.Cmp
import Mathri.F32.Dual
import Mathri.F32.Grid
import Mathri.F32.Ops
import Mathri.F32.Word
import Mathri.F32.CellIn
import Mathri.Log.F32.CR.LK.Err
import Mathri.Log.F32.CR.LK.OnePlus
import Mathri.Real.Log2
import Mathri.Special.Logcosh.F32.P0.TabReal

@[expose] public section

namespace Mathri.Special.Logcosh.Tab

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open Mathri.Log.LK (lkKerM lkKerM_spec rnd_le)

set_option exponentiation.threshold 2000

/-- The words of `log`. -/
abbrev W := Mathri.Log.F32.CR.LK.Data.W

def wOne : Nat := 0x3ff0000000000000
def wLn2 : Nat := 0x3fe62e42fefa39ef
def wC0 : Nat := 0x3fe0000000000000
def wC1 : Nat := 0xbfb5555555555555
def wC2 : Nat := 0x3f96c16c16c16c17
def wC3 : Nat := 0xbf7ba1ba1ba1ba1c

section
variable (m : Mode)

/-- From `1/8` to 44; `a2` is the binary32 `-2X`. -/
noncomputable def midM (a2 : Binary32) (X : Binary64) : Binary64 :=
  add64M m (lkKerM m W (add64M m (f64w wOne) (Mathri.Exp.Tab.kF m a2))) (sub64M m X (f64w wLn2))

def farM (X : Binary64) : Binary64 := sub64M m X (f64w wLn2)

/-- Below `1/8`. -/
def smallM (X : Binary64) : Binary64 :=
  let z := mul64M m X X
  mul64M m z (fma64M m (mul64M m z z) (fma64M m z (f64w wC3) (f64w wC2)) (fma64M m z (f64w wC1) (f64w wC0)))

end

private theorem ln2_word : Fin64 (f64w wLn2) ∧ |val (f64w wLn2) - Real.log 2| ≤ 1 / 2 ^ 51 := by
  obtain ⟨f, v⟩ := of_decodes (w := wLn2) (q := 6243314768165359 / 9007199254740992) (by decide +kernel)
  refine ⟨f, ?_⟩
  obtain ⟨a, b⟩ := Mathri.Real.ln2_mem
  unfold Mathri.Real.ln2Lo at a
  unfold Mathri.Real.ln2Hi at b
  rw [v]
  push_cast at a b ⊢
  rw [abs_le]; constructor <;> linarith only [a, b]

private theorem ln2_b : 69 / 100 ≤ Real.log 2 ∧ Real.log 2 ≤ 70 / 100 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  norm_num at h1 h2
  constructor <;> linarith only [h1, h2]

/-- **From `1/8` to 44.** -/
theorem mid_ok (m : Mode) {x : ℝ} {a2 : Binary32} {X : Binary64} (fX : Fin64 X) (vX : val X = |x|)
    (fa : F32.Fin32 a2) (va : F32.val a2 = -(2 * |x|)) (h1 : 1 / 8 ≤ |x|) (h2 : |x| < 44) :
    Fin64 (midM m a2 X) ∧ |val (midM m a2 X) - logcosh x| ≤ 1 / 2 ^ 26 * logcosh x ∧ logcosh x ≤ 45 := by
  have hG := Real.exp_pos (-(2 * |x|))
  have hG1 : Real.exp (-(2 * |x|)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [h1])
  obtain ⟨fE, eE⟩ := Mathri.Exp.Tab.kF_err m fa (by
    rw [va, abs_neg, abs_of_nonneg (by linarith only [h1])]; linarith only [h2])
  rw [va, abs_neg, abs_of_nonneg (show 0 ≤ 2 * |x| by linarith only [h1])] at eE
  set G := Real.exp (-(2 * |x|))
  have eE' : |val (Mathri.Exp.Tab.kF m a2) - G| ≤ 1 / 2 ^ 48 := by
    refine eE.trans ((mul_le_mul_of_nonneg_left hG1 (by positivity)).trans ?_)
    rw [mul_one, div_le_iff₀ (by norm_num)]; linarith only [h2, show (1 : ℝ) / 2 ^ 48 * 2 ^ 52 = 16 by norm_num]
  obtain ⟨k1, k2⟩ := abs_le.1 eE'
  obtain ⟨f1, v1⟩ := of_decodes (w := wOne) (q := 1) (by decide +kernel)
  have v1' : val (f64w wOne) = 1 := by rw [v1]; norm_num
  obtain ⟨fv, ev, -⟩ := rm_add m f1 fE (A := 1) (B := 2) (by rw [v1', abs_one])
    (by rw [abs_le]; constructor <;> linarith only [k1, k2, hG, hG1]) (by norm_num)
  rw [v1'] at ev
  have ev' := rnd_le ev (B := 3) (by rw [abs_le]; constructor <;> linarith only [k1, k2, hG, hG1])
  change |val (add64M m (f64w wOne) (Mathri.Exp.Tab.kF m a2)) - _| ≤ _ at ev'
  change Fin64 (add64M m (f64w wOne) (Mathri.Exp.Tab.kF m a2)) at fv
  set v := add64M m (f64w wOne) (Mathri.Exp.Tab.kF m a2)
  have hv : |val v - (1 + G)| ≤ 1 / 2 ^ 47 := by
    have e : val v - (1 + G) = (val v - (1 + val (Mathri.Exp.Tab.kF m a2))) +
      (val (Mathri.Exp.Tab.kF m a2) - G) := by ring
    rw [e]; refine (abs_add_le _ _).trans ((add_le_add ev' eE').trans (by norm_num))
  obtain ⟨n1, n2⟩ := abs_le.1 hv
  have p1 : (2 : ℝ) ^ (-150 : ℤ) ≤ 1 / 2 := by
    rw [zpow_neg, one_div]; exact inv_anti₀ (by norm_num) (by norm_num)
  obtain ⟨fr, br, r1, r2⟩ := lkKerM_spec m Mathri.Log.F32.CR.LK.Data.ok fv
    (p1.trans (by linarith only [n1, hG, show (1 : ℝ) / 2 ^ 47 ≤ 1 / 2 by norm_num]))
    (lt_of_le_of_lt (show val v ≤ 4 by linarith only [n2, hG1]) (by norm_num))
  rw [one_mul] at r1 r2
  -- the logarithm at the exact argument
  have hl := Mathri.Log.LK.log_near (show 0 < 1 + G by linarith only [hG]) (show (1 : ℝ) / 2 ^ 47 ≤ 1 / 4 by norm_num)
    (hv.trans (le_mul_of_one_le_right (by norm_num) (by linarith only [hG])))
  obtain ⟨l1, l2⟩ := abs_le.1 hl
  have q1 := Real.log_nonneg (show 1 ≤ 1 + G by linarith only [hG])
  have q2 := Real.log_le_sub_one_of_pos (show 0 < 1 + G by linarith only [hG])
  -- `X - log 2`
  obtain ⟨fl, el⟩ := ln2_word
  obtain ⟨b1, b2⟩ := ln2_b
  obtain ⟨c1, c2⟩ := abs_le.1 el
  obtain ⟨fs, es⟩ := subM_err m fX fl (by
    rw [vX]
    have : (2 : ℝ) ^ (6 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    refine le_trans ?_ this
    rw [abs_le]; constructor <;> norm_num <;> linarith only [h1, h2, b1, b2, c1, c2])
  rw [vX] at es
  have es' := rnd_le es (B := 45) (by rw [abs_le]; constructor <;> linarith only [h1, h2, b1, b2, c1, c2])
  obtain ⟨s1, s2⟩ := abs_le.1 es'
  change Fin64 (sub64M m X (f64w wLn2)) at fs
  change _ ≤ val (sub64M m X (f64w wLn2)) - _ at s1
  change val (sub64M m X (f64w wLn2)) - _ ≤ _ at s2
  set s := sub64M m X (f64w wLn2)
  set r := lkKerM m W v
  obtain ⟨fy, ey, -⟩ := rm_add m fr fs (A := 180) (B := 46) br (by
    rw [abs_le]; constructor <;> linarith only [s1, s2, h1, h2, b1, b2, c1, c2]) (by norm_num)
  have ey' := rnd_le ey (B := 226) ((abs_add_le _ _).trans (by
    refine (add_le_add br (show |val s| ≤ 46 by
      rw [abs_le]; constructor <;> linarith only [s1, s2, h1, h2, b1, b2, c1, c2])).trans (by norm_num)))
  obtain ⟨y1, y2⟩ := abs_le.1 ey'
  have hF := lc_eq x
  have hF1 := lc_ge h1
  have e : (1 : ℝ) / 2 ^ 26 * (1 / 129) ≤ 1 / 2 ^ 26 * logcosh x := mul_le_mul_of_nonneg_left hF1 (by norm_num)
  refine ⟨fy, ?_, by rw [hF]; linarith only [q2, hG1, h2, b1]⟩
  change _ ≤ val (midM m a2 X) - _ at y1
  change val (midM m a2 X) - _ ≤ _ at y2
  have k0 : (1 : ℝ) / 2 ^ 190 ≤ 1 / 2 ^ 60 := by norm_num
  have t : |val (midM m a2 X) - logcosh x| ≤ 1 / 2 ^ 37 := by
    rw [hF, abs_le]
    constructor <;> linarith only [y1, y2, s1, s2, c1, c2, r1, r2, l1, l2, k0]
  exact t.trans (le_trans (by norm_num) e)

/-- **From 44 up.** -/
theorem far_ok (m : Mode) {x : ℝ} {X : Binary64} (fX : Fin64 X) (vX : val X = |x|)
    (h1 : 44 ≤ |x|) (h2 : |x| ≤ F32.maxR) :
    Fin64 (farM m X) ∧ |val (farM m X) - logcosh x| ≤ 1 / 2 ^ 26 * logcosh x ∧ 1 ≤ val (farM m X) ∧
      val (farM m X) ≤ |x| := by
  obtain ⟨fl, el⟩ := ln2_word
  obtain ⟨b1, b2⟩ := ln2_b
  obtain ⟨c1, c2⟩ := abs_le.1 el
  have hm : F32.maxR ≤ 2 ^ (1023 : ℤ) := by
    rw [F32.maxR, F32.posMax_eq]
    calc (16777215 : ℝ) * 2 ^ (104 : ℤ) ≤ 2 ^ (128 : ℤ) := by norm_num
      _ ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hr : |val X - val (f64w wLn2)| ≤ 2 ^ (1023 : ℤ) := by
    rw [vX, abs_of_nonneg (by linarith only [h1, b2, c2])]; linarith only [h2, hm, b1, c1]
  obtain ⟨fy, v⟩ := subM_spec m fX fl hr
  obtain ⟨-, ey⟩ := subM_err m fX fl hr
  rw [vX] at ey v
  have m1 := Model.roundAt_mono fmt (show |x| - val (f64w wLn2) ≤ |x| by linarith only [b1, c1]) m
  have ga : OnGrid |x| := by have := onGrid_val fX; rwa [vX] at this
  rw [roundAtM_of_onGrid m ga, ← v] at m1
  have hη := η_le
  rw [u_val, abs_of_nonneg (show 0 ≤ |x| - val (f64w wLn2) by linarith only [h1, b2, c2])] at ey
  obtain ⟨y1, y2⟩ := abs_le.1 ey
  obtain ⟨g1, g2⟩ := lc_far h1
  have k0 : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 60 := by norm_num
  refine ⟨fy, ?_, ?_, m1⟩
  · change |val (sub64M m X (f64w wLn2)) - _| ≤ _
    change _ ≤ val (sub64M m X (f64w wLn2)) - _ at y1
    change val (sub64M m X (f64w wLn2)) - _ ≤ _ at y2
    rw [abs_le]
    constructor <;> linarith only [y1, y2, c1, c2, g1, g2, h1, b2, hη, k0]
  · change _ ≤ val (sub64M m X (f64w wLn2)) - _ at y1
    change 1 ≤ val (sub64M m X (f64w wLn2))
    linarith only [y1, c2, b2, h1, hη, k0]

end Mathri.Special.Logcosh.Tab
