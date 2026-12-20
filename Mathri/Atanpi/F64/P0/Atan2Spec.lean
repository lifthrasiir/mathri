/-
**The binary64 `atan2pi_p0` is faithful** (`atan2piP0_faith`), given the core of `atan_cr`
(`Mathri.Atan.A64K2OK`), with no axiom. In the general case (`Mathri.Atan2.a2Gen_cases`):

* the tiny branch is within an ulp of `arctan(Q)/π`, subnormal results included
  (`Mathri.Atanpi.a2pTiny_faith`);
* the clamp returns `1/2` or `1`, within `2^-55/π` of `1/2 ± t/π` or `1 - t/π`, `t ≤ 2^-55`;
* the tail's double-double is what Ziv's test of `atan2_cr` asks around `T = a2G xpos inv (arctan Q)`
  (`Mathri.Atan2.a2Fast_zin`), `2^-56 ≤ T ≤ π`, and `RN(p + s)` of its product by `1/π` is within
  an ulp of `T/π` (`Mathri.Atanpi.mulS_sum`).
-/
module

public import Mathri.Atanpi.F64.Atan2Fn
public import Mathri.Atanpi.F64.Atan2ShellSpec
public import Mathri.Atan.F64.CR.FastSpecKer
import Mathri.Atanpi.F64.Atan2TinyWord
import Mathri.Atanpi.F64.Atan2TinyErr
import Mathri.Atan2.F64.Gen
import Mathri.F64.Exact
import Mathri.F64.Ops

@[expose] public section

namespace Mathri.Atanpi

variable {fm : Bool}

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Atan (A64CRWords A64K2OK wPI2h wPIh)
open Mathri.Atan2 (a2F a2G a2GenK a2Gen_cases a2Fast_zin)

set_option exponentiation.threshold 2000

private theorem half64 : Fin64 (d64 wHalf64) ∧ val (d64 wHalf64) = 1 / 2 :=
  of_decodes (w := wHalf64) (q := 1 / 2) (by decide +kernel) |>.imp id
    (fun h => by rw [h]; push_cast; ring)

/-- **The clamp**: `1/2` or `1` within an ulp of `a2G xpos inv t / π`, `0 ≤ t ≤ 2^-55`. -/
private theorem clampP (xpos inv : Bool) (himp : xpos = true → inv = true) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ 1 / 2 ^ 55) :
    Fin64 (a2pK (if xpos then d64 wPI2h else if inv then d64 wPI2h else d64 wPIh)) ∧
      |val (a2pK (if xpos then d64 wPI2h else if inv then d64 wPI2h else d64 wPIh)) -
        a2G xpos inv t / Real.pi| ≤ ulp (a2G xpos inv t / Real.pi) := by
  have hpi := Real.pi_gt_three
  have htp : t / Real.pi ≤ t / 3 := div_le_div_of_nonneg_left h0 (by norm_num) hpi.le
  have htp0 : 0 ≤ t / Real.pi := div_nonneg h0 Real.pi_pos.le
  obtain ⟨fh, vh⟩ := half64
  obtain ⟨f1, v1⟩ := wOne64_spec
  have e2 : (Real.pi / 2 - t) / Real.pi = 1 / 2 - t / Real.pi := by field_simp
  have e3 : (Real.pi / 2 + t) / Real.pi = 1 / 2 + t / Real.pi := by field_simp
  have e4 : (Real.pi - t) / Real.pi = 1 - t / Real.pi := by field_simp
  unfold a2G
  cases xpos <;> cases inv
  · simp only [Bool.false_eq_true, ite_false, a2pK_pi]
    refine ⟨f1, ?_⟩
    rw [v1, e4]
    have hu := ulp_ge (1 - t / Real.pi)
    rw [abs_of_pos (by linarith only [htp, h1])] at hu
    rw [show (1 : ℝ) - (1 - t / Real.pi) = t / Real.pi by ring, abs_of_nonneg htp0]
    have : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
    rw [this] at hu; linarith only [hu, htp, h1]
  · simp only [Bool.false_eq_true, ite_false, ite_true, a2pK_pi2]
    refine ⟨fh, ?_⟩
    rw [vh, e3]
    have hu := ulp_ge (1 / 2 + t / Real.pi)
    rw [abs_of_pos (by linarith only [htp0])] at hu
    rw [show (1 / 2 : ℝ) - (1 / 2 + t / Real.pi) = -(t / Real.pi) by ring, abs_neg,
      abs_of_nonneg htp0]
    have : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
    rw [this] at hu; linarith only [hu, htp, h1]
  · exact absurd (himp rfl) (by simp)
  · simp only [ite_true, a2pK_pi2]
    refine ⟨fh, ?_⟩
    rw [vh, e2]
    have hu := ulp_ge (1 / 2 - t / Real.pi)
    rw [abs_of_pos (by linarith only [htp, h1])] at hu
    rw [show (1 / 2 : ℝ) - (1 / 2 - t / Real.pi) = t / Real.pi by ring, abs_of_nonneg htp0]
    have : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
    rw [this] at hu; linarith only [hu, htp, h1]

/-- The tail's `T = a2G xpos inv (arctan Q)` on `2^-55 < Q ≤ 1` lies in `[2^-60, 7/2]`. -/
private theorem tail_T (xpos inv : Bool) {Q : ℝ} (h0 : 1 / 2 ^ 55 < Q) (h1 : Q ≤ 1) :
    1 / 2 ^ 60 ≤ a2G xpos inv (Real.arctan Q) ∧ a2G xpos inv (Real.arctan Q) ≤ 7 / 2 := by
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d2
  have hq := atan_tiny100 (Q := 1 / 2 ^ 55) (by norm_num) (le_refl _)
  have hm : Real.arctan (1 / 2 ^ 55) ≤ Real.arctan Q := Real.arctan_strictMono.monotone h0.le
  have hup : Real.arctan Q ≤ 1 := (Real.arctan_le_self (by linarith only [h0])).trans h1
  have hlo : 1 / 2 ^ 56 ≤ Real.arctan Q := by
    have := (abs_le.1 hq).2
    have h0' : 0 ≤ Real.arctan (1 / 2 ^ 55) := Real.arctan_nonneg.2 (by norm_num)
    linarith only [this, hm, h0']
  unfold a2G
  cases xpos <;> cases inv <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
    constructor <;> linarith only [hlo, hup, hpi3, hpi4]

/-- **`atan2pi_p0` is faithful**, given the core's contract, with no axiom. -/
theorem atan2piP0_faith {W : A64CRWords} (hK : A64K2OK W) :
    Atan2piSpec64 (atan2pG (a2GenK a2pK (a2pTiny fm) (a2pTail fm W))) 0 := by
  refine ⟨fun y x hy hx hy0 hx0 => ?_, atan2pG_ends _⟩
  obtain ⟨a, b, xpos, inv, fa, fb, ha, hab, -, -, hF, hout⟩ :=
    a2Gen_cases a2pK (a2pTiny fm) (a2pTail fm W) hy hx hy0 hx0
  have hb : 0 < val b := ha.trans_le hab
  have hQ0 : 0 ≤ val a / val b := div_nonneg ha.le hb.le
  obtain ⟨r, fr, er, hg⟩ : ∃ r : Binary64, Fin64 r ∧
      |val r - a2F (val y) (val x) / Real.pi| ≤ ulp (a2F (val y) (val x) / Real.pi) ∧
      a2GenK a2pK (a2pTiny fm) (a2pTail fm W) (bits64 x) (bits64 x &&& 0x7fffffffffffffff#64)
        (bits64 y &&& 0x7fffffffffffffff#64) = r := by
    rw [hF]
    rcases hout with ⟨hxp, hinv, hQ, hbm, hr⟩ | ⟨himp, hQ, hr⟩ |
        ⟨A, B, fA, fB, hB1, hB2, hAB, hQ, hq, hr⟩
    · subst hxp hinv
      obtain ⟨f, e⟩ := a2pTiny_faith fm fa fb ha hbm hQ
      refine ⟨_, f, ?_, hr⟩
      simp only [a2G, ite_true, Bool.false_eq_true, ite_false]
      exact e
    · obtain ⟨f, e⟩ := clampP xpos inv himp (Real.arctan_nonneg.2 hQ0)
        ((Real.arctan_le_self hQ0).trans hQ)
      exact ⟨_, f, e, hr⟩
    · have hBp : 0 < val B := by linarith only [hB1]
      have hQ1 : val A / val B ≤ 1 := (div_le_one hBp).2 hAB
      obtain ⟨T0, T1⟩ := tail_T xpos inv hQ hQ1
      obtain ⟨f, e⟩ := Mathri.Atanpi.mulS_sum fm (a2Fast_zin hK fA fB hB1 hB2 hAB hQ.le xpos inv) T0 T1
      rw [mul_one_div, hq] at e
      exact ⟨_, f, e, hr⟩
  obtain ⟨f, e, hu⟩ := shellP_close _ hy hx hy0 hx0 fr hg er
  refine ⟨f, ?_⟩
  rw [zpow_zero, one_mul, hu]; exact e

end Mathri.Atanpi
