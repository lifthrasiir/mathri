/-
The general case of the binary64 `atan2pi_in` (`a2pGenIn` around the tiny branch `a2pTinyIn` and the
tail `a2pTail64In`) encloses `a2F/π` strictly on finite nonzero `y`, `x` (`a2pGenIn_enclX`, axiom
`Mathri.TMD.atan2pi_in_tmd`):

* `|y| = |x|`: `[1/4, 1/4]` or `[3/4, 3/4]`, the exact value (`a2F = π/4` or `3π/4`);
* otherwise, with `Mathri.Atan2.a2Gen_cases`: the tiny branch (`a2pTinyIn_enclX`; `x > 0` and
  `|y| < |x|`, inside the axiom's domain), the clamps (`a2pClampIn_enclX`: `1/2 ∓ t/π`, `1 - t/π`
  lie within `2^-56` of `1/2`, `1`, strictly inside their binades' adjacent pairs) and the tail
  (`a2pTail64In_enclX`, `Q > 2^-55`).
-/
module

public import Mathri.Atanpi.F64.IN.Atan2Shell
public import Mathri.Atanpi.F64.IN.Atan2TinySpec
public import Mathri.Atanpi.F64.IN.Atan2TailSpec
public import Mathri.Atan2.F64.Gen
import Mathri.Atanpi.F64.IN.TMD
import Mathri.Atan2.F64.Spec
import Mathri.Atan2.F64.Word
import Mathri.Atan2.F64.IN.TinyGrid
import Mathri.F64.Sign
import Mathri.F64.EndsX
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Atanpi

variable {fm : Bool}

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Atan (A64CRWords A64K2OK a64Pool wPI2h wPIh)
open Mathri.Atan2 (A2AccData A2AccInst A2LinOK a2WordF a2AccM a2G a2F a2GenK a2Gen_cases a2F_nonneg
  atan2R_sgn64 w64_abs w64_le_of_val)

set_option exponentiation.threshold 2000

/-! ## Words -/

/-- **Equal magnitude words** are equal magnitudes, and conversely, on finite nonzero values. -/
theorem absW_eq_iff {y x : Binary64} (hy : Fin64 y) (hx : Fin64 x) (hy0 : val y ≠ 0) (hx0 : val x ≠ 0) :
    (bits64 x &&& 0x7fffffffffffffff#64) = (bits64 y &&& 0x7fffffffffffffff#64) ↔ |val y| = |val x| := by
  obtain ⟨fX, tX, vX⟩ := w64_abs hx
  obtain ⟨fY, tY, vY⟩ := w64_abs hy
  have ex := sp64_absW x
  have ey := sp64_absW y
  constructor
  · intro h
    have h' : ExecFloat.Binary.toNatBits x % 2 ^ 63 = ExecFloat.Binary.toNatBits y % 2 ^ 63 := by
      rw [← ex, ← ey]; exact congrArg BitVec.toNat h
    rw [← vX, ← vY, h']
  · intro h
    apply BitVec.eq_of_toNat_eq
    show (absW x).toNat = (absW y).toNat
    rw [ex, ey]
    have px : 0 < val (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63)) := by rw [vX]; exact abs_pos.2 hx0
    have py : 0 < val (d64 (ExecFloat.Binary.toNatBits y % 2 ^ 63)) := by rw [vY]; exact abs_pos.2 hy0
    have l1 := w64_le_of_val (b := d64 (ExecFloat.Binary.toNatBits y % 2 ^ 63)) fX px
      (by rw [vX, vY, h])
    have l2 := w64_le_of_val (b := d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63)) fY py
      (by rw [vX, vY, h])
    rw [tX, tY] at l1 l2
    omega

/-- The `x`-sign of a finite nonzero `x`. -/
theorem a2pXp_iff {x : Binary64} (hx : Fin64 x) (hx0 : val x ≠ 0) : a2pXp (bits64 x) = true ↔ 0 < val x := by
  obtain ⟨s0, s1, -, -⟩ := val_word_sign x hx
  have e : (0x8000000000000000#64 : BitVec 64).toNat = 2 ^ 63 := rfl
  simp only [a2pXp, decide_eq_true_eq, sp64_bits, e]
  constructor
  · intro h; exact lt_of_le_of_ne (s0 h) (Ne.symm hx0)
  · intro h; by_contra hc; linarith only [s1 (by omega), h]

/-! ## The axiom on `a2F/π` -/

/-- **The axiom's gap**, on the magnitude `a2F/π`. -/
theorem tmdIn_P {y x : Binary64} (hy : Fin64 y) (hx : Fin64 x) (hy0 : val y ≠ 0) (hx0 : val x ≠ 0)
    (hne : |val y| ≠ |val x|)
    (hc : 1 / 2 ^ 55 ≤ min |val y| |val x| / max |val y| |val x| ∨ (0 < val x ∧ |val y| < |val x|)) :
    ∀ z : Binary64, Fin64 z →
      a2F (val y) (val x) / Real.pi / 2 ^ 224 < |val z - a2F (val y) (val x) / Real.pi| := by
  intro z hz
  have h0 : 0 ≤ a2F (val y) (val x) / Real.pi := div_nonneg (a2F_nonneg _ _) Real.pi_pos.le
  have hs := atan2R_sgn64 hy hy0 hx0
  split_ifs at hs with hp
  · have h := Mathri.TMD.atan2pi_in_tmd y x hy hx hy0 hx0 hne hc z hz
    rwa [hs, one_mul, abs_of_nonneg h0] at h
  · have h := Mathri.TMD.atan2pi_in_tmd y x hy hx hy0 hx0 hne hc (-z) (neg_fin hz)
    rw [hs, val_neg hz, neg_one_mul, neg_div, abs_neg, abs_of_nonneg h0,
      show -val z - -(a2F (val y) (val x) / Real.pi) = -(val z - a2F (val y) (val x) / Real.pi) by ring,
      abs_neg] at h
    exact h

/-! ## The clamps -/

set_option maxRecDepth 8000 in
private theorem clamp_vals :
    val (d64 wHalfM64) = 1 / 2 - 1 / 2 ^ 54 ∧ val (d64 wHalf64) = 1 / 2 ∧
      val (d64 wHalfP64) = 1 / 2 + 1 / 2 ^ 53 ∧ val (d64 wOneM64) = 1 - 1 / 2 ^ 53 ∧
      val (d64 wOne64) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := (of_decodes (w := wHalfM64) (q := 1 / 2 - 1 / 2 ^ 54) (by decide +kernel)).2
    rw [this]; push_cast; ring
  · have := (of_decodes (w := wHalf64) (q := 1 / 2) (by decide +kernel)).2
    rw [this]; push_cast; ring
  · have := (of_decodes (w := wHalfP64) (q := 1 / 2 + 1 / 2 ^ 53) (by decide +kernel)).2
    rw [this]; push_cast; ring
  · have := (of_decodes (w := wOneM64) (q := 1 - 1 / 2 ^ 53) (by decide +kernel)).2
    rw [this]; push_cast; ring
  · exact wOne64_spec.2

/-- **The clamps enclose strictly**: `[pred(1/2), 1/2]`, `[1/2, succ(1/2)]`, `[pred 1, 1]` around
`(π/2 - t)/π`, `(π/2 + t)/π`, `(π - t)/π` for `0 < t ≤ 2^-55`. -/
theorem a2pClampIn_enclX (xpos inv : Bool) (himp : xpos = true → inv = true) {t : ℝ}
    (h0 : 0 < t) (h1 : t ≤ 1 / 2 ^ 55) :
    EnclX (a2pClampIn (if xpos then d64 wPI2h else if inv then d64 wPI2h else d64 wPIh) xpos).1
      (a2pClampIn (if xpos then d64 wPI2h else if inv then d64 wPI2h else d64 wPIh) xpos).2
      (a2G xpos inv t / Real.pi) := by
  have hpi := Real.pi_gt_three
  have htp : t / Real.pi ≤ t / 3 := div_le_div_of_nonneg_left h0.le (by norm_num) hpi.le
  have htp0 : 0 < t / Real.pi := div_pos h0 Real.pi_pos
  have hu : t / Real.pi < 1 / 2 ^ 56 := by linarith only [htp, h1]
  obtain ⟨vHm, vH, vHp, vOm, vO⟩ := clamp_vals
  have e2 : (Real.pi / 2 - t) / Real.pi = 1 / 2 - t / Real.pi := by field_simp
  have e3 : (Real.pi / 2 + t) / Real.pi = 1 / 2 + t / Real.pi := by field_simp
  have e4 : (Real.pi - t) / Real.pi = 1 - t / Real.pi := by field_simp
  have n1 : wHalf64 = wHalfM64 + 1 := by unfold wHalf64 wHalfM64; norm_num
  have n2 : wHalfP64 = wHalf64 + 1 := by unfold wHalf64 wHalfP64; norm_num
  have n3 : wOne64 = wOneM64 + 1 := by unfold wOne64 wOneM64; norm_num
  unfold a2G
  cases xpos <;> cases inv
  · simp only [Bool.false_eq_true, ite_false, a2pClampIn_pi]
    rw [e4, n3]
    rw [n3] at vO
    exact Mathri.Atan2.encl_adj (by unfold wOneM64; norm_num) (by rw [vOm]; linarith only [hu])
      (by rw [vO]; linarith only [htp0])
  · simp only [Bool.false_eq_true, ite_false, ite_true, a2pClampIn_pi2]
    rw [e3, n2]
    rw [n2] at vHp
    exact Mathri.Atan2.encl_adj (by unfold wHalf64; norm_num) (by rw [vH]; linarith only [htp0])
      (by rw [vHp]; linarith only [hu])
  · exact absurd (himp rfl) (by simp)
  · simp only [ite_true, a2pClampIn_pi2]
    rw [e2, n1]
    rw [n1] at vH
    exact Mathri.Atan2.encl_adj (by unfold wHalfM64; norm_num) (by rw [vHm]; linarith only [hu])
      (by rw [vH]; linarith only [htp0])

/-! ## `|y| = |x|` -/

set_option maxRecDepth 8000 in
/-- **`[1/4, 1/4]`, `[3/4, 3/4]` at `|y| = |x|`**. -/
theorem a2pEq_enclX {y x : Binary64} (hx : Fin64 x) (hx0 : val x ≠ 0) (he : |val y| = |val x|) :
    EnclX (if (bits64 x).toNat < (0x8000000000000000#64).toNat then (d64 wQ64, d64 wQ64)
        else (d64 wQ3_64, d64 wQ3_64)).1
      (if (bits64 x).toNat < (0x8000000000000000#64).toNat then (d64 wQ64, d64 wQ64)
        else (d64 wQ3_64, d64 wQ3_64)).2 (a2F (val y) (val x) / Real.pi) := by
  have hX := a2pXp_iff hx hx0
  simp only [a2pXp, decide_eq_true_eq] at hX
  have h1 : |val y| / |val x| = 1 := by rw [he]; exact div_self (abs_pos.2 hx0).ne'
  unfold a2F
  rw [h1, Real.arctan_one]
  by_cases hs : (bits64 x).toNat < (0x8000000000000000#64).toNat
  · rw [ite_eq_left hs, ite_eq_left (hX.1 hs)]
    obtain ⟨f, v⟩ := of_decodes (w := wQ64) (q := 1 / 4) (by decide +kernel)
    have e : Real.pi / 4 / Real.pi = val (d64 wQ64) := by
      rw [v]; field_simp; norm_num
    rw [e]; exact enclX_self f
  · rw [ite_eq_right hs, ite_eq_right (fun h => hs (hX.2 h))]
    obtain ⟨f, v⟩ := of_decodes (w := wQ3_64) (q := 3 / 4) (by decide +kernel)
    have e : (Real.pi - Real.pi / 4) / Real.pi = val (d64 wQ3_64) := by
      rw [v]; field_simp; norm_num
    rw [e]; exact enclX_self f

/-! ## The general case -/

section
variable {W : A64CRWords} (hK : A64K2OK W) {D : A2AccData} (hI : A2AccInst D) (hL : A2LinOK D = true)
include hK hI hL

/-- **The general case of `atan2pi_in`** on finite nonzero `y`, `x`: strict ends around `a2F/π`. -/
theorem a2pGenIn_enclX {y x : Binary64} (hy : Fin64 y) (hx : Fin64 x) (hy0 : val y ≠ 0)
    (hx0 : val x ≠ 0) :
    EnclX (a2pGenIn (a2pTinyIn fm (a2WordF a64Pool (a2tWIR gTOutIn D)))
        (a2pTail64In fm W (a2AccM (a2WordF a64Pool (a2pAccInWIR D))))
        (bits64 x) (bits64 x &&& 0x7fffffffffffffff#64) (bits64 y &&& 0x7fffffffffffffff#64)).1
      (a2pGenIn (a2pTinyIn fm (a2WordF a64Pool (a2tWIR gTOutIn D)))
        (a2pTail64In fm W (a2AccM (a2WordF a64Pool (a2pAccInWIR D))))
        (bits64 x) (bits64 x &&& 0x7fffffffffffffff#64) (bits64 y &&& 0x7fffffffffffffff#64)).2
      (a2F (val y) (val x) / Real.pi) := by
  set tnF := a2pTinyIn fm (a2WordF a64Pool (a2tWIR gTOutIn D))
  set tF := a2pTail64In fm W (a2AccM (a2WordF a64Pool (a2pAccInWIR D)))
  have hiff := absW_eq_iff hy hx hy0 hx0
  unfold a2pGenIn
  by_cases he : (bits64 x &&& 0x7fffffffffffffff#64) = (bits64 y &&& 0x7fffffffffffffff#64)
  · rw [ite_eq_left he]
    exact a2pEq_enclX hx hx0 (hiff.1 he)
  rw [ite_eq_right he]
  have hne : |val y| ≠ |val x| := fun h => he (hiff.2 h)
  obtain ⟨a, b, xpos, inv, fa, fb, ha, hab, hxp, hQm, hF, hout⟩ :=
    a2Gen_cases a2pClampIn (fun a b (_ : Bool) => tnF a b) (fun A B xp iv (_ : Bool) => tF A B xp iv)
      hy hx hy0 hx0
  have hX : a2pXp (bits64 x) = xpos := Bool.eq_iff_iff.2 ((a2pXp_iff hx hx0).trans hxp.symm)
  rw [hX]
  rw [hF]
  have hb : 0 < val b := ha.trans_le hab
  have hQ0 : 0 < val a / val b := div_pos ha hb
  rcases hout with ⟨rfl, rfl, hQ, hb967, hr⟩ | ⟨himp, hQ, hr⟩ |
      ⟨A, B, fA, fB, hB1, hB2, hAB, hQ, hq, hr⟩
  · rw [hr]
    have eG : a2G true false (Real.arctan (val a / val b)) = Real.arctan (val a / val b) := by
      simp [a2G]
    rw [eG]
    refine a2pTinyIn_enclX a64Pool hI hL fm fa fb ha hb967 hQ fun z fz => ?_
    have hx0' : 0 < val x := hxp.1 rfl
    have hlt : |val y| < |val x| := by
      have h2 : a2F (val y) (val x) = Real.arctan (|val y| / |val x|) := by
        unfold a2F; rw [ite_eq_left hx0']
      rw [h2, eG] at hF
      have h3 := Real.arctan_injective hF
      have h4 : |val y| / |val x| < 1 := by
        rw [h3]; exact lt_of_le_of_lt hQ (by norm_num)
      rwa [div_lt_one (abs_pos.2 hx0)] at h4
    have hT := tmdIn_P hy hx hy0 hx0 hne (.inr ⟨hx0', hlt⟩) z fz
    rw [hF, eG] at hT
    have hA0 : 0 ≤ Real.arctan (val a / val b) / Real.pi :=
      div_nonneg (Real.arctan_nonneg.2 hQ0.le) Real.pi_pos.le
    rwa [abs_of_nonneg hA0]
  · rw [hr]
    exact a2pClampIn_enclX xpos inv himp (Real.arctan_pos.2 hQ0)
      ((Real.arctan_le_self hQ0.le).trans hQ)
  · rw [hr]
    dsimp only
    rw [← hq]
    have hG0 : 0 ≤ a2G xpos inv (Real.arctan (val A / val B)) / Real.pi := by
      rw [hq, ← hF]; exact div_nonneg (a2F_nonneg _ _) Real.pi_pos.le
    refine a2pTail64In_enclX hI hL hK fA fB hB1 hB2 hAB hQ.le xpos inv fun z fz => ?_
    have hT := tmdIn_P hy hx hy0 hx0 hne (.inl (by rw [← hQm, ← hq]; exact hQ.le)) z fz
    rw [hF, ← hq] at hT
    rwa [abs_of_nonneg hG0]

end

end Mathri.Atanpi
