/-
`mathri_atanf_cr` (docs/atanf.md, "Rows"): one polynomial for each cell of `2^-5 ≤ |x| < 4`, a multiple
of `x` below `2^-12` and a constant from `2^26` on (`Mathri.Atan.Row.ir`), in the caller's rounding mode;
the CellPoly program (`Mathri.Atan.F32.CR.CellPoly.Gen`) elsewhere, called as a cold function. Correctly
rounded in every rounding mode under `Mathri.TMD.atanf_cell` (`spec`).
-/
module

public import Mathri.Atan.F32.CR.Row.Rows
public import Mathri.Atan.F32.CR.CellPoly.Gen
import Mathri.Atanpi.F32.CR.Odd
import Mathri.F32.Bits
import Mathri.F32.Class
import Mathri.F32.CellNeg
import Mathri.F32.Cmp
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atan.F32.CR.Row.Gen

open Mathri.IR Mathri.Atan Mathri.Atan.Row Mathri.F64 FloatLib.Floats
open Mathri.F32 (wordOf)

/-- `x·(1 - 2^-26)` below `2^-12`, `±RN(π/2)` from `2^26` on. -/
def E : Ends := ⟨0x39800000#32, 0x4c800000#32, wACPTiny, wACPPi2⟩

/-- The program with the slow path `g`. -/
def fnOn (name cold : String) (g : Fn1) : Fn1 := ⟨name, ir Data.T E (g.cold cold (v# 1))⟩

theorem fnOn_runM (m : Mode) (name cold : String) (g : Fn1) (x : Binary32) :
    (fnOn name cold g).runM m x = model m Data.T E (g.runM m) x :=
  ir_evalM m (by decide +kernel) E _ _ (fun _ _ => rfl) x

/-- `mathri_atanf_cr`. -/
def fn : Fn1 := fnOn "mathri_atanf_cr" "atanf_cr_slow" CellPoly.Gen.fn

/-- What is left to the slow path: not finite, or between the ends. -/
theorem mid (x : Binary32) : Mid E (wordOf x &&& 0x7fffffff#32) ↔
    0x39800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x4c800000 ∨
      0x7f800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 := mid_iff (by decide) x

/-- Below `2^-12` the program is the one it calls elsewhere. -/
private theorem tiny (m : Mode) {x : Binary32} (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39800000) :
    outerF m E x = CellPoly.Gen.fn.runM m x := by
  have hl : (wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat := by rw [F32.ax_toNat]; exact h
  unfold CellPoly.Gen.fn
  rw [acpFn_runM m _ CellPoly.Gen.hashOK]
  unfold acpF outerF
  dsimp only
  rw [ite_eq_left hl, ite_eq_left (show (wordOf x &&& 0x7fffffff#32).toNat < E.lo.toNat from hl)]
  rfl

/-- From `2^26` on, `arctan|x|` is in the cell of `π/2`. -/
private theorem huge (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (h : 0x4c800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) :
    F32.IsRound m (Real.arctan (F32.val x)) (outerF m E x) := by
  have hl : ¬ (wordOf x &&& 0x7fffffff#32).toNat < E.lo.toNat := by
    rw [F32.ax_toNat]; exact not_lt.2 (le_trans (by decide) h)
  unfold outerF
  rw [ite_eq_right hl]
  have hA : (2 : ℝ) ^ 26 ≤ |F32.val x| := by
    have c := F32.word_cmp32 hx (c := 0x4c800000) (by norm_num)
    have cv : F32.wordAbs32 0x4c800000 = 2 ^ 26 := by unfold F32.wordAbs32; norm_num
    rw [cv] at c
    rcases Nat.lt_or_ge 0x4c800000 (ExecFloat.Binary.toNatBits x % 2 ^ 31) with h' | h'
    · exact (c.2.2 h').le
    · exact (c.2.1 (by omega)).ge
  have ha0 : 0 < |F32.val x| := lt_of_lt_of_le (by norm_num) hA
  have hx0 : F32.val x ≠ 0 := abs_pos.1 ha0
  have ab : |Real.arctan (F32.val x)| = Real.arctan |F32.val x| := by
    rcases le_or_gt 0 (F32.val x) with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.arctan_nonneg.2 h)]
    · rw [abs_of_neg h, abs_of_neg (Real.arctan_lt_zero.2 h), Real.arctan_neg]
  have e := Real.arctan_inv_of_pos ha0
  have hi : Real.arctan |F32.val x|⁻¹ ≤ 1 / 2 ^ 26 := by
    have h1 := Mathri.Real.abs_arctan_le |F32.val x|⁻¹
    rw [abs_of_pos (inv_pos.2 ha0)] at h1
    refine ((le_abs_self _).trans h1).trans ?_
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hA
  have h1 := Real.arctan_lt_pi_div_two |F32.val x|
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  obtain ⟨f, v⟩ := acpPi2_val
  have hz0 : 0 < val (f64w wACPPi2) := by rw [v]; norm_num
  have hw : wordOf x = BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) := rfl
  obtain ⟨sf, sabs, ssg, -, -⟩ := Mathri.Atanpi.sgn_spec (F32.bits32_lt x) f hz0
  rw [← hw] at sf sabs ssg
  have g1 : F32.g25 2140282805 = 26353589 / 16777216 := by
    rw [← CellPoly.g25Q_eq]; norm_num [CellPoly.g25Q]
  have g2 : F32.g25 (2140282805 + 1) = 13176795 / 8388608 := by
    rw [← CellPoly.g25Q_eq]; norm_num [CellPoly.g25Q]
  have sg : Real.arctan (F32.val x) < 0 ↔ 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x := by
    have hsg := F32.val_word_sign x hx
    rw [Real.arctan_lt_zero]
    constructor
    · intro hl; by_contra hc; have := hsg.1 (by omega); linarith only [this, hl]
    · intro hc; exact lt_of_le_of_ne (hsg.2.1 hc) hx0
  refine F32.isRound_of_cell_signed m 2140282805 sf ?_ (ssg.trans sg.symm) ?_ ?_ ?_ ?_ ?_
  · intro e; rw [show val (acpSgn (wordOf x) (f64w wACPPi2)) = 0 from e, abs_zero] at sabs
    linarith only [sabs, hz0]
  · rw [sabs, v, F32.maxR, F32.posMax_eq]; norm_num
  · rw [sabs, v, g1]; norm_num
  · rw [sabs, v, g2]; norm_num
  · rw [ab, g1]
    norm_num at hi p1 ⊢
    linarith only [e, hi, p1]
  · rw [ab, g2]; linarith only [h1, p2]

private theorem fast (m : Mode) (f : Binary32 → Binary32) {x : Binary32} (hx : F32.Fin32 x)
    (hw0 : 0x3d000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (hw1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x40800000) :
    F32.IsRound m (Real.arctan (F32.val x)) (model m Data.T E f x) := by
  have h := model_isRound m (T := Data.T) (E := E) (κ := 1) one_pos f hx (fun w hw => by
    rw [hw] at hw0 hw1
    refine inCell_of_near m rows (by norm_num) (by norm_num) (by norm_num) le_rfl near hw0 hw1 ?_
    obtain ⟨f, v, b⟩ := abs32_word hw0 hw1
    have h2 : 1 / 2 ^ 12 ≤ F32.val (ExecFloat.Binary.ofNatBits w : Binary32) := by
      rw [v]; exact le_trans (by norm_num) (abs32_ge hw0)
    have := Mathri.TMD.atanf_cell _ f h2
    rw [b] at this
    unfold Mathri.TMD.atanfCellB at this
    rw [v] at this
    simp only [one_mul]
    exact this) hw0 hw1
  rwa [one_mul] at h

/-- **Correctly rounded in every rounding mode**, under `Mathri.TMD.atanf_cell`. -/
theorem spec (m : Mode) : AtanSpec32RM m (fn.runM m) := by
  rw [show fn.runM m = model m Data.T E (CellPoly.Gen.fn.runM m) from funext (fnOn_runM m _ _ _)]
  obtain ⟨s1, s2, s3, s4, s5⟩ := CellPoly.Gen.spec m
  refine ⟨fun x hx h0 => ?_, fun x hx h0 => ?_, fun x hx => ?_, ?_, ?_⟩
  · by_cases h : 0x3d000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x40800000
    · exact fast m _ hx h.1 h.2
    by_cases hm : Mid E (wordOf x &&& 0x7fffffff#32)
    · rw [model_slow _ _ _ h hm]; exact s1 x hx h0
    rw [model_ends _ _ _ h hm]
    rw [mid] at hm
    rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x % 2 ^ 31) 0x39800000 with ht | ht
    · rw [tiny m ht]; exact s1 x hx h0
    · exact huge m hx (by omega)
  · have hw := F32.word_zero hx h0
    rw [model_ends _ _ _ (by omega) (by rw [mid]; omega), tiny m (by omega)]; exact s2 x hx h0
  · have hn := F32.nan_ax hx
    rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
    rw [model_slow _ _ _ (by omega) (by rw [mid]; omega)]; exact s3 x hx
  · rw [model_slow _ _ _ (by decide) (by decide)]; exact s4
  · rw [model_slow _ _ _ (by decide) (by decide)]; exact s5

/-- `mathri_atanf_cr` in round-to-nearest, as the family promises (`Mathri.Atan.atanf`). -/
def cr : CertifiedAtanfCR where
  fn := fn
  theorem_ := "Mathri.Atan.F32.CR.Row.Gen.cr"
  sound := by
    have e : fn.runM .nearest = fn.run := funext fn.runM_nearest
    refine atanSpec32CR_of_RM (e ▸ spec .nearest) ?_ ?_
    · rw [← e, fn, fnOn_runM, model_slow _ _ _ (by decide) (by decide), CellPoly.Gen.fn.runM_nearest]
      exact CellPoly.Gen.cr.sound.2.2.1
    · rw [← e, fn, fnOn_runM, model_slow _ _ _ (by decide) (by decide), CellPoly.Gen.fn.runM_nearest]
      exact CellPoly.Gen.cr.sound.2.2.2.1

end Mathri.Atan.F32.CR.Row.Gen
