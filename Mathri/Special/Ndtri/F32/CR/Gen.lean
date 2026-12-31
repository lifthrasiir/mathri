/-
`mathri_ndtrif_cr` and `mathri_ndtrif_in` (docs/erfinv.md): the binary32 `Φ⁻¹`, correctly rounded, and
its interval version, under `Mathri.TMD.ndtrif_cell`: the binary32 kernel of `Mathri.Special.Erfinv.F32.Row`, with
FMA or without, and for the ties and the arguments that it leaves out the exceptions and the binary64
`mathri_ndtri_p3` (`Mathri.Special.Erfinv.F32.Cell`).
-/
module

public import Mathri.Special.Erfinv.F32.Cell
public import Mathri.Special.Ndtri.F32.CR.TMD
public import Mathri.Special.Ndtri.F32.CR.Data
public import Mathri.Special.Ndtri.F32.P0.Gen
public import Mathri.Special.Erfinv.F32.Row.Fn
public import Mathri.Special.Erfinv.F32.Row.Data
import Mathri.Special.Erfinv.F32.Row.Spec
import Mathri.Special.Erfinv.F32.Row.Cert
import Mathri.F32.Word
import Mathri.F32.Sign
import Mathri.F32.Cmp
import Mathri.F32.Grid
import Mathri.F32.Decode
import Mathri.F32.EndsX
import Mathri.F32.Bits
import Mathri.F32.Dual

@[expose] public section

namespace Mathri.Special.Ndtri.F32.CR.Gen

open Mathri.IR Mathri.Special.Erfinv Mathri.Special.Erfinv.F32 Mathri.Special.Erfinv.F32.Row
open Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Numerics
open Mathri.Special.Ndtri.F32.CR.Data (X H)

set_option exponentiation.threshold 2000

/-- The words of the domain but `(1 / 2)`. -/
def dom (w : ℕ) : Bool := decide (0 < w) && decide (w < 0x3f800000) && decide (w ≠ 0x3f000000)

private theorem wa_c : F32.wordAbs32 0x3f800000 = 1 := by unfold F32.wordAbs32; norm_num
private theorem wa_z : F32.wordAbs32 0x3f000000 = (1 / 2) := by unfold F32.wordAbs32; norm_num

private theorem pos_word {x : Binary32} (fx : F32.Fin32 x) (h : 0 < F32.val x) :
    ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
  by_contra k; linarith only [(F32.val_word_sign x fx).2.1 (by omega), h]

/-- The word of a positive `x` against a normal one `w` of value `v`. -/
private theorem cmp {x : Binary32} (fx : F32.Fin32 x) (h : 0 < F32.val x) {w : ℕ} {v : ℝ}
    (hw : 2 ^ 23 ≤ w) (hv : F32.wordAbs32 w = v) :
    (ExecFloat.Binary.toNatBits x < w ↔ F32.val x < v) ∧ (ExecFloat.Binary.toNatBits x = w ↔ F32.val x = v) := by
  obtain ⟨a, b, c⟩ := F32.word_cmp32 fx hw
  rw [Nat.mod_eq_of_lt (pos_word fx h), abs_of_pos h, hv] at a b c
  constructor <;> constructor
  · exact a
  · intro k
    rcases lt_trichotomy (ExecFloat.Binary.toNatBits x) w with l | l | l
    · exact l
    · linarith only [b l, k]
    · linarith only [c l, k]
  · exact b
  · intro k
    rcases lt_trichotomy (ExecFloat.Binary.toNatBits x) w with l | l | l
    · linarith only [a l, k]
    · exact l
    · linarith only [c l, k]

theorem dom_mid {x : Binary32} (fx : F32.Fin32 x) (h : F32.val x = (1 / 2)) :
    dom (ExecFloat.Binary.toNatBits x) = false := by
  rw [((cmp fx (by rw [h]; norm_num) (by norm_num) wa_z).2).2 h]; rfl

theorem dom_low {x : Binary32} (fx : F32.Fin32 x) (h : F32.val x ≤ 0) :
    dom (ExecFloat.Binary.toNatBits x) = false := by
  rw [← Bool.not_eq_true]
  intro hd
  simp only [dom, Bool.and_eq_true, decide_eq_true_eq] at hd
  obtain ⟨s1, -, s3, -⟩ := F32.val_word_sign x fx
  have a := s1 (by omega)
  exact s3 (by omega) (le_antisymm h a)

theorem dom_high {x : Binary32} (fx : F32.Fin32 x) (h : 1 ≤ F32.val x) :
    dom (ExecFloat.Binary.toNatBits x) = false := by
  rw [← Bool.not_eq_true]
  intro hd
  simp only [dom, Bool.and_eq_true, decide_eq_true_eq] at hd
  have := (cmp fx (by linarith only [h]) (by norm_num) wa_c).1.1 hd.1.2
  linarith only [this, h]

theorem dom_true {x : Binary32} (fx : F32.Fin32 x) (h0 : 0 < F32.val x) (h1 : F32.val x < 1)
    (hz : F32.val x ≠ (1 / 2)) : dom (ExecFloat.Binary.toNatBits x) = true := by
  have a : ExecFloat.Binary.toNatBits x ≠ 0 := fun k => h0.ne' ((F32.val_word_sign x fx).2.2.2 (by rw [k]; norm_num))
  simp only [dom, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨by omega, (cmp fx h0 (by norm_num) wa_c).1.2 h1⟩,
    fun k => hz ((cmp fx h0 (by norm_num) wa_z).2.1 k)⟩

/-- The sign of the result. -/
def sg (w : ℕ) : Bool := decide (w < 0x3f000000)

set_option maxRecDepth 100000 in
theorem exc : excOK sg X TMD.ndtrifCellNear = true := by decide +kernel

/-- The result is not near zero: `2x` is not near `1`. -/
theorem ge_min {x : Binary32} (fx : F32.Fin32 x) (h0 : 0 < F32.val x) (h1 : F32.val x < 1)
    (hz : F32.val x ≠ (1 / 2)) : 1 / 2 ^ 30 ≤ |ndtri (F32.val x)| := by
  have h2 : |2 * F32.val x - 1| < 1 := by rw [abs_lt]; constructor <;> linarith only [h0, h1]
  have h3 : 1 / 2 ^ 24 ≤ |2 * F32.val x - 1| := by
    rcases le_total (1 / 4) (F32.val x) with h | h
    · obtain ⟨m, hm⟩ := F32.exists_int_of_le (F32.onGrid_val fx) (-2) (by
        rw [abs_of_pos h0]; norm_num; exact h)
      have e : 2 * F32.val x - 1 = ((m - 2 ^ 24 : ℤ) : ℝ) * (1 / 2 ^ 24) := by
        rw [hm]; push_cast; norm_num; ring
      have hm0 : m - 2 ^ 24 ≠ 0 := by
        intro k
        rw [k] at e; push_cast at e
        exact hz (by linarith only [e])
      have h5 : (1 : ℝ) ≤ |((m - 2 ^ 24 : ℤ) : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hm0
      rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 24)]
      calc (1 : ℝ) / 2 ^ 24 = 1 * (1 / 2 ^ 24) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h5 (by positivity)
    · rw [abs_of_neg (by linarith only [h])]
      linarith only [h, (by norm_num : (1 : ℝ) / 2 ^ 24 ≤ 1 / 2)]
  have h4 := erfInv_ge h2
  have r1 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
  rw [Ndtri.F64.P3.Gen.ndtri_eq h0 h1, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have h5 := mul_le_mul r1 h4 (by positivity) (Real.sqrt_nonneg _)
  linarith only [h3, h5, (by norm_num : (1 : ℝ) / 2 ^ 30 ≤ 7 / 8 * (1 / 2 ^ 24))]

theorem cell {x : Binary32} (fx : F32.Fin32 x) (h0 : 0 < F32.val x) (h1 : F32.val x < 1)
    (hz : F32.val x ≠ (1 / 2)) :
    InCell (pickZ X (ExecFloat.Binary.toNatBits x) (Ndtri.F64.P3.Gen.F (extF x))) (ndtri (F32.val x)) := by
  obtain ⟨f1, v1⟩ := ext_spec fx
  have hb := Ndtri.F64.P3.Gen.ndtri_abs_le f1 (by rw [v1]; exact h0) (by rw [v1]; exact h1)
  have hmin := ge_min fx h0 h1 hz
  obtain ⟨fg, eg⟩ := Ndtri.F64.P3.Gen.F_err f1 (by rw [v1]; exact h0) (by rw [v1]; exact h1)
  rw [v1] at eg hb
  have hrel : |val (Ndtri.F64.P3.Gen.F (extF x)) - ndtri (F32.val x)| ≤ 1 / 2 ^ 50 * |ndtri (F32.val x)| := by
    have e1 : F64.η ≤ 1 / 2 ^ 100 := by
      rw [show (1 : ℝ) / 2 ^ 100 = 2 ^ (-100 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have e2 : F64.u = 1 / 2 ^ 53 := by norm_num
    generalize F64.η = t at eg e1
    generalize F64.u = U at eg e2
    rw [e2] at eg
    linarith only [eg, e1, hmin]
  refine inCell_main (D := fun v => 0 < v ∧ v < 1 ∧ v ≠ (1 / 2)) TMD.ndtrif_cell exc fx ⟨h0, h1, hz⟩
    (abs_pos.1 (lt_of_lt_of_le (by positivity) hmin)) (hb.trans (by norm_num)) ?_ fg hrel
  have hc := cmp fx h0 (by norm_num) wa_z
  simp only [sg, decide_eq_true_eq]
  rw [ndtri_neg_iff h0 h1]
  exact hc.1.symm

set_option maxRecDepth 100000 in
theorem hashOK : cpHashOK H X = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem excIn : (X.all fun p => decide (p.1 < 2 ^ 32) && dom p.1) = true := by decide +kernel

/-- The binary64 that the programs round. -/
def Z (x : Binary32) : Binary64 :=
  pickZ X (ExecFloat.Binary.toNatBits x) (Ndtri.F64.P3.Gen.F (extF x))

/-- Off `dom` it is that of `mathri_ndtrif_p0`. -/
theorem Z_off {x : Binary32} (h : dom (ExecFloat.Binary.toNatBits x) = false) :
    rndF (Z x) = P0.Gen.F x := by
  unfold Z; rw [pickZ_none excIn (F32.bits32_lt x) h]; rfl

theorem dom_nonfin {x : Binary32} (h : ¬ F32.Fin32 x) : dom (ExecFloat.Binary.toNatBits x) = false := by
  have h1 : ¬ ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 ≠ 255 := fun k => h ((F32.fin_iff_word x).2 k)
  have h2 := F32.bits32_lt x
  rw [← Bool.not_eq_true]
  intro hd
  simp only [dom, Bool.and_eq_true, decide_eq_true_eq] at hd
  omega

theorem dom_nan {x : Binary32} (h : ExecFloat.Binary.isNaN x = true) :
    dom (ExecFloat.Binary.toNatBits x) = false :=
  dom_nonfin fun hf => by
    have := Formats.BinaryInterchange.Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) h
    exact Bool.false_ne_true (this.symm.trans hf)

/-- The ends of `mathri_ndtrif_p0` are those of any function that agrees with it off `dom`. -/
theorem ends_congr {f : Binary32 → Binary32}
    (h : ∀ x : Binary32, dom (ExecFloat.Binary.toNatBits x) = false → f x = P0.Gen.F x) :
    NdtriEnds32 f := by
  obtain ⟨a, b, c, d, e, g, n⟩ := P0.Gen.F_ends
  refine ⟨fun x fx hx => ?_, fun x fx hx => ?_, fun x fx hx => ?_, fun x fx hx => ?_, ?_, ?_, fun x hx => ?_⟩
  · rw [h x (dom_mid fx hx)]; exact a x fx hx
  · rw [h x (dom_low fx hx.le)]; exact b x fx hx
  · rw [h x (dom_high fx hx.ge)]; exact c x fx hx
  · rw [h x (hx.elim (fun k => dom_low fx k.le) fun k => dom_high fx k.le)]; exact d x fx hx
  · rw [h _ (dom_nonfin (by decide))]; exact e
  · rw [h _ (dom_nonfin (by decide))]; exact g
  · rw [h x (dom_nan hx)]; exact n x hx

/-! ## The kernel in front -/

/-- The words that the kernel takes: the whole domain, the zero too. -/
def domK (w : ℕ) : Bool := decide (0 < w) && decide (w < 0x3f800000)

/-- The binary64 that the programs round: the kernel's off the ties, else `Z`. -/
def Zn (nf : Bool) : Binary32 → Binary64 := fnZ domK (ndtrF nf Erfinv.F32.Row.Data.T) Z

theorem Zn_cell (nf : Bool) {x : Binary32} (fx : F32.Fin32 x) (h0 : 0 < F32.val x) (h1 : F32.val x < 1)
    (hz : F32.val x ≠ (1 / 2)) : InCell (Zn nf x) (ndtri (F32.val x)) := by
  obtain ⟨f1, v1⟩ := ext_spec fx
  have hb := Ndtri.F64.P3.Gen.ndtri_abs_le f1 (by rw [v1]; exact h0) (by rw [v1]; exact h1)
  rw [v1] at hb
  refine fnZ_cell (fun _ => ?_) (Or.inl (le_trans ?_ (ge_min fx h0 h1 hz))) (hb.trans (by norm_num)) (cell fx h0 h1 hz)
  · obtain ⟨a, b⟩ := ndtrF_spec Erfinv.F32.Row.Cert.rows nf fx h0 h1 hz
    exact ⟨a, b.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))⟩
  · norm_num

set_option maxRecDepth 100000 in
/-- At the zero the kernel gives `±0`, a tie. -/
private theorem tie_mid : ∀ nf : Bool, tie (ndtrF nf Erfinv.F32.Row.Data.T (ExecFloat.Binary.ofNatBits 0x3f000000)) = true := by
  decide +kernel

/-- Off `dom` it is the binary64 program's. -/
theorem Zn_Z (nf : Bool) {x : Binary32} (h : dom (ExecFloat.Binary.toNatBits x) = false) : Zn nf x = Z x := by
  unfold Zn fnZ
  split_ifs with hd ht
  · rfl
  · refine absurd ?_ ht
    have hw : ExecFloat.Binary.toNatBits x = 0x3f000000 := by
      by_contra k
      rw [← Bool.not_eq_true] at h
      refine h ?_
      simp only [domK, dom, Bool.and_eq_true, decide_eq_true_eq] at hd ⊢
      exact ⟨hd, k⟩
    rw [← ExecFloat.Binary.ofNatBits_toNatBits x, hw]
    exact tie_mid nf
  · rfl

theorem Zn_off (nf : Bool) {x : Binary32} (h : dom (ExecFloat.Binary.toNatBits x) = false) :
    rndF (Zn nf x) = P0.Gen.F x := by
  rw [Zn_Z nf h]; exact Z_off h

/-- The test of `domK`. -/
def domKIR : Exp [.u32, .f32] .bool :=
  .ult (.isub (v# 0) (.word 1#32)) (.word 0x3f7fffff#32)

theorem domKIR_eval (x : Binary32) : domKIR.evalP pool
    (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) =
      domK (ExecFloat.Binary.toNatBits x) := by
  have hw := F32.bits32_lt x
  simp only [domKIR, domK, Exp.evalP, Env.get]
  rw [BitVec.toNat_sub, F32.word32_toNat, show (1#32 : BitVec 32).toNat = 1 from rfl,
    show (0x3f7fffff#32 : BitVec 32).toNat = 0x3f7fffff from rfl, ← Bool.decide_and]
  exact decide_eq_decide.2 (by omega)

/-- The term of `Zn`. -/
def ZnIR (nf : Bool) : Exp [.u32, .f32] .f64 :=
  fnZIR "ndtrif_slow" (slowBody "ndtrif_core" Ndtri.F64.P3.Gen.body H X) domKIR (ndtrIR nf Erfinv.F32.Row.Data.T)

theorem ZnIR_eval (nf : Bool) (x : Binary32) : (ZnIR nf).evalP pool
    (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) = Zn nf x :=
  fnZIR_eval (slowBody_eval (fun u => Ndtri.F64.P3.Gen.run_eq u) hashOK) domKIR_eval
    (fun x => ndtrIR_eval nf Erfinv.F32.Row.Data.T _ x) x

/-! ## `_cr` -/

/-- The program. -/
def fn (nf : Bool) : Fn1 := ⟨"mathri_ndtrif_cr", crZIR (ZnIR nf)⟩

theorem fn_run (nf : Bool) (x : Binary32) : (fn nf).run x = rndF (Zn nf x) :=
  crZIR_run (ZnIR_eval nf) _ x

/-- **`mathri_ndtrif_cr` is correctly rounded**, under `Mathri.TMD.ndtrif_cell`. -/
theorem spec (nf : Bool) : NdtriSpec32CR (fn nf).run := by
  refine ⟨fun x fx h0 h1 => ?_, ends_congr fun x h => (fn_run nf x).trans (Zn_off nf h)⟩
  rw [fn_run]
  by_cases hz : F32.val x = (1 / 2)
  · have hd := dom_mid fx hz
    have h := P0.Gen.F_ends.1 x fx hz
    rw [Zn_off nf hd, h, hz, ndtri_half]
    have hg : F32.OnGrid (0 : ℝ) := ⟨0, 0, by simp, by norm_num, by norm_num⟩
    exact by
      obtain ⟨f0, v0⟩ := F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
      rw [Rat.cast_zero] at v0
      exact ⟨f0, by rw [F32.roundAt_of_onGrid hg]; exact v0⟩
  · exact (Zn_cell nf fx h0 h1 hz).rn

/-- `mathri_ndtrif_cr`, with FMA or without (`nf`). -/
def cr (nf : Bool) : CertifiedNdtrifCR where
  fn := fn nf
  theorem_ := "Mathri.Special.Ndtri.F32.CR.Gen.cr"
  sound := spec nf

/-! ## `_in` -/

/-- The test of `dom`. -/
def domIR : Exp [.f64, .u32, .f32] .bool :=
  .ite (.eq (v# 1) (.word 0x3f000000#32)) (.bconst false)
    (.ult (.isub (v# 1) (.word 1#32)) (.word 0x3f7fffff#32))

theorem domIR_eval (v : Binary64) (x : Binary32) : domIR.evalP pool
    (.cons v (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil))) =
      dom (ExecFloat.Binary.toNatBits x) := by
  have hw := F32.bits32_lt x
  simp only [domIR, dom, Exp.evalP, Env.get]
  have he : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = 0x3f000000#32) ↔ ExecFloat.Binary.toNatBits x = 0x3f000000 := by
    rw [← BitVec.toNat_inj, F32.word32_toNat]; rfl
  rw [BitVec.toNat_sub, F32.word32_toNat, show (1#32 : BitVec 32).toNat = 1 from rfl]
  simp only [he, decide_eq_true_eq]
  by_cases hz : ExecFloat.Binary.toNatBits x = 0x3f000000
  · simp [hz]
  · rw [ite_eq_right hz]
    simp only [hz, ne_eq, not_false_eq_true, decide_true, Bool.and_true, ← Bool.decide_and]
    exact decide_eq_decide.2 (by simp only [BitVec.toNat_ofNat]; omega)

/-- The program, without FMA for every target. -/
def fnIn : Fn1I := ⟨"mathri_ndtrif_in", inZIR domIR (ZnIR true)⟩

theorem fnIn_run (x : Binary32) : fnIn.run x =
    if dom (ExecFloat.Binary.toNatBits x) = true then
      ((F32.tail2FM .nearest (Zn true x)).1, (F32.tail2FM .nearest (Zn true x)).2.1)
    else (P0.Gen.F x, P0.Gen.F x) := by
  unfold fnIn
  rw [inZIR_run (ZnIR_eval true) domIR_eval]
  cases h : dom (ExecFloat.Binary.toNatBits x) with
  | true => rfl
  | false => rw [ite_eq_right (by simp), ite_eq_right (by simp), Zn_off true h]

/-- **`mathri_ndtrif_in` encloses the result strictly**, under `Mathri.TMD.ndtrif_cell`. -/
theorem specIn : NdtriSpec32In fnIn.run := by
  refine ⟨fun x fx h0 h1 => ?_, ends_congr fun x h => ?_, ends_congr fun x h => ?_⟩
  · rw [fnIn_run]
    by_cases hz : F32.val x = (1 / 2)
    · have hd := dom_mid fx hz
      have h := P0.Gen.F_ends.1 x fx hz
      rw [hd, ite_eq_right (by simp), h, hz, ndtri_half]
      obtain ⟨f0, v0⟩ := F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
      rw [Rat.cast_zero] at v0
      have := F32.enclX_self f0
      rwa [v0] at this
    · rw [dom_true fx h0 h1 hz, ite_eq_left rfl]
      refine (Zn_cell true fx h0 h1 hz).ends (le_trans ?_ (ge_min fx h0 h1 hz))
      norm_num
  · rw [fnIn_run, h, ite_eq_right (by simp)]
  · rw [fnIn_run, h, ite_eq_right (by simp)]

/-- `mathri_ndtrif_in`. -/
def certifiedIn : CertifiedNdtrifIn where
  fn := fnIn
  theorem_ := "Mathri.Special.Ndtri.F32.CR.Gen.certifiedIn"
  sound := specIn

end Mathri.Special.Ndtri.F32.CR.Gen
