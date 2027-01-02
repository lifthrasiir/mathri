/-
`mathri_ndtrif_cr` and `mathri_ndtrif_in` (docs/erfinv.md): the binary32 `Φ⁻¹`, correctly rounded, and
its interval version, under `Mathri.TMD.ndtrif_cell`: the binary32 kernel of `Mathri.Special.Erfinv.F32.Row`, with
FMA or without, and for the ties and the arguments that it leaves out the exceptions and the binary64 program
of every mode (`Mathri.Special.Ndtri.F64.AnyMode.ndFn`, `Mathri.Special.Erfinv.F32.Cell`). Both keep their
promises in every
rounding mode (`isRound`, `specInM`), with `+0` at `x = 1/2`.
-/
module

public import Mathri.Special.Erfinv.F32.Cell
public import Mathri.Special.Ndtri.F32.CR.TMD
public import Mathri.Special.Ndtri.F32.CR.Data
public import Mathri.Special.Ndtri.F32.P0.Gen
public import Mathri.Special.Erfinv.F32.Row.Fn
public import Mathri.Special.Erfinv.F32.Row.Data
public import Mathri.Special.Ndtri.F64.AnyMode.NoFma
public import Mathri.Special.Ndtri.Promise
public import Mathri.Promise.AnyModeIn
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
import Mathri.F64.Mode

@[expose] public section

namespace Mathri.Special.Ndtri.F32.CR.Gen

open Mathri.IR Mathri.Special.Erfinv Mathri.Special.Erfinv.F32 Mathri.Special.Erfinv.F32.Row
open Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Numerics
open Mathri.Special.Ndtri.F64.AnyMode (ndFn nd_rel nd_spec)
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

/-- The binary64 program of the mode `m` behind the exceptions: what decides the ties. -/
def Z (m : Mode) (x : Binary32) : Binary64 :=
  pickZ X (ExecFloat.Binary.toNatBits x) (ndFn.runM m (extM m x))

theorem cell (m : Mode) {x : Binary32} (fx : F32.Fin32 x) (h0 : 0 < F32.val x) (h1 : F32.val x < 1)
    (hz : F32.val x ≠ (1 / 2)) :
    InCell (Z m x) (ndtri (F32.val x)) := by
  obtain ⟨f1, v1⟩ := ext_spec fx
  rw [← extM_eq m fx] at f1 v1
  have hb := Ndtri.F64.P3.Gen.ndtri_abs_le f1 (by rw [v1]; exact h0) (by rw [v1]; exact h1)
  have hmin := ge_min fx h0 h1 hz
  obtain ⟨fg, eg⟩ := nd_rel m f1 (by rw [v1]; exact h0) (by rw [v1]; exact h1)
  rw [v1] at eg hb
  have hrel : |val (ndFn.runM m (extM m x)) - ndtri (F32.val x)| ≤ 1 / 2 ^ 50 * |ndtri (F32.val x)| := by
    refine eg.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    rw [show F64.u = 1 / 2 ^ 53 by norm_num [F64.u]]; norm_num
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

/-- The ends of any function that off `dom` rounds the binary64 program of the mode `m`. -/
theorem ends_of (m : Mode) {f : Binary32 → Binary32}
    (h : ∀ x : Binary32, dom (ExecFloat.Binary.toNatBits x) = false →
      f x = rndM m (ndFn.runM m (extM m x))) : NdtriEnds32 f := by
  obtain ⟨a, b, c, d, e, g, n⟩ := (nd_spec m).2
  have ex : ∀ x : Binary32, F32.Fin32 x → Fin64 (extM m x) ∧ val (extM m x) = F32.val x := by
    intro x fx; rw [extM_eq m fx]; exact ext_spec fx
  refine ⟨fun x fx hx => ?_, fun x fx hx => ?_, fun x fx hx => ?_, fun x fx hx => ?_, ?_, ?_, fun x hx => ?_⟩
  · obtain ⟨f1, v1⟩ := ex x fx
    rw [h x (dom_mid fx hx), a _ f1 (v1.trans hx)]; exact rnd_zero64M m
  · obtain ⟨f1, v1⟩ := ex x fx
    rw [h x (dom_low fx hx.le), b _ f1 (v1.trans hx)]; exact rnd_ninf64M m
  · obtain ⟨f1, v1⟩ := ex x fx
    rw [h x (dom_high fx hx.ge), c _ f1 (v1.trans hx)]; exact rnd_inf64M m
  · obtain ⟨f1, v1⟩ := ex x fx
    rw [h x (hx.elim (fun k => dom_low fx k.le) fun k => dom_high fx k.le)]
    exact rnd_nanM m (d _ f1 (by rw [v1]; exact hx))
  · rw [h _ (dom_nonfin (by decide)), ext_infM]; exact rnd_nanM m e
  · rw [h _ (dom_nonfin (by decide))]
    rw [ext_ninfM]; exact rnd_nanM m g
  · rw [h x (dom_nan hx)]; exact rnd_nanM m (n _ (ext_nanM m hx))

/-! ## The kernel in front -/

/-- The words that the kernel takes: the whole domain, the zero too. -/
def domK (w : ℕ) : Bool := decide (0 < w) && decide (w < 0x3f800000)

/-- The binary64 that the programs round in the mode `m`: the kernel's off the ties, else `Z`. -/
def Zn (m : Mode) (nf : Bool) : Binary32 → Binary64 := fnZ domK (ndtrF m nf Erfinv.F32.Row.Data.T) (Z m)

theorem Zn_cell (m : Mode) (nf : Bool) {x : Binary32} (fx : F32.Fin32 x) (h0 : 0 < F32.val x)
    (h1 : F32.val x < 1)
    (hz : F32.val x ≠ (1 / 2)) : InCell (Zn m nf x) (ndtri (F32.val x)) := by
  obtain ⟨f1, v1⟩ := ext_spec fx
  have hb := Ndtri.F64.P3.Gen.ndtri_abs_le f1 (by rw [v1]; exact h0) (by rw [v1]; exact h1)
  rw [v1] at hb
  refine fnZ_cell (fun _ => ?_) (Or.inl (le_trans ?_ (ge_min fx h0 h1 hz))) (hb.trans (by norm_num))
      (cell m fx h0 h1 hz)
  · obtain ⟨a, b⟩ := ndtrF_spec Erfinv.F32.Row.Cert.rows m nf fx h0 h1 hz
    exact ⟨a, b.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))⟩
  · norm_num

set_option maxRecDepth 100000 in
/-- At the zero the kernel gives `±0`, a tie, in every mode. -/
private theorem tie_mid : ∀ (m : Mode) (nf : Bool),
    tie (ndtrF m nf Erfinv.F32.Row.Data.T (ExecFloat.Binary.ofNatBits 0x3f000000)) = true := by
  intro m nf
  cases m <;> cases nf <;> decide +kernel

/-- Off `dom` it is the binary64 program's. -/
theorem Zn_Z (m : Mode) (nf : Bool) {x : Binary32} (h : dom (ExecFloat.Binary.toNatBits x) = false) :
    Zn m nf x = Z m x := by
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
    exact tie_mid m nf
  · rfl

theorem Zn_off (m : Mode) (nf : Bool) {x : Binary32} (h : dom (ExecFloat.Binary.toNatBits x) = false) :
    Zn m nf x = ndFn.runM m (extM m x) := by
  rw [Zn_Z m nf h]; exact pickZ_none excIn (F32.bits32_lt x) h _

/-- The test of `domK`. -/
def domKIR : Exp [.u32, .f32] .bool :=
  .ult (.isub (v# 0) (.word 1#32)) (.word 0x3f7fffff#32)

theorem domKIR_eval (m : Mode) (x : Binary32) : domKIR.evalM m pool
    (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) =
      domK (ExecFloat.Binary.toNatBits x) := by
  have hw := F32.bits32_lt x
  simp only [domKIR, domK, Exp.evalM, Env.get]
  rw [BitVec.toNat_sub, F32.word32_toNat, show (1#32 : BitVec 32).toNat = 1 from rfl,
    show (0x3f7fffff#32 : BitVec 32).toNat = 0x3f7fffff from rfl, ← Bool.decide_and]
  exact decide_eq_decide.2 (by omega)

/-- The term of `Zn`. -/
def ZnIR (nf : Bool) : Exp [.u32, .f32] .f64 :=
  fnZIR "ndtrif_slow" (slowBody "ndtrif_any" (Ndtri.F64.AnyMode.body Erfinv.F64.Data.T Erfinv.F64.Data.Z) H
      X) domKIR
    (ndtrIR nf Erfinv.F32.Row.Data.T)

theorem ZnIR_eval (m : Mode) (nf : Bool) (x : Binary32) : (ZnIR nf).evalM m pool
    (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) = Zn m nf x :=
  fnZIR_evalM m (slowBody_evalM m (G := ndFn.runM m) (fun _ => rfl) hashOK) (domKIR_eval m)
    (fun x => ndtrIR_evalM m nf Erfinv.F32.Row.Data.T _ x) x

/-! ## `_cr` -/

/-- The program. -/
def fn (nf : Bool) : Fn1 := ⟨"mathri_ndtrif_cr", crZIR (ZnIR nf)⟩

theorem fn_runM (m : Mode) (nf : Bool) (x : Binary32) : (fn nf).runM m x = rndM m (Zn m nf x) :=
  crZIR_runM m (ZnIR_eval m nf) _ x

/-- **`mathri_ndtrif_cr` is correctly rounded in every mode**, under `Mathri.TMD.ndtrif_cell`. -/
theorem isRound (m : Mode) (nf : Bool) {x : Binary32} (fx : F32.Fin32 x) (h0 : 0 < F32.val x)
    (h1 : F32.val x < 1) (hf : ndtri (F32.val x) ≠ 0) :
    F32.IsRound m (ndtri (F32.val x)) ((fn nf).runM m x) := by
  rw [fn_runM]
  exact (Zn_cell m nf fx h0 h1 fun h => hf (by rw [h, ndtri_half])).isRound m

/-- The ends of `mathri_ndtrif_cr` in every mode. -/
theorem ends (m : Mode) (nf : Bool) : NdtriEnds32 ((fn nf).runM m) :=
  ends_of m fun x h => by rw [fn_runM, Zn_off m nf h]

/-- **`mathri_ndtrif_cr` is correctly rounded**, under `Mathri.TMD.ndtrif_cell`. -/
theorem spec (nf : Bool) : NdtriSpec32CR (fn nf).run := by
  have e : (fn nf).runM .nearest = (fn nf).run := funext (fn nf).runM_nearest
  rw [← e]
  refine ⟨fun x fx h0 h1 => ?_, ends .nearest nf⟩
  rw [fn_runM]
  by_cases hz : F32.val x = (1 / 2)
  · have h := (ends .nearest nf).1 x fx hz
    rw [fn_runM] at h
    rw [h, hz, ndtri_half]
    have hg : F32.OnGrid (0 : ℝ) := ⟨0, 0, by simp, by norm_num, by norm_num⟩
    obtain ⟨f0, v0⟩ := F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
    rw [Rat.cast_zero] at v0
    exact ⟨f0, by rw [F32.roundAt_of_onGrid hg]; exact v0⟩
  · exact (Zn_cell .nearest nf fx h0 h1 hz).rn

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

theorem domIR_eval (m : Mode) (v : Binary64) (x : Binary32) : domIR.evalM m pool
    (.cons v (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil))) =
      dom (ExecFloat.Binary.toNatBits x) := by
  have hw := F32.bits32_lt x
  simp only [domIR, dom, Exp.evalM, Env.get]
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

theorem fnIn_runM (m : Mode) (x : Binary32) : fnIn.runM m x =
    if dom (ExecFloat.Binary.toNatBits x) = true then
      ((F32.tail2FM m (Zn m true x)).1, (F32.tail2FM m (Zn m true x)).2.1)
    else (rndM m (Zn m true x), rndM m (Zn m true x)) :=
  inZIR_runM m (ZnIR_eval m true) (domIR_eval m) _ x

/-- **`mathri_ndtrif_in` encloses the result strictly in every mode**, under `Mathri.TMD.ndtrif_cell`. -/
theorem specInM (m : Mode) : NdtriSpec32In (fnIn.runM m) := by
  have off : ∀ x : Binary32, dom (ExecFloat.Binary.toNatBits x) = false → fnIn.runM m x =
      (rndM m (ndFn.runM m (extM m x)), rndM m (ndFn.runM m (extM m x))) := by
    intro x h; rw [fnIn_runM, h, ite_eq_right (by simp), Zn_off m true h]
  have e1 : NdtriEnds32 (fun x => (fnIn.runM m x).1) := ends_of m fun x h => by rw [off x h]
  refine ⟨fun x fx h0 h1 => ?_, e1, ends_of m fun x h => by rw [off x h]⟩
  by_cases hz : F32.val x = (1 / 2)
  · have h := e1.1 x fx hz
    change (fnIn.runM m x).1 = _ at h
    have e : (fnIn.runM m x).2 = (fnIn.runM m x).1 := by rw [off x (dom_mid fx hz)]
    rw [e, h, hz, ndtri_half]
    obtain ⟨f0, v0⟩ := F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
    rw [Rat.cast_zero] at v0
    have := F32.enclX_self f0
    rwa [v0] at this
  · rw [fnIn_runM, dom_true fx h0 h1 hz, ite_eq_left rfl]
    refine (Zn_cell m true fx h0 h1 hz).ends m (le_trans ?_ (ge_min fx h0 h1 hz))
    norm_num

/-- `mathri_ndtrif_in`. -/
def certifiedIn : CertifiedNdtrifIn where
  fn := fnIn
  theorem_ := "Mathri.Special.Ndtri.F32.CR.Gen.certifiedIn"
  sound := fnIn.runM_nearest ▸ specInM .nearest

/-- `mathri_ndtrif_in` in every rounding mode. -/
def any : AnyModeIn where
  F := ndtrifIn
  onRun f := NdtriSpec32In f
  promise_iff f := by
    show NdtriSpec32In f.run ↔ NdtriSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fnIn
  implThm := "Mathri.Special.Ndtri.F32.CR.Gen.certifiedIn"
  anyMode := specInM
  theorem_ := "Mathri.Special.Ndtri.F32.CR.Gen.specInM"

end Mathri.Special.Ndtri.F32.CR.Gen
