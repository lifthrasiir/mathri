/-
The binary64 `erfc_in` keeps its promise (`ErfcSpec64In`): on a finite `x` its ends are a strict
enclosure of `erfc x`, in round-to-nearest.

* The accurate path (`acc_encl`): the cell `n` of the 54-bit grid holding `erfc x` is decided by
  `erfc_cr`'s word programs (`Mathri.Erfc.eac_cell`, on the axioms `Mathri.TMD.erfc_tmd` and
  `Mathri.TMD.erf_tmd`), and `Mathri.F64.cellIn_enclX` gives the ends of the cell.
* The fast paths: the step toward zero of `sin_in` is a strict truncation of `erfc x`
  (`ctInZ_ok`, `csInZ_ok`, `cfInZ_ok`), and `Mathri.F64.enclX_trunc` gives the ends.
* The ends of the range: `erfc x` lies in a cell of the grid (`erfc_cell_*`).
-/
module

public import Mathri.Erfc.F64.IN.Model
public import Mathri.Erfc.Spec
import Mathri.Erfc.F64.CR.Spec
import Mathri.Erfc.F64.CR.AccRound
import Mathri.Erf.F64.Range
import Mathri.F64.EndsX
import Mathri.F64.EndsZ
import Mathri.F64.Sign
import Mathri.F64.Word
import Mathri.F64.Scale
import Mathri.F64.Class

@[expose] public section

namespace Mathri.Erfc

open Mathri.IR Mathri.IR.Lin Mathri.F64 FloatLib.Floats FloatLib.Numerics
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The cells -/

/-- **The ends of the cell** `n` holding `erfc x`. -/
theorem cellE_encl {v : ℝ} {n : ℕ} (hn : n / 2 + 1 < 0x7fd0000000000000) (h1 : g54 n < v)
    (h2 : v < g54 (n + 1)) (h0 : 0 < v) :
    EnclX (cellEndsE 0#64 (BitVec.ofNat 64 n)).1 (cellEndsE 0#64 (BitVec.ofNat 64 n)).2 v := by
  have := cellIn_enclX false hn (v := v) (by rwa [abs_of_pos h0]) (by rwa [abs_of_pos h0])
    (by simp only [Bool.false_eq_true, iff_false, not_lt]; exact h0.le)
  exact this

/-- `erfc x ∈ (1 - 2^-54, 1)` for `0 < x < 2^-55`. -/
theorem erfc_cell_pos {x : ℝ} (hp : 0 < x) (h : x < 1 / 2 ^ 55) :
    g54 nBelow1 < erfc x ∧ erfc x < g54 (nBelow1 + 1) := by
  obtain ⟨g1, g2⟩ := g54_below1
  have he0 : 0 < erf x := erf_pos hp
  have he1 := erf_small hp.le h
  rw [erfc_eq_one_sub]
  unfold nBelow1
  rw [g1, g2]
  constructor <;> linarith only [he0, he1]

/-- `erfc x ∈ (1, 1 + 2^-53)` for `-2^-55 < x < 0`. -/
theorem erfc_cell_neg {x : ℝ} (hn : x < 0) (h : -(1 / 2 ^ 55) < x) :
    g54 nAbove1 < erfc x ∧ erfc x < g54 (nAbove1 + 1) := by
  obtain ⟨g1, g2⟩ := g54_above1
  have he0 : 0 < erf (-x) := erf_pos (by linarith only [hn])
  have he1 := erf_small (a := -x) (by linarith only [hn]) (by linarith only [h])
  have e : erfc x = 1 + erf (-x) := by rw [erfc_eq_one_sub, erf_neg]; ring
  rw [e]
  unfold nAbove1
  rw [g1, g2]
  constructor <;> linarith only [he0, he1]

/-- `erfc x ∈ (0, 2^-1075)` for `109/4 ≤ x`. -/
theorem erfc_cell_zero {x : ℝ} (hx : 109 / 4 ≤ x) :
    g54 0 < erfc x ∧ erfc x < g54 (0 + 1) := by
  obtain ⟨g1, g2⟩ := g54_zero
  rw [g1, g2]
  exact ⟨erfc_pos _, erfc_lt1075 hx⟩

/-- `erfc x ∈ (2 - 2^-53, 2)` for `x ≤ -95/16`. -/
theorem erfc_cell_two {x : ℝ} (hx : x ≤ -(95 / 16)) :
    g54 nBelow2 < erfc x ∧ erfc x < g54 (nBelow2 + 1) := by
  obtain ⟨h1, h2⟩ := Erf.erf_big64 (x := -x) (by linarith only [hx])
  have e : erfc x = 1 + erf (-x) := by rw [erfc_eq_one_sub, erf_neg]; ring
  obtain ⟨g1, g2⟩ := g54_below2
  unfold nBelow2
  rw [g1, g2, e]
  constructor <;> linarith only [h1, h2]

/-! ## The accurate path -/

theorem let_evalM_gen {nm : String} {Γ : List Ty} {t₁ t₂ : Ty} (pool : Nat → Binary32) (e : Exp Γ t₁)
    (b : Exp (t₁ :: Γ) t₂) (ρ : Env Γ) :
    (Exp.let_ nm e b).evalM .nearest pool ρ =
      b.evalM .nearest pool (.cons (e.evalM .nearest pool ρ) ρ) := by
  simp only [Exp.evalM]

/-- The cell word of the accurate path is `eacW`, on its domain. -/
theorem eacNR_eq {x : Binary64} (fx : Fin64 x) (hd : EacDom (ExecFloat.Binary.toNatBits x)) :
    eacNR x = eacW (ExecFloat.Binary.toNatBits x) := by
  unfold eacNR eacN0
  rw [let_evalM_gen]
  have h := eacNIR_evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) fx hd
  rw [sp64_bits] at h
  exact h

/-- **The accurate path** encloses `erfc x` above `2^-55` on its domain. -/
theorem acc_encl {x : Binary64} (fx : Fin64 x)
    (hlo : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < crW55)
    (hd : EacDom (ExecFloat.Binary.toNatBits x)) :
    EnclX (cellEndsE 0#64 (eacNR x)).1 (cellEndsE 0#64 (eacNR x)).2 (erfc (val x)) := by
  obtain ⟨n63, c1, c2⟩ := eac_cell fx hlo hd
  rw [eacNR_eq fx hd]
  have e : eacW (ExecFloat.Binary.toNatBits x) =
      BitVec.ofNat 64 (eacW (ExecFloat.Binary.toNatBits x)).toNat := by simp
  rw [e]
  exact cellE_encl (by omega) c1 c2 (erfc_pos _)

/-! ## The paths -/

/-- A finite word: `finW z` gives a finite `z`. -/
theorem fin_of_finW {z : Binary64} (h : finW z) : Fin64 z := by
  have h' : (bits64 z &&& 0x7fffffffffffffff#64).toNat < 0x7ff0000000000000 := h
  rw [show (bits64 z &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits z % 2 ^ 63 from
    word64_abs_toNat z] at h'
  exact fin_of_magword h'

/-- **A path encloses `erfc x`** when its step is not finite or its result a strict truncation, and
the accurate path encloses. -/
theorem pathT_encl {nacc : Binary64 → BitVec 64} {x z r : Binary64} {v : ℝ}
    (hacc : EnclX (cellEndsE 0#64 (nacc x)).1 (cellEndsE 0#64 (nacc x)).2 v)
    (hz : ¬ Fin64 z ∨ TruncOK r v) :
    EnclX (pathT nacc x z r).1 (pathT nacc x z r).2.1 v := by
  unfold pathT
  split_ifs with h
  · exact enclX_trunc (hz.resolve_left (not_not.2 (fin_of_finW h)))
  · exact hacc

/-! ## The program -/

private theorem wa30 : wordAbs Erf.wTiny64 = 2 ^ (-30 : ℤ) := by
  unfold wordAbs Erf.wTiny64; norm_num

/-- The program on the steps of the small and big paths. -/
noncomputable def ecfcInMP (cs cf : Binary64 → Binary64 × Binary64 × Unit) (x : Binary64) :
    Binary64 × Binary64 :=
  ((ecfcInMGT (ctInT eacNR) cs cf eacNR x).1, (ecfcInMGT (ctInT eacNR) cs cf eacNR x).2.1)

/-- **The program encloses `erfc x`** on a finite nonzero `x`, given the steps of the small and
big paths (`csInZ_ok`, `cfInZ_ok`). -/
theorem ecfcInMP_encl {csZ cfZ cfS : Binary64 → Binary64}
    (hcs : ∀ {x : Binary64}, Fin64 x →
      ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < Erf.wTiny64 →
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < Erf.wBig64 → val x < 7 / 16 →
      ¬ Fin64 (csZ x) ∨ TruncOK (csZ x) (erfc (val x)))
    (hcf : ∀ {x : Binary64}, Fin64 x → ∀ {A : ℕ},
      ExecFloat.Binary.toNatBits x % 2 ^ 63 = A →
      ExecFloat.Binary.toNatBits x < 2 ^ 63 → w716 ≤ A → A < wFast →
      ¬ Fin64 (cfZ x) ∨ TruncOK (cfS x) (erfc (val x)))
    {x : Binary64} (hx : Fin64 x) (h0 : val x ≠ 0) :
    EnclX (ecfcInMP (fun x => pathT eacNR x (csZ x) (csZ x))
      (fun x => pathT eacNR x (cfZ x) (cfS x)) x).1
      (ecfcInMP (fun x => pathT eacNR x (csZ x) (csZ x))
        (fun x => pathT eacNR x (cfZ x) (cfS x)) x).2 (erfc (val x)) := by
  have hax : (bits64 x &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 :=
    word64_abs_toNat x
  have hW : (bits64 x).toNat = ExecFloat.Binary.toNatBits x := sp64_bits x
  have hS : (bits64 x + 0x8000000000000000#64).toNat =
      (ExecFloat.Binary.toNatBits x + 2 ^ 63) % 2 ^ 64 := by
    rw [BitVec.toNat_add, hW]; rfl
  have hf := sp64_fin_lt hx
  have hw := toNatBits_lt64 x
  have hnz : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 0 := word_nonzero hx h0
  have hax0 : ¬ (bits64 x &&& 0x7fffffffffffffff#64) = 0#64 :=
    fun e => hnz (by rw [← hax, e]; rfl)
  have hs := val_word_sign x hx
  unfold ecfcInMP ecfcInMGT
  dsimp only
  rw [hax, hW, hS]
  rw [ite_eq_left (by norm_num at hf ⊢; omega)]
  by_cases h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < crW55
  · rw [ite_eq_left h1, ite_eq_right hax0]
    have hlt : |val x| < 1 / 2 ^ 55 := by
      have := (word_cmp hx (c := crW55) (by unfold crW55; norm_num)).1 h1
      rwa [wa55] at this
    obtain ⟨hl1, hl2⟩ := abs_lt.1 hlt
    by_cases hp : ExecFloat.Binary.toNatBits x < 0x8000000000000000
    · have hpos : 0 < val x := lt_of_le_of_ne (hs.1 (by omega)) (Ne.symm h0)
      rw [ite_eq_left hp]
      obtain ⟨c1, c2⟩ := erfc_cell_pos hpos hl2
      exact cellE_encl (by unfold nBelow1; norm_num) c1 c2 (erfc_pos _)
    · have hneg : val x < 0 := lt_of_le_of_ne (hs.2.1 (by omega)) h0
      rw [ite_eq_right hp]
      obtain ⟨c1, c2⟩ := erfc_cell_neg hneg hl1
      exact cellE_encl (by unfold nAbove1; norm_num) c1 c2 (erfc_pos _)
  rw [ite_eq_right h1]
  have hlo := h1
  by_cases h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < Erf.wTiny64
  · rw [ite_eq_left h2]
    have hx30 : |val x| ≤ 2 ^ (-30 : ℤ) := by
      have := (word_cmp hx (c := Erf.wTiny64) (by unfold Erf.wTiny64; norm_num)).1 h2
      rw [wa30] at this; exact this.le
    refine pathT_encl (acc_encl hx hlo ?_) (ctInZ_ok hx hx30)
    unfold EacDom Erf.wTiny64 Erf.wBig64 at *
    omega
  rw [ite_eq_right h2]
  by_cases h3 : ExecFloat.Binary.toNatBits x < crWNeg
  · rw [ite_eq_left h3]
    by_cases h4 : (ExecFloat.Binary.toNatBits x + 2 ^ 63) % 2 ^ 64 < crWSm
    · rw [ite_eq_left h4]
      have hbig : ExecFloat.Binary.toNatBits x % 2 ^ 63 < Erf.wBig64 := by
        unfold crWNeg crWSm Erf.wBig64 at *; omega
      have hx7 : val x < 7 / 16 := by
        by_cases hp : ExecFloat.Binary.toNatBits x < 0x8000000000000000
        · have := (word_cmp hx (c := w716) (by unfold w716; norm_num)).1
            (by unfold crWSm w716 at *; omega)
          rw [wa716] at this
          have hpos : 0 ≤ val x := hs.1 (by omega)
          rw [abs_of_nonneg hpos] at this; exact this
        · have := hs.2.1 (by omega)
          linarith only [this]
      refine pathT_encl (acc_encl hx hlo ?_) (hcs hx h2 hbig hx7)
      unfold EacDom Erf.wBig64 at *
      omega
    · rw [ite_eq_right h4]
      have hpos : ExecFloat.Binary.toNatBits x < 0x8000000000000000 := by
        unfold crWNeg crWSm at *; omega
      have hA : ExecFloat.Binary.toNatBits x % 2 ^ 63 = ExecFloat.Binary.toNatBits x := by omega
      have h716 : w716 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
        unfold crWSm w716 at *; omega
      by_cases h5 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wFast
      · rw [ite_eq_left h5]
        refine pathT_encl (acc_encl hx hlo ?_) (hcf hx rfl (by omega) h716 h5)
        unfold EacDom wFast at *
        omega
      · rw [ite_eq_right h5]
        by_cases h6 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wZero
        · rw [ite_eq_left h6]
          refine acc_encl hx hlo ?_
          unfold EacDom wZero at *
          omega
        · rw [ite_eq_right h6]
          have hv : 109 / 4 ≤ val x := by
            have hc : (2 : ℕ) ^ 52 ≤ wZero := by unfold wZero; norm_num
            have hw := word_cmp hx (c := wZero) hc
            rw [waZ] at hw
            have hp0 : 0 ≤ val x := hs.1 (by omega)
            rw [abs_of_nonneg hp0] at hw
            rcases (show ExecFloat.Binary.toNatBits x % 2 ^ 63 = wZero ∨
              wZero < ExecFloat.Binary.toNatBits x % 2 ^ 63 by omega) with e | e
            · exact (hw.2.1 e).ge
            · exact (hw.2.2 e).le
          obtain ⟨c1, c2⟩ := erfc_cell_zero hv
          exact cellE_encl (by norm_num) c1 c2 (erfc_pos _)
  · rw [ite_eq_right h3]
    have hneg : val x ≤ 0 := hs.2.1 (by unfold crWNeg at h3; omega)
    have hv : val x ≤ -(95 / 16) := by
      have hc : (2 : ℕ) ^ 52 ≤ Erf.wBig64 := by unfold Erf.wBig64; norm_num
      have hw := word_cmp hx (c := Erf.wBig64) hc
      rw [waB] at hw
      rw [abs_of_nonpos hneg] at hw
      have hge : Erf.wBig64 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
        unfold crWNeg Erf.wBig64 at *; omega
      rcases (show ExecFloat.Binary.toNatBits x % 2 ^ 63 = Erf.wBig64 ∨
        Erf.wBig64 < ExecFloat.Binary.toNatBits x % 2 ^ 63 by omega) with e | e
      · linarith only [hw.2.1 e]
      · linarith only [hw.2.2 e]
    obtain ⟨c1, c2⟩ := erfc_cell_two hv
    exact cellE_encl (by unfold nBelow2; norm_num) c1 c2 (erfc_pos _)

/-- The ends of the range, at `0`, `±∞` and NaN. -/
theorem ecfcInMP_ends (cs cf : Binary64 → Binary64 × Binary64 × Unit) :
    (ecfcInMP cs cf (ExecFloat.Binary.ofNatBits 0x7ff0000000000000) =
      (ExecFloat.Binary.ofNatBits 0, ExecFloat.Binary.ofNatBits 0)) ∧
    (ecfcInMP cs cf (ExecFloat.Binary.ofNatBits 0xfff0000000000000) =
      (ExecFloat.Binary.ofNatBits 0x4000000000000000,
        ExecFloat.Binary.ofNatBits 0x4000000000000000)) ∧
    (∀ x : Binary64, ExecFloat.Binary.isNaN x = true →
      ExecFloat.Binary.isNaN (ecfcInMP cs cf x).1 = true ∧
        ExecFloat.Binary.isNaN (ecfcInMP cs cf x).2 = true) ∧
    (∀ x : Binary64, Fin64 x → val x = 0 → ecfcInMP cs cf x =
      (ExecFloat.Binary.ofNatBits 0x3ff0000000000000,
        ExecFloat.Binary.ofNatBits 0x3ff0000000000000)) := by
  refine ⟨?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · unfold ecfcInMP ecfcInMGT
    dsimp only
    rw [word64_abs_toNat, sp64_bits, sp64_inf_val]
    rfl
  · unfold ecfcInMP ecfcInMGT
    dsimp only
    rw [word64_abs_toNat, sp64_bits, sp64_ninf_val]
    rfl
  · have h := sp64_nan_word hx
    unfold ecfcInMP ecfcInMGT
    dsimp only
    rw [word64_abs_toNat, ite_eq_right
        (by omega : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000),
      ite_eq_right (by omega : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x7ff0000000000000)]
    exact ⟨by decide, by decide⟩
  · have hz := sp64_zero hx h0
    have hax : (bits64 x &&& 0x7fffffffffffffff#64).toNat = 0 := by rw [word64_abs_toNat, hz]
    unfold ecfcInMP ecfcInMGT
    dsimp only
    rw [hax, ite_eq_left (by norm_num), ite_eq_left (by unfold crW55; norm_num),
      ite_eq_left (BitVec.eq_of_toNat_eq hax)]
    rfl

/-- **`erfc_in`** keeps its promise, on the axioms `Mathri.TMD.erfc_tmd` and
`Mathri.TMD.erf_tmd`, in round-to-nearest, given the steps of the small and big paths. -/
theorem ecfcIn_spec_of {csZ cfZ cfS : Binary64 → Binary64} (fn : Fn1DI)
    (hcs : ∀ {x : Binary64}, Fin64 x →
      ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < Erf.wTiny64 →
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < Erf.wBig64 → val x < 7 / 16 →
      ¬ Fin64 (csZ x) ∨ TruncOK (csZ x) (erfc (val x)))
    (hcf : ∀ {x : Binary64}, Fin64 x → ∀ {A : ℕ},
      ExecFloat.Binary.toNatBits x % 2 ^ 63 = A →
      ExecFloat.Binary.toNatBits x < 2 ^ 63 → w716 ≤ A → A < wFast →
      ¬ Fin64 (cfZ x) ∨ TruncOK (cfS x) (erfc (val x)))
    (hrun : ∀ x, fn.run x = ecfcInMP (fun x => pathT eacNR x (csZ x) (csZ x))
      (fun x => pathT eacNR x (cfZ x) (cfS x)) x) : ErfcSpec64In fn.run := by
  have hends := ecfcInMP_ends (fun x => pathT eacNR x (csZ x) (csZ x))
    (fun x => pathT eacNR x (cfZ x) (cfS x))
  have e : fn.run = ecfcInMP (fun x => pathT eacNR x (csZ x) (csZ x))
      (fun x => pathT eacNR x (cfZ x) (cfS x)) := funext hrun
  rw [e]
  refine ⟨fun x hx => ?_, hends⟩
  by_cases h0 : val x = 0
  · have e0 : erfc (val x) = 1 := by rw [h0, erfc_eq_one_sub, erf_zero]; ring
    rw [hends.2.2.2 x hx h0]
    have := enclX_self (c := ExecFloat.Binary.ofNatBits 0x3ff0000000000000)
      (fin_of_word (by norm_num))
    rw [e0]
    convert this using 2
    have := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
    rw [this.2]; norm_num
  · exact ecfcInMP_encl hcs hcf hx h0

/-- The certified FMA-free `mathri_erfc_in`. -/
theorem ecfcInFn_spec : ErfcSpec64In ecfcInFn.run :=
  ecfcIn_spec_of ecfcInFn (csZ := csInZ) (cfZ := cfInZ) (cfS := cfInS)
    (fun hx h1 h2 hx7 => csInZ_ok hx h1 h2 hx7)
    (fun hx _ hA hp h1 h2 => cfInZ_ok hx hA hp h1 h2) ecfcInFn_run

end Mathri.Erfc
