/-
**The correctly rounded binary64 `asinpi`** (axiom `Mathri.TMD.asinpi_tmd`): the model
`asinpi64CRF` around the cold accurate path `asinpiColdF` keeps `AsinpiSpec64CR`
(`asinpi64CRF_spec`).

* the cold path rounds right on `|x| < 1` (`asinpiColdF_spec`): the tiny path below `2^-60`
  (`Mathri.Atanpi.tiny_rn` with `asinpi_tiny`), `asinpiAcc` above (`asinpiAcc_spec`), and keeps the
  signed zeros;
* the fast path's pair, `asin`'s times `1/π`, meets Ziv's test at `40·2^-69` (`mulZ_ziv`, `ap_sel`);
* `±1` give `±1/2`.
-/
module

public import Mathri.Atanpi.F64.CR.AsinFn
public import Mathri.Atanpi.Spec64
public import Mathri.Atan.F64.CR.AccInst
import Mathri.Atanpi.F64.AccSpecSin
import Mathri.Atanpi.F64.CR.Spec
import Mathri.Atanpi.F64.CR.TMD
import Mathri.Atanpi.F64.TinySpec
import Mathri.Atan.F64.CR.SqSpec
import Mathri.Atan.F64.CR.FastSpecOut
import Mathri.Atan.F64.SpecWord
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.F64 Mathri.Atan FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
  _root_.Real

variable {fm : Bool}

theorem asinpiR_odd (t : ℝ) : asinpiR (-t) = -asinpiR t := by
  unfold asinpiR; rw [arcsin_neg, neg_div]

/-- The tiny path's word of `±0` is `±0`. -/
theorem tpOut_zero' {w : ℕ} (hw : w < 2 ^ 64) (h : w % 2 ^ 63 = 0) (z : Bool) : tpOut z w = w := by
  have hE : arcE w = 0 := by unfold arcE; rw [h]; rfl
  have hK : tpK w = 0 := by unfold tpK; rw [ite_eq_left hE]; omega
  have hN : tpN w = 0 := by
    unfold tpN tpT0; rw [ite_eq_left (by omega), hK]; simp
  unfold tpOut arcS
  rw [hN]
  cases z <;> by_cases hs : 2 ^ 63 ≤ w <;>
    simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, hs] <;> omega

/-- **The cold accurate path keeps the signed zeros.** -/
theorem asinpiColdF_zero (D : ArcAccData) {x : Binary64} (hx : Fin64 x) (h0 : val x = 0) (z : Bool) :
    asinpiColdF D (bits64 x) z = x := by
  have hz := sp64_zero hx h0
  have hb := sp64_bits x
  rw [asinpiColdF_tiny D (by rw [hb, hz]; unfold wTiny60; norm_num) z, hb,
    tpOut_zero' (toNatBits_lt64 x) hz, ExecFloat.Binary.ofNatBits_toNatBits]

/-- **The cold accurate path rounds right** on `|x| < 1`. -/
theorem asinpiColdF_spec {D : ArcAccData} (hI : ArcAccInst D) (hL : ArcLinOK D = true) {x : Binary64}
    (hx : Fin64 x) (hw : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wOne64) :
    Fin64 (asinpiColdF D (bits64 x)) ∧
      val (asinpiColdF D (bits64 x)) = Model.roundAt fmt (asinpiR (val x)) := by
  have hb := sp64_bits x
  by_cases h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTiny60
  · by_cases hz : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0
    · have hv : val x = 0 := by
        rw [val_of_word_sub x (by omega), show ExecFloat.Binary.toNatBits x % 2 ^ 52 = 0 by omega]
        simp
      rw [asinpiColdF_zero D hx hv false]
      refine ⟨hx, ?_⟩
      rw [hv]; unfold asinpiR; rw [arcsin_zero, zero_div, roundAt_of_onGrid onGrid_zero]
    rw [asinpiColdF_tiny D (by rw [hb]; exact h1), hb]
    have habs : |val x| ≤ 1 := by
      have := sp64_abs_le_of hx (c := wTiny60) (by unfold wTiny60; norm_num) h1
      have h2 : max (wordAbs wTiny60) (1 / 2 ^ 55) ≤ 1 :=
        max_le (by unfold wordAbs wTiny60; norm_num) (by norm_num)
      linarith only [this, h2]
    exact tiny_rn (G := fun t => arcsin t / π) hx h1 hz asinpi_tiny asinpiR_odd (k := 118)
      (by norm_num) (Mathri.TMD.asinpi_tmd x hx habs)
  · have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wTiny60 at h1; omega
    obtain ⟨-, -, -, hxa⟩ := sp64_abs hx hn
    have hlo : 1 / 2 ^ 60 ≤ |val x| := by
      rw [hxa, show (1 : ℝ) / 2 ^ 60 = wordAbs wTiny60 by unfold wordAbs wTiny60; norm_num]
      exact sp64_le (by unfold wTiny60; norm_num) (by omega)
    have hhi : |val x| < 1 := by rw [hxa, ← sp64_wa_one]; exact sp64_lt hn hw
    obtain ⟨hP, f, v⟩ := asinpiAcc_spec hI hx hlo hhi
    rw [asinpiColdF_acc hL (by rw [hb]; exact h1) (by rw [hb]; exact hP), hb]
    exact ⟨f, v⟩

private theorem half_word'' : Fin64 (d64 wHalf64) ∧ val (d64 wHalf64) = 1 / 2 :=
  of_decodes (w := wHalf64) (q := 1 / 2) (by decide +kernel) |>.imp id
    (fun h => by rw [h]; push_cast; ring)

/-- `asinpi` `cr` off its domain, on `±0` and `±1`. -/
private theorem asinpi64CRF_ends {acc accT : BitVec 64 → Binary64}
    (h0 : ∀ x : Binary64, Fin64 x → val x = 0 → accT (bits64 x) = x) :
    AsinpiEnds64 (asinpi64CRF fm acc accT) := by
  refine ⟨fun x hx => ?_, fun x hx hz => ?_, ?_, ?_⟩
  · unfold asinpi64CRF; rw [sp64_absW]
    have h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wOne64 + 1 := fun h => hx (sp64_dom h)
    have h0 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wOne64 := fun h => h1 (by omega)
    rw [ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_right_of_eq_false _ _ (eq_false h1)]
    exact sp64_isNaN_nan
  · have h := sp64_zero hx hz
    unfold asinpi64CRF; rw [sp64_absW, h]; norm_num
    exact h0 x hx hz
  · have e : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) =
        0x3ff0000000000000 := toNatBits_ofNatBits_lt _ (by norm_num)
    unfold asinpi64CRF; rw [sp64_absW, e, ite_eq_right (by unfold wOne64; norm_num),
      ite_eq_left (by unfold wOne64; norm_num)]
    decide +kernel
  · have e : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits 0xbff0000000000000 : Binary64) =
        0xbff0000000000000 := toNatBits_ofNatBits_lt _ (by norm_num)
    unfold asinpi64CRF; rw [sp64_absW, e, ite_eq_right (by unfold wOne64; norm_num),
      ite_eq_left (by unfold wOne64; norm_num)]
    decide +kernel

/-- **`asinpi` `cr` is correctly rounded**, given its accurate path on `|x| < 1`. -/
theorem asinpi64CRF_spec {acc accT : BitVec 64 → Binary64}
    (hacc : ∀ x : Binary64, Fin64 x → ExecFloat.Binary.toNatBits x % 2 ^ 63 < wOne64 →
      Fin64 (acc (bits64 x)) ∧ val (acc (bits64 x)) = Model.roundAt fmt (asinpiR (val x)))
    (haccT : ∀ x : Binary64, Fin64 x → ExecFloat.Binary.toNatBits x % 2 ^ 63 < wOne64 →
      Fin64 (accT (bits64 x)) ∧ val (accT (bits64 x)) = Model.roundAt fmt (asinpiR (val x)))
    (h0 : ∀ x : Binary64, Fin64 x → val x = 0 → accT (bits64 x) = x) :
    AsinpiSpec64CR (asinpi64CRF fm acc accT) := by
  refine ⟨fun x hx hx1 => ?_, asinpi64CRF_ends h0⟩
  unfold asinpi64CRF; rw [sp64_absW]
  split_ifs with h1 h2 h3
  · exact haccT x hx h1
  · -- main
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    obtain ⟨fa, ta, va, -⟩ := sp64_abs hx hn
    rw [sp64_absW] at fa ta va
    have hb : (bits64 (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))).toNat =
        ExecFloat.Binary.toNatBits x % 2 ^ 63 := by rw [sp64_bits, ta]
    have hc : (0x3fe0000000000000#64).toNat = 0x3fe0000000000000 := rfl
    have hw : wordAbs 0x3fe0000000000000 = 1 / 2 := by unfold wordAbs; norm_num
    have hlo : 1 / 2 ^ 26 ≤ wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63) := by
      rw [← sp64_wa_as]; exact sp64_le (by norm_num) (by omega)
    have hhi : wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63) < 1 := by
      rw [← sp64_wa_one]; exact sp64_lt hn h1
    have hz := sqAsinCRF_ziv (fm := fm) fa (by rw [va]; exact hlo) (by rw [va]; exact hhi)
      (fun h => by rw [hb, hc] at h; rw [va, ← hw]; exact sp64_lt hn h)
      (fun h => by rw [hb, hc] at h; rw [va, ← hw]; exact sp64_le (by norm_num) (not_lt.1 h))
    have hT0 : 1 / 2 ^ 59 ≤ arcsin (val (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))) := by
      rw [va]
      have := le_arcsin_self (le_trans (by norm_num) hlo) hhi.le
      exact le_trans (by norm_num : (1 : ℝ) / 2 ^ 59 ≤ 1 / 2 ^ 26) (hlo.trans this)
    have hT1 : arcsin (val (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))) ≤ 7 / 2 := by
      linarith only [arcsin_le_pi_div_two (val (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))),
        pi_le_four]
    refine ap_sel (P := fun z => Fin64 z ∧ val z = Model.roundAt fmt (asinpiR (val x)))
      (mulZ_ziv fm hz hT0 hT1) (hacc x hx h1) (fun z fz vz => ?_)
    rw [va, mul_one_div] at vz
    exact fk_odd_cr asinpiR_odd hx hn fz vz
  · -- `±1`: `±1/2`
    have he : ExecFloat.Binary.toNatBits x % 2 ^ 63 = wOne64 := by omega
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wOne64 at he; omega
    refine fk_odd_cr asinpiR_odd hx hn half_word''.1 ?_
    have g : OnGrid (1 / 2 : ℝ) := by
      have := onGrid_of_int 1 (-1) (by norm_num) (by norm_num)
      convert this using 1; norm_num
    rw [he, sp64_wa_one, half_word''.2]
    unfold asinpiR
    rw [arcsin_one, show π / 2 / π = 1 / 2 by field_simp, roundAt_of_onGrid g]
  · exfalso
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wOne64 at h1; omega
    obtain ⟨-, -, -, hv⟩ := sp64_abs hx hn
    have := sp64_le (a := wOne64 + 1) (by unfold wOne64; norm_num) (not_lt.1 h3)
    rw [sp64_wa_one1, ← hv] at this
    exact absurd (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 1 + 1 / 2 ^ 52) this) (not_lt.2 hx1)

end Mathri.Atanpi
