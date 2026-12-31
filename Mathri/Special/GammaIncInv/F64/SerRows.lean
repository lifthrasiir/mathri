/-
The series for the rows of the tables (`ser_rows`).
-/
module

public import Mathri.Special.GammaIncInv.F64.SerFac
public import Mathri.Special.GammaInc.F64.Data
public import Mathri.Special.GammaInc.F64.Ties
public import Mathri.Special.GammaInc.F64.Main
import Mathri.Special.GammaIncInv.F64.SerArg
import all Mathri.Special.GammaInc.F64.Cert.Cell0
import Mathri.Special.GammaIncInv.F64.Cert.Ser0
import all Mathri.Special.GammaInc.F64.Cert.Cell1
import Mathri.Special.GammaIncInv.F64.Cert.Ser1
import all Mathri.Special.GammaInc.F64.Cert.Cell2
import Mathri.Special.GammaIncInv.F64.Cert.Ser2
import all Mathri.Special.GammaInc.F64.Cert.Cell3
import Mathri.Special.GammaIncInv.F64.Cert.Ser3
import all Mathri.Special.GammaInc.F64.Cert.Cell4
import Mathri.Special.GammaIncInv.F64.Cert.Ser4
import all Mathri.Special.GammaInc.F64.Cert.Rows
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Numerics FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Special.GammaInc Mathri.Special.GammaInc.F64 Cheb

set_option exponentiation.threshold 2000

/-- `s` of the row `r`. -/
def sS (b : Bool) (T : FProg) (r : ℕ) (a ia : Binary64) : Binary64 := if r = 0 then (d64 4616189618054758400 - (a + a) - a) * ia else sArg b T.σ T.τ ia

/-- The factor by the series of the row `r`. -/
def serFR (b : Bool) (T : FProg) (r : ℕ) (a ia x : Binary64) : Binary64 × Binary64 :=
  serR b T.co (sS b T r a ia) (if r = 4 then yS3 a x else yS4 a x) a ia

/-- `s` from the table's coefficients. -/
theorem sArg_ok (b : Bool) {C : AC} {T : FProg} {B : Sb} (HS : SAt T.σ T.τ C B) {a ia : Binary64} {t : ℝ} (fi : Fin64 ia) (a1 : 1 ≤ val a) (hi : |val ia * val a - 1| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 400) (ht : |t| ≤ 2)
    (hu : 1 / val a = (C.A + C.B * t) / 2 ^ C.i) : |(B.A + B.B * t) / B.E| ≤ 1 ∧ ArgOK 80 (sArg b T.σ T.τ ia) ((B.A + B.B * t) / B.E) := by
  obtain ⟨s4, s1, hs⟩ := HS.at ht hu
  obtain ⟨f1, e1⟩ := sArg_near b fi HS.fσ HS.fτ a1 hi s4 s1
  rw [hs]
  exact ⟨s1, f1, e1.trans (by norm_num), sArg_grid b fi HS.fσ HS.fτ a1 hi s4 s1 HS.gs.1 HS.gs.2.1 HS.gs.2.2.1⟩

/-- **The series for `a ≥ 1`.** -/
theorem ser_rows (b : Bool) {r : ℕ} (hr : r < 5) {a ia x E El : Binary64} (fa : Fin64 a) (fi : Fin64 ia) (fx : Fin64 x) (vi : val ia = Model.roundAt fmt (1 / val a))
    (hi : |val ia * val a - 1| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 400) (x0 : 0 < val x) (hc : cellR r (val a)) (x1 : val x ≤ val a / loR r)
    (HE : ENear E El (val a * phi (val x / val a))) (hE : val E ≤ 760)
    (eE : |val E + val El - val a * phi (val x / val a)| ≤ 1 / 2 ^ 69 * val a + 1 / 2 ^ 67 * (val a * phi (val x / val a))) :
    Fac false (val a) (val x) E El (serFR b ((rowsOf GammaInc.F64.Data.T).F r) r a ia x).1 (serFR b ((rowsOf GammaInc.F64.Data.T).F r) r a ia x).2 := by
  interval_cases r
  · obtain ⟨h1, h2⟩ : 1 ≤ val a ∧ val a ≤ 2 := by simpa [cellR] using hc
    have x1' : val x ≤ val a / 2 := by simpa [loR] using x1
    obtain ⟨t, ht, hu⟩ := Cell0.par h1 h2
    have hs : |((Cell0.fsb.A : ℝ) + Cell0.fsb.B * t) / Cell0.fsb.E| ≤ 1 ∧ ArgOK 12 ((d64 4616189618054758400 - (a + a) - a) * ia) (((Cell0.fsb.A : ℝ) + Cell0.fsb.B * t) / Cell0.fsb.E) := by
      obtain ⟨k1, -⟩ := sArg_ok b Cell0.fsat fi h1 hi ht hu
      obtain ⟨f, e, g⟩ := s0_near fa fi h1 h2 vi
      have v : ((Cell0.fsb.A : ℝ) + Cell0.fsb.B * t) / Cell0.fsb.E = 4 / val a - 3 := by
        rw [div_eq_mul_one_div 4 (val a), hu]; simp only [Cell0.fsb, Cell0.cell]; push_cast; ring
      exact ⟨k1, f, by rw [v]; exact e.trans (by norm_num), g⟩
    unfold serFR sS
    rw [Cert.Rows.f0]
    exact ser4_fac b Cell0.isOn ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ (A0 := 1) (m := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (Cert.Ser0.certA b) (Cert.Ser0.certB b) (Cert.Ser0.certC b)
      (by constructor <;> norm_num) (by norm_num) ht hu hs.1 hs.2 fa fi fx (by norm_num) h1 (h2.trans (by norm_num)) hi x0 x1' HE hE eE
  · obtain ⟨h1, h2⟩ : 2 ≤ val a ∧ val a ≤ 4 := by simpa [cellR] using hc
    have x1' : val x ≤ val a / 2 := by simpa [loR] using x1
    obtain ⟨t, ht, hu⟩ := Cell1.par h1 h2
    have hs := sArg_ok b Cell1.fsat fi (by linarith only [h1]) hi ht hu
    unfold serFR sS
    rw [Cert.Rows.f1]
    exact ser4_fac b Cell1.isOn ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ (A0 := 2) (m := 2 / 3) (by norm_num) (by norm_num) (by norm_num) (Cert.Ser1.certA b) (Cert.Ser1.certA b) (Cert.Ser1.certC b)
      (by constructor <;> norm_num) (by norm_num) ht hu hs.1 hs.2 fa fi fx (by norm_num) h1 (h2.trans (by norm_num)) hi x0 x1' HE hE eE
  · obtain ⟨h1, h2⟩ : 4 ≤ val a ∧ val a ≤ 8 := by simpa [cellR] using hc
    have x1' : val x ≤ val a / 2 := by simpa [loR] using x1
    obtain ⟨t, ht, hu⟩ := Cell2.par h1 h2
    have hs := sArg_ok b Cell2.fsat fi (by linarith only [h1]) hi ht hu
    unfold serFR sS
    rw [Cert.Rows.f2]
    exact ser4_fac b Cell2.isOn ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ (A0 := 4) (m := 4 / 5) (by norm_num) (by norm_num) (by norm_num) (Cert.Ser2.certA b) (Cert.Ser2.certA b) (Cert.Ser2.certC b)
      (by constructor <;> norm_num) (by norm_num) ht hu hs.1 hs.2 fa fi fx (by norm_num) h1 (h2.trans (by norm_num)) hi x0 x1' HE hE eE
  · obtain ⟨h1, h2⟩ : 8 ≤ val a ∧ val a ≤ 16 := by simpa [cellR] using hc
    have x1' : val x ≤ val a / 2 := by simpa [loR] using x1
    obtain ⟨t, ht, hu⟩ := Cell3.par h1 h2
    have hs := sArg_ok b Cell3.fsat fi (by linarith only [h1]) hi ht hu
    unfold serFR sS
    rw [Cert.Rows.f3]
    exact ser4_fac b Cell3.isOn ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ (A0 := 8) (m := 8 / 9) (by norm_num) (by norm_num) (by norm_num) (Cert.Ser3.certA b) (Cert.Ser3.certA b) (Cert.Ser3.certC b)
      (by constructor <;> norm_num) (by norm_num) ht hu hs.1 hs.2 fa fi fx (by norm_num) h1 (h2.trans (by norm_num)) hi x0 x1' HE hE eE
  · obtain ⟨h1, h2⟩ : 16 ≤ val a ∧ val a ≤ 2 ^ 498 := by simpa [cellR] using hc
    have x1' : val x ≤ val a / 4 := by simpa [loR] using x1
    obtain ⟨t, ht, hu⟩ := Cell4.par h1 h2
    have hs := sArg_ok b Cell4.fsat fi (by linarith only [h1]) hi ht hu
    unfold serFR sS
    rw [Cert.Rows.f4]
    exact ser3_fac b Cell4.isOn ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ (Cert.Ser4.certA b) (by norm_num) (by norm_num) ht hu hs.1 hs.2 fa fi fx h1 h2 hi x0 x1' HE hE eE

end Mathri.Special.GammaIncInv.F64
