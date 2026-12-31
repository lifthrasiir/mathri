/-
The fraction for the rows of the tables (`frac_rows`).
-/
module

public import Mathri.Special.GammaIncInv.F64.ProdFac
public import Mathri.Special.GammaInc.F64.Data
public import Mathri.Special.GammaInc.F64.Ties
public import Mathri.Special.GammaInc.F64.Main
import all Mathri.Special.GammaInc.F64.Cert.Cell0
import all Mathri.Special.GammaInc.F64.Cert.Cell1
import all Mathri.Special.GammaInc.F64.Cert.Cell2
import all Mathri.Special.GammaInc.F64.Cert.Cell3
import all Mathri.Special.GammaInc.F64.Cert.Cell4
import all Mathri.Special.GammaInc.F64.Cert.Rows
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Special.GammaInc Mathri.Special.GammaInc.F64

set_option exponentiation.threshold 2000

/-- **The fraction for `a ≥ 1`.** -/
theorem frac_rows (b : Bool) {r : ℕ} (hr : r < 5) : FracFOK b ((rowsOf GammaInc.F64.Data.T).C r) fun a x => cellR r a ∧ 4 * a ≤ x := by
  intro a ia x ix E El fa fi fx hi fix hx x2 hR HE hE
  obtain ⟨hc, h3⟩ := hR
  interval_cases r
  · obtain ⟨h1, h2⟩ : 1 ≤ val a ∧ val a ≤ 2 := by simpa [cellR] using hc
    obtain ⟨t, ht, hu⟩ := Cell0.par h1 h2
    rw [Cert.Rows.c0]
    exact fracC_fac b Cell0.isOn rfl Cell0.csat ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, .inl ⟨rfl, rfl, rfl, rfl, rfl⟩⟩ (Cell0.ccertM b) (by norm_num) (by norm_num) fa fi fx (by linarith only [h1]) (h2.trans (by norm_num)) ht hu hi fix hx h3 x2 HE hE
  · obtain ⟨h1, h2⟩ : 2 ≤ val a ∧ val a ≤ 4 := by simpa [cellR] using hc
    obtain ⟨t, ht, hu⟩ := Cell1.par h1 h2
    rw [Cert.Rows.c1]
    exact fracC_fac b Cell1.isOn rfl Cell1.csat ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, .inr (.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)⟩ (Cell1.ccertM b) (by norm_num) (by norm_num) fa fi fx (by linarith only [h1]) (h2.trans (by norm_num)) ht hu hi fix hx h3 x2 HE hE
  · obtain ⟨h1, h2⟩ : 4 ≤ val a ∧ val a ≤ 8 := by simpa [cellR] using hc
    obtain ⟨t, ht, hu⟩ := Cell2.par h1 h2
    rw [Cert.Rows.c2]
    exact fracC_fac b Cell2.isOn rfl Cell2.csat ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, .inr (.inr (.inl ⟨rfl, rfl, rfl, rfl, rfl⟩))⟩ (Cell2.ccertM b) (by norm_num) (by norm_num) fa fi fx (by linarith only [h1]) (h2.trans (by norm_num)) ht hu hi fix hx h3 x2 HE hE
  · obtain ⟨h1, h2⟩ : 8 ≤ val a ∧ val a ≤ 16 := by simpa [cellR] using hc
    obtain ⟨t, ht, hu⟩ := Cell3.par h1 h2
    rw [Cert.Rows.c3]
    exact fracC_fac b Cell3.isOn rfl Cell3.csat ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, .inr (.inr (.inl ⟨rfl, rfl, rfl, rfl, rfl⟩))⟩ (Cell3.ccertM b) (by norm_num) (by norm_num) fa fi fx (by linarith only [h1]) (h2.trans (by norm_num)) ht hu hi fix hx h3 x2 HE hE
  · obtain ⟨h1, h2⟩ : 16 ≤ val a ∧ val a ≤ 2 ^ 498 := by simpa [cellR] using hc
    obtain ⟨t, ht, hu⟩ := Cell4.par h1 h2
    rw [Cert.Rows.c4]
    exact fracC_fac b Cell4.isOn rfl Cell4.csat ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, .inr (.inr (.inr ⟨rfl, rfl, rfl, rfl, rfl⟩))⟩ (Cell4.ccertM b) (by norm_num) (by norm_num) fa fi fx (by linarith only [h1]) h2 ht hu hi fix hx h3 x2 HE hE

end Mathri.Special.GammaIncInv.F64
