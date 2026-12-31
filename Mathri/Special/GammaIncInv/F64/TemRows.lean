/-
Temme's form for the rows of the tables (`tem_rows`).
-/
module

public import Mathri.Special.GammaIncInv.F64.TemFac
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

/-- **Temme's form for `a ≥ 1`.** -/
theorem tem_rows (b : Bool) {r : ℕ} (hr : r < 5) {sg a ia x E El : Binary64} (fa : Fin64 a) (fi : Fin64 ia) (fx : Fin64 x) (fs : Fin64 sg)
    (hi : |val ia * val a - 1| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 400) (hc : cellR r (val a)) (x1 : val a / loR r ≤ val x) (x2 : val x ≤ 4 * val a)
    (HE : ENear E El (val a * phi (val x / val a))) (hW : val a * phi (val x / val a) = 0 ∨ 1 / 2 ^ 112 ≤ val a * phi (val x / val a)) (hE : val E ≤ 760) :
    TemF b ((rowsOf GammaInc.F64.Data.T).S r) sg a ia x E El := by
  interval_cases r
  · have hc' : 1 ≤ val a ∧ val a ≤ 2 := by simpa [cellR] using hc
    have x1' : val a / 2 ≤ val x := by simpa [loR] using x1
    obtain ⟨t, ht, hu⟩ := Cell0.par hc'.1 hc'.2
    rw [Cert.Rows.s0]
    exact tem_fac b Cell0.isOn ⟨rfl, rfl, rfl, rfl, rfl⟩ Cell0.sat ⟨rfl, rfl, rfl⟩ rfl Cell0.certL Cell0.certM Cell0.certF (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (.inl (by norm_num)) fa fi fx fs (by linarith only [hc'.1]) (by linarith only [hc'.2]) ht hu hi x1' x2 HE hW hE
  · have hc' : 2 ≤ val a ∧ val a ≤ 4 := by simpa [cellR] using hc
    have x1' : val a / 2 ≤ val x := by simpa [loR] using x1
    obtain ⟨t, ht, hu⟩ := Cell1.par hc'.1 hc'.2
    rw [Cert.Rows.s1]
    exact tem_fac b Cell1.isOn ⟨rfl, rfl, rfl, rfl, rfl⟩ Cell1.sat ⟨rfl, rfl, rfl⟩ rfl Cell1.certL Cell1.certM Cell1.certF (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (.inr ⟨by norm_num, by linarith only [hc'.1]⟩) fa fi fx fs (by linarith only [hc'.1]) (by linarith only [hc'.2]) ht hu hi x1' x2 HE hW hE
  · have hc' : 4 ≤ val a ∧ val a ≤ 8 := by simpa [cellR] using hc
    have x1' : val a / 2 ≤ val x := by simpa [loR] using x1
    obtain ⟨t, ht, hu⟩ := Cell2.par hc'.1 hc'.2
    rw [Cert.Rows.s2]
    exact tem_fac b Cell2.isOn ⟨rfl, rfl, rfl, rfl, rfl⟩ Cell2.sat ⟨rfl, rfl, rfl⟩ rfl Cell2.certL Cell2.certM Cell2.certF (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (.inr ⟨by norm_num, by linarith only [hc'.1]⟩) fa fi fx fs (by linarith only [hc'.1]) (by linarith only [hc'.2]) ht hu hi x1' x2 HE hW hE
  · have hc' : 8 ≤ val a ∧ val a ≤ 16 := by simpa [cellR] using hc
    have x1' : val a / 2 ≤ val x := by simpa [loR] using x1
    obtain ⟨t, ht, hu⟩ := Cell3.par hc'.1 hc'.2
    rw [Cert.Rows.s3]
    exact tem_fac b Cell3.isOn ⟨rfl, rfl, rfl, rfl, rfl⟩ Cell3.sat ⟨rfl, rfl, rfl⟩ rfl Cell3.certL Cell3.certM Cell3.certF (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (.inr ⟨by norm_num, by linarith only [hc'.1]⟩) fa fi fx fs (by linarith only [hc'.1]) (by linarith only [hc'.2]) ht hu hi x1' x2 HE hW hE
  · have hc' : 16 ≤ val a ∧ val a ≤ 2 ^ 498 := by simpa [cellR] using hc
    have x1' : val a / 4 ≤ val x := by simpa [loR] using x1
    obtain ⟨t, ht, hu⟩ := Cell4.par hc'.1 hc'.2
    rw [Cert.Rows.s4]
    exact temBig_fac b Cell4.isOn ⟨rfl, rfl, rfl, rfl, rfl⟩ Cell4.sat ⟨rfl, rfl, rfl⟩ rfl Cell4.certL Cell4.certM Cell4.certF (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) fa fi fx fs hc'.1 hc'.2 ht hu hi x1' x2 HE hW hE

end Mathri.Special.GammaIncInv.F64
