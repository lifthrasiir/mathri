/-
`mathri_atan2pif_in` with FMA (docs/atan2pif.md): the rows of `mathri_atan2pif_cr` and the neighbour
test (`Mathri.Atan2.Row.rowInFn32`), and the program of `Mathri.Atanpi.F32.IN.Atan2Gen` where the test
fails and outside the rows, called as a cold function, which alone needs the axiom
`Mathri.TMD.atan2pif_tmd`.
-/
module

public import Mathri.Atanpi.F32.IN.Atan2Gen
public import Mathri.Atanpi.F32.IN.Atan2RowPoly
public import Mathri.Atan2.Row.In32
import Mathri.Atan2.F32.CR.Row.Spec
import Mathri.Atanpi.F32.IN.Atan2Near

@[expose] public section

namespace Mathri.Atanpi.F32.IN.Atan2Row

open Mathri.Atan2 Mathri.Atan2.Row Mathri.Atanpi Mathri.F32

/-- `mathri_atan2pif_in`. -/
def certified : CertifiedAtan2pifIn where
  fn := rowInFn32 CR.Atan2Row.Data.K true Atan2RowPoly.pe Atan2Gen.certified.fn "atan2pif_in_slow"
    "mathri_atan2pif_in"
  theorem_ := "Mathri.Atanpi.F32.IN.Atan2Row.certified"
  sound := by
    have h := rowInFn32_moved CR.Atan2Row.tab (by decide +kernel) (by decide +kernel) (by decide +kernel)
      Atan2RowPoly.pe_ok Atan2RowPoly.poly (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) true Atan2Gen.certified.fn "atan2pif_in_slow" "mathri_atan2pif_in"
    obtain ⟨s1, s2, s3⟩ := Atan2Gen.certified.sound
    refine ⟨fun y x hy hx hy0 hx0 => ?_,
      ends_of_slow (fun y x => (h y x).imp (congrArg Prod.fst)
        fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) s2,
      ends_of_slow (fun y x => (h y x).imp (congrArg Prod.snd)
        fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) s3⟩
    rcases h y x with h | ⟨-, -, -, -, y', x', hm, h⟩
    · rw [h]; exact s1 y x hy hx hy0 hx0
    · unfold atan2piR
      rw [← one_div_mul_eq_div]
      rcases hm with ⟨e1, e2⟩ | ⟨-, ⟨e, a, b, c, d⟩ | ⟨e, a, b, c, d, g⟩⟩
      · rwa [e1, e2] at h
      · rw [e] at h
        obtain ⟨C, n, hC, h1, hs⟩ := near_half hy0 hx0 a b c d
        exact near_enclX hC h1 hs h
      · rw [e] at h
        obtain ⟨C, n, hC, h1, hs⟩ := near_one hy0 b a c d g
        exact near_enclX hC h1 hs h

end Mathri.Atanpi.F32.IN.Atan2Row
