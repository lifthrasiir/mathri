/-
The accurate path of the binary64 `log_in`: `cr`'s `T' = ⌊|S1 - S2|·C/2^256⌋` (`Mathri.Log.lnT`),
truncated toward zero by `log2_in`'s output (`Mathri.Log2.l64OutTZ`): its word `c` has
`log x - c` of the sign of `c`, and its ends enclose `log x` under `Mathri.TMD.log_in_tmd`
(`lnAccIn_encl`), off `x = 1`.
-/
module

public import Mathri.Log.F64.CR.Acc
public import Mathri.Log2.F64.IN.AccOut
public import Mathri.Log.F64.IN.TMD

@[expose] public section

namespace Mathri.Log

open Mathri.F64 Mathri.Log2 FloatLib.Floats

/-- **The accurate path of `log_in`**: the truncated word from the word `W`. -/
def lnAccIn (D : L64AccData) (W : ℕ) : ℕ :=
  l64OutTZ (lnT (l64AccKer D W).1 (l64AccKer D W).2) (decide ((l64AccKer D W).1 < (l64AccKer D W).2))

set_option maxRecDepth 8000 in
/-- **The accurate path of `log_in` encloses `log x`** (axiom `Mathri.TMD.log_in_tmd`), on every
finite `x > 0` but `1`. -/
theorem lnAccIn_encl {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) (htmd : Mathri.TMD.LogInTMD) {x : Binary64} (hx : Fin64 x)
    (hpos : 0 < val x) (h1 : val x ≠ 1) :
    lnAccIn D (l64AccW x) < 2 ^ 64 ∧
      Fin64 (ExecFloat.Binary.ofNatBits (lnAccIn D (l64AccW x)) : Binary64) ∧
      Encl (endsSF (ExecFloat.Binary.ofNatBits (lnAccIn D (l64AccW x)))
          (BitVec.ofNat 64 (lnAccIn D (l64AccW x)))).1
        (endsSF (ExecFloat.Binary.ofNatBits (lnAccIn D (l64AccW x)))
          (BitVec.ofNat 64 (lnAccIn D (l64AccW x)))).2 (Real.log (val x)) := by
  have hax := htmd x hx hpos h1
  unfold Mathri.TMD.logB at hax
  obtain ⟨-, -, -, -, hY0⟩ := l64Main_spec hI hx hpos
  have hYb := (abs_logb2_le64 hx hpos).trans (show (1074 : ℝ) ≤ 1075 by norm_num)
  obtain ⟨-, hE⟩ := l64AccKer_err hI hD hx hpos
  obtain ⟨hl1, hl0⟩ := ln_bounds hYb hY0
  rw [Mathri.Real.log_eq_logb2] at hax ⊢
  have hYl : 1 / 2 ^ 55 ≤ |Real.logb 2 (val x) * Real.log 2| := by
    rcases hl0 with h0 | h
    · exfalso
      obtain ⟨f0, v0⟩ := Mathri.F64.zero64_spec
      have := hax _ f0
      rw [v0, h0] at this
      norm_num at this
    · exact h
  exact l64OutTZ_encl hl1 hYl (lnT_err hYb hY0 hE) hax

end Mathri.Log
