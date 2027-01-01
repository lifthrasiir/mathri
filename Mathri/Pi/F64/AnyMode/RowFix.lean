/-
The faithful binary64 `sinpi` with FMA outside round-to-nearest: `Mathri.Pi.sinpiRowFn` with `Mathri.F64.fixDD`, and
at tiny arguments the rounded value of `cr` (`Mathri.Pi.sinCrEnds`), one FMA with its test beside it. Where the
test fails, or below `2^-1022`, runs the product truncated from above of the FMA-free program, cold.
-/
module

public import Mathri.Pi.F64.RowFar
import Mathri.Rsqrt.F64.CR.Any
import Mathri.F64.Word
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Pi

open Mathri.IR Mathri.Sin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- `sinpi` outside `[2^-60, 2^53)` within an ulp. -/
def sinFixEndsIR : Exp [.f64] .f64 := sinCrFarIR ⟨"", piNfOddEnds⟩ "sinpi_tiny"

/-- The value of `piNfOddEnds`. -/
private theorem odd_run (m : Mode) (x : Binary64) : (⟨"", piNfOddEnds⟩ : Fn1D).runM m x =
    if alt64Cond wAnPiTiny x then piNfSmall m x
      else ExecFloat.Binary.ofNatBits
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x8000000000000000#64).toNat := piNfOddEnds_evalM m _ x

/-- What rounds `v` in some mode is within an ulp of it. -/
private theorem round_acc {m : Mode} {v : ℝ} {y : Binary64} (hv : |v| ≤ 1) (h : IsRound m v y) :
    Fin64 y ∧ |val y - v| ≤ ulp v := by
  have g1 : OnGrid (1 : ℝ) := by simpa using onGrid_of_int 1 0 (by norm_num) (by norm_num)
  have b := abs_le.1 hv
  have vb := abs_le.2 (roundAtM_between m (onGrid_neg g1) g1 b.1 b.2)
  unfold IsRound at h
  rw [ite_eq_left (vb.trans pnf_one_le_maxR)] at h
  exact ⟨h.1, by rw [h.2.1]; exact Mathri.Rsqrt.F64.CR.Any.roundAt_err_ulp m v⟩

/-- **`sinpi` within an ulp** outside round-to-nearest. -/
theorem sinpiRowFix_alt64 {f : Fn1D} (hf : SinPiSpec64 f.run (some 0))
    {T : D1Tab} (hok : T.ok = true) (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true)
    {W : List (BitVec 64)} {Q : List (ℚ × ℚ)} (hW : rowsOK W T.ws T.qs Q = true) (name : String) (m : Mode) (hm : m.InC) :
    SinPiSpec64 (f.runAlt64 (sinpiRowFn W fixDDIR sinFixEndsIR name) wAnInf m) (some 0) := by
  have small : (m = .down ∨ m = .up ∨ m = .towardZero) → ∀ {x : Binary64}, Fin64 x → alt64Cond wAnPiTiny x → val x ≠ 0 →
      Acc64 (some 0) ((⟨"", piNfOddEnds⟩ : Fn1D).runM m x) (Real.sin (Real.pi * val x)) := fun hd x hx ht h0 => by
    rw [odd_run, ite_eq_left ht]
    exact pnf_acc le_rfl (piNfSmall_spec Real.sin_neg tiny_sin118 hd hx h0 ((piTiny_cond hx).1 ht))
  have zero : ∀ {x : Binary64}, Fin64 x → (val x = 0 ∨ ¬alt64Cond wPiNfAll x) →
      ExecFloat.Binary.toNatBits ((⟨"", piNfOddEnds⟩ : Fn1D).runM m x) = zeroOf64 x := fun {x} hx h => by
    rw [odd_run]
    by_cases ht : alt64Cond wAnPiTiny x
    · rw [ite_eq_left ht]
      exact piNfSmall_zero hx (h.resolve_right (not_not.2 (lt_trans ht (by decide +kernel)))) m
    · rw [ite_eq_right ht, toNatBits_ofNatBits64 _ (BitVec.isLt _), pnf_zeroW]
  refine sin_alt hf hok hcr hW hm (Z := fixDD m) (fun pool h l ρ => fixDDIR_evalM m pool h l ρ)
    (fun x => sinCrFarIR_evalM _ _ m x) (fun hd => fix_acc hd) (fun hd x hx ht h0 => ?_) (fun {x} hx h => ?_) name
  · split_ifs with hl hi
    · exact small hd hx ht h0
    · rcases sinCrEnds_spec m hx hl (.inl ht) with h | h | ⟨-, n, hn⟩
      · rw [h] at hi; exact absurd hi (by decide +kernel)
      · exact pnf_acc le_rfl (round_acc (Real.abs_sin_le_one _) h)
      · exact absurd (pi_int_zero ((piTiny_cond hx).1 ht) hn).2 h0
    · exact small hd hx ht h0
  · split_ifs with hl hi
    · exact zero hx h
    · have h0 : val x ≠ 0 := fun h0 => hl (by
        unfold alt64Cond; rw [word64_abs_toNat, an_word_of_val_zero hx h0]; decide)
      have hg := h.resolve_left h0
      exact sinCrEnds_zero m hx (fun ht => hg (lt_trans ht (by decide +kernel))) hg hi
    · exact zero hx h

end Mathri.Pi
