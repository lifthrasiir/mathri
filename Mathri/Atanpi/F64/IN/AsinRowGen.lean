/-
`mathri_asinpi_in` with FMA: the first stage of `mathri_asinpi_cr` and the neighbour test with the margin of
its row kernel (`Mathri.Atanpi.rowInF`) on `2^-32 ≤ |x| < 1`, `x/π` for a
tiny `x` (`Mathri.Atanpi.tnSlowF`, and `subSlowF` where the ends are multiples of `2^-1074`), and the program of
`Mathri.Atanpi.F64.IN.AsinGen` as the slow path, which alone needs the axiom
`Mathri.TMD.asinpi_in_tmd`. About 1% of the inputs take it.
-/
module

public import Mathri.Atanpi.F64.IN.AsinGen
public import Mathri.Atanpi.F64.IN.RowKer
public import Mathri.Atanpi.F64.TnFn
public import Mathri.Atanpi.F64.IN.SubFn
import Mathri.Atanpi.F64.IN.SubSpec
import Mathri.Atan.F64.FnEval
import Mathri.Atan.F64.SpecWord
import Mathri.Atanpi.F64.IN.RowNear
import Mathri.Atanpi.F64.P0.AsinSpec
import Mathri.Atanpi.F64.TnSpec

@[expose] public section

namespace Mathri.Atanpi.F64.IN.AsinRowGen

open Mathri.IR Mathri.F64 Mathri.Atan Mathri.Atanpi FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `s` and `L` with the sign of `x`, and the multiplier. -/
def triple (W : RkW) (x : Binary64) : Binary64 × Binary64 × Binary64 :=
  let a := d64 (absW x).toNat
  (a64Sgn (asinRkK W a).1 x, a64Sgn (asinRkK W a).2 x, rowM a)

/-- Its program, on `[|x|'s word, x's word, x]`. -/
def tripleIR (W : RkW) : Exp [.u64, .u64, .f64] (.tup [.f64, .f64, .f64]) :=
  .let_ "a" (.ofBits64 (v# 0)) (asinRowIR W)

theorem tripleIR_eval (W : RkW) (x : Binary64) :
    (tripleIR W).evalP a64XPool (.cons (absW x) (.cons (bits64 x) (.cons x .nil))) =
      ((triple W x).1, (triple W x).2.1, (triple W x).2.2, ()) :=
  (a64let_eval _ _ _ _).trans (asinRowIR_eval _ _ _ _ _)

private theorem triple_near {x : Binary64} (hx : Fin64 x)
    (h0 : 0x3df0000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3ff0000000000000) :
    RowNear (triple CR.RowGen.W x).1 (triple CR.RowGen.W x).2.1 (triple CR.RowGen.W x).2.2
      (asinpiR (val x)) := by
  have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
  obtain ⟨fa, -, va, -⟩ := sp64_abs hx hn
  unfold triple
  have hv : asinpiR (val x) = (if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 1 else -1) *
      asinpiR (val (d64 (absW x).toNat)) := by
    rw [sp64_val_sign hx hn, va]
    split_ifs
    · rw [one_mul, one_mul]
    · rw [neg_one_mul, neg_one_mul, asinpiR_neg]
  rw [hv]
  refine rowNear_sgn (asinpi_near fa ?_ ?_)
  · rw [va]; refine le_trans (le_of_eq ?_) (sp64_le (by norm_num) h0); unfold wordAbs; norm_num
  · rw [va, ← sp64_wa_one]; exact sp64_lt hn h1

/-- `mathri_asinpi_in` with FMA. -/
def asinpi_in : CertifiedAsinpiIn where
  fn := ⟨"mathri_asinpi_in", rowInIR 0x3df0000000000000#64 0x0200000000000000#64
    (tripleIR CR.RowGen.W) (tnSlowIR false (subSlowIR (AsinGen.asinpi_in.fn.cold "asinpi_in_full")))⟩
  theorem_ := "Mathri.Atanpi.F64.IN.AsinRowGen.asinpi_in"
  sound := by
    rw [rowInIR_run (rest64_tn false (rest64_sub (rest64_cold _ _))) _ (tripleIR_eval _)]
    obtain ⟨h, h1, h2⟩ := AsinGen.asinpi_in.sound
    have out : ∀ x : Binary64, ¬ (4 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3ff0000000000000) →
        rowInF 0x3df0000000000000#64 0x0200000000000000#64 (triple CR.RowGen.W)
          (tnSlowF false (subSlowF AsinGen.asinpi_in.fn.run)) x = AsinGen.asinpi_in.fn.run x := fun x hx =>
      (rowInF_out (lo := 0x3df0000000000000#64) (len := 0x0200000000000000#64) _ _ (by decide) fun h =>
        hx ⟨le_trans (by decide) h.1, h.2⟩).trans
        ((tnSlowF_out _ _ fun h => hx ⟨le_trans (by norm_num) h.1, lt_trans h.2 (by norm_num)⟩).trans
          (subSlowF_out _ fun h => hx ⟨h.1, lt_trans h.2 (by norm_num)⟩))
    refine ⟨fun x hx hx1 => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
    · exact rowInF_encl (by decide) (fun k0 k1 => triple_near hx k0 k1)
        (tnSlowF_spec false tnReal_asinpi (subSlowF_spec (h x hx hx1)))
    · rw [out x (fun hc => hx (sp64_dom (by unfold wOne64; omega)))]; exact h1 x hx
    · rw [out x (by rw [sp64_zero hx h0]; omega)]; exact h2 x hx h0

end Mathri.Atanpi.F64.IN.AsinRowGen
