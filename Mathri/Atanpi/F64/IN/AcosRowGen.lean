/-
`mathri_acospi_in` with FMA: the first stage of `mathri_acospi_cr` and the neighbour test with the margin of
its row kernel (`Mathri.Atanpi.rowInF`) on `3·2^-54 ≤ |x| < 1`, constants below, where the value is within an
ulp of `1/2` (`Mathri.Atanpi.constF64`), and the program of `Mathri.Atanpi.F64.IN.AcosGen` as the slow path,
which alone needs the axiom `Mathri.TMD.acospi_in_tmd`. About 0.5% of the inputs take it.
-/
module

public import Mathri.Atanpi.F64.IN.AcosGen
public import Mathri.Atanpi.F64.IN.RowKer
import Mathri.Atanpi.F64.IN.ConstSpec
import Mathri.Atan.F64.FnEval
import Mathri.Atan.F64.SpecWord
import Mathri.Atanpi.F64.IN.RowNear
import Mathri.Atanpi.F64.P0.AsinSpec

@[expose] public section

namespace Mathri.Atanpi.F64.IN.AcosRowGen

open Mathri.IR Mathri.F64 Mathri.Atan Mathri.Atanpi FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `s`, `L` and the multiplier. -/
def triple (W : RkW) (x : Binary64) : Binary64 × Binary64 × Binary64 :=
  let a := d64 (absW x).toNat
  ((acosRkK W a x).1, (acosRkK W a x).2, rowM a)

/-- Its program, on `[|x|'s word, x's word, x]`. -/
def tripleIR (W : RkW) : Exp [.u64, .u64, .f64] (.tup [.f64, .f64, .f64]) :=
  -- [x, ax, ux, x], then [a, x, ax, ux, x]
  .let_ "x" (v# 2) (.let_ "a" (.ofBits64 (v# 1)) (acosRowIR W))

theorem tripleIR_eval (W : RkW) (x : Binary64) :
    (tripleIR W).evalP a64XPool (.cons (absW x) (.cons (bits64 x) (.cons x .nil))) =
      ((triple W x).1, (triple W x).2.1, (triple W x).2.2, ()) :=
  (a64let_eval _ _ _ _).trans ((a64let_eval _ _ _ _).trans (acosRowIR_eval _ _ _ _))

private theorem triple_near {x : Binary64} (hx : Fin64 x)
    (h0 : 0x3ca8000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3ff0000000000000) :
    RowNear (triple CR.RowGen.W x).1 (triple CR.RowGen.W x).2.1 (triple CR.RowGen.W x).2.2
      (acospiR (val x)) := by
  have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
  obtain ⟨fa, -, va, hxa⟩ := sp64_abs hx hn
  unfold triple
  refine acospi_near fa hx (by rw [va]; exact hxa) ?_ ?_
  · rw [va]; exact wordAbs_pos _
  · rw [va, ← sp64_wa_one]; exact sp64_lt hn h1

/-- `mathri_acospi_in` with FMA. -/
def acospi_in : CertifiedAcospiIn where
  fn := ⟨"mathri_acospi_in", rowInIR 0x3ca8000000000000#64 0x0348000000000000#64
    (tripleIR CR.RowGen.W) (constSlow64IR 1#64 0x3ca7ffffffffffff#64
      (0x3fe0000000000000#64, 0x3fe0000000000001#64) (0x3fdfffffffffffff#64, 0x3fe0000000000000#64)
      AcosGen.acospi_in.fn "acospi_in_full")⟩
  theorem_ := "Mathri.Atanpi.F64.IN.AcosRowGen.acospi_in"
  sound := by
    rw [rowInIR_run (rest64_const _ _ _ _ _ _) _ (tripleIR_eval _)]
    obtain ⟨h, h1⟩ := AcosGen.acospi_in.sound
    have l : (1#64).toNat = 1 ∧ (0x3ca7ffffffffffff#64).toNat = 0x3ca7ffffffffffff := ⟨rfl, rfl⟩
    have l' : (0x3ca8000000000000#64).toNat = 0x3ca8000000000000 ∧
      (0x0348000000000000#64).toNat = 0x0348000000000000 := ⟨rfl, rfl⟩
    refine ⟨fun x hx hx1 => ?_, fun x hx => ?_⟩
    · exact rowInF_encl (by decide) (fun k0 k1 => triple_near hx k0 k1) (acospi_const hx (h x hx hx1))
    · have hw : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3ff0000000000000 := fun hc =>
        hx (sp64_dom (by unfold wOne64; omega))
      rw [rowInF_out _ _ (by decide) (by rw [l'.1, l'.2]; omega),
        constF64_slow (by decide) _ _ _ (by rw [l.1, l.2]; omega)]
      exact h1 x hx

end Mathri.Atanpi.F64.IN.AcosRowGen
