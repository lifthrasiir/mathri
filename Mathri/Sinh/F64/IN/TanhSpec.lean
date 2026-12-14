/-
**The binary64 `tanh_in` keeps its promise** (`tanhInFnG_spec`, axiom `Mathri.TMD.tanh_in_tmd`):
`Mathri.Sinh.hypInFnG_main` (odd) on the paths of `Mathri.Sinh.F64.IN.TanhPath`, `[x, pred x]`
toward `0` below `2^-26` (`Mathri.Sinh.tanh_tiny_encl`), `1 - 2^-53` from `19` on
(`Mathri.Sinh.thInBig_trunc`), `[±1, ±1]` at `±∞`.
-/
module

public import Mathri.Sinh.F64.IN.TanhPath
public import Mathri.Sinh.F64.IN.Promise
import Mathri.Sinh.F64.IN.Tiny
import Mathri.Sinh.F64.IN.CoshPath
import Mathri.Sinh.Spec
import Mathri.F64.Abs
import Mathri.F64.Sign
import Mathri.F64.Word
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.Exp Mathri.Exp2 Mathri.F64 FloatLib.Floats

set_option maxRecDepth 100000 in
/-- **`tanh_in` keeps its promise**, on any kernel, polynomial path and remainder that the fast
paths admit. -/
theorem tanhInFnG_spec {kerIR : Ker64IR} {ker : Ker64} {polyIR : {Γ : List Ty} → Exp (.f64 :: Γ) .f64}
    {remIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64}
    {poly : Binary64 → Binary64} {rem : Binary64 → Binary64 → Binary64 → Binary64}
    (hf : HypFastIR (thInFastIR kerIR polyIR remIR) (thInFastK ker poly rem)) (hK : ChKerGood ker)
    (hpoly : ∀ a : Binary64, Fin64 a → 1 / 2 ^ 27 ≤ val a → val a < 1 / 8 →
      ¬ Fin64 (poly a) ∨ TruncOK (poly a) (Real.tanh (val a)))
    (hrem : ThDivPairGood rem) {I : ℕ} (hI : AE64Inst I) {E : A64Data} (hE : A64DataOK E = true)
    (hEL : A64LinOK E = true) {D : Mathri.Atan.ArcAccData} (hD : Mathri.Atan.ArcAccInst D)
    (hL : Mathri.Atan.ArcLinOK D = true) (name : String) :
    TanhSpec64In (tanhInFnG kerIR polyIR remIR I E D name).run := by
  have hrun := hypInFnG_run (odd := true) (tinyW := wTinyIn64) (bigW := wThBigIn)
    (bigC := 0x3fefffffffffffff#64) (tiny := thInTinyIR) (inf := thInInfIR) (acc := thInAccIR I E D)
    hf name
  unfold tanhInFnG
  have htw : wTinyIn64.toNat = 0x3e50000000000000 := rfl
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · by_cases ht : wTinyIn64.toNat ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63
    · exact hypInFnG_main hf (f := Real.tanh) (fun t => by simp [Real.tanh_neg])
        (thInFast_ok hK hpoly hrem) (thInAccIR_ok hI hE hEL hD hL) thInBig_trunc name hx ht
    · have hfw := (fin_iff_word64 x).1 hx
      have hw := toNatBits_lt64 x
      have hab := (word_cmp hx (c := 0x3e50000000000000) (by norm_num)).1 (by omega)
      rw [wordAbs_tinyIn] at hab
      rw [hrun x]
      have c1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < (0x7ff0000000000000#64).toNat := by
        rw [show (0x7ff0000000000000#64).toNat = 2047 * 2 ^ 52 from rfl]; omega
      have c2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTinyIn64.toNat := by omega
      simp only [word64_abs_toNat, c1, c2, ↓reduceIte]
      simp only [thInTinyIR, Exp.evalP, Env.get, endsSIR_eval]
      exact tanh_tiny_encl hx hab
  · rw [hrun]; unfold inf64 one64; simp +decide [thInInfIR, Exp.evalP]
  · rw [hrun]; unfold ninf64 none64; simp +decide [thInInfIR, Exp.evalP]
  · have hn := sp64_nan_word hx
    rw [hrun x]
    have c1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < (0x7ff0000000000000#64).toNat := by
      rw [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega
    have c2 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < (0x7ff0000000000001#64).toNat := by
      rw [show (0x7ff0000000000001#64).toNat = 0x7ff0000000000001 from rfl]; omega
    simp only [word64_abs_toNat, c1, c2, ↓reduceIte]
    exact ⟨by decide, by decide⟩
  · have hz := mag_zero hx h0
    have hz' : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0 := by
      have := congrArg BitVec.toNat hz
      rwa [and_mask, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by norm_num)] at this
    have hzn := mag_zero (neg_fin hx) (by rw [val_neg hx, h0, neg_zero])
    rw [hrun x]
    have c1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < (0x7ff0000000000000#64).toNat := by
      rw [hz']; decide
    have c2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTinyIn64.toNat := by rw [hz', htw]; norm_num
    simp only [word64_abs_toNat, c1, c2, ↓reduceIte]
    simp only [thInTinyIR, Exp.evalP, Env.get, endsSIR_eval]
    rw [endsSF_zero_mag x hzn]

end Mathri.Sinh
