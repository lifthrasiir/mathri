/-
The faithful binary64 `sind`, `cosd` and `tand` without FMA, `mathri_{sin,cos,tan}d_p0` where the
target has none, with no axiom: the program of `Mathri.Special.Deg.dhFn` with the double-double `y·π/5760`
computed without FMA (`Mathri.Special.Deg.dhnDD`), on the kernels of `mathri_{sin,cos,tan}pi_p0` without FMA
(`Mathri.Pi.F64.NoFma`).
-/
module

public import Mathri.Special.Deg.F64.NoFma.Red
public import Mathri.Pi.F64.NoFma
import Mathri.Sin.F64.TableData
public import Mathri.Tan.F64.TableRot
import Mathri.Sin.F64.CR.FastTable

@[expose] public section

namespace Mathri.Special.Deg

open Mathri.Pi Mathri.Sin Mathri.Tan Mathri.F64 Mathri.IR Mathri.NoFma FloatLib.Floats
open Formats.BinaryInterchange

/-- `dhKt dhnDD` on the kernel program `kerIR`. -/
def dhnKtIR (kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64) {Γ : List Ty} :
    Exp (.u32 :: .f64 :: Γ) .f64 :=
  -- [p, i, y, …]
  .let_ "p" (.mul64 (hiIR (.f64 wQ1) 27) (hiIR (v# 1) 26)) <|
  -- [l, p, i, y, …]
  .let_ "l" (.add64 (.add64 (.mul64 (hiIR (.f64 wQ1) 27) (.sub64 (v# 2) (hiIR (v# 2) 26)))
      (.mul64 (.sub64 (.f64 wQ1) (hiIR (.f64 wQ1) 27)) (v# 2))) (.mul64 (v# 2) (.f64 wQ2))) <|
  -- [i, l, p, i, y, …]
  .let_ "i" (v# 2) <|
  -- [rh, i, l, p, i, y, …]
  .let_ "rh" (.add64 (v# 2) (v# 1)) <|
  -- [rl, rh, i, l, p, i, y, …]
  .let_ "rl" (.add64 (.sub64 (v# 3) (v# 0)) (v# 2)) kerIR

theorem dhnKtIR_eval {kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hk : D1KerIR kerIR ker) :
    KtIR (fun {_} => dhnKtIR kerIR) (dhKt dhnDD ker) := by
  intro Γ i y ρ
  simp only [dhnKtIR, hiIR, Exp.evalP, Env.get]
  rw [hk]
  unfold dhKt dhnDD hi hiWord
  rfl

end Mathri.Special.Deg

namespace Mathri.Special.Deg.F64.NoFma

open Mathri.Pi Mathri.Sin Mathri.Sin.F64.TableData Mathri.Cos Mathri.Tan Mathri.IR Mathri.NoFma

def sind_p0 : CertifiedDeg64 where
  which := .sin
  fn := dhFn (fun {_} => dhnKtIR (kerCall "sin_nf_kernel" (nfKerIR T.ws))) .sin "mathri_sind_p0"
  p := some 0
  theorem_ := "Mathri.Special.Deg.F64.NoFma.sind_p0"
  sound := dhFn_spec (dhnKtIR_eval (kerCall_eval _ (nfKerIR_eval T.ws)))
    (dhKt_ok dhnDD_ok (ppKerOKe_sin (nfKer_ok T_ok) (by norm_num) (by norm_num))) le_rfl _

def cosd_p0 : CertifiedDeg64 where
  which := .cos
  fn := dhFn (fun {_} => dhnKtIR (kerCallAt "sin_nf_kernel" (nfKerIR T.ws) 64#32)) .cos
    "mathri_cosd_p0"
  p := some 0
  theorem_ := "Mathri.Special.Deg.F64.NoFma.cosd_p0"
  sound := dhFn_spec (dhnKtIR_eval (kerCallAt_eval _ _ (nfKerIR_eval T.ws)))
    (dhKt_ok dhnDD_ok (ppKerOKe_cos (nfKer_ok T_ok) (by norm_num) (by norm_num))) le_rfl _

def tand_p0 : CertifiedDeg64 where
  which := .tan
  fn := dhFn (fun {_} => dhnKtIR (kerCall "tan_nf_kernel" (nfTanKerIR T.ws))) .tan "mathri_tand_p0"
  p := some 0
  theorem_ := "Mathri.Special.Deg.F64.NoFma.tand_p0"
  sound := dhFn_spec (dhnKtIR_eval (kerCall_eval _ (nfTanKerIR_eval T.ws)))
    (dhKt_ok dhnDD_ok (ppKerOKe_tanNf (nfTanKer_ok (nfCRKP_ok T_ok d1TabCR_ok)))) le_rfl _

end Mathri.Special.Deg.F64.NoFma
