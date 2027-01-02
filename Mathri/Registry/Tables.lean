/-
The names of the library's tables. A table is known by its contents: the same list, whichever
constant of whichever family holds it, is one C array under one name, `mathri_tab_<name>` in
`table/<name>.c`. So each is listed once here; `mathri-emit` refuses a table with two names and a name
for two tables. A table that is not here is called by a hash of its contents.

A list of lists is a table for each, `<name>0`, `<name>1`, ….
-/
module

public import Mathri.Asinh.F32.CR.CellPoly.Inst
public import Mathri.Asinh.F32.CR.LK.Data
public import Mathri.Asinh.F32.CR.Tab.AcoshData
public import Mathri.Asinh.F32.CR.Tab.AsinhData
public import Mathri.Asinh.F32.P0.FastData
public import Mathri.Asinh.F64.CR.AtanhHalfData
public import Mathri.Atan.F32.CR.ArcRow.Data
public import Mathri.Atan.F32.CR.CellPoly.AcosGen
public import Mathri.Atan.F32.CR.CellPoly.AsinGen
public import Mathri.Atan.F32.CR.CellPoly.Gen
public import Mathri.Atan.F32.CR.CellPoly.SqAsinGen
public import Mathri.Atan.F32.CR.CellPoly.SqFn
public import Mathri.Atan.F32.CR.Row.Data
public import Mathri.Atan.F32.Data
public import Mathri.Atan.F32.IN.Gen
public import Mathri.Atan.F32.IN.Inst
public import Mathri.Atan.F32.P0.GeoAsinData
public import Mathri.Atan.F32.P0.GeoAtanData
public import Mathri.Atan.F32.P3.GeoAsinData
public import Mathri.Atan.F32.P6.GeoAtanData
public import Mathri.Atan.F64.CR.AccData
public import Mathri.Atan.F64.CR.GeoAsinData
public import Mathri.Atan.F64.CR.GeoAtanData
public import Mathri.Atan.F64.CR.LinBase
public import Mathri.Atan.F64.P0.Data
public import Mathri.Atan.F64.P0.GeoAsinData
public import Mathri.Atan.F64.P0.GeoAtanData
public import Mathri.Atan.F64.P18.GeoAsinData
public import Mathri.Atan.F64.P22.GeoAtanData
public import Mathri.Atan.F64.XData
public import Mathri.Atan2.F32.CR.Row.Data
public import Mathri.Atan2.F32.P12.Row
public import Mathri.Atan2.F64.CR.AccData
public import Mathri.Atan2.F64.CR.ZData
public import Mathri.Atan2.F64.CR.ZInst
public import Mathri.Atan2.F64.CR.ZLog
public import Mathri.Atanpi.F32.CR.AcosData
public import Mathri.Atanpi.F32.CR.ArcRow.Data
public import Mathri.Atanpi.F32.CR.AsinData
public import Mathri.Atanpi.F32.CR.Atan2Row.Data
public import Mathri.Atanpi.F32.P12.Atan2Row
public import Mathri.Atanpi.F32.CR.Data
public import Mathri.Atanpi.F32.CR.Row.Data
public import Mathri.Atanpi.F32.IN.AcosGen
public import Mathri.Atanpi.F32.IN.AsinGen
public import Mathri.Atanpi.F32.IN.Gen
public import Mathri.Atanpi.F64.CR.Atan2ZData
public import Mathri.Atanpi.F64.CR.Atan2ZGen
public import Mathri.Atanpi.F64.CR.RowData
public import Mathri.Atanpi.F64.CR.ZData
public import Mathri.Cbrt.Data
public import Mathri.Cbrt.F64.CR.D6Data
public import Mathri.Cos.F32.CR.CellPoly.Data
public import Mathri.Cos.F32.IN.Gen
public import Mathri.Emit.Lower.PayneHanek
public import Mathri.Erf.F32.CR.Estrin.Data
public import Mathri.Erf.F32.CR.Estrin.DirData
public import Mathri.Erf.F32.CR.Gen
public import Mathri.Erf.F32.Data
public import Mathri.Erf.F32.Row.Data
public import Mathri.Erf.F64.CR.AccData
public import Mathri.Erf.F64.CR.FastData
public import Mathri.Erf.F64.CR.LinCell
public import Mathri.Erf.F64.Data
public import Mathri.Erf.F64.P4.Data
public import Mathri.Erf.F64.P4.Row.Data
public import Mathri.Erf.F64.Row.Data
public import Mathri.Erfc.F32.CR.Estrin.Data
public import Mathri.Erfc.F32.CR.Estrin.DirData
public import Mathri.Erfc.F32.CR.Gen
public import Mathri.Erfc.F32.Data
public import Mathri.Erfc.F32.P16.Data
public import Mathri.Erfc.F32.P5.Data
public import Mathri.Erfc.F32.Row.Data
public import Mathri.Erfc.F64.CR.AccData
public import Mathri.Erfc.F64.CR.FastData
public import Mathri.Erfc.F64.CR.LinAcc
public import Mathri.Erfc.F64.CR.SmallData
public import Mathri.Erfc.F64.Data
public import Mathri.Erfc.F64.Row.Data
public import Mathri.Exp.F32.CR.Gen
public import Mathri.Exp.F32.IN.Gen
public import Mathri.Exp10.F32.CR.Gen
public import Mathri.Exp10.F32.IN.Data
public import Mathri.Exp10.F64.IN.Fn
public import Mathri.Exp10m1.F32.CR.Gen
public import Mathri.Exp10m1.F32.Data
public import Mathri.Exp10m1.F64.IN.Fn
public import Mathri.Exp2.F32.AnyMode.Tab32
public import Mathri.Exp2.F32.CR.Gen
public import Mathri.Exp2.F32.CR.Tab128
public import Mathri.Exp2.F32.CR.Tab256
public import Mathri.Exp2.F32.IN.Gen
public import Mathri.Exp2.F32.Inst
public import Mathri.Exp2.F32.P0.NoFma.Data
public import Mathri.Exp2.F64.AnyMode.Data
public import Mathri.Exp2.F64.CR.LinKernel
public import Mathri.Exp2.F64.CR.LinRed
public import Mathri.Exp2.F64.CR.QuickData
public import Mathri.Exp2.F64.CR.QuickHData
public import Mathri.Exp2.F64.Data
public import Mathri.Exp2.F64.FastPre
public import Mathri.Exp2.F64.P0.Data
public import Mathri.Exp2.F64.P1.Data
public import Mathri.Exp2m1.F32.CR.Gen
public import Mathri.Expm1.F32.IN.Data
public import Mathri.F32.CellPoly
public import Mathri.Hypot.F64.CR.FastTab
public import Mathri.IR.LinLimb
public import Mathri.IR.LinWord
public import Mathri.Lgamma.F32.CR.Estrin.Data
public import Mathri.Lgamma.F32.CR.Exc
public import Mathri.Lgamma.F32.P0.Exc
public import Mathri.Lgamma.F64.CR.FastData
public import Mathri.Lgamma.F64.CR.FastIR
public import Mathri.Lgamma.F64.CR.FastIRPath
public import Mathri.Lgamma.F64.CR.LinCell
public import Mathri.Lgamma.F64.CR.LinStir
public import Mathri.Lgamma.F64.CR.LinZero
public import Mathri.Lgamma.F64.L1
public import Mathri.Lgamma.F64.QuickData
public import Mathri.Lgamma.F64.ZOk
public import Mathri.Log.F32.CR.CellPoly.Gen
public import Mathri.Log.F32.CR.LK.Data
public import Mathri.Log.F32.IN.Inst
public import Mathri.Log.F32.P5.Data
public import Mathri.Log.F64.CR.FastData
public import Mathri.Log.F64.NoFma.PnTab
public import Mathri.Log.F64.PnTab
public import Mathri.Log10.F32.CR.Gen
public import Mathri.Log10.F32.CR.LK.Data
public import Mathri.Log10.F32.CR.Spec
public import Mathri.Log10.F32.IN.Inst
public import Mathri.Log10.F32.P5.Data
public import Mathri.Log10.F64.CR.FastData
public import Mathri.Log10.F64.NoFma.PnTab
public import Mathri.Log10.F64.PnTab
public import Mathri.Log10.F64.Pow
public import Mathri.Log10p1.F32.CR.Gen
public import Mathri.Log10p1.F32.Fn
public import Mathri.Log10p1.F64.CR.Pow
public import Mathri.Log1p.F32.CR.Gen
public import Mathri.Log2.F32.CR.LK.Data
public import Mathri.Log2.F32.Inst
public import Mathri.Log2.F32.P1.Data
public import Mathri.Log2.F32.P1.NoFma.Data
public import Mathri.Log2.F32.P5.Data
public import Mathri.Log2.F64.CR.FastData
public import Mathri.Log2.F64.Data
public import Mathri.Log2.F64.NoFma.PnTab
public import Mathri.Log2.F64.P1.Data
public import Mathri.Log2.F64.P3.Data
public import Mathri.Log2.F64.PnTab
public import Mathri.Log2p1.F32.CR.Data
public import Mathri.Log2p1.F32.CR.Fma.Data
public import Mathri.Pi.F32.CR.CellPoly.GenCos
public import Mathri.Pi.F32.CR.CellPoly.GenSin
public import Mathri.Pi.F32.CR.CellPoly.GenTan
public import Mathri.Pi.F32.IN.AnyInst
public import Mathri.Pi.F32.Inst
public import Mathri.Pi.F64.CR.Acc
public import Mathri.Pi.F64.Fn
public import Mathri.Pi.F64.IN.Fn
public import Mathri.Pi.F64.RowsData
public import Mathri.Pow.F32.CR.Fma.FastFn
public import Mathri.Pow.F64.CR.AccData
public import Mathri.Pow.F64.CR.DdData
public import Mathri.Pow.F64.CR.Exact
public import Mathri.Pow.F64.CR.FastFn
public import Mathri.Pow.F64.CR.LinT
public import Mathri.Real.PiBounds
public import Mathri.Rootn.F64.IN.PowEq
public import Mathri.Sin.F32.CR.CellPoly.Data
public import Mathri.Sin.F32.CR.Gen
public import Mathri.Sin.F32.CR.RowData
public import Mathri.Sin.F32.IN.Gen
public import Mathri.Sin.F32.PH
public import Mathri.Sin.F64.CR.AccTableData
public import Mathri.Sin.F64.CR.LinKernel
public import Mathri.Sin.F64.PH
public import Mathri.Sin.F64.AnyMode.PhfData
public import Mathri.Sin.F64.TableData
public import Mathri.Sinh.F32.CR.CellPoly.GenSinh
public import Mathri.Sinh.F32.CR.CellPoly.GenSinhFma
public import Mathri.Sinh.F32.CR.HypData
public import Mathri.Sinh.F32.CR.HypSpec
public import Mathri.Sinh.F32.CR.TanhData
public import Mathri.Sinh.F32.IN.Inst
public import Mathri.Sinh.F32.IN.InstRN
public import Mathri.Sinh.F32.Inst
public import Mathri.Sinh.F64.CR.TanhQuickData
public import Mathri.Special.BesselJ.F64.Data
public import Mathri.Special.Beta.F32.P0.Data
public import Mathri.Special.Beta.F64.Data
public import Mathri.Special.Digamma.F64.Data
public import Mathri.Special.Erfinv.F32.Row.Data
public import Mathri.Special.Erfinv.F64.Row.Data
public import Mathri.Special.BesselIn.F32.Data
public import Mathri.Special.BetaincInv.F32.Data
public import Mathri.Special.BetaincInv.F32.IrS
public import Mathri.Special.BetaincInv.F64.StartData
public import Mathri.Special.BetaincReg.F32.RgF
public import Mathri.Special.BetaincReg.F64.Tab.GG
public import Mathri.Special.BetaincReg.F64.Tab.KC
public import Mathri.Special.BetaincReg.F64.Tab.Mid
public import Mathri.Special.BesselIn.F64.Data
public import Mathri.Special.BesselJ.F32.Data
public import Mathri.Special.BesselJV.F32.Data
public import Mathri.Special.BesselJV.F32.FnRest
public import Mathri.Special.BesselK.F32.Data
public import Mathri.Special.BesselK.F64.Data
public import Mathri.Special.BesselN.F32.ExpData
public import Mathri.Special.BesselN.F32.OscData
public import Mathri.Special.BesselN.F32.RowsData
public import Mathri.Special.BesselN.F32.TrnData
public import Mathri.Special.BesselN.F64.ProgData
public import Mathri.Special.BesselV.F32.Data
public import Mathri.Special.Dilog.F64.Data
public import Mathri.Special.Fresnel.F64.Data
public import Mathri.Special.GammaInc.F64.Data
public import Mathri.Special.GammaIncInv.F64.Data
public import Mathri.Special.GammaIncInv.F32.Data
public import Mathri.Special.Expint.F64.Table
public import Mathri.Special.Jincpi.F64.Data
public import Mathri.Special.Shi.F64.Table
public import Mathri.Special.Chi.F64.Table
public import Mathri.Special.Si.F64.Table
public import Mathri.Special.Ci.F64.Table
public import Mathri.Special.Lambertw0.F64.Data
public import Mathri.Special.Rcbrt.Data
public import Mathri.Special.Trigamma.F64.Data
public import Mathri.Special.RiemannZeta.F32.Data
public import Mathri.Special.RiemannZeta.F64.Data
public import Mathri.Tan.F32.CR.CellPoly.Data
public import Mathri.Tan.F32.CR.CellPoly.HashData
public import Mathri.Tan.F32.CR.RowData
public import Mathri.Tan.F32.IN.Gen
public import Mathri.Tan.F32.Inst
public import Mathri.Tgamma.F32.CR.Estrin.Data
public import Mathri.Tgamma.F32.CR.Exc
public import Mathri.Tgamma.F64.CR.AccIR
public import Mathri.Tgamma.F64.MidFn

@[expose] public section

namespace Mathri.Registry

open Mathri.IR Mathri.IR.Lin

/-- What can be listed as a table, or as several. -/
class IsTable (α : Type) where
  tab : String → α → List (String × List Nat)

export IsTable (tab)

instance {n : Nat} : IsTable (List (BitVec n)) := ⟨fun nm ws => [(nm, ws.map (·.toNat))]⟩
instance : IsTable (List Nat) := ⟨fun nm ws => [(nm, ws)]⟩
instance {α : Type} [IsTable (List α)] : IsTable (List (List α)) :=
  ⟨fun nm ts => (ts.zip (List.range ts.length)).flatMap fun (t, i) => IsTable.tab s!"{nm}{i}" t⟩

/-- The tables `ts`, called `nm` and their number, which starts at `k`. -/
def tabFrom {α : Type} [IsTable (List α)] (nm : String) (k : Nat) (ts : List (List α)) :
    List (String × List Nat) :=
  (ts.zip (List.range ts.length)).flatMap fun (t, i) => IsTable.tab s!"{nm}{k + i}" t

/-- Those of `Mathri.Asinh`. -/
def asinhTables : List (String × List Nat) :=
  -- reciprocals 1/tj of the 128 log table points
  tab "atanhf_inv" Mathri.Asinh.F32.CR.CellPoly.Inst.asinhfW.IT ++
  -- high words of log(tj)
  tab "atanhf_log_hi" Mathri.Asinh.F32.CR.CellPoly.Inst.asinhfW.LH ++
  -- low words of log(tj)
  tab "atanhf_log_lo" Mathri.Asinh.F32.CR.CellPoly.Inst.asinhfW.LL ++
  -- words of |x| of the exceptions at their hash slot (FmaInst has the same content)
  tab "asinhf_exc_key"
    (Mathri.CellPoly.cpKeys Mathri.Asinh.F32.CR.CellPoly.Inst.asinhfH
      Mathri.Asinh.F32.CR.CellPoly.Inst.asinhfE) ++
  -- binary64 words of the exceptions' results, by hash slot
  tab "asinhf_exc_val"
    (Mathri.CellPoly.cpVals Mathri.Asinh.F32.CR.CellPoly.Inst.asinhfH
      Mathri.Asinh.F32.CR.CellPoly.Inst.asinhfE) ++
  -- words of x of the exceptions at their hash slot (FmaInst has the same content)
  tab "acoshf_exc_key"
    (Mathri.CellPoly.cpKeys Mathri.Asinh.F32.CR.CellPoly.Inst.acoshfH
      Mathri.Asinh.F32.CR.CellPoly.Inst.acoshfE) ++
  -- binary64 words of the exceptions' results, by hash slot
  tab "acoshf_exc_val"
    (Mathri.CellPoly.cpVals Mathri.Asinh.F32.CR.CellPoly.Inst.acoshfH
      Mathri.Asinh.F32.CR.CellPoly.Inst.acoshfE) ++
  -- degree-5 polynomial coefficients of arsinh, 8 words per cell
  tab "asinhf_cell_coef" Mathri.Asinh.F32.CR.Tab.AsinhData.tab ++
  -- cubic coefficients of arcosh(x)/sqrt(x-1), 4 words per cell
  tab "acoshf_cell_coef" Mathri.Asinh.F32.CR.Tab.AcoshData.tab ++
  -- interleaved 1/tj and log(tj), 128 pairs
  tab "asinhf_log_inv_hi" Mathri.Asinh.F32.P0.FastData.T ++
  -- high parts of (-1023*log 2 - log R[j])/2
  tab "atanh_log_hi" Mathri.Asinh.F64.CR.AtanhHalfData.P.Lh ++
  -- low parts of (-1023*log 2 - log R[j])/2
  tab "atanh_log_lo" Mathri.Asinh.F64.CR.AtanhHalfData.P.Ll ++
  -- pairs P[j], L[j] for atanhf
  tab "atanhf_pl" Mathri.Asinh.F32.CR.LK.Data.W.tab

/-- Those of `Mathri.Log2`. -/
def log2Tables : List (String × List Nat) :=
  -- binary32 reciprocals R[j] ~ 1/c of the intervals of z, for every base
  tab "logf_p1_inv" Mathri.Log2.F32.P1.Data.PE.R ++
  -- high words of -log R[j]
  tab "logf_p1_log_hi" Mathri.Log2.F32.P1.Data.PE.Lh ++
  -- low words of -log R[j]
  tab "logf_p1_log_lo" Mathri.Log2.F32.P1.Data.PE.Ll ++
  -- about 1/z for each table interval of the log reduction
  tab "log_p1_inv" Mathri.Log2.F64.P1.Data.PE.R ++
  -- high words of -log R[j]
  tab "log_p1_hi" Mathri.Log2.F64.P1.Data.PE.Lh ++
  -- low words of -log R[j]
  tab "log_p1_lo" Mathri.Log2.F64.P1.Data.PE.Ll ++
  -- pairs P[j], L[j] for log2f
  tab "log2f_pl" Mathri.Log2.F32.CR.LK.Data.W.tab ++
  -- high parts of -log2 R[j]
  tab "log2f_log_hi" Mathri.Log2.F32.Inst.W.Lh ++
  -- low parts of -log2 R[j]
  tab "log2f_log_lo" Mathri.Log2.F32.Inst.W.Ll ++
  -- high parts of -log2 R[j]
  tab "log2f_p1_log_hi" Mathri.Log2.F32.P1.Data.P2.Lh ++
  -- low parts of -log2 R[j]
  tab "log2f_p1_log_lo" Mathri.Log2.F32.P1.Data.P2.Ll ++
  -- binary32 reciprocals R[j] ~ 1/c, without FMA, for every base
  tab "logf_p1_nofma_inv" Mathri.Log2.F32.P1.NoFma.Data.N2.R ++
  -- high parts of log2 c
  tab "log2f_p1_nofma_log_hi" Mathri.Log2.F32.P1.NoFma.Data.N2.Lh ++
  -- low parts of log2 c
  tab "log2f_p1_nofma_log_lo" Mathri.Log2.F32.P1.NoFma.Data.N2.Ll ++
  -- words of the midpoints c of the intervals, for every base
  tab "logf_p1_nofma_center" Mathri.Log2.F32.P1.NoFma.Data.N2.C ++
  -- high parts of log c
  tab "logf_p1_nofma_log_hi" Mathri.Log2.F32.P1.NoFma.Data.NE.Lh ++
  -- low parts of log c
  tab "logf_p1_nofma_log_lo" Mathri.Log2.F32.P1.NoFma.Data.NE.Ll ++
  -- binary64 reciprocals R[j] ~ 1/c of the 128 intervals of z, for log2 and log2f
  tab "log2_inv" Mathri.Log2.F64.Data.W.R ++
  -- high parts of -log2 R[j]
  tab "log2_log_hi" Mathri.Log2.F64.Data.W.Lh ++
  -- low parts of -log2 R[j]
  tab "log2_log_lo" Mathri.Log2.F64.Data.W.Ll ++
  -- R[j]*2^43 as integers, accurate path
  tab "log2_acc_inv" (limbTab Mathri.Log2.F64.Data.D.Rn 2 256) ++
  -- (1 - log2 R[j])*2^256 in 9 limbs, accurate path
  tab "log2_acc_log" (limbTab Mathri.Log2.F64.Data.D.Lam 9 2048) ++
  -- reciprocals R[j] of the 512 intervals of the pN programs
  tab "log2_pn_inv" Mathri.Log2.F64.PnTab.R ++
  -- -log2 R[j]
  tab "log2_pn_log" Mathri.Log2.F64.PnTab.T ++
  -- centres C[j] of the 512 intervals of the pN programs without FMA
  tab "log2_pn_nofma_center" Mathri.Log2.F64.NoFma.PnTab.C ++
  -- 1/C[j]
  tab "log2_pn_nofma_inv" Mathri.Log2.F64.NoFma.PnTab.R ++
  -- log2 C[j]
  tab "log2_pn_nofma_log" Mathri.Log2.F64.NoFma.PnTab.T ++
  -- -log2 R[j]
  tab "log2f_p5_log" Mathri.Log2.F32.P5.Data.P.T ++
  -- log2 c[j], c[j] ~ 1/R[j] the centres, for the program without FMA
  tab "log2f_p5_nofma_log" Mathri.Log2.F32.P5.Data.PN.T

/-- Those of `Mathri.Atan`. -/
def atanTables : List (String × List Nat) :=
  -- arctan(i/64)
  tab "atanf_atan" Mathri.Atan.F32.Data.W.T ++
  -- centres C[i] of the cells
  tab "atanf_cr_centre" Mathri.Atan.F32.CR.CellPoly.Gen.W.C ++
  -- arctan C[i]
  tab "atanf_cr_atan" Mathri.Atan.F32.CR.CellPoly.Gen.W.T ++
  -- pi - arctan C[i]
  tab "acosf_cr_atan_neg" Mathri.Atan.F32.CR.CellPoly.AcosGen.Tn ++
  -- 8 polynomial coefficients for each cell
  tab "atanf_row_coef" Mathri.Atan.F32.CR.Row.Data.T ++
  -- 6 coefficients, D and mask M for each cell
  tab "asinf_row_coef" Mathri.Atan.F32.CR.ArcRow.Data.T ++
  -- factor K by range and sign
  tab "asinf_sq_k" Mathri.Atan.asqAsinKT ++
  -- term C by range and sign
  tab "asinf_sq_c" Mathri.Atan.asqAsinCT ++
  -- factor K by range and sign
  tab "acosf_sq_k" Mathri.Atan.asqAcosKT ++
  -- term C by range and sign
  tab "acosf_sq_c" Mathri.Atan.asqAcosCT ++
  -- arctan t rounded, t = 2^-4 (1 + k/64), k = 0..255, high words
  tab "atan_hi" Mathri.Atan.F64.P0.Data.W.Th ++
  -- low words of arctan t (the rest after atan_hi)
  tab "atan_lo" Mathri.Atan.F64.P0.Data.W.Tl ++
  -- high words of arctan t, t = 2^-8 (1 + k/64)..., 64 to a binade, up to 255
  tab "atan_ext_hi" Mathri.Atan.F64.XData.Th ++
  -- low words of arctan t (same index)
  tab "atan_ext_lo" Mathri.Atan.F64.XData.Tl ++
  -- Newton seeds 2^12/sqrt z of the accurate square root
  tab "atan_rsqrt_seed" (Mathri.Atan.wTab Mathri.Atan.F64.CR.AccData.D.SD) ++
  -- Newton seeds 2^12/z of the accurate reciprocal
  tab "atan_recip_seed" (Mathri.Atan.wTab Mathri.Atan.F64.CR.AccData.D.RD) ++
  -- floor(2^24/(t + 1025)), for the rotation index j
  tab "atan_rot_inv" (Mathri.Atan.wTab Mathri.Atan.F64.CR.AccData.D.Q) ++
  -- arctan(j/128)*2^190 as 6 limbs of 32 bits each
  tab "atan_rot_angle" (limbTab Mathri.Atan.F64.CR.AccData.D.T 6 2048) ++
  -- cells of x^2, 16 for each binade of 1 + x^2 (atan) or 1 - x^2 (asin, acos): a row is a point w
  -- and the coefficients c0, c1, ... of f(x)/x in t = x^2 - w, the last ones in the table `_top`
  tab "atan_cell_p0" Mathri.Atan.F64.P0.GeoAtanData.T ++
  tab "atan_cell_p0_top" Mathri.Atan.F64.P0.GeoAtanData.U ++
  tab "asin_cell_p0" Mathri.Atan.F64.P0.GeoAsinData.T ++
  tab "asin_cell_p0_top" Mathri.Atan.F64.P0.GeoAsinData.U ++
  tab "atan_cell_p22" Mathri.Atan.F64.P22.GeoAtanData.T ++
  tab "atan_cell_p22_top" Mathri.Atan.F64.P22.GeoAtanData.U ++
  tab "asin_cell_p18" Mathri.Atan.F64.P18.GeoAsinData.T ++
  tab "asin_cell_p18_top" Mathri.Atan.F64.P18.GeoAsinData.U ++
  tab "atan_cell_cr" Mathri.Atan.F64.CR.GeoAtanData.T ++
  tab "atan_cell_cr_top" Mathri.Atan.F64.CR.GeoAtanData.U ++
  tab "asin_cell_cr" Mathri.Atan.F64.CR.GeoAsinData.T ++
  tab "asin_cell_cr_top" Mathri.Atan.F64.CR.GeoAsinData.U ++
  tab "atanf_cell_p0" Mathri.Atan.F32.P0.GeoAtanData.T ++
  tab "atanf_cell_p0_top" Mathri.Atan.F32.P0.GeoAtanData.U ++
  tab "asinf_cell_p0" Mathri.Atan.F32.P0.GeoAsinData.T ++
  tab "asinf_cell_p0_top" Mathri.Atan.F32.P0.GeoAsinData.U ++
  tab "atanf_cell_p6" Mathri.Atan.F32.P6.GeoAtanData.T ++
  tab "asinf_cell_p3" Mathri.Atan.F32.P3.GeoAsinData.T

/-- Those of `Mathri.Atan2`. -/
def atan2Tables : List (String × List Nat) :=
  -- rows c, arctan c (two words a row), c near a/b
  tab "atan2f_row" Mathri.Atan2.F32.CR.Row.Data.K.T ++
  -- rows C, g by the signs of y, x and |y| > |x|
  tab "atan2f_quad" Mathri.Atan2.F32.CR.Row.Data.K.O ++
  -- the rows of atan2f_row and atan2f_quad in binary32
  tab "atan2f_row32" Mathri.Atan2.F32.P12.Row.T ++
  tab "atan2f_quad32" Mathri.Atan2.F32.P12.Row.O ++
  -- arctan(j/128)*2^254, j <= 128, 8 limbs of 32 bits each
  tab "atan2_rot_atan" (limbTab Mathri.Atan2.F64.CR.AccData.D.T 8 2048) ++
  -- corrections G of the fast log2 used to pick the atan2 row
  tab "atan2_log2_corr" Mathri.Atan2.z2Corr ++
  -- per row t = 2^(-j/32), atan(t) as high and low words, and 0
  tab "atan2_rows" Mathri.Atan2.F64.CR.ZData.T ++
  -- high words of 0, +-pi/2, +-pi by quadrant and octant
  tab "atan2_quad_hi" Mathri.Atan2.F64.CR.ZInst.W.wC ++
  -- low words of the same constants
  tab "atan2_quad_lo" Mathri.Atan2.F64.CR.ZInst.W.wCl

/-- Those of `Mathri.Atanpi`. -/
def atanpiTables : List (String × List Nat) :=
  -- rows c, arctan(c)/pi
  tab "atan2pif_row" Mathri.Atanpi.F32.CR.Atan2Row.Data.K.T ++
  -- rows C, g of the quadrants, for atan2pif
  tab "atan2pif_quad" Mathri.Atanpi.F32.CR.Atan2Row.Data.K.O ++
  -- the rows of atan2pif_row and atan2pif_quad in binary32
  tab "atan2pif_row32" Mathri.Atanpi.F32.P12.Atan2Row.T ++
  tab "atan2pif_quad32" Mathri.Atanpi.F32.P12.Atan2Row.O ++
  -- per row t = 2^(-j/32), atan(t)/pi as high and low words, and 0
  tab "atan2pi_rows" Mathri.Atanpi.F64.CR.Atan2ZData.T ++
  -- 0, +-1/2, +-1 by quadrant and octant
  tab "atan2pi_quad_hi" Mathri.Atanpi.F64.CR.Atan2ZGen.W.wC ++
  -- zeros, the low words of atan2pi_quad_hi
  tab "atan2pi_quad_lo" Mathri.Atanpi.F64.CR.Atan2ZGen.W.wCl ++
  -- high words of atan(t_j)/pi for the atanpi cr first stage
  tab "atanpi_hi" Mathri.Atanpi.F64.CR.ZData.Th ++
  -- low words of atan(t_j)/pi for the atanpi cr first stage
  tab "atanpi_lo" Mathri.Atanpi.F64.CR.ZData.Tl

/-- Those of `Mathri.Cbrt`. -/
def cbrtTables : List (String × List Nat) :=
  -- R[j], 9-bit reciprocals of the significand, indexed by its top 7 fraction bits (binary64 words)
  tab "cbrt_inv" Mathri.Cbrt.Data.R ++
  -- G[128i+j] = cbrt(2^i/R[j]) as binary64 words, i < 3
  tab "cbrt_scale" Mathri.Cbrt.Data.G ++
  -- pairs (G[n] = cbrt(2^i/R[j]) rounded, relative rest lam), binary64 words
  tab "cbrt_d6_scale" Mathri.Cbrt.F64.D6Data.T ++
  -- pairs (h[n] = cbrt(R[j]/2^i) rounded, relative rest lam), n = 128i+j, binary64 words, for rcbrt
  tab "rcbrt_scale" Mathri.Special.Rcbrt.Data.T ++
  -- ζ(c + h) around each even integer c, for riemann_zetaf and riemann_zeta
  tab "riemann_zetaf" Mathri.Special.RiemannZeta.F32.Data.tab ++
  tab "riemann_zeta" Mathri.Special.RiemannZeta.F64.tab ++
  -- the rows of digamma, trigamma, and of beta and lbeta
  tab "digamma_rows" Mathri.Special.Digamma.F64.Data.T ++
  -- 8 coefficients to a row: the inverse of erfc on cells of u and of -ln u, erfinv(z)/z on cells of z^2
  tab "erfinvf_rows" Mathri.Special.Erfinv.F32.Row.Data.T ++
  -- the same in binary64, 10 coefficients to a row: 8 here, 2 in the second table
  tab "erfinv_rows" Mathri.Special.Erfinv.F64.Row.Data.T ++
  tab "erfinv_rows_hi" Mathri.Special.Erfinv.F64.Row.Data.H ++
  tab "trigamma_rows" Mathri.Special.Trigamma.F64.Data.T ++
  tab "betaf_gamma" Mathri.Special.Beta.F32.P0.gw ++
  tab "betaf_rgamma" Mathri.Special.Beta.F32.P0.rw ++
  tab "beta_rows" Mathri.Special.Beta.F64.Data.T ++
  -- the rows of lambertw0 and lambertwm1
  tab "lambertw0_row" Mathri.Special.Lambertw0.F64.Data.T0 ++
  tab "lambertwm1_row" Mathri.Special.Lambertw0.F64.Data.T1 ++
  -- the rows of dilog, fresnel_s and fresnel_c
  tab "dilog_rows" Mathri.Special.Dilog.F64.Data.T ++
  tab "fresnel_s_rows" Mathri.Special.Fresnel.F64.Data.TS ++
  tab "fresnel_c_rows" Mathri.Special.Fresnel.F64.Data.TC ++
  -- the rows of the exponential, hyperbolic and trigonometric integrals; expint and expint_e1 share theirs
  tab "expint_rows" Mathri.Special.Expint.F64.Table.T ++
  tab "shi_rows" Mathri.Special.Shi.F64.Table.lo ++
  tab "shi_hi_rows" Mathri.Special.Shi.F64.Table.hi ++
  tab "chi_rows" Mathri.Special.Chi.F64.Table.lo ++
  tab "chi_hi_rows" Mathri.Special.Chi.F64.Table.hi ++
  tab "si_rows" Mathri.Special.Si.F64.Table.T ++
  tab "ci_rows" Mathri.Special.Ci.F64.Table.T ++
  -- the rows of the modified Bessel functions; k0ef and k1ef use those of k0f and k1f
  tab "betainc_rgamma" Mathri.Special.BetaincReg.F32.rgTab ++
  tab "betaincinv_lgamma" Mathri.Special.BetaincInv.F32.lgTab ++
  tab "betaincinv_start" Mathri.Special.BetaincInv.F32.tab ++
  tab "betaincinv_start64" Mathri.Special.BetaincInv.F64.tab64 ++
  tab "betainc_front" Mathri.Special.BetaincReg.F64.Tab.GG.ggA ++
  tab "betainc_front_low" Mathri.Special.BetaincReg.F64.Tab.GG.ggD ++
  tab "betainc_front_tail" Mathri.Special.BetaincReg.F64.Tab.GG.ggE ++
  tab "betainc_front_scale" Mathri.Special.BetaincReg.F64.Tab.GG.ggN ++
  tab "betainc_front_log" Mathri.Special.BetaincReg.F64.Tab.KC.kcH ++
  tab "betainc_front_log_low" Mathri.Special.BetaincReg.F64.Tab.KC.kcL ++
  tab "betainc_middle" Mathri.Special.BetaincReg.F64.Tab.Mid.mid0 ++
  tab "betainc_middle_high" Mathri.Special.BetaincReg.F64.Tab.Mid.mid1 ++
  tab "gammainc_rows_a" Mathri.Special.GammaInc.F64.Data.A ++
  tab "gammainc_rows_b" Mathri.Special.GammaInc.F64.Data.B ++
  tab "gammainc_rows_c" Mathri.Special.GammaInc.F64.Data.C ++
  tab "gammainc_row_q" Mathri.Special.GammaInc.F64.Data.cR ++
  tab "gammainc_row_p" Mathri.Special.GammaInc.F64.Data.fR ++
  tab "gammaincinv_start" Mathri.Special.GammaIncInv.F64.Data.S ++
  tab "gammaincinv_density" Mathri.Special.GammaIncInv.F64.Data.D ++
  tab "gammaincinv_ratios" Mathri.Special.GammaIncInv.F32.Data.tab ++
  tab "j0_rows" Mathri.Special.BesselJ.F64.Data.J0T ++
  tab "j1_rows" Mathri.Special.BesselJ.F64.Data.J1T ++
  tab "y0_rows" Mathri.Special.BesselJ.F64.Data.Y0T ++
  tab "y1_rows" Mathri.Special.BesselJ.F64.Data.Y1T ++
  tab "jincpi_rows" Mathri.Special.Jincpi.F64.Data.T ++
  tab "i0ef_rows" Mathri.Special.BesselIn.F32.Data.T0 ++
  tab "i1ef_rows" Mathri.Special.BesselIn.F32.Data.T1 ++
  tab "i2f_rows" Mathri.Special.BesselIn.F32.Data.T2 ++
  tab "i0_rows" Mathri.Special.BesselIn.F64.Data.T0 ++
  tab "i1_rows" Mathri.Special.BesselIn.F64.Data.T1 ++
  tab "i2_rows" Mathri.Special.BesselIn.F64.Data.T2 ++
  tab "j0f_rows" Mathri.Special.BesselJ.F32.Data.J0T ++
  tab "j1f_rows" Mathri.Special.BesselJ.F32.Data.J1T ++
  tab "y0f_rows" Mathri.Special.BesselJ.F32.Data.Y0T ++
  tab "y1f_rows" Mathri.Special.BesselJ.F32.Data.Y1T ++
  tab "k0f_rows" Mathri.Special.BesselK.F32.Data.T0 ++
  tab "k1f_rows" Mathri.Special.BesselK.F32.Data.T1 ++
  tab "k2f_rows" Mathri.Special.BesselK.F32.Data.T2 ++
  tab "k0_rows" Mathri.Special.BesselK.F64.Data.T0 ++
  tab "k1_rows" Mathri.Special.BesselK.F64.Data.T1 ++
  tab "k2_rows" Mathri.Special.BesselK.F64.Data.T2 ++
  tab "jnf_osc_p" Mathri.Special.BesselN.F32.OscData.NP ++
  tab "jnf_osc_q" Mathri.Special.BesselN.F32.OscData.NQ ++
  tab "jnf_rows" Mathri.Special.BesselN.F32.RowsData.T ++
  tab "jnf_rows_scale" Mathri.Special.BesselN.F32.RowsData.S ++
  tab "jnf_turn" Mathri.Special.BesselN.F32.TrnData.NJ ++
  tab "ynf_turn" Mathri.Special.BesselN.F32.TrnData.NY ++
  tab "jnf_rcbrt" Mathri.Special.BesselN.F32.TrnData.CB ++
  tab "ynf_exp" Mathri.Special.BesselN.F32.ExpData.NY ++
  tab "jn_airy" Mathri.Special.BesselN.F64.ProgData.Airy ++
  tab "jn_turn_z" Mathri.Special.BesselN.F64.ProgData.Zm ++
  tab "jn_turn_ab" Mathri.Special.BesselN.F64.ProgData.TurnAB ++
  tab "jn_osc_m" Mathri.Special.BesselN.F64.ProgData.OscM ++
  tab "jn_osc_p" Mathri.Special.BesselN.F64.ProgData.OscP ++
  tab "jn_exp" Mathri.Special.BesselN.F64.ProgData.ExpJ ++
  tab "yn_exp" Mathri.Special.BesselN.F64.ProgData.ExpY ++
  tab "jn_small" Mathri.Special.BesselN.F64.ProgData.SmallJ ++
  tab "yn_small" Mathri.Special.BesselN.F64.ProgData.SmallY ++
  tab "jn_lommel" Mathri.Special.BesselN.F64.ProgData.Lommel ++
  tab "iv_far" Mathri.Special.BesselV.F32.Data.TI ++
  tab "kv_all" Mathri.Special.BesselV.F32.Data.TK ++
  tab "iv_log" Mathri.Special.BesselV.F32.Data.LT ++
  tab "iv_log_mid" Mathri.Special.BesselV.F32.Data.LC ++
  tab "iv_exp" Mathri.Special.BesselV.F32.Data.ET ++
  tab "jv_small" Mathri.Special.BesselJV.F32.Data.TS ++
  tab "jv_mid" Mathri.Special.BesselJV.F32.Data.TT ++
  tab "yv_left" Mathri.Special.BesselJV.F32.Data.TEY ++
  tab "jv_scale" Mathri.Special.BesselJV.F32.SC

/-- Those of `Mathri.Sin`. -/
def sinTables : List (String × List Nat) :=
  -- top 32-bit limbs of the 128-bit 1/pi windows of the binary32 Payne-Hanek reduction
  tab "sinf_inv_pi_w0" Mathri.Sin.F32.CR.Gen.W.T0 ++
  -- second limbs of the Payne-Hanek windows
  tab "sinf_inv_pi_w1" Mathri.Sin.F32.CR.Gen.W.T1 ++
  -- third limbs of the Payne-Hanek windows
  tab "sinf_inv_pi_w2" Mathri.Sin.F32.CR.Gen.W.T2 ++
  -- lowest limbs of the Payne-Hanek windows
  tab "sinf_inv_pi_w3" Mathri.Sin.F32.CR.Gen.W.T3 ++
  -- sin(2*pi*i/256), i = 0..255, binary64
  tab "sinf_cr_sin" Mathri.Sin.F32.CR.Gen.W.SN ++
  -- cos(2*pi*i/256)*2*pi/256, binary64
  tab "sinf_cr_cos" Mathri.Sin.F32.CR.Gen.W.CS ++
  -- 8 polynomial coefficients of sin(pi*(j/64 + r)) per row j = 0..127
  tab "sin_row_coef" Mathri.Sin.Row.TS ++
  -- 32-bit digits of floor(2^1258/pi) (digitTab)
  tab "sin_inv_pi_digits" (digitTab Mathri.Sin.F64.CR.AccTableData.c64Bn 64) ++
  -- sin and cos of i*pi/128 as double-doubles, 4 words per row (sh, sl, ch, cl), 256 rows
  tab "sin_sincos" Mathri.Sin.F64.TableData.T.ws ++
  -- sin(i*pi/128) scaled by 2^224, i = 0..64, 8 limbs of 32 bits each
  tab "sin_acc_quarter" Mathri.Sin.c64TL ++
  -- `128/π` in rows of four doubles for the Payne–Hanek of the SPMD versions
  tab "sin_inv_pi_rows" Mathri.Sin.phfT ++
  -- 32-bit limbs of 2^1162/pi, least significant first (Payne-Hanek)
  tab "sin_inv_pi_limbs" Mathri.Sin.d1PB ++
  -- the same limbs, two in a word: word i holds the limbs i and i + 1
  tab "sin_inv_pi_words" Mathri.Emit.Lower.phB

/-- Those of `Mathri.Pow`. -/
def powTables : List (String × List Nat) :=
  -- (1 - log2 R[i])*2^320 of the accurate logarithm, tabulated as 11 limbs per row
  tab "pow_acc_log2" (limbTab Mathri.Pow.F64.CR.AccData.D.Lam 11 2048) ++
  -- largest r with r^n < 2^54, indexed by n
  tab "pow_root_max" Mathri.Pow.pxRT ++
  -- triples (R[j], Lh[j], Ll[j]) of the double-double and fast log2
  tab "pow_log_tab" Mathri.Pow.F64.CR.DdData.T ++
  -- exp2 pairs with the high word less i*2^44
  tab "pow_exp2_tab" (Mathri.Pow.F64.Fs.fsExp Mathri.Exp2.F64.P0.Data.T256) ++
  -- floor((2^(i/64)-1)*2^256), 64 entries of 8 limbs
  tab "pow_exp_hi" (limbTab Mathri.Pow.F64.CR.AccData.D.A0 8 512) ++
  -- floor((2^(i/4096)-1)*2^256), 64 entries of 8 limbs
  tab "pow_exp_lo" (limbTab Mathri.Pow.F64.CR.AccData.D.A1 8 512) ++
  -- 2^(32i), i<5, the limb shift factors
  tab "pow_two_32i" (limbTab Mathri.Pow.powL 5 32)

/-- Those of `Mathri.Erf`. -/
def erfTables : List (String × List Nat) :=
  -- binary64 centers of the cells i = floor(16*|x|) - 7
  tab "erff_center" Mathri.Erf.F32.Data.words.C ++
  -- binary64 cell polynomial coefficients, one table per degree
  tab "erff_coef" Mathri.Erf.F32.Data.words.T ++
  -- 8 binary64 coefficients per cell (rows of 8)
  tab "erff_estrin_coef" Mathri.Erf.F32.CR.Estrin.Data.T ++
  -- the same outside round-to-nearest, cells of half the width
  tab "erff_dir_coef" Mathri.Erf.F32.CR.Estrin.DirData.T ++
  -- integer cell polynomials, 19 coefficients of four 32-bit limbs per cell
  tab "erf_acc_coef" (Mathri.Erf.eaTab Mathri.Erf.F64.CR.AccData.D) ++
  -- error bound of the cells for Ziv's test
  tab "erf_ziv_bound" Mathri.Erf.F64.CR.FastData.zE ++
  -- centers (2i+1)/32 of the cells (same words as P4)
  tab "erf_center" Mathri.Erf.F64.Data.words.C ++
  -- cell polynomial coefficients, one table per degree
  tab "erf_coef" Mathri.Erf.F64.Data.words.T ++
  -- erf_p4 cell coefficients (T[0] is erf_coef0)
  (tab "erf_p4_coef" Mathri.Erf.F64.P4.Data.words.T).drop 1 ++
  -- rows of erf_cr, erf_p0 and erf_in, 16 words per cell
  tab "erf_row" Mathri.Erf.F64.Row.Data.T ++
  -- rows of erf_p4, 8 binary64 coefficients per cell
  tab "erf_p4_row" Mathri.Erf.F64.P4.Row.Data.T ++
  -- rows of erff_p2 and erff_p16, 4 binary32 coefficients per cell
  tab "erff_pn_row" Mathri.Erf.F32.Row.Data.T

/-- Those of `Mathri.Erfc`. -/
def erfcTables : List (String × List Nat) :=
  -- cell centers (same words as P0 Data)
  tab "erfc_center" Mathri.Erfc.F64.CR.FastData.words.C ++
  -- erfcx coefficients, one table per degree
  tab "erfc_coef" Mathri.Erfc.F64.CR.FastData.words.T ++
  -- high parts of 2^(-j/256) (same words as P0 Data)
  tab "erfc_exp_hi" Mathri.Erfc.F64.CR.FastData.words.H ++
  -- low parts of 2^(-j/256) (same words as P0 Data)
  tab "erfc_exp_lo" Mathri.Erfc.F64.CR.FastData.words.L ++
  -- relative error bound of the cells for Ziv's test
  tab "erfc_ziv_bound" Mathri.Erfc.F64.CR.FastData.zE ++
  -- error bound of 1 - erf on erf's cells
  tab "erfc_small_ziv_bound" Mathri.Erfc.F64.CR.SmallData.zEc ++
  -- erfc_p0 erfcx coefficients (T[0] and T[2] are erfc_coef0 and erfc_coef2)
  (tab "erfc_p0_coef" Mathri.Erfc.F64.Data.words.T).filter
    (fun t => t.1 != "erfc_p0_coef0" && t.1 != "erfc_p0_coef2") ++
  -- centers of the cells
  tab "erfcf_center" Mathri.Erfc.F32.Data.words.C ++
  -- erfcx coefficients, one table per degree
  tab "erfcf_coef" Mathri.Erfc.F32.Data.words.T ++
  -- words of the hard cases by hash slot
  tab "erfcf_exc_x" (Mathri.CellPoly.cpKeys Mathri.Erfc.F32.CR.Gen.H Mathri.Erfc.F32.CR.Gen.X) ++
  -- binary64 values of the hard cases by hash slot
  tab "erfcf_exc_y" (Mathri.CellPoly.cpVals Mathri.Erfc.F32.CR.Gen.H Mathri.Erfc.F32.CR.Gen.X) ++
  -- binary32 cell centers +-j/16 (same words in P16)
  tab "erfcf_pn_center" Mathri.Erfc.F32.P5.Data.W.C ++
  -- cell coefficients, one table per degree
  tab "erfcf_p5_coef" Mathri.Erfc.F32.P5.Data.W.T ++
  -- cell coefficients, one table per degree
  (tab "erfcf_p16_coef" Mathri.Erfc.F32.P16.Data.W.T).drop 1 ++
  -- rows of erfc_cr, erfc_p0 and erfc_in, 16 words per cell
  tab "erfc_row" Mathri.Erfc.F64.Row.Data.T ++
  -- rows of erfcf_p5 and erfcf_p16, 4 binary32 coefficients per cell
  tab "erfcf_pn_row" Mathri.Erfc.F32.Row.Data.T

/-- Those of `Mathri.Exp2`. -/
def exp2Tables : List (String × List Nat) :=
  -- 2^(i/64) rounded to binary64 (with the tail below, a double-double)
  tab "exp2_pow64_hi" Mathri.Exp2.F64.Data.W.T0h ++
  -- low words of 2^(i/64)
  tab "exp2_pow64_lo" Mathri.Exp2.F64.Data.W.T0l ++
  -- high words of 2^(i/4096)
  tab "exp2_pow4096_hi" Mathri.Exp2.F64.Data.W.T1h ++
  -- low words of 2^(i/4096)
  tab "exp2_pow4096_lo" Mathri.Exp2.F64.Data.W.T1l ++
  -- words of 2^(j/256)
  tab "exp2_pow256" Mathri.Exp2.F64.P1.Data.T ++
  -- pairs for 2^(j/256): high part and relative tail
  tab "exp2_pow256_pairs" Mathri.Exp2.F64.P0.Data.T256 ++
  -- pairs for 2^(j/512): high part and relative tail
  tab "exp2_pow512_any" Mathri.Exp2.F64.AnyMode.Data.T512 ++
  -- pairs for 2^(j/512): high part and relative tail
  tab "exp2_pow512_pairs" Mathri.Exp2.F64.CR.QuickData.T512 ++
  -- words of 2^(j/128), exponent added by the index
  tab "exp2f_pow128_idx" Mathri.Exp2.Tab.T7 ++
  -- relative low words of 2^(j/128)
  tab "exp2f_pow128_rel" Mathri.Exp2.Tab.TL7 ++
  -- words of 2^(j/256), exponent added by the index
  tab "exp2f_pow256_idx" Mathri.Exp2.Tab.T8 ++
  -- the same in binary32, each times 1 + (log(2)/256)^2/4
  tab "exp2f_pow256_f32" Mathri.FastM.T32 ++
  -- 32-bit limbs of 2^s, s < 128, 4 per entry
  tab "exp2_two_pow" Mathri.Exp2.powTab ++
  -- binary64 words of 2^(j/128)
  tab "exp2f_pow128" Mathri.Exp2.F32.P0.NoFma.Data.W.T ++
  -- 2^(j/64) - 1 scaled by 2^128, 64 entries of 4 limbs of 32 bits (through aTab)
  tab "exp2_acc_pow64" (Mathri.Exp2.aTab Mathri.Exp2.F64.Data.D.A) ++
  -- pairs: high word of 2^(j/64) and its relative tail
  tab "exp2_pow64_rel" Mathri.Exp2.F64.P0.Data.T0r ++
  -- pairs: high and low word of 2^(j/4096)
  tab "exp2_pow_lo_pairs"
    (Mathri.Exp2.interleave64 Mathri.Exp2.F64.Data.W.T1h Mathri.Exp2.F64.Data.W.T1l)

/-- Those of `Mathri.Exp10m1`. -/
def exp10m1Tables : List (String × List Nat) :=
  -- relative low words of 2^(j/64)
  tab "exp10m1f_pow_lo" Mathri.Exp10m1.F32.Data.W.TL ++
  -- words of the integers 1..15 (exact cases of exp10m1), 0 elsewhere
  tab "exp10m1_exact_x" Mathri.Exp10m1.exTabX ++
  -- words of 10^n - 1 in the slot of n
  tab "exp10m1_exact_y" Mathri.Exp10m1.exTabY

/-- Those of `Mathri.Sinh`. -/
def sinhTables : List (String × List Nat) :=
  -- 2^(j/64) - 1, j < 64
  tab "sinhf_exp2m1" Mathri.Sinh.F32.CR.CellPoly.GenSinh.W.M ++
  -- tanhf polynomials, 8 coefficients per cell, 16 cells per binade on [2^-5, 8)
  tab "tanhf_cell_coef" Mathri.Sinh.Tanh.TH ++
  -- pairs sinh(k/128), cosh(k/128)
  tab "sinh_sinhcosh" Mathri.Sinh.Tab.SC ++
  -- 1/2 and -1/2, indexed by the sign bit
  tab "sinh_half_sign" Mathri.Sinh.Tab.halfT ++
  -- tanh c = T + Tl, 1 - tanh^2 c = A + Al at interval midpoints c in [1/16, 20)
  tab "tanh_rows" Mathri.Sinh.F64.CR.TanhQuickData.T264

/-- Those of `Mathri.Hypot`. -/
def hypotTables : List (String × List Nat) :=
  -- 512 words; table seeds for 1/(2 sqrt r)
  tab "hypot_rsqrt512" Mathri.Hypot.F64.rsqrt512Tab

/-- Those of `Mathri.Lgamma`. -/
def lgammaTables : List (String × List Nat) :=
  -- 12 coefficients per cell (16 words a row) for log |Gamma(x)*(x-n)|
  tab "lgammaf_cell_coef" Mathri.Lgamma.F32.CR.Estrin.Data.T ++
  -- pairs (ic ~ 1/z, -log ic) for the logarithm of v
  tab "lgammaf_log_inv" Mathri.Lgamma.F32.CR.Estrin.Data.U ++
  -- displacements of the two-level hash of the exceptions
  tab "lgammaf_exc_disp" Mathri.Lgamma.F32.CR.Exc.H.D ++
  -- input words of the hard cases by slot
  tab "lgammaf_exc_key" Mathri.Lgamma.F32.CR.Exc.K ++
  -- binary64 results of the hard cases by slot
  tab "lgammaf_exc_value" Mathri.Lgamma.F32.CR.Exc.V ++
  -- index of the zero cell of log|Gamma| by the half-integer interval of x
  tab "lgamma_zero_index" Mathri.Lgamma.ziT ++
  -- R ~ 1/m by the top 8 bits of the significand
  tab "lgamma_ln_inv" Mathri.Lgamma.F64.CR.FastData.lnR ++
  -- high words of -log R
  tab "lgamma_ln_hi" Mathri.Lgamma.F64.CR.FastData.lnTh ++
  -- low words of -log R
  tab "lgamma_ln_lo" Mathri.Lgamma.F64.CR.FastData.lnTl ++
  -- high words of each cell's constant term
  tab "lgamma_cell_c0_hi" (Mathri.Lgamma.lgT.getD 0 []) ++
  -- low words of each cell's constant term
  tab "lgamma_cell_c0_lo" (Mathri.Lgamma.lgT.getD 1 []) ++
  -- linear coefficient of each cell
  tab "lgamma_cell_c1" (Mathri.Lgamma.lgT.getD 2 []) ++
  -- quadratic coefficient of each cell
  tab "lgamma_cell_c2" (Mathri.Lgamma.lgT.getD 3 []) ++
  -- high part of the zero near which the cell lies
  tab "lgamma_zero_hi" (Mathri.Lgamma.ZTb.getD 0 []) ++
  -- low part of that zero
  tab "lgamma_zero_lo" (Mathri.Lgamma.ZTb.getD 1 []) ++
  -- radius of the zero cell
  tab "lgamma_zero_radius" (Mathri.Lgamma.ZTb.getD 2 []) ++
  -- scale S of the zero cell's variable u = h*S
  tab "lgamma_zero_scale" (Mathri.Lgamma.ZTb.getD 3 []) ++
  -- constant term of the zero cell (value at the zero)
  tab "lgamma_zero_value" (Mathri.Lgamma.ZTb.getD 4 []) ++
  -- high words of the leading polynomial coefficient
  tab "lgamma_zero_c0_hi" (Mathri.Lgamma.ZTb.getD 5 []) ++
  -- low words of the leading polynomial coefficient
  tab "lgamma_zero_c0_lo" (Mathri.Lgamma.ZTb.getD 6 []) ++
  -- next coefficient of the zero cell
  tab "lgamma_zero_c1" (Mathri.Lgamma.ZTb.getD 7 []) ++
  -- all cells' accurate coefficients, 37 per cell in 156 words: signed, of 7 to 2 limbs
  tab "lgamma_acc_cell_coef" Mathri.Lgamma.gTab ++
  -- shift s of each accurate zero cell
  tab "lgamma_zero_shift" Mathri.Lgamma.zsTab ++
  -- centre C of each accurate zero cell, 8 limbs
  tab "lgamma_zero_center" Mathri.Lgamma.zcTab ++
  -- accurate zero cell coefficients, 31 per cell in 136 words: signed, of 6 to 3 limbs
  tab "lgamma_zero_acc_coef" Mathri.Lgamma.zzTab ++
  -- the quick kernel on -1.59 < x < 2.4, 64 cells x 16 words: 13 coefficients, then the error bounds
  tab "lgamma_quick_cell" Mathri.Lgamma.F64.QuickData.lgT

/-- Those of `Mathri.Log`. -/
def logTables : List (String × List Nat) :=
  -- pairs P[j], L[j]: lambda*R[j] and -log(R[j]), natural log
  tab "logf_pl" Mathri.Log.F32.CR.LK.Data.W.tab ++
  -- reciprocals R[j] of the 512 intervals of the pN programs
  tab "log_pn_inv" Mathri.Log.F64.PnTab.R ++
  -- -log R[j]
  tab "log_pn_log" Mathri.Log.F64.PnTab.T ++
  -- centres C[j] of the 512 intervals of the pN programs without FMA
  tab "log_pn_nofma_center" Mathri.Log.F64.NoFma.PnTab.C ++
  -- 1/C[j]
  tab "log_pn_nofma_inv" Mathri.Log.F64.NoFma.PnTab.R ++
  -- log C[j]
  tab "log_pn_nofma_log" Mathri.Log.F64.NoFma.PnTab.T ++
  -- reciprocals R[j] of the 256 intervals of logf_p5, log2f_p5 and log10f_p5
  tab "logf_p5_inv" Mathri.Log.F32.P5.Data.P.R ++
  -- -log R[j]
  tab "logf_p5_log" Mathri.Log.F32.P5.Data.P.T ++
  -- log c[j], c[j] ~ 1/R[j] the centres, for the program without FMA
  tab "logf_p5_nofma_log" Mathri.Log.F32.P5.Data.PN.T

/-- Those of `Mathri.Log10`. -/
def log10Tables : List (String × List Nat) :=
  -- pairs P[j], L[j] for log10f
  tab "log10f_pl" Mathri.Log10.F32.CR.LK.Data.W.tab ++
  -- words of x = 10^k (k <= 22) indexed by exponent field mod 128
  tab "log10_exact_x" Mathri.Log10.lgPowT ++
  -- binary64 words of k at the slots of log10_exact_x
  tab "log10_exact_k" Mathri.Log10.lgPowK ++
  -- reciprocals R[j] of the 512 intervals of the pN programs
  tab "log10_pn_inv" Mathri.Log10.F64.PnTab.R ++
  -- -log10 R[j]
  tab "log10_pn_log" Mathri.Log10.F64.PnTab.T ++
  -- centres C[j] of the 512 intervals of the pN programs without FMA
  tab "log10_pn_nofma_center" Mathri.Log10.F64.NoFma.PnTab.C ++
  -- 1/C[j]
  tab "log10_pn_nofma_inv" Mathri.Log10.F64.NoFma.PnTab.R ++
  -- log10 C[j]
  tab "log10_pn_nofma_log" Mathri.Log10.F64.NoFma.PnTab.T ++
  -- -log10 R[j]
  tab "log10f_p5_log" Mathri.Log10.F32.P5.Data.P.T ++
  -- log10 c[j], c[j] ~ 1/R[j] the centres, for the program without FMA
  tab "log10f_p5_nofma_log" Mathri.Log10.F32.P5.Data.PN.T

/-- Those of `Mathri.Log10p1`. -/
def log10p1Tables : List (String × List Nat) :=
  -- words of x = 10^k - 1 at their slot, else a NaN word
  tab "log10p1f_exact_x" Mathri.Log10p1.exW ++
  -- binary32 words of k at the slots of log10p1f_exact_x
  tab "log10p1f_exact_k" Mathri.Log10p1.exK ++
  -- words of x = 10^k - 1 indexed by the top 12 bits, else 0
  tab "log10p1_exact_x" Mathri.Log10p1.l1pPowT ++
  -- binary64 words of k at the slots of log10p1_exact_x
  tab "log10p1_exact_k" Mathri.Log10p1.l1pPowK

/-- Those of `Mathri.Log1p`. -/
def log1pTables : List (String × List Nat) :=
  -- words of |x| of the exceptions of log1pf, by hash slot
  tab "log1pf_exc_key"
    (Mathri.CellPoly.cpKeys Mathri.Log1p.F32.CR.Gen.log1pfH Mathri.Log1p.F32.CR.Gen.log1pfE) ++
  -- binary64 words of their results
  tab "log1pf_exc_val"
    (Mathri.CellPoly.cpVals Mathri.Log1p.F32.CR.Gen.log1pfH Mathri.Log1p.F32.CR.Gen.log1pfE)

/-- Those of `Mathri.Pi`. -/
def piTables : List (String × List Nat) :=
  -- words of |x| of the exceptions of sinpif, by hash slot
  tab "sinpif_exc_key"
    (Mathri.CellPoly.cpKeys Mathri.Pi.F32.IN.AnyInst.sinH Mathri.Pi.F32.IN.AnyInst.sinE) ++
  -- binary64 words of their results
  tab "sinpif_exc_val"
    (Mathri.CellPoly.cpVals Mathri.Pi.F32.IN.AnyInst.sinH Mathri.Pi.F32.IN.AnyInst.sinE) ++
  -- words of |x| of the exceptions of cospif, by hash slot
  tab "cospif_exc_key"
    (Mathri.CellPoly.cpKeys Mathri.Pi.F32.IN.AnyInst.cosH Mathri.Pi.F32.IN.AnyInst.cosE) ++
  -- binary64 words of their results
  tab "cospif_exc_val"
    (Mathri.CellPoly.cpVals Mathri.Pi.F32.IN.AnyInst.cosH Mathri.Pi.F32.IN.AnyInst.cosE) ++
  -- words of |x| of the exceptions of tanpif, by hash slot
  tab "tanpif_exc_key"
    (Mathri.CellPoly.cpKeys Mathri.Pi.F32.CR.CellPoly.GenTan.H Mathri.Pi.F32.CR.CellPoly.GenTan.E) ++
  -- binary64 words of their results
  tab "tanpif_exc_val"
    (Mathri.CellPoly.cpVals Mathri.Pi.F32.CR.CellPoly.GenTan.H Mathri.Pi.F32.CR.CellPoly.GenTan.E) ++
  -- sin(i*pi/128) and pi*cos(i*pi/128) as double-doubles, a row of 4 words for each i < 256
  tab "sinpi_rows" Mathri.Pi.F64.RowsData.W ++
  -- sinpi at the multiples of 1/2
  tab "sinpi_exact" (Mathri.Pi.ppTab .sin) ++
  -- cospi at the multiples of 1/2
  tab "cospi_exact" (Mathri.Pi.ppTab .cos) ++
  -- tanpi at the multiples of 1/2
  tab "tanpi_exact" (Mathri.Pi.ppTab .tan) ++
  -- tanpi at the multiples of 1/4
  tab "tanpi_in_exact" (Mathri.Pi.inTab .tan)

/-- Those of `Mathri.Rootn`. -/
def rootnTables : List (String × List Nat) :=
  -- trailing-zero counts by de Bruijn index
  tab "rootn_ctz_tab" Mathri.Rootn.ctzTab

/-- Those of `Mathri.Tan`. -/
def tanTables : List (String × List Nat) :=
  -- 4 cubic coefficients of sin(pi*(j/128 + r)) per row j (rows j+64 give cos)
  tab "tan_rows" Mathri.Tan.Row.TT

/-- Those of `Mathri.Tgamma`. -/
def tgammaTables : List (String × List Nat) :=
  -- cells of (n-1)! at index n (0 outside 1..171)
  tab "tgamma_fact_cell" Mathri.Tgamma.tgTbl ++
  -- 44 cells x 16 coefficients of the cell polynomial
  tab "tgammaf_cell_coef" Mathri.Tgamma.F32.CR.Estrin.Data.T ++
  -- high words of the constant coefficient per cell
  tab "tgamma_cell_c0_hi" (Mathri.Tgamma.tgT.getD 0 []) ++
  -- low words of the constant coefficient per cell
  tab "tgamma_cell_c0_lo" (Mathri.Tgamma.tgT.getD 1 []) ++
  -- high words of the linear coefficient per cell
  tab "tgamma_cell_c1_hi" (Mathri.Tgamma.tgT.getD 2 []) ++
  -- low words of the linear coefficient per cell
  tab "tgamma_cell_c1_lo" (Mathri.Tgamma.tgT.getD 3 []) ++
  -- the higher coefficients, a table per degree
  tab "tgamma_cell_c" (Mathri.Tgamma.tgT.drop 4) ++
  -- the quick kernel on -1.59 < x < 2.4, 64 cells x 16 words: 13 coefficients, then the error bounds
  tab "tgamma_quick_cell" Mathri.Lgamma.F64.QuickData.tgT

/-- Exceptions, and what several families share. -/
def sharedTables : List (String × List Nat) :=
  -- words of x (or |x|) of the exceptions of acosf_cr, by hash slot
  tab "acosf_cr_exc_key"
    (Mathri.CellPoly.cpKeys Mathri.Atan.F32.CR.CellPoly.AcosGen.H
      Mathri.Atan.F32.CR.CellPoly.AcosGen.E) ++
  -- binary64 words of their results
  tab "acosf_cr_exc_val"
    (Mathri.CellPoly.cpVals Mathri.Atan.F32.CR.CellPoly.AcosGen.H
      Mathri.Atan.F32.CR.CellPoly.AcosGen.E) ++
  -- words of x (or |x|) of the exceptions of acosf_in, by hash slot (the general program)
  tab "acosf_in_exc32_key" (Mathri.Atan.F32.IN.Inst.acosH.keys Mathri.Atan.F32.IN.Inst.acosEx) ++
  -- binary32 words of their results
  tab "acosf_in_exc32_val" (Mathri.Atan.F32.IN.Inst.acosH.vals Mathri.Atan.F32.IN.Inst.acosEx) ++
  -- words of x (or |x|) of the exceptions of acospif_cr, by hash slot
  tab "acospif_cr_exc_key"
    (Mathri.CellPoly.cpKeys Mathri.Atanpi.F32.CR.AcosData.H Mathri.Atanpi.F32.CR.AcosData.X) ++
  -- binary64 words of their results
  tab "acospif_cr_exc_val"
    (Mathri.CellPoly.cpVals Mathri.Atanpi.F32.CR.AcosData.H Mathri.Atanpi.F32.CR.AcosData.X) ++
  -- words of x (or |x|) of the exceptions of acospif_in, by hash slot
  tab "acospif_in_exc_key"
    (Mathri.CellPoly.cpKeys Mathri.Atanpi.F32.IN.AcosGen.H Mathri.Atanpi.F32.IN.AcosGen.E) ++
  -- binary64 words of their results
  tab "acospif_in_exc_val"
    (Mathri.CellPoly.cpVals Mathri.Atanpi.F32.IN.AcosGen.H Mathri.Atanpi.F32.IN.AcosGen.E) ++
  -- words of x (or |x|) of the exceptions of asinf_cr, by hash slot
  tab "asinf_cr_exc_key"
    (Mathri.CellPoly.cpKeys Mathri.Atan.F32.CR.CellPoly.SqAsinGen.H
      Mathri.Atan.F32.CR.CellPoly.AsinGen.E) ++
  -- binary64 words of their results
  tab "asinf_cr_exc_val"
    (Mathri.CellPoly.cpVals Mathri.Atan.F32.CR.CellPoly.SqAsinGen.H
      Mathri.Atan.F32.CR.CellPoly.AsinGen.E) ++
  -- words of x (or |x|) of the exceptions of asinpif_cr, by hash slot
  tab "asinpif_cr_exc_key"
    (Mathri.CellPoly.cpKeys Mathri.Atanpi.F32.CR.AsinData.H Mathri.Atanpi.F32.CR.AsinData.X) ++
  -- binary64 words of their results
  tab "asinpif_cr_exc_val"
    (Mathri.CellPoly.cpVals Mathri.Atanpi.F32.CR.AsinData.H Mathri.Atanpi.F32.CR.AsinData.X) ++
  -- words of x (or |x|) of the exceptions of asinpif_in, by hash slot
  tab "asinpif_in_exc_key"
    (Mathri.CellPoly.cpKeys Mathri.Atanpi.F32.IN.AsinGen.H Mathri.Atanpi.F32.IN.AsinGen.E) ++
  -- binary64 words of their results
  tab "asinpif_in_exc_val"
    (Mathri.CellPoly.cpVals Mathri.Atanpi.F32.IN.AsinGen.H Mathri.Atanpi.F32.IN.AsinGen.E) ++
  -- rows of asinpif and acospif: 8 words per interval
  tab "asinpif_row" Mathri.Atanpi.F32.CR.ArcRow.Data.T ++
  -- words of x (or |x|) of the exceptions of atanf_cr, by hash slot
  tab "atanf_cr_exc_key"
    (Mathri.CellPoly.cpKeys Mathri.Atan.F32.CR.CellPoly.Gen.H Mathri.Atan.F32.CR.CellPoly.Gen.E)
      ++
  -- binary64 words of their results
  tab "atanf_cr_exc_val"
    (Mathri.CellPoly.cpVals Mathri.Atan.F32.CR.CellPoly.Gen.H Mathri.Atan.F32.CR.CellPoly.Gen.E)
      ++
  -- words of x (or |x|) of the exceptions of atanf_in, by hash slot
  tab "atanf_in_exc_key"
    (Mathri.CellPoly.cpKeys Mathri.Atan.F32.IN.Gen.H Mathri.Atan.F32.IN.Gen.E) ++
  -- binary64 words of their results
  tab "atanf_in_exc_val"
    (Mathri.CellPoly.cpVals Mathri.Atan.F32.IN.Gen.H Mathri.Atan.F32.IN.Gen.E) ++
  -- rows of the first stage of atanpi, asinpi and acospi: 8 words per interval
  tab "atanpi_row" Mathri.Atanpi.F64.CR.RowData.T ++
  -- words of x (or |x|) of the exceptions of atanpif_cr, by hash slot
  tab "atanpif_cr_exc_key"
    (Mathri.CellPoly.cpKeys Mathri.Atanpi.F32.CR.Data.H Mathri.Atanpi.F32.CR.Data.X) ++
  -- binary64 words of their results
  tab "atanpif_cr_exc_val"
    (Mathri.CellPoly.cpVals Mathri.Atanpi.F32.CR.Data.H Mathri.Atanpi.F32.CR.Data.X) ++
  -- words of x (or |x|) of the exceptions of atanpif_in, by hash slot
  tab "atanpif_in_exc_key"
    (Mathri.CellPoly.cpKeys Mathri.Atanpi.F32.CR.Data.H Mathri.Atanpi.F32.IN.Gen.E) ++
  -- binary64 words of their results
  tab "atanpif_in_exc_val"
    (Mathri.CellPoly.cpVals Mathri.Atanpi.F32.CR.Data.H Mathri.Atanpi.F32.IN.Gen.E) ++
  -- rows of atanpif: 8 words per interval
  tab "atanpif_row" Mathri.Atanpi.F32.CR.Row.Data.T ++
  -- words of x (or |x|) of the exceptions of cosf_cr, by hash slot
  tab "cosf_cr_exc_key"
    (Mathri.CellPoly.cpKeys Mathri.Cos.F32.CR.CellPoly.Data.H Mathri.Cos.F32.CR.CellPoly.Data.E)
      ++
  -- binary64 words of their results
  tab "cosf_cr_exc_val"
    (Mathri.CellPoly.cpVals Mathri.Cos.F32.CR.CellPoly.Data.H Mathri.Cos.F32.CR.CellPoly.Data.E)
      ++
  -- words of x (or |x|) of the exceptions of cosf_in, by hash slot (the general program)
  tab "cosf_in_exc32_key" (Mathri.Cos.F32.IN.Gen.exH.keys Mathri.Cos.F32.IN.Gen.ex) ++
  -- binary32 words of their results
  tab "cosf_in_exc32_val" (Mathri.Cos.F32.IN.Gen.exH.vals Mathri.Cos.F32.IN.Gen.ex) ++
  -- words of x (or |x|) of the exceptions of coshf_in, by hash slot
  tab "coshf_in_exc_key"
    (Mathri.CellPoly.cpKeys Mathri.Sinh.F32.IN.Inst.C.Hin Mathri.Sinh.F32.IN.Inst.C.Ein) ++
  -- binary64 words of their results
  tab "coshf_in_exc_val"
    (Mathri.CellPoly.cpVals Mathri.Sinh.F32.IN.Inst.C.Hin Mathri.Sinh.F32.IN.Inst.C.Ein) ++
  -- words of x (or |x|) of the exceptions of cospif_cr, by hash slot (the general program)
  tab "cospif_cr_exc32_key"
    (Mathri.Pi.F32.Inst.cosH.keys (Mathri.Atan.exOf Mathri.TMD.cospifHard)) ++
  -- binary32 words of their results
  tab "cospif_cr_exc32_val"
    (Mathri.Pi.F32.Inst.cosH.vals (Mathri.Atan.exOf Mathri.TMD.cospifHard)) ++
  -- words of x (or |x|) of the exceptions of cospif_cr, by hash slot
  tab "cospif_cr_exc_key"
    (Mathri.CellPoly.cpKeys Mathri.Pi.F32.CR.CellPoly.GenCos.H Mathri.Pi.F32.CR.CellPoly.GenCos.E)
      ++
  -- binary64 words of their results
  tab "cospif_cr_exc_val"
    (Mathri.CellPoly.cpVals Mathri.Pi.F32.CR.CellPoly.GenCos.H Mathri.Pi.F32.CR.CellPoly.GenCos.E)
      ++
  -- cells of the accurate path of erfc, 4 limbs per number
  tab "erfc_acc_cell_coef" (Mathri.Erfc.ecTab Mathri.Erfc.F64.CR.AccData.cells) ++
  -- the four leading coefficients of those cells
  tab "erfc_acc_cell_lead" (Mathri.Erfc.ecTabH Mathri.Erfc.F64.CR.AccData.cells) ++
  -- rows of coefficients of erfcf, one per cell
  tab "erfcf_row" Mathri.Erfc.F32.CR.Estrin.Data.T ++
  -- the same outside round-to-nearest
  tab "erfcf_dir_row" Mathri.Erfc.F32.CR.Estrin.DirData.T ++
  -- words of x (or |x|) of the exceptions of erff_cr, by hash slot
  tab "erff_cr_exc_key" (Mathri.CellPoly.cpKeys Mathri.Erf.F32.CR.Gen.H Mathri.Erf.F32.CR.Gen.X) ++
  -- binary64 words of their results
  tab "erff_cr_exc_val" (Mathri.CellPoly.cpVals Mathri.Erf.F32.CR.Gen.H Mathri.Erf.F32.CR.Gen.X) ++
  -- 10^k for the exact cases of exp10_in
  tab "exp10_in_exact" Mathri.Exp10.e10ExTab ++
  -- words of x (or |x|) of the exceptions of exp10f_cr, by hash slot
  tab "exp10f_cr_exc_key"
    (Mathri.CellPoly.cpKeys Mathri.Exp10.F32.CR.Gen.H Mathri.Exp10.F32.CR.Gen.X) ++
  -- binary64 words of their results
  tab "exp10f_cr_exc_val"
    (Mathri.CellPoly.cpVals Mathri.Exp10.F32.CR.Gen.H Mathri.Exp10.F32.CR.Gen.X) ++
  -- words of x (or |x|) of the exceptions of exp10f_in, by hash slot
  tab "exp10f_in_exc_key"
    (Mathri.CellPoly.cpKeys Mathri.Exp10.F32.IN.Data.H Mathri.Exp10.F32.IN.Data.E) ++
  -- binary64 words of their results
  tab "exp10f_in_exc_val"
    (Mathri.CellPoly.cpVals Mathri.Exp10.F32.IN.Data.H Mathri.Exp10.F32.IN.Data.E) ++
  -- words of x (or |x|) of the exceptions of exp10m1f_cr, by hash slot
  tab "exp10m1f_cr_exc_key"
    (Mathri.CellPoly.cpKeys Mathri.Exp10m1.F32.CR.Gen.H Mathri.Exp10m1.F32.CR.Gen.X) ++
  -- binary64 words of their results
  tab "exp10m1f_cr_exc_val"
    (Mathri.CellPoly.cpVals Mathri.Exp10m1.F32.CR.Gen.H Mathri.Exp10m1.F32.CR.Gen.X) ++
  -- 2^(j/512) of the quick phase
  tab "exp2_quick512" Mathri.Exp2.F64.CR.QuickHData.H512 ++
  -- words of x (or |x|) of the exceptions of exp2f_cr, by hash slot
  tab "exp2f_cr_exc_key"
    (Mathri.CellPoly.cpKeys Mathri.Exp2.F32.CR.Gen.H Mathri.Exp2.F32.CR.Gen.E) ++
  -- binary64 words of their results
  tab "exp2f_cr_exc_val"
    (Mathri.CellPoly.cpVals Mathri.Exp2.F32.CR.Gen.H Mathri.Exp2.F32.CR.Gen.E) ++
  -- words of x (or |x|) of the exceptions of exp2f_in, by hash slot
  tab "exp2f_in_exc_key"
    (Mathri.CellPoly.cpKeys Mathri.Exp2.F32.IN.Gen.H Mathri.Exp2.F32.IN.Gen.E) ++
  -- binary64 words of their results
  tab "exp2f_in_exc_val"
    (Mathri.CellPoly.cpVals Mathri.Exp2.F32.IN.Gen.H Mathri.Exp2.F32.IN.Gen.E) ++
  -- words of x (or |x|) of the exceptions of exp2m1f_cr, by hash slot
  tab "exp2m1f_cr_exc_key" Mathri.Exp2m1.F32.CR.Gen.K ++
  -- numbers of their results in exp2m1f_cr_exc_val, by hash slot
  tab "exp2m1f_cr_exc_idx" (Mathri.CellPoly.cpIdx Mathri.Exp2m1.F32.CR.Gen.H Mathri.Exp2m1.F32.CR.Gen.E) ++
  -- binary64 words of their results, by number
  tab "exp2m1f_cr_exc_val" (Mathri.CellPoly.cpDenseP Mathri.Exp2m1.F32.CR.Gen.E) ++
  -- words of x (or |x|) of the exceptions of expf_cr, by hash slot
  tab "expf_cr_exc_key" (Mathri.CellPoly.cpKeys Mathri.Exp.F32.CR.Gen.H Mathri.Exp.F32.CR.Gen.X) ++
  -- binary64 words of their results
  tab "expf_cr_exc_val" (Mathri.CellPoly.cpVals Mathri.Exp.F32.CR.Gen.H Mathri.Exp.F32.CR.Gen.X) ++
  -- words of x (or |x|) of the exceptions of expf_in, by hash slot
  tab "expf_in_exc_key" (Mathri.CellPoly.cpKeys Mathri.Exp.F32.IN.Gen.H Mathri.Exp.F32.IN.Gen.E) ++
  -- binary64 words of their results
  tab "expf_in_exc_val" (Mathri.CellPoly.cpVals Mathri.Exp.F32.IN.Gen.H Mathri.Exp.F32.IN.Gen.E) ++
  -- words of x (or |x|) of the exceptions of expm1f_in, by hash slot
  tab "expm1f_in_exc_key"
    (Mathri.CellPoly.cpKeys Mathri.Expm1.F32.IN.Data.H Mathri.Expm1.F32.IN.Data.E) ++
  -- binary64 words of their results
  tab "expm1f_in_exc_val"
    (Mathri.CellPoly.cpVals Mathri.Expm1.F32.IN.Data.H Mathri.Expm1.F32.IN.Data.E) ++
  -- words of x (or |x|) of the exceptions of lgammaf_p0, by hash slot
  tab "lgammaf_p0_exc_key" Mathri.Lgamma.F32.P0.Exc.K ++
  -- binary64 words of their results
  tab "lgammaf_p0_exc_val" Mathri.Lgamma.F32.P0.Exc.V ++
  -- high parts of -log10 R[j], fast path
  tab "log10_fast_log_hi" Mathri.Log10.F64.CR.FastData.P.Lh ++
  -- low parts of -log10 R[j], fast path
  tab "log10_fast_log_lo" Mathri.Log10.F64.CR.FastData.P.Ll ++
  -- words of x of the exceptions of log10f_cr and of the powers of ten, by hash slot
  tab "log10f_cr_exc_key"
    (Mathri.CellPoly.cpKeys Mathri.Log10.F32.CR.Gen.H (Mathri.Log10.F32.CR.Gen.E ++
      Mathri.Log10.exactE)) ++
  -- binary64 words of their results
  tab "log10f_cr_exc_val"
    (Mathri.CellPoly.cpVals Mathri.Log10.F32.CR.Gen.H (Mathri.Log10.F32.CR.Gen.E ++
      Mathri.Log10.exactE)) ++
  -- words of x (or |x|) of the exceptions of log10f_in, by hash slot
  tab "log10f_in_exc_key"
    (Mathri.CellPoly.cpKeys Mathri.Log10.F32.IN.Inst.H Mathri.Log10.F32.IN.Inst.E) ++
  -- binary64 words of their results
  tab "log10f_in_exc_val"
    (Mathri.CellPoly.cpVals Mathri.Log10.F32.IN.Inst.H Mathri.Log10.F32.IN.Inst.E) ++
  -- words of x (or |x|) of the exceptions of log10p1f_cr, by hash slot
  tab "log10p1f_cr_exc_key"
    (Mathri.CellPoly.cpKeys Mathri.Log10p1.F32.CR.Gen.log10p1fH
      Mathri.Log10p1.F32.CR.Gen.log10p1fE) ++
  -- binary64 words of their results
  tab "log10p1f_cr_exc_val"
    (Mathri.CellPoly.cpVals Mathri.Log10p1.F32.CR.Gen.log10p1fH
      Mathri.Log10p1.F32.CR.Gen.log10p1fE) ++
  -- high parts of -log2 R[j], fast path
  tab "log2_fast_log_hi" Mathri.Log2.F64.CR.FastData.P.Lh ++
  -- low parts of -log2 R[j], fast path
  tab "log2_fast_log_lo" Mathri.Log2.F64.CR.FastData.P.Ll ++
  -- high parts of -log2 R[j], for log_p1_inv
  tab "log2_p1_hi" Mathri.Log2.F64.P1.Data.P2.Lh ++
  -- low parts of -log2 R[j], for log_p1_inv
  tab "log2_p1_lo" Mathri.Log2.F64.P1.Data.P2.Ll ++
  -- pairs R[j], -log2 R[j] of the pN programs
  tab "log2_p3_inv_log" Mathri.Log2.F64.P3.Data.P2.T ++
  -- words of x (or |x|) of the exceptions of log2p1f_cr, by hash slot
  tab "log2p1f_cr_exc_key" Mathri.Log2p1.F32.CR.Data.K ++
  -- binary64 words of their results
  tab "log2p1f_cr_exc_val" Mathri.Log2p1.F32.CR.Fma.Data.V ++
  -- reciprocals R[j] ~ 1/c of the fast logarithm, for every base
  tab "log_inv" Mathri.Log.F64.CR.FastData.P.R ++
  -- high parts of -log R[j]
  tab "log_log_hi" Mathri.Log.F64.CR.FastData.P.Lh ++
  -- low parts of -log R[j]
  tab "log_log_lo" Mathri.Log.F64.CR.FastData.P.Ll ++
  -- pairs R[j], -log R[j] of the pN programs
  tab "log_p3_inv_log" Mathri.Log2.F64.P3.Data.PE.T ++
  -- words of x (or |x|) of the exceptions of logf_cr, by hash slot
  tab "logf_cr_exc_key"
    (Mathri.CellPoly.cpKeys Mathri.Log.F32.CR.CellPoly.Gen.H Mathri.Log.F32.CR.CellPoly.Gen.E) ++
  -- binary64 words of their results
  tab "logf_cr_exc_val"
    (Mathri.CellPoly.cpVals Mathri.Log.F32.CR.CellPoly.Gen.H Mathri.Log.F32.CR.CellPoly.Gen.E) ++
  -- words of x (or |x|) of the exceptions of logf_in, by hash slot
  tab "logf_in_exc_key" (Mathri.CellPoly.cpKeys Mathri.Log.F32.IN.Inst.H Mathri.Log.F32.IN.Inst.E) ++
  -- binary64 words of their results
  tab "logf_in_exc_val" (Mathri.CellPoly.cpVals Mathri.Log.F32.IN.Inst.H Mathri.Log.F32.IN.Inst.E) ++
  -- pairs R[j], -log2 R[j] of the fast path of powf
  tab "powf_inv_log2"
    (Mathri.Pow.F32.Fast.fkTab Mathri.Log2.F64.Data.W.R Mathri.Log2.F64.Data.W.Lh
      Mathri.Log2.F64.Data.W.Ll) ++
  -- words of x (or |x|) of the exceptions of sinf_cr, by hash slot
  tab "sinf_cr_exc_key"
    (Mathri.CellPoly.cpKeys Mathri.Sin.F32.CR.CellPoly.Data.H Mathri.Sin.F32.CR.CellPoly.Data.E)
      ++
  -- binary64 words of their results
  tab "sinf_cr_exc_val"
    (Mathri.CellPoly.cpVals Mathri.Sin.F32.CR.CellPoly.Data.H Mathri.Sin.F32.CR.CellPoly.Data.E)
      ++
  -- words of x (or |x|) of the exceptions of sinf_in, by hash slot (the general program)
  tab "sinf_in_exc32_key" (Mathri.Sin.F32.IN.Gen.exH.keys Mathri.Sin.F32.IN.Gen.ex) ++
  -- binary32 words of their results
  tab "sinf_in_exc32_val" (Mathri.Sin.F32.IN.Gen.exH.vals Mathri.Sin.F32.IN.Gen.ex) ++
  -- sinf_ph_hi from the exponent field 135 on
  tab "sinf_ph256_hi" (Mathri.Sin.phHI Mathri.Real.piLo 135) ++
  -- the next 32 bits
  tab "sinf_ph256_mid" (Mathri.Sin.phMID Mathri.Real.piLo 135) ++
  -- sinf_ph_hi from the exponent field 129 on
  tab "sinf_ph4_hi" (Mathri.Sin.phHI Mathri.Real.piLo 129) ++
  -- the next 32 bits
  tab "sinf_ph4_mid" (Mathri.Sin.phMID Mathri.Real.piLo 129) ++
  -- 2^(b-55)/pi mod 2^64 by the exponent field b of x: Payne-Hanek of sinf and cosf
  tab "sinf_ph_hi" (Mathri.Sin.phHI Mathri.Real.piLo 142) ++
  -- the next 32 bits
  tab "sinf_ph_mid" (Mathri.Sin.phMID Mathri.Real.piLo 142) ++
  -- words of x (or |x|) of the exceptions of sinhf_cr, by hash slot (the general program)
  tab "sinhf_cr_exc32_key"
    (Mathri.Sinh.F32.Inst.sinhfH.keys (Mathri.Atan.exOf Mathri.TMD.sinhfHard)) ++
  -- binary32 words of their results
  tab "sinhf_cr_exc32_val"
    (Mathri.Sinh.F32.Inst.sinhfH.vals (Mathri.Atan.exOf Mathri.TMD.sinhfHard)) ++
  -- words of x (or |x|) of the exceptions of sinhf_cr, by hash slot
  tab "sinhf_cr_exc_key"
    (Mathri.CellPoly.cpKeys Mathri.Sinh.F32.CR.CellPoly.GenSinhFma.H
      Mathri.Sinh.F32.CR.CellPoly.GenSinh.E) ++
  -- binary64 words of their results
  tab "sinhf_cr_exc_val"
    (Mathri.CellPoly.cpVals Mathri.Sinh.F32.CR.CellPoly.GenSinhFma.H
      Mathri.Sinh.F32.CR.CellPoly.GenSinh.E) ++
  -- words of x (or |x|) of the exceptions of sinhf_in, by hash slot (the general program)
  tab "sinhf_in_exc32_key"
    (Mathri.Sinh.F32.IN.InstRN.sinhH.keys Mathri.Sinh.F32.IN.InstRN.sinhEx) ++
  -- binary32 words of their results
  tab "sinhf_in_exc32_val"
    (Mathri.Sinh.F32.IN.InstRN.sinhH.vals Mathri.Sinh.F32.IN.InstRN.sinhEx) ++
  -- 32-bit digits of 2^1258: the reduction of sin with 1 for 1/pi
  tab "sinpi_red_digits" (digitTab Mathri.Pi.ppBn 64) ++
  -- words of x (or |x|) of the exceptions of sinpif_cr, by hash slot (the general program)
  tab "sinpif_cr_exc32_key"
    (Mathri.Pi.F32.Inst.sinH.keys (Mathri.Atan.exOf Mathri.TMD.sinpifHard)) ++
  -- binary32 words of their results
  tab "sinpif_cr_exc32_val"
    (Mathri.Pi.F32.Inst.sinH.vals (Mathri.Atan.exOf Mathri.TMD.sinpifHard)) ++
  -- words of x (or |x|) of the exceptions of sinpif_cr, by hash slot
  tab "sinpif_cr_exc_key"
    (Mathri.CellPoly.cpKeys Mathri.Pi.F32.CR.CellPoly.GenSin.H Mathri.Pi.F32.CR.CellPoly.GenSin.E)
      ++
  -- binary64 words of their results
  tab "sinpif_cr_exc_val"
    (Mathri.CellPoly.cpVals Mathri.Pi.F32.CR.CellPoly.GenSin.H Mathri.Pi.F32.CR.CellPoly.GenSin.E)
      ++
  -- words of x (or |x|) of the exceptions of tanf_cr, by hash slot (the general program)
  tab "tanf_cr_exc32_key" (Mathri.Tan.F32.Inst.exH.keys Mathri.Tan.F32.Inst.ex) ++
  -- binary32 words of their results
  tab "tanf_cr_exc32_val" (Mathri.Tan.F32.Inst.exH.vals Mathri.Tan.F32.Inst.ex) ++
  -- words of x (or |x|) of the exceptions of tanf_cr, by hash slot
  tab "tanf_cr_exc_key" Mathri.Tan.F32.CR.CellPoly.HashData.K ++
  -- numbers of their results in tanf_cr_exc_val, by hash slot
  tab "tanf_cr_exc_idx"
    (Mathri.CellPoly.cpIdx Mathri.Tan.F32.CR.CellPoly.HashData.H Mathri.Tan.F32.CR.CellPoly.Data.E) ++
  -- binary64 words of their results, by number
  tab "tanf_cr_exc_val" (Mathri.CellPoly.cpDenseP Mathri.Tan.F32.CR.CellPoly.Data.E) ++
  -- words of x (or |x|) of the exceptions of tanf_in, by hash slot (the general program)
  tab "tanf_in_exc32_key" (Mathri.Tan.F32.IN.Gen.exH.keys Mathri.Tan.F32.IN.Gen.ex) ++
  -- binary32 words of their results
  tab "tanf_in_exc32_val" (Mathri.Tan.F32.IN.Gen.exH.vals Mathri.Tan.F32.IN.Gen.ex) ++
  -- words of x (or |x|) of the exceptions of tanhf_cr, by hash slot (the general program)
  tab "tanhf_cr_exc32_key"
    (Mathri.Sinh.F32.Inst.tanhfH.keys (Mathri.Atan.exOf Mathri.TMD.tanhfHard)) ++
  -- binary32 words of their results
  tab "tanhf_cr_exc32_val"
    (Mathri.Sinh.F32.Inst.tanhfH.vals (Mathri.Atan.exOf Mathri.TMD.tanhfHard)) ++
  -- the same at the multiples of 1/4
  tab "tanpi_in_pole"
    ([0x3ff0000000000000#64, 0x3ff0000000000000#64, 0#64, 0x3ff0000000000000#64,
      0x3ff0000000000000#64, 0x3ff0000000000000#64, 0#64, 0x3ff0000000000000#64] : List (BitVec 64))
      ++
  -- 0 at the poles of tanpi, 1 at its zeros
  tab "tanpi_pole"
    ([0x3ff0000000000000#64, 0#64, 0x3ff0000000000000#64, 0#64] : List (BitVec 64)) ++
  -- words of x (or |x|) of the exceptions of tanpif_cr, by hash slot (the general program)
  tab "tanpif_cr_exc32_key"
    (Mathri.Pi.F32.Inst.tanH.keys (Mathri.Atan.exOf Mathri.TMD.tanpifHard)) ++
  -- binary32 words of their results
  tab "tanpif_cr_exc32_val"
    (Mathri.Pi.F32.Inst.tanH.vals (Mathri.Atan.exOf Mathri.TMD.tanpifHard)) ++
  -- words of x (or |x|) of the exceptions of tgammaf_cr, by hash slot
  tab "tgammaf_cr_exc_key" Mathri.Tgamma.F32.CR.Exc.K ++
  -- numbers of their results in tgammaf_cr_exc_val, by hash slot
  tab "tgammaf_cr_exc_idx" (Mathri.CellPoly.cpIdx Mathri.Tgamma.F32.CR.Exc.H Mathri.Tgamma.F32.CR.Exc.X) ++
  -- binary64 words of their results, by number
  tab "tgammaf_cr_exc_val" (Mathri.CellPoly.cpDenseP Mathri.Tgamma.F32.CR.Exc.X)

/-- The columns of the tables of cells of `lgamma` and `tgamma`: one table for each word of a cell. -/
def gammaCellTables : List (String × List Nat) :=
  -- the fast path of lgamma_cr away from the zeros: the coefficients of a cell, in the order read
  -- (the first is lgamma_cell_c0_hi)
  tabFrom "lgamma_cr_cell" 1
    ((List.range' 1 16).map (Mathri.Lgamma.col Mathri.Lgamma.F64.CR.FastData.lgC)) ++
  -- the fast path of tgamma_cr (the others are tgamma_cell_c0_hi, tgamma_cell_c0, tgamma_cell_c1)
  (tabFrom "tgamma_cr_cell" 0
    ((List.range 17).map (Mathri.Lgamma.col Mathri.Lgamma.F64.CR.FastData.tgC))).filter
      (fun t => t.1 != "tgamma_cr_cell0" && t.1 != "tgamma_cr_cell4" && t.1 != "tgamma_cr_cell6") ++
  -- lgamma_cr near a zero: the zero, the value there (high and low), the radius, and the scale
  tab "lgamma_cr_zero_x" (Mathri.Lgamma.lgfZcol fun z => z.getD 0 0) ++
  tab "lgamma_cr_zero_radius" (Mathri.Lgamma.lgfZcol fun z => z.getD 3 0) ++
  tab "lgamma_cr_zero_hi" (Mathri.Lgamma.lgfZcol fun z => z.getD 1 0) ++
  tab "lgamma_cr_zero_lo" (Mathri.Lgamma.lgfZcol fun z => z.getD 2 0) ++
  tab "lgamma_cr_zero_scale" (Mathri.Lgamma.lgfZcol Mathri.Lgamma.zfPow) ++
  tabFrom "lgamma_cr_zero_cell" 0
    ((List.range 18).map fun k => Mathri.Lgamma.lgfZcol fun z => (Mathri.Lgamma.zfH z).getD k 0) ++
  -- lgamma_p0: the coefficients of degree 3 and up
  tabFrom "lgamma_cell_c" 3 (Mathri.Lgamma.lgT.drop 4) ++
  tabFrom "lgamma_zero_c" 2 (Mathri.Lgamma.ZTb.drop 8)

/-- The names of the library's tables. -/
def tables : List (String × List Nat) :=
  asinhTables ++ log2Tables ++ atanTables ++ atan2Tables ++ atanpiTables ++ cbrtTables ++
  sinTables ++ powTables ++ erfTables ++ erfcTables ++ exp2Tables ++ exp10m1Tables ++ sinhTables
  ++ hypotTables ++ lgammaTables ++ logTables ++ log10Tables ++ log10p1Tables ++ log1pTables ++
  piTables ++ rootnTables ++ tanTables ++ tgammaTables ++
    sharedTables ++ gammaCellTables

end Mathri.Registry
