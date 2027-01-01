/-
Every certified program, by family, in the order `mathri-emit` prints them. Add a new instance
module here.

A family's public names (`mathri_<func>_cr`, `mathri_<func>_pN` for every `N` of `Mathri.grid`) run
the programs of its `ladder` with hardware FMA and those of its `ladderNoFma` without, preferred
first (`Mathri.pick`): two independent lists (`Fam`), every program of a ladder the choice of some
name. The programs keep their own names (`mathri_<func>_p<prec>`, `_cr`), which the C
gives only to the programs themselves (`mathri_impl_…`, `MathriEmit`). The other programs are work
versions, for tests and measurements: on every input (`work`: `_cut256` with Payne–Hanek from `2^8`
up, `_acc` the accurate path alone, `_f32` with a binary32 kernel), or on a domain (`sinfDomain`,
`cosfDomain`: `_m256` on `|x| ≤ 256`).
-/
module

public import Mathri.Registry.AnyNoFma
public import Mathri.Exp2.F64.AnyMode.Window
public import Mathri.Registry.Base
public import Mathri.Promise.AnyModeIn
public import Mathri.Promise.Alt2
public import Mathri.Promise.CR64
public import Mathri.Promise.Dir64F
public import Mathri.Sin.F32.P3.GenM256
public import Mathri.Sin.F32.P5.GenM256
public import Mathri.Sin.F32.P3.GenM32768
public import Mathri.Sin.F32.P0.GenM32768
public import Mathri.Sin.F32.P12.Gen
public import Mathri.Sin.F32.P3.Gen
public import Mathri.Sin.F32.P0.Gen
public import Mathri.Sin.F32.P0.GenRow
public import Mathri.Sin.F32.P0.GenScalar
public import Mathri.Sin.F32.P3.GenScalar
public import Mathri.Sin.F32.P12.GenScalar
public import Mathri.Sin.F32.P0.GenAny
public import Mathri.Sin.F32.P3.GenCut256
public import Mathri.Sin.F32.P3.GenCut4
public import Mathri.Sin.F32.CR.Gen
public import Mathri.Sin.F32.CR.CellPoly.Inst
public import Mathri.Sin.F32.CR.RowInst
public import Mathri.Cos.F32.CR.CellPoly.Inst
public import Mathri.Cos.F32.CR.RowInst
public import Mathri.Tan.F32.CR.CellPoly.Inst
public import Mathri.Tan.F32.CR.RowInst
public import Mathri.Cos.F32.P0.GenM32768
public import Mathri.Cos.F32.P0.Gen
public import Mathri.Cos.F32.P0.GenRow
public import Mathri.Cos.F32.P0.GenScalar
public import Mathri.Cos.F32.P3.GenScalar
public import Mathri.Cos.F32.P12.GenScalar
public import Mathri.Cos.F32.P0.GenAny
public import Mathri.Cos.F32.P12.Gen
public import Mathri.Cos.F32.P3.Gen
public import Mathri.Cos.F32.P3.GenM256
public import Mathri.Cos.F32.P3.GenM32768
public import Mathri.Cos.F32.P5.GenM256
public import Mathri.Cos.F32.CR.Gen
public import Mathri.Sin.F64.P0.Gen
public import Mathri.Sin.F64.P2.Gen
public import Mathri.Sin.F64.P9.Gen
public import Mathri.Sin.F64.P26.Gen
public import Mathri.Sin.F64.P29.GenF32
public import Mathri.Sin.F64.CR.GenAcc
public import Mathri.Sin.F64.CR.Gen
public import Mathri.Sin.F64.CR.GenDd
public import Mathri.Cos.F64.P0.Gen
public import Mathri.Cos.F64.P2.Gen
public import Mathri.Cos.F64.P9.Gen
public import Mathri.Cos.F64.P26.Gen
public import Mathri.Cos.F64.CR.Gen
public import Mathri.Cos.F64.CR.GenDd
public import Mathri.Cos.F64.CR.GenAcc
public import Mathri.Tan.F64.P0.Gen
public import Mathri.Tan.F64.P0.GenSpmd
public import Mathri.Tan.F64.P2.Gen
public import Mathri.Tan.F64.P2.GenSpmd
public import Mathri.Tan.F64.P10.Gen
public import Mathri.Tan.F64.P10.GenSpmd
public import Mathri.Tan.F64.P27.Gen
public import Mathri.Tan.F64.P27.GenSpmd
public import Mathri.Tan.F64.CR.Gen
public import Mathri.Tan.F64.CR.GenDd
public import Mathri.Tan.F64.CR.GenSpmd
public import Mathri.Tan.F64.CR.GenAcc
public import Mathri.Tan.F32.Inst
public import Mathri.Tan.F32.P0.Gen
public import Mathri.Tan.F32.P0.NoFma
public import Mathri.Sin.F32.P0.NoFma
public import Mathri.Sin.F32.P3.NoFma.Gen
public import Mathri.Cos.F32.P4.NoFma.Gen
public import Mathri.Cos.F32.P0.NoFma
public import Mathri.Sin.F32.NoFma
public import Mathri.Cos.F32.NoFma
public import Mathri.Tan.F32.P3.Gen
public import Mathri.Tan.F32.P3.NoFma.Gen
public import Mathri.Pi.F32.Inst
public import Mathri.Pi.F32.P2.Gen
public import Mathri.Pi.F32.P4.Gen
public import Mathri.Pi.F32.P12.Gen
public import Mathri.Pi.F32.P13.Gen
public import Mathri.Pi.F32.NoFma
public import Mathri.Pi.F32.P1.NoFma
public import Mathri.Pi.F32.P12.NoFma
public import Mathri.Pi.F32.P13.NoFma
public import Mathri.Pi.F32.P4.NoFma
public import Mathri.Pi.F32.CR.CellPoly.Inst
public import Mathri.Pi.F32.CR.LaneInst
public import Mathri.Pi.F32.CR.CellInst
public import Mathri.Pi.F32.CR.RowInst
public import Mathri.Pi.F32.CR.TanRowInst
public import Mathri.Pi.F32.P0.AnyInst
public import Mathri.Pi.F32.P0.Inst
public import Mathri.Pi.F32.P0.RowInst
public import Mathri.Pi.F32.P0.WideInst
public import Mathri.Pi.F32.P10.Inst
public import Mathri.Pi.F32.P11.Inst
public import Mathri.Pi.F32.IN.RowInst
public import Mathri.Pi.F32.IN.WideInst
public import Mathri.Atan.F32.IN.Inst
public import Mathri.Atan.F32.IN.RowInst
public import Mathri.Sinh.F32.IN.Inst
public import Mathri.Sinh.F32.IN.GenSinh
public import Mathri.Sinh.F32.IN.GenCosh
public import Mathri.Sinh.F32.IN.GenTanh
public import Mathri.Asinh.F32.IN.Gen
public import Mathri.Asinh.F32.IN.Inst
public import Mathri.Pi.F64.Inst
public import Mathri.Pi.F64.RowInst
public import Mathri.Pi.F64.RowLowInst
public import Mathri.Pi.F64.P2.Inst
public import Mathri.Pi.F64.P3.Inst
public import Mathri.Pi.F64.P19.Inst
public import Mathri.Pi.F64.P26.Inst
public import Mathri.Pi.F64.IN.Inst
public import Mathri.Sinh.F64.IN.Inst
public import Mathri.Sinh.F64.IN.GenSinh
public import Mathri.Sinh.F64.IN.GenCosh
public import Mathri.Sinh.F64.IN.GenTanh
public import Mathri.Sinh.F64.IN.NoFma.GenSinh
public import Mathri.Sinh.F64.IN.NoFma.GenCosh
public import Mathri.Sinh.F64.IN.NoFma.GenTanh
public import Mathri.Exp.F32.Inst
public import Mathri.Exp.F32.CR.Gen
public import Mathri.Exp.F32.CR.GenFma
public import Mathri.Exp.F32.CR.GenTab
public import Mathri.Exp.F32.CR.NoFma
public import Mathri.Exp.F32.P0.Gen
public import Mathri.Exp.F32.P0.GenTab
public import Mathri.Exp.F32.P0.GenDir
public import Mathri.Exp.F32.P0.GenAny
public import Mathri.Exp.F32.P0.GenDirScalar
public import Mathri.Exp.F32.P6.Gen
public import Mathri.Exp.F32.P16.Gen
public import Mathri.Exp.F32.P20.Gen
public import Mathri.Exp.F32.QuickInst
public import Mathri.Exp.F32.AnyMode.Inst
public import Mathri.Exp.F32.P0.NoFma
public import Mathri.Exp.F32.P6.NoFma
public import Mathri.Exp.F32.P16.NoFma
public import Mathri.Exp.F64.AnyMode.Dir
public import Mathri.Exp2.F64.AnyMode.Dir
public import Mathri.Exp10.F64.AnyMode.Dir
public import Mathri.Exp2.F32.Inst
public import Mathri.Exp2.F32.CR.Gen
public import Mathri.Exp2.F32.CR.GenFma
public import Mathri.Exp2.F32.CR.GenTab
public import Mathri.Exp2.F32.CR.NoFma
public import Mathri.Exp2.F32.P0.Gen
public import Mathri.Exp2.F32.P0.GenTab
public import Mathri.Exp2.F32.P0.GenDir
public import Mathri.Exp2.F32.P0.GenAny
public import Mathri.Exp2.F32.P0.GenDirScalar
public import Mathri.Exp2.F32.P6.Gen
public import Mathri.Exp2.F32.P16.Gen
public import Mathri.Exp2.F32.P20.Gen
public import Mathri.Exp2.F32.QuickInst
public import Mathri.Exp2.F32.AnyMode.Inst
public import Mathri.Exp2.F32.P0.NoFma
public import Mathri.Exp2.F32.P6.NoFma
public import Mathri.Exp2.F32.P16.NoFma
public import Mathri.Exp2.F64.Inst
public import Mathri.Exp2.F64.CR.Gen
public import Mathri.Exp2.F64.CR.GenDd
public import Mathri.Exp2.F64.CR.NoFma
public import Mathri.Exp2.F64.IN.NoFma
public import Mathri.Exp2.F64.PnInst
public import Mathri.Exp2.F64.P30.Gen
public import Mathri.Exp2.F64.P49.Gen
public import Mathri.Exp2.F64.QuickInst
public import Mathri.Exp2.F64.AnyMode.Inst
public import Mathri.Exp.F64.AnyMode.Inst
public import Mathri.Exp10.F64.AnyMode.Inst
public import Mathri.Log2.F64.AnyMode.Inst
public import Mathri.Log.F64.AnyMode.Inst
public import Mathri.Log10.F64.AnyMode.Inst
public import Mathri.Sinh.F64.AnyMode.Inst
public import Mathri.Sinh.F64.AnyMode.TanhInst
public import Mathri.Sinh.F64.AnyMode.TabInst
public import Mathri.Sinh.F64.AnyMode.TanhTabInst
public import Mathri.Sinh.F64.AnyMode.HypInst
public import Mathri.Asinh.F64.AnyMode.OneDivInst
public import Mathri.Asinh.F64.AnyMode.OneDivIn
public import Mathri.Exp.F64.Inst
public import Mathri.Exp.F64.CR.Gen
public import Mathri.Exp.F64.CR.GenDd
public import Mathri.Exp.F64.CR.NoFma
public import Mathri.Exp.F64.IN.NoFma
public import Mathri.Exp.F64.PnInst
public import Mathri.Exp.F64.P30.Gen
public import Mathri.Exp.F64.P9.Gen
public import Mathri.Exp.F64.P49.Gen
public import Mathri.Exp.F64.QuickInst
public import Mathri.Log2.F32.Inst
public import Mathri.Log2.F32.CR.CellPoly.Gen
public import Mathri.Log2.F32.CR.CellPoly.GenFma
public import Mathri.Log2.F32.CR.LK.Gen
public import Mathri.Log2.F32.CR.LK.GenNoFma
public import Mathri.Log2.F32.CrAlt
public import Mathri.Log2.F32.P0.Gen
public import Mathri.Log2.F64.Inst
public import Mathri.Log2.F64.CR.Gen
public import Mathri.Log2.F64.P0.Gen
public import Mathri.Log2.F64.P2.Gen
public import Mathri.Log2.F64.P3.GenNoFma
public import Mathri.Log2.F64.P20.Gen
public import Mathri.Log2.F64.P1.Gen
public import Mathri.Log2.F64.P3.Gen
public import Mathri.Log2.F64.P26.Gen
public import Mathri.Log2.F32.P1.Gen
public import Mathri.Log2.F32.P5.Gen
public import Mathri.Log2.F32.P6.Gen
public import Mathri.Log2.F32.P16.Gen
public import Mathri.Log2.F32.P19.Gen
public import Mathri.Log.F32.Inst
public import Mathri.Log.F32.CR.CellPoly.Gen
public import Mathri.Log.F32.CR.LK.Gen
public import Mathri.Log.F32.CR.LK.GenNoFma
public import Mathri.Atan.F32.CR.Row.Gen
public import Mathri.Atanpi.F32.CR.Row.Gen
public import Mathri.Atan2.F32.AnyMode.Pn
public import Mathri.Atan.F32.IN.AnyCr
public import Mathri.Atan2.F32.CR.Row.Any
public import Mathri.Atan2.F32.CR.Row.Gen
public import Mathri.Atanpi.F32.CR.Atan2Row.Any
public import Mathri.Atanpi.F32.CR.Atan2Row.Gen
public import Mathri.Atanpi.F32.CR.ArcRow.AsinGen
public import Mathri.Atanpi.F32.CR.ArcRow.AcosGen
public import Mathri.Atan.F32.CR.ArcRow.AsinGen
public import Mathri.Atan.F32.CR.ArcRow.AcosGen
public import Mathri.Atan.F32.CR.CellPoly.Gen
public import Mathri.Atan.F32.CR.CellPoly.AsinGen
public import Mathri.Atan.F32.CR.CellPoly.AcosGen
public import Mathri.Atan.F32.CR.CellPoly.SqAsinGen
public import Mathri.Atan.F32.CR.CellPoly.SqAcosGen
public import Mathri.Log.F32.CrAlt
public import Mathri.Log.F32.P0.Gen
public import Mathri.Log.F64.Inst
public import Mathri.Log.F64.CR.Gen
public import Mathri.Log.F64.P0.Gen
public import Mathri.Log.F64.P2.Gen
public import Mathri.Log.F64.P3.GenNoFma
public import Mathri.Log.F64.P20.Gen
public import Mathri.Atan.F32.Inst
public import Mathri.Atan.F32.P0.Inst
public import Mathri.Atan.F32.P0.GeoInst
public import Mathri.Atan.F32.P0.DirInst
public import Mathri.Atan.F32.P0.RowDirInst
public import Mathri.Atan.F32.P0.NoFma
public import Mathri.Atan.F32.P0.Work
public import Mathri.Atan.F32.P13.NoFma
public import Mathri.Atan.F32.P1.Inst
public import Mathri.Atan.F32.P3.AsinGen
public import Mathri.Atan.F32.P4.Inst
public import Mathri.Atan.F32.P6.Inst
public import Mathri.Atan.F32.P6.AcosGen
public import Mathri.Atan.F32.P6.AtanGen
public import Mathri.Atan.F32.P1.NoFma.Inst
public import Mathri.Atan.F32.P6.NoFma.Inst
public import Mathri.Atan.F32.P13.Inst
public import Mathri.Atan.F64.CR.Inst
public import Mathri.Atan.F64.IN.Inst
public import Mathri.Atan.F64.IN.NearInst
public import Mathri.Atan2.F64.CR.Inst
public import Mathri.Atan2.F64.CR.ZInst
public import Mathri.Atan2.F64.IN.Inst
public import Mathri.Atan2.F64.IN.Z
public import Mathri.Atan2.F64.P0.Inst
public import Mathri.Atan2.F64.P0.XInst
public import Mathri.Atan2.F64.P0.Row
public import Mathri.Atan2.F64.P3.Row
public import Mathri.Atan2.F64.P4.NoFma.Row
public import Mathri.Atan2.F64.P6.Row
public import Mathri.Atan2.F64.P6.NoFma.Row
public import Mathri.Atan2.F64.P12.Inst
public import Mathri.Atan2.F64.P27.Inst
public import Mathri.Atan.F64.P0.Inst
public import Mathri.Atan.F64.P0.XInst
public import Mathri.Atan.F64.CR.XInst
public import Mathri.Atan.F64.CR.ZInst
public import Mathri.Atan.F64.CR.GenV
public import Mathri.Atan.F64.CR.GeoGen
public import Mathri.Atan.F64.CR.NoFma.GeoGen
public import Mathri.Atan.F64.P0.SqInst
public import Mathri.Atan.F64.P0.GeoInst
public import Mathri.Atan.F64.P0.NoFma.GeoInst
public import Mathri.Atan.F64.P2.Inst
public import Mathri.Atan.F64.P10.Inst
public import Mathri.Atan.F64.P12.Inst
public import Mathri.Atan.F64.P18.Gen
public import Mathri.Atan.F64.P18.NoFma.Gen
public import Mathri.Atan.F64.P19.Gen
public import Mathri.Atan.F64.P19.NoFma.Gen
public import Mathri.Atan.F64.P22.Gen
public import Mathri.Atan.F64.P22.NoFma.Gen
public import Mathri.Atan.F64.P26.Inst
public import Mathri.Atan.F64.P27.Inst
public import Mathri.Atan.Promise
public import Mathri.Atanpi.Promise
public import Mathri.Atanpi.F32.CR.Gen
public import Mathri.Atanpi.F32.CR.AsinGen
public import Mathri.Atanpi.F32.CR.AcosGen
public import Mathri.Atanpi.F32.CR.Atan2Gen
public import Mathri.Atanpi.F32.P3.Inst
public import Mathri.Atanpi.F32.P5.Inst
public import Mathri.Atanpi.F32.ArcInst
public import Mathri.Atanpi.F32.P0.CastInst
public import Mathri.Atanpi.F32.P0.NoFma
public import Mathri.Atanpi.F32.P13.Inst
public import Mathri.Atanpi.F32.IN.RowInst
public import Mathri.Atanpi.F32.IN.NoFma
public import Mathri.Atanpi.F32.P13.NoFma
public import Mathri.Atanpi.F32.P13.Atan2NoFma
public import Mathri.Atanpi.F32.P2.Atan2NoFma
public import Mathri.Atanpi.F32.P3.Atan2Gen
public import Mathri.Atanpi.F32.P6.Atan2Gen
public import Mathri.Atanpi.F32.P3.NoFma
public import Mathri.Atanpi.F32.IN.Atan2Gen
public import Mathri.Atanpi.F32.IN.Atan2Row
public import Mathri.Atanpi.F32.IN.Atan2RowAny
public import Mathri.Atanpi.F32.IN.Gen
public import Mathri.Atanpi.F32.IN.AsinGen
public import Mathri.Atanpi.F32.IN.AcosGen
public import Mathri.Atanpi.F32.P0.Atan2Gen
public import Mathri.Atanpi.F32.P0.Atan2Row
public import Mathri.Atanpi.F32.P0.NoFma.Atan2Row
public import Mathri.Atanpi.F32.P12.Atan2Row
public import Mathri.Atanpi.F64.P0.NoFma
public import Mathri.Atanpi.F64.P0.ZGen
public import Mathri.Atanpi.F64.P0.AsinArcGen
public import Mathri.Atanpi.F64.P0.AcosArcGen
public import Mathri.Atanpi.F64.P2.AsinGen
public import Mathri.Atanpi.F64.P2.AcosGen
public import Mathri.Atanpi.F64.P26.AsinGen
public import Mathri.Atanpi.F64.P26.AcosGen
public import Mathri.Atanpi.F32.P12.NoFma.Atan2Row
public import Mathri.Atanpi.F64.P4.Gen
public import Mathri.Atanpi.F64.P4.Atan2Row
public import Mathri.Atanpi.F64.P4.NoFma.Atan2Row
public import Mathri.Atanpi.F64.P6.Atan2Row
public import Mathri.Atanpi.F64.P6.NoFma.Atan2Row
public import Mathri.Atanpi.F64.P13.Atan2Gen
public import Mathri.Atanpi.F64.P13.Gen
public import Mathri.Atanpi.F64.P28.Gen
public import Mathri.Atanpi.F64.P3.AsinGen
public import Mathri.Atanpi.F64.P3.AcosGen
public import Mathri.Atanpi.F64.P27.AsinGen
public import Mathri.Atanpi.F64.P27.AcosGen
public import Mathri.Atanpi.F64.P27.Gen
public import Mathri.Atanpi.F64.CR.Gen
public import Mathri.Atanpi.F64.CR.ZGen
public import Mathri.Atanpi.F64.CR.AcosQuick
public import Mathri.Atanpi.F64.CR.QuickInst
public import Mathri.Atanpi.F64.CR.AsinQuick
public import Mathri.Atanpi.F64.IN.Gen
public import Mathri.Atanpi.F64.IN.ZGen
public import Mathri.Atanpi.F64.IN.AsinRowGen
public import Mathri.Atanpi.F64.IN.AcosRowGen
public import Mathri.Atanpi.F64.CR.AsinGen
public import Mathri.Atanpi.F64.CR.AcosGen
public import Mathri.Atanpi.F64.IN.AsinGen
public import Mathri.Atanpi.F64.IN.AcosGen
public import Mathri.Atanpi.F64.P0.Atan2Gen
public import Mathri.Atanpi.F64.P0.Atan2Row
public import Mathri.Atanpi.F64.CR.Atan2Gen
public import Mathri.Atanpi.F64.CR.Atan2ZGen
public import Mathri.Atanpi.F64.IN.Atan2Gen
public import Mathri.Atanpi.F64.IN.Atan2Z
public import Mathri.Asinh.F32.Inst
public import Mathri.Asinh.F32.CR.CellPoly.Inst
public import Mathri.Asinh.F32.CR.CellPoly.FmaInst
public import Mathri.Asinh.F32.CR.Tab.Gen
public import Mathri.Atan.F32.CrAlt
public import Mathri.Atan.F32.Geo.Alt
public import Mathri.Asinh.F32.P0.Inst
public import Mathri.Asinh.F32.P0.FastRound
public import Mathri.Asinh.F32.P2.Inst
public import Mathri.Asinh.F32.P2.Diff
public import Mathri.Asinh.F32.P3.Inst
public import Mathri.Asinh.F32.P6.Inst
public import Mathri.Asinh.F32.P16.Inst
public import Mathri.Asinh.F32.P2.NoFma
public import Mathri.Asinh.F32.P6.NoFma
public import Mathri.Asinh.F32.P16.NoFma
public import Mathri.Asinh.F64.Inst
public import Mathri.Asinh.F64.P1.Inst
public import Mathri.Asinh.F64.P26.Inst
public import Mathri.Asinh.F64.P0.NoFma
public import Mathri.Asinh.F64.P1.NoFma
public import Mathri.Asinh.F64.P26.NoFma
public import Mathri.Asinh.F64.CR.Inst
public import Mathri.Asinh.F64.CR.Gen
public import Mathri.Asinh.F64.IN.Gen
public import Mathri.Asinh.F64.IN.NoFma
public import Mathri.Asinh.F64.P0.Gen
public import Mathri.Asinh.F64.P2.Gen
public import Mathri.Asinh.F64.P3.Gen
public import Mathri.Asinh.F64.P26.Gen
public import Mathri.Asinh.Promise
public import Mathri.Sinh.F32.Inst
public import Mathri.Sinh.F32.CR.CellPoly.Inst
public import Mathri.Sinh.F32.CR.CellPoly.InstFma
public import Mathri.Sinh.F32.CR.CellPoly.GenSinhFma
public import Mathri.Sinh.F32.CR.GenSinh
public import Mathri.Sinh.F32.CR.GenCosh
public import Mathri.Sinh.F32.CR.GenTanh
public import Mathri.Sinh.F32.CR.CellPoly.GenTanhFma
public import Mathri.Sinh.F32.TanhCrAlt
public import Mathri.Sinh.F32.P0.DirInst
public import Mathri.Sinh.F32.P0.DirTab
public import Mathri.Pi.F32.CrAlt
public import Mathri.Log1p.F32.CrAlt
public import Mathri.Sinh.F32.P0.Inst
public import Mathri.Sinh.F32.P0.GenCoshTab
public import Mathri.Sinh.F32.P0.GenCoshSel
public import Mathri.Sinh.F32.P0.GenSinhSel
public import Mathri.Sinh.F32.P2.GenSinh
public import Mathri.Sinh.F32.P2.GenCosh
public import Mathri.Sinh.F32.P2.NoFma.GenCosh
public import Mathri.Sinh.F32.P3.GenTanh
public import Mathri.Sinh.F32.P6.GenTanh
public import Mathri.Sinh.F32.P17.GenTanh
public import Mathri.Sinh.F32.P0.NoFma.Inst
public import Mathri.Sinh.F32.P6.NoFma.GenTanh
public import Mathri.Sinh.F32.P17.NoFma.GenTanh
public import Mathri.Sinh.F64.Inst
public import Mathri.Sinh.F64.QuickInst
public import Mathri.Expm1.F64.QuickInst
public import Mathri.Sinh.F64.P2.Inst
public import Mathri.Sinh.F64.P2.NoFma
public import Mathri.Sinh.F64.P0.GenTanh
public import Mathri.Sinh.F64.P0.GenSinh
public import Mathri.Sinh.F64.P0.GenCosh
public import Mathri.Sinh.F64.P0.GenTanhTab
public import Mathri.Sinh.F64.P2.GenTanhTab
public import Mathri.Sinh.F64.P5.GenSinh
public import Mathri.Sinh.F64.P5.GenCosh
public import Mathri.Sinh.F64.P0.NoFma.GenSinh
public import Mathri.Sinh.F64.P0.NoFma.GenCosh
public import Mathri.Sinh.F64.P0.NoFma.GenTanh
public import Mathri.Sinh.F64.CR.Inst
public import Mathri.Sinh.F64.CR.GenSinh
public import Mathri.Sinh.F64.CR.GenSinhDd
public import Mathri.Sinh.F64.CR.GenCosh
public import Mathri.Sinh.F64.CR.GenCoshDd
public import Mathri.Sinh.F64.CR.GenTanh
public import Mathri.Sinh.F64.CR.GenTanhDd
public import Mathri.Sinh.F64.CR.NoFma.GenSinh
public import Mathri.Sinh.F64.CR.NoFma.GenCosh
public import Mathri.Sinh.F64.CR.NoFma.GenTanh
public import Mathri.Sinh.Promise
public import Mathri.Log.F64.P1.Gen
public import Mathri.Log.F64.P3.Gen
public import Mathri.Log.F64.P26.Gen
public import Mathri.Log.F32.P1.Gen
public import Mathri.Log.F32.P5.Gen
public import Mathri.Log.F32.P6.Gen
public import Mathri.Log.F32.P16.Gen
public import Mathri.Log.F32.P19.Gen
public import Mathri.Registry.NoFma
public import Mathri.Sin.F64.P26.NoFma
public import Mathri.Sin.F64.P9.NoFma
public import Mathri.Sin.F64.P2.NoFma
public import Mathri.Sin.F64.P0.NoFma
public import Mathri.Cos.F64.P26.NoFma
public import Mathri.Cos.F64.P9.NoFma
public import Mathri.Cos.F64.P2.NoFma
public import Mathri.Cos.F64.P0.NoFma
public import Mathri.Tan.F64.P27.NoFma
public import Mathri.Tan.F64.P10.NoFma
public import Mathri.Tan.F64.P2.NoFma
public import Mathri.Tan.F64.P0.NoFma
public import Mathri.Pi.F64.NoFma.Inst
public import Mathri.Pi.F64.NoFma.RowInst
public import Mathri.Sin.Promise
public import Mathri.Cos.Promise
public import Mathri.Tan.Promise
public import Mathri.Pi.Promise
public import Mathri.Exp2.Promise
public import Mathri.Exp.Promise
public import Mathri.Log2.Promise
public import Mathri.Log.Promise
public import Mathri.Hypot.Promise
public import Mathri.Atan2.Promise
public import Mathri.Atan2.F32.Inst
public import Mathri.Atan2.F32.P0.Gen
public import Mathri.Atan2.F32.P2.Gen
public import Mathri.Atan2.F32.P5.Gen
public import Mathri.Atan2.F32.Pn.Alt
public import Mathri.Atan2.F32.P0.NoFma
public import Mathri.Atan2.F32.P0.Row
public import Mathri.Atan2.F32.P0.RowAny
public import Mathri.Atan2.F32.P0.NoFma.Row
public import Mathri.Atan2.F32.P12.Row
public import Mathri.Atan2.F32.P12.NoFma.Row
public import Mathri.Atan2.F32.P13.NoFma
public import Mathri.Atan2.F32.IN.Gen
public import Mathri.Atan2.F32.IN.Row
public import Mathri.Atan2.F32.IN.RowAny
public import Mathri.Pow.Promise
public import Mathri.Pow.F32.CR.Fma.Inst
public import Mathri.Pow.F32.P9.Inst
public import Mathri.Pow.F32.P9.NoFma
public import Mathri.Pow.F32.P14.Inst
public import Mathri.Pow.F32.FastInst
public import Mathri.Pow.F32.P14.NoFma
public import Mathri.Pow.F32.NoFma
public import Mathri.Pow.F32.ClampInst
public import Mathri.Pow.F32.ShortInst
public import Mathri.Pow.F32.ClampCRInst
public import Mathri.Pow.F64.P0.FsInst
public import Mathri.Pow.F64.P12.LiteInst
public import Mathri.Pow.F64.P25.Inst
public import Mathri.Pow.F64.NoFma
public import Mathri.Pow.F64.SelInst
public import Mathri.Pow.F64.SelP0Inst
public import Mathri.Pow.F64.EarlyInst
public import Mathri.Pow.F64.SelCRInst
public import Mathri.Pow.F64.IN.FsInst
public import Mathri.Rootn.Promise
public import Mathri.Rootn.F32.P14.Inst
public import Mathri.Rootn.F32.P14.NoFma
public import Mathri.Rootn.F32.FastInst
public import Mathri.Rootn.F32.NoFma
public import Mathri.Rootn.F64.FsInst
public import Mathri.Rootn.F64.P12.LiteInst
public import Mathri.Rootn.F64.P25.Inst
public import Mathri.Rootn.F64.NoFma
public import Mathri.Compoundn.Promise
public import Mathri.Compoundn.F32.P14.Inst
public import Mathri.Compoundn.F32.P14.NoFma
public import Mathri.Compoundn.F32.FastInst
public import Mathri.Compoundn.F32.NoFma
public import Mathri.Compoundn.F64.FsInst
public import Mathri.Compoundn.F64.P12.LiteInst
public import Mathri.Compoundn.F64.P25.Inst
public import Mathri.Compoundn.F64.NoFma
public import Mathri.Cbrt.Promise
public import Mathri.Cbrt.F32.CR.Gen
public import Mathri.Cbrt.F32.CR.GenD5
public import Mathri.Cbrt.F32.P16.Gen
public import Mathri.Cbrt.F32.P11.Gen
public import Mathri.Cbrt.F32.P6.Gen
public import Mathri.Cbrt.F32.P3.Gen
public import Mathri.Cbrt.F32.P2.Gen
public import Mathri.Cbrt.F64.CR.Gen
public import Mathri.Cbrt.F64.CR.GenInt
public import Mathri.Cbrt.F64.P40.Gen
public import Mathri.Cbrt.F64.P31.Gen
public import Mathri.Cbrt.F64.P24.Gen
public import Mathri.Cbrt.F64.P21.Gen
public import Mathri.Cbrt.F64.P15.Gen
public import Mathri.Cbrt.F64.P12.Gen
public import Mathri.Cbrt.F64.P5.Gen
public import Mathri.Cbrt.F64.P0.Gen
public import Mathri.Rsqrt.Promise
public import Mathri.Rsqrt.F32.CR.Gen
public import Mathri.Rsqrt.F32.P2.Gen
public import Mathri.Rsqrt.F64.CR.Gen
public import Mathri.Rsqrt.F64.CR.GenInt
public import Mathri.Rsqrt.F64.CR.GenWide
public import Mathri.Rsqrt.F64.P2.Gen
public import Mathri.Rsqrt.F64.P2.GenDiv
public import Mathri.Rsqrt.F64.P43.Gen
public import Mathri.Erf.Promise
public import Mathri.Erf.F32.CR.Estrin.Gen
public import Mathri.Erf.F32.CR.Estrin.NoFma
public import Mathri.Erf.F32.CR.GenAll
public import Mathri.Erf.F32.IN.Row.Gen
public import Mathri.Erf.F32.P0.Gen
public import Mathri.Erf.F32.CR.Any
public import Mathri.Erf.F32.P2.Row.Gen
public import Mathri.Erf.F32.P2.Row.NoFma
public import Mathri.Erf.F32.P16.Row.Gen
public import Mathri.Erf.F32.P16.Row.NoFma
public import Mathri.Erfc.Promise
public import Mathri.Erfc.F32.CR.Estrin.Gen
public import Mathri.Erfc.F32.CR.Estrin.NoFma
public import Mathri.Erfc.F32.CR.GenAll
public import Mathri.Erfc.F32.CR.Any
public import Mathri.Erfc.F32.P5.Row.Gen
public import Mathri.Erfc.F32.P5.Row.NoFma
public import Mathri.Erfc.F32.P16.Row.Gen
public import Mathri.Erfc.F32.P16.Row.NoFma
public import Mathri.Erfc.F32.IN.Row.Gen
public import Mathri.Erfc.F64.P0.Row.Gen
public import Mathri.Erfc.F64.P0.Row.NoFma
public import Mathri.Erfc.F64.P5.Row.Gen
public import Mathri.Erfc.F64.P5.Row.NoFma
public import Mathri.Erfc.F64.CR.DirInst
public import Mathri.Erfc.F64.CR.Row.NoFma
public import Mathri.Erfc.F64.CR.GenAll
public import Mathri.Erf.F64.CR.Row.Gen
public import Mathri.Erf.F64.CR.QuickInst
public import Mathri.Erf.F64.CR.Row.NoFma
public import Mathri.Erf.F64.CR.GenAll
public import Mathri.Erf.F64.P0.Row.Gen
public import Mathri.Erf.F64.P0.Row.NoFma
public import Mathri.Erf.F64.P4.Row.Gen
public import Mathri.Erf.F64.P4.Row.NoFma
public import Mathri.Tgamma.Promise
public import Mathri.Tgamma.F32.CR.Gen
public import Mathri.Tgamma.F32.CR.Estrin.Gen
public import Mathri.Tgamma.F32.CR.GenAll
public import Mathri.Tgamma.F32.IN.Gen
public import Mathri.Tgamma.F32.P0.Gen
public import Mathri.Tgamma.F32.P0.GenFma
public import Mathri.Tgamma.F64.P0.Gen
public import Mathri.Tgamma.F64.CR.Gen
public import Mathri.Tgamma.F64.IN.Gen
public import Mathri.Tgamma.F64.P3.Gen
public import Mathri.Lgamma.Promise
public import Mathri.Lgamma.F32.CR.Gen
public import Mathri.Lgamma.F32.CR.Estrin.GenDual
public import Mathri.Lgamma.F32.CR.Estrin.NoFma
public import Mathri.Lgamma.F32.CR.GenAll
public import Mathri.Lgamma.F32.IN.Gen
public import Mathri.Cbrt.F32.IN.Gen
public import Mathri.Rsqrt.F32.IN.Gen
public import Mathri.Cbrt.F64.IN.Gen
public import Mathri.Rsqrt.F64.IN.Gen
public import Mathri.Erf.F64.IN.Row.Gen
public import Mathri.Erf.F64.IN.Row.NoFma
public import Mathri.Erfc.F64.IN.Row.Gen
public import Mathri.Erfc.F64.IN.Row.NoFma
public import Mathri.Lgamma.F32.P0.Gen
public import Mathri.Lgamma.F32.P0.GenFast
public import Mathri.Lgamma.F64.P0.Gen
public import Mathri.Lgamma.F64.CR.Gen
public import Mathri.Lgamma.F64.IN.Gen
public import Mathri.Pow.F64.CR.LnInst
public import Mathri.Pow.F64.P0.LnInstN
public import Mathri.Hypot.F32.CR.Gen
public import Mathri.Hypot.F32.CR.GenSq
public import Mathri.Hypot.F32.IN.AnyGen
public import Mathri.Exp.F32.IN.Gen
public import Mathri.Exp.F32.IN.GenTab
public import Mathri.Exp.F32.IN.NoFma
public import Mathri.Exp10.F32.IN.Gen
public import Mathri.Exp2m1.F32.IN.Gen
public import Mathri.Exp10m1.F32.IN.Gen
public import Mathri.Expm1.F32.IN.Gen
public import Mathri.Exp2.F32.IN.Gen
public import Mathri.Exp2.F32.IN.GenTab
public import Mathri.Exp2.F32.IN.NoFma
public import Mathri.Log2.F32.IN.Gen
public import Mathri.Log2.F32.IN.Inst
public import Mathri.Log.F32.IN.Gen
public import Mathri.Log.F32.IN.Inst
public import Mathri.Atan.F32.IN.Gen
public import Mathri.Sin.F32.IN.Gen
public import Mathri.Cos.F32.IN.Gen
public import Mathri.Sin.F32.IN.Inst
public import Mathri.Sin.F32.IN.RowInst
public import Mathri.Cos.F32.IN.Inst
public import Mathri.Cos.F32.IN.RowInst
public import Mathri.Tan.F32.IN.Gen
public import Mathri.Tan.F32.IN.Inst
public import Mathri.Tan.F32.IN.RowInst
public import Mathri.Hypot.F32.P20.Gen
public import Mathri.Hypot.F32.P20.GenD
public import Mathri.Hypot.F32.P1.Gen
public import Mathri.Hypot.F64.CR.Gen
public import Mathri.Hypot.F64.CR.GenTab
public import Mathri.Hypot.F64.IN.Gen
public import Mathri.Hypot.F64.P0.Gen
public import Mathri.Hypot.F64.P1.Gen
public import Mathri.Hypot.F64.QuickInst
public import Mathri.Hypot.F64.Direct
public import Mathri.Hypot.F64.WideInst
public import Mathri.Exp2.F64.IN.Gen
public import Mathri.Exp.F64.IN.Gen
public import Mathri.Log2.F64.IN.Gen
public import Mathri.Log2.F64.IN.Inst
public import Mathri.Log.F64.IN.Gen
public import Mathri.Log.F64.IN.Inst
public import Mathri.Sin.F64.IN.Gen
public import Mathri.Sin.F64.AnyMode.Inst
public import Mathri.Tan.F64.AnyMode.Inst
public import Mathri.Pi.F64.AnyMode.Inst
public import Mathri.Pi.F64.AnyMode.RowIn
public import Mathri.Pi.F64.AnyMode.RowInst
public import Mathri.Pi.F64.AnyMode.TauIn
public import Mathri.Pi.F64.AnyMode.TauInst
public import Mathri.Log.F64.AnyMode.CrInst
public import Mathri.Log2.F64.AnyMode.CrInst
public import Mathri.Log10.F64.AnyMode.CrInst
public import Mathri.Log1p.F64.AnyMode.Inst
public import Mathri.Log1p.F64.AnyMode.CrInst
public import Mathri.Log2p1.F64.AnyMode.Inst
public import Mathri.Log2p1.F64.AnyMode.CrInst
public import Mathri.Log10p1.F64.AnyMode.Inst
public import Mathri.Log10p1.F64.AnyMode.CrInst
public import Mathri.Hypot.F64.AnyMode.Inst
public import Mathri.Hypot.F32.AnyMode.Inst
public import Mathri.Atan2.F64.AnyMode.Inst
public import Mathri.Atanpi.F64.AnyMode.In
public import Mathri.Atanpi.F64.AnyMode.Inst
public import Mathri.Atanpi.F64.AnyMode.ArcInst
public import Mathri.Atanpi.F64.AnyMode.QuickInst
public import Mathri.Atanpi.F64.AnyMode.RowInst
public import Mathri.Atanpi.F64.AnyMode.Atan2Inst
public import Mathri.Sinh.F64.AnyMode.TanhDdInst
public import Mathri.Compoundn.F32.AnyMode.Fn
public import Mathri.Atan2.F32.AnyMode.CrFn
public import Mathri.Atanpi.F32.AnyMode.Atan2
public import Mathri.Pow.F64.AnyMode.Inst
public import Mathri.Pow.F64.AnyMode.Early
public import Mathri.Rootn.F64.AnyMode.Inst
public import Mathri.Compoundn.F64.AnyMode.Inst
public import Mathri.Expm1.F64.AnyMode.WideInst
public import Mathri.Exp2m1.F64.AnyMode.WideInst
public import Mathri.Exp10m1.F64.AnyMode.WideInst
public import Mathri.Sinh.F64.AnyMode.P2Inst
public import Mathri.Sinh.F64.AnyMode.HypDdInst
public import Mathri.Sinh.F64.AnyMode.HypIn
public import Mathri.Atan.F64.AnyMode.Inst
public import Mathri.Atan.F64.AnyMode.SqInst
public import Mathri.Pow.F32.AnyMode.Inst
public import Mathri.Pow.F32.AnyMode.LiteInst
public import Mathri.Pow.F32.AnyMode.Pown
public import Mathri.Rootn.F32.AnyMode.Fn
public import Mathri.Cos.F64.AnyMode.Inst
public import Mathri.Cos.F64.IN.Gen
public import Mathri.Tan.F64.IN.Gen
public import Mathri.Hypot.F64.P45.Gen
public import Mathri.Hypot.F64.P49.Gen
public import Mathri.Exp10.Promise
public import Mathri.Exp10.F32.CR.Gen
public import Mathri.Exp10.F32.CR.GenFma
public import Mathri.Exp10.F32.CR.GenTab
public import Mathri.Exp10.F32.CR.NoFma
public import Mathri.Exp10.F32.P0.Gen
public import Mathri.Exp10.F32.P0.GenTab
public import Mathri.Exp10.F32.P0.GenDir
public import Mathri.Exp10.F32.P0.GenAny
public import Mathri.Exp10.F32.P0.GenDirScalar
public import Mathri.Exp10.F32.P7.Gen
public import Mathri.Exp10.F32.P16.Gen
public import Mathri.Exp10.F32.P20.Gen
public import Mathri.Exp10.F32.QuickInst
public import Mathri.Exp10.F32.AnyMode.Inst
public import Mathri.Exp10.F32.P6.NoFma
public import Mathri.Exp10.F32.P16.NoFma
public import Mathri.Exp10.F64.P0.Gen
public import Mathri.Exp10.F64.P49.Gen
public import Mathri.Exp10.F64.QuickInst
public import Mathri.Exp10.F64.P1.NoFma
public import Mathri.Exp10.F64.CR.Gen
public import Mathri.Exp10.F64.CR.GenDd
public import Mathri.Exp10.F64.CR.NoFma
public import Mathri.Exp10.F64.IN.NoFma
public import Mathri.Exp10.F64.PnInst
public import Mathri.Exp10.F64.P30.Gen
public import Mathri.Exp10.F64.IN.Gen
public import Mathri.Exp2m1.Promise
public import Mathri.Exp2m1.F32.CR.Gen
public import Mathri.Exp2m1.F32.CR.GenTab
public import Mathri.Exp2m1.F32.CR.GenVec
public import Mathri.Exp2m1.F32.CR.NoFma
public import Mathri.Exp2m1.F32.P0.GenDir
public import Mathri.Exp2m1.F32.P0.GenTab
public import Mathri.Exp2m1.F32.P3.Gen
public import Mathri.Exp2m1.F32.P3.NoFma
public import Mathri.Exp2m1.F32.P14.Gen
public import Mathri.Exp2m1.F32.QuickInst
public import Mathri.Exp2m1.F32.P14.NoFma
public import Mathri.Exp2m1.F64.P0.Gen
public import Mathri.Exp2m1.F64.P9.Gen
public import Mathri.Exp2m1.F64.P10.Gen
public import Mathri.Exp2m1.F64.CR.Gen
public import Mathri.Exp2m1.F64.CR.QuickInst
public import Mathri.Exp2m1.F64.IN.Gen
public import Mathri.Expm1.Promise
public import Mathri.Expm1.F32.P0.Gen
public import Mathri.Expm1.F32.P0.GenTab
public import Mathri.Expm1.F32.P3.Gen
public import Mathri.Expm1.F32.P3.NoFma
public import Mathri.Expm1.F32.P14.Gen
public import Mathri.Expm1.F32.QuickInst
public import Mathri.Expm1.F32.P14.NoFma
public import Mathri.Expm1.F32.CR.Gen
public import Mathri.Expm1.F32.CR.GenFma
public import Mathri.Expm1.F32.CR.GenTab
public import Mathri.Expm1.F32.CR.GenVec
public import Mathri.Expm1.F32.CR.NoFma
public import Mathri.Expm1.F64.P0.Gen
public import Mathri.Expm1.F64.P9.Gen
public import Mathri.Expm1.F64.P17.Gen
public import Mathri.Expm1.F64.CR.Gen
public import Mathri.Expm1.F64.CR.GenDd
public import Mathri.Expm1.F64.IN.Gen
public import Mathri.Exp10m1.Promise
public import Mathri.Exp10m1.F32.CR.Gen
public import Mathri.Exp10m1.F32.CR.GenTab
public import Mathri.Exp10m1.F32.CR.GenVec
public import Mathri.Exp10m1.F32.CR.NoFma
public import Mathri.Exp10m1.F32.P0.GenDir
public import Mathri.Exp10m1.F32.P0.GenTab
public import Mathri.Exp10m1.F32.P4.Gen
public import Mathri.Exp10m1.F32.P4.NoFma
public import Mathri.Exp10m1.F32.P14.Gen
public import Mathri.Exp10m1.F32.QuickInst
public import Mathri.Exp10m1.F32.P14.NoFma
public import Mathri.Exp10m1.F64.P0.Gen
public import Mathri.Exp10m1.F64.P8.Gen
public import Mathri.Exp10m1.F64.P9.Gen
public import Mathri.Exp10m1.F64.CR.Gen
public import Mathri.Exp10m1.F64.CR.QuickInst
public import Mathri.Exp10m1.F64.IN.Gen
public import Mathri.Log10.Promise
public import Mathri.Log10.F32.CrAlt
public import Mathri.Log10.F32.P0.Gen
public import Mathri.Log10.F32.CR.Gen
public import Mathri.Log10.F32.CR.LK.Gen
public import Mathri.Log10.F32.CR.LK.GenNoFma
public import Mathri.Log10.F32.IN.Gen
public import Mathri.Log10.F32.IN.Inst
public import Mathri.Log10.F64.Inst
public import Mathri.Log10.F64.CR.Gen
public import Mathri.Log10.F64.P0.Gen
public import Mathri.Log10.F64.P2.Gen
public import Mathri.Log10.F64.P3.GenNoFma
public import Mathri.Log10.F64.P20.Gen
public import Mathri.Log10.F64.IN.Gen
public import Mathri.Log10.F64.IN.Inst
public import Mathri.Log10.F32.P5.Gen
public import Mathri.Log10.F32.P7.Gen
public import Mathri.Log10.F32.P17.Gen
public import Mathri.Log10.F32.P20.Gen
public import Mathri.Log10.F64.P4.Gen
public import Mathri.Log10.F64.P27.Gen
public import Mathri.Log1p.Promise
public import Mathri.Log1p.F32.P0.Inst
public import Mathri.Log1p.F32.CR.Gen
public import Mathri.Log1p.F32.CR.LK.Gen
public import Mathri.Log1p.F32.CR.GenV
public import Mathri.Log1p.F32.CR.NoFma
public import Mathri.Log1p.F32.IN.Gen
public import Mathri.Log1p.F32.IN.Inst
public import Mathri.Log1p.F32.IN.NoFma
public import Mathri.Log1p.F32.P6.Gen
public import Mathri.Log1p.F32.P6.GenH2
public import Mathri.Log1p.F32.P16.Gen
public import Mathri.Log1p.F64.P0.Inst
public import Mathri.Log1p.F64.P0.Gen
public import Mathri.Log1p.F64.P0.NoFma
public import Mathri.Log1p.F64.P4.Gen
public import Mathri.Log1p.F64.Spmd.Inst
public import Mathri.Log1p.F64.P4.NoFma
public import Mathri.Log1p.F64.P12.Gen
public import Mathri.Log1p.F64.P12.NoFma
public import Mathri.Log1p.F64.P28.Gen
public import Mathri.Log1p.F64.CR.Inst
public import Mathri.Log1p.F64.CR.Gen
public import Mathri.Log1p.F64.CR.NoFma
public import Mathri.Log1p.F64.IN.Inst
public import Mathri.Log1p.F64.IN.Gen
public import Mathri.Log1p.F64.IN.NoFma
public import Mathri.Log2p1.Promise
public import Mathri.Log2p1.F32.CrAlt
public import Mathri.Log2p1.F32.P0.Gen
public import Mathri.Log2p1.F32.P6.Gen
public import Mathri.Log2p1.F32.P6.GenH2
public import Mathri.Log2p1.F32.P16.Gen
public import Mathri.Log2p1.F32.CR.Gen
public import Mathri.Log2p1.F32.CR.GenFma
public import Mathri.Log2p1.F32.CR.LK.Gen
public import Mathri.Log2p1.F32.CR.GenV
public import Mathri.Log2p1.F32.CR.NoFma
public import Mathri.Log2p1.F32.IN.Gen
public import Mathri.Log2p1.F32.IN.Inst
public import Mathri.Log2p1.F32.IN.NoFma
public import Mathri.Log2p1.F64.P0.Inst
public import Mathri.Log2p1.F64.P0.Gen
public import Mathri.Log2p1.F64.P0.NoFma
public import Mathri.Log2p1.F64.P4.Gen
public import Mathri.Log2p1.F64.P12.Gen
public import Mathri.Log2p1.F64.P12.NoFma
public import Mathri.Log2p1.F64.P28.Gen
public import Mathri.Log2p1.F64.P5.Gen
public import Mathri.Log2p1.F64.P5.NoFma
public import Mathri.Log2p1.F64.CR.Inst
public import Mathri.Log2p1.F64.CR.Gen
public import Mathri.Log2p1.F64.CR.NoFma
public import Mathri.Log2p1.F64.IN.Inst
public import Mathri.Log2p1.F64.IN.Gen
public import Mathri.Log2p1.F64.IN.NoFma
public import Mathri.Log10p1.Promise
public import Mathri.Log10p1.F32.CrAlt
public import Mathri.Log10p1.F32.Inst
public import Mathri.Log10p1.F32.CR.LK.Gen
public import Mathri.Log10p1.F32.CR.GenV
public import Mathri.Log10p1.F32.CR.NoFma
public import Mathri.Log10p1.F32.IN.Gen
public import Mathri.Log10p1.F32.IN.Inst
public import Mathri.Log10p1.F32.IN.NoFma
public import Mathri.Log10p1.F32.P7.Gen
public import Mathri.Log10p1.F32.P7.GenH2
public import Mathri.Log10p1.F32.P17.Gen
public import Mathri.Log10p1.F64.P0.Inst
public import Mathri.Log10p1.F64.P0.Gen
public import Mathri.Log10p1.F64.P0.NoFma
public import Mathri.Log10p1.F64.P4.Gen
public import Mathri.Log10p1.F64.P12.Gen
public import Mathri.Log10p1.F64.P12.NoFma
public import Mathri.Log10p1.F64.P28.Gen
public import Mathri.Log10p1.F64.P5.Gen
public import Mathri.Log10p1.F64.P5.NoFma
public import Mathri.Log10p1.F64.CR.Inst
public import Mathri.Log10p1.F64.CR.Gen
public import Mathri.Log10p1.F64.CR.NoFma
public import Mathri.Log10p1.F64.IN.Inst
public import Mathri.Log10p1.F64.IN.Gen
public import Mathri.Log10p1.F64.IN.NoFma

@[expose] public section

namespace Mathri.Registry

open Mathri

/-- A binary32 π function of `w`. -/
def pi32 (w : Pi.PiFn) (c : Pi.CertifiedPi32) (h : c.which = w := by rfl) : Rung (Pi.pi32 w) :=
  { impl := h ▸ Pi.ofPi32 c }

/-- A binary64 π function of `w`. -/
def pi64 (w : Pi.PiFn) (c : Pi.CertifiedPi64) (h : c.which = w := by rfl) : Rung (Pi.pi64 w) :=
  { impl := h ▸ Pi.ofPi64 c }

/-- `mathri_sinf_cr` with FMA: the row kernel in scalar code, the cell polynomials in SPMD code. -/
def sinfRow : Rung Sin.sinf :=
  { impl := Sin.ofSinfCR Sin.F32.CR.RowInst.sinf_cr "Mathri.TMD.sinf_tmd, Mathri.TMD.sinf_cell"
    spmd := some (Sin.ofSinfCR Sin.F32.CR.CellPoly.Inst.sinf_cr
      "Mathri.TMD.sinf_tmd, Mathri.TMD.sinf_cell") }

def sinf : Fam where
  F := Sin.sinf
  ladder := [
    rungAt (.p 12) (prog Sin.ofSinf Sin.F32.P12.GenScalar.certified) (prog Sin.ofSinf Sin.F32.P12.Gen.certified),
    rungAt (.p 3) (prog Sin.ofSinf Sin.F32.P3.GenScalar.certified) (prog Sin.ofSinf Sin.F32.P3.Gen.certified),
    rungAt (.p 0) (prog Sin.ofSinf Sin.F32.P0.GenScalar.certified) (prog Sin.ofSinf Sin.F32.P0.Gen.certified),
    sinfRow]
  ladderNoFma := [
    rungAt (.p 3) (prog Sin.ofSinf Sin.F32.P0.GenRow.certified) (prog Sin.ofSinf Sin.F32.P3.NoFma.Gen.certified),
    rungAt (.p 0) (prog Sin.ofSinf Sin.F32.P0.GenRow.certified) (prog Sin.ofSinf NoFma.sinfP0),
    { impl := Sin.ofSinfCR Sin.F32.CR.CellPoly.Inst.sinf_cr
        "Mathri.TMD.sinf_tmd, Mathri.TMD.sinf_cell" }]
  work := [
    prog Sin.ofSinf Sin.F32.P3.GenCut256.certified,
    prog Sin.ofSinf Sin.F32.P3.GenCut4.certified,
    prog Sin.ofSinf Sin.F32.P0.GenAny.certified]
  -- the fallback of `p0` outside round-to-nearest (`altModes32NoFma`)
  workNoFma := [prog Sin.ofSinf Sin.F32.P0.GenAny.noFma,
    prog Sin.ofSinf Sin.F32.P0.NoFma.certified]

/-- `mathri_cosf_cr` with FMA: the row kernel in scalar code, the cell polynomials in SPMD code. -/
def cosfRow : Rung Cos.cosf :=
  { impl := Cos.ofCosfCR Cos.F32.CR.RowInst.cosf_cr "Mathri.TMD.cosf_tmd, Mathri.TMD.cosf_cell"
    spmd := some (Cos.ofCosfCR Cos.F32.CR.CellPoly.Inst.cosf_cr
      "Mathri.TMD.cosf_tmd, Mathri.TMD.cosf_cell") }

def cosf : Fam where
  F := Cos.cosf
  ladder := [
    rungAt (.p 12) (prog Cos.ofCosf Cos.F32.P12.GenScalar.certified) (prog Cos.ofCosf Cos.F32.P12.Gen.certified),
    rungAt (.p 3) (prog Cos.ofCosf Cos.F32.P3.GenScalar.certified) (prog Cos.ofCosf Cos.F32.P3.Gen.certified),
    rungAt (.p 0) (prog Cos.ofCosf Cos.F32.P0.GenScalar.certified) (prog Cos.ofCosf Cos.F32.P0.Gen.certified),
    cosfRow]
  ladderNoFma := [
    rungAt (.p 4) (prog Cos.ofCosf Cos.F32.P0.GenRow.certified) (prog Cos.ofCosf Cos.F32.P4.NoFma.Gen.certified),
    rungAt (.p 0) (prog Cos.ofCosf Cos.F32.P0.GenRow.certified) (prog Cos.ofCosf NoFma.cosfP0),
    { impl := Cos.ofCosfCR Cos.F32.CR.CellPoly.Inst.cosf_cr
        "Mathri.TMD.cosf_tmd, Mathri.TMD.cosf_cell" }]
  work := [prog Cos.ofCosf Cos.F32.P0.GenAny.certified]
  -- the fallback of `p0` outside round-to-nearest (`altModes32NoFma`)
  workNoFma := [prog Cos.ofCosf Cos.F32.P0.GenAny.noFma,
    prog Cos.ofCosf Cos.F32.P0.NoFma.certified]

/-- `mathri_tanf_cr` with FMA: the row kernel in scalar code, the cell polynomials in SPMD code. -/
def tanfRow : Rung Tan.tanf :=
  { impl := Tan.ofTanfCR Tan.F32.CR.RowInst.tanf_cr "Mathri.TMD.tanf_tmd, Mathri.TMD.tanf_cell"
    spmd := some (Tan.ofTanfCR Tan.F32.CR.CellPoly.Gen.cr "Mathri.TMD.tanf_cell") }

def tanf : Fam where
  F := Tan.tanf
  ladder := [
    prog Tan.ofTanf Tan.F32.P3.Gen.certified,
    rungAt (.p 0) tanfRow (prog Tan.ofTanf Tan.F32.P0.Gen.certified),
    tanfRow]
  ladderNoFma := [prog Tan.ofTanf Tan.F32.P3.NoFma.Gen.certified,
    rungAt (.p 0)
      { impl := Tan.ofTanfCR Tan.F32.CR.CellPoly.Inst.tanf_cr
          "Mathri.TMD.tanf_tmd, Mathri.TMD.tanf_cell"
        spmd := some (Tan.ofTanfCR Tan.F32.CR.CellPoly.Gen.cr "Mathri.TMD.tanf_cell") }
      (prog Tan.ofTanf Tan.F32.P0.NoFma.certified),
    { impl := Tan.ofTanfCR Tan.F32.CR.CellPoly.Inst.tanf_cr
        "Mathri.TMD.tanf_tmd, Mathri.TMD.tanf_cell"
      spmd := some (Tan.ofTanfCR Tan.F32.CR.CellPoly.Gen.cr "Mathri.TMD.tanf_cell") }]

/-- `mathri_sinpif_cr` with FMA on the M4: the row kernel in scalar code and, in SPMD code, in the directed modes; to
nearest the cell polynomials there, where a row of the table is eight gathers. -/
def sinpifRowM4 : Rung (Pi.pi32 .sin) :=
  { pi32 .sin Pi.F32.CR.RowInst.sinpif_cr with
    spmd := some (Pi.ofPi32 Pi.F32.CR.LaneInst.sinpif_cr) }

/-- The same elsewhere: the cell polynomials in SPMD code in every mode. -/
def sinpifRow : Rung (Pi.pi32 .sin) := rungAt .cr sinpifRowM4 (pi32 .sin Pi.F32.CR.CellInst.sinpif_cr)

/-- `mathri_cospif_cr` with FMA on the M4: the row kernel in scalar code and, in SPMD code, in the directed modes; to
nearest the cell polynomials there, where a row of the table is eight gathers. -/
def cospifRowM4 : Rung (Pi.pi32 .cos) :=
  { pi32 .cos Pi.F32.CR.RowInst.cospif_cr with
    spmd := some (Pi.ofPi32 Pi.F32.CR.LaneInst.cospif_cr) }

/-- The same elsewhere: the cell polynomials in SPMD code in every mode. -/
def cospifRow : Rung (Pi.pi32 .cos) := rungAt .cr cospifRowM4 (pi32 .cos Pi.F32.CR.CellInst.cospif_cr)

def sinpif : Fam where
  F := Pi.pi32 .sin
  -- scalar code runs the row programs, SPMD code the table-free ones (docs/pif.md)
  ladder := [
    rungAt (.p 12) (pi32 .sin Pi.F32.P11.Inst.sinpif_p11) (pi32 .sin Pi.F32.P12.Gen.sinpif_p12),
    rungAt (.p 2) (pi32 .sin Pi.F32.P0.RowInst.sinpif_p0) (pi32 .sin Pi.F32.P2.Gen.sinpif_p2),
    rungAt (.p 1) (pi32 .sin Pi.F32.P0.RowInst.sinpif_p0) (pi32 .sin Pi.F32.Inst.sinpif_p1),
    rungAt (.p 0) (pi32 .sin Pi.F32.P0.RowInst.sinpif_p0) (pi32 .sin Pi.F32.P0.WideInst.sinpif_p0),
    sinpifRow]
  -- without FMA: the p2 program only in SPMD code, `p0` in scalar code (docs/pif.md)
  ladderNoFma := [
    pi32 .sin Pi.F32.P12.NoFma.sinpif_p12,
    rungAt (.p 2) (pi32 .sin Pi.F32.P0.WideInst.sinpif_p0NoFma) (pi32 .sin Pi.F32.NoFma.sinpif_p2),
    pi32 .sin Pi.F32.P0.WideInst.sinpif_p0NoFma,
    pi32 .sin Pi.F32.CR.CellPoly.Inst.sinpif_cr]
  -- not the p1 program, no faster at 8 lanes on the M4
  ladderM4 := [
    rungAt (.p 12) (pi32 .sin Pi.F32.P11.Inst.sinpif_p11) (pi32 .sin Pi.F32.P12.Gen.sinpif_p12),
    rungAt (.p 2) (pi32 .sin Pi.F32.P0.RowInst.sinpif_p0) (pi32 .sin Pi.F32.P2.Gen.sinpif_p2),
    rungAt (.p 0) (pi32 .sin Pi.F32.P0.RowInst.sinpif_p0) (pi32 .sin Pi.F32.P0.WideInst.sinpif_p0),
    sinpifRowM4]
  -- `mathri_sinpif_p0` is what the others run outside round-to-nearest (`altModes32`, `altModes32NoFma`)
  work := [pi32 .sin Pi.F32.P0.AnyInst.sinpif_p0]
  workNoFma := [pi32 .sin Pi.F32.P1.NoFma.sinpif_p1,
    pi32 .sin Pi.F32.P0.Inst.sinpif_p0NoFma]

def cospif : Fam where
  F := Pi.pi32 .cos
  -- scalar code runs the row programs, SPMD code the table-free ones (docs/pif.md)
  ladder := [
    rungAt (.p 12) (pi32 .cos Pi.F32.P11.Inst.cospif_p11) (pi32 .cos Pi.F32.P12.Gen.cospif_p12),
    rungAt (.p 2) (pi32 .cos Pi.F32.P0.RowInst.cospif_p0) (pi32 .cos Pi.F32.P2.Gen.cospif_p2),
    rungAt (.p 1) (pi32 .cos Pi.F32.P0.RowInst.cospif_p0) (pi32 .cos Pi.F32.Inst.cospif_p1),
    rungAt (.p 0) (pi32 .cos Pi.F32.P0.RowInst.cospif_p0) (pi32 .cos Pi.F32.P0.WideInst.cospif_p0),
    cospifRow]
  -- without FMA: the p2 and p0 programs only in SPMD code, `cr` in scalar code (docs/pif.md)
  ladderNoFma := [
    pi32 .cos Pi.F32.P12.NoFma.cospif_p12,
    rungAt (.p 2) (pi32 .cos Pi.F32.CR.CellPoly.Inst.cospif_cr) (pi32 .cos Pi.F32.NoFma.cospif_p2),
    rungAt (.p 0) (pi32 .cos Pi.F32.CR.CellPoly.Inst.cospif_cr)
      (pi32 .cos Pi.F32.P0.WideInst.cospif_p0NoFma),
    pi32 .cos Pi.F32.CR.CellPoly.Inst.cospif_cr]
  -- not the p1 program, no faster at 8 lanes on the M4
  ladderM4 := [
    rungAt (.p 12) (pi32 .cos Pi.F32.P11.Inst.cospif_p11) (pi32 .cos Pi.F32.P12.Gen.cospif_p12),
    rungAt (.p 2) (pi32 .cos Pi.F32.P0.RowInst.cospif_p0) (pi32 .cos Pi.F32.P2.Gen.cospif_p2),
    rungAt (.p 0) (pi32 .cos Pi.F32.P0.RowInst.cospif_p0) (pi32 .cos Pi.F32.P0.WideInst.cospif_p0),
    cospifRowM4]
  -- `mathri_cospif_p0` is what the others run outside round-to-nearest (`altModes32`, `altModes32NoFma`)
  work := [pi32 .cos Pi.F32.P0.AnyInst.cospif_p0]
  workNoFma := [pi32 .cos Pi.F32.P1.NoFma.cospif_p1,
    pi32 .cos Pi.F32.P0.Inst.cospif_p0NoFma]

/-- `mathri_tanpif_cr` with FMA on the M4: the row kernel in scalar code and, in SPMD code, in the directed modes; to
nearest the cell polynomials there, where a row of the table is eight gathers. -/
def tanpifRowM4 : Rung (Pi.pi32 .tan) :=
  { pi32 .tan Pi.F32.CR.TanRowInst.tanpif_cr with
    spmd := some (Pi.ofPi32 Pi.F32.CR.LaneInst.tanpif_cr) }

/-- The same elsewhere: the cell polynomials in SPMD code in every mode. -/
def tanpifRow : Rung (Pi.pi32 .tan) := rungAt .cr tanpifRowM4 (pi32 .tan Pi.F32.CR.CellInst.tanpif_cr)

def tanpif : Fam where
  F := Pi.pi32 .tan
  ladder := [
    rungAt (.p 13) (pi32 .tan Pi.F32.P10.Inst.tanpif_p10) (pi32 .tan Pi.F32.P13.Gen.tanpif_p13),
    rungAt (.p 10) (pi32 .tan Pi.F32.P10.Inst.tanpif_p10) (pi32 .tan Pi.F32.P4.Gen.tanpif_p4),
    rungAt (.p 4) (pi32 .tan Pi.F32.P0.RowInst.tanpif_p0)
      (pi32 .tan Pi.F32.P4.Gen.tanpif_p4),
    rungAt (.p 3) (pi32 .tan Pi.F32.P0.RowInst.tanpif_p0)
      (pi32 .tan Pi.F32.Inst.tanpif_p3),
    rungAt (.p 0) (pi32 .tan Pi.F32.P0.RowInst.tanpif_p0)
      (pi32 .tan Pi.F32.P0.WideInst.tanpif_p0),
    tanpifRow]
  -- without FMA: the p13, p4 and p3 programs only in SPMD code, `p0` in scalar code (docs/pif.md)
  ladderNoFma := [
    rungAt (.p 13) (pi32 .tan Pi.F32.P0.WideInst.tanpif_p0NoFma) (pi32 .tan Pi.F32.P13.NoFma.tanpif_p13),
    rungAt (.p 4) (pi32 .tan Pi.F32.P0.WideInst.tanpif_p0NoFma) (pi32 .tan Pi.F32.P4.NoFma.tanpif_p4),
    rungAt (.p 3) (pi32 .tan Pi.F32.P0.WideInst.tanpif_p0NoFma) (pi32 .tan Pi.F32.NoFma.tanpif_p3),
    pi32 .tan Pi.F32.P0.WideInst.tanpif_p0NoFma,
    pi32 .tan Pi.F32.CR.CellPoly.Inst.tanpif_cr]
  -- not the p3 program, no faster at 8 lanes on the M4
  ladderM4 := [
    rungAt (.p 13) (pi32 .tan Pi.F32.P10.Inst.tanpif_p10) (pi32 .tan Pi.F32.P13.Gen.tanpif_p13),
    rungAt (.p 10) (pi32 .tan Pi.F32.P10.Inst.tanpif_p10) (pi32 .tan Pi.F32.P4.Gen.tanpif_p4),
    rungAt (.p 4) (pi32 .tan Pi.F32.P0.RowInst.tanpif_p0)
      (pi32 .tan Pi.F32.P4.Gen.tanpif_p4),
    rungAt (.p 0) (pi32 .tan Pi.F32.P0.RowInst.tanpif_p0)
      (pi32 .tan Pi.F32.P0.WideInst.tanpif_p0),
    tanpifRowM4]
  -- what the others run outside round-to-nearest (`altModes32`, `altModes32NoFma`)
  work := [pi32 .tan Pi.F32.P0.AnyInst.tanpif_p0]
  workNoFma := [pi32 .tan Pi.F32.P0.Inst.tanpif_p0NoFma]

/-- `prog` for a program whose theorem rests on the axiom `ax`, its accuracy a `_pN`. -/
def progAx {C Fn : Type} {F : Family Fn} (mk : C → Impl F) (ax : String) (c : C) : Rung F :=
  { impl := { mk c with axiom_ := some ax } }

/-- The scalar `p0` with FMA is `cr`'s table kernel inside the family's ends, in every rounding mode
(`Mathri.Exp2.F32.P0.GenAny`), the other scalar `pN` are binary32 kernels on a table, or Schraudolph's trick,
in every rounding mode as well (`Mathri.Exp2.F32.AnyMode.Inst`). In the SPMD versions `p0` is that table with a quadratic (`Mathri.FastM.tail2F`).
The work versions `GenAny.dir` and, without FMA, `Mathri.Exp2.F32.P0.GenDir` are what the SPMD `p0`, `p1`, `p6`,
`p16` and the FMA-free `p6`, `p16` run outside round-to-nearest (`altModes32`, `altModes32NoFma`).
Without FMA the scalar `p0`, `p16` and `p20` are the programs of the SPMD versions under other names
(`Mathri.Exp2.F32.P0.GenDirScalar`), which run `GenDirScalar.noFma` outside round-to-nearest. -/
def exp2f : Fam where
  F := Exp2.exp2f
  ladder := [
    rungAt (.p 20) (progAx Exp2.ofExp2f "Mathri.TMD.exp2f_cell" Exp2.F32.AnyMode.Inst.p20)
      (prog Exp2.ofExp2f Exp2.F32.P20.Gen.p20),
    rungAt (.p 16) (progAx Exp2.ofExp2f "Mathri.TMD.exp2f_cell" Exp2.F32.AnyMode.Inst.p16)
      (prog Exp2.ofExp2f Exp2.F32.P16.Gen.p16),
    rungAt (.p 6) (progAx Exp2.ofExp2f "Mathri.TMD.exp2f_cell" Exp2.F32.AnyMode.Inst.p6)
      (prog Exp2.ofExp2f Exp2.F32.P6.Gen.p6),
    rungAt (.p 1) (progAx Exp2.ofExp2f "Mathri.TMD.exp2f_cell" Exp2.F32.P0.GenAny.certified)
      (prog Exp2.ofExp2f Exp2.F32.Inst.p1),
    rungAt (.p 0) (progAx Exp2.ofExp2f "Mathri.TMD.exp2f_cell" Exp2.F32.P0.GenAny.certified)
      (prog Exp2.ofExp2f Exp2.F32.P0.GenTab.certified),
    rungAt .cr (prog Exp2.ofExp2fCR Exp2.F32.QuickInst.cr)
      (prog Exp2.ofExp2fCR Exp2.F32.CR.GenTab.prev)]
  ladderNoFma := [
    rungAt (.p 20) (prog Exp2.ofExp2f Exp2.F32.P0.GenDirScalar.p20)
      (prog Exp2.ofExp2f Exp2.F32.P20.Gen.p20NoFma),
    rungAt (.p 16) (prog Exp2.ofExp2f Exp2.F32.P0.GenDirScalar.p16)
      (prog Exp2.ofExp2f Exp2.F32.P16.NoFma.certified),
    rungAt (.p 6) (prog Exp2.ofExp2f Exp2.F32.P0.GenDirScalar.p0)
      (prog Exp2.ofExp2f Exp2.F32.P6.NoFma.certified),
    rungAt (.p 0) (prog Exp2.ofExp2f Exp2.F32.P0.GenDirScalar.p0)
      (prog Exp2.ofExp2f Exp2.F32.P0.NoFma.certified),
    rungAt .cr (prog Exp2.ofExp2fCR Exp2.F32.QuickInst.crNoFma) (prog Exp2.ofExp2fCR Exp2.F32.CR.NoFma.cr)]
  work := [progAx Exp2.ofExp2f "Mathri.TMD.exp2f_cell" Exp2.F32.P0.GenAny.dir]
  workNoFma := [prog Exp2.ofExp2f Exp2.F32.P0.GenDir.noFma,
    prog Exp2.ofExp2f Exp2.F32.P0.GenDirScalar.noFma]

/-- The scalar `p0` with FMA is `cr`'s table kernel inside the family's ends, in every rounding mode
(`Mathri.Exp.F32.P0.GenAny`), the other scalar `pN` are as those of `exp2f`
(`Mathri.Exp.F32.AnyMode.Inst`). In the SPMD versions `p0` is that table with a quadratic (`Mathri.FastM.tail2F`).
The work versions `GenAny.dir` and, without FMA, `Mathri.Exp.F32.P0.GenDir` are what the SPMD `p0`, `p1`, `p6`,
`p16` and the FMA-free `p6`, `p16` run outside round-to-nearest (`altModes32`, `altModes32NoFma`).
Without FMA the scalar `pN` run `Mathri.Exp.F32.P0.GenDirScalar` instead, which takes inputs of
every magnitude without the shell's branches. -/
def expf : Fam where
  F := Exp.expf
  ladder := [
    rungAt (.p 20) (progAx Exp.ofExpf "Mathri.TMD.expf_cell" Exp.F32.AnyMode.Inst.p20)
      (prog Exp.ofExpf Exp.F32.P20.Gen.p20),
    rungAt (.p 16) (progAx Exp.ofExpf "Mathri.TMD.expf_cell" Exp.F32.AnyMode.Inst.p16)
      (prog Exp.ofExpf Exp.F32.P16.Gen.p16),
    rungAt (.p 6) (progAx Exp.ofExpf "Mathri.TMD.expf_cell" Exp.F32.AnyMode.Inst.p6)
      (prog Exp.ofExpf Exp.F32.P6.Gen.p6),
    rungAt (.p 1) (progAx Exp.ofExpf "Mathri.TMD.expf_cell" Exp.F32.P0.GenAny.certified)
      (prog Exp.ofExpf Exp.F32.Inst.p1),
    rungAt (.p 0) (progAx Exp.ofExpf "Mathri.TMD.expf_cell" Exp.F32.P0.GenAny.certified)
      (prog Exp.ofExpf Exp.F32.P0.GenTab.certified),
    rungAt .cr (prog Exp.ofExpfCR Exp.F32.QuickInst.cr)
      (prog Exp.ofExpfCR Exp.F32.CR.GenTab.prev)]
  ladderNoFma := [
    rungAt (.p 20) (prog Exp.ofExpf Exp.F32.QuickInst.p20NoFma)
      (prog Exp.ofExpf Exp.F32.P20.Gen.p20NoFma),
    rungAt (.p 16) (prog Exp.ofExpf Exp.F32.QuickInst.p16NoFma)
      (prog Exp.ofExpf Exp.F32.P16.NoFma.certified),
    rungAt (.p 6) (prog Exp.ofExpf Exp.F32.P0.NoFma.certified)
      (prog Exp.ofExpf Exp.F32.P6.NoFma.certified),
    rungAt (.p 0) (prog Exp.ofExpf Exp.F32.P0.NoFma.certified)
      (prog Exp.ofExpfCR Exp.F32.CR.NoFma.cr),
    rungAt .cr (prog Exp.ofExpfCR Exp.F32.QuickInst.crNoFma) (prog Exp.ofExpfCR Exp.F32.CR.NoFma.cr)]
  work := [progAx Exp.ofExpf "Mathri.TMD.expf_cell" Exp.F32.P0.GenAny.dir]
  workNoFma := [prog Exp.ofExpf Exp.F32.P0.GenDir.noFma,
    prog Exp.ofExpf Exp.F32.P0.GenDirScalar.noFma]

/-- The scalar `p0` with FMA is `cr`'s table kernel inside the family's ends, in every rounding mode
(`Mathri.Exp10.F32.P0.GenAny`), the other scalar `pN` are as those of `exp2f`
(`Mathri.Exp10.F32.AnyMode.Inst`). In the SPMD versions `p0` is that table with a quadratic
(`Mathri.FastM.tail2F`). Without FMA `cr` (with its fast
path) is faster than the `p0` program (`Mathri.Exp10.F32.P0.Gen`), so that serves no name. The work
versions `GenAny.dir` and, without FMA, `Mathri.Exp10.F32.P0.GenDir` are what the SPMD `p0`, `p7`, `p16` and
the FMA-free `p6`, `p16` run outside round-to-nearest (`altModes32`, `altModes32NoFma`).
Without FMA the scalar `pN` run `Mathri.Exp10.F32.P0.GenDirScalar` instead, which takes inputs of
every magnitude without the shell's branches. -/
def exp10f : Fam where
  F := Exp10.exp10f
  ladder := [
    rungAt (.p 20) (progAx Exp10.ofExp10f "Mathri.TMD.exp10f_cell" Exp10.F32.AnyMode.Inst.p20)
      (prog Exp10.ofExp10f Exp10.F32.P20.Gen.p20),
    rungAt (.p 16) (progAx Exp10.ofExp10f "Mathri.TMD.exp10f_cell" Exp10.F32.AnyMode.Inst.p16)
      (prog Exp10.ofExp10f Exp10.F32.P16.Gen.p16),
    rungAt (.p 7) (progAx Exp10.ofExp10f "Mathri.TMD.exp10f_cell" Exp10.F32.AnyMode.Inst.p7)
      (prog Exp10.ofExp10f Exp10.F32.P7.Gen.p7),
    rungAt (.p 0) (progAx Exp10.ofExp10f "Mathri.TMD.exp10f_cell" Exp10.F32.P0.GenAny.certified)
      (prog Exp10.ofExp10f Exp10.F32.P0.GenTab.certified),
    rungAt .cr (prog Exp10.ofExp10fCR Exp10.F32.QuickInst.cr)
      (prog Exp10.ofExp10fCR Exp10.F32.CR.GenTab.prev)]
  ladderNoFma := [
    rungAt (.p 20) (prog Exp10.ofExp10f Exp10.F32.QuickInst.p20NoFma)
      (prog Exp10.ofExp10f Exp10.F32.P20.Gen.p20NoFma),
    rungAt (.p 16) (prog Exp10.ofExp10f Exp10.F32.QuickInst.p16NoFma)
      (prog Exp10.ofExp10f Exp10.F32.P16.NoFma.certified),
    rungAt (.p 6) (prog Exp10.ofExp10f Exp10.F32.QuickInst.p6NoFma)
      (prog Exp10.ofExp10f Exp10.F32.P6.NoFma.certified),
    rungAt .cr (prog Exp10.ofExp10fCR Exp10.F32.QuickInst.crNoFma) (prog Exp10.ofExp10fCR Exp10.F32.CR.NoFma.cr)]
  work := [progAx Exp10.ofExp10f "Mathri.TMD.exp10f_cell" Exp10.F32.P0.GenAny.dir]
  workNoFma := [prog Exp10.ofExp10f Exp10.F32.P0.GenDir.noFma,
    prog Exp10.ofExp10f Exp10.F32.P0.GenDirScalar.noFma]

/-- `p0` is a program in binary64 arithmetic (`Mathri.Exp2m1.F32.P0.GenTab`), which also serves the
scalar `p3`, with FMA and without. Outside round-to-nearest it, `p3` and `p14` run a work version:
with FMA `mathri_exp2m1f_p0_tab_dir` of the same module (`cr` with the family's `+∞`), without
`Mathri.Exp2m1.F32.P0.GenDir` (`cr` with that `+∞`). The older `p0` (`Mathri.Exp2m1.F32.P0.Gen`) is
their slow path. In the scalar
versions with FMA a block takes the trivial results in front of the slow path: `Mathri.Exp2m1.F32.QuickInst`,
whose `p0`, in every mode, is what `p0`, `p3` and `p14` run outside round-to-nearest. -/
def exp2m1f : Fam where
  F := Exp2m1.exp2m1f
  ladder := [rungAt (.p 14) (prog Exp2m1.ofExp2m1f Exp2m1.F32.QuickInst.p14)
      (prog Exp2m1.ofExp2m1f Exp2m1.F32.P14.Gen.p14),
    rungAt (.p 3) (prog Exp2m1.ofExp2m1f Exp2m1.F32.QuickInst.p0rn)
      (prog Exp2m1.ofExp2m1f Exp2m1.F32.P3.Gen.p3),
    rungAt (.p 0) (prog Exp2m1.ofExp2m1f Exp2m1.F32.QuickInst.p0rn)
      (prog Exp2m1.ofExp2m1f Exp2m1.F32.P0.GenTab.certified),
    rungAt .cr (prog Exp2m1.ofExp2m1fCR Exp2m1.F32.QuickInst.cr)
      (prog Exp2m1.ofExp2m1fCR Exp2m1.F32.CR.GenVec.cr)]
  ladderNoFma := [prog Exp2m1.ofExp2m1f Exp2m1.F32.P14.NoFma.certified,
    rungAt (.p 3) (prog Exp2m1.ofExp2m1f Exp2m1.F32.P0.GenTab.noFma)
      (prog Exp2m1.ofExp2m1f Exp2m1.F32.P3.NoFma.certified),
    prog Exp2m1.ofExp2m1f Exp2m1.F32.P0.GenTab.noFma,
    prog Exp2m1.ofExp2m1fCR Exp2m1.F32.CR.NoFma.cr]
  work := [prog Exp2m1.ofExp2m1f Exp2m1.F32.P0.GenTab.dir,
    prog Exp2m1.ofExp2m1f Exp2m1.F32.QuickInst.p0]
  workNoFma := [prog Exp2m1.ofExp2m1f Exp2m1.F32.P0.GenDir.certified]

/-- `p0` is a program in binary64 arithmetic (`Mathri.Expm1.F32.P0.GenTab`), which also serves the
scalar `p3`, with FMA and without. Outside round-to-nearest it, `p3` and `p14` run a work version:
with FMA `mathri_expm1f_p0_tab_dir` of the same module (`cr` with the family's `+∞`), without the
older `p0` (`Mathri.Expm1.F32.P0.Gen`). The older `p0` (`Mathri.Expm1.F32.P0.Gen`) is their slow
path. In the scalar
versions with FMA a block takes the trivial results in front of the slow path: `Mathri.Expm1.F32.QuickInst`,
whose `p0`, in every mode, is what `p0`, `p3` and `p14` run outside round-to-nearest. -/
def expm1f : Fam where
  F := Expm1.expm1f
  ladder := [
    rungAt (.p 14) (prog Expm1.ofExpm1f Expm1.F32.QuickInst.p14)
      (prog Expm1.ofExpm1f Expm1.F32.P14.Gen.p14),
    rungAt (.p 3) (prog Expm1.ofExpm1f Expm1.F32.QuickInst.p0rn)
      (prog Expm1.ofExpm1f Expm1.F32.P3.Gen.p3),
    rungAt (.p 0) (prog Expm1.ofExpm1f Expm1.F32.QuickInst.p0rn)
      (prog Expm1.ofExpm1f Expm1.F32.P0.GenTab.certified),
    rungAt .cr (prog (Expm1.ofExpm1fCR · "Mathri.TMD.expm1f_cell") Expm1.F32.QuickInst.cr)
      (prog (Expm1.ofExpm1fCR · "Mathri.TMD.expm1f_cell") Expm1.F32.CR.GenVec.cr)]
  ladderNoFma := [prog Expm1.ofExpm1f Expm1.F32.P14.NoFma.certified,
    rungAt (.p 3) (prog Expm1.ofExpm1f Expm1.F32.P0.GenTab.noFma)
      (prog Expm1.ofExpm1f Expm1.F32.P3.NoFma.certified),
    prog Expm1.ofExpm1f Expm1.F32.P0.GenTab.noFma,
    prog (Expm1.ofExpm1fCR · "Mathri.TMD.expm1f_cell") Expm1.F32.CR.NoFma.cr]
  work := [prog Expm1.ofExpm1f Expm1.F32.P0.GenTab.dir,
    prog Expm1.ofExpm1f Expm1.F32.QuickInst.p0,
    prog Expm1.ofExpm1f Expm1.F32.P0.Gen.certified]
  workNoFma := [prog Expm1.ofExpm1f Expm1.F32.P0.Gen.noFma]

/-- `p0` is a program in binary64 arithmetic (`Mathri.Exp10m1.F32.P0.GenTab`), which also serves the
scalar `p4`, with FMA and without. Outside round-to-nearest it, `p4` and `p14` run a work version:
with FMA `mathri_exp10m1f_p0_tab_dir` of the same module (`cr` with the family's `+∞`), without
`Mathri.Exp10m1.F32.P0.GenDir` (`cr` with that `+∞`). The older `p0` (`Mathri.Exp10m1.F32.P0.Gen`)
is their slow path. In the scalar
versions with FMA a block takes the trivial results in front of the slow path: `Mathri.Exp10m1.F32.QuickInst`,
whose `p0`, in every mode, is what `p0`, `p4` and `p14` run outside round-to-nearest. -/
def exp10m1f : Fam where
  F := Exp10m1.exp10m1f
  ladder := [rungAt (.p 14) (prog Exp10m1.ofExp10m1f Exp10m1.F32.QuickInst.p14)
      (prog Exp10m1.ofExp10m1f Exp10m1.F32.P14.Gen.p14),
    rungAt (.p 4) (prog Exp10m1.ofExp10m1f Exp10m1.F32.QuickInst.p0rn)
      (prog Exp10m1.ofExp10m1f Exp10m1.F32.P4.Gen.p4),
    rungAt (.p 0) (prog Exp10m1.ofExp10m1f Exp10m1.F32.QuickInst.p0rn)
      (prog Exp10m1.ofExp10m1f Exp10m1.F32.P0.GenTab.certified),
    rungAt .cr (prog Exp10m1.ofExp10m1fCR Exp10m1.F32.QuickInst.cr)
      (prog Exp10m1.ofExp10m1fCR Exp10m1.F32.CR.GenVec.cr)]
  ladderNoFma := [prog Exp10m1.ofExp10m1f Exp10m1.F32.P14.NoFma.certified,
    rungAt (.p 4) (prog Exp10m1.ofExp10m1f Exp10m1.F32.P0.GenTab.noFma)
      (prog Exp10m1.ofExp10m1f Exp10m1.F32.P4.NoFma.certified),
    prog Exp10m1.ofExp10m1f Exp10m1.F32.P0.GenTab.noFma,
    prog Exp10m1.ofExp10m1fCR Exp10m1.F32.CR.NoFma.cr]
  work := [prog Exp10m1.ofExp10m1f Exp10m1.F32.P0.GenTab.dir,
    prog Exp10m1.ofExp10m1f Exp10m1.F32.QuickInst.p0]
  workNoFma := [prog Exp10m1.ofExp10m1f Exp10m1.F32.P0.GenDir.certified]

def log10f : Fam where
  F := Log10.log10f
  ladder := [
    progV Log10.ofLog10f Log10.F32.P20.Gen.p20 Log10.F32.P20.Gen.p20V,
    progV Log10.ofLog10f Log10.F32.P17.Gen.p17 Log10.F32.P17.Gen.p17V,
    rungAt (.p 7) (progV Log10.ofLog10f Log10.F32.P5.Gen.p5 Log10.F32.P5.Gen.p5V) (prog Log10.ofLog10f Log10.F32.P7.Gen.p7),
    progV Log10.ofLog10f Log10.F32.P5.Gen.p5 Log10.F32.P5.Gen.p5V,
    rungAt (.p 0) (progV Log10.ofLog10fCR Log10.F32.CR.LK.Gen.cr Log10.F32.CR.LK.Gen.crV)
      (prog Log10.ofLog10f Log10.F32.P0.Gen.certified),
    progV Log10.ofLog10fCR Log10.F32.CR.LK.Gen.cr Log10.F32.CR.LK.Gen.crV]
  ladderNoFma := [prog Log10.ofLog10f Log10.F32.P20.Gen.p20NoFma,
    prog Log10.ofLog10f Log10.F32.P17.Gen.p17NoFma,
    rungAt (.p 7) (prog Log10.ofLog10f Log10.F32.P5.Gen.p5NoFma)
      (prog Log10.ofLog10f Log10.F32.P7.Gen.p7NoFma),
    prog Log10.ofLog10f Log10.F32.P5.Gen.p5NoFma,
    progV Log10.ofLog10fCR Log10.F32.CR.LK.GenNoFma.cr Log10.F32.CR.LK.GenNoFma.crV]
  -- on the M4 `cr` is the faster `p0` in SPMD code too, as in `logf`
  ladderM4 := [
    progV Log10.ofLog10f Log10.F32.P20.Gen.p20 Log10.F32.P20.Gen.p20V,
    progV Log10.ofLog10f Log10.F32.P17.Gen.p17 Log10.F32.P17.Gen.p17V,
    rungAt (.p 7) (progV Log10.ofLog10f Log10.F32.P5.Gen.p5 Log10.F32.P5.Gen.p5V) (prog Log10.ofLog10f Log10.F32.P7.Gen.p7),
    progV Log10.ofLog10f Log10.F32.P5.Gen.p5 Log10.F32.P5.Gen.p5V,
    progV Log10.ofLog10fCR Log10.F32.CR.LK.Gen.cr Log10.F32.CR.LK.Gen.crV]

def log1pf : Fam where
  F := Log1p.log1pf
  -- the scalar p6 by Horner's scheme in f²; `cr` in SPMD code: both arms of the kernel (docs/log1pf.md)
  ladder := [
    prog Log1p.ofLog1pf Log1p.F32.P16.Gen.log1pf_p16,
    rungAt (.p 6) (prog Log1p.ofLog1pf Log1p.F32.P6.GenH2.p6)
      (prog Log1p.ofLog1pf Log1p.F32.P6.Gen.log1pf_p6),
    rungAt (.p 0) (progV Log1p.ofLog1pfCR Log1p.F32.CR.LK.Gen.cr Log1p.F32.CR.GenV.crL)
      (prog Log1p.ofLog1pf Log1p.F32.P0.Inst.log1pf_p0),
    rungAt .cr (progV Log1p.ofLog1pfCR Log1p.F32.CR.LK.Gen.cr Log1p.F32.CR.GenV.crL)
      (prog Log1p.ofLog1pfCR Log1p.F32.CR.GenV.cr)]
  -- without FMA the same (docs/log1pf.md)
  ladderNoFma := [prog Log1p.ofLog1pf Log1p.F32.P16.Gen.log1pf_p16NoFma,
    rungAt (.p 6) (prog Log1p.ofLog1pf Log1p.F32.P6.GenH2.p6NoFma)
      (prog Log1p.ofLog1pf Log1p.F32.P6.Gen.log1pf_p6NoFma),
    prog Log1p.ofLog1pf Log1p.F32.P0.Inst.log1pf_p0NoFma,
    rungAt .cr (prog Log1p.ofLog1pfCR Log1p.F32.CR.Gen.log1pf_cr)
      (prog Log1p.ofLog1pfCR Log1p.F32.CR.NoFma.cr)]
  -- on the M4 `cr` is the scalar p6 (docs/log1pf.md)
  ladderM4 := [
    prog Log1p.ofLog1pf Log1p.F32.P16.Gen.log1pf_p16,
    rungAt (.p 6) (progV Log1p.ofLog1pfCR Log1p.F32.CR.LK.Gen.cr Log1p.F32.CR.GenV.crL)
      (prog Log1p.ofLog1pf Log1p.F32.P6.Gen.log1pf_p6),
    rungAt (.p 0) (progV Log1p.ofLog1pfCR Log1p.F32.CR.LK.Gen.cr Log1p.F32.CR.GenV.crL)
      (prog Log1p.ofLog1pf Log1p.F32.P0.Inst.log1pf_p0),
    rungAt .cr (progV Log1p.ofLog1pfCR Log1p.F32.CR.LK.Gen.cr Log1p.F32.CR.GenV.crL)
      (prog Log1p.ofLog1pfCR Log1p.F32.CR.GenV.cr)]
  -- without FMA: the p6 program only in SPMD code, `p0` in scalar code (docs/log1pf.md)
  ladderNoFmaM4 := [prog Log1p.ofLog1pf Log1p.F32.P16.Gen.log1pf_p16NoFma,
    rungAt (.p 6) (prog Log1p.ofLog1pf Log1p.F32.P0.Inst.log1pf_p0NoFma)
      (prog Log1p.ofLog1pf Log1p.F32.P6.Gen.log1pf_p6NoFma),
    prog Log1p.ofLog1pf Log1p.F32.P0.Inst.log1pf_p0NoFma,
    prog Log1p.ofLog1pfCR Log1p.F32.CR.Gen.log1pf_cr]

def log2p1f : Fam where
  F := Log2p1.log2p1f
  -- the scalar p6 by Horner's scheme in f²; `p0` and `cr` in SPMD code: both arms of the kernel
  -- (docs/log2p1f.md)
  ladder := [
    prog Log2p1.ofLog2p1f Log2p1.F32.P16.Gen.p16,
    rungAt (.p 6) (prog Log2p1.ofLog2p1f Log2p1.F32.P6.GenH2.p6) (prog Log2p1.ofLog2p1f Log2p1.F32.P6.Gen.p6),
    rungAt .cr (progV Log2p1.ofLog2p1fCR Log2p1.F32.CR.LK.Gen.cr Log2p1.F32.CR.GenV.crL)
      (prog Log2p1.ofLog2p1fCR Log2p1.F32.CR.GenV.cr)]
  ladderNoFma := [prog Log2p1.ofLog2p1f Log2p1.F32.P16.Gen.p16NoFma,
    rungAt (.p 6) (prog Log2p1.ofLog2p1f Log2p1.F32.P6.GenH2.p6NoFma)
      (prog Log2p1.ofLog2p1f Log2p1.F32.P6.Gen.p6NoFma),
    prog Log2p1.ofLog2p1fCR Log2p1.F32.CR.NoFma.cr]
  -- on the M4 `cr` is the scalar p6 (docs/log2p1f.md)
  ladderM4 := [
    prog Log2p1.ofLog2p1f Log2p1.F32.P16.Gen.p16,
    rungAt (.p 6) (progV Log2p1.ofLog2p1fCR Log2p1.F32.CR.LK.Gen.cr Log2p1.F32.CR.GenV.crL)
      (prog Log2p1.ofLog2p1f Log2p1.F32.P6.Gen.p6),
    rungAt .cr (progV Log2p1.ofLog2p1fCR Log2p1.F32.CR.LK.Gen.cr Log2p1.F32.CR.GenV.crL)
      (prog Log2p1.ofLog2p1fCR Log2p1.F32.CR.GenV.cr)]
  ladderNoFmaM4 := [prog Log2p1.ofLog2p1f Log2p1.F32.P16.Gen.p16NoFma,
    prog Log2p1.ofLog2p1f Log2p1.F32.P6.Gen.p6NoFma,
    prog Log2p1.ofLog2p1f Log2p1.F32.P0.Gen.noFma,
    prog Log2p1.ofLog2p1fCR Log2p1.F32.CR.Gen.cr]
  work := [prog Log2p1.ofLog2p1f Log2p1.F32.P0.Gen.certified]

/-- `p0` and `cr` use no FMA: the same programs serve both kinds of target. -/
def log10p1f : Fam where
  F := Log10p1.log10p1f
  -- `p0` and `cr` in SPMD code: both arms of the kernel (docs/log10p1f.md)
  ladder := [
    prog Log10p1.ofLog10p1f Log10p1.F32.P17.Gen.p17,
    rungAt (.p 7) (progV Log10p1.ofLog10p1fCR Log10p1.F32.CR.LK.Gen.cr Log10p1.F32.CR.GenV.crL)
      (prog Log10p1.ofLog10p1f Log10p1.F32.P7.Gen.p7),
    rungAt .cr (progV Log10p1.ofLog10p1fCR Log10p1.F32.CR.LK.Gen.cr Log10p1.F32.CR.GenV.crL)
      (prog Log10p1.ofLog10p1fCR Log10p1.F32.CR.GenV.cr)]
  ladderNoFma := [prog Log10p1.ofLog10p1f Log10p1.F32.P17.Gen.p17NoFma,
    rungAt (.p 7) (prog Log10p1.ofLog10p1f Log10p1.F32.P7.GenH2.p7NoFma)
      (prog Log10p1.ofLog10p1f Log10p1.F32.P7.Gen.p7NoFma),
    prog Log10p1.ofLog10p1fCR Log10p1.F32.CR.NoFma.cr]
  ladderNoFmaM4 := [prog Log10p1.ofLog10p1f Log10p1.F32.P17.Gen.p17NoFma,
    prog Log10p1.ofLog10p1f Log10p1.F32.P7.Gen.p7NoFma,
    prog Log10p1.ofLog10p1f Log10p1.F32.Inst.log10p1f_p0,
    prog Log10p1.ofLog10p1fCR Log10p1.F32.Inst.log10p1f_cr]
  work := [prog Log10p1.ofLog10p1f Log10p1.F32.Inst.log10p1f_p0]

def log2f : Fam where
  F := Log2.log2f
  ladder := [
    progV Log2.ofLog2f Log2.F32.P19.Gen.p19 Log2.F32.P19.Gen.p19V,
    progV Log2.ofLog2f Log2.F32.P16.Gen.p16 Log2.F32.P16.Gen.p16V,
    rungAt (.p 6) (progV Log2.ofLog2f Log2.F32.P5.Gen.p5 Log2.F32.P5.Gen.p5V) (prog Log2.ofLog2f Log2.F32.P6.Gen.p6),
    progV Log2.ofLog2f Log2.F32.P5.Gen.p5 Log2.F32.P5.Gen.p5V,
    prog Log2.ofLog2f Log2.F32.P1.Gen.p1,
    prog Log2.ofLog2fCR Log2.F32.CR.LK.Gen.cr]
  ladderNoFma := [prog Log2.ofLog2f Log2.F32.P19.Gen.p19NoFma,
    prog Log2.ofLog2f Log2.F32.P16.Gen.p16NoFma,
    rungAt (.p 6) (prog Log2.ofLog2f Log2.F32.P5.Gen.p5NoFma)
      (prog Log2.ofLog2f Log2.F32.P6.Gen.p6NoFma),
    prog Log2.ofLog2f Log2.F32.P5.Gen.p5NoFma,
    rungAt (.p 1) (progV Log2.ofLog2fCR Log2.F32.CR.LK.GenNoFma.cr Log2.F32.CR.LK.GenNoFma.crV)
      (prog Log2.ofLog2f Log2.F32.P1.Gen.p1NoFmaSpmd),
    progV Log2.ofLog2fCR Log2.F32.CR.LK.GenNoFma.cr Log2.F32.CR.LK.GenNoFma.crV]
  ladderM4 := [
    progV Log2.ofLog2f Log2.F32.P19.Gen.p19 Log2.F32.P19.Gen.p19V,
    progV Log2.ofLog2f Log2.F32.P16.Gen.p16 Log2.F32.P16.Gen.p16V,
    rungAt (.p 6) (progV Log2.ofLog2f Log2.F32.P5.Gen.p5 Log2.F32.P5.Gen.p5V) (prog Log2.ofLog2f Log2.F32.P6.Gen.p6),
    progV Log2.ofLog2f Log2.F32.P5.Gen.p5 Log2.F32.P5.Gen.p5V,
    rungAt (.p 1) (prog Log2.ofLog2fCR Log2.F32.CR.LK.Gen.cr)
      (prog Log2.ofLog2f Log2.F32.P1.Gen.p1),
    prog Log2.ofLog2fCR Log2.F32.CR.LK.Gen.cr]

def logf : Fam where
  F := Log.logf
  ladder := [
    progV Log.ofLogf Log.F32.P19.Gen.p19 Log.F32.P19.Gen.p19V,
    progV Log.ofLogf Log.F32.P16.Gen.p16 Log.F32.P16.Gen.p16V,
    rungAt (.p 6) (progV Log.ofLogf Log.F32.P5.Gen.p5 Log.F32.P5.Gen.p5V) (prog Log.ofLogf Log.F32.P6.Gen.p6),
    progV Log.ofLogf Log.F32.P5.Gen.p5 Log.F32.P5.Gen.p5V,
    prog Log.ofLogf Log.F32.P1.Gen.p1,
    rungAt (.p 0) (progV Log.ofLogfCR Log.F32.CR.LK.Gen.cr Log.F32.CR.LK.Gen.crV)
      (prog Log.ofLogf Log.F32.P0.Gen.certified),
    progV Log.ofLogfCR Log.F32.CR.LK.Gen.cr Log.F32.CR.LK.Gen.crV]
  ladderNoFma := [prog Log.ofLogf Log.F32.P19.Gen.p19NoFma,
    prog Log.ofLogf Log.F32.P16.Gen.p16NoFma,
    rungAt (.p 6) (prog Log.ofLogf Log.F32.P5.Gen.p5NoFma)
      (prog Log.ofLogf Log.F32.P6.Gen.p6NoFma),
    prog Log.ofLogf Log.F32.P5.Gen.p5NoFma,
    rungAt (.p 1) (progV Log.ofLogfCR Log.F32.CR.LK.GenNoFma.cr Log.F32.CR.LK.GenNoFma.crV)
      (prog Log.ofLogf Log.F32.P1.Gen.p1NoFmaSpmd),
    progV Log.ofLogfCR Log.F32.CR.LK.GenNoFma.cr Log.F32.CR.LK.GenNoFma.crV]
  ladderM4 := [
    progV Log.ofLogf Log.F32.P19.Gen.p19 Log.F32.P19.Gen.p19V,
    progV Log.ofLogf Log.F32.P16.Gen.p16 Log.F32.P16.Gen.p16V,
    rungAt (.p 6) (progV Log.ofLogf Log.F32.P5.Gen.p5 Log.F32.P5.Gen.p5V) (prog Log.ofLogf Log.F32.P6.Gen.p6),
    progV Log.ofLogf Log.F32.P5.Gen.p5 Log.F32.P5.Gen.p5V,
    rungAt (.p 1) (progV Log.ofLogfCR Log.F32.CR.LK.Gen.cr Log.F32.CR.LK.Gen.crV)
      (prog Log.ofLogf Log.F32.P1.Gen.p1),
    progV Log.ofLogfCR Log.F32.CR.LK.Gen.cr Log.F32.CR.LK.Gen.crV]

/-- `mathri_atanf_cr` with FMA: one polynomial for each cell in scalar code, the program it replaces
in
SPMD code (whose lanes would read a row of coefficients each). -/
def atanfRow : Rung Atan.atanf := progV Atan.ofAtanfCR Atan.F32.CR.Row.Gen.cr
  Atan.F32.CR.CellPoly.Gen.cr

def atanf : Fam where
  F := Atan.atanf
  ladder := [
    rungAt (.p 13) (prog Atan.ofAtanf Atan.F32.P6.AtanGen.certified)
      (prog Atan.ofAtanf Atan.F32.P13.Inst.atanf_p13),
    rungAt (.p 6) (prog Atan.ofAtanf Atan.F32.P6.AtanGen.certified)
      (prog Atan.ofAtanf Atan.F32.P4.Inst.atanf_p4),
    rungAt (.p 4) (prog Atan.ofAtanf Atan.F32.P0.GeoInst.atanf_p0)
      (prog Atan.ofAtanf Atan.F32.P4.Inst.atanf_p4),
    rungAt (.p 1) (prog Atan.ofAtanf Atan.F32.P0.GeoInst.atanf_p0)
      (prog Atan.ofAtanf Atan.F32.P1.Inst.atanf_p1),
    rungAt (.p 0) (prog Atan.ofAtanf Atan.F32.P0.GeoInst.atanf_p0)
      atanfRow,
    atanfRow]
  ladderNoFma := [
    rungAt (.p 13) (prog Atan.ofAtanfCR Atan.F32.CR.CellPoly.Gen.cr)
      (prog Atan.ofAtanf Atan.F32.P13.NoFma.atanf_p13),
    rungAt (.p 0) (prog Atan.ofAtanfCR Atan.F32.CR.CellPoly.Gen.cr)
      (prog Atan.ofAtanf Atan.F32.P0.NoFma.atanf_p0),
    prog Atan.ofAtanfCR Atan.F32.CR.CellPoly.Gen.cr]
  ladderNoFmaM4 := [
    prog Atan.ofAtanf Atan.F32.P13.NoFma.atanf_p13,
    rungAt (.p 0) (prog Atan.ofAtanfCR Atan.F32.CR.CellPoly.Gen.cr)
      (prog Atan.ofAtanf Atan.F32.P0.NoFma.atanf_p0),
    prog Atan.ofAtanfCR Atan.F32.CR.CellPoly.Gen.cr]
  work := [prog Atan.ofAtanf Atan.F32.P0.Work.atanf_p0w,
    prog Atan.ofAtanf Atan.F32.P0.Inst.atanf_p0,
    prog Atan.ofAtanf Atan.F32.P0.DirInst.atanf_p0,
    prog Atan.ofAtanf Atan.F32.P0.RowDirInst.atanf_p0]
  workNoFma := [prog Atan.ofAtanf Atan.F32.P0.Work.atanf_p0w,
    prog Atan.ofAtanf Atan.F32.P0.DirInst.atanf_p0]

/-- `mathri_atanpif_cr` with FMA: one polynomial for each cell in scalar code, the program it
replaces in
SPMD code (whose lanes would read a row of coefficients each). -/
def atanpifRow : Rung Atanpi.atanpif := progV Atanpi.ofAtanpifCR Atanpi.F32.CR.Row.Gen.cr
  Atanpi.F32.CR.Gen.cr

/-- `p13`, `p5` and `p3` are one division and a polynomial, with a branch for the ends in scalar code and
selects in SPMD code. In scalar code `cr` is as fast as `p3`, and `p0` is the binary64 `atanpi_p27` in
SPMD code only. All of them and the FMA-free `p13` run outside round-to-nearest `cr`
(`Mathri.Atanpi.altAtanpif`). -/
def atanpif : Fam where
  F := Atanpi.atanpif
  ladder := [
    rungAt (.p 13) (prog Atanpi.ofAtanpif Atanpi.F32.P13.Inst.atanpif_p13)
      (prog Atanpi.ofAtanpif Atanpi.F32.P13.Inst.atanpif_p13V),
    rungAt (.p 5) (prog Atanpi.ofAtanpif Atanpi.F32.P5.Inst.atanpif_p5)
      (prog Atanpi.ofAtanpif Atanpi.F32.P5.Inst.atanpif_p5V),
    rungAt (.p 3) atanpifRow (prog Atanpi.ofAtanpif Atanpi.F32.P3.Inst.atanpif_p3),
    rungAt (.p 0) atanpifRow (prog Atanpi.ofAtanpif Atanpi.F32.P0.CastInst.atanpif_p0),
    atanpifRow]
  ladderNoFma := [
    rungAt (.p 13) (prog Atanpi.ofAtanpifCR Atanpi.F32.CR.Gen.cr)
      (prog Atanpi.ofAtanpif Atanpi.F32.P13.NoFma.atanpif_p13),
    prog Atanpi.ofAtanpifCR Atanpi.F32.CR.Gen.cr]
  ladderNoFmaM4 := [prog Atanpi.ofAtanpif Atanpi.F32.P13.NoFma.atanpif_p13,
    prog Atanpi.ofAtanpifCR Atanpi.F32.CR.Gen.cr]

/-- `mathri_asinpif_cr` with FMA: one polynomial for each cell in scalar code, the program it
replaces in
SPMD code (whose lanes would read a row of coefficients each). -/
def asinpifRow : Rung Atanpi.asinpif := progV Atanpi.ofAsinpifCR Atanpi.F32.CR.ArcRow.AsinGen.cr
  Atanpi.F32.CR.AsinGen.cr

/-- `p3` has a branch for a tiny `x` in scalar code and selects in SPMD code; `p0` is the binary64 `asinpi_p26` in SPMD code and `cr` in scalar code.
The FMA-free `p0` is the FMA-free binary64 `asinpi_p27`, with a branch for a tiny `x` in scalar code. All of
them but `cr` run outside round-to-nearest `cr` (`Mathri.Atanpi.altAsinpif`). -/
def asinpif : Fam where
  F := Atanpi.asinpif
  ladder := [rungAt (.p 3) (prog Atanpi.ofAsinpif Atanpi.F32.ArcInst.asinpif_p3)
      (prog Atanpi.ofAsinpif Atanpi.F32.ArcInst.asinpif_p3V),
    rungAt (.p 0) asinpifRow (prog Atanpi.ofAsinpif Atanpi.F32.P0.CastInst.asinpif_p0),
    asinpifRow]
  ladderNoFma := [prog Atanpi.ofAsinpif Atanpi.F32.P3.NoFma.asinpif_p3,
    rungAt (.p 0) (prog Atanpi.ofAsinpif Atanpi.F32.P0.NoFma.asinpif_p0)
      (prog Atanpi.ofAsinpif Atanpi.F32.P0.NoFma.asinpif_p0V),
    prog Atanpi.ofAsinpifCR Atanpi.F32.CR.AsinGen.cr]

/-- `mathri_acospif_cr` with FMA: one polynomial for each cell in scalar code, the program it
replaces in
SPMD code (whose lanes would read a row of coefficients each). -/
def acospifRow : Rung Atanpi.acospif := progV Atanpi.ofAcospifCR Atanpi.F32.CR.ArcRow.AcosGen.cr
  Atanpi.F32.CR.AcosGen.cr

/-- `p3` has a branch for a tiny `x` in scalar code and selects in SPMD code; `p0` is the binary64 `acospi_p26` in SPMD code and `cr` in scalar code.
The FMA-free `p0` is the FMA-free binary64 `acospi_p27`, with a branch for a tiny `x` in scalar code. All of
them but `cr` run outside round-to-nearest `cr` (`Mathri.Atanpi.altAcospif`). -/
def acospif : Fam where
  F := Atanpi.acospif
  ladder := [rungAt (.p 3) (prog Atanpi.ofAcospif Atanpi.F32.ArcInst.acospif_p3)
      (prog Atanpi.ofAcospif Atanpi.F32.ArcInst.acospif_p3V),
    rungAt (.p 0) acospifRow (prog Atanpi.ofAcospif Atanpi.F32.P0.CastInst.acospif_p0),
    acospifRow]
  ladderNoFma := [prog Atanpi.ofAcospif Atanpi.F32.P3.NoFma.acospif_p3,
    rungAt (.p 0) (prog Atanpi.ofAcospif Atanpi.F32.P0.NoFma.acospif_p0)
      (prog Atanpi.ofAcospif Atanpi.F32.P0.NoFma.acospif_p0V),
    prog Atanpi.ofAcospifCR Atanpi.F32.CR.AcosGen.cr]

/-- `mathri_atan2pif_cr` with FMA: a table of centres and one division. SPMD code has the two-rounding
test alone (`crV`), scalar code an integer gate before it (`cr`). -/
def atan2pifRow : Rung Atanpi.atan2pif := progV Atanpi.ofAtan2pifCR Atanpi.F32.CR.Atan2Row.Gen.cr
  Atanpi.F32.CR.Atan2Row.Gen.crV

/-- `mathri_atan2pif_p0` without FMA: the rows of `cr` in scalar code, the program they replace in SPMD
code. -/
def atan2pifP0NoFma : Rung Atanpi.atan2pif := progV Atanpi.ofAtan2pif
  Atanpi.F32.P0.NoFma.Atan2Row.atan2pif_p0 Atanpi.F32.P0.Atan2Gen.p0

/-- With FMA, `p0` and the scalar `p12` run on the rows of `cr` (docs/atan2pif.md): `p0` in place of
the scalar `p3` and `p6`, which are programs of the SPMD versions alone. `p6`, `p3` and the FMA-free
`p13`, `p2` are the shell of the FMA-free `p0` around a binary32 general case
(`Mathri.Atanpi.Pn.atan2pfScaled`). In the directed modes every `pN` tries the program of `cr` for them
and, with NaN from that, runs itself in round-to-nearest (`tryModes`); `cr` then takes the ends of
`mathri_atan2pif_in` (`dirs32Of2`). -/
def atan2pif : Fam where
  F := Atanpi.atan2pif
  ladder := [
    rungAt (.p 12) (prog Atanpi.ofAtan2pif Atanpi.F32.P12.Atan2Row.atan2pif_p12)
      (prog Atanpi.ofAtan2pif Atanpi.F32.P6.Atan2Gen.atan2pif_p6),
    rungAt (.p 6) (prog Atanpi.ofAtan2pif Atanpi.F32.P0.Atan2Row.atan2pif_p0)
      (prog Atanpi.ofAtan2pif Atanpi.F32.P6.Atan2Gen.atan2pif_p6),
    rungAt (.p 3) (prog Atanpi.ofAtan2pif Atanpi.F32.P0.Atan2Row.atan2pif_p0)
      (prog Atanpi.ofAtan2pif Atanpi.F32.P3.Atan2Gen.atan2pif_p3),
    prog Atanpi.ofAtan2pif Atanpi.F32.P0.Atan2Row.atan2pif_p0,
    atan2pifRow]
  ladderNoFma := [
    rungAt (.p 13) (prog Atanpi.ofAtan2pif Atanpi.F32.P12.NoFma.Atan2Row.atan2pif_p12)
      (prog Atanpi.ofAtan2pif Atanpi.F32.P13.Atan2NoFma.atan2pif_p13),
    rungAt (.p 12) (prog Atanpi.ofAtan2pif Atanpi.F32.P12.NoFma.Atan2Row.atan2pif_p12)
      (prog Atanpi.ofAtan2pif Atanpi.F32.P2.Atan2NoFma.atan2pif_p2),
    rungAt (.p 2) atan2pifP0NoFma
      (prog Atanpi.ofAtan2pif Atanpi.F32.P2.Atan2NoFma.atan2pif_p2),
    atan2pifP0NoFma,
    progV Atanpi.ofAtan2pifCR Atanpi.F32.CR.Atan2Row.Gen.crNoFma Atanpi.F32.CR.Atan2Gen.cr]

/-- `p27` is one division and one polynomial; `p0` is a table, with selects for everything in SPMD code. The
`p4`, `p13` and `p28` before them are work versions. -/
def atanpi : Fam where
  F := Atanpi.atanpi
  ladder := [prog Atanpi.ofAtanpi Atanpi.F64.P27.Gen.p27,
    progV Atanpi.ofAtanpi Atanpi.F64.P0.ZGen.p0 Atanpi.F64.P0.ZGen.p0V,
    progV Atanpi.ofAtanpiCR Atanpi.F64.CR.QuickInst.atanpi_cr Atanpi.F64.CR.ZGen.cr]
  work := [prog Atanpi.ofAtanpi Atanpi.F64.P28.Gen.p28,
    prog Atanpi.ofAtanpi Atanpi.F64.P13.Gen.p13,
    prog Atanpi.ofAtanpi Atanpi.F64.P4.Gen.p4]
  ladderNoFma := [prog Atanpi.ofAtanpi Atanpi.F64.P0.NoFma.atanpi_p0,
    progV Atanpi.ofAtanpiCR Atanpi.F64.CR.Gen.crNoFma Atanpi.F64.CR.Gen.crNoFma_spmd]

/-- `p26`, `p2` and `p0` share one shape, with `1/π` in the coefficients; the `p27` and `p3` before them
are work versions. -/
def asinpi : Fam where
  F := Atanpi.asinpi
  ladder := [prog Atanpi.ofAsinpi Atanpi.F64.P26.AsinGen.p26,
    prog Atanpi.ofAsinpi Atanpi.F64.P2.AsinGen.p2,
    prog Atanpi.ofAsinpi Atanpi.F64.P0.AsinArcGen.p0,
    prog Atanpi.ofAsinpiCR Atanpi.F64.CR.AsinQuick.asinpi_cr]
  work := [prog Atanpi.ofAsinpi Atanpi.F64.P27.AsinGen.p27,
    prog Atanpi.ofAsinpi Atanpi.F64.P3.AsinGen.p3]
  ladderNoFma := [prog Atanpi.ofAsinpi Atanpi.F64.P27.AsinGen.p27NoFma,
    prog Atanpi.ofAsinpi Atanpi.F64.P3.AsinGen.p3NoFma,
    prog Atanpi.ofAsinpi Atanpi.F64.P0.NoFma.asinpi_p0,
    prog Atanpi.ofAsinpiCR Atanpi.F64.CR.AsinGen.crNoFma]

/-- `p26`, `p2` and `p0` share one shape, with `1/π` in the coefficients; the `p27` and `p3` before them
are work versions. -/
def acospi : Fam where
  F := Atanpi.acospi
  ladder := [prog Atanpi.ofAcospi Atanpi.F64.P26.AcosGen.p26,
    prog Atanpi.ofAcospi Atanpi.F64.P2.AcosGen.p2,
    prog Atanpi.ofAcospi Atanpi.F64.P0.AcosArcGen.p0,
    prog Atanpi.ofAcospiCR Atanpi.F64.CR.AcosQuick.acospi_cr]
  work := [prog Atanpi.ofAcospi Atanpi.F64.P27.AcosGen.p27,
    prog Atanpi.ofAcospi Atanpi.F64.P3.AcosGen.p3]
  ladderNoFma := [prog Atanpi.ofAcospi Atanpi.F64.P27.AcosGen.p27NoFma,
    prog Atanpi.ofAcospi Atanpi.F64.P3.AcosGen.p3NoFma,
    prog Atanpi.ofAcospi Atanpi.F64.P0.NoFma.acospi_p0,
    prog Atanpi.ofAcospiCR Atanpi.F64.CR.AcosGen.crNoFma]

/-- `p6`, `p4` and `p0` run on the rows of `atan2pif_cr`, `cr` in two stages
(docs/atan2pi.md). `cr` in the directed modes from `mathri_atan2pi_in` (`dirs64Of2`). -/
def atan2pi : Fam where
  F := Atanpi.atan2pi
  ladder := [
    prog Atanpi.ofAtan2pi Atanpi.F64.P6.Atan2Row.atan2pi_p6,
    prog Atanpi.ofAtan2pi Atanpi.F64.P4.Atan2Row.atan2pi_p4,
    prog Atanpi.ofAtan2pi Atanpi.F64.P0.Atan2Row.p0,
    progV Atanpi.ofAtan2piCR Atanpi.F64.CR.Atan2ZGen.cr Atanpi.F64.CR.Atan2ZGen.crV]
  ladderNoFma := [prog Atanpi.ofAtan2pi Atanpi.F64.P6.NoFma.Atan2Row.atan2pi_p6,
    prog Atanpi.ofAtan2pi Atanpi.F64.P4.NoFma.Atan2Row.atan2pi_p4,
    prog Atanpi.ofAtan2pi Atanpi.F64.P0.Atan2Row.p0NoFma,
    prog Atanpi.ofAtan2piCR Atanpi.F64.CR.Atan2ZGen.crNoFma]
  work := [prog Atanpi.ofAtan2pi Atanpi.F64.P13.Atan2Gen.p13]

/-- `mathri_asinf_cr` with FMA: one polynomial for each cell in scalar code, the program it replaces
in
SPMD code (whose lanes would read a row of coefficients each). -/
def asinfRow : Rung Atan.asinf := progV Atan.ofAsinfCR Atan.F32.CR.ArcRow.AsinGen.cr
  Atan.F32.CR.CellPoly.SqAsinGen.cr

def asinf : Fam where
  F := Atan.asinf
  ladder := [
    rungAt (.p 6) (prog Atan.ofAsinf Atan.F32.P3.AsinGen.certified)
      (prog Atan.ofAsinf Atan.F32.P6.Inst.asinf_p6),
    rungAt (.p 3) (prog Atan.ofAsinf Atan.F32.P3.AsinGen.certified)
      (prog Atan.ofAsinf Atan.F32.P1.Inst.asinf_p1),
    rungAt (.p 1) (prog Atan.ofAsinf Atan.F32.P0.GeoInst.asinf_p0)
      (prog Atan.ofAsinf Atan.F32.P1.Inst.asinf_p1),
    rungAt (.p 0) (prog Atan.ofAsinf Atan.F32.P0.GeoInst.asinf_p0)
      (prog Atan.ofAsinf Atan.F32.Inst.asinf_p0),
    asinfRow]
  ladderNoFma := [prog Atan.ofAsinf Atan.F32.P6.NoFma.Inst.asinf_p6,
    prog Atan.ofAsinf Atan.F32.P1.NoFma.Inst.asinf_p1,
    prog Atan.ofAsinf Atan.F32.P0.NoFma.asinf_p0,
    prog Atan.ofAsinfCR Atan.F32.CR.CellPoly.SqAsinGen.NoFma.cr]
  work := [prog Atan.ofAsinf Atan.F32.Inst.asinf_p0w]
  workNoFma := [prog Atan.ofAsinf Atan.F32.Inst.asinf_p0w]

/-- `mathri_acosf_cr` with FMA: one polynomial for each cell in scalar code, the program it replaces
in
SPMD code (whose lanes would read a row of coefficients each). -/
def acosfRow : Rung Atan.acosf := progV Atan.ofAcosfCR Atan.F32.CR.ArcRow.AcosGen.cr
  Atan.F32.CR.CellPoly.SqAcosGen.cr

def acosf : Fam where
  F := Atan.acosf
  ladder := [
    rungAt (.p 6) (prog Atan.ofAcosf Atan.F32.P6.AcosGen.certified)
      (prog Atan.ofAcosf Atan.F32.P1.Inst.acosf_p1),
    rungAt (.p 1) (prog Atan.ofAcosf Atan.F32.P0.GeoInst.acosf_p0)
      (prog Atan.ofAcosf Atan.F32.P1.Inst.acosf_p1),
    rungAt (.p 0) (prog Atan.ofAcosf Atan.F32.P0.GeoInst.acosf_p0)
      (prog Atan.ofAcosf Atan.F32.Inst.acosf_p0),
    acosfRow]
  ladderNoFma := [prog Atan.ofAcosf Atan.F32.P6.NoFma.Inst.acosf_p6,
    prog Atan.ofAcosf Atan.F32.P1.NoFma.Inst.acosf_p1,
    prog Atan.ofAcosf Atan.F32.P0.NoFma.acosf_p0,
    prog Atan.ofAcosfCR Atan.F32.CR.CellPoly.SqAcosGen.NoFma.cr]
  work := [prog Atan.ofAcosf Atan.F32.Inst.acosf_p0w]
  workNoFma := [prog Atan.ofAcosf Atan.F32.Inst.acosf_p0w]

def powf : Fam where
  F := Pow.powf
  ladder := [
    rungAt (.p 14) (prog Pow.ofPowf Pow.F32.ShortInst.powf_p14_f64)
      (prog Pow.ofPowf Pow.F32.P14.Inst.powf_p14),
    rungAt (.p 9) (prog Pow.ofPowf Pow.F32.ShortInst.powf_p7)
      (prog Pow.ofPowf Pow.F32.P9.Inst.powf_p9),
    prog Pow.ofPowf Pow.F32.ShortInst.powf_p7,
    prog Pow.ofPowf Pow.F32.ShortInst.powf_p0_f64,
    prog Pow.ofPowfCR Pow.F32.ClampCRInst.powf_cr]
  ladderNoFma := [
    rungAt (.p 14) (prog Pow.ofPowf Pow.F32.ClampInst.NoFma.powf_p14_f64)
      (prog Pow.ofPowf Pow.F32.P14.NoFma.powf_p14),
    rungAt (.p 9) (prog Pow.ofPowf Pow.F32.ClampInst.NoFma.powf_p7)
      (prog Pow.ofPowf Pow.F32.P9.NoFma.powf_p9),
    prog Pow.ofPowf Pow.F32.ClampInst.NoFma.powf_p7,
    prog Pow.ofPowf Pow.F32.ClampInst.NoFma.powf_p0_f64,
    prog Pow.ofPowfCR Pow.F32.ClampCRInst.NoFma.powf_cr]
  -- on the M4 `p7` is the faster on lanes too, and far the faster on inputs that overflow
  ladderNoFmaM4 := [
    rungAt (.p 14) (prog Pow.ofPowf Pow.F32.ClampInst.NoFma.powf_p14_f64)
      (prog Pow.ofPowf Pow.F32.P14.NoFma.powf_p14),
    prog Pow.ofPowf Pow.F32.ClampInst.NoFma.powf_p7,
    prog Pow.ofPowf Pow.F32.ClampInst.NoFma.powf_p0_f64,
    prog Pow.ofPowfCR Pow.F32.ClampCRInst.NoFma.powf_cr]
  work := [prog Pow.ofPowfCR Pow.F32.CR.Fma.Inst.powf_cr_d]

def pownf : Fam where
  F := Pow.pownf
  ladder := [
    rungAt (.p 14) (prog Pow.ofPownf Pow.F32.ClampInst.pownf_p14_f64)
      (prog Pow.ofPownf Pow.F32.P14.Inst.pownf_p14),
    rungAt (.p 9) (prog Pow.ofPownf Pow.F32.ClampInst.pownf_p7)
      (prog Pow.ofPownf Pow.F32.P9.Inst.pownf_p9),
    prog Pow.ofPownf Pow.F32.ClampInst.pownf_p7,
    prog Pow.ofPownf Pow.F32.ClampInst.pownf_p0_f64,
    prog Pow.ofPownfCR Pow.F32.ClampCRInst.pownf_cr]
  ladderNoFma := [
    rungAt (.p 14) (prog Pow.ofPownf Pow.F32.ClampInst.NoFma.pownf_p14_f64)
      (prog Pow.ofPownf Pow.F32.P14.NoFma.pownf_p14),
    prog Pow.ofPownf Pow.F32.ClampInst.NoFma.pownf_p7,
    prog Pow.ofPownf Pow.F32.ClampInst.NoFma.pownf_p0_f64,
    prog Pow.ofPownfCR Pow.F32.ClampCRInst.NoFma.pownf_cr]
  work := [prog Pow.ofPownfCR Pow.F32.CR.Fma.Inst.pownf_cr_d]

def powrf : Fam where
  F := Pow.powrf
  ladder := [
    rungAt (.p 14) (prog Pow.ofPowrf Pow.F32.ShortInst.powrf_p14_f64)
      (prog Pow.ofPowrf Pow.F32.P14.Inst.powrf_p14),
    rungAt (.p 9) (prog Pow.ofPowrf Pow.F32.ShortInst.powrf_p7)
      (prog Pow.ofPowrf Pow.F32.P9.Inst.powrf_p9),
    prog Pow.ofPowrf Pow.F32.ShortInst.powrf_p7,
    prog Pow.ofPowrf Pow.F32.ShortInst.powrf_p0_f64,
    prog Pow.ofPowrfCR Pow.F32.ClampCRInst.powrf_cr]
  ladderNoFma := [
    rungAt (.p 14) (prog Pow.ofPowrf Pow.F32.ClampInst.NoFma.powrf_p14_f64)
      (prog Pow.ofPowrf Pow.F32.P14.NoFma.powrf_p14),
    rungAt (.p 9) (prog Pow.ofPowrf Pow.F32.ClampInst.NoFma.powrf_p7)
      (prog Pow.ofPowrf Pow.F32.P9.NoFma.powrf_p9),
    prog Pow.ofPowrf Pow.F32.ClampInst.NoFma.powrf_p7,
    prog Pow.ofPowrf Pow.F32.ClampInst.NoFma.powrf_p0_f64,
    prog Pow.ofPowrfCR Pow.F32.ClampCRInst.NoFma.powrf_cr]
  -- on the M4 `p7` is the faster on lanes too, and far the faster on inputs that overflow
  ladderNoFmaM4 := [
    rungAt (.p 14) (prog Pow.ofPowrf Pow.F32.ClampInst.NoFma.powrf_p14_f64)
      (prog Pow.ofPowrf Pow.F32.P14.NoFma.powrf_p14),
    prog Pow.ofPowrf Pow.F32.ClampInst.NoFma.powrf_p7,
    prog Pow.ofPowrf Pow.F32.ClampInst.NoFma.powrf_p0_f64,
    prog Pow.ofPowrfCR Pow.F32.ClampCRInst.NoFma.powrf_cr]
  work := [prog Pow.ofPowrfCR Pow.F32.CR.Fma.Inst.powrf_cr_d]

def rootnf : Fam where
  F := Rootn.rootnf
  ladder := [
    rungAt (.p 14) (prog Rootn.ofRootnf Rootn.F32.FastInst.rootnf_p14_f64)
      (prog Rootn.ofRootnf Rootn.F32.P14.Inst.rootnf_p14),
    prog Rootn.ofRootnf Rootn.F32.FastInst.rootnf_p7,
    prog Rootn.ofRootnf Rootn.F32.FastInst.rootnf_p0_f64,
    prog Rootn.ofRootnfCR Rootn.F32.FastInst.rootnf_cr]
  ladderNoFma := [
    rungAt (.p 14) (prog Rootn.ofRootnf Rootn.F32.NoFma.rootnf_p14_f64)
      (prog Rootn.ofRootnf Rootn.F32.P14.NoFma.rootnf_p14),
    prog Rootn.ofRootnf Rootn.F32.NoFma.rootnf_p7,
    prog Rootn.ofRootnf Rootn.F32.NoFma.rootnf_p0_f64,
    prog Rootn.ofRootnfCR Rootn.F32.NoFma.rootnf_cr]

def rootn : Fam where
  F := Rootn.rootn
  ladder := [prog Rootn.ofRootn Rootn.F64.P25.Inst.rootn_p25,
    prog Rootn.ofRootn Rootn.F64.P12.LiteInst.rootn_p12,
    prog Rootn.ofRootn Rootn.F64.FsInst.rootn_p0,
    prog Rootn.ofRootnCR Rootn.F64.FsInst.rootn_cr]
  ladderNoFma := [prog Rootn.ofRootn Rootn.F64.NoFma.rootn_p25,
    prog Rootn.ofRootn Rootn.F64.NoFma.rootn_p12,
    prog Rootn.ofRootn Rootn.F64.NoFma.rootn_p0,
    prog Rootn.ofRootnCR Rootn.F64.NoFma.rootn_cr]

def compoundnf : Fam where
  F := Compoundn.compoundnf
  ladder := [
    rungAt (.p 14) (prog Compoundn.ofCompoundnf Compoundn.F32.FastInst.compoundnf_p14_f64)
      (prog Compoundn.ofCompoundnf Compoundn.F32.P14.Inst.compoundnf_p14),
    prog Compoundn.ofCompoundnf Compoundn.F32.FastInst.compoundnf_p7,
    prog Compoundn.ofCompoundnf Compoundn.F32.FastInst.compoundnf_p0,
    prog Compoundn.ofCompoundnfCR Compoundn.F32.FastInst.compoundnf_cr]
  ladderNoFma := [
    rungAt (.p 14) (prog Compoundn.ofCompoundnf Compoundn.F32.NoFma.compoundnf_p14_f64)
      (prog Compoundn.ofCompoundnf Compoundn.F32.P14.NoFma.compoundnf_p14),
    prog Compoundn.ofCompoundnf Compoundn.F32.NoFma.compoundnf_p7,
    prog Compoundn.ofCompoundnf Compoundn.F32.NoFma.compoundnf_p0,
    prog Compoundn.ofCompoundnfCR Compoundn.F32.NoFma.compoundnf_cr]

def compoundn : Fam where
  F := Compoundn.compoundn
  ladder := [prog Compoundn.ofCompoundn Compoundn.F64.P25.Inst.compoundn_p25,
    prog Compoundn.ofCompoundn Compoundn.F64.P12.LiteInst.compoundn_p12,
    prog Compoundn.ofCompoundn Compoundn.F64.FsInst.compoundn_p0,
    prog Compoundn.ofCompoundnCR Compoundn.F64.FsInst.compoundn_cr]
  ladderNoFma := [prog Compoundn.ofCompoundn Compoundn.F64.NoFma.compoundn_p25,
    prog Compoundn.ofCompoundn Compoundn.F64.NoFma.compoundn_p12,
    prog Compoundn.ofCompoundn Compoundn.F64.NoFma.compoundn_p0,
    prog Compoundn.ofCompoundnCR Compoundn.F64.NoFma.compoundn_cr]

/-- `p2` has the table reduction of `cr` and a shorter polynomial (`Mathri.Cbrt.F32.q2Fn`), in scalar
code and, without FMA, in the SPMD versions. `p16`, `p11`, `p6` and `p3` compute from a bit-trick seed
without a table (`Mathri.Cbrt.F32.mgFn`): they are for the SPMD versions, which gather the tables' entries
one by one, and for the scalar throughput on x86. All are proved in every mode. The FMA-free `cr` is also
the work version `cr_d5`. -/
def cbrtf : Fam where
  F := Cbrt.cbrtf
  ladder := [prog Cbrt.ofCbrtf Cbrt.F32.P16.Gen.p16,
    rungAt (.p 6) (prog Cbrt.ofCbrtf Cbrt.F32.P6.Gen.p6) (prog Cbrt.ofCbrtf Cbrt.F32.P3.Gen.p3),
    rungAt (.p 3) (prog Cbrt.ofCbrtf Cbrt.F32.P2.Gen.p2) (prog Cbrt.ofCbrtf Cbrt.F32.P3.Gen.p3),
    prog Cbrt.ofCbrtf Cbrt.F32.P2.Gen.p2,
    prog Cbrt.ofCbrtfCR Cbrt.F32.CR.Gen.cr]
  ladderNoFma := [
    rungAt (.p 16) (prog Cbrt.ofCbrtf Cbrt.F32.P16.Gen.p16NoFma)
      (prog Cbrt.ofCbrtf Cbrt.F32.P2.Gen.p2NoFma),
    rungAt (.p 11) (prog Cbrt.ofCbrtf Cbrt.F32.P11.Gen.p11NoFma)
      (prog Cbrt.ofCbrtf Cbrt.F32.P2.Gen.p2NoFma),
    prog Cbrt.ofCbrtf Cbrt.F32.P2.Gen.p2NoFma,
    prog Cbrt.ofCbrtfCR Cbrt.F32.CR.Gen.crNoFma]
  ladderM4 := [
    rungAt (.p 16) (prog Cbrt.ofCbrtf Cbrt.F32.P2.Gen.p2) (prog Cbrt.ofCbrtf Cbrt.F32.P16.Gen.p16),
    rungAt (.p 3) (prog Cbrt.ofCbrtf Cbrt.F32.P2.Gen.p2) (prog Cbrt.ofCbrtf Cbrt.F32.P3.Gen.p3),
    prog Cbrt.ofCbrtf Cbrt.F32.P2.Gen.p2,
    prog Cbrt.ofCbrtfCR Cbrt.F32.CR.Gen.cr]
  work := [prog Cbrt.ofCbrtfCR Cbrt.F32.CR.GenD5.cr]

/-- `p24`, `p15` and `p0` have the table reduction of `cr` and shorter polynomials
(`Mathri.Cbrt.F64.tabFn`). `p40`, `p31`, `p21`, `p12` and `p5` compute from a bit-trick seed without a
table (`Mathri.Cbrt.F64.mgDn`): with FMA they are for the SPMD versions, which gather the table's entries
one by one, and for the scalar throughput on x86; without, `p40` for the latter alone. `cr` with FMA tries
a kernel in binary64 before the integer program, which is the FMA-free `cr`, the work version `cr_int`,
and what the table tiers run outside round-to-nearest (`altModes64`). -/
def cbrt : Fam where
  F := Cbrt.cbrt
  ladder := [prog Cbrt.ofCbrt Cbrt.F64.P40.Gen.p40,
    prog Cbrt.ofCbrt Cbrt.F64.P31.Gen.p31,
    rungAt (.p 24) (prog Cbrt.ofCbrt Cbrt.F64.P24.Gen.p24) (prog Cbrt.ofCbrt Cbrt.F64.P21.Gen.p21),
    prog Cbrt.ofCbrt Cbrt.F64.P21.Gen.p21,
    rungAt (.p 15) (prog Cbrt.ofCbrt Cbrt.F64.P15.Gen.p15) (prog Cbrt.ofCbrt Cbrt.F64.P12.Gen.p12),
    rungAt (.p 12) (prog Cbrt.ofCbrt Cbrt.F64.P0.Gen.p0) (prog Cbrt.ofCbrt Cbrt.F64.P12.Gen.p12),
    rungAt (.p 5) (prog Cbrt.ofCbrt Cbrt.F64.P0.Gen.p0) (prog Cbrt.ofCbrt Cbrt.F64.P5.Gen.p5),
    prog Cbrt.ofCbrt Cbrt.F64.P0.Gen.p0,
    prog Cbrt.ofCbrtCR Cbrt.F64.CR.Gen.cr]
  ladderNoFma := [
    rungAt (.p 40) (prog Cbrt.ofCbrt Cbrt.F64.P40.Gen.p40NoFma)
      (prog Cbrt.ofCbrt Cbrt.F64.P24.Gen.p24NoFma),
    prog Cbrt.ofCbrt Cbrt.F64.P24.Gen.p24NoFma,
    prog Cbrt.ofCbrt Cbrt.F64.P15.Gen.p15NoFma,
    prog Cbrt.ofCbrt Cbrt.F64.P0.Gen.p0NoFma,
    prog Cbrt.ofCbrtCR Cbrt.F64.CR.Gen.crNoFma]
  ladderM4 := [
    rungAt (.p 40) (prog Cbrt.ofCbrt Cbrt.F64.P24.Gen.p24) (prog Cbrt.ofCbrt Cbrt.F64.P40.Gen.p40),
    rungAt (.p 24) (prog Cbrt.ofCbrt Cbrt.F64.P24.Gen.p24) (prog Cbrt.ofCbrt Cbrt.F64.P21.Gen.p21),
    rungAt (.p 15) (prog Cbrt.ofCbrt Cbrt.F64.P15.Gen.p15) (prog Cbrt.ofCbrt Cbrt.F64.P12.Gen.p12),
    rungAt (.p 5) (prog Cbrt.ofCbrt Cbrt.F64.P0.Gen.p0) (prog Cbrt.ofCbrt Cbrt.F64.P5.Gen.p5),
    prog Cbrt.ofCbrt Cbrt.F64.P0.Gen.p0,
    prog Cbrt.ofCbrtCR Cbrt.F64.CR.Gen.cr]
  work := [prog Cbrt.ofCbrtCR Cbrt.F64.CR.GenInt.cr]

/-- `cr` serves every name: it has no FMA, and rounds in every mode with no axiom. -/
def rsqrtf : Fam where
  F := Rsqrt.rsqrtf
  -- mathri_rsqrtf_p14 (Rsqrt.F32.P14.Gen.certified, proved) is not registered: slower on the M4
  ladder := [prog Rsqrt.ofRsqrtf Rsqrt.F32.P2.Gen.certified,
    prog Rsqrt.ofRsqrtfCR Rsqrt.F32.CR.Gen.cr]
  ladderNoFma := [prog Rsqrt.ofRsqrtf Rsqrt.F32.P2.Gen.certified,
    prog Rsqrt.ofRsqrtfCR Rsqrt.F32.CR.Gen.cr]

/-- `rsqrt` at `p2`: the root and the division side by side in scalar code, `1/√x` in the SPMD versions, which
gain nothing from that. -/
def rsqrtP2 : Rung Rsqrt.rsqrt :=
  rungAt (.p 2) (prog Rsqrt.ofRsqrt Rsqrt.F64.P2.Gen.p2) (prog Rsqrt.ofRsqrt Rsqrt.F64.P2.GenDiv.p2)

/-- The ladder of `rsqrt`, with FMA and without. `p43` (a bit-trick seed and one Newton step) is faster
than `p2` only in the SPMD versions (on x86); on the M4 it loses everywhere, and `ladderM4` has none. -/
def rsqrtLadder (cr : Rsqrt.CertifiedRsqrtCR) : List (Rung Rsqrt.rsqrt) := [
  rungAt (.p 43) (prog Rsqrt.ofRsqrt Rsqrt.F64.P2.Gen.p2)
    (prog Rsqrt.ofRsqrt Rsqrt.F64.P43.Gen.p43),
  rsqrtP2, prog Rsqrt.ofRsqrtCR cr]

/-- `cr` with FMA tries residuals of the root and the reciprocal before the integer program, the work version
`cr_int`, in every mode. Its SPMD versions on the M4 run `cr_wide`, whose kernel covers nearly every normal `x` and has
fewer operations in a longer chain; on x86 with eight lanes `cr` is faster. -/
def rsqrt : Fam where
  F := Rsqrt.rsqrt
  ladder := rsqrtLadder Rsqrt.F64.CR.Gen.cr
  ladderNoFma := rsqrtLadder Rsqrt.F64.CR.Gen.crNoFma
  ladderM4 := [rsqrtP2, rungAt .cr (prog Rsqrt.ofRsqrtCR Rsqrt.F64.CR.Gen.cr)
    (prog Rsqrt.ofRsqrtCR Rsqrt.F64.CR.GenWide.cr)]
  ladderNoFmaM4 := [rsqrtP2, prog Rsqrt.ofRsqrtCR Rsqrt.F64.CR.Gen.crNoFma]
  work := [prog Rsqrt.ofRsqrtCR Rsqrt.F64.CR.GenInt.cr]

/-- `cr` is a table of cells (`Estrin.Gen`, without FMA `Estrin.NoFma`) in round-to-nearest, before the program
for every input (`GenFma`: one `fma` per Horner step; `Gen`). That one with FMA is the work version `cr_all`.
`cr` is faster than the `p0` program (`Mathri.Erf.F32.P0.Gen`, no FMA) in every mode, so `mathri_erff_p0` runs `cr`, and the `p0` program
is a work version. `p2` and `p16` are rows of binary32 coefficients (`Mathri.Erf.erffW`), of
degree 3 and 1, in one table; outside round-to-nearest they run `cr` (`altModes32`). -/
def erff : Fam where
  F := Erf.erff
  ladder := [prog Erf.ofErff Erf.F32.P16.Row.Gen.p16, prog Erf.ofErff Erf.F32.P2.Row.Gen.p2,
    progV Erf.ofErffCR Erf.F32.CR.Estrin.Gen.cr Erf.F32.CR.Estrin.Gen.lanes]
  ladderNoFma := [prog Erf.ofErff Erf.F32.P16.Row.NoFma.p16,
    prog Erf.ofErff Erf.F32.P2.Row.NoFma.p2, prog Erf.ofErffCR Erf.F32.CR.Estrin.NoFma.cr]
  work := [prog Erf.ofErffCR Erf.F32.CR.GenAll.cr, prog Erf.ofErff Erf.F32.P0.Gen.certified]
  workNoFma := [prog Erf.ofErff Erf.F32.P0.Gen.certified]

/-- `cr` tries a table of 96 rows and a rounding test (`Row.Gen`, without FMA `Row.NoFma`) in
round-to-nearest, before the program for every input (`GenFma`: exact products by `fma`, one `fma` per
Horner step; `Gen`). That one with FMA is the work version `cr_all`. `p0` is that table without the test,
and `p4` 96 rows of degree 7 (`P4.Row`). Outside round-to-nearest `p0` and `p4` run their `alt`
(`altModes64`, `altModes64NoFma`), and `cr` rounds in every mode itself (`crModes64`, `crModes64NoFma`). -/
def erf : Fam where
  F := Erf.erf64
  ladder := [prog Erf.ofErf Erf.F64.P4.Row.Gen.p4, prog Erf.ofErf Erf.F64.P0.Row.Gen.p0,
    prog Erf.ofErfCR Erf.F64.CR.QuickInst.cr]
  ladderNoFma := [prog Erf.ofErf Erf.F64.P4.Row.NoFma.p4, prog Erf.ofErf Erf.F64.P0.Row.NoFma.p0,
    prog Erf.ofErfCR Erf.F64.CR.Row.NoFma.cr]
  work := [prog Erf.ofErfCR Erf.F64.CR.GenAll.cr]

/-- `cr` is a table of cells (`Estrin.Gen`, without FMA `Estrin.NoFma`) in round-to-nearest, before the
program for every input (`GenFma`: one `fma` per Horner step; `Gen`). That one with FMA is the work version
`cr_all`.
`p5` and `p16` are rows of binary32 coefficients (`Mathri.Erf.Row32`), of degree 3 and 2, below `x = 8.2`,
before cells of degree 6 and 3 (`Mathri.Erfc.pnFn`); outside round-to-nearest they run `cr` (`altModes32`,
`altModes32NoFma`). -/
def erfcf : Fam where
  F := Erfc.erfcf
  ladder := [progV Erfc.ofErfcf Erfc.F32.P16.Row.Gen.p16 Erfc.F32.P16.Row.Gen.lanes,
    progV Erfc.ofErfcf Erfc.F32.P5.Row.Gen.p5 Erfc.F32.P5.Row.Gen.lanes,
    progV Erfc.ofErfcfCR Erfc.F32.CR.Estrin.Gen.cr Erfc.F32.CR.Estrin.Gen.lanes]
  ladderNoFma := [prog Erfc.ofErfcf Erfc.F32.P16.Row.NoFma.p16,
    prog Erfc.ofErfcf Erfc.F32.P5.Row.NoFma.p5, prog Erfc.ofErfcfCR Erfc.F32.CR.Estrin.NoFma.cr]
  work := [prog Erfc.ofErfcfCR Erfc.F32.CR.GenAll.cr]

/-- `cr` tries a table of 96 rows and a rounding test (`Row.Gen`, without FMA `Row.NoFma`) in
round-to-nearest, before the program for every input (`GenFma`: exact products by `fma`, one `fma` per
Horner step; `Gen`). That one with FMA is the work version `cr_all`. `p0` is that table without the
test, and `p5` the table of `erfcf_cr`; both run the big path of `Erfc.F64.P0.Gen` past
their tables. Outside round-to-nearest `p0` and `p5` run their `alt` below `|x| = 26` (`altModes64`,
`altModes64NoFma`), and `cr` rounds in every mode itself (`crModes64`, `crModes64NoFma`). -/
def erfc : Fam where
  F := Erfc.erfc64
  ladder := [prog Erfc.ofErfc Erfc.F64.P5.Row.Gen.p5, prog Erfc.ofErfc Erfc.F64.P0.Row.Gen.p0,
    prog Erfc.ofErfcCR Erfc.F64.CR.DirInst.cr]
  ladderNoFma := [prog Erfc.ofErfc Erfc.F64.P5.Row.NoFma.p5, prog Erfc.ofErfc Erfc.F64.P0.Row.NoFma.p0,
    prog Erfc.ofErfcCR Erfc.F64.CR.Row.NoFma.cr]
  work := [prog Erfc.ofErfcCR Erfc.F64.CR.GenAll.cr]

/-- `cr` with FMA is a table of cells (`Estrin.Gen`) in round-to-nearest, before the program for
every input (`GenFma`: one `fma` per Horner step). That one is the work version `cr_all` and what
the SPMD versions run; it has a variant without FMA. `p0` has two variants too: a polynomial of 8
coefficients (`Mathri.Tgamma.F32.P0`), within `2^-27` of `Γ`'s kernel instead of `2^-46`, and no
exceptions' hash lookup. -/
def tgammaf : Fam where
  F := Tgamma.tgammaf
  ladder := [
    rungAt (.p 0) (progV Tgamma.ofTgammafCR Tgamma.F32.CR.Estrin.Gen.cr Tgamma.F32.CR.GenFma.cr)
      (prog Tgamma.ofTgammaf Tgamma.F32.P0.GenFma.certified),
    progV Tgamma.ofTgammafCR Tgamma.F32.CR.Estrin.Gen.cr Tgamma.F32.CR.GenFma.cr]
  ladderNoFma := [prog Tgamma.ofTgammaf Tgamma.F32.P0.Gen.certified,
    prog Tgamma.ofTgammafCR Tgamma.F32.CR.Gen.cr]
  work := [prog Tgamma.ofTgammafCR Tgamma.F32.CR.GenAll.cr]

/-- `p3`, `p0` and `cr`, each with a variant with FMA and one without: one table of cells
(`Mathri.Tgamma.F64.Quick`) on `-1.59 < x < 2.4`, in plain binary64 (`p3`), in double-double (`p0`)
and with a rounding test (`cr`), in front of a program for every input: `cr`'s own, and for `p3` and
`p0` one with no axiom (`P0.GenFree`). -/
def tgamma : Fam where
  F := Tgamma.tgamma64
  ladder := [prog Tgamma.ofTgamma Tgamma.F64.P3.Gen.p3, prog Tgamma.ofTgamma Tgamma.F64.P0.Gen.p0,
    prog Tgamma.ofTgammaCR Tgamma.F64.CR.Gen.cr]
  ladderNoFma := [prog Tgamma.ofTgamma Tgamma.F64.P3.Gen.p3NoFma,
    prog Tgamma.ofTgamma Tgamma.F64.P0.Gen.p0NoFma,
    prog Tgamma.ofTgammaCR Tgamma.F64.CR.Gen.crNoFma]

/-- `cr` with FMA is a table of cells (`Estrin.Gen`) in round-to-nearest, before the program for
every input (`Gen`), which has no FMA and is the work version `cr_all`; `p0` runs it as well. The
`p0` programs before are work versions: `GenFast`, and the first one (`Mathri.Lgamma.F32.P0.Gen`, under the
same axiom), which has fewer exceptions than `cr`. Scalar `cr` has a path for the ends (`Estrin.RimFn`), which the lanes
out of the cells run one by one. Without FMA `p0` and `cr` are the same cells in every rounding mode
(`Estrin.NoFma`), before the program of `Gen`. -/
def lgammaf : Fam where
  F := Lgamma.lgammaf
  ladder := [progV Lgamma.ofLgammafCR Lgamma.F32.CR.Estrin.GenDual.cr Lgamma.F32.CR.Estrin.GenDual.lanes]
  ladderNoFma := [prog Lgamma.ofLgammafCR Lgamma.F32.CR.Estrin.NoFma.cr]
  work := [prog Lgamma.ofLgammafCR Lgamma.F32.CR.GenAll.cr,
    prog Lgamma.ofLgammaf Lgamma.F32.P0.GenFast.fast,
    prog Lgamma.ofLgammaf Lgamma.F32.P0.Gen.certified]
  workNoFma := [prog Lgamma.ofLgammaf Lgamma.F32.P0.Gen.certified]

/-- `p0` and `cr`, each with a variant with FMA and one without: a table of cells
(`Mathri.Lgamma.F64.Quick`) on `-1.59 < x < 2.4`, with a rounding test (`cr`) or, away from the
zeros, without (`p0`), in front of the same cold program for every input. -/
def lgamma : Fam where
  F := Lgamma.lgamma64
  ladder := [prog Lgamma.ofLgamma Lgamma.F64.P0.Gen.p0, prog Lgamma.ofLgammaCR Lgamma.F64.CR.Gen.cr]
  ladderNoFma := [prog Lgamma.ofLgamma Lgamma.F64.P0.Gen.p0NoFma,
    prog Lgamma.ofLgammaCR Lgamma.F64.CR.Gen.crNoFma]

/-- `mathri_atan2f_p0` without FMA: the rows of `cr` in scalar code, the program they replace in SPMD
code. With a program of their own the SPMD versions cannot take an entry of `altModes32Of2NoFma`, so
outside round-to-nearest it runs itself in round-to-nearest. -/
def atan2fP0NoFma : Rung Atan2.atan2f := progV Atan2.ofAtan2f Atan2.F32.P0.NoFma.Row.atan2f_p0
  Atan2.F32.P0.NoFma.atan2f_p0

/-- With FMA, `p0` and the scalar `p12` run on the rows of `cr` (docs/atan2f.md): `p0` in place of
the scalar `p2` and `p5`, which are programs of the SPMD versions alone. -/
def atan2f : Fam where
  F := Atan2.atan2f
  ladder := [
    rungAt (.p 12) (prog Atan2.ofAtan2f Atan2.F32.P12.Row.atan2f_p12)
      (prog Atan2.ofAtan2f Atan2.F32.P5.Gen.certified),
    rungAt (.p 5) (prog Atan2.ofAtan2f Atan2.F32.P0.Row.atan2f_p0)
      (prog Atan2.ofAtan2f Atan2.F32.P5.Gen.certified),
    rungAt (.p 2) (prog Atan2.ofAtan2f Atan2.F32.P0.Row.atan2f_p0)
      (prog Atan2.ofAtan2f Atan2.F32.P2.Gen.certified),
    prog Atan2.ofAtan2f Atan2.F32.P0.Row.atan2f_p0,
    prog Atan2.ofAtan2fCR Atan2.F32.CR.Row.Gen.cr]
  ladderNoFma := [
    rungAt (.p 13) (prog Atan2.ofAtan2f Atan2.F32.P12.NoFma.Row.atan2f_p12)
      (prog Atan2.ofAtan2f Atan2.F32.P13.NoFma.atan2f_p13),
    rungAt (.p 12) (prog Atan2.ofAtan2f Atan2.F32.P12.NoFma.Row.atan2f_p12) atan2fP0NoFma,
    atan2fP0NoFma,
    progV Atan2.ofAtan2fCR Atan2.F32.CR.Row.Gen.crNoFma Atan2.F32.Inst.atan2f_cr]
  -- `mathri_atan2f_p0_rows` and, without FMA, `mathri_atan2f_p0_any`: the programs outside
  -- round-to-nearest (`altModes32Of2`, `altModes32Of2NoFma`)
  work := [prog Atan2.ofAtan2f Atan2.F32.P0.Gen.certified,
    prog Atan2.ofAtan2f Atan2.F32.P0.RowAny.certified]
  workNoFma := [prog Atan2.ofAtan2f Atan2.F32.P0.Gen.noFma]

def sinhf : Fam where
  F := Sinh.sinhf
  ladder := [
    rungAt (.p 2) (prog (Sinh.ofSinhfCR · "Mathri.TMD.sinhf_cell") Sinh.F32.CR.GenSinh.cr)
      (prog Sinh.ofSinhf Sinh.F32.P2.GenSinh.sinhf_p2),
    rungAt (.p 0) (prog (Sinh.ofSinhfCR · "Mathri.TMD.sinhf_cell") Sinh.F32.CR.GenSinh.cr)
      (prog Sinh.ofSinhf Sinh.F32.P0.GenSinhSel.certified),
    prog (Sinh.ofSinhfCR · "Mathri.TMD.sinhf_cell") Sinh.F32.CR.GenSinh.cr]
  ladderNoFma := [prog Sinh.ofSinhf Sinh.F32.P0.NoFma.Inst.sinhf_p0,
    { impl := Sinh.ofSinhfCR Sinh.F32.CR.CellPoly.Inst.sinhf_cr
        "Mathri.TMD.sinhf_tmd, Mathri.TMD.sinhf_cell"
      spmd := some (Sinh.ofSinhfCR Sinh.F32.CR.CellPoly.GenSinh.cr "Mathri.TMD.sinhf_cell") }]
  ladderM4 := [
    rungAt (.p 2) (prog (Sinh.ofSinhfCR · "Mathri.TMD.sinhf_cell") Sinh.F32.CR.GenSinh.cr)
      (prog Sinh.ofSinhf Sinh.F32.P2.GenSinh.sinhf_p2),
    prog (Sinh.ofSinhfCR · "Mathri.TMD.sinhf_cell") Sinh.F32.CR.GenSinh.cr]
  -- the fallbacks of `p0` and `p2` outside round-to-nearest
  -- (`altModes32`), each under the name `mathri_sinhf_p0_any`
  work := [prog Sinh.ofSinhf Sinh.F32.P0.DirTab.sinhf_p0]
  workNoFma := [prog Sinh.ofSinhf Sinh.F32.P0.Inst.sinhf_p0NoFma,
    prog Sinh.ofSinhf Sinh.F32.P0.DirInst.sinhf_p0]

def coshf : Fam where
  F := Sinh.coshf
  ladder := [
    rungAt (.p 2) (prog Sinh.ofCoshf Sinh.F32.P0.GenCoshTab.certified)
      (prog Sinh.ofCoshf Sinh.F32.P2.GenCosh.coshf_p2),
    rungAt (.p 0) (prog Sinh.ofCoshf Sinh.F32.P0.GenCoshTab.certified)
      (prog Sinh.ofCoshf Sinh.F32.P0.GenCoshSel.certified),
    prog (Sinh.ofCoshfCR · "Mathri.TMD.coshf_tmd, Mathri.TMD.coshf_cell") Sinh.F32.CR.GenCosh.cr]
  ladderNoFma := [
    prog Sinh.ofCoshf Sinh.F32.P2.NoFma.GenCosh.coshf_p2,
    prog Sinh.ofCoshf Sinh.F32.P0.NoFma.Inst.coshf_p0,
    { impl := Sinh.ofCoshfCR Sinh.F32.CR.CellPoly.Inst.coshf_cr
        "Mathri.TMD.coshf_tmd, Mathri.TMD.coshf_cell"
      spmd := some (Sinh.ofCoshfCR Sinh.F32.CR.CellPoly.GenCosh.cr
        "Mathri.TMD.coshf_cell") }]
  ladderM4 := [
    rungAt (.p 2) (prog Sinh.ofCoshf Sinh.F32.P0.GenCoshTab.certified)
      (prog Sinh.ofCoshf Sinh.F32.P2.GenCosh.coshf_p2),
    rungAt (.p 0) (prog Sinh.ofCoshf Sinh.F32.P0.GenCoshTab.certified)
      (prog (Sinh.ofCoshfCR · "Mathri.TMD.coshf_tmd, Mathri.TMD.coshf_cell") Sinh.F32.CR.GenCosh.cr),
    prog (Sinh.ofCoshfCR · "Mathri.TMD.coshf_tmd, Mathri.TMD.coshf_cell") Sinh.F32.CR.GenCosh.cr]
  ladderNoFmaM4 := [
    rungAt (.p 2) (prog Sinh.ofCoshf Sinh.F32.P0.NoFma.Inst.coshf_p0)
      (prog Sinh.ofCoshf Sinh.F32.P2.NoFma.GenCosh.coshf_p2),
    prog Sinh.ofCoshf Sinh.F32.P0.NoFma.Inst.coshf_p0,
    { impl := Sinh.ofCoshfCR Sinh.F32.CR.CellPoly.Inst.coshf_cr
        "Mathri.TMD.coshf_tmd, Mathri.TMD.coshf_cell"
      spmd := some (Sinh.ofCoshfCR Sinh.F32.CR.CellPoly.GenCosh.cr
        "Mathri.TMD.coshf_cell") }]
  -- what `p0` and `p2` run outside round-to-nearest (`altModes32`)
  work := [prog Sinh.ofCoshf Sinh.F32.P0.DirTab.coshf_p0]
  workNoFma := [prog Sinh.ofCoshf Sinh.F32.P0.Inst.coshf_p0NoFma,
    prog Sinh.ofCoshf Sinh.F32.P0.DirInst.coshf_p0]

def tanhf : Fam where
  F := Sinh.tanhf
  ladder := [
    prog Sinh.ofTanhf Sinh.F32.P17.GenTanh.tanhf_p17,
    rungAt (.p 6) (prog (Sinh.ofTanhfCR · "Mathri.TMD.tanhf_cell") Sinh.F32.CR.GenTanh.cr)
      (prog Sinh.ofTanhf Sinh.F32.P6.GenTanh.tanhf_p6),
    rungAt (.p 3) (prog (Sinh.ofTanhfCR · "Mathri.TMD.tanhf_cell") Sinh.F32.CR.GenTanh.cr)
      (prog Sinh.ofTanhf Sinh.F32.P3.GenTanh.tanhf_p3),
    rungAt (.p 0) (prog (Sinh.ofTanhfCR · "Mathri.TMD.tanhf_cell") Sinh.F32.CR.GenTanh.cr)
      (prog Sinh.ofTanhf Sinh.F32.P0.NoFma.Inst.tanhf_p0),
    rungAt .cr (prog (Sinh.ofTanhfCR · "Mathri.TMD.tanhf_cell") Sinh.F32.CR.GenTanh.cr)
      (prog (Sinh.ofTanhfCR · "Mathri.TMD.tanhf_cell") Sinh.F32.CR.GenTanh.prev)]
  ladderNoFma := [prog Sinh.ofTanhf Sinh.F32.P17.NoFma.GenTanh.tanhf_p17,
    prog Sinh.ofTanhf Sinh.F32.P6.NoFma.GenTanh.tanhf_p6,
    prog Sinh.ofTanhf Sinh.F32.P0.NoFma.Inst.tanhf_p0,
    { impl := Sinh.ofTanhfCR Sinh.F32.CR.CellPoly.Inst.tanhf_cr
        "Mathri.TMD.tanhf_tmd, Mathri.TMD.tanhf_cell"
      spmd := some (Sinh.ofTanhfCR Sinh.F32.CR.CellPoly.GenTanh.cr "Mathri.TMD.tanhf_cell") }]
  work := [prog Sinh.ofTanhf Sinh.F32.P0.Inst.tanhf_p0]
  workNoFma := [prog Sinh.ofTanhf Sinh.F32.P0.Inst.tanhf_p0NoFma]

def asinhf : Fam where
  F := Asinh.asinhf
  ladder := [
    rungAt (.p 16)
      (progV Asinh.ofAsinhfCR Asinh.F32.CR.Tab.Gen.asinhf_cr
        Asinh.F32.CR.CellPoly.FmaInst.asinhf_cr)
      (prog Asinh.ofAsinhf Asinh.F32.P16.Inst.asinhf_p16),
    rungAt (.p 3)
      (progV Asinh.ofAsinhfCR Asinh.F32.CR.Tab.Gen.asinhf_cr
        Asinh.F32.CR.CellPoly.FmaInst.asinhf_cr)
      (prog Asinh.ofAsinhf Asinh.F32.P3.Inst.asinhf_p3),
    rungAt (.p 0)
      (progV Asinh.ofAsinhfCR Asinh.F32.CR.Tab.Gen.asinhf_cr
        Asinh.F32.CR.CellPoly.FmaInst.asinhf_cr)
      (progV Asinh.ofAsinhf Asinh.F32.P0.Inst.asinhf_p0
      Asinh.F32.P0.Vector.asinhf_p0),
    progV Asinh.ofAsinhfCR Asinh.F32.CR.Tab.Gen.asinhf_cr
      Asinh.F32.CR.CellPoly.FmaInst.asinhf_cr]
  ladderNoFma := [
    prog Asinh.ofAsinhf Asinh.F32.P16.NoFma.asinhf_p16NoFma,
    rungAt (.p 6) (progV Asinh.ofAsinhf Asinh.F32.P0.Inst.asinhf_p0NoFma
      Asinh.F32.P0.Vector.asinhf_p0NoFma)
      (prog Asinh.ofAsinhf Asinh.F32.P6.NoFma.asinhf_p6NoFma),
    progV Asinh.ofAsinhf Asinh.F32.P0.Inst.asinhf_p0NoFma
      Asinh.F32.P0.Vector.asinhf_p0NoFma,
    prog Asinh.ofAsinhfCR Asinh.F32.CR.CellPoly.Inst.asinhf_cr]
  ladderNoFmaM4 := [
    rungAt (.p 16) (progV Asinh.ofAsinhf Asinh.F32.P0.Inst.asinhf_p0NoFma
      Asinh.F32.P0.Vector.asinhf_p0NoFma)
      (prog Asinh.ofAsinhf Asinh.F32.P16.NoFma.asinhf_p16NoFma),
    rungAt (.p 6) (progV Asinh.ofAsinhf Asinh.F32.P0.Inst.asinhf_p0NoFma
      Asinh.F32.P0.Vector.asinhf_p0NoFma)
      (prog Asinh.ofAsinhf Asinh.F32.P6.NoFma.asinhf_p6NoFma),
    progV Asinh.ofAsinhf Asinh.F32.P0.Inst.asinhf_p0NoFma
      Asinh.F32.P0.Vector.asinhf_p0NoFma,
    prog Asinh.ofAsinhfCR Asinh.F32.CR.CellPoly.Inst.asinhf_cr]
  work := [prog Asinh.ofAsinhf Asinh.F32.P2.Inst.asinhf_p2,
    prog Asinh.ofAsinhf Asinh.F32.P6.Inst.asinhf_p6]
  workNoFma := [prog Asinh.ofAsinhf Asinh.F32.P2.NoFma.asinhf_p2NoFma]

def acoshf : Fam where
  F := Asinh.acoshf
  ladder := [
    rungAt (.p 16)
      (progV Asinh.ofAcoshfCR Asinh.F32.CR.Tab.Gen.acoshf_cr
        Asinh.F32.CR.CellPoly.FmaInst.acoshf_cr)
      (prog Asinh.ofAcoshf Asinh.F32.P16.Inst.acoshf_p16),
    rungAt (.p 6)
      (progV Asinh.ofAcoshfCR Asinh.F32.CR.Tab.Gen.acoshf_cr
        Asinh.F32.CR.CellPoly.FmaInst.acoshf_cr)
      (prog Asinh.ofAcoshf Asinh.F32.P6.Inst.acoshf_p6),
    rungAt (.p 3)
      (progV Asinh.ofAcoshfCR Asinh.F32.CR.Tab.Gen.acoshf_cr
        Asinh.F32.CR.CellPoly.FmaInst.acoshf_cr)
      (prog Asinh.ofAcoshf Asinh.F32.P3.Inst.acoshf_p3),
    rungAt (.p 2)
      (progV Asinh.ofAcoshfCR Asinh.F32.CR.Tab.Gen.acoshf_cr
        Asinh.F32.CR.CellPoly.FmaInst.acoshf_cr)
      (prog Asinh.ofAcoshf Asinh.F32.P2.Inst.acoshf_p2),
    rungAt (.p 0)
      (progV Asinh.ofAcoshfCR Asinh.F32.CR.Tab.Gen.acoshf_cr
        Asinh.F32.CR.CellPoly.FmaInst.acoshf_cr)
      (progV Asinh.ofAcoshf Asinh.F32.P0.Inst.acoshf_p0
      Asinh.F32.P0.Vector.acoshf_p0),
    progV Asinh.ofAcoshfCR Asinh.F32.CR.Tab.Gen.acoshf_cr
      Asinh.F32.CR.CellPoly.FmaInst.acoshf_cr]
  ladderNoFma := [
    prog Asinh.ofAcoshf Asinh.F32.P16.NoFma.acoshf_p16NoFma,
    rungAt (.p 6) (progV Asinh.ofAcoshf Asinh.F32.P0.Inst.acoshf_p0NoFma
      Asinh.F32.P0.Vector.acoshf_p0NoFma)
      (prog Asinh.ofAcoshf Asinh.F32.P6.NoFma.acoshf_p6NoFma),
    progV Asinh.ofAcoshf Asinh.F32.P0.Inst.acoshf_p0NoFma
      Asinh.F32.P0.Vector.acoshf_p0NoFma,
    prog Asinh.ofAcoshfCR Asinh.F32.CR.CellPoly.Inst.acoshf_cr]
  ladderNoFmaM4 := [
    rungAt (.p 16) (progV Asinh.ofAcoshf Asinh.F32.P0.Inst.acoshf_p0NoFma
      Asinh.F32.P0.Vector.acoshf_p0NoFma)
      (prog Asinh.ofAcoshf Asinh.F32.P16.NoFma.acoshf_p16NoFma),
    rungAt (.p 6) (progV Asinh.ofAcoshf Asinh.F32.P0.Inst.acoshf_p0NoFma
      Asinh.F32.P0.Vector.acoshf_p0NoFma)
      (prog Asinh.ofAcoshf Asinh.F32.P6.NoFma.acoshf_p6NoFma),
    progV Asinh.ofAcoshf Asinh.F32.P0.Inst.acoshf_p0NoFma
      Asinh.F32.P0.Vector.acoshf_p0NoFma,
    prog Asinh.ofAcoshfCR Asinh.F32.CR.CellPoly.Inst.acoshf_cr]
  workNoFma := [prog Asinh.ofAcoshf Asinh.F32.P2.NoFma.acoshf_p2NoFma]

def atanhf : Fam where
  F := Asinh.atanhf
  ladder := [
    rungAt (.p 16) (prog Asinh.ofAtanhf Asinh.F32.P2.Diff.atanhf_p2_diff)
      (prog Asinh.ofAtanhf Asinh.F32.P16.Inst.atanhf_p16),
    rungAt (.p 2) (prog Asinh.ofAtanhf Asinh.F32.P2.Diff.atanhf_p2_diff)
      (prog Asinh.ofAtanhf Asinh.F32.P2.Inst.atanhf_p2),
    rungAt (.p 0) (prog Asinh.ofAtanhfCR Asinh.F32.CR.Tab.Gen.atanhf_cr_diff)
      (progV Asinh.ofAtanhf Asinh.F32.P0.Inst.atanhf_p0
      Asinh.F32.P0.Vector.atanhf_p0),
    rungAt .cr (prog Asinh.ofAtanhfCR Asinh.F32.CR.Tab.Gen.atanhf_cr_diff)
      (progV Asinh.ofAtanhfCR Asinh.F32.CR.Tab.Gen.atanhf_cr
        Asinh.F32.CR.CellPoly.FmaInst.atanhf_cr)]
  ladderNoFma := [
    prog Asinh.ofAtanhf Asinh.F32.P16.NoFma.atanhf_p16NoFma,
    rungAt (.p 6) (progV Asinh.ofAtanhf Asinh.F32.P0.Inst.atanhf_p0NoFma
      Asinh.F32.P0.Vector.atanhf_p0NoFma)
      (prog Asinh.ofAtanhf Asinh.F32.P6.NoFma.atanhf_p6NoFma),
    progV Asinh.ofAtanhf Asinh.F32.P0.Inst.atanhf_p0NoFma
      Asinh.F32.P0.Vector.atanhf_p0NoFma,
    prog Asinh.ofAtanhfCR Asinh.F32.CR.CellPoly.Inst.atanhf_cr]
  ladderM4 := [
    rungAt (.p 16) (prog Asinh.ofAtanhf Asinh.F32.P2.Diff.atanhf_p2_diff)
      (prog Asinh.ofAtanhf Asinh.F32.P16.Inst.atanhf_p16),
    rungAt (.p 2) (prog Asinh.ofAtanhf Asinh.F32.P2.Diff.atanhf_p2_diff)
      (prog Asinh.ofAtanhf Asinh.F32.P2.Inst.atanhf_p2),
    rungAt (.p 0)
      (progV Asinh.ofAtanhfCR Asinh.F32.CR.Tab.Gen.atanhf_cr
        Asinh.F32.CR.CellPoly.FmaInst.atanhf_cr)
      (progV Asinh.ofAtanhf Asinh.F32.P0.Inst.atanhf_p0
      Asinh.F32.P0.Vector.atanhf_p0),
    progV Asinh.ofAtanhfCR Asinh.F32.CR.Tab.Gen.atanhf_cr
      Asinh.F32.CR.CellPoly.FmaInst.atanhf_cr]
  ladderNoFmaM4 := [
    prog Asinh.ofAtanhf Asinh.F32.P16.NoFma.atanhf_p16NoFma,
    rungAt (.p 6) (progV Asinh.ofAtanhf Asinh.F32.P0.Inst.atanhf_p0NoFma
      Asinh.F32.P0.Vector.atanhf_p0NoFma)
      (prog Asinh.ofAtanhf Asinh.F32.P6.NoFma.atanhf_p6NoFma),
    rungAt (.p 2) (progV Asinh.ofAtanhf Asinh.F32.P0.Inst.atanhf_p0NoFma
      Asinh.F32.P0.Vector.atanhf_p0NoFma)
      (prog Asinh.ofAtanhf Asinh.F32.P2.NoFma.atanhf_p2NoFma),
    progV Asinh.ofAtanhf Asinh.F32.P0.Inst.atanhf_p0NoFma
      Asinh.F32.P0.Vector.atanhf_p0NoFma,
    prog Asinh.ofAtanhfCR Asinh.F32.CR.CellPoly.Inst.atanhf_cr]
  work := [prog Asinh.ofAtanhf Asinh.F32.P6.Inst.atanhf_p6]

def sin : Fam where
  F := Sin.sin
  ladder := [
    prog Sin.ofSin Sin.F64.P26.Gen.certified,
    prog Sin.ofSin Sin.F64.P9.Gen.certified,
    prog Sin.ofSin Sin.F64.P2.Gen.certified,
    prog Sin.ofSin Sin.F64.P0.Gen.certified,
    prog Sin.ofSinCR Sin.F64.CR.Gen.certified]
  ladderNoFma := [
    prog Sin.ofSin Sin.F64.P26.NoFma.certified,
    prog Sin.ofSin Sin.F64.P9.NoFma.certified,
    prog Sin.ofSin Sin.F64.P2.NoFma.certified,
    prog Sin.ofSin Sin.F64.P0.NoFma.certified,
  ] ++ List.reduceOption [auto Sin.ofSinCR NoFma.forSin64CR Sin.F64.CR.Gen.certified]
  work := [
    prog Sin.ofSin Sin.F64.P29.GenF32.certified,
    prog Sin.ofSinCR Sin.F64.CR.GenDd.certified,
    prog Sin.ofSinCR Sin.F64.CR.GenAcc.certified]
  workNoFma := [prog Sin.ofSinCR Sin.F64.CR.GenAcc.certified]

def cos : Fam where
  F := Cos.cos
  ladder := [
    prog Cos.ofCos Cos.F64.P26.Gen.certified,
    prog Cos.ofCos Cos.F64.P9.Gen.certified,
    prog Cos.ofCos Cos.F64.P2.Gen.certified,
    prog Cos.ofCos Cos.F64.P0.Gen.certified,
    prog Cos.ofCosCR Cos.F64.CR.Gen.certified]
  ladderNoFma := [
    prog Cos.ofCos Cos.F64.P26.NoFma.certified,
    prog Cos.ofCos Cos.F64.P9.NoFma.certified,
    prog Cos.ofCos Cos.F64.P2.NoFma.certified,
    prog Cos.ofCos Cos.F64.P0.NoFma.certified,
  ] ++ List.reduceOption [auto Cos.ofCosCR NoFma.forCos64CR Cos.F64.CR.Gen.certified]
  work := [
    prog Cos.ofCosCR Cos.F64.CR.GenDd.certified,
    prog Cos.ofCosCR Cos.F64.CR.GenAcc.certified]
  workNoFma := [prog Cos.ofCosCR Cos.F64.CR.GenAcc.certified]

def tan : Fam where
  F := Tan.tan
  -- the SPMD versions have Payne–Hanek in binary64 (docs/tan.md)
  ladder := [
    rungAt (.p 27) (prog Tan.ofTan Tan.F64.P27.Gen.certified) (prog Tan.ofTan Tan.F64.P27.GenSpmd.certified),
    rungAt (.p 10) (prog Tan.ofTan Tan.F64.P10.Gen.certified) (prog Tan.ofTan Tan.F64.P10.GenSpmd.certified),
    rungAt (.p 2) (prog Tan.ofTan Tan.F64.P2.Gen.certified) (prog Tan.ofTan Tan.F64.P2.GenSpmd.certified),
    rungAt (.p 0) (prog Tan.ofTan Tan.F64.P0.Gen.certified) (prog Tan.ofTan Tan.F64.P0.GenSpmd.certified),
    rungAt .cr (prog Tan.ofTanCR Tan.F64.CR.Gen.certified) (prog Tan.ofTanCR Tan.F64.CR.GenSpmd.certified)]
  ladderNoFma := [
    prog Tan.ofTan Tan.F64.P27.NoFma.certified,
    prog Tan.ofTan Tan.F64.P10.NoFma.certified,
    prog Tan.ofTan Tan.F64.P2.NoFma.certified,
    prog Tan.ofTan Tan.F64.P0.NoFma.certified,
  ] ++ List.reduceOption [auto Tan.ofTanCR NoFma.forTan64CR Tan.F64.CR.Gen.certified]
  work := [
    prog Tan.ofTanCR Tan.F64.CR.GenDd.certified,
    prog Tan.ofTanCR Tan.F64.CR.GenAcc.certified]
  workNoFma := [prog Tan.ofTanCR Tan.F64.CR.GenAcc.certified]

def sinpi : Fam where
  F := Pi.pi64 .sin
  -- scalar code runs `cr`'s rows with short polynomials, SPMD code the table-free programs (docs/pi.md)
  ladder := [
    rungAt (.p 26) (pi64 .sin Pi.F64.RowLowInst.sinpi_p25) (pi64 .sin Pi.F64.P26.Inst.sinpi_p26),
    rungAt (.p 25) (pi64 .sin Pi.F64.RowLowInst.sinpi_p25) (pi64 .sin Pi.F64.P3.Inst.sinpi_p3),
    rungAt (.p 7) (pi64 .sin Pi.F64.RowLowInst.sinpi_p7) (pi64 .sin Pi.F64.P3.Inst.sinpi_p3),
    rungAt (.p 3) (pi64 .sin Pi.F64.RowLowInst.sinpi_p2) (pi64 .sin Pi.F64.P3.Inst.sinpi_p3),
    rungAt (.p 2) (pi64 .sin Pi.F64.RowLowInst.sinpi_p2) (pi64 .sin Pi.F64.P2.Inst.sinpi_p2),
    pi64 .sin Pi.F64.RowInst.sinpi_p0, pi64 .sin Pi.F64.RowInst.sinpi_cr]
  ladderNoFma := [pi64 .sin Pi.F64.P26.Inst.sinpi_p26NoFma,
    pi64 .sin Pi.F64.P3.Inst.sinpi_p3NoFma,
    pi64 .sin Pi.F64.P2.Inst.sinpi_p2NoFma,
    pi64 .sin Pi.F64.NoFma.RowInst.sinpi_p0, pi64 .sin Pi.F64.NoFma.RowInst.sinpi_cr]
  work := [pi64 .sin Pi.F64.Inst.sinpi_crDd]

def cospi : Fam where
  F := Pi.pi64 .cos
  -- scalar code runs `cr`'s rows with short polynomials, SPMD code the table-free programs (docs/pi.md)
  ladder := [
    rungAt (.p 26) (pi64 .cos Pi.F64.RowLowInst.cospi_p25) (pi64 .cos Pi.F64.P26.Inst.cospi_p26),
    rungAt (.p 25) (pi64 .cos Pi.F64.RowLowInst.cospi_p25) (pi64 .cos Pi.F64.P3.Inst.cospi_p3),
    rungAt (.p 7) (pi64 .cos Pi.F64.RowLowInst.cospi_p7) (pi64 .cos Pi.F64.P3.Inst.cospi_p3),
    rungAt (.p 3) (pi64 .cos Pi.F64.RowLowInst.cospi_p2) (pi64 .cos Pi.F64.P3.Inst.cospi_p3),
    rungAt (.p 2) (pi64 .cos Pi.F64.RowLowInst.cospi_p2) (pi64 .cos Pi.F64.P2.Inst.cospi_p2),
    pi64 .cos Pi.F64.RowInst.cospi_p0, pi64 .cos Pi.F64.RowInst.cospi_cr]
  -- without FMA the table programs in scalar code (docs/pi.md)
  ladderNoFma := [
    rungAt (.p 26) (pi64 .cos Pi.F64.NoFma.Inst.cospi_p26) (pi64 .cos Pi.F64.P26.Inst.cospi_p26NoFma),
    rungAt (.p 9) (pi64 .cos Pi.F64.NoFma.Inst.cospi_p9) (pi64 .cos Pi.F64.P3.Inst.cospi_p3NoFma),
    pi64 .cos Pi.F64.P3.Inst.cospi_p3NoFma,
    pi64 .cos Pi.F64.P2.Inst.cospi_p2NoFma,
    pi64 .cos Pi.F64.NoFma.RowInst.cospi_p0, pi64 .cos Pi.F64.NoFma.RowInst.cospi_cr]
  ladderNoFmaM4 := [pi64 .cos Pi.F64.P26.Inst.cospi_p26NoFma,
    pi64 .cos Pi.F64.P3.Inst.cospi_p3NoFma,
    pi64 .cos Pi.F64.P2.Inst.cospi_p2NoFma,
    pi64 .cos Pi.F64.NoFma.RowInst.cospi_p0, pi64 .cos Pi.F64.NoFma.RowInst.cospi_cr]
  work := [pi64 .cos Pi.F64.Inst.cospi_crDd]

def tanpi : Fam where
  F := Pi.pi64 .tan
  ladder := [pi64 .tan Pi.F64.P19.Inst.tanpi_p19, pi64 .tan Pi.F64.P2.Inst.tanpi_p2,
    pi64 .tan Pi.F64.RowInst.tanpi_p0, pi64 .tan Pi.F64.RowInst.tanpi_cr]
  ladderNoFma := [pi64 .tan Pi.F64.P19.Inst.tanpi_p19NoFma,
    pi64 .tan Pi.F64.P2.Inst.tanpi_p2NoFma,
    pi64 .tan Pi.F64.Inst.tanpi_p0NoFma, pi64 .tan Pi.F64.NoFma.RowInst.tanpi_cr]
  work := [pi64 .tan Pi.F64.Inst.tanpi_crDd]

/-- `p1` and `p4` are the kernel of `cr`'s first stage without the table's tails, `p4` with a cubic
(`Mathri.Exp2.pn2Fn`); without FMA `p1` is the older program on 256 entries, no slower. -/
def exp2 : Fam where
  F := Exp2.exp2
  ladder := [prog Exp2.ofExp2 Exp2.F64.QuickInst.p49,
    rungAt (.p 30) (prog Exp2.ofExp2 Exp2.F64.QuickInst.p4) (prog Exp2.ofExp2 Exp2.F64.QuickInst.p30),
    prog Exp2.ofExp2 Exp2.F64.QuickInst.p4,
    prog Exp2.ofExp2 Exp2.F64.QuickInst.p1, prog Exp2.ofExp2 Exp2.F64.QuickInst.p0,
    prog Exp2.ofExp2CR Exp2.F64.QuickInst.cr]
  ladderNoFma := [prog Exp2.ofExp2 Exp2.F64.QuickInst.p49NoFma,
    prog Exp2.ofExp2 Exp2.F64.QuickInst.p4NoFma, prog Exp2.ofExp2 Exp2.F64.QuickInst.p1NoFma,
    prog Exp2.ofExp2 Exp2.F64.QuickInst.p0NoFma, prog Exp2.ofExp2CR Exp2.F64.QuickInst.crNoFma]
  work := [prog Exp2.ofExp2CR Exp2.F64.CR.GenDd.certified]

/-- `p0`, `p1` and `p4` are the kernel of `cr`'s first stage with a shorter reduction, `p1` and `p4`
without the table's tails, `p4` with a cubic (`Mathri.Exp.pnEFn`): `p9` is no faster than `p4`.
`p30` has no table (`Mathri.Exp2.p30Fn`): faster in vectors, not in scalar code. -/
def exp : Fam where
  F := Exp.exp
  ladder := [prog Exp.ofExp Exp.F64.QuickInst.p49,
    rungAt (.p 30) (prog Exp.ofExp Exp.F64.QuickInst.p4) (prog Exp.ofExp Exp.F64.QuickInst.p30),
    prog Exp.ofExp Exp.F64.QuickInst.p4,
    prog Exp.ofExp Exp.F64.QuickInst.p1, prog Exp.ofExp Exp.F64.QuickInst.p0,
    prog Exp.ofExpCR Exp.F64.QuickInst.cr]
  ladderNoFma := [prog Exp.ofExp Exp.F64.QuickInst.p49NoFma,
    rungAt (.p 30) (prog Exp.ofExp Exp.F64.QuickInst.p4NoFma) (prog Exp.ofExp Exp.F64.QuickInst.p30NoFma),
    prog Exp.ofExp Exp.F64.QuickInst.p4NoFma,
    prog Exp.ofExp Exp.F64.QuickInst.p1NoFma, prog Exp.ofExp Exp.F64.QuickInst.p0NoFma,
    prog Exp.ofExpCR Exp.F64.QuickInst.crNoFma]
  work := [prog Exp.ofExpCR Exp.F64.CR.GenDd.certified, prog Exp.ofExp Exp.F64.P9.Gen.certified]

/-- As `exp`. -/
def exp10 : Fam where
  F := Exp10.exp10
  ladder := [prog Exp10.ofExp10 Exp10.F64.QuickInst.p49,
    rungAt (.p 30) (prog Exp10.ofExp10 Exp10.F64.QuickInst.p4) (prog Exp10.ofExp10 Exp10.F64.QuickInst.p30),
    prog Exp10.ofExp10 Exp10.F64.QuickInst.p4,
    prog Exp10.ofExp10 Exp10.F64.QuickInst.p1, prog Exp10.ofExp10 Exp10.F64.QuickInst.p0,
    prog Exp10.ofExp10CR Exp10.F64.QuickInst.cr]
  ladderNoFma := [prog Exp10.ofExp10 Exp10.F64.QuickInst.p49NoFma,
    rungAt (.p 30) (prog Exp10.ofExp10 Exp10.F64.QuickInst.p4NoFma)
      (prog Exp10.ofExp10 Exp10.F64.QuickInst.p30NoFma),
    prog Exp10.ofExp10 Exp10.F64.QuickInst.p4NoFma, prog Exp10.ofExp10 Exp10.F64.QuickInst.p1NoFma,
    prog Exp10.ofExp10 Exp10.F64.QuickInst.p0NoFma, prog Exp10.ofExp10CR Exp10.F64.QuickInst.crNoFma]
  work := [prog Exp10.ofExp10CR Exp10.F64.CR.GenDd.certified]

def exp2m1 : Fam where
  F := Exp2m1.exp2m1
  ladder := [prog Exp2m1.ofExp2m1 Exp2m1.F64.P9.Gen.certified,
    prog Exp2m1.ofExp2m1 Exp2m1.F64.P0.Gen.certified,
    prog Exp2m1.ofExp2m1CR Exp2m1.F64.CR.QuickInst.cr]
  ladderNoFma := [rungAt (.p 10) (prog Exp2m1.ofExp2m1 Exp2m1.F64.P10.Gen.noFma)
      (prog Exp2m1.ofExp2m1 Exp2m1.F64.P9.Gen.noFma),
    prog Exp2m1.ofExp2m1 Exp2m1.F64.P9.Gen.noFma,
    prog Exp2m1.ofExp2m1 Exp2m1.F64.P0.Gen.noFma,
    prog Exp2m1.ofExp2m1CR Exp2m1.F64.CR.Gen.noFma]
  work := [prog Exp2m1.ofExp2m1 Exp2m1.F64.P10.Gen.certified]

def expm1 : Fam where
  F := Expm1.expm1
  ladder := [
    prog Expm1.ofExpm1 Expm1.F64.QuickInst.p9,
    prog Expm1.ofExpm1 Expm1.F64.QuickInst.p0,
    prog Expm1.ofExpm1CR Expm1.F64.QuickInst.cr]
  ladderNoFma := [prog Expm1.ofExpm1 Expm1.F64.QuickInst.p9NoFma,
    prog Expm1.ofExpm1 Expm1.F64.QuickInst.p0NoFma,
    prog Expm1.ofExpm1CR Expm1.F64.QuickInst.crNoFma]
  work := [prog Expm1.ofExpm1 Expm1.F64.P17.Gen.certified,
    prog Expm1.ofExpm1CR Expm1.F64.CR.GenDd.certified]

def exp10m1 : Fam where
  F := Exp10m1.exp10m1
  ladder := [prog Exp10m1.ofExp10m1 Exp10m1.F64.P9.Gen.certified,
    prog Exp10m1.ofExp10m1 Exp10m1.F64.P8.Gen.certified,
    prog Exp10m1.ofExp10m1 Exp10m1.F64.P0.Gen.certified,
    prog Exp10m1.ofExp10m1CR Exp10m1.F64.CR.QuickInst.cr]
  ladderNoFma := [prog Exp10m1.ofExp10m1 Exp10m1.F64.P9.Gen.noFma,
    prog Exp10m1.ofExp10m1 Exp10m1.F64.P8.Gen.noFma,
    prog Exp10m1.ofExp10m1 Exp10m1.F64.P0.Gen.noFma,
    prog Exp10m1.ofExp10m1CR Exp10m1.F64.CR.Gen.crNoFma]

def log10 : Fam where
  F := Log10.log10
  ladder := [
    prog Log10.ofLog10 Log10.F64.P20.Gen.certified,
    prog Log10.ofLog10 Log10.F64.P2.Gen.certified,
    prog Log10.ofLog10 Log10.F64.P0.Gen.certified,
    prog Log10.ofLog10CR Log10.F64.CR.Gen.cr]
  ladderNoFma := [prog Log10.ofLog10 Log10.F64.P20.Gen.noFma,
    prog Log10.ofLog10 Log10.F64.P3.GenNoFma.certified,
    prog Log10.ofLog10 Log10.F64.P0.Gen.noFma,
    prog Log10.ofLog10CR Log10.F64.CR.Gen.noFma]
  work := [prog Log10.ofLog10CR Log10.F64.CR.Gen.base2, prog Log10.ofLog10 Log10.F64.P27.Gen.p27,
    prog Log10.ofLog10 Log10.F64.P4.Gen.p4]

def log1p : Fam where
  F := Log1p.log1p
  ladder := [
    -- in SPMD code a tiny `x` is selected at the end, where scalar code has a branch for it
    progV Log1p.ofLog1p Log1p.F64.P28.Gen.log1p_p28 Log1p.F64.Spmd.Inst.p28,
    progV Log1p.ofLog1p Log1p.F64.P12.Gen.p12 Log1p.F64.Spmd.Inst.p12,
    progV Log1p.ofLog1p Log1p.F64.P4.Gen.p4 Log1p.F64.Spmd.Inst.p4,
    progV Log1p.ofLog1p Log1p.F64.P0.Gen.p0 Log1p.F64.Spmd.Inst.p0,
    progV Log1p.ofLog1pCR Log1p.F64.CR.Gen.cr Log1p.F64.Spmd.Inst.cr]
  ladderNoFma := [prog Log1p.ofLog1p Log1p.F64.P28.Gen.log1p_p28NoFma,
    prog Log1p.ofLog1p Log1p.F64.P12.NoFma.p12,
    prog Log1p.ofLog1p Log1p.F64.P4.NoFma.p4,
    prog Log1p.ofLog1p Log1p.F64.P0.NoFma.p0,
    prog Log1p.ofLog1pCR Log1p.F64.CR.NoFma.cr]
  work := [prog Log1p.ofLog1pCR Log1p.F64.CR.Gen.base2]

def log2p1 : Fam where
  F := Log2p1.log2p1
  ladder := [prog Log2p1.ofLog2p1 Log2p1.F64.P28.Gen.p28,
    prog Log2p1.ofLog2p1 Log2p1.F64.P12.Gen.p12,
    prog Log2p1.ofLog2p1 Log2p1.F64.P4.Gen.p4,
    prog Log2p1.ofLog2p1 Log2p1.F64.P0.Gen.p0,
    prog Log2p1.ofLog2p1CR Log2p1.F64.CR.Gen.cr]
  ladderNoFma := [prog Log2p1.ofLog2p1 Log2p1.F64.P28.Gen.p28NoFma,
    prog Log2p1.ofLog2p1 Log2p1.F64.P12.NoFma.p12,
    prog Log2p1.ofLog2p1 Log2p1.F64.P5.NoFma.p5,
    prog Log2p1.ofLog2p1 Log2p1.F64.P0.NoFma.p0,
    prog Log2p1.ofLog2p1CR Log2p1.F64.CR.NoFma.cr]
  work := [prog Log2p1.ofLog2p1 Log2p1.F64.P5.Gen.p5, prog Log2p1.ofLog2p1CR Log2p1.F64.CR.Gen.base2]

def log10p1 : Fam where
  F := Log10p1.log10p1
  ladder := [prog Log10p1.ofLog10p1 Log10p1.F64.P28.Gen.p28,
    prog Log10p1.ofLog10p1 Log10p1.F64.P12.Gen.p12,
    prog Log10p1.ofLog10p1 Log10p1.F64.P4.Gen.p4,
    prog Log10p1.ofLog10p1 Log10p1.F64.P0.Gen.p0,
    prog Log10p1.ofLog10p1CR Log10p1.F64.CR.Gen.cr]
  ladderNoFma := [prog Log10p1.ofLog10p1 Log10p1.F64.P28.Gen.p28NoFma,
    prog Log10p1.ofLog10p1 Log10p1.F64.P12.NoFma.p12,
    prog Log10p1.ofLog10p1 Log10p1.F64.P5.NoFma.p5,
    prog Log10p1.ofLog10p1 Log10p1.F64.P0.NoFma.p0,
    prog Log10p1.ofLog10p1CR Log10p1.F64.CR.NoFma.cr]
  work := [prog Log10p1.ofLog10p1 Log10p1.F64.P5.Gen.p5,
    prog Log10p1.ofLog10p1CR Log10p1.F64.CR.Gen.base2]

def log2 : Fam where
  F := Log2.log2
  ladder := [
    prog Log2.ofLog2 Log2.F64.P20.Gen.certified,
    prog Log2.ofLog2 Log2.F64.P2.Gen.certified,
    prog Log2.ofLog2 Log2.F64.P1.Gen.p1,
    prog Log2.ofLog2 Log2.F64.P0.Gen.certified,
    prog Log2.ofLog2CR Log2.F64.CR.Gen.cr]
  ladderNoFma := [prog Log2.ofLog2 Log2.F64.P20.Gen.noFma,
    prog Log2.ofLog2 Log2.F64.P3.GenNoFma.certified,
    prog Log2.ofLog2 Log2.F64.P0.Gen.noFma,
    prog Log2.ofLog2CR Log2.F64.CR.Gen.noFma]
  ladderM4 := [
    prog Log2.ofLog2 Log2.F64.P20.Gen.certified,
    prog Log2.ofLog2 Log2.F64.P2.Gen.certified,
    prog Log2.ofLog2 Log2.F64.P0.Gen.certified,
    prog Log2.ofLog2CR Log2.F64.CR.Gen.cr]
  work := [prog Log2.ofLog2CR Log2.F64.CR.Gen.base2, prog Log2.ofLog2 Log2.F64.P26.Gen.p26,
    prog Log2.ofLog2 Log2.F64.P3.Gen.p3]

def log : Fam where
  F := Log.log
  ladder := [
    prog Log.ofLog Log.F64.P20.Gen.certified,
    prog Log.ofLog Log.F64.P2.Gen.certified,
    prog Log.ofLog Log.F64.P0.Gen.certified,
    prog Log.ofLogCR Log.F64.CR.Gen.cr]
  ladderNoFma := [prog Log.ofLog Log.F64.P20.Gen.noFma,
    prog Log.ofLog Log.F64.P3.GenNoFma.certified,
    prog Log.ofLog Log.F64.P0.Gen.noFma,
    prog Log.ofLogCR Log.F64.CR.Gen.noFma]
  work := [prog Log.ofLogCR Log.F64.CR.Gen.base2, prog Log.ofLog Log.F64.P26.Gen.p26,
    prog Log.ofLog Log.F64.P3.Gen.p3, prog Log.ofLog Log.F64.P1.Gen.p1]

/-- `cr` with FMA fuses the sum and tests the root alone; the FMA-free `cr`, which gives the same
bits,
is also the work version `cr_sq`. `p1` is one path for every pair, scaled by words: it pays in a vector, and
scalar code runs `cr`, whose one path is shorter. -/
def hypotf : Fam where
  F := Hypot.hypotf
  ladder := [prog Hypot.ofHypotf Hypot.F32.P20.Gen.certified,
    rungAt (.p 1) (prog Hypot.ofHypotfCR Hypot.F32.CR.Gen.certified)
      (prog Hypot.ofHypotf Hypot.F32.P1.Gen.certified),
    prog Hypot.ofHypotfCR Hypot.F32.CR.Gen.certified]
  -- without AVX2, GCC compares the lanes of 256-bit words one by one, which `p20` does twice
  ladderNoFma := [rungAt (.p 20) (prog Hypot.ofHypotf Hypot.F32.P20.Gen.certified)
      (prog Hypot.ofHypotf Hypot.F32.P20.GenD.certified),
    rungAt (.p 1) (prog Hypot.ofHypotfCR Hypot.F32.CR.Gen.crNoFma)
      (prog Hypot.ofHypotf Hypot.F32.P1.Gen.certified),
    prog Hypot.ofHypotfCR Hypot.F32.CR.Gen.crNoFma]
  ladderNoFmaM4 := [prog Hypot.ofHypotf Hypot.F32.P20.Gen.certified,
    rungAt (.p 1) (prog Hypot.ofHypotfCR Hypot.F32.CR.Gen.crNoFma)
      (prog Hypot.ofHypotf Hypot.F32.P1.Gen.certified),
    prog Hypot.ofHypotfCR Hypot.F32.CR.Gen.crNoFma]
  work := [prog Hypot.ofHypotfCR Hypot.F32.CR.GenSq.certified]

/-- `cr` with FMA has a fast path without a table or a division (`Mathri.Hypot.F64.nFastFn`); the work
version `cr_tab` is the program with the table, which the FMA-free `cr` runs too. `p1` is faster than `p45`
on arguments near 1, but for eight square roots of AVX-512; `p45` is kept for arguments of any size, where
`p1` leaves its one range. -/
def hypot : Fam where
  F := Hypot.hypot
  ladder := [rungAt (.p 49) (prog Hypot.ofHypot Hypot.F64.Direct.p49) (prog Hypot.ofHypot Hypot.F64.P49.Gen.certified),
    rungAt (.p 45) (prog Hypot.ofHypot Hypot.F64.Direct.p45) (prog Hypot.ofHypot Hypot.F64.P45.Gen.certified),
    rungAt (.p 1) (prog Hypot.ofHypot Hypot.F64.WideInst.p1) (prog Hypot.ofHypot Hypot.F64.WideInst.p1V),
    rungAt (.p 0) (prog Hypot.ofHypot Hypot.F64.WideInst.p0) (prog Hypot.ofHypot Hypot.F64.WideInst.p0V),
    rungAt .cr (prog Hypot.ofHypotCR Hypot.F64.WideInst.cr) (prog Hypot.ofHypotCR Hypot.F64.WideInst.crV)]
  -- the scalar programs of the M4 return a sum for the far pairs, which takes less time there than a maximum
  ladderM4 := [rungAt (.p 49) (prog Hypot.ofHypot Hypot.F64.Direct.p49) (prog Hypot.ofHypot Hypot.F64.P49.Gen.certified),
    rungAt (.p 45) (prog Hypot.ofHypot Hypot.F64.Direct.p45) (prog Hypot.ofHypot Hypot.F64.P45.Gen.certified),
    rungAt (.p 1) (prog Hypot.ofHypot Hypot.F64.QuickInst.p1) (prog Hypot.ofHypot Hypot.F64.WideInst.p1V),
    rungAt (.p 0) (prog Hypot.ofHypot Hypot.F64.QuickInst.p0) (prog Hypot.ofHypot Hypot.F64.WideInst.p0V),
    rungAt .cr (prog Hypot.ofHypotCR Hypot.F64.QuickInst.cr) (prog Hypot.ofHypotCR Hypot.F64.WideInst.crV)]
  -- without AVX2, GCC compares the lanes of the two range tests of `p1` one by one
  ladderNoFma := List.reduceOption [some (prog Hypot.ofHypot Hypot.F64.P49.Gen.certified),
    some (prog Hypot.ofHypot Hypot.F64.P45.Gen.certified),
    some (rungAt (.p 1) (prog Hypot.ofHypot Hypot.F64.QuickInst.p1) (prog Hypot.ofHypot Hypot.F64.QuickInst.p0VNoFma)),
    some (rungAt (.p 0) (prog Hypot.ofHypot Hypot.F64.QuickInst.p0NoFma) (prog Hypot.ofHypot Hypot.F64.QuickInst.p0VNoFma)),
    some (rungAt .cr (prog Hypot.ofHypotCR Hypot.F64.QuickInst.crNoFma) (prog Hypot.ofHypotCR Hypot.F64.QuickInst.crVNoFma))]
  ladderNoFmaM4 := List.reduceOption [some (prog Hypot.ofHypot Hypot.F64.P49.Gen.certified),
    some (prog Hypot.ofHypot Hypot.F64.P45.Gen.certified),
    some (rungAt (.p 1) (prog Hypot.ofHypot Hypot.F64.QuickInst.p1) (prog Hypot.ofHypot Hypot.F64.P1.Gen.certified)),
    some (rungAt (.p 0) (prog Hypot.ofHypot Hypot.F64.QuickInst.p0NoFma) (prog Hypot.ofHypot Hypot.F64.QuickInst.p0VNoFma)),
    some (rungAt .cr (prog Hypot.ofHypotCR Hypot.F64.QuickInst.crNoFma) (prog Hypot.ofHypotCR Hypot.F64.QuickInst.crVNoFma))]
  work := [prog Hypot.ofHypotCR Hypot.F64.CR.GenTab.certified]

/-- `mathri_atan_p0` with FMA: one polynomial for each cell of `x²` in scalar code, the program it
replaces in SPMD code (whose lanes would read a row of coefficients each). -/
def atanCells : Rung Atan.atan :=
  progV Atan.ofAtan Atan.F64.P0.GeoInst.atan_p0 Atan.F64.P0.XInst.atan_p0

def atan : Fam where
  F := Atan.atan
  ladder := [
    rungAt (.p 27) (prog Atan.ofAtan Atan.F64.P22.Gen.certified)
      (prog Atan.ofAtan Atan.F64.P27.Inst.atan_p27),
    rungAt (.p 22) (prog Atan.ofAtan Atan.F64.P22.Gen.certified)
      (prog Atan.ofAtan Atan.F64.P12.Inst.atan_p12),
    rungAt (.p 12) atanCells
      (prog Atan.ofAtan Atan.F64.P12.Inst.atan_p12),
    atanCells,
    prog Atan.ofAtanCR Atan.F64.CR.ZInst.atan_cr]
  ladderNoFma := [
    rungAt (.p 27) (prog Atan.ofAtan Atan.F64.P22.NoFma.Gen.certified)
      (prog Atan.ofAtan Atan.F64.P27.Inst.atan_p27NoFma),
    rungAt (.p 22) (prog Atan.ofAtan Atan.F64.P22.NoFma.Gen.certified)
      (prog Atan.ofAtan Atan.F64.P0.XInst.atan_p0NoFma),
    prog Atan.ofAtan Atan.F64.P0.XInst.atan_p0NoFma,
    progV Atan.ofAtanCR Atan.F64.CR.NoFma.GeoGen.atan_cr Atan.F64.CR.Inst.atan_crNoFma_spmd]
  -- `cr` on cells of `x²`, for timing beside the program of `ladder` on the M4
  work := [prog Atan.ofAtanCR Atan.F64.CR.GeoGen.atan_cr]

/-- `mathri_asin_p0` with FMA: one polynomial for each cell of `x²` in scalar code, the program it
replaces in SPMD code (whose lanes would read a row of coefficients each). -/
def asinCells : Rung Atan.asin :=
  progV Atan.ofAsin Atan.F64.P0.GeoInst.asin_p0 Atan.F64.P0.SqInst.asin_p0

/-- The same without FMA. -/
def asinCellsNoFma : Rung Atan.asin :=
  progV Atan.ofAsin Atan.F64.P0.NoFma.GeoInst.asin_p0 Atan.F64.P0.Inst.asin_p0NoFma_spmd

/-- The programs of `asin` with FMA, ending in `cr`. -/
def asinLadder (cr : Rung Atan.asin) : List (Rung Atan.asin) := [
    rungAt (.p 26) (prog Atan.ofAsin Atan.F64.P18.Gen.certified)
      (prog Atan.ofAsin Atan.F64.P26.Inst.asin_p26),
    rungAt (.p 18) (prog Atan.ofAsin Atan.F64.P18.Gen.certified)
      (prog Atan.ofAsin Atan.F64.P10.Inst.asin_p10),
    rungAt (.p 10) asinCells
      (prog Atan.ofAsin Atan.F64.P10.Inst.asin_p10),
    rungAt (.p 2) asinCells
      (prog Atan.ofAsin Atan.F64.P2.Inst.asin_p2),
    asinCells,
    cr]

/-- `mathri_asin_cr` with FMA: on cells of `x²` in scalar code, on a square root in the SPMD versions. -/
def asinCR : Rung Atan.asin := progV Atan.ofAsinCR Atan.F64.CR.GeoGen.asin_cr Atan.F64.CR.GenV.asin_cr_spmd

def asin : Fam where
  F := Atan.asin
  ladder := asinLadder asinCR
  -- the cells in the SPMD versions too
  ladderM4 := asinLadder (rungAt .cr asinCR (prog Atan.ofAsinCR Atan.F64.CR.GenV.asin_cr))
  ladderNoFma := [
    rungAt (.p 26) (prog Atan.ofAsin Atan.F64.P18.NoFma.Gen.certified)
      (prog Atan.ofAsin Atan.F64.P26.Inst.asin_p26NoFma),
    rungAt (.p 18) (prog Atan.ofAsin Atan.F64.P18.NoFma.Gen.certified)
      (prog Atan.ofAsin Atan.F64.P10.Inst.asin_p10NoFma),
    rungAt (.p 10) asinCellsNoFma (prog Atan.ofAsin Atan.F64.P10.Inst.asin_p10NoFma),
    rungAt (.p 2) asinCellsNoFma (prog Atan.ofAsin Atan.F64.P2.Inst.asin_p2NoFma),
    rungAt (.p 0)
      asinCellsNoFma
      (progV Atan.ofAsinCR Atan.F64.CR.NoFma.GeoGen.asin_cr Atan.F64.CR.Inst.asin_crNoFma_spmd),
    progV Atan.ofAsinCR Atan.F64.CR.NoFma.GeoGen.asin_cr Atan.F64.CR.Inst.asin_crNoFma_spmd]
  ladderNoFmaM4 := [
    rungAt (.p 26) (prog Atan.ofAsin Atan.F64.P18.NoFma.Gen.certified)
      (prog Atan.ofAsin Atan.F64.P26.Inst.asin_p26NoFma),
    rungAt (.p 18) (prog Atan.ofAsin Atan.F64.P18.NoFma.Gen.certified)
      (prog Atan.ofAsin Atan.F64.P10.Inst.asin_p10NoFma),
    rungAt (.p 10) asinCellsNoFma (prog Atan.ofAsin Atan.F64.P10.Inst.asin_p10NoFma),
    rungAt (.p 2) asinCellsNoFma (prog Atan.ofAsin Atan.F64.P2.Inst.asin_p2NoFma),
    asinCellsNoFma,
    progV Atan.ofAsinCR Atan.F64.CR.NoFma.GeoGen.asin_cr Atan.F64.CR.Inst.asin_crNoFma_spmd]

/-- `mathri_acos_p0` with FMA: one polynomial for each cell of `x²` in scalar code, the program it
replaces in SPMD code (whose lanes would read a row of coefficients each). -/
def acosCells : Rung Atan.acos :=
  progV Atan.ofAcos Atan.F64.P0.GeoInst.acos_p0 Atan.F64.P0.SqInst.acos_p0

/-- The same without FMA. -/
def acosCellsNoFma : Rung Atan.acos :=
  progV Atan.ofAcos Atan.F64.P0.NoFma.GeoInst.acos_p0 Atan.F64.P0.Inst.acos_p0NoFma_spmd

/-- The programs of `acos` with FMA: of the SPMD versions, those of the tiers below `cr`, and `cr`. -/
def acosLadder (p26 p10 p2 p0 cr : Rung Atan.acos) : List (Rung Atan.acos) := [
    rungAt (.p 26) (prog Atan.ofAcos Atan.F64.P19.Gen.certified) p26,
    rungAt (.p 19) (prog Atan.ofAcos Atan.F64.P19.Gen.certified) p10,
    rungAt (.p 10) acosCells p10,
    rungAt (.p 2) acosCells p2,
    rungAt (.p 0) acosCells p0,
    cr]

/-- `mathri_acos_cr` with FMA: on cells of `x²` in scalar code, on a square root in the SPMD versions. -/
def acosCR : Rung Atan.acos := progV Atan.ofAcosCR Atan.F64.CR.GeoGen.acos_cr Atan.F64.CR.GenV.acos_cr_spmd

def acos : Fam where
  F := Atan.acos
  ladder := acosLadder (prog Atan.ofAcos Atan.F64.P0.AcosNearInst.acos_p26)
    (prog Atan.ofAcos Atan.F64.P0.AcosNearInst.acos_p10) (prog Atan.ofAcos Atan.F64.P0.AcosNearInst.acos_p2)
    (prog Atan.ofAcos Atan.F64.P0.AcosNearInst.acos_p0) acosCR
  -- the narrow arm for small arguments, and for `cr` the cells in the SPMD versions too
  ladderM4 := acosLadder (prog Atan.ofAcos Atan.F64.P26.Inst.acos_p26) (prog Atan.ofAcos Atan.F64.P10.Inst.acos_p10)
    (prog Atan.ofAcos Atan.F64.P2.Inst.acos_p2) acosCells
    (rungAt .cr acosCR (prog Atan.ofAcosCR Atan.F64.CR.GenV.acos_cr))
  ladderNoFma := [
    rungAt (.p 26) (prog Atan.ofAcos Atan.F64.P19.NoFma.Gen.certified)
      (prog Atan.ofAcos Atan.F64.P26.Inst.acos_p26NoFma),
    rungAt (.p 19) (prog Atan.ofAcos Atan.F64.P19.NoFma.Gen.certified)
      (prog Atan.ofAcos Atan.F64.P2.Inst.acos_p2NoFma),
    prog Atan.ofAcos Atan.F64.P2.Inst.acos_p2NoFma,
    rungAt (.p 0)
      acosCellsNoFma
      (progV Atan.ofAcosCR Atan.F64.CR.NoFma.GeoGen.acos_cr Atan.F64.CR.Inst.acos_crNoFma_spmd),
    progV Atan.ofAcosCR Atan.F64.CR.NoFma.GeoGen.acos_cr Atan.F64.CR.Inst.acos_crNoFma_spmd]
  ladderNoFmaM4 := [
    rungAt (.p 26) (prog Atan.ofAcos Atan.F64.P19.NoFma.Gen.certified)
      (prog Atan.ofAcos Atan.F64.P26.Inst.acos_p26NoFma),
    rungAt (.p 19) (prog Atan.ofAcos Atan.F64.P19.NoFma.Gen.certified)
      (prog Atan.ofAcos Atan.F64.P2.Inst.acos_p2NoFma),
    prog Atan.ofAcos Atan.F64.P2.Inst.acos_p2NoFma,
    acosCellsNoFma,
    progV Atan.ofAcosCR Atan.F64.CR.NoFma.GeoGen.acos_cr Atan.F64.CR.Inst.acos_crNoFma_spmd]

/-- `p6`, `p3` and `p0` run on the rows of `atan2f_cr`, `cr` in two stages (docs/atan2.md). -/
def atan2 : Fam where
  F := Atan2.atan2
  ladder := [prog Atan2.ofAtan2 Atan2.F64.P6.Row.atan2_p6,
    prog Atan2.ofAtan2 Atan2.F64.P3.Row.atan2_p3,
    prog Atan2.ofAtan2 Atan2.F64.P0.Row.atan2_p0,
    progV Atan2.ofAtan2CR Atan2.F64.CR.ZInst.atan2_cr Atan2.F64.CR.ZInst.atan2_crV]
  ladderNoFma := [prog Atan2.ofAtan2 Atan2.F64.P6.NoFma.Row.atan2_p6,
    prog Atan2.ofAtan2 Atan2.F64.P4.NoFma.Row.atan2_p4,
    prog Atan2.ofAtan2 Atan2.F64.P0.Row.atan2_p0NoFma,
    prog Atan2.ofAtan2CR Atan2.F64.CR.ZInst.atan2_crNoFma]
  work := [prog Atan2.ofAtan2 Atan2.F64.P27.Inst.atan2_p27,
    prog Atan2.ofAtan2 Atan2.F64.P12.Inst.atan2_p12]

def pow : Fam where
  F := Pow.pow
  ladder := [progV Pow.ofPow Pow.F64.EarlyInst.pow_p25 Pow.F64.SelInst.pow_p25,
    progV Pow.ofPow Pow.F64.EarlyInst.pow_p12 Pow.F64.SelInst.pow_p12,
    progV Pow.ofPow Pow.F64.EarlyInst.pow_p0 Pow.F64.SelP0Inst.pow_p0, progV Pow.ofPowCR Pow.F64.CR.LnInst.pow_cr Pow.F64.SelCRInst.pow_cr]
  ladderNoFma := [prog Pow.ofPow Pow.F64.SelInst.NoFma.pow_p25,
    prog Pow.ofPow Pow.F64.SelInst.NoFma.pow_p12,
    prog Pow.ofPow Pow.F64.SelP0Inst.NoFma.pow_p0,
    progV Pow.ofPowCR Pow.F64.NoFma.pow_cr Pow.F64.SelCRInst.NoFma.pow_cr]
  work := [prog Pow.ofPowCR Pow.F64.CR.LnInst.pow_cr_ln]

def powr : Fam where
  F := Pow.powr
  ladder := [prog Pow.ofPowr Pow.F64.SelInst.powr_p25, prog Pow.ofPowr Pow.F64.SelInst.powr_p12,
    prog Pow.ofPowr Pow.F64.SelP0Inst.powr_p0, progV Pow.ofPowrCR Pow.F64.CR.LnInst.powr_cr Pow.F64.SelCRInst.powr_cr]
  ladderNoFma := [prog Pow.ofPowr Pow.F64.SelInst.NoFma.powr_p25,
    prog Pow.ofPowr Pow.F64.SelInst.NoFma.powr_p12,
    prog Pow.ofPowr Pow.F64.SelP0Inst.NoFma.powr_p0,
    progV Pow.ofPowrCR Pow.F64.NoFma.powr_cr Pow.F64.SelCRInst.NoFma.powr_cr]
  work := [prog Pow.ofPowrCR Pow.F64.CR.LnInst.powr_cr_ln]

def pown : Fam where
  F := Pow.pown
  ladder := [progV Pow.ofPown Pow.F64.EarlyInst.pown_p25 Pow.F64.SelInst.pown_p25,
    progV Pow.ofPown Pow.F64.EarlyInst.pown_p12 Pow.F64.SelInst.pown_p12,
    prog Pow.ofPown Pow.F64.SelP0Inst.pown_p0, progV Pow.ofPownCR Pow.F64.CR.LnInst.pown_cr Pow.F64.SelCRInst.pown_cr]
  ladderNoFma := [prog Pow.ofPown Pow.F64.SelInst.NoFma.pown_p25,
    prog Pow.ofPown Pow.F64.SelInst.NoFma.pown_p12,
    prog Pow.ofPown Pow.F64.SelP0Inst.NoFma.pown_p0,
    progV Pow.ofPownCR Pow.F64.NoFma.pown_cr Pow.F64.SelCRInst.NoFma.pown_cr]
  work := [prog Pow.ofPownCR Pow.F64.CR.LnInst.pown_cr_ln]

def sinh : Fam where
  F := Sinh.sinh
  ladder := [
    prog Sinh.ofSinh Sinh.F64.QuickInst.sinhP5,
    prog Sinh.ofSinh Sinh.F64.QuickInst.sinhP0,
    prog Sinh.ofSinhCR Sinh.F64.QuickInst.sinhCR]
  ladderNoFma := [
    rungAt (.p 2) (prog Sinh.ofSinh Sinh.F64.QuickInst.sinhP0NoFma)
      (prog Sinh.ofSinh Sinh.F64.P2.NoFma.sinh_p2NoFma),
    prog Sinh.ofSinh Sinh.F64.QuickInst.sinhP0NoFma,
    prog Sinh.ofSinhCR Sinh.F64.QuickInst.sinhCRNoFma]
  -- on the Apple M4 in round-to-nearest the lanes of `p0` take 0.16 to 0.55 of the time of `p2`'s on
  -- log-uniform inputs, and at 8 lanes up to a quarter more on typical ones; on x86 they were not compared
  ladderNoFmaM4 := [prog Sinh.ofSinh Sinh.F64.QuickInst.sinhP0NoFma,
    prog Sinh.ofSinhCR Sinh.F64.QuickInst.sinhCRNoFma]
  work := [prog Sinh.ofSinh Sinh.F64.P2.Inst.sinh_p2,
    prog Sinh.ofSinhCR Sinh.F64.CR.GenSinhDd.certified]

def cosh : Fam where
  F := Sinh.cosh
  ladder := [
    rungAt (.p 5) (prog Sinh.ofCosh Sinh.F64.QuickInst.coshP5)
      (prog Sinh.ofCosh Sinh.F64.QuickInst.coshP2),
    rungAt (.p 2) (prog Sinh.ofCosh Sinh.F64.QuickInst.coshP0)
      (prog Sinh.ofCosh Sinh.F64.QuickInst.coshP2),
    prog Sinh.ofCosh Sinh.F64.QuickInst.coshP0,
    prog Sinh.ofCoshCR Sinh.F64.QuickInst.coshCR]
  ladderNoFma := [prog Sinh.ofCosh Sinh.F64.QuickInst.coshP2NoFma,
    prog Sinh.ofCosh Sinh.F64.QuickInst.coshP0NoFma,
    prog Sinh.ofCoshCR Sinh.F64.QuickInst.coshCRNoFma]
  work := [prog Sinh.ofCoshCR Sinh.F64.CR.GenCoshDd.certified]

def tanh : Fam where
  F := Sinh.tanh
  ladder := [
    prog Sinh.ofTanh Sinh.F64.QuickInst.tanhP2,
    prog Sinh.ofTanh Sinh.F64.QuickInst.tanhP0,
    prog Sinh.ofTanhCR Sinh.F64.QuickInst.tanhCR]
  ladderNoFma := [
    rungAt (.p 2) (prog Sinh.ofTanh Sinh.F64.QuickInst.tanhP0NoFma)
      (prog Sinh.ofTanh Sinh.F64.P2.NoFma.tanh_p2NoFma),
    prog Sinh.ofTanh Sinh.F64.QuickInst.tanhP0NoFma,
    prog Sinh.ofTanhCR Sinh.F64.QuickInst.tanhCRNoFma]
  -- on the Apple M4 in round-to-nearest the lanes of `p0` take 0.16 to 0.55 of the time of `p2`'s on
  -- log-uniform inputs, and at 8 lanes up to a quarter more on typical ones; on x86 they were not compared
  ladderNoFmaM4 := [prog Sinh.ofTanh Sinh.F64.QuickInst.tanhP0NoFma,
    prog Sinh.ofTanhCR Sinh.F64.QuickInst.tanhCRNoFma]
  work := [prog Sinh.ofTanh Sinh.F64.P2.Inst.tanh_p2,
    prog Sinh.ofTanhCR Sinh.F64.CR.GenTanhDd.certified]

def asinh : Fam where
  F := Asinh.asinh
  ladder := [
    prog Asinh.ofAsinh Asinh.F64.P26.Inst.asinh_p26,
    rungAt (.p 3) (prog Asinh.ofAsinh Asinh.F64.P0.Gen.asinh_p0)
      (prog Asinh.ofAsinh Asinh.F64.P3.Gen.asinh_p3),
    prog Asinh.ofAsinh Asinh.F64.P0.Gen.asinh_p0,
    prog Asinh.ofAsinhCR Asinh.F64.CR.Gen.asinh_cr]
  ladderNoFma := List.reduceOption [some (prog Asinh.ofAsinh Asinh.F64.P26.NoFma.asinh_p26NoFma),
    some (prog Asinh.ofAsinh Asinh.F64.P0.NoFma.asinh_p0NoFma),
    auto Asinh.ofAsinhCR NoFma.forAsinhCR Asinh.F64.CR.Inst.asinh_cr]
  work := [prog Asinh.ofAsinh Asinh.F64.P1.Inst.asinh_p1,
    prog Asinh.ofAsinhCR Asinh.F64.CR.Gen.asinh_base2]
  workNoFma := [prog Asinh.ofAsinh Asinh.F64.P1.NoFma.asinh_p1NoFma]

def acosh : Fam where
  F := Asinh.acosh
  ladder := [
    prog Asinh.ofAcosh Asinh.F64.P26.Inst.acosh_p26,
    rungAt (.p 3) (prog Asinh.ofAcosh Asinh.F64.P0.Gen.acosh_p0)
      (prog Asinh.ofAcosh Asinh.F64.P3.Gen.acosh_p3),
    rungAt (.p 1) (prog Asinh.ofAcosh Asinh.F64.P0.Gen.acosh_p0)
      (prog Asinh.ofAcosh Asinh.F64.P1.Inst.acosh_p1),
    prog Asinh.ofAcosh Asinh.F64.P0.Gen.acosh_p0,
    prog Asinh.ofAcoshCR Asinh.F64.CR.Gen.acosh_cr]
  ladderNoFma := List.reduceOption [some (prog Asinh.ofAcosh Asinh.F64.P26.NoFma.acosh_p26NoFma),
    some (prog Asinh.ofAcosh Asinh.F64.P0.NoFma.acosh_p0NoFma),
    auto Asinh.ofAcoshCR NoFma.forAcoshCR Asinh.F64.CR.Inst.acosh_cr]
  work := [prog Asinh.ofAcoshCR Asinh.F64.CR.Gen.acosh_base2]
  workNoFma := [prog Asinh.ofAcosh Asinh.F64.P1.NoFma.acosh_p1NoFma]

def atanh : Fam where
  F := Asinh.atanh
  ladder := [
    prog Asinh.ofAtanh Asinh.F64.P26.Gen.atanh_p26,
    prog Asinh.ofAtanh Asinh.F64.P2.Gen.atanh_p2,
    prog Asinh.ofAtanh Asinh.F64.P0.Gen.atanh_p0,
    prog Asinh.ofAtanhCR Asinh.F64.CR.Gen.atanh_cr]
  -- vectors of AVX without FMA are faster on the base-2 kernel (docs/asinh.md)
  ladderNoFma := List.reduceOption [some (prog Asinh.ofAtanh Asinh.F64.P26.NoFma.atanh_p26NoFma),
    some (rungAt (.p 1) (prog Asinh.ofAtanh Asinh.F64.P0.NoFma.atanh_p0NoFma)
      (prog Asinh.ofAtanh Asinh.F64.P1.NoFma.atanh_p1NoFma)),
    some (rungAt (.p 0) (prog Asinh.ofAtanh Asinh.F64.P0.NoFma.atanh_p0NoFma)
      (prog Asinh.ofAtanh Asinh.F64.P0.NoFma.atanh_base2NoFma)),
    auto Asinh.ofAtanhCR NoFma.forAtanhCR Asinh.F64.CR.Inst.atanh_cr]
  ladderM4 := [
    prog Asinh.ofAtanh Asinh.F64.P26.Gen.atanh_p26,
    rungAt (.p 2) (prog Asinh.ofAtanh Asinh.F64.P0.Gen.atanh_p0)
      (prog Asinh.ofAtanh Asinh.F64.P2.Gen.atanh_p2),
    prog Asinh.ofAtanh Asinh.F64.P0.Gen.atanh_p0,
    prog Asinh.ofAtanhCR Asinh.F64.CR.Gen.atanh_cr]
  ladderNoFmaM4 := List.reduceOption [some (prog Asinh.ofAtanh Asinh.F64.P26.NoFma.atanh_p26NoFma),
    some (prog Asinh.ofAtanh Asinh.F64.P0.NoFma.atanh_p0NoFma),
    auto Asinh.ofAtanhCR NoFma.forAtanhCR Asinh.F64.CR.Inst.atanh_cr]
  work := [prog Asinh.ofAtanh Asinh.F64.P1.Inst.atanh_p1,
    prog Asinh.ofAtanhCR Asinh.F64.CR.Gen.atanh_ln,
    prog Asinh.ofAtanhCR Asinh.F64.CR.Gen.atanh_base2]

/-- Every family, in the order of the C. -/
def fams : List Fam :=
  [sinf, cosf, tanf, sinpif, cospif, tanpif, exp2f, expf, log2f, logf, hypotf, atanf, asinf, acosf,
   atan2f, sinhf, coshf, tanhf, asinhf, acoshf, atanhf, powf, pownf, powrf,
   sin, cos, tan, sinpi, cospi, tanpi, exp2, exp, log2, log, hypot, atan, asin, acos,
   atan2, sinh, cosh, tanh, asinh, acosh, atanh, pow, pown, powr,
   exp10f, exp10, exp2m1f, exp2m1,
   expm1f, expm1,
   exp10m1f, exp10m1,
   log10f, log10,
   log1pf, log1p,
   log2p1f, log2p1,
   log10p1f, log10p1,
   atanpif, asinpif, acospif, atan2pif, atanpi, asinpi, acospi, atan2pi,
   rootnf, rootn, compoundnf, compoundn,
   cbrtf, cbrt, rsqrtf, rsqrt,
   erff, erf, erfcf, erfc, tgammaf, tgamma, lgammaf, lgamma]

/-- The interval versions whose SPMD versions run another program than the scalar code. -/
def inSpmd : List InSpmd :=
  -- the scalar ones read a row of coefficients
  [⟨Tgamma.tgammafIn, Tgamma.F32.IN.Gen.full, "Mathri.Tgamma.F32.IN.Gen.certifiedFull", Tgamma.F32.IN.Gen.certifiedFull.sound⟩,
   ⟨Sin.sinfIn, Sin.F32.IN.Inst.fn, "Mathri.Sin.F32.IN.Inst.sinf_in", Sin.F32.IN.Inst.sinf_in.sound⟩,
   ⟨Cos.cosfIn, Cos.F32.IN.Inst.fn, "Mathri.Cos.F32.IN.Inst.cosf_in", Cos.F32.IN.Inst.cosf_in.sound⟩,
   ⟨Tan.tanfIn, Tan.F32.IN.Inst.fn, "Mathri.Tan.F32.IN.Inst.tanf_in", Tan.F32.IN.Inst.tanf_in.sound⟩,
   -- a vector evaluates every arm: one logarithm in place of two, a quotient in place of two table rows
   ⟨Asinh.asinhfIn, Asinh.F32.IN.Gen.asinhVFn, "Mathri.Asinh.F32.IN.Gen.asinhf_inV", Asinh.F32.IN.Gen.asinhf_inV.sound⟩,
   ⟨Asinh.atanhfIn, Asinh.F32.IN.Gen.atanhVFn, "Mathri.Asinh.F32.IN.Gen.atanhf_inV", Asinh.F32.IN.Gen.atanhf_inV.sound⟩,
   ⟨Pi.pi32In .sin, Pi.F32.IN.WideInst.sinFn, "Mathri.Pi.F32.IN.WideInst.sinpif_in", Pi.F32.IN.WideInst.sinpif_in.sound⟩,
   ⟨Pi.pi32In .cos, Pi.F32.IN.WideInst.cosFn, "Mathri.Pi.F32.IN.WideInst.cospif_in", Pi.F32.IN.WideInst.cospif_in.sound⟩,
   ⟨Pi.pi32In .tan, Pi.F32.IN.WideInst.tanFn, "Mathri.Pi.F32.IN.WideInst.tanpif_in", Pi.F32.IN.WideInst.tanpif_in.sound⟩,
   ⟨Log1p.log1pfIn, Log1p.F32.IN.Inst.fn, "Mathri.Log1p.F32.IN.Inst.certified", Log1p.F32.IN.Inst.certified.sound⟩,
   ⟨Atan.asinIn, Atan.F64.IN.Inst.asin_in.fn, "Mathri.Atan.F64.IN.Inst.asin_in", Atan.F64.IN.Inst.asin_in.sound⟩,
   ⟨Atan.acosIn, Atan.F64.IN.Inst.acos_in.fn, "Mathri.Atan.F64.IN.Inst.acos_in", Atan.F64.IN.Inst.acos_in.sound⟩]

/-- Every interval version, in the order of the C. -/
def inFams : List InFam :=
  [⟨Exp2.exp2fIn, Exp2.ofExp2fInCell Exp2.F32.IN.GenTab.certified Exp2.F32.IN.NoFma.certified⟩,
   ⟨Exp.expfIn, Exp.ofExpfInCell Exp.F32.IN.GenTab.certified Exp.F32.IN.NoFma.certified⟩,
   ⟨Exp10.exp10fIn, Exp10.ofExp10fInCell Exp10.F32.IN.Gen.certified Exp10.F32.IN.Gen.noFma⟩,
   ⟨Exp2m1.exp2m1fIn, Exp2m1.ofExp2m1fInCell Exp2m1.F32.IN.Gen.certified Exp2m1.F32.IN.Gen.noFma⟩,
   ⟨Exp10m1.exp10m1fIn,
     Exp10m1.ofExp10m1fInCell Exp10m1.F32.IN.Gen.certified Exp10m1.F32.IN.Gen.noFma⟩,
   ⟨Expm1.expm1fIn, Expm1.ofExpm1fInCell Expm1.F32.IN.Gen.certified Expm1.F32.IN.Gen.noFma⟩,
   ⟨Log2.log2fIn, Log2.ofLog2fInCell Log2.F32.IN.Gen.certified Log2.F32.IN.Gen.noFma⟩,
   ⟨Log.logfIn, Log.ofLogfInCell Log.F32.IN.Gen.certified Log.F32.IN.Gen.noFma⟩,
   ⟨Log10.log10fIn, Log10.ofLog10fInCell Log10.F32.IN.Gen.certified Log10.F32.IN.Gen.noFma⟩,
   ⟨Log10p1.log10p1fIn, Log10p1.ofLog10p1fInCell Log10p1.F32.IN.Gen.certified Log10p1.F32.IN.NoFma.certified⟩,
   ⟨Log1p.log1pfIn, Log1p.ofLog1pfInCell Log1p.F32.IN.Gen.certified Log1p.F32.IN.Inst.certified⟩,
   ⟨Log2p1.log2p1fIn, Log2p1.ofLog2p1fInCell Log2p1.F32.IN.Gen.certified Log2p1.F32.IN.NoFma.certified⟩,
   ⟨Sin.sinfIn, { Sin.ofSinfInCell Sin.F32.IN.RowInst.sinf_in with
     nf := some ⟨Sin.F32.IN.Inst.fn, "Mathri.Sin.F32.IN.Inst.sinf_in", Sin.F32.IN.Inst.sinf_in.sound⟩ }⟩,
   ⟨Cos.cosfIn, { Cos.ofCosfInCell Cos.F32.IN.RowInst.cosf_in with
     nf := some ⟨Cos.F32.IN.Inst.fn, "Mathri.Cos.F32.IN.Inst.cosf_in", Cos.F32.IN.Inst.cosf_in.sound⟩ }⟩,
   ⟨Tan.tanfIn, { Tan.ofTanfInCell Tan.F32.IN.RowInst.tanf_in with
     nf := some ⟨Tan.F32.IN.Inst.fn, "Mathri.Tan.F32.IN.Inst.tanf_in", Tan.F32.IN.Inst.tanf_in.sound⟩ }⟩,
   ⟨Pi.pi32In .sin, Pi.ofPi32In Pi.F32.IN.RowInst.sinpif_in Pi.F32.IN.WideInst.sinpif_inNoFma⟩,
   ⟨Pi.pi32In .cos, Pi.ofPi32In Pi.F32.IN.RowInst.cospif_in Pi.F32.IN.WideInst.cospif_inNoFma⟩,
   ⟨Pi.pi32In .tan, Pi.ofPi32In Pi.F32.IN.RowInst.tanpif_in Pi.F32.IN.WideInst.tanpif_inNoFma⟩,
   ⟨Hypot.hypotfIn, Hypot.ofHypotfIn Hypot.F32.IN.AnyGen.certified Hypot.F32.IN.AnyGen.certifiedNoFma⟩,
   ⟨Atan2.atan2fIn, Atan2.ofAtan2fIn Atan2.F32.IN.Row.certified Atan2.F32.IN.Gen.certified⟩,
   ⟨Atanpi.atan2pifIn,
     Atanpi.ofAtan2pifIn Atanpi.F32.IN.Atan2Row.certified Atanpi.F32.IN.Atan2Gen.certified⟩,
   ⟨Pow.powfIn, Pow.ofPowfIn Pow.F32.FastInst.powf_in Pow.F32.NoFma.powf_in⟩,
   ⟨Pow.pownfIn, Pow.ofPownfIn Pow.F32.FastInst.pownf_in Pow.F32.NoFma.pownf_in⟩,
   ⟨Rootn.rootnfIn, Rootn.ofRootnfIn Rootn.F32.FastInst.rootnf_in Rootn.F32.NoFma.rootnf_in⟩,
   ⟨Rootn.rootnIn, Rootn.ofRootnIn Rootn.F64.FsInst.rootn_in Rootn.F64.NoFma.rootn_in⟩,
   ⟨Compoundn.compoundnfIn, Compoundn.ofCompoundnfIn Compoundn.F32.FastInst.compoundnf_in
     Compoundn.F32.NoFma.compoundnf_in⟩,
   ⟨Compoundn.compoundnIn, Compoundn.ofCompoundnIn Compoundn.F64.FsInst.compoundn_in
     Compoundn.F64.NoFma.compoundn_in⟩,
   ⟨Pow.powrfIn, Pow.ofPowrfIn Pow.F32.FastInst.powrf_in Pow.F32.NoFma.powrf_in⟩,
   ⟨Pow.powIn, Pow.ofPowIn Pow.F64.IN.FsInst.pow_in Pow.F64.NoFma.pow_in⟩,
   ⟨Pow.pownIn, Pow.ofPownIn Pow.F64.IN.FsInst.pown_in Pow.F64.NoFma.pown_in⟩,
   ⟨Pow.powrIn, Pow.ofPowrIn Pow.F64.IN.FsInst.powr_in Pow.F64.NoFma.powr_in⟩,
   ⟨Atan.atanfIn, Atan.ofAtanfInCell Atan.F32.IN.Gen.certified⟩,
   ⟨Atan.asinfIn, Atan.ofAsinfIn Atan.F32.IN.AnyCr.asinFma (some Atan.F32.IN.AnyCr.asinNf)⟩,
   ⟨Atan.acosfIn, Atan.ofAcosfIn Atan.F32.IN.RowInst.acosf_in (some Atan.F32.IN.Inst.acosf_in)⟩,
   ⟨Sinh.sinhfIn, Sinh.ofSinhfInCell Sinh.F32.IN.GenSinh.certified Sinh.F32.IN.Inst.sinhf_in⟩,
   ⟨Sinh.coshfIn, Sinh.ofCoshfInCell Sinh.F32.IN.GenCosh.certified Sinh.F32.IN.Inst.coshf_in⟩,
   ⟨Sinh.tanhfIn, { Sinh.ofTanhfInCell Sinh.F32.IN.GenTanh.certified with
     nf := some ⟨Sinh.F32.IN.Inst.tanhf_in.fn, "Mathri.Sinh.F32.IN.Inst.tanhf_in", Sinh.F32.IN.Inst.tanhf_in.sound⟩ }⟩,
   ⟨Asinh.asinhfIn, Asinh.ofAsinhfInCell Asinh.F32.IN.Gen.asinhf_in Asinh.F32.IN.Inst.asinhf_in⟩,
   ⟨Asinh.acoshfIn, Asinh.ofAcoshfInCell Asinh.F32.IN.Gen.acoshf_in Asinh.F32.IN.Inst.acoshf_in⟩,
   ⟨Asinh.atanhfIn, Asinh.ofAtanhfInCell Asinh.F32.IN.Gen.atanhf_in Asinh.F32.IN.Inst.atanhf_in⟩,
   ⟨Atanpi.atanpifIn, Atanpi.ofAtanpifInCell Atanpi.F32.IN.RowInst.atanpif_in
     Atanpi.F32.IN.Gen.certified⟩,
   ⟨Atanpi.asinpifIn, Atanpi.ofAsinpifInCell Atanpi.F32.IN.RowInst.asinpif_in
     Atanpi.F32.IN.AsinGen.certified⟩,
   ⟨Atanpi.acospifIn, Atanpi.ofAcospifInCell Atanpi.F32.IN.RowInst.acospif_in
     Atanpi.F32.IN.NoFma.acospif_in⟩,
   ⟨Erf.erffIn, Erf.ofErffInCell Erf.F32.IN.Row.Gen.certified Erf.F32.IN.Row.Gen.noFma⟩,
   ⟨Erfc.erfcfIn, Erfc.ofErfcfInCell Erfc.F32.IN.Row.Gen.certified Erfc.F32.IN.Row.Gen.noFma⟩,
   ⟨Tgamma.tgammafIn, Tgamma.ofTgammafInCell Tgamma.F32.IN.Gen.certified Tgamma.F32.IN.Gen.noFma⟩,
   ⟨Lgamma.lgammafIn, Lgamma.ofLgammafInCell Lgamma.F32.IN.Gen.certified Lgamma.F32.IN.Gen.noFma⟩,
   ⟨Cbrt.cbrtfIn, Cbrt.ofCbrtfIn Cbrt.F32.IN.Gen.certified Cbrt.F32.IN.Gen.noFma⟩,
   ⟨Rsqrt.rsqrtfIn, Rsqrt.ofRsqrtfIn Rsqrt.F32.IN.Gen.certified⟩,
   ⟨Exp2.exp2In, Exp2.ofExp2In Exp2.F64.IN.Gen.certified Exp2.F64.IN.NoFma.certified⟩,
   ⟨Exp.expIn, Exp.ofExpIn Exp.F64.IN.Gen.certified Exp.F64.IN.NoFma.certified⟩,
   ⟨Log2.log2In, Log2.ofLog2In Log2.F64.IN.Gen.certified Log2.F64.IN.Gen.noFma⟩,
   ⟨Log.logIn, Log.ofLogIn Log.F64.IN.Gen.certified Log.F64.IN.Gen.noFma⟩,
   ⟨Sinh.coshIn, Sinh.ofCoshIn Sinh.F64.IN.GenCosh.certified Sinh.F64.IN.NoFma.GenCosh.certified⟩,
   ⟨Sinh.sinhIn, Sinh.ofSinhIn Sinh.F64.IN.GenSinh.certified Sinh.F64.IN.NoFma.GenSinh.certified⟩,
   ⟨Sinh.tanhIn, Sinh.ofTanhIn Sinh.F64.IN.GenTanh.certified Sinh.F64.IN.NoFma.GenTanh.certified⟩,
   ⟨Atan.acosIn, Atan.ofAcosIn Atan.F64.IN.NearInst.acos_in Atan.F64.IN.Inst.acos_inNoFma⟩,
   ⟨Atan.atanIn, Atan.ofAtanIn Atan.F64.IN.NearInst.atan_in Atan.F64.IN.Inst.atan_inNoFma⟩,
   ⟨Atan.asinIn, Atan.ofAsinIn Atan.F64.IN.NearInst.asin_in Atan.F64.IN.Inst.asin_inNoFma⟩,
   ⟨Atanpi.atanpiIn, Atanpi.ofAtanpiIn Atanpi.F64.IN.ZGen.atanpi_in
     Atanpi.F64.IN.Gen.atanpi_inNoFma⟩,
   ⟨Atanpi.asinpiIn, Atanpi.ofAsinpiIn Atanpi.F64.IN.AsinRowGen.asinpi_in
     Atanpi.F64.IN.AsinGen.asinpi_inNoFma⟩,
   ⟨Atanpi.acospiIn, Atanpi.ofAcospiIn Atanpi.F64.IN.AcosRowGen.acospi_in
     Atanpi.F64.IN.AcosGen.acospi_inNoFma⟩,
   ⟨Atanpi.atan2piIn,
     Atanpi.ofAtan2piIn Atanpi.F64.IN.Atan2Z.atan2pi_in Atanpi.F64.IN.Atan2Z.atan2pi_inNoFma⟩,
   ⟨Sin.sinIn, Sin.ofSinIn Sin.F64.IN.Gen.certified Sin.F64.IN.Gen.inNoFma⟩,
   ⟨Cos.cosIn, Cos.ofCosIn Cos.F64.IN.Gen.certified Cos.F64.IN.Gen.inNoFma⟩,
   ⟨Tan.tanIn, Tan.ofTanIn Tan.F64.IN.Gen.certified Tan.F64.IN.Gen.inNoFma⟩,
   ⟨Pi.pi64In .sin, Pi.ofPi64In Pi.F64.RowInst.sinpi_in Pi.F64.NoFma.RowInst.sinpi_in⟩,
   ⟨Pi.pi64In .cos, Pi.ofPi64In Pi.F64.RowInst.cospi_in Pi.F64.NoFma.RowInst.cospi_in⟩,
   ⟨Pi.pi64In .tan, Pi.ofPi64In Pi.F64.RowInst.tanpi_in Pi.F64.NoFma.RowInst.tanpi_in⟩,
   ⟨Hypot.hypotIn, Hypot.ofHypotIn Hypot.F64.IN.Gen.certified Hypot.F64.IN.Gen.inNoFma⟩,
   ⟨Asinh.asinhIn, Asinh.ofAsinhIn Asinh.F64.IN.Gen.asinh_in Asinh.F64.IN.NoFma.asinh_in⟩,
   ⟨Asinh.acoshIn, Asinh.ofAcoshIn Asinh.F64.IN.Gen.acosh_in Asinh.F64.IN.NoFma.acosh_in⟩,
   ⟨Asinh.atanhIn, Asinh.ofAtanhIn Asinh.F64.IN.Gen.atanh_in Asinh.F64.IN.NoFma.atanh_in⟩,
   ⟨Atan2.atan2In, Atan2.ofAtan2In Atan2.F64.IN.Z.atan2_in Atan2.F64.IN.Z.atan2_inNoFma⟩,
   ⟨Exp10.exp10In, Exp10.ofExp10In Exp10.F64.IN.Gen.certified Exp10.F64.IN.NoFma.certified⟩,
   ⟨Exp2m1.exp2m1In, Exp2m1.ofExp2m1In Exp2m1.F64.IN.Gen.certified Exp2m1.F64.IN.Gen.inNoFma⟩,
   ⟨Expm1.expm1In, Expm1.ofExpm1In Expm1.F64.IN.Gen.certified Expm1.F64.IN.Gen.inNoFma⟩,
   ⟨Exp10m1.exp10m1In,
     Exp10m1.ofExp10m1In Exp10m1.F64.IN.Gen.certified Exp10m1.F64.IN.Gen.inNoFma⟩,
   ⟨Log10.log10In, Log10.ofLog10In Log10.F64.IN.Gen.certified Log10.F64.IN.Gen.noFma⟩,
   ⟨Log1p.log1pIn, Log1p.ofLog1pIn Log1p.F64.IN.Gen.fast Log1p.F64.IN.NoFma.fast⟩,
   ⟨Log2p1.log2p1In, Log2p1.ofLog2p1In Log2p1.F64.IN.Gen.fast Log2p1.F64.IN.NoFma.fast⟩,
   ⟨Log10p1.log10p1In,
     Log10p1.ofLog10p1In Log10p1.F64.IN.Gen.fast Log10p1.F64.IN.NoFma.fast⟩,
   ⟨Cbrt.cbrtIn, Cbrt.ofCbrtIn Cbrt.F64.IN.Gen.cbrt_in Cbrt.F64.IN.Gen.cbrt_inNoFma⟩,
   ⟨Rsqrt.rsqrtIn, Rsqrt.ofRsqrtIn Rsqrt.F64.IN.Gen.rsqrt_in Rsqrt.F64.IN.Gen.rsqrt_inNoFma⟩,
   ⟨Erf.erfIn, Erf.ofErfIn Erf.F64.IN.Row.Gen.erf_in Erf.F64.IN.Row.NoFma.erf_inNoFma⟩,
   ⟨Erfc.erfcIn, Erfc.ofErfcIn Erfc.F64.IN.Row.Gen.erfc_in Erfc.F64.IN.Row.NoFma.erfc_inNoFma⟩,
   ⟨Tgamma.tgammaIn,
     Tgamma.ofTgammaIn Tgamma.F64.IN.Gen.tgamma_in Tgamma.F64.IN.Gen.tgamma_inNoFma⟩,
   ⟨Lgamma.lgammaIn,
     Lgamma.ofLgammaIn Lgamma.F64.IN.Gen.lgamma_in Lgamma.F64.IN.Gen.lgamma_inNoFma⟩]

/-- The families whose `mathri_<func>_cr` takes the directed rounding modes from a strict interval
version (`Mathri.Dir32`), in the order of the C. -/
def dirs32 : List Dir32 := []

/-- The families of two arguments whose `mathri_<func>_cr` takes the directed rounding modes from a
strict interval version (`Mathri.Dir32Of2`), in the order of the C. -/
def dirs32Of2 : List Dir32Of2 :=
  [⟨"hypotf", .mk Hypot.norm, fun _ _ => True, Hypot.hypotfIn,
     Hypot.ofHypotfIn Hypot.F32.IN.AnyGen.certified Hypot.F32.IN.AnyGen.certifiedNoFma,
     fun _ h x y hx hy _ => by rw [Erased.out_mk]; exact h.1 x y hx hy⟩,
   ⟨"atan2f", .mk Real.atan2R, fun vy vx => vy ≠ 0 ∧ vx ≠ 0, Atan2.atan2fIn,
     Atan2.ofAtan2fIn Atan2.F32.IN.Row.certified Atan2.F32.IN.Gen.certified,
     fun _ h y x hy hx hd => by rw [Erased.out_mk]; exact h.1 y x hy hx hd.1 hd.2⟩,
   ⟨"atan2pif", .mk Atanpi.atan2piR, fun vy vx => vy ≠ 0 ∧ vx ≠ 0, Atanpi.atan2pifIn,
     Atanpi.ofAtan2pifIn Atanpi.F32.IN.Atan2Row.certified Atanpi.F32.IN.Atan2Gen.certified,
     fun _ h y x hy hx hd => by rw [Erased.out_mk]; exact h.1 y x hy hx hd.1 hd.2⟩,
   ⟨"powf", .mk Pow.powR, fun vx vy => vx ≠ 0 ∧ (0 < vx ∨ Pow.IsInt vy), Pow.powfIn,
     Pow.ofPowfIn Pow.F32.FastInst.powf_in Pow.F32.NoFma.powf_in,
     fun _ h x y hx hy hd => by rw [Erased.out_mk]; exact h.1 x y ⟨hx, hy, hd.1, hd.2⟩⟩,
   ⟨"powrf", .mk Pow.powR, fun vx _ => 0 < vx, Pow.powrfIn,
     Pow.ofPowrfIn Pow.F32.FastInst.powrf_in Pow.F32.NoFma.powrf_in,
     fun _ h x y hx hy hd => by rw [Erased.out_mk]; exact h.1 x y ⟨hx, hy, hd⟩⟩]

/-- The binary32 families of a float and an integer whose `mathri_<func>_cr` takes the directed
rounding modes from a strict interval version (`Mathri.Dir32N`), in the order of the C. -/
def dirs32N : List Dir32N :=
  [⟨"pownf", .mk fun x n => x ^ n, fun vx _ => vx ≠ 0, Pow.pownfIn,
     Pow.ofPownfIn Pow.F32.FastInst.pownf_in Pow.F32.NoFma.pownf_in,
     fun _ h x n hx hd => by rw [Erased.out_mk]; exact h.1 x n hx hd⟩,
   ⟨"rootnf", .mk Rootn.rootR, fun vx N => vx ≠ 0 ∧ N ≠ 0 ∧ (0 < vx ∨ N % 2 = 1), Rootn.rootnfIn,
     Rootn.ofRootnfIn Rootn.F32.FastInst.rootnf_in Rootn.F32.NoFma.rootnf_in,
     fun _ h x n hx hd => by
       rw [Erased.out_mk]
       exact h.1 x n ⟨hx, hd.1, fun e => hd.2.1 (by rw [e]; rfl), hd.2.2⟩⟩,
   ⟨"compoundnf", .mk fun x n => (1 + x) ^ n, fun vx N => -1 < vx ∧ vx ≠ 0 ∧ N ≠ 0,
     Compoundn.compoundnfIn,
     Compoundn.ofCompoundnfIn Compoundn.F32.FastInst.compoundnf_in Compoundn.F32.NoFma.compoundnf_in,
     fun _ h x n hx hd => by
       rw [Erased.out_mk]
       exact h.1 x n ⟨hx, hd.1, hd.2.1, fun e => hd.2.2 (by rw [e]; rfl)⟩⟩]

/-- The binary64 families whose `mathri_<func>_cr` takes the directed rounding modes from a strict
interval version (`Mathri.Dir64`), in the order of the C. -/
def dirs64 : List Dir64 :=
  [⟨"sin", .mk Real.sin, fun _ => True, Sin.sinIn,
     Sin.ofSinIn Sin.F64.IN.Gen.certified Sin.F64.IN.Gen.inNoFma,
     fun _ h x hx _ => by rw [Erased.out_mk]; exact h.1 x hx⟩,
   ⟨"cos", .mk Real.cos, fun _ => True, Cos.cosIn,
     Cos.ofCosIn Cos.F64.IN.Gen.certified Cos.F64.IN.Gen.inNoFma,
     fun _ h x hx _ => by rw [Erased.out_mk]; exact h.1 x hx⟩,
   ⟨"tan", .mk Real.tan, fun _ => True, Tan.tanIn,
     Tan.ofTanIn Tan.F64.IN.Gen.certified Tan.F64.IN.Gen.inNoFma,
     fun _ h x hx _ => by rw [Erased.out_mk]; exact h.1 x hx⟩,
   ⟨"sinpi", .mk fun x => Real.sin (Real.pi * x), (¬ TMD.pifSpecial .sin ·), Pi.pi64In .sin,
     Pi.ofPi64In Pi.F64.RowInst.sinpi_in Pi.F64.NoFma.RowInst.sinpi_in,
     fun _ h x hx hd => by rw [Erased.out_mk]; exact h.1 x hx fun n e => hd ⟨n, e⟩⟩,
   ⟨"cospi", .mk fun x => Real.cos (Real.pi * x), (¬ TMD.pifSpecial .cos ·), Pi.pi64In .cos,
     Pi.ofPi64In Pi.F64.RowInst.cospi_in Pi.F64.NoFma.RowInst.cospi_in,
     fun _ h x hx hd => by rw [Erased.out_mk]; exact h.1 x hx fun n e => hd ⟨n, e⟩⟩,
   ⟨"tanpi", .mk fun x => Real.tan (Real.pi * x), (¬ TMD.pifSpecial .tan ·), Pi.pi64In .tan,
     Pi.ofPi64In Pi.F64.RowInst.tanpi_in Pi.F64.NoFma.RowInst.tanpi_in,
     fun _ h x hx hd => by rw [Erased.out_mk]; exact h.1 x hx fun n e => hd ⟨n, e⟩⟩,
   ⟨"exp2", .mk fun x => (2 : ℝ) ^ x, fun _ => True, Exp2.exp2In,
     Exp2.ofExp2In Exp2.F64.IN.Gen.certified Exp2.F64.IN.NoFma.certified,
     fun _ h x hx _ => by rw [Erased.out_mk]; exact h.1 x hx⟩,
   ⟨"exp", .mk Real.exp, fun _ => True, Exp.expIn,
     Exp.ofExpIn Exp.F64.IN.Gen.certified Exp.F64.IN.NoFma.certified,
     fun _ h x hx _ => by rw [Erased.out_mk]; exact h.1 x hx⟩,
   ⟨"log2", .mk (Real.logb 2), (0 < ·), Log2.log2In,
     Log2.ofLog2In Log2.F64.IN.Gen.certified Log2.F64.IN.Gen.noFma,
     fun _ h x hx hd => by rw [Erased.out_mk]; exact h.1 x hx hd⟩,
   ⟨"log", .mk Real.log, (0 < ·), Log.logIn,
     Log.ofLogIn Log.F64.IN.Gen.certified Log.F64.IN.Gen.noFma,
     fun _ h x hx hd => by rw [Erased.out_mk]; exact h.1 x hx hd⟩,
   ⟨"atan", .mk Real.arctan, fun _ => True, Atan.atanIn,
     Atan.ofAtanIn Atan.F64.IN.NearInst.atan_in Atan.F64.IN.Inst.atan_inNoFma,
     fun _ h x hx _ => by rw [Erased.out_mk]; exact h.1 x hx⟩,
   ⟨"asin", .mk Real.arcsin, (|·| ≤ 1), Atan.asinIn,
     Atan.ofAsinIn Atan.F64.IN.NearInst.asin_in Atan.F64.IN.Inst.asin_inNoFma,
     fun _ h x hx hd => by rw [Erased.out_mk]; exact h.1 x hx hd⟩,
   ⟨"acos", .mk Real.arccos, (|·| ≤ 1), Atan.acosIn,
     Atan.ofAcosIn Atan.F64.IN.NearInst.acos_in Atan.F64.IN.Inst.acos_inNoFma,
     fun _ h x hx hd => by rw [Erased.out_mk]; exact h.1 x hx hd⟩,
   ⟨"atanpi", .mk Atanpi.atanpiR, fun _ => True, Atanpi.atanpiIn,
     Atanpi.ofAtanpiIn Atanpi.F64.IN.ZGen.atanpi_in Atanpi.F64.IN.Gen.atanpi_inNoFma,
     fun _ h x hx _ => by rw [Erased.out_mk]; exact h.1 x hx⟩,
   ⟨"asinpi", .mk Atanpi.asinpiR, (|·| ≤ 1), Atanpi.asinpiIn,
     Atanpi.ofAsinpiIn Atanpi.F64.IN.AsinRowGen.asinpi_in Atanpi.F64.IN.AsinGen.asinpi_inNoFma,
     fun _ h x hx hd => by rw [Erased.out_mk]; exact h.1 x hx hd⟩,
   ⟨"acospi", .mk Atanpi.acospiR, (|·| ≤ 1), Atanpi.acospiIn,
     Atanpi.ofAcospiIn Atanpi.F64.IN.AcosRowGen.acospi_in Atanpi.F64.IN.AcosGen.acospi_inNoFma,
     fun _ h x hx hd => by rw [Erased.out_mk]; exact h.1 x hx hd⟩,
   ⟨"sinh", .mk Real.sinh, (|Real.sinh ·| < 2 ^ 1024), Sinh.sinhIn,
     Sinh.ofSinhIn Sinh.F64.IN.GenSinh.certified Sinh.F64.IN.NoFma.GenSinh.certified,
     fun _ h x hx _ => by rw [Erased.out_mk]; exact h.1 x hx⟩,
   ⟨"cosh", .mk Real.cosh, (Real.cosh · < 2 ^ 1024), Sinh.coshIn,
     Sinh.ofCoshIn Sinh.F64.IN.GenCosh.certified Sinh.F64.IN.NoFma.GenCosh.certified,
     fun _ h x hx _ => by rw [Erased.out_mk]; exact h.1 x hx⟩,
   ⟨"tanh", .mk Real.tanh, fun _ => True, Sinh.tanhIn,
     Sinh.ofTanhIn Sinh.F64.IN.GenTanh.certified Sinh.F64.IN.NoFma.GenTanh.certified,
     fun _ h x hx _ => by rw [Erased.out_mk]; exact h.1 x hx⟩,
   ⟨"asinh", .mk Real.arsinh, fun _ => True, Asinh.asinhIn,
     Asinh.ofAsinhIn Asinh.F64.IN.Gen.asinh_in Asinh.F64.IN.NoFma.asinh_in,
     fun _ h x hx _ => by rw [Erased.out_mk]; exact h.1 x hx⟩,
   ⟨"acosh", .mk Real.arcosh, (1 ≤ ·), Asinh.acoshIn,
     Asinh.ofAcoshIn Asinh.F64.IN.Gen.acosh_in Asinh.F64.IN.NoFma.acosh_in,
     fun _ h x hx hd => by rw [Erased.out_mk]; exact h.1 x hx hd⟩,
   ⟨"atanh", .mk Real.artanh, (|·| < 1), Asinh.atanhIn,
     Asinh.ofAtanhIn Asinh.F64.IN.Gen.atanh_in Asinh.F64.IN.NoFma.atanh_in,
     fun _ h x hx hd => by rw [Erased.out_mk]; exact h.1 x hx hd⟩,
   ⟨"exp10", .mk fun x => (10 : ℝ) ^ x, fun _ => True, Exp10.exp10In,
     Exp10.ofExp10In Exp10.F64.IN.Gen.certified Exp10.F64.IN.NoFma.certified,
     fun _ h x hx _ => by rw [Erased.out_mk]; exact h.1 x hx⟩,
   ⟨"exp2m1", .mk fun x => (2 : ℝ) ^ x - 1, fun _ => True, Exp2m1.exp2m1In,
     Exp2m1.ofExp2m1In Exp2m1.F64.IN.Gen.certified Exp2m1.F64.IN.Gen.inNoFma,
     fun _ h x hx _ => by rw [Erased.out_mk]; exact h.1 x hx⟩,
   ⟨"expm1", .mk fun x => Real.exp x - 1, fun _ => True, Expm1.expm1In,
     Expm1.ofExpm1In Expm1.F64.IN.Gen.certified Expm1.F64.IN.Gen.inNoFma,
     fun _ h x hx _ => by rw [Erased.out_mk]; exact h.1 x hx⟩,
   ⟨"exp10m1", .mk fun x => (10 : ℝ) ^ x - 1, fun _ => True, Exp10m1.exp10m1In,
     Exp10m1.ofExp10m1In Exp10m1.F64.IN.Gen.certified Exp10m1.F64.IN.Gen.inNoFma,
     fun _ h x hx _ => by rw [Erased.out_mk]; exact h.1 x hx⟩,
   ⟨"log10", .mk (Real.logb 10), (0 < ·), Log10.log10In,
     Log10.ofLog10In Log10.F64.IN.Gen.certified Log10.F64.IN.Gen.noFma,
     fun _ h x hx hd => by rw [Erased.out_mk]; exact h.1 x hx hd⟩,
   ⟨"log1p", .mk (fun v => Real.log (1 + v)), (-1 < ·), Log1p.log1pIn,
     Log1p.ofLog1pIn Log1p.F64.IN.Gen.fast Log1p.F64.IN.NoFma.fast,
     fun _ h x hx hd => by rw [Erased.out_mk]; exact h.1 x hx hd⟩,
   ⟨"log2p1", .mk Log2p1.log2p1R, (-1 < ·), Log2p1.log2p1In,
     Log2p1.ofLog2p1In Log2p1.F64.IN.Gen.fast Log2p1.F64.IN.NoFma.fast,
     fun _ h x hx hd => by rw [Erased.out_mk]; exact Log2p1.log2p1In_strict h hx hd⟩,
   ⟨"log10p1", .mk Log10p1.l10p1, (-1 < ·), Log10p1.log10p1In,
     Log10p1.ofLog10p1In Log10p1.F64.IN.Gen.fast Log10p1.F64.IN.NoFma.fast,
     fun _ h x hx hd => by rw [Erased.out_mk]; exact h.1 x hx hd⟩,
   ⟨"tgamma", .mk Real.Gamma, Tgamma.Reg, Tgamma.tgammaIn,
     Tgamma.ofTgammaIn Tgamma.F64.IN.Gen.tgamma_in Tgamma.F64.IN.Gen.tgamma_inNoFma,
     fun _ h x hx hd => by rw [Erased.out_mk]; exact h.1 x hx hd⟩,
   ⟨"lgamma", .mk Lgamma.lgam, Tgamma.Reg, Lgamma.lgammaIn,
     Lgamma.ofLgammaIn Lgamma.F64.IN.Gen.lgamma_in Lgamma.F64.IN.Gen.lgamma_inNoFma,
     fun _ h x hx hd => by rw [Erased.out_mk]; exact h.1 x hx hd⟩]

/-- Fast paths of the directed roundings of `dirs64` entries, run in the caller's mode before the
interval version (`Mathri.AltDir64`), in the order of the C. -/
def altDirs64 : List AltDir64 :=
  [Exp.F64.AnyMode.Dir.altDir, Exp2.F64.AnyMode.Dir.altDir, Exp10.F64.AnyMode.Dir.altDir,
    Sin.F64.AnyMode.Inst.altDir, Cos.F64.AnyMode.Inst.altDir, Tan.F64.AnyMode.Inst.altDir,
    Pi.F64.AnyMode.RowInst.sinpiDir, Pi.F64.AnyMode.RowInst.cospiDir, Pi.F64.AnyMode.TauInst.tanpiDir,
    Log.F64.AnyMode.CrInst.logAltDir, Log2.F64.AnyMode.CrInst.log2AltDir,
    Log10.F64.AnyMode.CrInst.log10AltDir, Log1p.F64.AnyMode.CrInst.altDir,
    Log2p1.F64.AnyMode.CrInst.altDir, Log10p1.F64.AnyMode.CrInst.altDir,
    Atan.F64.AnyMode.Inst.atanDir, Atan.F64.AnyMode.Inst.asinDir, Atan.F64.AnyMode.Inst.acosDir,
    Asinh.F64.AnyMode.OneDivInst.asinh_cr, Asinh.F64.AnyMode.OneDivInst.acosh_cr,
    Asinh.F64.AnyMode.OneDivInst.atanh_cr, Expm1.F64.AnyMode.WideInst.altDir,
    Exp2m1.F64.AnyMode.WideInst.altDir, Exp10m1.F64.AnyMode.WideInst.altDir,
    Sinh.F64.AnyMode.HypDdInst.sinh_cr, Sinh.F64.AnyMode.HypDdInst.cosh_cr,
    Sinh.F64.AnyMode.TanhDdInst.tanh_cr,
    Atanpi.F64.AnyMode.Inst.atanpiDir, Atanpi.F64.AnyMode.RowInst.asinpiDir,
    Atanpi.F64.AnyMode.RowInst.acospiDir]

/-- The binary64 families of two arguments whose `mathri_<func>_cr` takes the directed rounding
modes from a strict interval version (`Mathri.Dir64Of2`), in the order of the C. -/
def dirs64Of2 : List Dir64Of2 :=
  [⟨"hypot", .mk Hypot.norm, fun _ _ => True, Hypot.hypotIn,
     Hypot.ofHypotIn Hypot.F64.IN.Gen.certified Hypot.F64.IN.Gen.inNoFma,
     fun _ h x y hx hy _ => by rw [Erased.out_mk]; exact h.1 x y hx hy⟩,
   ⟨"atan2", .mk Real.atan2R, fun vy vx => vy ≠ 0 ∧ vx ≠ 0, Atan2.atan2In,
     Atan2.ofAtan2In Atan2.F64.IN.Z.atan2_in Atan2.F64.IN.Z.atan2_inNoFma,
     fun _ h y x hy hx hd => by rw [Erased.out_mk]; exact h.1 y x hy hx hd.1 hd.2⟩,
   ⟨"atan2pi", .mk Atanpi.atan2piR, fun vy vx => vy ≠ 0 ∧ vx ≠ 0, Atanpi.atan2piIn,
     Atanpi.ofAtan2piIn Atanpi.F64.IN.Atan2Z.atan2pi_in Atanpi.F64.IN.Atan2Z.atan2pi_inNoFma,
     fun _ h y x hy hx hd => by rw [Erased.out_mk]; exact h.1 y x hy hx hd.1 hd.2⟩]

/-- The binary64 families of two arguments whose `mathri_<func>_cr` takes the directed rounding
modes from a strict interval version that may fail (`Mathri.Dir64Of2F`), in the order of the C:
`pow` and `powr` where `|y| ≤ 2^53` and `y` is not an integer from `-180` to `13113`, where a run that
returns is correctly rounded and a run that cannot decide aborts in `mathri_fail`. -/
def dirs64Of2F : List Dir64Of2F :=
  [⟨"pow", .mk Pow.powR, fun vx vy => vx ≠ 0 ∧ (0 < vx ∨ Pow.IsInt vy), Pow.powIn,
     Pow.ofPowIn Pow.F64.IN.FsInst.pow_in Pow.F64.NoFma.pow_in,
     fun _ h x y hx hy hd hf => by rw [Erased.out_mk]; exact h.1 x y ⟨hx, hy, hd.1, hd.2⟩ hf⟩,
   ⟨"powr", .mk Pow.powR, fun vx _ => 0 < vx, Pow.powrIn,
     Pow.ofPowrIn Pow.F64.IN.FsInst.powr_in Pow.F64.NoFma.powr_in,
     fun _ h x y hx hy hd hf => by rw [Erased.out_mk]; exact h.1 x y ⟨hx, hy, hd⟩ hf⟩]

/-- The binary64 families of a float and an integer whose `mathri_<func>_cr` takes the directed
rounding modes from a strict interval version that may fail (`Mathri.Dir64N`), in the order of the
C: `pown` for `n` from `-2^53` to `-181` or from `13114` to `2^53`, `rootn` for `n` outside `-4` to
`4` and `compoundn` outside its `CompoundnNF64`, where a run that returns is correctly rounded and a
run that cannot decide aborts in `mathri_fail`. -/
def dirs64N : List Dir64N :=
  [⟨"pown", .mk fun x n => x ^ n, fun vx _ => vx ≠ 0, Pow.pownIn,
     Pow.ofPownIn Pow.F64.IN.FsInst.pown_in Pow.F64.NoFma.pown_in,
     fun _ h x n hx hd hf => by rw [Erased.out_mk]; exact h.1 x n hx hd hf⟩,
   ⟨"rootn", .mk Rootn.rootR, fun vx N => vx ≠ 0 ∧ N ≠ 0 ∧ (0 < vx ∨ N % 2 = 1), Rootn.rootnIn,
     Rootn.ofRootnIn Rootn.F64.FsInst.rootn_in Rootn.F64.NoFma.rootn_in,
     fun _ h x n hx hd hf => by
       rw [Erased.out_mk]
       exact h.1 x n ⟨hx, hd.1, fun e => hd.2.1 (by rw [e]; rfl), hd.2.2⟩ hf⟩,
   ⟨"compoundn", .mk fun x n => (1 + x) ^ n, fun vx N => -1 < vx ∧ vx ≠ 0 ∧ N ≠ 0,
     Compoundn.compoundnIn,
     Compoundn.ofCompoundnIn Compoundn.F64.FsInst.compoundn_in
       Compoundn.F64.NoFma.compoundn_in,
     fun _ h x n hx hd hf => by
       rw [Erased.out_mk]
       exact h.1 x n ⟨hx, hd.1, hd.2.1, fun e => hd.2.2 (by rw [e]; rfl)⟩ hf⟩]

/-- `mathri_atanf_p0_any`, a work version. -/
def atanfAny : AnyMode32 :=
  Atan.anyAtanf Atan.F32.P0.Work.atanf_p0w Atan.F32.P0.Work.atanf_p0w_any
    "Mathri.Atan.F32.P0.Work.atanf_p0w_any"

/-- The FMA-free `mathri_atanf_p0` keeps its promise in every rounding mode:
`mathri_atanf_p0_dir` outside round-to-nearest. -/
theorem atanf_p0_nf_any (m : IR.Mode) :
    Atan.AtanSpec32
      (Atan.F32.P0.NoFma.atanf_p0.fn.runAlt Atan.F32.P0.DirInst.atanf_p0.fn m) 0 :=
  Atan.atanf_alt Atan.F32.P0.NoFma.atanf_p0 Atan.F32.P0.DirInst.atanf_p0
    Atan.F32.P0.DirInst.any (by decide) m

/-- The FMA-free `mathri_atanf_p13` keeps its promise in every rounding mode:
`mathri_atanf_p0_dir` outside round-to-nearest. -/
theorem atanf_p13_nf_any (m : IR.Mode) :
    Atan.AtanSpec32
      (Atan.F32.P13.NoFma.atanf_p13.fn.runAlt Atan.F32.P0.DirInst.atanf_p0.fn m) 13 :=
  Atan.atanf_alt Atan.F32.P13.NoFma.atanf_p13 Atan.F32.P0.DirInst.atanf_p0
    Atan.F32.P0.DirInst.any (by decide) m

/-- The program run outside round-to-nearest by `mathri_asinf_p0`. -/
def asinfAny : AnyMode32 :=
  Atan.anyAsinf Atan.F32.Inst.asinf_p0w Atan.F32.Inst.asinf_p0w_any
    "Mathri.Atan.F32.Inst.asinf_p0w_any"

/-- The program run outside round-to-nearest by `mathri_acosf_p0`. -/
def acosfAny : AnyMode32 :=
  Atan.anyAcosf Atan.F32.Inst.acosf_p0w Atan.F32.Inst.acosf_p0w_any
    "Mathri.Atan.F32.Inst.acosf_p0w_any"

/-- The correctly rounded binary32 programs that round in every mode themselves
(`Mathri.CRMode32`): printed without the rounding-mode guard and without a cold path. -/
def crModes32 : List CRMode32 :=
  [⟨Pi.pi32 .sin, .mk fun x => Real.sin (Real.pi * x), (¬ TMD.pifSpecial .sin ·),
     Pi.ofPi32 Pi.F32.CR.CellInst.sinpif_cr, rfl, fun {m} _ x hx hd _ => by
       rw [Erased.out_mk]; exact (Pi.F32.CR.CellInst.sinpif_spec m).1 x hx fun n e => hd ⟨n, e⟩,
     "Mathri.Pi.F32.CR.CellInst.sinpif_spec"⟩,
   ⟨Pi.pi32 .cos, .mk fun x => Real.cos (Real.pi * x), (¬ TMD.pifSpecial .cos ·),
     Pi.ofPi32 Pi.F32.CR.CellInst.cospif_cr, rfl, fun {m} _ x hx hd _ => by
       rw [Erased.out_mk]; exact (Pi.F32.CR.CellInst.cospif_spec m).1 x hx fun n e => hd ⟨n, e⟩,
     "Mathri.Pi.F32.CR.CellInst.cospif_spec"⟩,
   ⟨Pi.pi32 .tan, .mk fun x => Real.tan (Real.pi * x), (¬ TMD.pifSpecial .tan ·),
     Pi.ofPi32 Pi.F32.CR.CellInst.tanpif_cr, rfl, fun {m} _ x hx hd _ => by
       rw [Erased.out_mk]; exact (Pi.F32.CR.CellInst.tanpif_spec m).1 x hx fun n e => hd ⟨n, e⟩,
     "Mathri.Pi.F32.CR.CellInst.tanpif_spec"⟩,
   ⟨Exp2.exp2f, .mk fun x => 2 ^ x, fun _ => True, Exp2.ofExp2fCR Exp2.F32.QuickInst.cr, rfl,
     fun {m} _ x hx _ _ => by rw [Erased.out_mk]; exact (Exp2.F32.QuickInst.cr_spec m).1 x hx,
     "Mathri.Exp2.F32.QuickInst.cr_spec"⟩,
   ⟨Exp2.exp2f, .mk fun x => 2 ^ x, fun _ => True, Exp2.ofExp2fCR Exp2.F32.QuickInst.crNoFma, rfl,
     fun {m} _ x hx _ _ => by rw [Erased.out_mk]; exact (Exp2.F32.QuickInst.crNoFma_spec m).1 x hx,
     "Mathri.Exp2.F32.QuickInst.crNoFma_spec"⟩,
   ⟨Exp.expf, .mk Real.exp, fun _ => True, Exp.ofExpfCR Exp.F32.QuickInst.crNoFma, rfl,
     fun {m} _ x hx _ _ => by rw [Erased.out_mk]; exact (Exp.F32.QuickInst.crNoFma_spec m).1 x hx,
     "Mathri.Exp.F32.QuickInst.crNoFma_spec"⟩,
   ⟨Exp10.exp10f, .mk fun x => (10 : ℝ) ^ x, fun _ => True, Exp10.ofExp10fCR Exp10.F32.QuickInst.crNoFma,
     rfl, fun {m} _ x hx _ _ => by rw [Erased.out_mk]; exact (Exp10.F32.QuickInst.crNoFma_spec m).1 x hx,
     "Mathri.Exp10.F32.QuickInst.crNoFma_spec"⟩,
   ⟨Exp2.exp2f, .mk fun x => 2 ^ x, fun _ => True, Exp2.ofExp2fCR Exp2.F32.CR.GenTab.prev, rfl,
     fun {m} _ x hx _ _ => by rw [Erased.out_mk]; exact (Exp2.F32.CR.GenTab.prev_spec m).1 x hx,
     "Mathri.Exp2.F32.CR.GenFma.spec"⟩,
   ⟨Exp.expf, .mk Real.exp, fun _ => True, Exp.ofExpfCR Exp.F32.QuickInst.cr, rfl,
     fun {m} _ x hx _ _ => by rw [Erased.out_mk]; exact (Exp.F32.QuickInst.cr_spec m).1 x hx,
     "Mathri.Exp.F32.QuickInst.cr_spec"⟩,
   ⟨Exp.expf, .mk Real.exp, fun _ => True, Exp.ofExpfCR Exp.F32.CR.GenTab.prev, rfl,
     fun {m} _ x hx _ _ => by rw [Erased.out_mk]; exact (Exp.F32.CR.GenTab.prev_spec m).1 x hx,
     "Mathri.Exp.F32.CR.GenFma.spec"⟩,
   ⟨Log2.log2f, .mk fun x => Real.logb 2 x, fun x => 0 < x,
     Log2.ofLog2fCR Log2.F32.CR.LK.Gen.cr, rfl, fun {m} _ x hx hd _ => by
       rw [Erased.out_mk]; exact (Log2.F32.CR.LK.Gen.spec m).1 x hx hd,
     "Mathri.Log2.F32.CR.LK.Gen.spec"⟩,
   ⟨Log.logf, .mk fun x => Real.log x, fun x => 0 < x, Log.ofLogfCR Log.F32.CR.LK.Gen.cr,
     rfl, fun {m} _ x hx hd _ => by
       rw [Erased.out_mk]; exact (Log.F32.CR.LK.Gen.spec m).1 x hx hd,
     "Mathri.Log.F32.CR.LK.Gen.spec"⟩,
   ⟨Atan.atanf, .mk Real.arctan, fun _ => True, Atan.ofAtanfCR Atan.F32.CR.Row.Gen.cr, rfl,
     fun {m} _ x hx _ h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Atan.F32.CR.Row.Gen.spec m).1 x hx fun e => h0 (by rw [e, Real.arctan_zero]),
     "Mathri.Atan.F32.CR.Row.Gen.spec"⟩,
   ⟨Atanpi.atanpif, .mk Atanpi.atanpiR, fun _ => True, Atanpi.ofAtanpifCR Atanpi.F32.CR.Row.Gen.cr,
     rfl,
     fun {m} _ x hx _ h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Atanpi.F32.CR.Row.Gen.spec m).1 x hx fun e => h0 (by rw [e]; simp [Atanpi.atanpiR]),
     "Mathri.Atanpi.F32.CR.Row.Gen.spec"⟩,
   ⟨Atanpi.asinpif, .mk Atanpi.asinpiR, fun v => |v| ≤ 1, Atanpi.ofAsinpifCR
     Atanpi.F32.CR.ArcRow.AsinGen.cr,
     rfl, fun {m} _ x hx hd h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Atanpi.F32.CR.ArcRow.AsinGen.spec m).1 x hx hd fun e => h0
         (by rw [e]; simp [Atanpi.asinpiR]),
     "Mathri.Atanpi.F32.CR.ArcRow.AsinGen.spec"⟩,
   ⟨Atanpi.acospif, .mk Atanpi.acospiR, fun v => |v| ≤ 1, Atanpi.ofAcospifCR
     Atanpi.F32.CR.ArcRow.AcosGen.cr,
     rfl, fun {m} _ x hx hd _ => by
       rw [Erased.out_mk]; exact (Atanpi.F32.CR.ArcRow.AcosGen.spec m).1 x hx hd,
     "Mathri.Atanpi.F32.CR.ArcRow.AcosGen.spec"⟩,
   ⟨Cbrt.cbrtf, .mk Real.cbrt, fun _ => True, Cbrt.ofCbrtfCR Cbrt.F32.CR.Gen.cr, rfl,
     fun {m} _ x hx _ h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Cbrt.F32.CR.Gen.spec m).1 x hx fun e => h0 (by rw [e, Real.cbrt_zero]),
     "Mathri.Cbrt.F32.CR.Gen.spec"⟩,
   ⟨Rsqrt.rsqrtf, .mk Rsqrt.rsqrtR, fun v => 0 < v, Rsqrt.ofRsqrtfCR Rsqrt.F32.CR.Gen.cr, rfl,
     fun {m} _ x _ hd _ => by
       rw [Erased.out_mk]; exact (Rsqrt.F32.CR.Gen.spec m).1 x ‹_› hd,
     "Mathri.Rsqrt.F32.CR.Gen.spec"⟩,
   ⟨Atan.asinf, .mk Real.arcsin, fun v => |v| ≤ 1, Atan.ofAsinfCR Atan.F32.CR.ArcRow.AsinGen.cr,
     rfl,
     fun {m} _ x hx hd h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Atan.F32.CR.ArcRow.AsinGen.spec m).1 x hx hd fun e => h0
         (by rw [e, Real.arcsin_zero]),
     "Mathri.Atan.F32.CR.ArcRow.AsinGen.spec"⟩,
   ⟨Atan.acosf, .mk Real.arccos, fun v => |v| ≤ 1, Atan.ofAcosfCR Atan.F32.CR.ArcRow.AcosGen.cr,
     rfl,
     fun {m} _ x hx hd _ => by
       rw [Erased.out_mk]; exact (Atan.F32.CR.ArcRow.AcosGen.spec m).1 x hx hd,
     "Mathri.Atan.F32.CR.ArcRow.AcosGen.spec"⟩,
   ⟨Pi.pi32 .sin, .mk fun x => Real.sin (Real.pi * x), (¬ TMD.pifSpecial .sin ·),
     Pi.ofPi32 Pi.F32.CR.RowInst.sinpif_cr, rfl, fun {m} _ x hx hd _ => by
       rw [Erased.out_mk]; exact (Pi.F32.CR.RowInst.sinpif_spec m).1 x hx fun n e => hd ⟨n, e⟩,
     "Mathri.Pi.F32.CR.RowInst.sinpif_spec"⟩,
   ⟨Pi.pi32 .cos, .mk fun x => Real.cos (Real.pi * x), (¬ TMD.pifSpecial .cos ·),
     Pi.ofPi32 Pi.F32.CR.RowInst.cospif_cr, rfl, fun {m} _ x hx hd _ => by
       rw [Erased.out_mk]; exact (Pi.F32.CR.RowInst.cospif_spec m).1 x hx fun n e => hd ⟨n, e⟩,
     "Mathri.Pi.F32.CR.RowInst.cospif_spec"⟩,
   ⟨Pi.pi32 .tan, .mk fun x => Real.tan (Real.pi * x), (¬ TMD.pifSpecial .tan ·),
     Pi.ofPi32 Pi.F32.CR.TanRowInst.tanpif_cr, rfl, fun {m} _ x hx hd _ => by
       rw [Erased.out_mk]; exact (Pi.F32.CR.TanRowInst.tanpif_spec m).1 x hx fun n e => hd ⟨n, e⟩,
     "Mathri.Pi.F32.CR.TanRowInst.tanpif_spec"⟩,
   ⟨Sin.sinf, .mk Real.sin, fun _ => True,
     Sin.ofSinfCR Sin.F32.CR.RowInst.sinf_cr "Mathri.TMD.sinf_tmd, Mathri.TMD.sinf_cell", rfl,
     fun {m} _ x hx _ h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Sin.F32.CR.RowInst.sinf_spec m).1 x hx fun e => h0 (by rw [e, Real.sin_zero]),
     "Mathri.Sin.F32.CR.RowInst.sinf_spec"⟩,
   ⟨Cos.cosf, .mk Real.cos, fun _ => True,
     Cos.ofCosfCR Cos.F32.CR.RowInst.cosf_cr "Mathri.TMD.cosf_tmd, Mathri.TMD.cosf_cell", rfl,
     fun {m} _ x hx _ _ => by rw [Erased.out_mk]; exact (Cos.F32.CR.RowInst.cosf_spec m).1 x hx,
     "Mathri.Cos.F32.CR.RowInst.cosf_spec"⟩,
   ⟨Tan.tanf, .mk Real.tan, fun _ => True,
     Tan.ofTanfCR Tan.F32.CR.RowInst.tanf_cr "Mathri.TMD.tanf_tmd, Mathri.TMD.tanf_cell", rfl,
     fun {m} _ x hx _ h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Tan.F32.CR.RowInst.tanf_spec m).1 x hx fun e => h0 (by rw [e, Real.tan_zero]),
     "Mathri.Tan.F32.CR.RowInst.tanf_spec"⟩,
   ⟨Sinh.sinhf, .mk Real.sinh, fun _ => True,
     Sinh.ofSinhfCR Sinh.F32.CR.GenSinh.cr "Mathri.TMD.sinhf_cell", rfl,
     fun {m} _ x hx _ h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Sinh.F32.CR.GenSinh.spec m).1 x hx fun e => h0 (by rw [e, Real.sinh_zero]),
     "Mathri.Sinh.F32.CR.GenSinh.spec"⟩,
   ⟨Sinh.coshf, .mk Real.cosh, fun _ => True,
     Sinh.ofCoshfCR Sinh.F32.CR.GenCosh.cr "Mathri.TMD.coshf_tmd, Mathri.TMD.coshf_cell",
     rfl,
     fun {m} _ x hx _ _ => by rw [Erased.out_mk]; exact (Sinh.F32.CR.GenCosh.spec m).1 x hx,
     "Mathri.Sinh.F32.CR.GenCosh.spec"⟩,
   ⟨Sinh.tanhf, .mk Real.tanh, fun _ => True,
     Sinh.ofTanhfCR Sinh.F32.CR.GenTanh.cr "Mathri.TMD.tanhf_cell", rfl,
     fun {m} _ x hx _ h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Sinh.F32.CR.GenTanh.spec m).1 x hx fun e => h0 (by rw [e, Real.tanh_zero]),
     "Mathri.Sinh.F32.CR.GenTanh.spec"⟩,
   ⟨Sinh.tanhf, .mk Real.tanh, fun _ => True,
     Sinh.ofTanhfCR Sinh.F32.CR.GenTanh.prev "Mathri.TMD.tanhf_cell", rfl,
     fun {m} _ x hx _ h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Sinh.F32.CR.GenTanh.prev_spec m).1 x hx fun e => h0 (by rw [e, Real.tanh_zero]),
     "Mathri.Sinh.F32.CR.CellPoly.GenTanhFma.spec"⟩,
   ⟨Asinh.asinhf, .mk Real.arsinh, fun _ => True,
     Asinh.ofAsinhfCR Asinh.F32.CR.Tab.Gen.asinhf_cr, rfl,
     fun {m} _ x hx _ h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Asinh.F32.CR.Tab.Gen.asinhf_spec m).1 x hx
         fun e => h0 (by rw [e, Real.arsinh_zero]),
     "Mathri.Asinh.F32.CR.Tab.Gen.asinhf_spec"⟩,
   ⟨Asinh.acoshf, .mk Real.arcosh, (1 ≤ ·),
     Asinh.ofAcoshfCR Asinh.F32.CR.Tab.Gen.acoshf_cr, rfl,
     fun {m} _ x hx hd _ => by
       rw [Erased.out_mk]; exact (Asinh.F32.CR.Tab.Gen.acoshf_spec m).1 x hx hd,
     "Mathri.Asinh.F32.CR.Tab.Gen.acoshf_spec"⟩,
   ⟨Asinh.atanhf, .mk Real.artanh, (|·| < 1),
     Asinh.ofAtanhfCR Asinh.F32.CR.Tab.Gen.atanhf_cr, rfl,
     fun {m} _ x hx hd h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Asinh.F32.CR.Tab.Gen.atanhf_spec m).1 x hx hd
         fun e => h0 (by rw [e, Real.artanh_zero]),
     "Mathri.Asinh.F32.CR.Tab.Gen.atanhf_spec"⟩,
   ⟨Asinh.atanhf, .mk Real.artanh, (|·| < 1),
     Asinh.ofAtanhfCR Asinh.F32.CR.Tab.Gen.atanhf_cr_diff, rfl,
     fun {m} _ x hx hd h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Asinh.F32.CR.Tab.Gen.atanhfDiff_spec m).1 x hx hd
         fun e => h0 (by rw [e, Real.artanh_zero]),
     "Mathri.Asinh.F32.CR.Tab.Gen.atanhfDiff_spec"⟩,
   ⟨Exp10.exp10f, .mk fun x => (10 : ℝ) ^ x, fun _ => True, Exp10.ofExp10fCR Exp10.F32.QuickInst.cr,
     rfl, fun {m} _ x hx _ _ => by rw [Erased.out_mk]; exact (Exp10.F32.QuickInst.cr_spec m).1 x hx,
     "Mathri.Exp10.F32.QuickInst.cr_spec"⟩,
   ⟨Exp10.exp10f, .mk fun x => (10 : ℝ) ^ x, fun _ => True, Exp10.ofExp10fCR
     Exp10.F32.CR.GenTab.prev,
     rfl, fun {m} _ x hx _ _ => by
       rw [Erased.out_mk]; exact (Exp10.F32.CR.GenTab.prev_spec m).1 x hx,
     "Mathri.Exp10.F32.CR.GenFma.spec"⟩,
   ⟨Exp2m1.exp2m1f, .mk fun x => (2 : ℝ) ^ x - 1, fun _ => True,
     Exp2m1.ofExp2m1fCR Exp2m1.F32.QuickInst.cr, rfl, fun {m} _ x hx _ h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Exp2m1.F32.QuickInst.cr_spec m).1 x hx fun e => h0 (by rw [e, Real.rpow_zero, sub_self]),
     "Mathri.Exp2m1.F32.QuickInst.cr_spec"⟩,
   ⟨Exp2m1.exp2m1f, .mk fun x => (2 : ℝ) ^ x - 1, fun _ => True,
     Exp2m1.ofExp2m1fCR Exp2m1.F32.CR.GenVec.cr, rfl, fun {m} _ x hx _ h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Exp2m1.F32.CR.GenVec.spec m).1 x hx fun e => h0 (by rw [e, Real.rpow_zero, sub_self]),
     "Mathri.Exp2m1.F32.CR.GenVec.spec"⟩,
   ⟨Expm1.expm1f, .mk fun x => Real.exp x - 1, fun _ => True,
     Expm1.ofExpm1fCR Expm1.F32.CR.GenVec.cr "Mathri.TMD.expm1f_cell", rfl, fun {m} _ x hx _ h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Expm1.F32.CR.GenVec.spec m).1 x hx fun e => h0 (by rw [e, Real.exp_zero, sub_self]),
     "Mathri.Expm1.F32.CR.GenVec.spec"⟩,
   ⟨Exp10m1.exp10m1f, .mk Exp10m1.e10m1, fun _ => True,
     Exp10m1.ofExp10m1fCR Exp10m1.F32.CR.GenVec.cr, rfl, fun {m} _ x hx _ h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Exp10m1.F32.CR.GenVec.spec m).1 x hx fun e => h0 (by
         unfold Exp10m1.e10m1; rw [e, Real.rpow_zero, sub_self]),
     "Mathri.Exp10m1.F32.CR.GenVec.spec"⟩,
   ⟨Expm1.expm1f, .mk fun x => Real.exp x - 1, fun _ => True,
     Expm1.ofExpm1fCR Expm1.F32.QuickInst.cr "Mathri.TMD.expm1f_cell", rfl, fun {m} _ x hx _
       h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Expm1.F32.QuickInst.cr_spec m).1 x hx fun e => h0 (by rw [e, Real.exp_zero, sub_self]),
     "Mathri.Expm1.F32.QuickInst.cr_spec"⟩,
   ⟨Exp10m1.exp10m1f, .mk Exp10m1.e10m1, fun _ => True,
     Exp10m1.ofExp10m1fCR Exp10m1.F32.QuickInst.cr, rfl, fun {m} _ x hx _ h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Exp10m1.F32.QuickInst.cr_spec m).1 x hx fun e => h0 (by
         unfold Exp10m1.e10m1; rw [e, Real.rpow_zero, sub_self]),
     "Mathri.Exp10m1.F32.QuickInst.cr_spec"⟩,
   ⟨Log10.log10f, .mk (Real.logb 10), (0 < ·), Log10.ofLog10fCR Log10.F32.CR.LK.Gen.cr, rfl,
     fun {m} _ x hx hd _ => by rw [Erased.out_mk]; exact (Log10.F32.CR.LK.Gen.spec m).1 x hx hd,
     "Mathri.Log10.F32.CR.LK.Gen.spec"⟩,
   ⟨Log1p.log1pf, .mk fun v => Real.log (1 + v), (-1 < ·),
     Log1p.ofLog1pfCR Log1p.F32.CR.LK.Gen.cr, rfl, fun {m} _ x hx hd h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Log1p.F32.CR.LK.Gen.spec m).1 x hx hd
         fun e => h0 (by rw [e, add_zero, Real.log_one]),
     "Mathri.Log1p.F32.CR.LK.Gen.spec"⟩,
   ⟨Log1p.log1pf, .mk fun v => Real.log (1 + v), (-1 < ·),
     Log1p.ofLog1pfCR Log1p.F32.CR.GenV.cr, rfl, fun {m} _ x hx hd h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Log1p.F32.CR.GenV.spec m).1 x hx hd
         fun e => h0 (by rw [e, add_zero, Real.log_one]),
     "Mathri.Log1p.F32.CR.GenV.spec"⟩,
   ⟨Log2p1.log2p1f, .mk Log2p1.log2p1R, (-1 < ·),
     Log2p1.ofLog2p1fCR Log2p1.F32.CR.LK.Gen.cr, rfl, fun {m} _ x hx hd h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Log2p1.F32.CR.LK.Gen.spec m).1 x hx hd
         fun e => h0 (by rw [e, Log2p1.log2p1R, add_zero, Real.logb_one]),
     "Mathri.Log2p1.F32.CR.LK.Gen.spec"⟩,
   ⟨Log2p1.log2p1f, .mk Log2p1.log2p1R, (-1 < ·),
     Log2p1.ofLog2p1fCR Log2p1.F32.CR.GenV.cr, rfl, fun {m} _ x hx hd h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Log2p1.F32.CR.GenV.spec m).1 x hx hd
         fun e => h0 (by rw [e, Log2p1.log2p1R, add_zero, Real.logb_one]),
     "Mathri.Log2p1.F32.CR.GenV.spec"⟩,
   ⟨Log10p1.log10p1f, .mk Log10p1.l10p1, (-1 < ·),
     Log10p1.ofLog10p1fCR Log10p1.F32.CR.LK.Gen.cr, rfl, fun {m} _ x hx hd h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Log10p1.F32.CR.LK.Gen.spec m).1 x hx hd
         fun e => h0 (by rw [e, Log10p1.l10p1, add_zero, Real.logb_one]),
     "Mathri.Log10p1.F32.CR.LK.Gen.spec"⟩,
   ⟨Log10p1.log10p1f, .mk Log10p1.l10p1, (-1 < ·),
     Log10p1.ofLog10p1fCR Log10p1.F32.CR.GenV.cr, rfl, fun {m} _ x hx hd h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Log10p1.F32.CR.GenV.spec m).1 x hx hd
         fun e => h0 (by rw [e, Log10p1.l10p1, add_zero, Real.logb_one]),
     "Mathri.Log10p1.F32.CR.GenV.spec"⟩,
   ⟨Erf.erff, .mk FloatLib.Numerics.erf, fun _ => True, Erf.ofErffCR Erf.F32.CR.Estrin.Gen.cr, rfl,
     fun {m} _ x hx _ h0 => by
       rw [Erased.out_mk] at h0 ⊢; exact Erf.F32.CR.Estrin.Gen.isRound m x hx h0,
     "Mathri.Erf.F32.CR.Estrin.Gen.spec"⟩,
   ⟨Erfc.erfcf, .mk FloatLib.Numerics.erfc, fun _ => True,
     Erfc.ofErfcfCR Erfc.F32.CR.Estrin.Gen.cr, rfl,
     fun {m} _ x hx _ _ => by
       rw [Erased.out_mk]; exact Erfc.F32.CR.Estrin.Gen.isRound m x hx,
     "Mathri.Erfc.F32.CR.Estrin.Gen.spec"⟩,
   ⟨Tgamma.tgammaf, .mk Real.Gamma, Tgamma.Reg, Tgamma.ofTgammafCR Tgamma.F32.CR.Estrin.Gen.cr, rfl,
     fun {m} _ x hx hd _ => by
       rw [Erased.out_mk]; exact (Tgamma.F32.CR.Estrin.Gen.spec m).1 x hx hd,
     "Mathri.Tgamma.F32.CR.Estrin.Gen.spec"⟩,
   ⟨Lgamma.lgammaf, .mk Lgamma.lgam, Tgamma.Reg, Lgamma.ofLgammafCR Lgamma.F32.CR.Estrin.GenDual.cr,
     rfl,
     fun {m} hm x hx hd _ => by
       rw [Erased.out_mk]; exact (Lgamma.F32.CR.Estrin.GenDual.spec m (Or.inr hm)).1 x hx hd,
     "Mathri.Lgamma.F32.CR.Estrin.GenDual.spec"⟩]

/-- The FMA-free variants of entries of `crModes32` (their programs in `ladderNoFma`, under the same
name) that round in every mode themselves (`Mathri.CRMode32`): printed without the guard as well. -/
def crModes32NoFma : List CRMode32 :=
  [⟨Atan.atanf, .mk Real.arctan, fun _ => True, Atan.ofAtanfCR Atan.F32.CR.CellPoly.Gen.cr, rfl,
     fun {m} _ x hx _ h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Atan.F32.CR.CellPoly.Gen.spec m).1 x hx fun e => h0 (by rw [e, Real.arctan_zero]),
     "Mathri.Atan.F32.CR.CellPoly.Gen.spec"⟩,
   ⟨Atanpi.atanpif, .mk Atanpi.atanpiR, fun _ => True, Atanpi.ofAtanpifCR Atanpi.F32.CR.Gen.cr, rfl,
     fun {m} _ x hx _ h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Atanpi.F32.CR.Gen.spec m).1 x hx fun e => h0 (by rw [e]; simp [Atanpi.atanpiR]),
     "Mathri.Atanpi.F32.CR.Gen.spec"⟩,
   ⟨Atanpi.asinpif, .mk Atanpi.asinpiR, fun v => |v| ≤ 1, Atanpi.ofAsinpifCR
     Atanpi.F32.CR.AsinGen.cr,
     rfl, fun {m} _ x hx hd h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Atanpi.F32.CR.AsinGen.spec m).1 x hx hd fun e => h0
         (by rw [e]; simp [Atanpi.asinpiR]),
     "Mathri.Atanpi.F32.CR.AsinGen.spec"⟩,
   ⟨Atanpi.acospif, .mk Atanpi.acospiR, fun v => |v| ≤ 1, Atanpi.ofAcospifCR
     Atanpi.F32.CR.AcosGen.cr,
     rfl, fun {m} _ x hx hd _ => by
       rw [Erased.out_mk]; exact (Atanpi.F32.CR.AcosGen.spec m).1 x hx hd,
     "Mathri.Atanpi.F32.CR.AcosGen.spec"⟩,
   ⟨Exp2m1.exp2m1f, .mk fun x => (2 : ℝ) ^ x - 1, fun _ => True,
     Exp2m1.ofExp2m1fCR Exp2m1.F32.CR.NoFma.cr, rfl, fun {m} _ x hx _ h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Exp2m1.F32.CR.NoFma.spec m).1 x hx fun e => h0 (by rw [e, Real.rpow_zero, sub_self]),
     "Mathri.Exp2m1.F32.CR.NoFma.spec"⟩,
   ⟨Exp10m1.exp10m1f, .mk Exp10m1.e10m1, fun _ => True,
     Exp10m1.ofExp10m1fCR Exp10m1.F32.CR.NoFma.cr, rfl, fun {m} _ x hx _ h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Exp10m1.F32.CR.NoFma.spec m).1 x hx fun e => h0 (by
         unfold Exp10m1.e10m1; rw [e, Real.rpow_zero, sub_self]),
     "Mathri.Exp10m1.F32.CR.NoFma.spec"⟩,
   ⟨Pi.pi32 .sin, .mk fun x => Real.sin (Real.pi * x), (¬ TMD.pifSpecial .sin ·),
     Pi.ofPi32 Pi.F32.CR.CellPoly.Inst.sinpif_cr, rfl, fun {m} _ x hx hd _ => by
       rw [Erased.out_mk]; exact (Pi.F32.CR.CellPoly.Inst.sinpif_spec m).1 x hx fun n e =>
         hd ⟨n, e⟩,
     "Mathri.Pi.F32.CR.CellPoly.Inst.sinpif_spec"⟩,
   ⟨Pi.pi32 .cos, .mk fun x => Real.cos (Real.pi * x), (¬ TMD.pifSpecial .cos ·),
     Pi.ofPi32 Pi.F32.CR.CellPoly.Inst.cospif_cr, rfl, fun {m} _ x hx hd _ => by
       rw [Erased.out_mk]; exact (Pi.F32.CR.CellPoly.Inst.cospif_spec m).1 x hx fun n e =>
         hd ⟨n, e⟩,
     "Mathri.Pi.F32.CR.CellPoly.Inst.cospif_spec"⟩,
   ⟨Pi.pi32 .tan, .mk fun x => Real.tan (Real.pi * x), (¬ TMD.pifSpecial .tan ·),
     Pi.ofPi32 Pi.F32.CR.CellPoly.Inst.tanpif_cr, rfl, fun {m} _ x hx hd _ => by
       rw [Erased.out_mk]; exact (Pi.F32.CR.CellPoly.Inst.tanpif_spec m).1 x hx fun n e =>
         hd ⟨n, e⟩,
     "Mathri.Pi.F32.CR.CellPoly.Inst.tanpif_spec"⟩,
   ⟨Sin.sinf, .mk Real.sin, fun _ => True,
     Sin.ofSinfCR Sin.F32.CR.CellPoly.Inst.sinf_cr "Mathri.TMD.sinf_tmd, Mathri.TMD.sinf_cell", rfl,
     fun {m} _ x hx _ h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Sin.F32.CR.CellPoly.Inst.sinf_spec m).1 x hx fun e => h0 (by rw [e, Real.sin_zero]),
     "Mathri.Sin.F32.CR.CellPoly.Inst.sinf_spec"⟩,
   ⟨Cos.cosf, .mk Real.cos, fun _ => True,
     Cos.ofCosfCR Cos.F32.CR.CellPoly.Inst.cosf_cr "Mathri.TMD.cosf_tmd, Mathri.TMD.cosf_cell", rfl,
     fun {m} _ x hx _ _ => by
       rw [Erased.out_mk]; exact (Cos.F32.CR.CellPoly.Inst.cosf_spec m).1 x hx,
     "Mathri.Cos.F32.CR.CellPoly.Inst.cosf_spec"⟩,
   ⟨Tan.tanf, .mk Real.tan, fun _ => True,
     Tan.ofTanfCR Tan.F32.CR.CellPoly.Inst.tanf_cr "Mathri.TMD.tanf_tmd, Mathri.TMD.tanf_cell", rfl,
     fun {m} _ x hx _ h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Tan.F32.CR.CellPoly.Inst.tanf_spec m).1 x hx fun e => h0 (by rw [e, Real.tan_zero]),
     "Mathri.Tan.F32.CR.CellPoly.Inst.tanf_spec"⟩,
   ⟨Cbrt.cbrtf, .mk Real.cbrt, fun _ => True, Cbrt.ofCbrtfCR Cbrt.F32.CR.Gen.crNoFma, rfl,
     fun {m} _ x hx _ h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Cbrt.F32.CR.Gen.specNoFma m).1 x hx fun e => h0 (by rw [e, Real.cbrt_zero]),
     "Mathri.Cbrt.F32.CR.Gen.specNoFma"⟩,
   ⟨Erf.erff, .mk FloatLib.Numerics.erf, fun _ => True, Erf.ofErffCR Erf.F32.CR.Estrin.NoFma.cr, rfl,
     fun {m} _ x hx _ h0 => by
       rw [Erased.out_mk] at h0 ⊢; exact Erf.F32.CR.Estrin.NoFma.isRound m x hx h0,
     "Mathri.Erf.F32.CR.Estrin.NoFma.spec"⟩,
   ⟨Erfc.erfcf, .mk FloatLib.Numerics.erfc, fun _ => True, Erfc.ofErfcfCR Erfc.F32.CR.Estrin.NoFma.cr, rfl,
     fun {m} _ x hx _ _ => by
       rw [Erased.out_mk]; exact Erfc.F32.CR.Estrin.NoFma.isRound m x hx,
     "Mathri.Erfc.F32.CR.Estrin.NoFma.spec"⟩,
   ⟨Tgamma.tgammaf, .mk Real.Gamma, Tgamma.Reg, Tgamma.ofTgammafCR Tgamma.F32.CR.Gen.cr, rfl,
     fun {m} _ x hx hd _ => by
       rw [Erased.out_mk]; exact (Tgamma.F32.CR.Gen.spec m).1 x hx hd,
     "Mathri.Tgamma.F32.CR.Gen.spec"⟩,
   ⟨Lgamma.lgammaf, .mk Lgamma.lgam, Tgamma.Reg, Lgamma.ofLgammafCR Lgamma.F32.CR.Estrin.NoFma.cr, rfl,
     fun {m} hm x hx hd _ => by
       rw [Erased.out_mk]; exact (Lgamma.F32.CR.Estrin.NoFma.spec m (Or.inr hm)).1 x hx hd,
     "Mathri.Lgamma.F32.CR.Estrin.NoFma.spec"⟩,
   ⟨Asinh.asinhf, .mk Real.arsinh, fun _ => True,
     Asinh.ofAsinhfCR Asinh.F32.CR.CellPoly.Inst.asinhf_cr, rfl,
     fun {m} _ x hx _ h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Asinh.F32.CR.CellPoly.Inst.asinhf_spec m).1 x hx
         fun e => h0 (by rw [e, Real.arsinh_zero]),
     "Mathri.Asinh.F32.CR.CellPoly.Inst.asinhf_spec"⟩,
   ⟨Asinh.acoshf, .mk Real.arcosh, (1 ≤ ·),
     Asinh.ofAcoshfCR Asinh.F32.CR.CellPoly.Inst.acoshf_cr, rfl,
     fun {m} _ x hx hd _ => by
       rw [Erased.out_mk]; exact (Asinh.F32.CR.CellPoly.Inst.acoshf_spec m).1 x hx hd,
     "Mathri.Asinh.F32.CR.CellPoly.Inst.acoshf_spec"⟩,
   ⟨Asinh.atanhf, .mk Real.artanh, (|·| < 1),
     Asinh.ofAtanhfCR Asinh.F32.CR.CellPoly.Inst.atanhf_cr, rfl,
     fun {m} _ x hx hd h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Asinh.F32.CR.CellPoly.Inst.atanhf_spec m).1 x hx hd
         fun e => h0 (by rw [e, Real.artanh_zero]),
     "Mathri.Asinh.F32.CR.CellPoly.Inst.atanhf_spec"⟩,
   ⟨Log2p1.log2p1f, .mk Log2p1.log2p1R, (-1 < ·),
     Log2p1.ofLog2p1fCR Log2p1.F32.CR.Gen.cr, rfl, fun {m} _ x hx hd h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Log2p1.F32.CR.Gen.spec m).1 x hx hd
         fun e => h0 (by rw [e, Log2p1.log2p1R, add_zero, Real.logb_one]),
     "Mathri.Log2p1.F32.CR.Gen.spec"⟩,
   ⟨Expm1.expm1f, .mk fun x => Real.exp x - 1, fun _ => True,
     Expm1.ofExpm1fCR Expm1.F32.CR.NoFma.cr "Mathri.TMD.expm1f_cell", rfl, fun {m} _ x hx _ h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Expm1.F32.CR.NoFma.spec m).1 x hx fun e => h0 (by rw [e, Real.exp_zero, sub_self]),
     "Mathri.Expm1.F32.CR.NoFma.spec"⟩,
   ⟨Sinh.sinhf, .mk Real.sinh, fun _ => True,
     Sinh.ofSinhfCR Sinh.F32.CR.CellPoly.Inst.sinhf_cr
       "Mathri.TMD.sinhf_tmd, Mathri.TMD.sinhf_cell",
     rfl,
     fun {m} _ x hx _ h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Sinh.F32.CR.CellPoly.Inst.sinhf_spec m).1 x hx fun e => h0
         (by rw [e, Real.sinh_zero]),
     "Mathri.Sinh.F32.CR.CellPoly.Inst.sinhf_spec"⟩,
   ⟨Sinh.coshf, .mk Real.cosh, fun _ => True,
     Sinh.ofCoshfCR Sinh.F32.CR.CellPoly.Inst.coshf_cr
       "Mathri.TMD.coshf_tmd, Mathri.TMD.coshf_cell",
     rfl,
     fun {m} _ x hx _ _ => by
       rw [Erased.out_mk]; exact (Sinh.F32.CR.CellPoly.Inst.coshf_spec m).1 x hx,
     "Mathri.Sinh.F32.CR.CellPoly.Inst.coshf_spec"⟩,
   ⟨Sinh.tanhf, .mk Real.tanh, fun _ => True,
     Sinh.ofTanhfCR Sinh.F32.CR.CellPoly.Inst.tanhf_cr
       "Mathri.TMD.tanhf_tmd, Mathri.TMD.tanhf_cell",
     rfl,
     fun {m} _ x hx _ h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Sinh.F32.CR.CellPoly.Inst.tanhf_spec m).1 x hx fun e => h0
         (by rw [e, Real.tanh_zero]),
     "Mathri.Sinh.F32.CR.CellPoly.Inst.tanhf_spec"⟩,
   ⟨Exp2.exp2f, .mk fun x => 2 ^ x, fun _ => True, Exp2.ofExp2fCR Exp2.F32.CR.NoFma.cr, rfl,
     fun {m} _ x hx _ _ => by rw [Erased.out_mk]; exact (Exp2.F32.CR.NoFma.spec m).1 x hx,
     "Mathri.Exp2.F32.CR.NoFma.spec"⟩,
   ⟨Exp.expf, .mk Real.exp, fun _ => True, Exp.ofExpfCR Exp.F32.CR.NoFma.cr, rfl,
     fun {m} _ x hx _ _ => by rw [Erased.out_mk]; exact (Exp.F32.CR.NoFma.spec m).1 x hx,
     "Mathri.Exp.F32.CR.NoFma.spec"⟩,
   ⟨Exp10.exp10f, .mk fun x => (10 : ℝ) ^ x, fun _ => True, Exp10.ofExp10fCR Exp10.F32.CR.NoFma.cr,
     rfl, fun {m} _ x hx _ _ => by rw [Erased.out_mk]; exact (Exp10.F32.CR.NoFma.spec m).1 x hx,
     "Mathri.Exp10.F32.CR.NoFma.spec"⟩,
   ⟨Log2.log2f, .mk fun x => Real.logb 2 x, fun x => 0 < x, Log2.ofLog2fCR
     Log2.F32.CR.LK.GenNoFma.cr,
     rfl, fun {m} _ x hx hd _ => by
       rw [Erased.out_mk]; exact (Log2.F32.CR.LK.GenNoFma.spec m).1 x hx hd,
     "Mathri.Log2.F32.CR.LK.GenNoFma.spec"⟩,
   ⟨Log.logf, .mk fun x => Real.log x, fun x => 0 < x, Log.ofLogfCR Log.F32.CR.LK.GenNoFma.cr,
     rfl, fun {m} _ x hx hd _ => by
       rw [Erased.out_mk]; exact (Log.F32.CR.LK.GenNoFma.spec m).1 x hx hd,
     "Mathri.Log.F32.CR.LK.GenNoFma.spec"⟩,
   ⟨Log10.log10f, .mk (Real.logb 10), (0 < ·), Log10.ofLog10fCR Log10.F32.CR.LK.GenNoFma.cr, rfl,
     fun {m} _ x hx hd _ => by rw [Erased.out_mk]; exact (Log10.F32.CR.LK.GenNoFma.spec m).1 x hx hd,
     "Mathri.Log10.F32.CR.LK.GenNoFma.spec"⟩,
   ⟨Atan.asinf, .mk Real.arcsin, fun v => |v| ≤ 1, Atan.ofAsinfCR
     Atan.F32.CR.CellPoly.SqAsinGen.NoFma.cr, rfl,
     fun {m} _ x hx hd h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Atan.F32.CR.CellPoly.SqAsinGen.NoFma.spec m).1 x hx hd fun e => h0
         (by rw [e, Real.arcsin_zero]),
     "Mathri.Atan.F32.CR.CellPoly.SqAsinGen.NoFma.spec"⟩,
   ⟨Atan.acosf, .mk Real.arccos, fun v => |v| ≤ 1, Atan.ofAcosfCR
     Atan.F32.CR.CellPoly.SqAcosGen.NoFma.cr, rfl,
     fun {m} _ x hx hd _ => by
       rw [Erased.out_mk]; exact (Atan.F32.CR.CellPoly.SqAcosGen.NoFma.spec m).1 x hx hd,
     "Mathri.Atan.F32.CR.CellPoly.SqAcosGen.NoFma.spec"⟩,
   ⟨Log1p.log1pf, .mk fun v => Real.log (1 + v), (-1 < ·),
     Log1p.ofLog1pfCR Log1p.F32.CR.Gen.log1pf_cr, rfl, fun {m} _ x hx hd h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Log1p.F32.CR.Gen.log1pf_spec m).1 x hx hd
         fun e => h0 (by rw [e, add_zero, Real.log_one]),
     "Mathri.Log1p.F32.CR.Gen.log1pf_spec"⟩,
   ⟨Log10p1.log10p1f, .mk Log10p1.l10p1, (-1 < ·),
     Log10p1.ofLog10p1fCR Log10p1.F32.Inst.log10p1f_cr, rfl, fun {m} _ x hx hd h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Log10p1.F32.Inst.log10p1f_spec m).1 x hx hd
         fun e => h0 (by rw [e, Log10p1.l10p1, add_zero, Real.logb_one]),
     "Mathri.Log10p1.F32.Inst.log10p1f_spec"⟩,
   ⟨Log1p.log1pf, .mk fun v => Real.log (1 + v), (-1 < ·),
     Log1p.ofLog1pfCR Log1p.F32.CR.NoFma.cr, rfl, fun {m} _ x hx hd h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Log1p.F32.CR.NoFma.spec m).1 x hx hd
         fun e => h0 (by rw [e, add_zero, Real.log_one]),
     "Mathri.Log1p.F32.CR.NoFma.spec"⟩,
   ⟨Log2p1.log2p1f, .mk Log2p1.log2p1R, (-1 < ·),
     Log2p1.ofLog2p1fCR Log2p1.F32.CR.NoFma.cr, rfl, fun {m} _ x hx hd h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Log2p1.F32.CR.NoFma.spec m).1 x hx hd
         fun e => h0 (by rw [e, Log2p1.log2p1R, add_zero, Real.logb_one]),
     "Mathri.Log2p1.F32.CR.NoFma.spec"⟩,
   ⟨Log10p1.log10p1f, .mk Log10p1.l10p1, (-1 < ·),
     Log10p1.ofLog10p1fCR Log10p1.F32.CR.NoFma.cr, rfl, fun {m} _ x hx hd h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Log10p1.F32.CR.NoFma.spec m).1 x hx hd
         fun e => h0 (by rw [e, Log10p1.l10p1, add_zero, Real.logb_one]),
     "Mathri.Log10p1.F32.CR.NoFma.spec"⟩]

/-- The SPMD versions' programs (`Rung.spmd`) of entries of `crModes32` that round in every
mode themselves (`Mathri.CRMode32`, with the SPMD program as `impl`): the SPMD versions are printed
without the guard as well. -/
def crModes32Spmd : List CRMode32 :=
  [⟨Atan.atanf, .mk Real.arctan, fun _ => True, Atan.ofAtanfCR Atan.F32.CR.CellPoly.Gen.cr, rfl,
     fun {m} _ x hx _ h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Atan.F32.CR.CellPoly.Gen.spec m).1 x hx fun e => h0 (by rw [e, Real.arctan_zero]),
     "Mathri.Atan.F32.CR.CellPoly.Gen.spec"⟩,
   ⟨Atanpi.atanpif, .mk Atanpi.atanpiR, fun _ => True, Atanpi.ofAtanpifCR Atanpi.F32.CR.Gen.cr, rfl,
     fun {m} _ x hx _ h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Atanpi.F32.CR.Gen.spec m).1 x hx fun e => h0 (by rw [e]; simp [Atanpi.atanpiR]),
     "Mathri.Atanpi.F32.CR.Gen.spec"⟩,
   ⟨Atanpi.asinpif, .mk Atanpi.asinpiR, fun v => |v| ≤ 1, Atanpi.ofAsinpifCR
     Atanpi.F32.CR.AsinGen.cr,
     rfl, fun {m} _ x hx hd h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Atanpi.F32.CR.AsinGen.spec m).1 x hx hd fun e => h0
         (by rw [e]; simp [Atanpi.asinpiR]),
     "Mathri.Atanpi.F32.CR.AsinGen.spec"⟩,
   ⟨Atanpi.acospif, .mk Atanpi.acospiR, fun v => |v| ≤ 1, Atanpi.ofAcospifCR
     Atanpi.F32.CR.AcosGen.cr,
     rfl, fun {m} _ x hx hd _ => by
       rw [Erased.out_mk]; exact (Atanpi.F32.CR.AcosGen.spec m).1 x hx hd,
     "Mathri.Atanpi.F32.CR.AcosGen.spec"⟩,
   ⟨Atan.asinf, .mk Real.arcsin, fun v => |v| ≤ 1, Atan.ofAsinfCR Atan.F32.CR.CellPoly.SqAsinGen.cr,
     rfl,
     fun {m} _ x hx hd h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Atan.F32.CR.CellPoly.SqAsinGen.spec m).1 x hx hd fun e => h0
         (by rw [e, Real.arcsin_zero]),
     "Mathri.Atan.F32.CR.CellPoly.SqAsinGen.spec"⟩,
   ⟨Atan.acosf, .mk Real.arccos, fun v => |v| ≤ 1, Atan.ofAcosfCR Atan.F32.CR.CellPoly.SqAcosGen.cr,
     rfl,
     fun {m} _ x hx hd _ => by
       rw [Erased.out_mk]; exact (Atan.F32.CR.CellPoly.SqAcosGen.spec m).1 x hx hd,
     "Mathri.Atan.F32.CR.CellPoly.SqAcosGen.spec"⟩,
   ⟨Pi.pi32 .sin, .mk fun x => Real.sin (Real.pi * x), (¬ TMD.pifSpecial .sin ·),
     Pi.ofPi32 Pi.F32.CR.LaneInst.sinpif_cr, rfl, fun {m} _ x hx hd _ => by
       rw [Erased.out_mk]; exact (Pi.F32.CR.LaneInst.sinpif_spec m).1 x hx fun n e => hd
         ⟨n, e⟩,
     "Mathri.Pi.F32.CR.LaneInst.sinpif_spec"⟩,
   ⟨Pi.pi32 .cos, .mk fun x => Real.cos (Real.pi * x), (¬ TMD.pifSpecial .cos ·),
     Pi.ofPi32 Pi.F32.CR.LaneInst.cospif_cr, rfl, fun {m} _ x hx hd _ => by
       rw [Erased.out_mk]; exact (Pi.F32.CR.LaneInst.cospif_spec m).1 x hx fun n e => hd
         ⟨n, e⟩,
     "Mathri.Pi.F32.CR.LaneInst.cospif_spec"⟩,
   ⟨Pi.pi32 .tan, .mk fun x => Real.tan (Real.pi * x), (¬ TMD.pifSpecial .tan ·),
     Pi.ofPi32 Pi.F32.CR.LaneInst.tanpif_cr, rfl, fun {m} _ x hx hd _ => by
       rw [Erased.out_mk]; exact (Pi.F32.CR.LaneInst.tanpif_spec m).1 x hx fun n e => hd
         ⟨n, e⟩,
     "Mathri.Pi.F32.CR.LaneInst.tanpif_spec"⟩,
   ⟨Sin.sinf, .mk Real.sin, fun _ => True,
     Sin.ofSinfCR Sin.F32.CR.CellPoly.Inst.sinf_cr "Mathri.TMD.sinf_tmd, Mathri.TMD.sinf_cell", rfl,
     fun {m} _ x hx _ h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Sin.F32.CR.CellPoly.Inst.sinf_spec m).1 x hx fun e => h0 (by rw [e, Real.sin_zero]),
     "Mathri.Sin.F32.CR.CellPoly.Inst.sinf_spec"⟩,
   ⟨Cos.cosf, .mk Real.cos, fun _ => True,
     Cos.ofCosfCR Cos.F32.CR.CellPoly.Inst.cosf_cr "Mathri.TMD.cosf_tmd, Mathri.TMD.cosf_cell", rfl,
     fun {m} _ x hx _ _ => by
       rw [Erased.out_mk]; exact (Cos.F32.CR.CellPoly.Inst.cosf_spec m).1 x hx,
     "Mathri.Cos.F32.CR.CellPoly.Inst.cosf_spec"⟩,
   ⟨Tan.tanf, .mk Real.tan, fun _ => True,
     Tan.ofTanfCR Tan.F32.CR.CellPoly.Gen.cr "Mathri.TMD.tanf_cell", rfl,
     fun {m} _ x hx _ h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Tan.F32.CR.CellPoly.Gen.spec m).1 x hx fun e => h0 (by rw [e, Real.tan_zero]),
     "Mathri.Tan.F32.CR.CellPoly.Gen.spec"⟩,
   ⟨Log1p.log1pf, .mk fun v => Real.log (1 + v), (-1 < ·),
     Log1p.ofLog1pfCR Log1p.F32.CR.GenV.crL, rfl, fun {m} _ x hx hd h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Log1p.F32.CR.GenV.specL m).1 x hx hd
         fun e => h0 (by rw [e, add_zero, Real.log_one]),
     "Mathri.Log1p.F32.CR.GenV.specL"⟩,
   ⟨Log2p1.log2p1f, .mk Log2p1.log2p1R, (-1 < ·),
     Log2p1.ofLog2p1fCR Log2p1.F32.CR.GenV.crL, rfl, fun {m} _ x hx hd h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Log2p1.F32.CR.GenV.specL m).1 x hx hd
         fun e => h0 (by rw [e, Log2p1.log2p1R, add_zero, Real.logb_one]),
     "Mathri.Log2p1.F32.CR.GenV.specL"⟩,
   ⟨Log10p1.log10p1f, .mk Log10p1.l10p1, (-1 < ·),
     Log10p1.ofLog10p1fCR Log10p1.F32.CR.GenV.crL, rfl, fun {m} _ x hx hd h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Log10p1.F32.CR.GenV.specL m).1 x hx hd
         fun e => h0 (by rw [e, Log10p1.l10p1, add_zero, Real.logb_one]),
     "Mathri.Log10p1.F32.CR.GenV.specL"⟩,
   ⟨Asinh.asinhf, .mk Real.arsinh, fun _ => True,
     Asinh.ofAsinhfCR Asinh.F32.CR.CellPoly.FmaInst.asinhf_cr, rfl,
     fun {m} _ x hx _ h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Asinh.F32.CR.CellPoly.FmaInst.asinhf_spec m).1 x hx
         fun e => h0 (by rw [e, Real.arsinh_zero]),
     "Mathri.Asinh.F32.CR.CellPoly.FmaInst.asinhf_spec"⟩,
   ⟨Asinh.acoshf, .mk Real.arcosh, (1 ≤ ·),
     Asinh.ofAcoshfCR Asinh.F32.CR.CellPoly.FmaInst.acoshf_cr, rfl,
     fun {m} _ x hx hd _ => by
       rw [Erased.out_mk]; exact (Asinh.F32.CR.CellPoly.FmaInst.acoshf_spec m).1 x hx hd,
     "Mathri.Asinh.F32.CR.CellPoly.FmaInst.acoshf_spec"⟩,
   ⟨Asinh.atanhf, .mk Real.artanh, (|·| < 1),
     Asinh.ofAtanhfCR Asinh.F32.CR.CellPoly.FmaInst.atanhf_cr, rfl,
     fun {m} _ x hx hd h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Asinh.F32.CR.CellPoly.FmaInst.atanhf_spec m).1 x hx hd
         fun e => h0 (by rw [e, Real.artanh_zero]),
     "Mathri.Asinh.F32.CR.CellPoly.FmaInst.atanhf_spec"⟩,
   ⟨Tgamma.tgammaf, .mk Real.Gamma, Tgamma.Reg, Tgamma.ofTgammafCR Tgamma.F32.CR.GenFma.cr, rfl,
     fun {m} _ x hx hd _ => by
       rw [Erased.out_mk]; exact (Tgamma.F32.CR.GenFma.spec m).1 x hx hd,
     "Mathri.Tgamma.F32.CR.GenFma.spec"⟩,
   ⟨Erf.erff, .mk FloatLib.Numerics.erf, fun _ => True, Erf.ofErffCR Erf.F32.CR.Estrin.Gen.lanes, rfl,
     fun {m} _ x hx _ h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Erf.F32.CR.Estrin.Gen.lanesSpec m).1 x hx fun h => h0 (by rw [h, FloatLib.Numerics.erf_zero]),
     "Mathri.Erf.F32.CR.Estrin.Gen.lanesSpec"⟩,
   ⟨Erfc.erfcf, .mk FloatLib.Numerics.erfc, fun _ => True,
     Erfc.ofErfcfCR Erfc.F32.CR.Estrin.Gen.lanes, rfl,
     fun {m} _ x hx _ _ => by
       rw [Erased.out_mk]; exact Erfc.isRound_of_spec (Erfc.F32.CR.Estrin.Gen.lanesSpec m) x hx,
     "Mathri.Erfc.F32.CR.Estrin.Gen.lanesSpec"⟩,
   ⟨Lgamma.lgammaf, .mk Lgamma.lgam, Tgamma.Reg, Lgamma.ofLgammafCR Lgamma.F32.CR.Estrin.GenDual.lanes,
     rfl,
     fun {m} hm x hx hd _ => by
       rw [Erased.out_mk]; exact (Lgamma.F32.CR.Estrin.GenDual.lanesSpec m (Or.inr hm)).1 x hx hd,
     "Mathri.Lgamma.F32.CR.Estrin.GenDual.lanesSpec"⟩,
   ⟨Log.logf, .mk fun x => Real.log x, fun x => 0 < x, Log.ofLogfCR Log.F32.CR.LK.Gen.crV,
     rfl, fun {m} _ x hx hd _ => by rw [Erased.out_mk]; exact (Log.F32.CR.LK.Gen.specV m).1 x hx hd,
     "Mathri.Log.F32.CR.LK.Gen.specV"⟩,
   ⟨Log10.log10f, .mk (Real.logb 10), (0 < ·), Log10.ofLog10fCR Log10.F32.CR.LK.Gen.crV,
     rfl, fun {m} _ x hx hd _ => by rw [Erased.out_mk]; exact (Log10.F32.CR.LK.Gen.specV m).1 x hx hd,
     "Mathri.Log10.F32.CR.LK.Gen.specV"⟩]

/-- The SPMD versions' programs (`Rung.spmd`) of entries of `crModes32NoFma` that round in every
mode themselves (`Mathri.CRMode32`, with the SPMD program as `impl`): printed without the guard as
well. -/
def crModes32SpmdNoFma : List CRMode32 :=
  [⟨Tan.tanf, .mk Real.tan, fun _ => True,
     Tan.ofTanfCR Tan.F32.CR.CellPoly.Gen.cr "Mathri.TMD.tanf_cell", rfl,
     fun {m} _ x hx _ h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Tan.F32.CR.CellPoly.Gen.spec m).1 x hx fun e => h0 (by rw [e, Real.tan_zero]),
     "Mathri.Tan.F32.CR.CellPoly.Gen.spec"⟩,
   ⟨Sinh.sinhf, .mk Real.sinh, fun _ => True,
     Sinh.ofSinhfCR Sinh.F32.CR.CellPoly.GenSinh.cr "Mathri.TMD.sinhf_cell", rfl,
     fun {m} _ x hx _ h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Sinh.F32.CR.CellPoly.GenSinh.spec m).1 x hx fun e => h0 (by rw [e, Real.sinh_zero]),
     "Mathri.Sinh.F32.CR.CellPoly.GenSinh.spec"⟩,
   ⟨Sinh.coshf, .mk Real.cosh, fun _ => True,
     Sinh.ofCoshfCR Sinh.F32.CR.CellPoly.GenCosh.cr "Mathri.TMD.coshf_cell", rfl,
     fun {m} _ x hx _ _ => by
       rw [Erased.out_mk]; exact (Sinh.F32.CR.CellPoly.GenCosh.spec m).1 x hx,
     "Mathri.Sinh.F32.CR.CellPoly.GenCosh.spec"⟩,
   ⟨Sinh.tanhf, .mk Real.tanh, fun _ => True,
     Sinh.ofTanhfCR Sinh.F32.CR.CellPoly.GenTanh.cr "Mathri.TMD.tanhf_cell", rfl,
     fun {m} _ x hx _ h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Sinh.F32.CR.CellPoly.GenTanh.spec m).1 x hx fun e => h0 (by rw [e, Real.tanh_zero]),
     "Mathri.Sinh.F32.CR.CellPoly.GenTanh.spec"⟩,
   ⟨Log2.log2f, .mk fun x => Real.logb 2 x, fun x => 0 < x, Log2.ofLog2fCR Log2.F32.CR.LK.GenNoFma.crV,
     rfl, fun {m} _ x hx hd _ => by rw [Erased.out_mk]; exact (Log2.F32.CR.LK.GenNoFma.specV m).1 x hx hd,
     "Mathri.Log2.F32.CR.LK.GenNoFma.specV"⟩,
   ⟨Log.logf, .mk fun x => Real.log x, fun x => 0 < x, Log.ofLogfCR Log.F32.CR.LK.GenNoFma.crV,
     rfl, fun {m} _ x hx hd _ => by rw [Erased.out_mk]; exact (Log.F32.CR.LK.GenNoFma.specV m).1 x hx hd,
     "Mathri.Log.F32.CR.LK.GenNoFma.specV"⟩,
   ⟨Log10.log10f, .mk (Real.logb 10), (0 < ·), Log10.ofLog10fCR Log10.F32.CR.LK.GenNoFma.crV,
     rfl, fun {m} _ x hx hd _ => by rw [Erased.out_mk]; exact (Log10.F32.CR.LK.GenNoFma.specV m).1 x hx hd,
     "Mathri.Log10.F32.CR.LK.GenNoFma.specV"⟩]

/-- The interval versions proved in every rounding mode (`Mathri.AnyModeIn`): `mathri-emit` prints
them without the rounding-mode guard. -/
def anyModesIn : List AnyModeIn :=
  [Exp2.F32.IN.GenTab.any, Exp2.F32.IN.NoFma.any, Exp.F32.IN.GenTab.any, Exp.F32.IN.NoFma.any,
   Log2.F32.IN.Gen.any, Log2.F32.IN.Gen.anyNoFma, Log.F32.IN.Gen.any, Log.F32.IN.Gen.anyNoFma,
   Expm1.F32.IN.Gen.any, Expm1.F32.IN.Gen.anyNoFma,
   Exp10m1.F32.IN.Gen.any, Exp10m1.F32.IN.Gen.anyNoFma,
   Exp2m1.F32.IN.Gen.any, Exp2m1.F32.IN.Gen.anyNoFma,
   Exp10.F32.IN.Gen.any, Exp10.F32.IN.Gen.anyNoFma,
   Log10.F32.IN.Gen.any, Log10.F32.IN.Gen.anyNoFma,
   Log10p1.F32.IN.Gen.any, Log10p1.F32.IN.NoFma.any,
   Log1p.F32.IN.Gen.any, Log1p.F32.IN.Inst.any,
   Log2p1.F32.IN.Gen.any, Log2p1.F32.IN.NoFma.any,
   Atan.F32.IN.Gen.any, Atan.F32.IN.AnyCr.asinf_in false, Atan.F32.IN.AnyCr.asinf_in true,
   Atan.F32.IN.RowInst.acosfAny,
   Asinh.F32.IN.Gen.asinhAny, Asinh.F32.IN.Inst.asinhAny,
   Asinh.F32.IN.Gen.acoshAny, Asinh.F32.IN.Inst.acoshAny, Asinh.F32.IN.Gen.atanhAny,
   Asinh.F32.IN.Gen.asinhVAny, Asinh.F32.IN.Gen.atanhVAny,
   Asinh.F32.IN.Inst.atanhAny, Sinh.F32.IN.Inst.tanhAny, Sinh.F32.IN.GenTanh.any, Sin.F32.IN.Inst.any,
   Sin.F32.IN.RowInst.any, Cos.F32.IN.Inst.any, Cos.F32.IN.RowInst.any,
   Sinh.F32.IN.Inst.sinhAny, Sinh.F32.IN.Inst.coshAny,
   Sinh.F32.IN.GenSinh.any, Sinh.F32.IN.GenCosh.any, Hypot.F32.IN.AnyGen.any,
   Hypot.F32.IN.AnyGen.anyNoFma,
   Tan.F32.IN.Inst.any, Tan.F32.IN.RowInst.any, Pi.F32.IN.RowInst.sinAny, Pi.F32.IN.RowInst.cosAny,
   Pi.F32.IN.RowInst.tanAny, Pi.F32.IN.WideInst.sinAny, Pi.F32.IN.WideInst.sinAnyNoFma,
   Pi.F32.IN.WideInst.cosAny, Pi.F32.IN.WideInst.cosAnyNoFma, Pi.F32.IN.WideInst.tanAny,
   Pi.F32.IN.WideInst.tanAnyNoFma,
   Atanpi.F32.IN.RowInst.atanpifAny, Atanpi.F32.IN.RowInst.asinpifAny,
   Atanpi.F32.IN.RowInst.acospifAny, Atanpi.F32.IN.Gen.any, Atanpi.F32.IN.AsinGen.any,
   Atanpi.F32.IN.NoFma.acospifAny,
   Erf.F32.IN.Row.Gen.any, Erf.F32.IN.Row.Gen.anyNoFma,
   Erfc.F32.IN.Row.Gen.any, Erfc.F32.IN.Row.Gen.anyNoFma,
   Tgamma.F32.IN.Gen.any, Tgamma.F32.IN.Gen.anyFull, Tgamma.F32.IN.Gen.anyNoFma,
   Lgamma.F32.IN.Gen.any, Lgamma.F32.IN.Gen.anyNoFma,
   Cbrt.F32.IN.Gen.any, Cbrt.F32.IN.Gen.anyNoFma, Rsqrt.F32.IN.Gen.any,
   Cbrt.F64.IN.Gen.any, Cbrt.F64.IN.Gen.anyNoFma,
   Rsqrt.F64.IN.Gen.any, Rsqrt.F64.IN.Gen.anyNoFma]

/-- The slow program of `mathri_lgammaf_p0`, in every rounding mode: run outside round-to-nearest
by the fast `mathri_lgammaf_p0` (`altModes32`), and where `|log |Γ(x)||` is small. -/
def lgammafAny : AnyMode32 :=
  Lgamma.anyLgammaf Lgamma.F32.P0.Gen.certified Lgamma.F32.P0.Gen.any
    "Mathri.Lgamma.F32.P0.Gen.any" (some "Mathri.TMD.lgammaf_cell")

/-- `mathri_lgammaf_p0` keeps its promise in every rounding mode: `mathri_lgammaf_p0_any` outside
round-to-nearest. -/
theorem lgammaf_p0_any (m : IR.Mode) :
    Lgamma.LgammaSpec32
      (Lgamma.F32.P0.GenFast.fast.fn.runAlt Lgamma.F32.P0.Gen.certified.fn m) 0 :=
  lgammafAny.alt_any (Lgamma.ofLgammaf Lgamma.F32.P0.GenFast.fast) rfl m

/-- Separate all-mode proofs of the SPMD programs of point rungs. -/
def anyModes32Spmd : List AnyMode32 :=
  [Asinh.anyAsinhf Asinh.F32.P0.Vector.asinhf_p0 Asinh.F32.P0.Vector.asinhf_p0_any
     "Mathri.Asinh.F32.P0.Vector.asinhf_p0_any",
   Asinh.anyAcoshf Asinh.F32.P0.Vector.acoshf_p0 Asinh.F32.P0.Vector.acoshf_p0_any
     "Mathri.Asinh.F32.P0.Vector.acoshf_p0_any",
   Asinh.anyAtanhf Asinh.F32.P0.Vector.atanhf_p0 Asinh.F32.P0.Vector.atanhf_p0_any
     "Mathri.Asinh.F32.P0.Vector.atanhf_p0_any"]

/-- The binary32 programs proved in every rounding mode (`Mathri.AnyMode32`): printed without the
rounding-mode guard. -/
def anyModes32 : List AnyMode32 :=
  [Cbrt.anyCbrtf Cbrt.F32.P16.Gen.p16 Cbrt.F32.P16.Gen.any
     "Mathri.Cbrt.F32.P16.Gen.any",
   Cbrt.anyCbrtf Cbrt.F32.P6.Gen.p6 Cbrt.F32.P6.Gen.any
     "Mathri.Cbrt.F32.P6.Gen.any",
   Cbrt.anyCbrtf Cbrt.F32.P3.Gen.p3 Cbrt.F32.P3.Gen.any
     "Mathri.Cbrt.F32.P3.Gen.any",
   Cbrt.anyCbrtf Cbrt.F32.P2.Gen.p2 Cbrt.F32.P2.Gen.any
     "Mathri.Cbrt.F32.P2.Gen.any",
   Exp2.anyExp2f Exp2.F32.P0.GenAny.certified Exp2.F32.P0.GenAny.any
     "Mathri.Exp2.F32.P0.GenAny.any" (some "Mathri.TMD.exp2f_cell"),
   Exp2.anyExp2f Exp2.F32.AnyMode.Inst.p6 Exp2.F32.AnyMode.Inst.p6_any
     "Mathri.Exp2.F32.AnyMode.Inst.p6_any" (some "Mathri.TMD.exp2f_cell"),
   Exp2.anyExp2f Exp2.F32.AnyMode.Inst.p16 Exp2.F32.AnyMode.Inst.p16_any
     "Mathri.Exp2.F32.AnyMode.Inst.p16_any" (some "Mathri.TMD.exp2f_cell"),
   Exp2.anyExp2f Exp2.F32.AnyMode.Inst.p20 Exp2.F32.AnyMode.Inst.p20_any
     "Mathri.Exp2.F32.AnyMode.Inst.p20_any" (some "Mathri.TMD.exp2f_cell"),
   Exp2.anyExp2f Exp2.F32.P0.GenAny.dir Exp2.F32.P0.GenAny.dir_any
     "Mathri.Exp2.F32.P0.GenAny.dir_any" (some "Mathri.TMD.exp2f_cell"),
   Exp.anyExpf Exp.F32.P0.GenAny.certified Exp.F32.P0.GenAny.any
     "Mathri.Exp.F32.P0.GenAny.any" (some "Mathri.TMD.expf_cell"),
   Exp.anyExpf Exp.F32.AnyMode.Inst.p6 Exp.F32.AnyMode.Inst.p6_any
     "Mathri.Exp.F32.AnyMode.Inst.p6_any" (some "Mathri.TMD.expf_cell"),
   Exp.anyExpf Exp.F32.AnyMode.Inst.p16 Exp.F32.AnyMode.Inst.p16_any
     "Mathri.Exp.F32.AnyMode.Inst.p16_any" (some "Mathri.TMD.expf_cell"),
   Exp.anyExpf Exp.F32.AnyMode.Inst.p20 Exp.F32.AnyMode.Inst.p20_any
     "Mathri.Exp.F32.AnyMode.Inst.p20_any" (some "Mathri.TMD.expf_cell"),
   Exp.anyExpf Exp.F32.P0.GenAny.dir Exp.F32.P0.GenAny.dir_any
     "Mathri.Exp.F32.P0.GenAny.dir_any" (some "Mathri.TMD.expf_cell"),
   Exp10.anyExp10f Exp10.F32.P0.GenAny.certified Exp10.F32.P0.GenAny.any
     "Mathri.Exp10.F32.P0.GenAny.any" (some "Mathri.TMD.exp10f_cell"),
   Exp10.anyExp10f Exp10.F32.AnyMode.Inst.p7 Exp10.F32.AnyMode.Inst.p7_any
     "Mathri.Exp10.F32.AnyMode.Inst.p7_any" (some "Mathri.TMD.exp10f_cell"),
   Exp10.anyExp10f Exp10.F32.AnyMode.Inst.p16 Exp10.F32.AnyMode.Inst.p16_any
     "Mathri.Exp10.F32.AnyMode.Inst.p16_any" (some "Mathri.TMD.exp10f_cell"),
   Exp10.anyExp10f Exp10.F32.AnyMode.Inst.p20 Exp10.F32.AnyMode.Inst.p20_any
     "Mathri.Exp10.F32.AnyMode.Inst.p20_any" (some "Mathri.TMD.exp10f_cell"),
   Exp10.anyExp10f Exp10.F32.P0.GenAny.dir Exp10.F32.P0.GenAny.dir_any
     "Mathri.Exp10.F32.P0.GenAny.dir_any" (some "Mathri.TMD.exp10f_cell"),
   Log.anyLogf Log.F32.P0.Gen.certified Log.F32.P0.Gen.any "Mathri.Log.F32.P0.Gen.any",
    Log.anyLogf Log.F32.P5.Gen.p5 Log.F32.P5.Gen.any "Mathri.Log.F32.P5.Gen.any",
    Log.anyLogf Log.F32.P16.Gen.p16 Log.F32.P16.Gen.any "Mathri.Log.F32.P16.Gen.any",
    Log.anyLogf Log.F32.P19.Gen.p19 Log.F32.P19.Gen.any "Mathri.Log.F32.P19.Gen.any",
    Log2.anyLog2f Log2.F32.P5.Gen.p5 Log2.F32.P5.Gen.any "Mathri.Log2.F32.P5.Gen.any",
    Log2.anyLog2f Log2.F32.P16.Gen.p16 Log2.F32.P16.Gen.any "Mathri.Log2.F32.P16.Gen.any",
    Log2.anyLog2f Log2.F32.P19.Gen.p19 Log2.F32.P19.Gen.any "Mathri.Log2.F32.P19.Gen.any",
    Log10.anyLog10f Log10.F32.P5.Gen.p5 Log10.F32.P5.Gen.any "Mathri.Log10.F32.P5.Gen.any",
    Log10.anyLog10f Log10.F32.P17.Gen.p17 Log10.F32.P17.Gen.any "Mathri.Log10.F32.P17.Gen.any",
    Log10.anyLog10f Log10.F32.P20.Gen.p20 Log10.F32.P20.Gen.any "Mathri.Log10.F32.P20.Gen.any",
    Log1p.anyLog1pf Log1p.F32.P16.Gen.log1pf_p16 Log1p.F32.P16.Gen.log1pf_p16_any
     "Mathri.Log1p.F32.P16.Gen.log1pf_p16_any",
    Log2p1.anyLog2p1f Log2p1.F32.P16.Gen.p16 Log2p1.F32.P16.Gen.p16_any "Mathri.Log2p1.F32.P16.Gen.p16_any",
    Log10p1.anyLog10p1f Log10p1.F32.P17.Gen.p17 Log10p1.F32.P17.Gen.p17_any "Mathri.Log10p1.F32.P17.Gen.p17_any",
    Sinh.anySinhf Sinh.F32.P0.DirTab.sinhf_p0 Sinh.F32.P0.DirTab.sinhf_any
     "Mathri.Sinh.F32.P0.DirTab.sinhf_any",
    Sinh.anyCoshf Sinh.F32.P0.DirTab.coshf_p0 Sinh.F32.P0.DirTab.coshf_any
     "Mathri.Sinh.F32.P0.DirTab.coshf_any",
   Sinh.anyTanhf Sinh.F32.P0.Inst.tanhf_p0 Sinh.F32.P0.Inst.tanhf_p0_any
     "Mathri.Sinh.F32.P0.Inst.tanhf_p0_any",
   Tan.anyTanf Tan.F32.P0.Gen.certified Tan.F32.P0.Gen.any "Mathri.Tan.F32.P0.Gen.any",
   Sin.anySinf Sin.F32.P0.GenAny.certified Sin.F32.P0.GenAny.any "Mathri.Sin.F32.P0.GenAny.any",
   Cos.anyCosf Cos.F32.P0.GenAny.certified Cos.F32.P0.GenAny.any "Mathri.Cos.F32.P0.GenAny.any",
   Pi.anyPi32 Pi.F32.P0.AnyInst.sinpif_p0 Pi.F32.P0.AnyInst.sinpif_p0_any
     "Mathri.Pi.F32.P0.AnyInst.sinpif_p0_any",
   Pi.anyPi32 Pi.F32.P0.AnyInst.cospif_p0 Pi.F32.P0.AnyInst.cospif_p0_any
     "Mathri.Pi.F32.P0.AnyInst.cospif_p0_any",
   Pi.anyPi32 Pi.F32.P0.AnyInst.tanpif_p0 Pi.F32.P0.AnyInst.tanpif_p0_any
     "Mathri.Pi.F32.P0.AnyInst.tanpif_p0_any",
   Atan.anyAtanf Atan.F32.P0.Inst.atanf_p0 Atan.F32.P0.Inst.atanf_p0_any
     "Mathri.Atan.F32.P0.Inst.atanf_p0_any",
   Atan.anyAtanf Atan.F32.P0.DirInst.atanf_p0 Atan.F32.P0.DirInst.any
     "Mathri.Atan.F32.P0.DirInst.any" (some "Mathri.TMD.atanf_cell"),
   Atan.anyAtanf Atan.F32.P0.RowDirInst.atanf_p0 Atan.F32.P0.RowDirInst.any
     "Mathri.Atan.F32.P0.RowDirInst.any" (some "Mathri.TMD.atanf_cell"),
   atanfAny,
   asinfAny,
   acosfAny,
   Asinh.anyAsinhf Asinh.F32.P0.Inst.asinhf_p0 Asinh.F32.P0.Inst.asinhf_p0_any
     "Mathri.Asinh.F32.P0.Inst.asinhf_p0_any",
   Asinh.anyAcoshf Asinh.F32.P0.Inst.acoshf_p0 Asinh.F32.P0.Inst.acoshf_p0_any
     "Mathri.Asinh.F32.P0.Inst.acoshf_p0_any",
   Asinh.anyAtanhf Asinh.F32.P0.Inst.atanhf_p0 Asinh.F32.P0.Inst.atanhf_p0_any
     "Mathri.Asinh.F32.P0.Inst.atanhf_p0_any",
   Asinh.anyAtanhf Asinh.F32.P2.Diff.atanhf_p2_diff Asinh.F32.P2.Diff.atanhf_p2_diff_any
     "Mathri.Asinh.F32.P2.Diff.atanhf_p2_diff_any",
   Expm1.anyExpm1f Expm1.F32.P0.Gen.certified Expm1.F32.P0.Gen.any "Mathri.Expm1.F32.P0.Gen.any",
   Expm1.anyExpm1f Expm1.F32.P0.GenTab.dir Expm1.F32.P0.GenTab.dir_any
     "Mathri.Expm1.F32.P0.GenTab.dir_any" (some "Mathri.TMD.expm1f_cell"),
   Expm1.anyExpm1f Expm1.F32.QuickInst.p0 Expm1.F32.QuickInst.p0_any
     "Mathri.Expm1.F32.QuickInst.p0_any" (some "Mathri.TMD.expm1f_cell"),
   Exp2m1.anyExp2m1f Exp2m1.F32.P0.GenTab.dir Exp2m1.F32.P0.GenTab.dir_any
     "Mathri.Exp2m1.F32.P0.GenTab.dir_any" (some "Mathri.TMD.exp2m1f_cell"),
   Exp2m1.anyExp2m1f Exp2m1.F32.QuickInst.p0 Exp2m1.F32.QuickInst.p0_any
     "Mathri.Exp2m1.F32.QuickInst.p0_any" (some "Mathri.TMD.exp2m1f_cell"),
   Exp10m1.anyExp10m1f Exp10m1.F32.P0.GenTab.dir Exp10m1.F32.P0.GenTab.dir_any
     "Mathri.Exp10m1.F32.P0.GenTab.dir_any" (some "Mathri.TMD.exp10m1f_cell"),
   Exp10m1.anyExp10m1f Exp10m1.F32.QuickInst.p0 Exp10m1.F32.QuickInst.p0_any
     "Mathri.Exp10m1.F32.QuickInst.p0_any" (some "Mathri.TMD.exp10m1f_cell"),
   Log10.anyLog10f Log10.F32.P0.Gen.certified Log10.F32.P0.Gen.any "Mathri.Log10.F32.P0.Gen.any",
   Log1p.anyLog1pf Log1p.F32.P0.Inst.log1pf_p0 Log1p.F32.P0.Inst.log1pf_p0_any
     "Mathri.Log1p.F32.P0.Inst.log1pf_p0_any",
   Log2p1.anyLog2p1f Log2p1.F32.P0.Gen.certified Log2p1.F32.P0.Gen.any
     "Mathri.Log2p1.F32.P0.Gen.any",
   Log10p1.anyLog10p1f Log10p1.F32.Inst.log10p1f_p0 Log10p1.F32.Inst.log10p1f_p0_any
     "Mathri.Log10p1.F32.Inst.log10p1f_p0_any",
   Erf.anyErff Erf.F32.P0.Gen.certified Erf.F32.P0.Gen.any "Mathri.Erf.F32.P0.Gen.any",
   Tgamma.anyTgammaf Tgamma.F32.P0.GenFma.certified Tgamma.F32.P0.GenFma.any
     "Mathri.Tgamma.F32.P0.GenFma.any",
   Rsqrt.anyRsqrtf Rsqrt.F32.P2.Gen.certified Rsqrt.F32.P2.Gen.certified_any
     "Mathri.Rsqrt.F32.P2.Gen.certified_any",
   lgammafAny]

/-- The binary32 programs of two arguments proved in every rounding mode (`Mathri.AnyMode32Of2`):
printed without the rounding-mode guard. -/
def anyModes32Of2 : List AnyMode32Of2 :=
  [Atan2.anyAtan2f Atan2.F32.P0.Gen.certified Atan2.F32.P0.Gen.any "Mathri.Atan2.F32.P0.Gen.any",
   Atan2.anyAtan2f Atan2.F32.P0.RowAny.certified Atan2.F32.P0.RowAny.any
     "Mathri.Atan2.F32.P0.RowAny.any"]

/-- Separate all-mode proofs of the FMA-free SPMD programs of point rungs. -/
def anyModes32SpmdNoFma : List AnyMode32 :=
  [Asinh.anyAsinhf Asinh.F32.P0.Vector.asinhf_p0NoFma Asinh.F32.P0.Vector.asinhf_p0NoFma_any
     "Mathri.Asinh.F32.P0.Vector.asinhf_p0NoFma_any",
   Asinh.anyAcoshf Asinh.F32.P0.Vector.acoshf_p0NoFma Asinh.F32.P0.Vector.acoshf_p0NoFma_any
     "Mathri.Asinh.F32.P0.Vector.acoshf_p0NoFma_any",
   Asinh.anyAtanhf Asinh.F32.P0.Vector.atanhf_p0NoFma Asinh.F32.P0.Vector.atanhf_p0NoFma_any
     "Mathri.Asinh.F32.P0.Vector.atanhf_p0NoFma_any"]

/-- The programs of FMA-free ladders (`Fam.ladderNoFma`, `Fam.workNoFma`) proved in every rounding
mode, each as the program it is (`Mathri.AnyMode32`): printed without the rounding-mode guard too,
where `anyModes32` covers only the program with FMA of the same name, if any. -/
def anyModes32NoFma : List AnyMode32 :=
  [Tgamma.anyTgammaf Tgamma.F32.P0.Gen.certified Tgamma.F32.P0.Gen.any
     "Mathri.Tgamma.F32.P0.Gen.any",
   Cbrt.anyCbrtf Cbrt.F32.P16.Gen.p16NoFma Cbrt.F32.P16.Gen.noFma_any
     "Mathri.Cbrt.F32.P16.Gen.noFma_any",
   Cbrt.anyCbrtf Cbrt.F32.P11.Gen.p11NoFma Cbrt.F32.P11.Gen.noFma_any
     "Mathri.Cbrt.F32.P11.Gen.noFma_any",
   Cbrt.anyCbrtf Cbrt.F32.P2.Gen.p2NoFma Cbrt.F32.P2.Gen.noFma_any
     "Mathri.Cbrt.F32.P2.Gen.noFma_any",
   Exp2.anyExp2f Exp2.F32.P0.NoFma.certified Exp2.F32.P0.NoFma.any
     "Mathri.Exp2.F32.P0.NoFma.any",
   Exp2.anyExp2f Exp2.F32.P0.GenDir.noFma Exp2.F32.P0.GenDir.noFma_any
     "Mathri.Exp2.F32.P0.GenDir.noFma_any" (some "Mathri.TMD.exp2f_cell"),
   Exp2.anyExp2f Exp2.F32.P0.GenDirScalar.noFma Exp2.F32.P0.GenDirScalar.noFma_any
     "Mathri.Exp2.F32.P0.GenDirScalar.noFma_any" (some "Mathri.TMD.exp2f_cell"),
   Exp.anyExpf Exp.F32.P0.GenDir.noFma Exp.F32.P0.GenDir.noFma_any
     "Mathri.Exp.F32.P0.GenDir.noFma_any" (some "Mathri.TMD.expf_cell"),
   Exp.anyExpf Exp.F32.P0.GenDirScalar.noFma Exp.F32.P0.GenDirScalar.noFma_any
     "Mathri.Exp.F32.P0.GenDirScalar.noFma_any" (some "Mathri.TMD.expf_cell"),
   Exp10.anyExp10f Exp10.F32.P0.GenDir.noFma Exp10.F32.P0.GenDir.noFma_any
     "Mathri.Exp10.F32.P0.GenDir.noFma_any" (some "Mathri.TMD.exp10f_cell"),
   Exp10.anyExp10f Exp10.F32.P0.GenDirScalar.noFma Exp10.F32.P0.GenDirScalar.noFma_any
     "Mathri.Exp10.F32.P0.GenDirScalar.noFma_any" (some "Mathri.TMD.exp10f_cell"),
   Sinh.anySinhf Sinh.F32.P0.Inst.sinhf_p0NoFma Sinh.F32.P0.Inst.sinhf_p0NoFma_any
     "Mathri.Sinh.F32.P0.Inst.sinhf_p0NoFma_any",
   Sinh.anyCoshf Sinh.F32.P0.Inst.coshf_p0NoFma Sinh.F32.P0.Inst.coshf_p0NoFma_any
     "Mathri.Sinh.F32.P0.Inst.coshf_p0NoFma_any",
   Sinh.anySinhf Sinh.F32.P0.DirInst.sinhf_p0 Sinh.F32.P0.DirInst.sinhf_any
     "Mathri.Sinh.F32.P0.DirInst.sinhf_any",
   Sinh.anyCoshf Sinh.F32.P0.DirInst.coshf_p0 Sinh.F32.P0.DirInst.coshf_any
     "Mathri.Sinh.F32.P0.DirInst.coshf_any",
   Sinh.anyTanhf Sinh.F32.P0.Inst.tanhf_p0NoFma Sinh.F32.P0.Inst.tanhf_p0NoFma_any
     "Mathri.Sinh.F32.P0.Inst.tanhf_p0NoFma_any",
   Tan.anyTanf Tan.F32.P0.NoFma.certified Tan.F32.P0.NoFma.any "Mathri.Tan.F32.P0.NoFma.any",
   Sin.anySinf Sin.F32.P0.NoFma.certified Sin.F32.P0.NoFma.any "Mathri.Sin.F32.P0.NoFma.any",
   Cos.anyCosf Cos.F32.P0.NoFma.certified Cos.F32.P0.NoFma.any "Mathri.Cos.F32.P0.NoFma.any",
   Sin.anySinf Sin.F32.P0.GenAny.noFma Sin.F32.P0.GenAny.noFma_any
     "Mathri.Sin.F32.P0.GenAny.noFma_any",
   Cos.anyCosf Cos.F32.P0.GenAny.noFma Cos.F32.P0.GenAny.noFma_any
     "Mathri.Cos.F32.P0.GenAny.noFma_any",
   Pi.anyPi32 Pi.F32.P0.Inst.sinpif_p0NoFma Pi.F32.P0.Inst.sinpif_p0NoFma_any
     "Mathri.Pi.F32.P0.Inst.sinpif_p0NoFma_any",
   Pi.anyPi32 Pi.F32.P0.Inst.cospif_p0NoFma Pi.F32.P0.Inst.cospif_p0NoFma_any
     "Mathri.Pi.F32.P0.Inst.cospif_p0NoFma_any",
   Pi.anyPi32 Pi.F32.P0.Inst.tanpif_p0NoFma Pi.F32.P0.Inst.tanpif_p0NoFma_any
     "Mathri.Pi.F32.P0.Inst.tanpif_p0NoFma_any",
   Asinh.anyAsinhf Asinh.F32.P0.Inst.asinhf_p0NoFma Asinh.F32.P0.Inst.asinhf_p0NoFma_any
     "Mathri.Asinh.F32.P0.Inst.asinhf_p0NoFma_any",
   Asinh.anyAcoshf Asinh.F32.P0.Inst.acoshf_p0NoFma Asinh.F32.P0.Inst.acoshf_p0NoFma_any
     "Mathri.Asinh.F32.P0.Inst.acoshf_p0NoFma_any",
   Asinh.anyAtanhf Asinh.F32.P0.Inst.atanhf_p0NoFma Asinh.F32.P0.Inst.atanhf_p0NoFma_any
     "Mathri.Asinh.F32.P0.Inst.atanhf_p0NoFma_any",
   Expm1.anyExpm1f Expm1.F32.P0.Gen.noFma Expm1.F32.P0.Gen.noFma_any
     "Mathri.Expm1.F32.P0.Gen.noFma_any",
   Exp2m1.anyExp2m1f Exp2m1.F32.P0.GenDir.certified Exp2m1.F32.P0.GenDir.any
     "Mathri.Exp2m1.F32.P0.GenDir.any" (some "Mathri.TMD.exp2m1f_cell"),
   Exp10m1.anyExp10m1f Exp10m1.F32.P0.GenDir.certified Exp10m1.F32.P0.GenDir.any
     "Mathri.Exp10m1.F32.P0.GenDir.any" (some "Mathri.TMD.exp10m1f_cell"),
   Log1p.anyLog1pf Log1p.F32.P0.Inst.log1pf_p0NoFma Log1p.F32.P0.Inst.log1pf_p0NoFma_any
     "Mathri.Log1p.F32.P0.Inst.log1pf_p0NoFma_any",
   Log2p1.anyLog2p1f Log2p1.F32.P0.Gen.noFma Log2p1.F32.P0.Gen.noFma_any
     "Mathri.Log2p1.F32.P0.Gen.noFma_any"]

/-- The FMA-free variants of programs of two arguments proved in every rounding mode
(`Mathri.AnyMode32Of2`): printed without the rounding-mode guard, as `anyModes32NoFma`. -/
def anyModes32Of2NoFma : List AnyMode32Of2 :=
  [Atan2.anyAtan2f Atan2.F32.P0.Gen.noFma Atan2.F32.P0.Gen.noFma_any
     "Mathri.Atan2.F32.P0.Gen.noFma_any"]

/-- The SPMD `mathri_exp2f_p0` keeps its promise in every rounding mode: `mathri_exp2f_p0_dir` outside
round-to-nearest, on the axiom `Mathri.TMD.exp2f_cell`. -/
theorem exp2f_p0_any (m : IR.Mode) :
    Exp2.Exp2Spec32 (Exp2.F32.P0.GenTab.certified.fn.runAlt Exp2.F32.P0.GenAny.dir.fn m) 0 :=
  Exp2.exp2f_alt _ _ Exp2.F32.P0.GenAny.dir_any (by decide) m

/-- The SPMD `mathri_expf_p0` keeps its promise in every rounding mode: `mathri_expf_p0_dir` outside
round-to-nearest, on the axiom `Mathri.TMD.expf_cell`. -/
theorem expf_p0_any (m : IR.Mode) :
    Exp.ExpSpec32 (Exp.F32.P0.GenTab.certified.fn.runAlt Exp.F32.P0.GenAny.dir.fn m) 0 :=
  Exp.expf_alt _ _ Exp.F32.P0.GenAny.dir_any (by decide) m

/-- The SPMD `mathri_exp10f_p0` keeps its promise in every rounding mode: `mathri_exp10f_p0_dir` outside
round-to-nearest, on the axiom `Mathri.TMD.exp10f_cell`. -/
theorem exp10f_p0_any (m : IR.Mode) :
    Exp10.Exp10Spec32 (Exp10.F32.P0.GenTab.certified.fn.runAlt Exp10.F32.P0.GenAny.dir.fn m)
      0 :=
  Exp10.exp10f_alt _ _ Exp10.F32.P0.GenAny.dir_any (by decide) m

/-- The SPMD `mathri_exp2f_p1` keeps its promise in every rounding mode: `mathri_exp2f_p0_dir` outside
round-to-nearest, on the axiom `Mathri.TMD.exp2f_cell`. -/
theorem exp2f_p1_any (m : IR.Mode) :
    Exp2.Exp2Spec32 (Exp2.F32.Inst.p1.fn.runAlt Exp2.F32.P0.GenAny.dir.fn m) 1 :=
  Exp2.exp2f_alt _ _ Exp2.F32.P0.GenAny.dir_any (by decide) m

/-- The SPMD `mathri_exp2f_p6` keeps its promise in every rounding mode: `mathri_exp2f_p0_dir` outside
round-to-nearest, on the axiom `Mathri.TMD.exp2f_cell`. -/
theorem exp2f_p6_any (m : IR.Mode) :
    Exp2.Exp2Spec32 (Exp2.F32.P6.Gen.p6.fn.runAlt Exp2.F32.P0.GenAny.dir.fn m) 6 :=
  Exp2.exp2f_alt _ _ Exp2.F32.P0.GenAny.dir_any (by decide) m

/-- The SPMD `mathri_exp2f_p20` keeps its promise in every rounding mode: `mathri_exp2f_p0_dir` outside
round-to-nearest, on the axiom `Mathri.TMD.exp2f_cell`. -/
theorem exp2f_p20_any (m : IR.Mode) :
    Exp2.Exp2Spec32 (Exp2.F32.P20.Gen.p20.fn.runAlt Exp2.F32.P0.GenAny.dir.fn m) 20 :=
  Exp2.exp2f_alt _ _ Exp2.F32.P0.GenAny.dir_any (by decide) m

/-- The SPMD `mathri_exp2f_p16` keeps its promise in every rounding mode: `mathri_exp2f_p0_dir` outside
round-to-nearest, on the axiom `Mathri.TMD.exp2f_cell`. -/
theorem exp2f_p16_any (m : IR.Mode) :
    Exp2.Exp2Spec32 (Exp2.F32.P16.Gen.p16.fn.runAlt Exp2.F32.P0.GenAny.dir.fn m) 16 :=
  Exp2.exp2f_alt _ _ Exp2.F32.P0.GenAny.dir_any (by decide) m

/-- The SPMD `mathri_expf_p1` keeps its promise in every rounding mode: `mathri_expf_p0_dir` outside
round-to-nearest, on the axiom `Mathri.TMD.expf_cell`. -/
theorem expf_p1_any (m : IR.Mode) :
    Exp.ExpSpec32 (Exp.F32.Inst.p1.fn.runAlt Exp.F32.P0.GenAny.dir.fn m) 1 :=
  Exp.expf_alt _ _ Exp.F32.P0.GenAny.dir_any (by decide) m

/-- The SPMD `mathri_expf_p6` keeps its promise in every rounding mode: `mathri_expf_p0_dir` outside
round-to-nearest, on the axiom `Mathri.TMD.expf_cell`. -/
theorem expf_p6_any (m : IR.Mode) :
    Exp.ExpSpec32 (Exp.F32.P6.Gen.p6.fn.runAlt Exp.F32.P0.GenAny.dir.fn m) 6 :=
  Exp.expf_alt _ _ Exp.F32.P0.GenAny.dir_any (by decide) m

/-- The SPMD `mathri_expf_p20` keeps its promise in every rounding mode: `mathri_expf_p0_dir` outside
round-to-nearest, on the axiom `Mathri.TMD.expf_cell`. -/
theorem expf_p20_any (m : IR.Mode) :
    Exp.ExpSpec32 (Exp.F32.P20.Gen.p20.fn.runAlt Exp.F32.P0.GenAny.dir.fn m) 20 :=
  Exp.expf_alt _ _ Exp.F32.P0.GenAny.dir_any (by decide) m

/-- The FMA-free `mathri_expf_p20` keeps its promise in every rounding mode: the FMA-free
`mathri_expf_p0_dir` outside round-to-nearest, on the axiom `Mathri.TMD.expf_cell`. -/
theorem expf_p20nf_any (m : IR.Mode) :
    Exp.ExpSpec32 (Exp.F32.P20.Gen.p20NoFma.fn.runAlt Exp.F32.P0.GenDir.noFma.fn m) 20 :=
  Exp.expf_alt _ _ Exp.F32.P0.GenDir.noFma_any (by decide) m

/-- The SPMD `mathri_expf_p16` keeps its promise in every rounding mode: `mathri_expf_p0_dir` outside
round-to-nearest, on the axiom `Mathri.TMD.expf_cell`. -/
theorem expf_p16_any (m : IR.Mode) :
    Exp.ExpSpec32 (Exp.F32.P16.Gen.p16.fn.runAlt Exp.F32.P0.GenAny.dir.fn m) 16 :=
  Exp.expf_alt _ _ Exp.F32.P0.GenAny.dir_any (by decide) m

/-- `mathri_expm1f_p0_tab` keeps its promise in every rounding mode: `mathri_expm1f_p0_tab_dir`
outside round-to-nearest, on the axiom `Mathri.TMD.expm1f_cell`. -/
theorem expm1f_p0_tab_any (m : IR.Mode) :
    Expm1.Expm1Spec32
      (Expm1.F32.P0.GenTab.certified.fn.runAlt Expm1.F32.P0.GenTab.dir.fn m) 0 :=
  Expm1.expm1f_alt Expm1.F32.P0.GenTab.certified Expm1.F32.P0.GenTab.dir
    Expm1.F32.P0.GenTab.dir_any (by decide) m

/-- `mathri_expm1f_p3` keeps its promise in every rounding mode: `mathri_expm1f_p0_tab_dir` outside
round-to-nearest, on the axiom `Mathri.TMD.expm1f_cell`. -/
theorem expm1f_p3_any (m : IR.Mode) :
    Expm1.Expm1Spec32
      (Expm1.F32.P3.Gen.p3.fn.runAlt Expm1.F32.P0.GenTab.dir.fn m) 3 :=
  Expm1.expm1f_alt Expm1.F32.P3.Gen.p3 Expm1.F32.P0.GenTab.dir
    Expm1.F32.P0.GenTab.dir_any (by decide) m

/-- `mathri_expm1f_p14` keeps its promise in every rounding mode: `mathri_expm1f_p0_tab_dir` outside
round-to-nearest, on the axiom `Mathri.TMD.expm1f_cell`. -/
theorem expm1f_p14_any (m : IR.Mode) :
    Expm1.Expm1Spec32
      (Expm1.F32.P14.Gen.p14.fn.runAlt Expm1.F32.P0.GenTab.dir.fn m) 14 :=
  Expm1.expm1f_alt Expm1.F32.P14.Gen.p14 Expm1.F32.P0.GenTab.dir
    Expm1.F32.P0.GenTab.dir_any (by decide) m

/-- `mathri_expm1f_p0_scalar` keeps its promise in every rounding mode: `mathri_expm1f_p0_any` outside
round-to-nearest, on the axiom `Mathri.TMD.expm1f_cell`. -/
theorem expm1f_p0_scalar_any (m : IR.Mode) :
    Expm1.Expm1Spec32 (Expm1.F32.QuickInst.p0rn.fn.runAlt Expm1.F32.QuickInst.p0.fn m) 0 :=
  Expm1.expm1f_alt Expm1.F32.QuickInst.p0rn Expm1.F32.QuickInst.p0 Expm1.F32.QuickInst.p0_any (by decide) m

/-- `mathri_expm1f_p14_scalar` keeps its promise in every rounding mode: `mathri_expm1f_p0_any` outside
round-to-nearest, on the axiom `Mathri.TMD.expm1f_cell`. -/
theorem expm1f_p14_scalar_any (m : IR.Mode) :
    Expm1.Expm1Spec32 (Expm1.F32.QuickInst.p14.fn.runAlt Expm1.F32.QuickInst.p0.fn m) 14 :=
  Expm1.expm1f_alt Expm1.F32.QuickInst.p14 Expm1.F32.QuickInst.p0 Expm1.F32.QuickInst.p0_any (by decide) m

/-- The FMA-free `mathri_expm1f_p0_tab` keeps its promise in every rounding mode: the FMA-free
`mathri_expm1f_p0` outside round-to-nearest. -/
theorem expm1f_p0_tabnf_any (m : IR.Mode) :
    Expm1.Expm1Spec32 (Expm1.F32.P0.GenTab.noFma.fn.runAlt Expm1.F32.P0.Gen.noFma.fn m) 0 :=
  Expm1.expm1f_alt Expm1.F32.P0.GenTab.noFma Expm1.F32.P0.Gen.noFma Expm1.F32.P0.Gen.noFma_any (by decide) m

/-- The FMA-free `mathri_expm1f_p3` keeps its promise in every rounding mode: the FMA-free
`mathri_expm1f_p0` outside round-to-nearest. -/
theorem expm1f_p3nf_any (m : IR.Mode) :
    Expm1.Expm1Spec32 (Expm1.F32.P3.NoFma.certified.fn.runAlt Expm1.F32.P0.Gen.noFma.fn m) 3 :=
  Expm1.expm1f_alt Expm1.F32.P3.NoFma.certified Expm1.F32.P0.Gen.noFma
    Expm1.F32.P0.Gen.noFma_any (by decide) m

/-- The FMA-free `mathri_expm1f_p14` keeps its promise in every rounding mode: the FMA-free
`mathri_expm1f_p0` outside round-to-nearest. -/
theorem expm1f_p14nf_any (m : IR.Mode) :
    Expm1.Expm1Spec32 (Expm1.F32.P14.NoFma.certified.fn.runAlt Expm1.F32.P0.Gen.noFma.fn m) 14 :=
  Expm1.expm1f_alt Expm1.F32.P14.NoFma.certified Expm1.F32.P0.Gen.noFma
    Expm1.F32.P0.Gen.noFma_any (by decide) m

/-- `mathri_exp2m1f_p0_tab` keeps its promise in every rounding mode: `mathri_exp2m1f_p0_tab_dir`
outside round-to-nearest, on the axiom `Mathri.TMD.exp2m1f_cell`. -/
theorem exp2m1f_p0_tab_any (m : IR.Mode) :
    Exp2m1.Exp2m1Spec32
      (Exp2m1.F32.P0.GenTab.certified.fn.runAlt Exp2m1.F32.P0.GenTab.dir.fn m) 0 :=
  Exp2m1.exp2m1f_alt Exp2m1.F32.P0.GenTab.certified Exp2m1.F32.P0.GenTab.dir
    Exp2m1.F32.P0.GenTab.dir_any (by decide) m

/-- `mathri_exp2m1f_p3` keeps its promise in every rounding mode: `mathri_exp2m1f_p0_tab_dir`
outside round-to-nearest, on the axiom `Mathri.TMD.exp2m1f_cell`. -/
theorem exp2m1f_p3_any (m : IR.Mode) :
    Exp2m1.Exp2m1Spec32
      (Exp2m1.F32.P3.Gen.p3.fn.runAlt Exp2m1.F32.P0.GenTab.dir.fn m) 3 :=
  Exp2m1.exp2m1f_alt Exp2m1.F32.P3.Gen.p3 Exp2m1.F32.P0.GenTab.dir
    Exp2m1.F32.P0.GenTab.dir_any (by decide) m

/-- `mathri_exp2m1f_p14` keeps its promise in every rounding mode: `mathri_exp2m1f_p0_tab_dir`
outside round-to-nearest, on the axiom `Mathri.TMD.exp2m1f_cell`. -/
theorem exp2m1f_p14_any (m : IR.Mode) :
    Exp2m1.Exp2m1Spec32
      (Exp2m1.F32.P14.Gen.p14.fn.runAlt Exp2m1.F32.P0.GenTab.dir.fn m) 14 :=
  Exp2m1.exp2m1f_alt Exp2m1.F32.P14.Gen.p14 Exp2m1.F32.P0.GenTab.dir
    Exp2m1.F32.P0.GenTab.dir_any (by decide) m

/-- `mathri_exp2m1f_p0_scalar` keeps its promise in every rounding mode: `mathri_exp2m1f_p0_any` outside
round-to-nearest, on the axiom `Mathri.TMD.exp2m1f_cell`. -/
theorem exp2m1f_p0_scalar_any (m : IR.Mode) :
    Exp2m1.Exp2m1Spec32 (Exp2m1.F32.QuickInst.p0rn.fn.runAlt Exp2m1.F32.QuickInst.p0.fn m) 0 :=
  Exp2m1.exp2m1f_alt Exp2m1.F32.QuickInst.p0rn Exp2m1.F32.QuickInst.p0 Exp2m1.F32.QuickInst.p0_any (by decide) m

/-- `mathri_exp2m1f_p14_scalar` keeps its promise in every rounding mode: `mathri_exp2m1f_p0_any` outside
round-to-nearest, on the axiom `Mathri.TMD.exp2m1f_cell`. -/
theorem exp2m1f_p14_scalar_any (m : IR.Mode) :
    Exp2m1.Exp2m1Spec32 (Exp2m1.F32.QuickInst.p14.fn.runAlt Exp2m1.F32.QuickInst.p0.fn m) 14 :=
  Exp2m1.exp2m1f_alt Exp2m1.F32.QuickInst.p14 Exp2m1.F32.QuickInst.p0 Exp2m1.F32.QuickInst.p0_any (by decide) m

/-- The FMA-free `mathri_exp2m1f_p0_tab` keeps its promise in every rounding mode: 
`mathri_exp2m1f_p0_dir` outside round-to-nearest, on the axiom `Mathri.TMD.exp2m1f_cell`. -/
theorem exp2m1f_p0_tabnf_any (m : IR.Mode) :
    Exp2m1.Exp2m1Spec32 (Exp2m1.F32.P0.GenTab.noFma.fn.runAlt Exp2m1.F32.P0.GenDir.certified.fn m) 0 :=
  Exp2m1.exp2m1f_alt Exp2m1.F32.P0.GenTab.noFma Exp2m1.F32.P0.GenDir.certified Exp2m1.F32.P0.GenDir.any (by decide) m

/-- The FMA-free `mathri_exp2m1f_p3` keeps its promise in every rounding mode:
`mathri_exp2m1f_p0_dir` outside round-to-nearest, on the axiom `Mathri.TMD.exp2m1f_cell`. -/
theorem exp2m1f_p3nf_any (m : IR.Mode) :
    Exp2m1.Exp2m1Spec32
      (Exp2m1.F32.P3.NoFma.certified.fn.runAlt Exp2m1.F32.P0.GenDir.certified.fn m) 3 :=
  Exp2m1.exp2m1f_alt Exp2m1.F32.P3.NoFma.certified Exp2m1.F32.P0.GenDir.certified
    Exp2m1.F32.P0.GenDir.any (by decide) m

/-- The FMA-free `mathri_exp2m1f_p14` keeps its promise in every rounding mode:
`mathri_exp2m1f_p0_dir` outside round-to-nearest, on the axiom `Mathri.TMD.exp2m1f_cell`. -/
theorem exp2m1f_p14nf_any (m : IR.Mode) :
    Exp2m1.Exp2m1Spec32
      (Exp2m1.F32.P14.NoFma.certified.fn.runAlt Exp2m1.F32.P0.GenDir.certified.fn m) 14 :=
  Exp2m1.exp2m1f_alt Exp2m1.F32.P14.NoFma.certified Exp2m1.F32.P0.GenDir.certified
    Exp2m1.F32.P0.GenDir.any (by decide) m

/-- `mathri_exp10m1f_p0_tab` keeps its promise in every rounding mode: `mathri_exp10m1f_p0_tab_dir`
outside round-to-nearest, on the axiom `Mathri.TMD.exp10m1f_cell`. -/
theorem exp10m1f_p0_tab_any (m : IR.Mode) :
    Exp10m1.Exp10m1Spec32
      (Exp10m1.F32.P0.GenTab.certified.fn.runAlt Exp10m1.F32.P0.GenTab.dir.fn m) 0 :=
  Exp10m1.exp10m1f_alt Exp10m1.F32.P0.GenTab.certified Exp10m1.F32.P0.GenTab.dir
    Exp10m1.F32.P0.GenTab.dir_any (by decide) m

/-- `mathri_exp10m1f_p4` keeps its promise in every rounding mode: `mathri_exp10m1f_p0_tab_dir`
outside round-to-nearest, on the axiom `Mathri.TMD.exp10m1f_cell`. -/
theorem exp10m1f_p4_any (m : IR.Mode) :
    Exp10m1.Exp10m1Spec32
      (Exp10m1.F32.P4.Gen.p4.fn.runAlt Exp10m1.F32.P0.GenTab.dir.fn m) 4 :=
  Exp10m1.exp10m1f_alt Exp10m1.F32.P4.Gen.p4 Exp10m1.F32.P0.GenTab.dir
    Exp10m1.F32.P0.GenTab.dir_any (by decide) m

/-- `mathri_exp10m1f_p14` keeps its promise in every rounding mode: `mathri_exp10m1f_p0_tab_dir`
outside round-to-nearest, on the axiom `Mathri.TMD.exp10m1f_cell`. -/
theorem exp10m1f_p14_any (m : IR.Mode) :
    Exp10m1.Exp10m1Spec32
      (Exp10m1.F32.P14.Gen.p14.fn.runAlt Exp10m1.F32.P0.GenTab.dir.fn m) 14 :=
  Exp10m1.exp10m1f_alt Exp10m1.F32.P14.Gen.p14 Exp10m1.F32.P0.GenTab.dir
    Exp10m1.F32.P0.GenTab.dir_any (by decide) m

/-- `mathri_exp10m1f_p0_scalar` keeps its promise in every rounding mode: `mathri_exp10m1f_p0_any` outside
round-to-nearest, on the axiom `Mathri.TMD.exp10m1f_cell`. -/
theorem exp10m1f_p0_scalar_any (m : IR.Mode) :
    Exp10m1.Exp10m1Spec32 (Exp10m1.F32.QuickInst.p0rn.fn.runAlt Exp10m1.F32.QuickInst.p0.fn m) 0 :=
  Exp10m1.exp10m1f_alt Exp10m1.F32.QuickInst.p0rn Exp10m1.F32.QuickInst.p0 Exp10m1.F32.QuickInst.p0_any (by decide) m

/-- `mathri_exp10m1f_p14_scalar` keeps its promise in every rounding mode: `mathri_exp10m1f_p0_any` outside
round-to-nearest, on the axiom `Mathri.TMD.exp10m1f_cell`. -/
theorem exp10m1f_p14_scalar_any (m : IR.Mode) :
    Exp10m1.Exp10m1Spec32 (Exp10m1.F32.QuickInst.p14.fn.runAlt Exp10m1.F32.QuickInst.p0.fn m) 14 :=
  Exp10m1.exp10m1f_alt Exp10m1.F32.QuickInst.p14 Exp10m1.F32.QuickInst.p0 Exp10m1.F32.QuickInst.p0_any (by decide) m

/-- The FMA-free `mathri_exp10m1f_p0_tab` keeps its promise in every rounding mode: 
`mathri_exp10m1f_p0_dir` outside round-to-nearest, on the axiom `Mathri.TMD.exp10m1f_cell`. -/
theorem exp10m1f_p0_tabnf_any (m : IR.Mode) :
    Exp10m1.Exp10m1Spec32 (Exp10m1.F32.P0.GenTab.noFma.fn.runAlt Exp10m1.F32.P0.GenDir.certified.fn m) 0 :=
  Exp10m1.exp10m1f_alt Exp10m1.F32.P0.GenTab.noFma Exp10m1.F32.P0.GenDir.certified Exp10m1.F32.P0.GenDir.any (by decide) m

/-- The FMA-free `mathri_exp10m1f_p4` keeps its promise in every rounding mode:
`mathri_exp10m1f_p0_dir` outside round-to-nearest, on the axiom `Mathri.TMD.exp10m1f_cell`. -/
theorem exp10m1f_p4nf_any (m : IR.Mode) :
    Exp10m1.Exp10m1Spec32
      (Exp10m1.F32.P4.NoFma.certified.fn.runAlt Exp10m1.F32.P0.GenDir.certified.fn m) 4 :=
  Exp10m1.exp10m1f_alt Exp10m1.F32.P4.NoFma.certified Exp10m1.F32.P0.GenDir.certified
    Exp10m1.F32.P0.GenDir.any (by decide) m

/-- The FMA-free `mathri_exp10m1f_p14` keeps its promise in every rounding mode:
`mathri_exp10m1f_p0_dir` outside round-to-nearest, on the axiom `Mathri.TMD.exp10m1f_cell`. -/
theorem exp10m1f_p14nf_any (m : IR.Mode) :
    Exp10m1.Exp10m1Spec32
      (Exp10m1.F32.P14.NoFma.certified.fn.runAlt Exp10m1.F32.P0.GenDir.certified.fn m) 14 :=
  Exp10m1.exp10m1f_alt Exp10m1.F32.P14.NoFma.certified Exp10m1.F32.P0.GenDir.certified
    Exp10m1.F32.P0.GenDir.any (by decide) m

/-- The SPMD `mathri_exp10f_p7` keeps its promise in every rounding mode: `mathri_exp10f_p0_dir` outside
round-to-nearest, on the axiom `Mathri.TMD.exp10f_cell`. -/
theorem exp10f_p7_any (m : IR.Mode) :
    Exp10.Exp10Spec32 (Exp10.F32.P7.Gen.p7.fn.runAlt Exp10.F32.P0.GenAny.dir.fn m) 7 :=
  Exp10.exp10f_alt _ _ Exp10.F32.P0.GenAny.dir_any (by decide) m

/-- The SPMD `mathri_exp10f_p20` keeps its promise in every rounding mode: `mathri_exp10f_p0_dir` outside
round-to-nearest, on the axiom `Mathri.TMD.exp10f_cell`. -/
theorem exp10f_p20_any (m : IR.Mode) :
    Exp10.Exp10Spec32 (Exp10.F32.P20.Gen.p20.fn.runAlt Exp10.F32.P0.GenAny.dir.fn m) 20 :=
  Exp10.exp10f_alt _ _ Exp10.F32.P0.GenAny.dir_any (by decide) m

/-- The FMA-free `mathri_exp10f_p20` keeps its promise in every rounding mode: the FMA-free
`mathri_exp10f_p0_dir` outside round-to-nearest, on the axiom `Mathri.TMD.exp10f_cell`. -/
theorem exp10f_p20nf_any (m : IR.Mode) :
    Exp10.Exp10Spec32 (Exp10.F32.P20.Gen.p20NoFma.fn.runAlt Exp10.F32.P0.GenDir.noFma.fn m) 20 :=
  Exp10.exp10f_alt _ _ Exp10.F32.P0.GenDir.noFma_any (by decide) m

/-- The SPMD `mathri_exp10f_p16` keeps its promise in every rounding mode: `mathri_exp10f_p0_dir` outside
round-to-nearest, on the axiom `Mathri.TMD.exp10f_cell`. -/
theorem exp10f_p16_any (m : IR.Mode) :
    Exp10.Exp10Spec32 (Exp10.F32.P16.Gen.p16.fn.runAlt Exp10.F32.P0.GenAny.dir.fn m) 16 :=
  Exp10.exp10f_alt _ _ Exp10.F32.P0.GenAny.dir_any (by decide) m

/-- The FMA-free `mathri_exp10f_p6` keeps its promise in every rounding mode: the FMA-free
`mathri_exp10f_p0_dir` outside round-to-nearest, on the axiom `Mathri.TMD.exp10f_cell`. -/
theorem exp10f_p6nf_any (m : IR.Mode) :
    Exp10.Exp10Spec32 (Exp10.F32.P6.NoFma.certified.fn.runAlt Exp10.F32.P0.GenDir.noFma.fn m) 6 :=
  Exp10.exp10f_alt _ _ Exp10.F32.P0.GenDir.noFma_any (by decide) m

/-- The FMA-free `mathri_exp10f_p16` keeps its promise in every rounding mode: the FMA-free
`mathri_exp10f_p0_dir` outside round-to-nearest, on the axiom `Mathri.TMD.exp10f_cell`. -/
theorem exp10f_p16nf_any (m : IR.Mode) :
    Exp10.Exp10Spec32 (Exp10.F32.P16.NoFma.certified.fn.runAlt Exp10.F32.P0.GenDir.noFma.fn m) 16 :=
  Exp10.exp10f_alt _ _ Exp10.F32.P0.GenDir.noFma_any (by decide) m

/-- The FMA-free `mathri_exp2f_p6` keeps its promise in every rounding mode: the FMA-free
`mathri_exp2f_p0_dir` outside round-to-nearest, on the axiom `Mathri.TMD.exp2f_cell`. -/
theorem exp2f_p6nf_any (m : IR.Mode) :
    Exp2.Exp2Spec32 (Exp2.F32.P6.NoFma.certified.fn.runAlt Exp2.F32.P0.GenDir.noFma.fn m) 6 :=
  Exp2.exp2f_alt _ _ Exp2.F32.P0.GenDir.noFma_any (by decide) m

/-- The FMA-free `mathri_exp2f_p20` keeps its promise in every rounding mode: the FMA-free
`mathri_exp2f_p0_dir` outside round-to-nearest, on the axiom `Mathri.TMD.exp2f_cell`. -/
theorem exp2f_p20nf_any (m : IR.Mode) :
    Exp2.Exp2Spec32 (Exp2.F32.P20.Gen.p20NoFma.fn.runAlt Exp2.F32.P0.GenDir.noFma.fn m) 20 :=
  Exp2.exp2f_alt _ _ Exp2.F32.P0.GenDir.noFma_any (by decide) m

/-- The FMA-free `mathri_exp2f_p16` keeps its promise in every rounding mode: the FMA-free
`mathri_exp2f_p0_dir` outside round-to-nearest, on the axiom `Mathri.TMD.exp2f_cell`. -/
theorem exp2f_p16nf_any (m : IR.Mode) :
    Exp2.Exp2Spec32 (Exp2.F32.P16.NoFma.certified.fn.runAlt Exp2.F32.P0.GenDir.noFma.fn m) 16 :=
  Exp2.exp2f_alt _ _ Exp2.F32.P0.GenDir.noFma_any (by decide) m

/-- The FMA-free `mathri_expf_p6` keeps its promise in every rounding mode: the FMA-free
`mathri_expf_p0_dir` outside round-to-nearest, on the axiom `Mathri.TMD.expf_cell`. -/
theorem expf_p6nf_any (m : IR.Mode) :
    Exp.ExpSpec32 (Exp.F32.P6.NoFma.certified.fn.runAlt Exp.F32.P0.GenDir.noFma.fn m) 6 :=
  Exp.expf_alt _ _ Exp.F32.P0.GenDir.noFma_any (by decide) m

/-- The FMA-free `mathri_expf_p16` keeps its promise in every rounding mode: the FMA-free
`mathri_expf_p0_dir` outside round-to-nearest, on the axiom `Mathri.TMD.expf_cell`. -/
theorem expf_p16nf_any (m : IR.Mode) :
    Exp.ExpSpec32 (Exp.F32.P16.NoFma.certified.fn.runAlt Exp.F32.P0.GenDir.noFma.fn m) 16 :=
  Exp.expf_alt _ _ Exp.F32.P0.GenDir.noFma_any (by decide) m

/-- `mathri_sinf_p0` keeps its promise in every rounding mode: `mathri_sinf_p0_any` outside
round-to-nearest. -/
theorem sinf_p0_any (m : IR.Mode) :
    Sin.SinSpecFull (Sin.F32.P0.Gen.certified.fn.runAlt Sin.F32.P0.GenAny.certified.fn m) 0 :=
  Sin.sinf_alt _ _ Sin.F32.P0.GenAny.any (by decide) m

/-- The FMA-free `mathri_sinf_p0_scalar` keeps its promise in every rounding mode: the FMA-free
`mathri_sinf_p0_any` outside round-to-nearest. -/
theorem sinf_p0_nf_any (m : IR.Mode) :
    Sin.SinSpecFull (NoFma.sinfP0.fn.runAlt Sin.F32.P0.GenAny.noFma.fn m) 0 :=
  Sin.sinf_alt _ _ Sin.F32.P0.GenAny.noFma_any (by decide) m

/-- The FMA-free `mathri_sinf_p0_row` keeps its promise in every rounding mode: the FMA-free
`mathri_sinf_p0_any` outside round-to-nearest. -/
theorem sinf_p0_row_any (m : IR.Mode) :
    Sin.SinSpecFull (Sin.F32.P0.GenRow.certified.fn.runAlt Sin.F32.P0.GenAny.noFma.fn m) 0 :=
  Sin.sinf_alt _ _ Sin.F32.P0.GenAny.noFma_any (by decide) m

/-- The FMA-free `mathri_sinf_p3` keeps its promise in every rounding mode: the FMA-free
`mathri_sinf_p0_any` outside round-to-nearest. -/
theorem sinf_p3_nf_any (m : IR.Mode) :
    Sin.SinSpecFull (Sin.F32.P3.NoFma.Gen.certified.fn.runAlt Sin.F32.P0.GenAny.noFma.fn m) 3 :=
  Sin.sinf_alt _ _ Sin.F32.P0.GenAny.noFma_any (by decide) m

/-- `mathri_sinf_p0_scalar` keeps its promise in every rounding mode: `mathri_sinf_p0_any` outside
round-to-nearest. -/
theorem sinf_p0_scalar_any (m : IR.Mode) :
    Sin.SinSpecFull (Sin.F32.P0.GenScalar.certified.fn.runAlt Sin.F32.P0.GenAny.certified.fn m) 0 :=
  Sin.sinf_alt _ _ Sin.F32.P0.GenAny.any (by decide) m

/-- `mathri_sinf_p3_scalar` keeps its promise in every rounding mode: `mathri_sinf_p0_any` outside
round-to-nearest. -/
theorem sinf_p3_scalar_any (m : IR.Mode) :
    Sin.SinSpecFull (Sin.F32.P3.GenScalar.certified.fn.runAlt Sin.F32.P0.GenAny.certified.fn m) 3 :=
  Sin.sinf_alt _ _ Sin.F32.P0.GenAny.any (by decide) m

/-- `mathri_sinf_p12_scalar` keeps its promise in every rounding mode: `mathri_sinf_p0_any` outside
round-to-nearest. -/
theorem sinf_p12_scalar_any (m : IR.Mode) :
    Sin.SinSpecFull (Sin.F32.P12.GenScalar.certified.fn.runAlt Sin.F32.P0.GenAny.certified.fn m) 12 :=
  Sin.sinf_alt _ _ Sin.F32.P0.GenAny.any (by decide) m

/-- `mathri_sinf_p12` keeps its promise in every rounding mode: `mathri_sinf_p0_any` outside
round-to-nearest. -/
theorem sinf_p12_any (m : IR.Mode) :
    Sin.SinSpecFull (Sin.F32.P12.Gen.certified.fn.runAlt Sin.F32.P0.GenAny.certified.fn m) 12 :=
  Sin.sinf_alt _ _ Sin.F32.P0.GenAny.any (by decide) m

/-- `mathri_sinf_p3` keeps its promise in every rounding mode: `mathri_sinf_p0_any` outside
round-to-nearest. -/
theorem sinf_p3_any (m : IR.Mode) :
    Sin.SinSpecFull (Sin.F32.P3.Gen.certified.fn.runAlt Sin.F32.P0.GenAny.certified.fn m) 3 :=
  Sin.sinf_alt _ _ Sin.F32.P0.GenAny.any (by decide) m

/-- `mathri_tanf_p3` keeps its promise in every rounding mode: `mathri_tanf_p0` outside
round-to-nearest. -/
theorem tanf_p3_any (m : IR.Mode) :
    Tan.TanSpecFull (Tan.F32.P3.Gen.certified.fn.runAlt Tan.F32.P0.Gen.certified.fn m) 3 :=
  Tan.F32.P3.Gen.any m

/-- The FMA-free `mathri_tanf_p3` keeps its promise in every rounding mode: the FMA-free
`mathri_tanf_p0` outside round-to-nearest. -/
theorem tanf_p3_nf_any (m : IR.Mode) :
    Tan.TanSpecFull (Tan.F32.P3.NoFma.Gen.certified.fn.runAlt Tan.F32.P0.NoFma.certified.fn m) 3 :=
  Tan.F32.P3.NoFma.Gen.any m

/-- `mathri_cosf_p0` keeps its promise in every rounding mode: `mathri_cosf_p0_any` outside
round-to-nearest. -/
theorem cosf_p0_any (m : IR.Mode) :
    Cos.CosSpecFull (Cos.F32.P0.Gen.certified.fn.runAlt Cos.F32.P0.GenAny.certified.fn m) 0 :=
  Cos.cosf_alt _ _ Cos.F32.P0.GenAny.any (by decide) m

/-- The FMA-free `mathri_cosf_p0_scalar` keeps its promise in every rounding mode: the FMA-free
`mathri_cosf_p0_any` outside round-to-nearest. -/
theorem cosf_p0_nf_any (m : IR.Mode) :
    Cos.CosSpecFull (NoFma.cosfP0.fn.runAlt Cos.F32.P0.GenAny.noFma.fn m) 0 :=
  Cos.cosf_alt _ _ Cos.F32.P0.GenAny.noFma_any (by decide) m

/-- The FMA-free `mathri_cosf_p0_row` keeps its promise in every rounding mode: the FMA-free
`mathri_cosf_p0_any` outside round-to-nearest. -/
theorem cosf_p0_row_any (m : IR.Mode) :
    Cos.CosSpecFull (Cos.F32.P0.GenRow.certified.fn.runAlt Cos.F32.P0.GenAny.noFma.fn m) 0 :=
  Cos.cosf_alt _ _ Cos.F32.P0.GenAny.noFma_any (by decide) m

/-- The FMA-free `mathri_cosf_p4` keeps its promise in every rounding mode: the FMA-free
`mathri_cosf_p0_any` outside round-to-nearest. -/
theorem cosf_p4_nf_any (m : IR.Mode) :
    Cos.CosSpecFull (Cos.F32.P4.NoFma.Gen.certified.fn.runAlt Cos.F32.P0.GenAny.noFma.fn m) 4 :=
  Cos.cosf_alt _ _ Cos.F32.P0.GenAny.noFma_any (by decide) m

/-- `mathri_cosf_p0_scalar` keeps its promise in every rounding mode: `mathri_cosf_p0_any` outside
round-to-nearest. -/
theorem cosf_p0_scalar_any (m : IR.Mode) :
    Cos.CosSpecFull (Cos.F32.P0.GenScalar.certified.fn.runAlt Cos.F32.P0.GenAny.certified.fn m) 0 :=
  Cos.cosf_alt _ _ Cos.F32.P0.GenAny.any (by decide) m

/-- `mathri_cosf_p3_scalar` keeps its promise in every rounding mode: `mathri_cosf_p0_any` outside
round-to-nearest. -/
theorem cosf_p3_scalar_any (m : IR.Mode) :
    Cos.CosSpecFull (Cos.F32.P3.GenScalar.certified.fn.runAlt Cos.F32.P0.GenAny.certified.fn m) 3 :=
  Cos.cosf_alt _ _ Cos.F32.P0.GenAny.any (by decide) m

/-- `mathri_cosf_p12_scalar` keeps its promise in every rounding mode: `mathri_cosf_p0_any` outside
round-to-nearest. -/
theorem cosf_p12_scalar_any (m : IR.Mode) :
    Cos.CosSpecFull (Cos.F32.P12.GenScalar.certified.fn.runAlt Cos.F32.P0.GenAny.certified.fn m) 12 :=
  Cos.cosf_alt _ _ Cos.F32.P0.GenAny.any (by decide) m

/-- `mathri_cosf_p12` keeps its promise in every rounding mode: `mathri_cosf_p0_any` outside
round-to-nearest. -/
theorem cosf_p12_any (m : IR.Mode) :
    Cos.CosSpecFull (Cos.F32.P12.Gen.certified.fn.runAlt Cos.F32.P0.GenAny.certified.fn m) 12 :=
  Cos.cosf_alt _ _ Cos.F32.P0.GenAny.any (by decide) m

/-- `mathri_cosf_p3` keeps its promise in every rounding mode: `mathri_cosf_p0_any` outside
round-to-nearest. -/
theorem cosf_p3_any (m : IR.Mode) :
    Cos.CosSpecFull (Cos.F32.P3.Gen.certified.fn.runAlt Cos.F32.P0.GenAny.certified.fn m) 3 :=
  Cos.cosf_alt _ _ Cos.F32.P0.GenAny.any (by decide) m

/-- `mathri_sinpif_p0_row` keeps its promise in every rounding mode: `mathri_sinpif_p0` outside
round-to-nearest. -/
theorem sinpif_p0_row_any (m : IR.Mode) :
    Pi.PiSpec32 .sin (Pi.F32.P0.RowInst.sinpif_p0.fn.runAlt Pi.F32.P0.AnyInst.sinpif_p0.fn m) (some 0) :=
  Pi.pi32_alt Pi.F32.P0.RowInst.sinpif_p0 _
    (by simp only [Pi.F32.P0.AnyInst.sinpif_p0, Pi.F32.P0.RowInst.sinpif_p0])
    Pi.F32.P0.AnyInst.sinpif_p0_any
    (by
      simp only [Pi.F32.P0.AnyInst.sinpif_p0, Pi.F32.P0.RowInst.sinpif_p0, Acc.ofOpt, Acc.le]
      norm_num) m

/-- `mathri_sinpif_p0_wide` keeps its promise in every rounding mode: `mathri_sinpif_p0` outside
round-to-nearest. -/
theorem sinpif_p0_wide_any (m : IR.Mode) :
    Pi.PiSpec32 .sin (Pi.F32.P0.WideInst.sinpif_p0.fn.runAlt Pi.F32.P0.AnyInst.sinpif_p0.fn m) (some 0) :=
  Pi.pi32_alt Pi.F32.P0.WideInst.sinpif_p0 _
    (by simp only [Pi.F32.P0.AnyInst.sinpif_p0, Pi.F32.P0.WideInst.sinpif_p0])
    Pi.F32.P0.AnyInst.sinpif_p0_any
    (by
      simp only [Pi.F32.P0.AnyInst.sinpif_p0, Pi.F32.P0.WideInst.sinpif_p0, Acc.ofOpt, Acc.le]
      norm_num) m

/-- `mathri_sinpif_p11` keeps its promise in every rounding mode: `mathri_sinpif_p0` outside
round-to-nearest. -/
theorem sinpif_p11_any (m : IR.Mode) :
    Pi.PiSpec32 .sin (Pi.F32.P11.Inst.sinpif_p11.fn.runAlt Pi.F32.P0.AnyInst.sinpif_p0.fn m) (some 11) :=
  Pi.pi32_alt Pi.F32.P11.Inst.sinpif_p11 _
    (by simp only [Pi.F32.P0.AnyInst.sinpif_p0, Pi.F32.P11.Inst.sinpif_p11])
    Pi.F32.P0.AnyInst.sinpif_p0_any
    (by
      simp only [Pi.F32.P0.AnyInst.sinpif_p0, Pi.F32.P11.Inst.sinpif_p11, Acc.ofOpt, Acc.le]
      norm_num) m

/-- `mathri_cospif_p0_row` keeps its promise in every rounding mode: `mathri_cospif_p0` outside
round-to-nearest. -/
theorem cospif_p0_row_any (m : IR.Mode) :
    Pi.PiSpec32 .cos (Pi.F32.P0.RowInst.cospif_p0.fn.runAlt Pi.F32.P0.AnyInst.cospif_p0.fn m) (some 0) :=
  Pi.pi32_alt Pi.F32.P0.RowInst.cospif_p0 _
    (by simp only [Pi.F32.P0.AnyInst.cospif_p0, Pi.F32.P0.RowInst.cospif_p0])
    Pi.F32.P0.AnyInst.cospif_p0_any
    (by
      simp only [Pi.F32.P0.AnyInst.cospif_p0, Pi.F32.P0.RowInst.cospif_p0, Acc.ofOpt, Acc.le]
      norm_num) m

/-- `mathri_cospif_p0_wide` keeps its promise in every rounding mode: `mathri_cospif_p0` outside
round-to-nearest. -/
theorem cospif_p0_wide_any (m : IR.Mode) :
    Pi.PiSpec32 .cos (Pi.F32.P0.WideInst.cospif_p0.fn.runAlt Pi.F32.P0.AnyInst.cospif_p0.fn m) (some 0) :=
  Pi.pi32_alt Pi.F32.P0.WideInst.cospif_p0 _
    (by simp only [Pi.F32.P0.AnyInst.cospif_p0, Pi.F32.P0.WideInst.cospif_p0])
    Pi.F32.P0.AnyInst.cospif_p0_any
    (by
      simp only [Pi.F32.P0.AnyInst.cospif_p0, Pi.F32.P0.WideInst.cospif_p0, Acc.ofOpt, Acc.le]
      norm_num) m

/-- `mathri_cospif_p11` keeps its promise in every rounding mode: `mathri_cospif_p0` outside
round-to-nearest. -/
theorem cospif_p11_any (m : IR.Mode) :
    Pi.PiSpec32 .cos (Pi.F32.P11.Inst.cospif_p11.fn.runAlt Pi.F32.P0.AnyInst.cospif_p0.fn m) (some 11) :=
  Pi.pi32_alt Pi.F32.P11.Inst.cospif_p11 _
    (by simp only [Pi.F32.P0.AnyInst.cospif_p0, Pi.F32.P11.Inst.cospif_p11])
    Pi.F32.P0.AnyInst.cospif_p0_any
    (by
      simp only [Pi.F32.P0.AnyInst.cospif_p0, Pi.F32.P11.Inst.cospif_p11, Acc.ofOpt, Acc.le]
      norm_num) m

/-- `mathri_tanpif_p0_row` keeps its promise in every rounding mode: `mathri_tanpif_p0` outside
round-to-nearest. -/
theorem tanpif_p0_row_any (m : IR.Mode) :
    Pi.PiSpec32 .tan (Pi.F32.P0.RowInst.tanpif_p0.fn.runAlt Pi.F32.P0.AnyInst.tanpif_p0.fn m) (some 0) :=
  Pi.pi32_alt Pi.F32.P0.RowInst.tanpif_p0 _
    (by simp only [Pi.F32.P0.AnyInst.tanpif_p0, Pi.F32.P0.RowInst.tanpif_p0])
    Pi.F32.P0.AnyInst.tanpif_p0_any
    (by
      simp only [Pi.F32.P0.AnyInst.tanpif_p0, Pi.F32.P0.RowInst.tanpif_p0, Acc.ofOpt, Acc.le]
      norm_num) m

/-- `mathri_tanpif_p0_wide` keeps its promise in every rounding mode: `mathri_tanpif_p0` outside
round-to-nearest. -/
theorem tanpif_p0_wide_any (m : IR.Mode) :
    Pi.PiSpec32 .tan (Pi.F32.P0.WideInst.tanpif_p0.fn.runAlt Pi.F32.P0.AnyInst.tanpif_p0.fn m) (some 0) :=
  Pi.pi32_alt Pi.F32.P0.WideInst.tanpif_p0 _
    (by simp only [Pi.F32.P0.AnyInst.tanpif_p0, Pi.F32.P0.WideInst.tanpif_p0])
    Pi.F32.P0.AnyInst.tanpif_p0_any
    (by
      simp only [Pi.F32.P0.AnyInst.tanpif_p0, Pi.F32.P0.WideInst.tanpif_p0, Acc.ofOpt, Acc.le]
      norm_num) m

/-- `mathri_tanpif_p10` keeps its promise in every rounding mode: `mathri_tanpif_p0` outside
round-to-nearest. -/
theorem tanpif_p10_any (m : IR.Mode) :
    Pi.PiSpec32 .tan (Pi.F32.P10.Inst.tanpif_p10.fn.runAlt Pi.F32.P0.AnyInst.tanpif_p0.fn m) (some 10) :=
  Pi.pi32_alt Pi.F32.P10.Inst.tanpif_p10 _
    (by simp only [Pi.F32.P0.AnyInst.tanpif_p0, Pi.F32.P10.Inst.tanpif_p10])
    Pi.F32.P0.AnyInst.tanpif_p0_any
    (by
      simp only [Pi.F32.P0.AnyInst.tanpif_p0, Pi.F32.P10.Inst.tanpif_p10, Acc.ofOpt, Acc.le]
      norm_num) m

/-- `mathri_sinpif_p1` keeps its promise in every rounding mode: `mathri_sinpif_p0` outside
round-to-nearest. -/
theorem sinpif_p1_any (m : IR.Mode) :
    Pi.PiSpec32 .sin (Pi.F32.Inst.sinpif_p1.fn.runAlt Pi.F32.P0.AnyInst.sinpif_p0.fn m) (some 1) :=
  Pi.pi32_alt Pi.F32.Inst.sinpif_p1 _
    (by simp only [Pi.F32.P0.AnyInst.sinpif_p0, Pi.F32.Inst.sinpif_p1])
    Pi.F32.P0.AnyInst.sinpif_p0_any
    (by simp only [Pi.F32.P0.AnyInst.sinpif_p0, Pi.F32.Inst.sinpif_p1, Acc.ofOpt, Acc.le]; norm_num) m

/-- `mathri_cospif_p1` keeps its promise in every rounding mode: `mathri_cospif_p0` outside
round-to-nearest. -/
theorem cospif_p1_any (m : IR.Mode) :
    Pi.PiSpec32 .cos (Pi.F32.Inst.cospif_p1.fn.runAlt Pi.F32.P0.AnyInst.cospif_p0.fn m) (some 1) :=
  Pi.pi32_alt Pi.F32.Inst.cospif_p1 _
    (by simp only [Pi.F32.P0.AnyInst.cospif_p0, Pi.F32.Inst.cospif_p1])
    Pi.F32.P0.AnyInst.cospif_p0_any
    (by simp only [Pi.F32.P0.AnyInst.cospif_p0, Pi.F32.Inst.cospif_p1, Acc.ofOpt, Acc.le]; norm_num) m

/-- `mathri_tanpif_p3` keeps its promise in every rounding mode: `mathri_tanpif_p0` outside
round-to-nearest. -/
theorem tanpif_p3_any (m : IR.Mode) :
    Pi.PiSpec32 .tan (Pi.F32.Inst.tanpif_p3.fn.runAlt Pi.F32.P0.AnyInst.tanpif_p0.fn m) (some 3) :=
  Pi.pi32_alt Pi.F32.Inst.tanpif_p3 _
    (by simp only [Pi.F32.P0.AnyInst.tanpif_p0, Pi.F32.Inst.tanpif_p3])
    Pi.F32.P0.AnyInst.tanpif_p0_any
    (by simp only [Pi.F32.P0.AnyInst.tanpif_p0, Pi.F32.Inst.tanpif_p3, Acc.ofOpt, Acc.le]; norm_num) m

/-- `mathri_sinpif_p2` keeps its promise in every rounding mode: `mathri_sinpif_p0` outside
round-to-nearest. -/
theorem sinpif_p2_any (m : IR.Mode) :
    Pi.PiSpec32 .sin (Pi.F32.P2.Gen.sinpif_p2.fn.runAlt Pi.F32.P0.AnyInst.sinpif_p0.fn m) (some 2) :=
  Pi.pi32_alt Pi.F32.P2.Gen.sinpif_p2 _
    (by simp only [Pi.F32.P0.AnyInst.sinpif_p0, Pi.F32.P2.Gen.sinpif_p2])
    Pi.F32.P0.AnyInst.sinpif_p0_any
    (by simp only [Pi.F32.P0.AnyInst.sinpif_p0, Pi.F32.P2.Gen.sinpif_p2, Acc.ofOpt, Acc.le]
        norm_num) m

/-- `mathri_sinpif_p12` keeps its promise in every rounding mode: `mathri_sinpif_p0` outside
round-to-nearest. -/
theorem sinpif_p12_any (m : IR.Mode) :
    Pi.PiSpec32 .sin (Pi.F32.P12.Gen.sinpif_p12.fn.runAlt Pi.F32.P0.AnyInst.sinpif_p0.fn m)
      (some 12) :=
  Pi.pi32_alt Pi.F32.P12.Gen.sinpif_p12 _
    (by simp only [Pi.F32.P0.AnyInst.sinpif_p0, Pi.F32.P12.Gen.sinpif_p12])
    Pi.F32.P0.AnyInst.sinpif_p0_any
    (by simp only [Pi.F32.P0.AnyInst.sinpif_p0, Pi.F32.P12.Gen.sinpif_p12, Acc.ofOpt, Acc.le]
        norm_num) m

/-- `mathri_cospif_p2` keeps its promise in every rounding mode: `mathri_cospif_p0` outside
round-to-nearest. -/
theorem cospif_p2_any (m : IR.Mode) :
    Pi.PiSpec32 .cos (Pi.F32.P2.Gen.cospif_p2.fn.runAlt Pi.F32.P0.AnyInst.cospif_p0.fn m) (some 2) :=
  Pi.pi32_alt Pi.F32.P2.Gen.cospif_p2 _
    (by simp only [Pi.F32.P0.AnyInst.cospif_p0, Pi.F32.P2.Gen.cospif_p2])
    Pi.F32.P0.AnyInst.cospif_p0_any
    (by simp only [Pi.F32.P0.AnyInst.cospif_p0, Pi.F32.P2.Gen.cospif_p2, Acc.ofOpt, Acc.le]
        norm_num) m

/-- `mathri_cospif_p12` keeps its promise in every rounding mode: `mathri_cospif_p0` outside
round-to-nearest. -/
theorem cospif_p12_any (m : IR.Mode) :
    Pi.PiSpec32 .cos (Pi.F32.P12.Gen.cospif_p12.fn.runAlt Pi.F32.P0.AnyInst.cospif_p0.fn m)
      (some 12) :=
  Pi.pi32_alt Pi.F32.P12.Gen.cospif_p12 _
    (by simp only [Pi.F32.P0.AnyInst.cospif_p0, Pi.F32.P12.Gen.cospif_p12])
    Pi.F32.P0.AnyInst.cospif_p0_any
    (by simp only [Pi.F32.P0.AnyInst.cospif_p0, Pi.F32.P12.Gen.cospif_p12, Acc.ofOpt, Acc.le]
        norm_num) m

/-- `mathri_tanpif_p4` keeps its promise in every rounding mode: `mathri_tanpif_p0` outside
round-to-nearest. -/
theorem tanpif_p4_any (m : IR.Mode) :
    Pi.PiSpec32 .tan (Pi.F32.P4.Gen.tanpif_p4.fn.runAlt Pi.F32.P0.AnyInst.tanpif_p0.fn m) (some 4) :=
  Pi.pi32_alt Pi.F32.P4.Gen.tanpif_p4 _
    (by simp only [Pi.F32.P0.AnyInst.tanpif_p0, Pi.F32.P4.Gen.tanpif_p4])
    Pi.F32.P0.AnyInst.tanpif_p0_any
    (by simp only [Pi.F32.P0.AnyInst.tanpif_p0, Pi.F32.P4.Gen.tanpif_p4, Acc.ofOpt, Acc.le]
        norm_num) m

/-- `mathri_tanpif_p13` keeps its promise in every rounding mode: `mathri_tanpif_p0` outside
round-to-nearest. -/
theorem tanpif_p13_any (m : IR.Mode) :
    Pi.PiSpec32 .tan (Pi.F32.P13.Gen.tanpif_p13.fn.runAlt Pi.F32.P0.AnyInst.tanpif_p0.fn m)
      (some 13) :=
  Pi.pi32_alt Pi.F32.P13.Gen.tanpif_p13 _
    (by simp only [Pi.F32.P0.AnyInst.tanpif_p0, Pi.F32.P13.Gen.tanpif_p13])
    Pi.F32.P0.AnyInst.tanpif_p0_any
    (by simp only [Pi.F32.P0.AnyInst.tanpif_p0, Pi.F32.P13.Gen.tanpif_p13, Acc.ofOpt, Acc.le]
        norm_num) m

/-- `mathri_atanf_p1` keeps its promise in every rounding mode: `mathri_atanf_p0_dir` outside
round-to-nearest. -/
theorem atanf_p1_any (m : IR.Mode) :
    Atan.AtanSpec32 (Atan.F32.P1.Inst.atanf_p1.fn.runAlt Atan.F32.P0.DirInst.atanf_p0.fn m) 1 :=
  Atan.atanf_alt Atan.F32.P1.Inst.atanf_p1 Atan.F32.P0.DirInst.atanf_p0 Atan.F32.P0.DirInst.any (by decide) m

/-- `mathri_atanf_p4` keeps its promise in every rounding mode: `mathri_atanf_p0_dir` outside
round-to-nearest. -/
theorem atanf_p4_any (m : IR.Mode) :
    Atan.AtanSpec32 (Atan.F32.P4.Inst.atanf_p4.fn.runAlt Atan.F32.P0.DirInst.atanf_p0.fn m) 4 :=
  Atan.atanf_alt Atan.F32.P4.Inst.atanf_p4 Atan.F32.P0.DirInst.atanf_p0 Atan.F32.P0.DirInst.any (by decide) m

/-- `mathri_atanf_p13` keeps its promise in every rounding mode: `mathri_atanf_p0_dir` outside
round-to-nearest. -/
theorem atanf_p13_any (m : IR.Mode) :
    Atan.AtanSpec32 (Atan.F32.P13.Inst.atanf_p13.fn.runAlt Atan.F32.P0.DirInst.atanf_p0.fn m) 13 :=
  Atan.atanf_alt Atan.F32.P13.Inst.atanf_p13 Atan.F32.P0.DirInst.atanf_p0 Atan.F32.P0.DirInst.any (by decide) m

/-- `mathri_sinhf_p0` without FMA keeps its promise in every rounding mode:
`mathri_sinhf_p0_dir` outside round-to-nearest. -/
theorem sinhf_p0_nf_any (m : IR.Mode) :
    Sinh.SinhSpec32 (Sinh.F32.P0.NoFma.Inst.sinhf_p0.fn.runAlt Sinh.F32.P0.DirInst.sinhf_p0.fn m) 0 :=
  Sinh.sinhf_alt Sinh.F32.P0.NoFma.Inst.sinhf_p0
    Sinh.F32.P0.DirInst.sinhf_p0 Sinh.F32.P0.DirInst.sinhf_any (by decide) m

/-- The binary32 programs that run, outside round-to-nearest, a program of `anyModes32`
(`Mathri.AltMode32`): printed with `MATHRI_RM_ALT` in place of the guard. -/
def altModes32 : List AltMode32 :=
  [Erfc.altErfcf Erfc.F32.P5.Row.Gen.p5 Erfc.F32.CR.Any.certified0Fma Erfc.F32.CR.Any.anyFma
     "Mathri.Erfc.F32.CR.Any.anyFma" Erfc.F32.P5.Row.Gen.p5_any
     "Mathri.Erfc.F32.P5.Row.Gen.p5_any",
   Erfc.altErfcf Erfc.F32.P16.Row.Gen.p16 Erfc.F32.CR.Any.certified0Fma Erfc.F32.CR.Any.anyFma
     "Mathri.Erfc.F32.CR.Any.anyFma" Erfc.F32.P16.Row.Gen.p16_any
     "Mathri.Erfc.F32.P16.Row.Gen.p16_any",
   Erfc.altErfcf Erfc.F32.P5.Row.Gen.lanes Erfc.F32.CR.Any.certified0Fma Erfc.F32.CR.Any.anyFma
     "Mathri.Erfc.F32.CR.Any.anyFma" Erfc.F32.P5.Row.Gen.lanes_any
     "Mathri.Erfc.F32.P5.Row.Gen.lanes_any",
   Erfc.altErfcf Erfc.F32.P16.Row.Gen.lanes Erfc.F32.CR.Any.certified0Fma Erfc.F32.CR.Any.anyFma
     "Mathri.Erfc.F32.CR.Any.anyFma" Erfc.F32.P16.Row.Gen.lanes_any
     "Mathri.Erfc.F32.P16.Row.Gen.lanes_any",
   Erf.altErff Erf.F32.P2.Row.Gen.p2 Erf.F32.CR.Any.certified0Fma Erf.F32.CR.Any.anyFma
     "Mathri.Erf.F32.CR.Any.anyFma" Erf.F32.P2.Row.Gen.p2_any "Mathri.Erf.F32.P2.Row.Gen.p2_any",
   Erf.altErff Erf.F32.P16.Row.Gen.p16 Erf.F32.CR.Any.certified0Fma Erf.F32.CR.Any.anyFma
     "Mathri.Erf.F32.CR.Any.anyFma" Erf.F32.P16.Row.Gen.p16_any "Mathri.Erf.F32.P16.Row.Gen.p16_any",
   lgammafAny.alt (Lgamma.ofLgammaf Lgamma.F32.P0.GenFast.fast) rfl
     "Mathri.Registry.lgammaf_p0_any",
   Exp2.altExp2f Exp2.F32.P0.GenTab.certified Exp2.F32.P0.GenAny.dir Exp2.F32.P0.GenAny.dir_any
     "Mathri.Exp2.F32.P0.GenAny.dir_any" exp2f_p0_any "Mathri.Registry.exp2f_p0_any"
     (some "Mathri.TMD.exp2f_cell"),
   Exp.altExpf Exp.F32.P0.GenTab.certified Exp.F32.P0.GenAny.dir Exp.F32.P0.GenAny.dir_any
     "Mathri.Exp.F32.P0.GenAny.dir_any" expf_p0_any "Mathri.Registry.expf_p0_any"
     (some "Mathri.TMD.expf_cell"),
   Exp10.altExp10f Exp10.F32.P0.GenTab.certified Exp10.F32.P0.GenAny.dir
     Exp10.F32.P0.GenAny.dir_any
     "Mathri.Exp10.F32.P0.GenAny.dir_any" exp10f_p0_any "Mathri.Registry.exp10f_p0_any"
     (some "Mathri.TMD.exp10f_cell"),
   Exp2.altExp2f Exp2.F32.Inst.p1 Exp2.F32.P0.GenAny.dir Exp2.F32.P0.GenAny.dir_any
     "Mathri.Exp2.F32.P0.GenAny.dir_any" exp2f_p1_any "Mathri.Registry.exp2f_p1_any"
     (some "Mathri.TMD.exp2f_cell"),
   Exp2.altExp2f Exp2.F32.P6.Gen.p6 Exp2.F32.P0.GenAny.dir Exp2.F32.P0.GenAny.dir_any
     "Mathri.Exp2.F32.P0.GenAny.dir_any" exp2f_p6_any "Mathri.Registry.exp2f_p6_any"
     (some "Mathri.TMD.exp2f_cell"),
   Exp2.altExp2f Exp2.F32.P20.Gen.p20 Exp2.F32.P0.GenAny.dir Exp2.F32.P0.GenAny.dir_any
     "Mathri.Exp2.F32.P0.GenAny.dir_any" exp2f_p20_any "Mathri.Registry.exp2f_p20_any"
     (some "Mathri.TMD.exp2f_cell"),
   Exp2.altExp2f Exp2.F32.P16.Gen.p16 Exp2.F32.P0.GenAny.dir Exp2.F32.P0.GenAny.dir_any
     "Mathri.Exp2.F32.P0.GenAny.dir_any" exp2f_p16_any "Mathri.Registry.exp2f_p16_any"
     (some "Mathri.TMD.exp2f_cell"),
   Exp.altExpf Exp.F32.Inst.p1 Exp.F32.P0.GenAny.dir Exp.F32.P0.GenAny.dir_any
     "Mathri.Exp.F32.P0.GenAny.dir_any" expf_p1_any "Mathri.Registry.expf_p1_any"
     (some "Mathri.TMD.expf_cell"),
   Exp.altExpf Exp.F32.P6.Gen.p6 Exp.F32.P0.GenAny.dir Exp.F32.P0.GenAny.dir_any
     "Mathri.Exp.F32.P0.GenAny.dir_any" expf_p6_any "Mathri.Registry.expf_p6_any"
     (some "Mathri.TMD.expf_cell"),
   Exp.altExpf Exp.F32.P20.Gen.p20 Exp.F32.P0.GenAny.dir Exp.F32.P0.GenAny.dir_any
     "Mathri.Exp.F32.P0.GenAny.dir_any" expf_p20_any "Mathri.Registry.expf_p20_any"
     (some "Mathri.TMD.expf_cell"),
   Exp.altExpf Exp.F32.P16.Gen.p16 Exp.F32.P0.GenAny.dir Exp.F32.P0.GenAny.dir_any
     "Mathri.Exp.F32.P0.GenAny.dir_any" expf_p16_any "Mathri.Registry.expf_p16_any"
     (some "Mathri.TMD.expf_cell"),
   Expm1.altExpm1f Expm1.F32.P0.GenTab.certified Expm1.F32.P0.GenTab.dir
     Expm1.F32.P0.GenTab.dir_any "Mathri.Expm1.F32.P0.GenTab.dir_any"
     expm1f_p0_tab_any "Mathri.Registry.expm1f_p0_tab_any"
     (some "Mathri.TMD.expm1f_cell"),
   Expm1.altExpm1f Expm1.F32.P3.Gen.p3 Expm1.F32.P0.GenTab.dir
     Expm1.F32.P0.GenTab.dir_any "Mathri.Expm1.F32.P0.GenTab.dir_any"
     expm1f_p3_any "Mathri.Registry.expm1f_p3_any"
     (some "Mathri.TMD.expm1f_cell"),
   Expm1.altExpm1f Expm1.F32.QuickInst.p0rn Expm1.F32.QuickInst.p0
     Expm1.F32.QuickInst.p0_any "Mathri.Expm1.F32.QuickInst.p0_any"
     expm1f_p0_scalar_any "Mathri.Registry.expm1f_p0_scalar_any"
     (some "Mathri.TMD.expm1f_cell"),
   Expm1.altExpm1f Expm1.F32.QuickInst.p14 Expm1.F32.QuickInst.p0
     Expm1.F32.QuickInst.p0_any "Mathri.Expm1.F32.QuickInst.p0_any"
     expm1f_p14_scalar_any "Mathri.Registry.expm1f_p14_scalar_any"
     (some "Mathri.TMD.expm1f_cell"),
   Expm1.altExpm1f Expm1.F32.P14.Gen.p14 Expm1.F32.P0.GenTab.dir
     Expm1.F32.P0.GenTab.dir_any "Mathri.Expm1.F32.P0.GenTab.dir_any"
     expm1f_p14_any "Mathri.Registry.expm1f_p14_any"
     (some "Mathri.TMD.expm1f_cell"),
   Exp2m1.altExp2m1f Exp2m1.F32.P0.GenTab.certified Exp2m1.F32.P0.GenTab.dir
     Exp2m1.F32.P0.GenTab.dir_any "Mathri.Exp2m1.F32.P0.GenTab.dir_any"
     exp2m1f_p0_tab_any "Mathri.Registry.exp2m1f_p0_tab_any"
     (some "Mathri.TMD.exp2m1f_cell"),
   Exp2m1.altExp2m1f Exp2m1.F32.P3.Gen.p3 Exp2m1.F32.P0.GenTab.dir
     Exp2m1.F32.P0.GenTab.dir_any "Mathri.Exp2m1.F32.P0.GenTab.dir_any"
     exp2m1f_p3_any "Mathri.Registry.exp2m1f_p3_any"
     (some "Mathri.TMD.exp2m1f_cell"),
   Exp2m1.altExp2m1f Exp2m1.F32.QuickInst.p0rn Exp2m1.F32.QuickInst.p0
     Exp2m1.F32.QuickInst.p0_any "Mathri.Exp2m1.F32.QuickInst.p0_any"
     exp2m1f_p0_scalar_any "Mathri.Registry.exp2m1f_p0_scalar_any"
     (some "Mathri.TMD.exp2m1f_cell"),
   Exp2m1.altExp2m1f Exp2m1.F32.QuickInst.p14 Exp2m1.F32.QuickInst.p0
     Exp2m1.F32.QuickInst.p0_any "Mathri.Exp2m1.F32.QuickInst.p0_any"
     exp2m1f_p14_scalar_any "Mathri.Registry.exp2m1f_p14_scalar_any"
     (some "Mathri.TMD.exp2m1f_cell"),
   Exp2m1.altExp2m1f Exp2m1.F32.P14.Gen.p14 Exp2m1.F32.P0.GenTab.dir
     Exp2m1.F32.P0.GenTab.dir_any "Mathri.Exp2m1.F32.P0.GenTab.dir_any"
     exp2m1f_p14_any "Mathri.Registry.exp2m1f_p14_any"
     (some "Mathri.TMD.exp2m1f_cell"),
   Exp10m1.altExp10m1f Exp10m1.F32.P0.GenTab.certified Exp10m1.F32.P0.GenTab.dir
     Exp10m1.F32.P0.GenTab.dir_any "Mathri.Exp10m1.F32.P0.GenTab.dir_any"
     exp10m1f_p0_tab_any "Mathri.Registry.exp10m1f_p0_tab_any"
     (some "Mathri.TMD.exp10m1f_cell"),
   Exp10m1.altExp10m1f Exp10m1.F32.P4.Gen.p4 Exp10m1.F32.P0.GenTab.dir
     Exp10m1.F32.P0.GenTab.dir_any "Mathri.Exp10m1.F32.P0.GenTab.dir_any"
     exp10m1f_p4_any "Mathri.Registry.exp10m1f_p4_any"
     (some "Mathri.TMD.exp10m1f_cell"),
   Exp10m1.altExp10m1f Exp10m1.F32.QuickInst.p0rn Exp10m1.F32.QuickInst.p0
     Exp10m1.F32.QuickInst.p0_any "Mathri.Exp10m1.F32.QuickInst.p0_any"
     exp10m1f_p0_scalar_any "Mathri.Registry.exp10m1f_p0_scalar_any"
     (some "Mathri.TMD.exp10m1f_cell"),
   Exp10m1.altExp10m1f Exp10m1.F32.QuickInst.p14 Exp10m1.F32.QuickInst.p0
     Exp10m1.F32.QuickInst.p0_any "Mathri.Exp10m1.F32.QuickInst.p0_any"
     exp10m1f_p14_scalar_any "Mathri.Registry.exp10m1f_p14_scalar_any"
     (some "Mathri.TMD.exp10m1f_cell"),
   Exp10m1.altExp10m1f Exp10m1.F32.P14.Gen.p14 Exp10m1.F32.P0.GenTab.dir
     Exp10m1.F32.P0.GenTab.dir_any "Mathri.Exp10m1.F32.P0.GenTab.dir_any"
     exp10m1f_p14_any "Mathri.Registry.exp10m1f_p14_any"
     (some "Mathri.TMD.exp10m1f_cell"),
   Exp10.altExp10f Exp10.F32.P7.Gen.p7 Exp10.F32.P0.GenAny.dir Exp10.F32.P0.GenAny.dir_any
     "Mathri.Exp10.F32.P0.GenAny.dir_any" exp10f_p7_any "Mathri.Registry.exp10f_p7_any"
     (some "Mathri.TMD.exp10f_cell"),
   Exp10.altExp10f Exp10.F32.P20.Gen.p20 Exp10.F32.P0.GenAny.dir Exp10.F32.P0.GenAny.dir_any
     "Mathri.Exp10.F32.P0.GenAny.dir_any" exp10f_p20_any "Mathri.Registry.exp10f_p20_any"
     (some "Mathri.TMD.exp10f_cell"),
   Exp10.altExp10f Exp10.F32.P16.Gen.p16 Exp10.F32.P0.GenAny.dir Exp10.F32.P0.GenAny.dir_any
     "Mathri.Exp10.F32.P0.GenAny.dir_any" exp10f_p16_any "Mathri.Registry.exp10f_p16_any"
     (some "Mathri.TMD.exp10f_cell"),
   -- `logf`, where not proved in every mode: outside round-to-nearest, the `cr` program (`Mathri.Log.F32.CrAlt`)
   Log.altLogf Log.F32.P5.Gen.p5V Log.F32.CrAlt.logfFma Log.F32.CrAlt.logfFma_any
     "Mathri.Log.F32.CrAlt.logfFma_any" Log.F32.CrAlt.logf_p5V_any
       "Mathri.Log.F32.CrAlt.logf_p5V_any",
   Log.altLogf Log.F32.P16.Gen.p16V Log.F32.CrAlt.logfFma Log.F32.CrAlt.logfFma_any
     "Mathri.Log.F32.CrAlt.logfFma_any" Log.F32.CrAlt.logf_p16V_any
       "Mathri.Log.F32.CrAlt.logf_p16V_any",
   Log.altLogf Log.F32.P19.Gen.p19V Log.F32.CrAlt.logfFma Log.F32.CrAlt.logfFma_any
     "Mathri.Log.F32.CrAlt.logfFma_any" Log.F32.CrAlt.logf_p19V_any
       "Mathri.Log.F32.CrAlt.logf_p19V_any",
   Log.altLogf Log.F32.P1.Gen.p1 Log.F32.CrAlt.logfFma Log.F32.CrAlt.logfFma_any
     "Mathri.Log.F32.CrAlt.logfFma_any" Log.F32.CrAlt.logf_p1_any
       "Mathri.Log.F32.CrAlt.logf_p1_any",
   Log.altLogf Log.F32.P6.Gen.p6 Log.F32.CrAlt.logfFma Log.F32.CrAlt.logfFma_any
     "Mathri.Log.F32.CrAlt.logfFma_any" Log.F32.CrAlt.logf_p6_any
       "Mathri.Log.F32.CrAlt.logf_p6_any",
   -- `log1pf`: outside round-to-nearest, in SPMD code `p0`, faster on inputs of every magnitude, in scalar code the
   -- `cr` program (`Mathri.Log1p.F32.CrAlt`)
   Log1p.altLog1pf Log1p.F32.P6.Gen.log1pf_p6 Log1p.F32.P0.Inst.log1pf_p0
     Log1p.F32.P0.Inst.log1pf_p0_any "Mathri.Log1p.F32.P0.Inst.log1pf_p0_any"
     Log1p.F32.P6.Gen.log1pf_p6_any "Mathri.Log1p.F32.P6.Gen.log1pf_p6_any",
   Log1p.altLog1pf Log1p.F32.P6.GenH2.p6 Log1p.F32.CrAlt.log1pfFma Log1p.F32.CrAlt.log1pfFma_any
     "Mathri.Log1p.F32.CrAlt.log1pfFma_any" Log1p.F32.CrAlt.log1pf_p6H2_any
       "Mathri.Log1p.F32.CrAlt.log1pf_p6H2_any",
   -- `log2p1f`: outside round-to-nearest, the `cr` program (`Mathri.Log2p1.F32.CrAlt`)
   Log2p1.altLog2p1f Log2p1.F32.P6.Gen.p6 Log2p1.F32.CrAlt.log2p1fFma
     Log2p1.F32.CrAlt.log2p1fFma_any
     "Mathri.Log2p1.F32.CrAlt.log2p1fFma_any" Log2p1.F32.CrAlt.log2p1f_p6_any
       "Mathri.Log2p1.F32.CrAlt.log2p1f_p6_any",
   Log2p1.altLog2p1f Log2p1.F32.P6.GenH2.p6 Log2p1.F32.CrAlt.log2p1fFma
     Log2p1.F32.CrAlt.log2p1fFma_any
     "Mathri.Log2p1.F32.CrAlt.log2p1fFma_any" Log2p1.F32.P6.GenH2.p6_any
       "Mathri.Log2p1.F32.P6.GenH2.p6_any",
   -- `log10p1f`: outside round-to-nearest, the `cr` program (`Mathri.Log10p1.F32.CrAlt`)
   Log10p1.altLog10p1f Log10p1.F32.P7.Gen.p7 Log10p1.F32.CrAlt.log10p1fFma
     Log10p1.F32.CrAlt.log10p1fFma_any
     "Mathri.Log10p1.F32.CrAlt.log10p1fFma_any" Log10p1.F32.CrAlt.log10p1f_p7_any
       "Mathri.Log10p1.F32.CrAlt.log10p1f_p7_any",
   -- `log2f`, where not proved in every mode: outside round-to-nearest, the `cr` program (`Mathri.Log2.F32.CrAlt`)
   Log2.altLog2f Log2.F32.P5.Gen.p5V Log2.F32.CrAlt.log2fFma Log2.F32.CrAlt.log2fFma_any
     "Mathri.Log2.F32.CrAlt.log2fFma_any" Log2.F32.CrAlt.log2f_p5V_any
       "Mathri.Log2.F32.CrAlt.log2f_p5V_any",
   Log2.altLog2f Log2.F32.P16.Gen.p16V Log2.F32.CrAlt.log2fFma Log2.F32.CrAlt.log2fFma_any
     "Mathri.Log2.F32.CrAlt.log2fFma_any" Log2.F32.CrAlt.log2f_p16V_any
       "Mathri.Log2.F32.CrAlt.log2f_p16V_any",
   Log2.altLog2f Log2.F32.P19.Gen.p19V Log2.F32.CrAlt.log2fFma Log2.F32.CrAlt.log2fFma_any
     "Mathri.Log2.F32.CrAlt.log2fFma_any" Log2.F32.CrAlt.log2f_p19V_any
       "Mathri.Log2.F32.CrAlt.log2f_p19V_any",
   Log2.altLog2f Log2.F32.P1.Gen.p1 Log2.F32.CrAlt.log2fFma Log2.F32.CrAlt.log2fFma_any
     "Mathri.Log2.F32.CrAlt.log2fFma_any" Log2.F32.CrAlt.log2f_p1_any
       "Mathri.Log2.F32.CrAlt.log2f_p1_any",
   Log2.altLog2f Log2.F32.P6.Gen.p6 Log2.F32.CrAlt.log2fFma Log2.F32.CrAlt.log2fFma_any
     "Mathri.Log2.F32.CrAlt.log2fFma_any" Log2.F32.CrAlt.log2f_p6_any
       "Mathri.Log2.F32.CrAlt.log2f_p6_any",
   -- `log10f`, where not proved in every mode: outside round-to-nearest, the `cr` program (`Mathri.Log10.F32.CrAlt`)
   Log10.altLog10f Log10.F32.P5.Gen.p5V Log10.F32.CrAlt.log10fFma Log10.F32.CrAlt.log10fFma_any
     "Mathri.Log10.F32.CrAlt.log10fFma_any" Log10.F32.CrAlt.log10f_p5V_any
       "Mathri.Log10.F32.CrAlt.log10f_p5V_any",
   Log10.altLog10f Log10.F32.P17.Gen.p17V Log10.F32.CrAlt.log10fFma Log10.F32.CrAlt.log10fFma_any
     "Mathri.Log10.F32.CrAlt.log10fFma_any" Log10.F32.CrAlt.log10f_p17V_any
       "Mathri.Log10.F32.CrAlt.log10f_p17V_any",
   Log10.altLog10f Log10.F32.P20.Gen.p20V Log10.F32.CrAlt.log10fFma Log10.F32.CrAlt.log10fFma_any
     "Mathri.Log10.F32.CrAlt.log10fFma_any" Log10.F32.CrAlt.log10f_p20V_any
       "Mathri.Log10.F32.CrAlt.log10f_p20V_any",
   Log10.altLog10f Log10.F32.P7.Gen.p7 Log10.F32.CrAlt.log10fFma Log10.F32.CrAlt.log10fFma_any
     "Mathri.Log10.F32.CrAlt.log10fFma_any" Log10.F32.CrAlt.log10f_p7_any
       "Mathri.Log10.F32.CrAlt.log10f_p7_any",
   Sin.altSinf Sin.F32.P0.GenScalar.certified Sin.F32.P0.GenAny.certified Sin.F32.P0.GenAny.any
     "Mathri.Sin.F32.P0.GenAny.any" sinf_p0_scalar_any "Mathri.Registry.sinf_p0_scalar_any",
   Sin.altSinf Sin.F32.P0.Gen.certified Sin.F32.P0.GenAny.certified Sin.F32.P0.GenAny.any
     "Mathri.Sin.F32.P0.GenAny.any" sinf_p0_any "Mathri.Registry.sinf_p0_any",
   Sin.altSinf Sin.F32.P3.Gen.certified Sin.F32.P0.GenAny.certified Sin.F32.P0.GenAny.any
     "Mathri.Sin.F32.P0.GenAny.any" sinf_p3_any "Mathri.Registry.sinf_p3_any",
   Sin.altSinf Sin.F32.P3.GenScalar.certified Sin.F32.P0.GenAny.certified Sin.F32.P0.GenAny.any
     "Mathri.Sin.F32.P0.GenAny.any" sinf_p3_scalar_any "Mathri.Registry.sinf_p3_scalar_any",
   Sin.altSinf Sin.F32.P12.GenScalar.certified Sin.F32.P0.GenAny.certified Sin.F32.P0.GenAny.any
     "Mathri.Sin.F32.P0.GenAny.any" sinf_p12_scalar_any "Mathri.Registry.sinf_p12_scalar_any",
   Sin.altSinf Sin.F32.P12.Gen.certified Sin.F32.P0.GenAny.certified Sin.F32.P0.GenAny.any
     "Mathri.Sin.F32.P0.GenAny.any" sinf_p12_any "Mathri.Registry.sinf_p12_any",
   Tan.altTanf Tan.F32.P3.Gen.certified Tan.F32.P0.Gen.certified Tan.F32.P0.Gen.any
     "Mathri.Tan.F32.P0.Gen.any" tanf_p3_any "Mathri.Registry.tanf_p3_any",
   Cos.altCosf Cos.F32.P0.GenScalar.certified Cos.F32.P0.GenAny.certified Cos.F32.P0.GenAny.any
     "Mathri.Cos.F32.P0.GenAny.any" cosf_p0_scalar_any "Mathri.Registry.cosf_p0_scalar_any",
   Cos.altCosf Cos.F32.P0.Gen.certified Cos.F32.P0.GenAny.certified Cos.F32.P0.GenAny.any
     "Mathri.Cos.F32.P0.GenAny.any" cosf_p0_any "Mathri.Registry.cosf_p0_any",
   Cos.altCosf Cos.F32.P3.Gen.certified Cos.F32.P0.GenAny.certified Cos.F32.P0.GenAny.any
     "Mathri.Cos.F32.P0.GenAny.any" cosf_p3_any "Mathri.Registry.cosf_p3_any",
   Cos.altCosf Cos.F32.P3.GenScalar.certified Cos.F32.P0.GenAny.certified Cos.F32.P0.GenAny.any
     "Mathri.Cos.F32.P0.GenAny.any" cosf_p3_scalar_any "Mathri.Registry.cosf_p3_scalar_any",
   Cos.altCosf Cos.F32.P12.GenScalar.certified Cos.F32.P0.GenAny.certified Cos.F32.P0.GenAny.any
     "Mathri.Cos.F32.P0.GenAny.any" cosf_p12_scalar_any "Mathri.Registry.cosf_p12_scalar_any",
   Cos.altCosf Cos.F32.P12.Gen.certified Cos.F32.P0.GenAny.certified Cos.F32.P0.GenAny.any
     "Mathri.Cos.F32.P0.GenAny.any" cosf_p12_any "Mathri.Registry.cosf_p12_any",
   Pi.altPi32 Pi.F32.P0.RowInst.sinpif_p0 Pi.F32.P0.AnyInst.sinpif_p0
     Pi.F32.P0.AnyInst.sinpif_p0_any
     "Mathri.Pi.F32.P0.AnyInst.sinpif_p0_any" sinpif_p0_row_any
       "Mathri.Registry.sinpif_p0_row_any",
   Pi.altPi32 Pi.F32.P0.WideInst.sinpif_p0 Pi.F32.P0.AnyInst.sinpif_p0
     Pi.F32.P0.AnyInst.sinpif_p0_any
     "Mathri.Pi.F32.P0.AnyInst.sinpif_p0_any" sinpif_p0_wide_any
       "Mathri.Registry.sinpif_p0_wide_any",
   Pi.altPi32 Pi.F32.P11.Inst.sinpif_p11 Pi.F32.P0.AnyInst.sinpif_p0
     Pi.F32.P0.AnyInst.sinpif_p0_any
     "Mathri.Pi.F32.P0.AnyInst.sinpif_p0_any" sinpif_p11_any
       "Mathri.Registry.sinpif_p11_any",
   Pi.altPi32 Pi.F32.P0.RowInst.cospif_p0 Pi.F32.P0.AnyInst.cospif_p0
     Pi.F32.P0.AnyInst.cospif_p0_any
     "Mathri.Pi.F32.P0.AnyInst.cospif_p0_any" cospif_p0_row_any
       "Mathri.Registry.cospif_p0_row_any",
   Pi.altPi32 Pi.F32.P0.WideInst.cospif_p0 Pi.F32.P0.AnyInst.cospif_p0
     Pi.F32.P0.AnyInst.cospif_p0_any
     "Mathri.Pi.F32.P0.AnyInst.cospif_p0_any" cospif_p0_wide_any
       "Mathri.Registry.cospif_p0_wide_any",
   Pi.altPi32 Pi.F32.P11.Inst.cospif_p11 Pi.F32.P0.AnyInst.cospif_p0
     Pi.F32.P0.AnyInst.cospif_p0_any
     "Mathri.Pi.F32.P0.AnyInst.cospif_p0_any" cospif_p11_any
       "Mathri.Registry.cospif_p11_any",
   Pi.altPi32 Pi.F32.P0.RowInst.tanpif_p0 Pi.F32.P0.AnyInst.tanpif_p0
     Pi.F32.P0.AnyInst.tanpif_p0_any
     "Mathri.Pi.F32.P0.AnyInst.tanpif_p0_any" tanpif_p0_row_any
       "Mathri.Registry.tanpif_p0_row_any",
   Pi.altPi32 Pi.F32.P0.WideInst.tanpif_p0 Pi.F32.P0.AnyInst.tanpif_p0
     Pi.F32.P0.AnyInst.tanpif_p0_any
     "Mathri.Pi.F32.P0.AnyInst.tanpif_p0_any" tanpif_p0_wide_any
       "Mathri.Registry.tanpif_p0_wide_any",
   Pi.altPi32 Pi.F32.P10.Inst.tanpif_p10 Pi.F32.P0.AnyInst.tanpif_p0
     Pi.F32.P0.AnyInst.tanpif_p0_any
     "Mathri.Pi.F32.P0.AnyInst.tanpif_p0_any" tanpif_p10_any
       "Mathri.Registry.tanpif_p10_any",
   Pi.altPi32 Pi.F32.Inst.sinpif_p1 Pi.F32.P0.AnyInst.sinpif_p0 Pi.F32.P0.AnyInst.sinpif_p0_any
     "Mathri.Pi.F32.P0.AnyInst.sinpif_p0_any" sinpif_p1_any "Mathri.Registry.sinpif_p1_any",
   Pi.altPi32 Pi.F32.P2.Gen.sinpif_p2 Pi.F32.P0.AnyInst.sinpif_p0 Pi.F32.P0.AnyInst.sinpif_p0_any
     "Mathri.Pi.F32.P0.AnyInst.sinpif_p0_any" sinpif_p2_any "Mathri.Registry.sinpif_p2_any",
   Pi.altPi32 Pi.F32.P12.Gen.sinpif_p12 Pi.F32.P0.AnyInst.sinpif_p0 Pi.F32.P0.AnyInst.sinpif_p0_any
     "Mathri.Pi.F32.P0.AnyInst.sinpif_p0_any" sinpif_p12_any "Mathri.Registry.sinpif_p12_any",
   Pi.altPi32 Pi.F32.Inst.cospif_p1 Pi.F32.P0.AnyInst.cospif_p0 Pi.F32.P0.AnyInst.cospif_p0_any
     "Mathri.Pi.F32.P0.AnyInst.cospif_p0_any" cospif_p1_any "Mathri.Registry.cospif_p1_any",
   Pi.altPi32 Pi.F32.P2.Gen.cospif_p2 Pi.F32.P0.AnyInst.cospif_p0 Pi.F32.P0.AnyInst.cospif_p0_any
     "Mathri.Pi.F32.P0.AnyInst.cospif_p0_any" cospif_p2_any "Mathri.Registry.cospif_p2_any",
   Pi.altPi32 Pi.F32.P12.Gen.cospif_p12 Pi.F32.P0.AnyInst.cospif_p0 Pi.F32.P0.AnyInst.cospif_p0_any
     "Mathri.Pi.F32.P0.AnyInst.cospif_p0_any" cospif_p12_any "Mathri.Registry.cospif_p12_any",
   Pi.altPi32 Pi.F32.Inst.tanpif_p3 Pi.F32.P0.AnyInst.tanpif_p0 Pi.F32.P0.AnyInst.tanpif_p0_any
     "Mathri.Pi.F32.P0.AnyInst.tanpif_p0_any" tanpif_p3_any "Mathri.Registry.tanpif_p3_any",
   Pi.altPi32 Pi.F32.P4.Gen.tanpif_p4 Pi.F32.P0.AnyInst.tanpif_p0 Pi.F32.P0.AnyInst.tanpif_p0_any
     "Mathri.Pi.F32.P0.AnyInst.tanpif_p0_any" tanpif_p4_any "Mathri.Registry.tanpif_p4_any",
   Pi.altPi32 Pi.F32.P13.Gen.tanpif_p13 Pi.F32.P0.AnyInst.tanpif_p0 Pi.F32.P0.AnyInst.tanpif_p0_any
     "Mathri.Pi.F32.P0.AnyInst.tanpif_p0_any" tanpif_p13_any "Mathri.Registry.tanpif_p13_any",
   -- `asinf`, `acosf`: outside round-to-nearest, the `cr` program (`Mathri.Atan.F32.CrAlt`)
   Atan.altAsinf Atan.F32.Inst.asinf_p0 Atan.F32.CrAlt.asinfSq Atan.F32.CrAlt.asinfSq_any
     "Mathri.Atan.F32.CrAlt.asinfSq_any" Atan.F32.CrAlt.asinf_p0_any
       "Mathri.Atan.F32.CrAlt.asinf_p0_any",
   Atan.altAcosf Atan.F32.Inst.acosf_p0 Atan.F32.CrAlt.acosfSq Atan.F32.CrAlt.acosfSq_any
     "Mathri.Atan.F32.CrAlt.acosfSq_any" Atan.F32.CrAlt.acosf_p0_any
       "Mathri.Atan.F32.CrAlt.acosf_p0_any",
   Asinh.altAsinhf Asinh.F32.P2.Inst.asinhf_p2 Asinh.F32.P0.Inst.asinhf_p0
     Asinh.F32.P0.Inst.asinhf_p0_any "Mathri.Asinh.F32.P0.Inst.asinhf_p0_any"
     Asinh.F32.P2.Inst.asinhf_p2_any "Mathri.Asinh.F32.P2.Inst.asinhf_p2_any",
   Asinh.altAsinhf Asinh.F32.P3.Inst.asinhf_p3 Asinh.F32.P0.Inst.asinhf_p0
     Asinh.F32.P0.Inst.asinhf_p0_any "Mathri.Asinh.F32.P0.Inst.asinhf_p0_any"
     Asinh.F32.P3.Inst.asinhf_p3_any "Mathri.Asinh.F32.P3.Inst.asinhf_p3_any",
   Asinh.altAsinhf Asinh.F32.P6.Inst.asinhf_p6 Asinh.F32.P0.Inst.asinhf_p0
     Asinh.F32.P0.Inst.asinhf_p0_any "Mathri.Asinh.F32.P0.Inst.asinhf_p0_any"
     Asinh.F32.P6.Inst.asinhf_p6_any "Mathri.Asinh.F32.P6.Inst.asinhf_p6_any",
   Asinh.altAsinhf Asinh.F32.P16.Inst.asinhf_p16 Asinh.F32.P0.Inst.asinhf_p0
     Asinh.F32.P0.Inst.asinhf_p0_any "Mathri.Asinh.F32.P0.Inst.asinhf_p0_any"
     Asinh.F32.P16.Inst.asinhf_p16_any "Mathri.Asinh.F32.P16.Inst.asinhf_p16_any",
   Asinh.altAcoshf Asinh.F32.P2.Inst.acoshf_p2 Asinh.F32.P0.Inst.acoshf_p0
     Asinh.F32.P0.Inst.acoshf_p0_any "Mathri.Asinh.F32.P0.Inst.acoshf_p0_any"
     Asinh.F32.P2.Inst.acoshf_p2_any "Mathri.Asinh.F32.P2.Inst.acoshf_p2_any",
   Asinh.altAcoshf Asinh.F32.P3.Inst.acoshf_p3 Asinh.F32.P0.Inst.acoshf_p0
     Asinh.F32.P0.Inst.acoshf_p0_any "Mathri.Asinh.F32.P0.Inst.acoshf_p0_any"
     Asinh.F32.P3.Inst.acoshf_p3_any "Mathri.Asinh.F32.P3.Inst.acoshf_p3_any",
   Asinh.altAcoshf Asinh.F32.P6.Inst.acoshf_p6 Asinh.F32.P0.Inst.acoshf_p0
     Asinh.F32.P0.Inst.acoshf_p0_any "Mathri.Asinh.F32.P0.Inst.acoshf_p0_any"
     Asinh.F32.P6.Inst.acoshf_p6_any "Mathri.Asinh.F32.P6.Inst.acoshf_p6_any",
   Asinh.altAcoshf Asinh.F32.P16.Inst.acoshf_p16 Asinh.F32.P0.Inst.acoshf_p0
     Asinh.F32.P0.Inst.acoshf_p0_any "Mathri.Asinh.F32.P0.Inst.acoshf_p0_any"
     Asinh.F32.P16.Inst.acoshf_p16_any "Mathri.Asinh.F32.P16.Inst.acoshf_p16_any",
   Asinh.altAtanhf Asinh.F32.P2.Inst.atanhf_p2 Asinh.F32.P0.Inst.atanhf_p0
     Asinh.F32.P0.Inst.atanhf_p0_any "Mathri.Asinh.F32.P0.Inst.atanhf_p0_any"
     Asinh.F32.P2.Inst.atanhf_p2_any "Mathri.Asinh.F32.P2.Inst.atanhf_p2_any",
   Asinh.altAtanhf Asinh.F32.P6.Inst.atanhf_p6 Asinh.F32.P0.Inst.atanhf_p0
     Asinh.F32.P0.Inst.atanhf_p0_any "Mathri.Asinh.F32.P0.Inst.atanhf_p0_any"
     Asinh.F32.P6.Inst.atanhf_p6_any "Mathri.Asinh.F32.P6.Inst.atanhf_p6_any",
   Asinh.altAtanhf Asinh.F32.P16.Inst.atanhf_p16 Asinh.F32.P0.Inst.atanhf_p0
     Asinh.F32.P0.Inst.atanhf_p0_any "Mathri.Asinh.F32.P0.Inst.atanhf_p0_any"
     Asinh.F32.P16.Inst.atanhf_p16_any "Mathri.Asinh.F32.P16.Inst.atanhf_p16_any",
   Atan.altAsinf Atan.F32.P1.Inst.asinf_p1 Atan.F32.CrAlt.asinfSq Atan.F32.CrAlt.asinfSq_any
     "Mathri.Atan.F32.CrAlt.asinfSq_any" Atan.F32.CrAlt.asinf_p1_any
       "Mathri.Atan.F32.CrAlt.asinf_p1_any",
   Atan.altAsinf Atan.F32.P6.Inst.asinf_p6 Atan.F32.CrAlt.asinfSq Atan.F32.CrAlt.asinfSq_any
     "Mathri.Atan.F32.CrAlt.asinfSq_any" Atan.F32.CrAlt.asinf_p6_any
       "Mathri.Atan.F32.CrAlt.asinf_p6_any",
   Atan.altAcosf Atan.F32.P1.Inst.acosf_p1 Atan.F32.CrAlt.acosfSq Atan.F32.CrAlt.acosfSq_any
     "Mathri.Atan.F32.CrAlt.acosfSq_any" Atan.F32.CrAlt.acosf_p1_any
       "Mathri.Atan.F32.CrAlt.acosf_p1_any",
   -- the programs on cells of `x²` (`Mathri.Atan.F32.Geo.Alt`)
   Atan.altAtanf Atan.F32.P0.GeoInst.atanf_p0 Atan.F32.P0.RowDirInst.atanf_p0
     Atan.F32.P0.RowDirInst.any "Mathri.Atan.F32.P0.RowDirInst.any" Atan.F32.Geo.Alt.atanf_p0_any
       "Mathri.Atan.F32.Geo.Alt.atanf_p0_any",
   Atan.altAtanf Atan.F32.P6.AtanGen.certified Atan.F32.P0.RowDirInst.atanf_p0
     Atan.F32.P0.RowDirInst.any "Mathri.Atan.F32.P0.RowDirInst.any" Atan.F32.Geo.Alt.atanf_p6_any
       "Mathri.Atan.F32.Geo.Alt.atanf_p6_any",
   Atan.altAsinf Atan.F32.P0.GeoInst.asinf_p0 Atan.F32.CrAlt.asinfSq Atan.F32.CrAlt.asinfSq_any
     "Mathri.Atan.F32.CrAlt.asinfSq_any" Atan.F32.Geo.Alt.asinf_p0_any
       "Mathri.Atan.F32.Geo.Alt.asinf_p0_any",
   Atan.altAsinf Atan.F32.P3.AsinGen.certified Atan.F32.CrAlt.asinfSq Atan.F32.CrAlt.asinfSq_any
     "Mathri.Atan.F32.CrAlt.asinfSq_any" Atan.F32.Geo.Alt.asinf_p3_any
       "Mathri.Atan.F32.Geo.Alt.asinf_p3_any",
   Atan.altAcosf Atan.F32.P0.GeoInst.acosf_p0 Atan.F32.CrAlt.acosfSq Atan.F32.CrAlt.acosfSq_any
     "Mathri.Atan.F32.CrAlt.acosfSq_any" Atan.F32.Geo.Alt.acosf_p0_any
       "Mathri.Atan.F32.Geo.Alt.acosf_p0_any",
   Atan.altAcosf Atan.F32.P6.AcosGen.certified Atan.F32.CrAlt.acosfSq Atan.F32.CrAlt.acosfSq_any
     "Mathri.Atan.F32.CrAlt.acosfSq_any" Atan.F32.Geo.Alt.acosf_p6_any
       "Mathri.Atan.F32.Geo.Alt.acosf_p6_any",
   Atan.altAtanf Atan.F32.P1.Inst.atanf_p1 Atan.F32.P0.DirInst.atanf_p0 Atan.F32.P0.DirInst.any
     "Mathri.Atan.F32.P0.DirInst.any" atanf_p1_any "Mathri.Registry.atanf_p1_any",
   Atan.altAtanf Atan.F32.P4.Inst.atanf_p4 Atan.F32.P0.DirInst.atanf_p0 Atan.F32.P0.DirInst.any
     "Mathri.Atan.F32.P0.DirInst.any" atanf_p4_any "Mathri.Registry.atanf_p4_any",
   Atan.altAtanf Atan.F32.P13.Inst.atanf_p13 Atan.F32.P0.DirInst.atanf_p0 Atan.F32.P0.DirInst.any
     "Mathri.Atan.F32.P0.DirInst.any" atanf_p13_any "Mathri.Registry.atanf_p13_any",
   Atanpi.altAtanpif Atanpi.F32.P3.Inst.atanpif_p3 Atanpi.atanpifCrFma Atanpi.atanpifCrFma_any
     "Mathri.Atanpi.atanpifCrFma_any" Atanpi.F32.P3.Inst.atanpif_p3_any
     "Mathri.Atanpi.F32.P3.Inst.atanpif_p3_any",
   Atanpi.altAtanpif Atanpi.F32.P5.Inst.atanpif_p5 Atanpi.atanpifCrFma Atanpi.atanpifCrFma_any
     "Mathri.Atanpi.atanpifCrFma_any" Atanpi.F32.P5.Inst.atanpif_p5_any
     "Mathri.Atanpi.F32.P5.Inst.atanpif_p5_any",
   Atanpi.altAtanpif Atanpi.F32.P5.Inst.atanpif_p5V Atanpi.atanpifCrFma Atanpi.atanpifCrFma_any
     "Mathri.Atanpi.atanpifCrFma_any" Atanpi.F32.P5.Inst.atanpif_p5V_any
     "Mathri.Atanpi.F32.P5.Inst.atanpif_p5V_any",
   Atanpi.altAtanpif Atanpi.F32.P13.Inst.atanpif_p13 Atanpi.atanpifCrFma Atanpi.atanpifCrFma_any
     "Mathri.Atanpi.atanpifCrFma_any" Atanpi.F32.P13.Inst.atanpif_p13_any
     "Mathri.Atanpi.F32.P13.Inst.atanpif_p13_any",
   Atanpi.altAtanpif Atanpi.F32.P13.Inst.atanpif_p13V Atanpi.atanpifCrFma Atanpi.atanpifCrFma_any
     "Mathri.Atanpi.atanpifCrFma_any" Atanpi.F32.P13.Inst.atanpif_p13V_any
     "Mathri.Atanpi.F32.P13.Inst.atanpif_p13V_any",
   Atanpi.altAtanpif Atanpi.F32.P0.CastInst.atanpif_p0 Atanpi.atanpifCrFma Atanpi.atanpifCrFma_any
     "Mathri.Atanpi.atanpifCrFma_any" Atanpi.F32.P0.CastInst.atanpif_p0_any
     "Mathri.Atanpi.F32.P0.CastInst.atanpif_p0_any",
   Atanpi.altAsinpif Atanpi.F32.ArcInst.asinpif_p3 Atanpi.asinpifCrFma Atanpi.asinpifCrFma_any
     "Mathri.Atanpi.asinpifCrFma_any" Atanpi.F32.ArcInst.asinpif_p3_any
     "Mathri.Atanpi.F32.ArcInst.asinpif_p3_any",
   Atanpi.altAsinpif Atanpi.F32.ArcInst.asinpif_p3V Atanpi.asinpifCrFma Atanpi.asinpifCrFma_any
     "Mathri.Atanpi.asinpifCrFma_any" Atanpi.F32.ArcInst.asinpif_p3V_any
     "Mathri.Atanpi.F32.ArcInst.asinpif_p3V_any",
   Atanpi.altAcospif Atanpi.F32.ArcInst.acospif_p3 Atanpi.acospifCrFma Atanpi.acospifCrFma_any
     "Mathri.Atanpi.acospifCrFma_any" Atanpi.F32.ArcInst.acospif_p3_any
     "Mathri.Atanpi.F32.ArcInst.acospif_p3_any",
   Atanpi.altAcospif Atanpi.F32.ArcInst.acospif_p3V Atanpi.acospifCrFma Atanpi.acospifCrFma_any
     "Mathri.Atanpi.acospifCrFma_any" Atanpi.F32.ArcInst.acospif_p3V_any
     "Mathri.Atanpi.F32.ArcInst.acospif_p3V_any",
   Atanpi.altAsinpif Atanpi.F32.P0.CastInst.asinpif_p0 Atanpi.asinpifCrFma Atanpi.asinpifCrFma_any
     "Mathri.Atanpi.asinpifCrFma_any" Atanpi.F32.P0.CastInst.asinpif_p0_any
     "Mathri.Atanpi.F32.P0.CastInst.asinpif_p0_any",
   Atanpi.altAcospif Atanpi.F32.P0.CastInst.acospif_p0 Atanpi.acospifCrFma Atanpi.acospifCrFma_any
     "Mathri.Atanpi.acospifCrFma_any" Atanpi.F32.P0.CastInst.acospif_p0_any
     "Mathri.Atanpi.F32.P0.CastInst.acospif_p0_any",
   Sinh.altCoshf Sinh.F32.P0.GenCoshTab.certified Sinh.F32.P0.DirTab.coshf_p0
     Sinh.F32.P0.DirTab.coshf_any "Mathri.Sinh.F32.P0.DirTab.coshf_any"
     Sinh.F32.P0.DirTab.coshf_p0_tab_any "Mathri.Sinh.F32.P0.DirTab.coshf_p0_tab_any",
   Sinh.altCoshf Sinh.F32.P0.GenCoshSel.certified Sinh.F32.P0.DirTab.coshf_p0
     Sinh.F32.P0.DirTab.coshf_any "Mathri.Sinh.F32.P0.DirTab.coshf_any"
     Sinh.F32.P0.DirTab.coshf_p0_sel_any "Mathri.Sinh.F32.P0.DirTab.coshf_p0_sel_any",
   Sinh.altSinhf Sinh.F32.P2.GenSinh.sinhf_p2 Sinh.F32.P0.DirTab.sinhf_p0
     Sinh.F32.P0.DirTab.sinhf_any "Mathri.Sinh.F32.P0.DirTab.sinhf_any"
     Sinh.F32.P0.DirTab.sinhf_p2_any "Mathri.Sinh.F32.P0.DirTab.sinhf_p2_any",
   Sinh.altCoshf Sinh.F32.P2.GenCosh.coshf_p2 Sinh.F32.P0.DirTab.coshf_p0
     Sinh.F32.P0.DirTab.coshf_any "Mathri.Sinh.F32.P0.DirTab.coshf_any"
     Sinh.F32.P0.DirTab.coshf_p2_any "Mathri.Sinh.F32.P0.DirTab.coshf_p2_any",
   -- `tanhf`: outside round-to-nearest, the `cr` program (`Mathri.Sinh.F32.TanhCrAlt`)
   Sinh.altTanhf Sinh.F32.P3.GenTanh.tanhf_p3 Sinh.F32.TanhCrAlt.tanhfFma
     Sinh.F32.TanhCrAlt.tanhfFma_any
     "Mathri.Sinh.F32.TanhCrAlt.tanhfFma_any" Sinh.F32.TanhCrAlt.tanhf_p3_any
       "Mathri.Sinh.F32.TanhCrAlt.tanhf_p3_any",
   Sinh.altTanhf Sinh.F32.P6.GenTanh.tanhf_p6 Sinh.F32.TanhCrAlt.tanhfFma
     Sinh.F32.TanhCrAlt.tanhfFma_any
     "Mathri.Sinh.F32.TanhCrAlt.tanhfFma_any" Sinh.F32.TanhCrAlt.tanhf_p6_any
       "Mathri.Sinh.F32.TanhCrAlt.tanhf_p6_any",
   Sinh.altTanhf Sinh.F32.P17.GenTanh.tanhf_p17 Sinh.F32.TanhCrAlt.tanhfFma
     Sinh.F32.TanhCrAlt.tanhfFma_any
     "Mathri.Sinh.F32.TanhCrAlt.tanhfFma_any" Sinh.F32.TanhCrAlt.tanhf_p17_any
       "Mathri.Sinh.F32.TanhCrAlt.tanhf_p17_any",
   Sinh.altSinhf Sinh.F32.P0.GenSinhSel.certified Sinh.F32.P0.DirTab.sinhf_p0
     Sinh.F32.P0.DirTab.sinhf_any "Mathri.Sinh.F32.P0.DirTab.sinhf_any"
     Sinh.F32.P0.DirTab.sinhf_p0_sel_any "Mathri.Sinh.F32.P0.DirTab.sinhf_p0_sel_any",
   Sinh.altTanhf Sinh.F32.P0.NoFma.Inst.tanhf_p0 Sinh.F32.TanhCrAlt.tanhfFma
     Sinh.F32.TanhCrAlt.tanhfFma_any
     "Mathri.Sinh.F32.TanhCrAlt.tanhfFma_any" (fun m => (Sinh.F32.TanhCrAlt.tanhf_p0_cr_both m).1)
       "Mathri.Sinh.F32.TanhCrAlt.tanhf_p0_cr_both"]

/-- The FMA-free `mathri_coshf_p0` (`Mathri.Sinh.F32.P0.NoFma.Inst`, proved in round-to-nearest)
is faithful in every mode: `mathri_coshf_p0_dir` outside round-to-nearest. -/
theorem coshf_p0_nf_any (m : IR.Mode) :
    Sinh.CoshSpec32 (Sinh.F32.P0.NoFma.Inst.coshf_p0.fn.runAlt Sinh.F32.P0.DirInst.coshf_p0.fn m)
      0 :=
  Sinh.coshf_alt Sinh.F32.P0.NoFma.Inst.coshf_p0
    Sinh.F32.P0.DirInst.coshf_p0 Sinh.F32.P0.DirInst.coshf_any (by decide) m

/-- The FMA-free `mathri_coshf_p2`, proved in round-to-nearest, with `mathri_coshf_p0_dir`
outside it, keeps its promise in every rounding mode. -/
theorem coshf_p2_nf_any (m : IR.Mode) :
    Sinh.CoshSpec32 (Sinh.F32.P2.NoFma.GenCosh.coshf_p2.fn.runAlt
      Sinh.F32.P0.DirInst.coshf_p0.fn m) 2 :=
  Sinh.coshf_alt Sinh.F32.P2.NoFma.GenCosh.coshf_p2
    Sinh.F32.P0.DirInst.coshf_p0 Sinh.F32.P0.DirInst.coshf_any (by decide) m

/-- The programs of FMA-free ladders (`Fam.ladderNoFma`, `Fam.workNoFma`) that run, outside
round-to-nearest, an FMA-free program proved in every mode (`Mathri.AltMode32`; the fallback in
`anyModes32NoFma`, or a program of both ladders in `anyModes32`): printed with `MATHRI_RM_ALT` in
place of the guard on targets without FMA. A program of both ladders alike takes `altModes32`
instead. -/
def altModes32NoFma : List AltMode32 :=
  [Erfc.altErfcf Erfc.F32.P5.Row.NoFma.p5 Erfc.F32.CR.Any.certified0 Erfc.F32.CR.Any.any
     "Mathri.Erfc.F32.CR.Any.any" Erfc.F32.P5.Row.NoFma.p5_any
     "Mathri.Erfc.F32.P5.Row.NoFma.p5_any",
   Erfc.altErfcf Erfc.F32.P16.Row.NoFma.p16 Erfc.F32.CR.Any.certified0 Erfc.F32.CR.Any.any
     "Mathri.Erfc.F32.CR.Any.any" Erfc.F32.P16.Row.NoFma.p16_any
     "Mathri.Erfc.F32.P16.Row.NoFma.p16_any",
   Erf.altErff Erf.F32.P2.Row.NoFma.p2 Erf.F32.CR.Any.certified0 Erf.F32.CR.Any.any
     "Mathri.Erf.F32.CR.Any.any" Erf.F32.P2.Row.NoFma.p2_any
     "Mathri.Erf.F32.P2.Row.NoFma.p2_any",
   Erf.altErff Erf.F32.P16.Row.NoFma.p16 Erf.F32.CR.Any.certified0 Erf.F32.CR.Any.any
     "Mathri.Erf.F32.CR.Any.any" Erf.F32.P16.Row.NoFma.p16_any
     "Mathri.Erf.F32.P16.Row.NoFma.p16_any",
   Sin.altSinf NoFma.sinfP0 Sin.F32.P0.GenAny.noFma Sin.F32.P0.GenAny.noFma_any
     "Mathri.Sin.F32.P0.GenAny.noFma_any" sinf_p0_nf_any "Mathri.Registry.sinf_p0_nf_any",
   Sin.altSinf Sin.F32.P0.GenRow.certified Sin.F32.P0.GenAny.noFma Sin.F32.P0.GenAny.noFma_any
     "Mathri.Sin.F32.P0.GenAny.noFma_any" sinf_p0_row_any "Mathri.Registry.sinf_p0_row_any",
   Sin.altSinf Sin.F32.P3.NoFma.Gen.certified Sin.F32.P0.GenAny.noFma Sin.F32.P0.GenAny.noFma_any
     "Mathri.Sin.F32.P0.GenAny.noFma_any" sinf_p3_nf_any "Mathri.Registry.sinf_p3_nf_any",
   Tan.altTanf Tan.F32.P3.NoFma.Gen.certified Tan.F32.P0.NoFma.certified Tan.F32.P0.NoFma.any
     "Mathri.Tan.F32.P0.NoFma.any" tanf_p3_nf_any "Mathri.Registry.tanf_p3_nf_any",
   Cos.altCosf NoFma.cosfP0 Cos.F32.P0.GenAny.noFma Cos.F32.P0.GenAny.noFma_any
     "Mathri.Cos.F32.P0.GenAny.noFma_any" cosf_p0_nf_any "Mathri.Registry.cosf_p0_nf_any",
   Cos.altCosf Cos.F32.P0.GenRow.certified Cos.F32.P0.GenAny.noFma Cos.F32.P0.GenAny.noFma_any
     "Mathri.Cos.F32.P0.GenAny.noFma_any" cosf_p0_row_any "Mathri.Registry.cosf_p0_row_any",
   Cos.altCosf Cos.F32.P4.NoFma.Gen.certified Cos.F32.P0.GenAny.noFma Cos.F32.P0.GenAny.noFma_any
     "Mathri.Cos.F32.P0.GenAny.noFma_any" cosf_p4_nf_any "Mathri.Registry.cosf_p4_nf_any",
   Log.altLogf Log.F32.P1.Gen.p1NoFmaSpmd Log.F32.CrAlt.logfNoFma Log.F32.CrAlt.logfNoFma_any
     "Mathri.Log.F32.CrAlt.logfNoFma_any" Log.F32.CrAlt.logf_p1_nf_any
       "Mathri.Log.F32.CrAlt.logf_p1_nf_any",
   Log.altLogf Log.F32.P5.Gen.p5NoFma Log.F32.CrAlt.logfNoFma Log.F32.CrAlt.logfNoFma_any
     "Mathri.Log.F32.CrAlt.logfNoFma_any" Log.F32.CrAlt.logf_p5_nf_any
       "Mathri.Log.F32.CrAlt.logf_p5_nf_any",
   Log.altLogf Log.F32.P6.Gen.p6NoFma Log.F32.CrAlt.logfNoFma Log.F32.CrAlt.logfNoFma_any
     "Mathri.Log.F32.CrAlt.logfNoFma_any" Log.F32.CrAlt.logf_p6_nf_any
       "Mathri.Log.F32.CrAlt.logf_p6_nf_any",
   Log.altLogf Log.F32.P19.Gen.p19NoFma Log.F32.CrAlt.logfNoFma Log.F32.CrAlt.logfNoFma_any
     "Mathri.Log.F32.CrAlt.logfNoFma_any" Log.F32.CrAlt.logf_p19_nf_any
       "Mathri.Log.F32.CrAlt.logf_p19_nf_any",
   Log.altLogf Log.F32.P16.Gen.p16NoFma Log.F32.CrAlt.logfNoFma Log.F32.CrAlt.logfNoFma_any
     "Mathri.Log.F32.CrAlt.logfNoFma_any" Log.F32.CrAlt.logf_p16_nf_any
       "Mathri.Log.F32.CrAlt.logf_p16_nf_any",
   Log1p.altLog1pf Log1p.F32.P6.Gen.log1pf_p6NoFma Log1p.F32.CrAlt.log1pfNoFma Log1p.F32.CrAlt.log1pfNoFma_any
     "Mathri.Log1p.F32.CrAlt.log1pfNoFma_any" Log1p.F32.CrAlt.log1pf_p6_nf_any
     "Mathri.Log1p.F32.CrAlt.log1pf_p6_nf_any",
   Log1p.altLog1pf Log1p.F32.P6.GenH2.p6NoFma Log1p.F32.CrAlt.log1pfNoFma Log1p.F32.CrAlt.log1pfNoFma_any
     "Mathri.Log1p.F32.CrAlt.log1pfNoFma_any" Log1p.F32.CrAlt.log1pf_p6H2_nf_any
     "Mathri.Log1p.F32.CrAlt.log1pf_p6H2_nf_any",
   Log1p.altLog1pf Log1p.F32.P16.Gen.log1pf_p16NoFma Log1p.F32.CrAlt.log1pfNoFma Log1p.F32.CrAlt.log1pfNoFma_any
     "Mathri.Log1p.F32.CrAlt.log1pfNoFma_any" Log1p.F32.CrAlt.log1pf_p16_nf_any
     "Mathri.Log1p.F32.CrAlt.log1pf_p16_nf_any",
   Log2p1.altLog2p1f Log2p1.F32.P6.Gen.p6NoFma Log2p1.F32.P0.Gen.noFma
     Log2p1.F32.P0.Gen.noFma_any "Mathri.Log2p1.F32.P0.Gen.noFma_any"
     Log2p1.F32.P6.Gen.p6NoFma_any "Mathri.Log2p1.F32.P6.Gen.p6NoFma_any",
   Log2p1.altLog2p1f Log2p1.F32.P6.GenH2.p6NoFma Log2p1.F32.P0.Gen.noFma
     Log2p1.F32.P0.Gen.noFma_any "Mathri.Log2p1.F32.P0.Gen.noFma_any"
     Log2p1.F32.P6.GenH2.p6NoFma_any "Mathri.Log2p1.F32.P6.GenH2.p6NoFma_any",
   Log2p1.altLog2p1f Log2p1.F32.P16.Gen.p16NoFma Log2p1.F32.P0.Gen.noFma
     Log2p1.F32.P0.Gen.noFma_any "Mathri.Log2p1.F32.P0.Gen.noFma_any"
     Log2p1.F32.P16.Gen.p16NoFma_any "Mathri.Log2p1.F32.P16.Gen.p16NoFma_any",
   Log10p1.altLog10p1f Log10p1.F32.P7.Gen.p7NoFma Log10p1.F32.CrAlt.log10p1fNoFma
     Log10p1.F32.CrAlt.log10p1fNoFma_any
     "Mathri.Log10p1.F32.CrAlt.log10p1fNoFma_any" Log10p1.F32.CrAlt.log10p1f_p7_nf_any
       "Mathri.Log10p1.F32.CrAlt.log10p1f_p7_nf_any",
   Log10p1.altLog10p1f Log10p1.F32.P7.GenH2.p7NoFma Log10p1.F32.Inst.log10p1f_p0
     Log10p1.F32.Inst.log10p1f_p0_any "Mathri.Log10p1.F32.Inst.log10p1f_p0_any"
     Log10p1.F32.P7.GenH2.p7NoFma_any "Mathri.Log10p1.F32.P7.GenH2.p7NoFma_any",
   Log10p1.altLog10p1f Log10p1.F32.P17.Gen.p17NoFma Log10p1.F32.CrAlt.log10p1fNoFma
     Log10p1.F32.CrAlt.log10p1fNoFma_any
     "Mathri.Log10p1.F32.CrAlt.log10p1fNoFma_any" Log10p1.F32.CrAlt.log10p1f_p17_nf_any
       "Mathri.Log10p1.F32.CrAlt.log10p1f_p17_nf_any",
   Log2.altLog2f Log2.F32.P1.Gen.p1NoFmaSpmd Log2.F32.CrAlt.log2fNoFma Log2.F32.CrAlt.log2fNoFma_any
     "Mathri.Log2.F32.CrAlt.log2fNoFma_any" Log2.F32.CrAlt.log2f_p1_nf_any
       "Mathri.Log2.F32.CrAlt.log2f_p1_nf_any",
   Log2.altLog2f Log2.F32.P5.Gen.p5NoFma Log2.F32.CrAlt.log2fNoFma Log2.F32.CrAlt.log2fNoFma_any
     "Mathri.Log2.F32.CrAlt.log2fNoFma_any" Log2.F32.CrAlt.log2f_p5_nf_any
       "Mathri.Log2.F32.CrAlt.log2f_p5_nf_any",
   Log2.altLog2f Log2.F32.P6.Gen.p6NoFma Log2.F32.CrAlt.log2fNoFma Log2.F32.CrAlt.log2fNoFma_any
     "Mathri.Log2.F32.CrAlt.log2fNoFma_any" Log2.F32.CrAlt.log2f_p6_nf_any
       "Mathri.Log2.F32.CrAlt.log2f_p6_nf_any",
   Log2.altLog2f Log2.F32.P19.Gen.p19NoFma Log2.F32.CrAlt.log2fNoFma Log2.F32.CrAlt.log2fNoFma_any
     "Mathri.Log2.F32.CrAlt.log2fNoFma_any" Log2.F32.CrAlt.log2f_p19_nf_any
       "Mathri.Log2.F32.CrAlt.log2f_p19_nf_any",
   Log2.altLog2f Log2.F32.P16.Gen.p16NoFma Log2.F32.CrAlt.log2fNoFma Log2.F32.CrAlt.log2fNoFma_any
     "Mathri.Log2.F32.CrAlt.log2fNoFma_any" Log2.F32.CrAlt.log2f_p16_nf_any
       "Mathri.Log2.F32.CrAlt.log2f_p16_nf_any",
   Log10.altLog10f Log10.F32.P7.Gen.p7NoFma Log10.F32.CrAlt.log10fNoFma Log10.F32.CrAlt.log10fNoFma_any
     "Mathri.Log10.F32.CrAlt.log10fNoFma_any" Log10.F32.CrAlt.log10f_p7_nf_any
       "Mathri.Log10.F32.CrAlt.log10f_p7_nf_any",
   Log10.altLog10f Log10.F32.P5.Gen.p5NoFma Log10.F32.CrAlt.log10fNoFma Log10.F32.CrAlt.log10fNoFma_any
     "Mathri.Log10.F32.CrAlt.log10fNoFma_any" Log10.F32.CrAlt.log10f_p5_nf_any
       "Mathri.Log10.F32.CrAlt.log10f_p5_nf_any",
   Log10.altLog10f Log10.F32.P20.Gen.p20NoFma Log10.F32.CrAlt.log10fNoFma Log10.F32.CrAlt.log10fNoFma_any
     "Mathri.Log10.F32.CrAlt.log10fNoFma_any" Log10.F32.CrAlt.log10f_p20_nf_any
       "Mathri.Log10.F32.CrAlt.log10f_p20_nf_any",
   Log10.altLog10f Log10.F32.P17.Gen.p17NoFma Log10.F32.CrAlt.log10fNoFma Log10.F32.CrAlt.log10fNoFma_any
     "Mathri.Log10.F32.CrAlt.log10fNoFma_any" Log10.F32.CrAlt.log10f_p17_nf_any
       "Mathri.Log10.F32.CrAlt.log10f_p17_nf_any",
   Asinh.altAsinhf Asinh.F32.P2.NoFma.asinhf_p2NoFma Asinh.F32.P0.Inst.asinhf_p0NoFma
     Asinh.F32.P0.Inst.asinhf_p0NoFma_any "Mathri.Asinh.F32.P0.Inst.asinhf_p0NoFma_any"
     Asinh.F32.P2.NoFma.asinhf_p2NoFma_any "Mathri.Asinh.F32.P2.NoFma.asinhf_p2NoFma_any",
   Asinh.altAsinhf Asinh.F32.P6.NoFma.asinhf_p6NoFma Asinh.F32.P0.Inst.asinhf_p0NoFma
     Asinh.F32.P0.Inst.asinhf_p0NoFma_any "Mathri.Asinh.F32.P0.Inst.asinhf_p0NoFma_any"
     Asinh.F32.P6.NoFma.asinhf_p6NoFma_any "Mathri.Asinh.F32.P6.NoFma.asinhf_p6NoFma_any",
   Asinh.altAsinhf Asinh.F32.P16.NoFma.asinhf_p16NoFma Asinh.F32.P0.Inst.asinhf_p0NoFma
     Asinh.F32.P0.Inst.asinhf_p0NoFma_any "Mathri.Asinh.F32.P0.Inst.asinhf_p0NoFma_any"
     Asinh.F32.P16.NoFma.asinhf_p16NoFma_any "Mathri.Asinh.F32.P16.NoFma.asinhf_p16NoFma_any",
   Sinh.altCoshf Sinh.F32.P2.NoFma.GenCosh.coshf_p2 Sinh.F32.P0.DirInst.coshf_p0
     Sinh.F32.P0.DirInst.coshf_any "Mathri.Sinh.F32.P0.DirInst.coshf_any"
     coshf_p2_nf_any "Mathri.Registry.coshf_p2_nf_any",
   Asinh.altAcoshf Asinh.F32.P2.NoFma.acoshf_p2NoFma Asinh.F32.P0.Inst.acoshf_p0NoFma
     Asinh.F32.P0.Inst.acoshf_p0NoFma_any "Mathri.Asinh.F32.P0.Inst.acoshf_p0NoFma_any"
     Asinh.F32.P2.NoFma.acoshf_p2NoFma_any "Mathri.Asinh.F32.P2.NoFma.acoshf_p2NoFma_any",
   Asinh.altAcoshf Asinh.F32.P6.NoFma.acoshf_p6NoFma Asinh.F32.P0.Inst.acoshf_p0NoFma
     Asinh.F32.P0.Inst.acoshf_p0NoFma_any "Mathri.Asinh.F32.P0.Inst.acoshf_p0NoFma_any"
     Asinh.F32.P6.NoFma.acoshf_p6NoFma_any "Mathri.Asinh.F32.P6.NoFma.acoshf_p6NoFma_any",
   Asinh.altAcoshf Asinh.F32.P16.NoFma.acoshf_p16NoFma Asinh.F32.P0.Inst.acoshf_p0NoFma
     Asinh.F32.P0.Inst.acoshf_p0NoFma_any "Mathri.Asinh.F32.P0.Inst.acoshf_p0NoFma_any"
     Asinh.F32.P16.NoFma.acoshf_p16NoFma_any "Mathri.Asinh.F32.P16.NoFma.acoshf_p16NoFma_any",
   Asinh.altAtanhf Asinh.F32.P2.NoFma.atanhf_p2NoFma Asinh.F32.P0.Inst.atanhf_p0NoFma
     Asinh.F32.P0.Inst.atanhf_p0NoFma_any "Mathri.Asinh.F32.P0.Inst.atanhf_p0NoFma_any"
     Asinh.F32.P2.NoFma.atanhf_p2NoFma_any "Mathri.Asinh.F32.P2.NoFma.atanhf_p2NoFma_any",
   Asinh.altAtanhf Asinh.F32.P6.NoFma.atanhf_p6NoFma Asinh.F32.P0.Inst.atanhf_p0NoFma
     Asinh.F32.P0.Inst.atanhf_p0NoFma_any "Mathri.Asinh.F32.P0.Inst.atanhf_p0NoFma_any"
     Asinh.F32.P6.NoFma.atanhf_p6NoFma_any "Mathri.Asinh.F32.P6.NoFma.atanhf_p6NoFma_any",
   Asinh.altAtanhf Asinh.F32.P16.NoFma.atanhf_p16NoFma Asinh.F32.P0.Inst.atanhf_p0NoFma
     Asinh.F32.P0.Inst.atanhf_p0NoFma_any "Mathri.Asinh.F32.P0.Inst.atanhf_p0NoFma_any"
     Asinh.F32.P16.NoFma.atanhf_p16NoFma_any "Mathri.Asinh.F32.P16.NoFma.atanhf_p16NoFma_any",
   Exp2.altExp2f Exp2.F32.P0.GenDirScalar.p0 Exp2.F32.P0.GenDirScalar.noFma
     Exp2.F32.P0.GenDirScalar.noFma_any
     "Mathri.Exp2.F32.P0.GenDirScalar.noFma_any"
     (Exp2.exp2f_alt _ _ Exp2.F32.P0.GenDirScalar.noFma_any (by decide))
     "Mathri.Exp2.exp2f_alt" (some "Mathri.TMD.exp2f_cell"),
   Exp.altExpf Exp.F32.P0.NoFma.certified Exp.F32.P0.GenDirScalar.noFma
     Exp.F32.P0.GenDirScalar.noFma_any
     "Mathri.Exp.F32.P0.GenDirScalar.noFma_any"
     (Exp.expf_alt _ _ Exp.F32.P0.GenDirScalar.noFma_any (by decide))
     "Mathri.Exp.expf_alt" (some "Mathri.TMD.expf_cell"),
   Exp2.altExp2f Exp2.F32.P0.GenDirScalar.p16 Exp2.F32.P0.GenDirScalar.noFma
     Exp2.F32.P0.GenDirScalar.noFma_any
     "Mathri.Exp2.F32.P0.GenDirScalar.noFma_any"
     (Exp2.exp2f_alt _ _ Exp2.F32.P0.GenDirScalar.noFma_any (by decide))
     "Mathri.Exp2.exp2f_alt" (some "Mathri.TMD.exp2f_cell"),
   Exp2.altExp2f Exp2.F32.P0.GenDirScalar.p20 Exp2.F32.P0.GenDirScalar.noFma
     Exp2.F32.P0.GenDirScalar.noFma_any
     "Mathri.Exp2.F32.P0.GenDirScalar.noFma_any"
     (Exp2.exp2f_alt _ _ Exp2.F32.P0.GenDirScalar.noFma_any (by decide))
     "Mathri.Exp2.exp2f_alt" (some "Mathri.TMD.exp2f_cell"),
   Exp2.altExp2f Exp2.F32.P20.Gen.p20NoFma Exp2.F32.P0.GenDir.noFma Exp2.F32.P0.GenDir.noFma_any
     "Mathri.Exp2.F32.P0.GenDir.noFma_any" exp2f_p20nf_any "Mathri.Registry.exp2f_p20nf_any"
     (some "Mathri.TMD.exp2f_cell"),
   Exp2.altExp2f Exp2.F32.P16.NoFma.certified Exp2.F32.P0.GenDir.noFma Exp2.F32.P0.GenDir.noFma_any
     "Mathri.Exp2.F32.P0.GenDir.noFma_any" exp2f_p16nf_any "Mathri.Registry.exp2f_p16nf_any"
     (some "Mathri.TMD.exp2f_cell"),
   Exp2.altExp2f Exp2.F32.P6.NoFma.certified Exp2.F32.P0.GenDir.noFma Exp2.F32.P0.GenDir.noFma_any
     "Mathri.Exp2.F32.P0.GenDir.noFma_any" exp2f_p6nf_any "Mathri.Registry.exp2f_p6nf_any"
     (some "Mathri.TMD.exp2f_cell"),
   Exp.altExpf Exp.F32.QuickInst.p16NoFma Exp.F32.P0.GenDirScalar.noFma
     Exp.F32.P0.GenDirScalar.noFma_any
     "Mathri.Exp.F32.P0.GenDirScalar.noFma_any"
     (Exp.expf_alt _ _ Exp.F32.P0.GenDirScalar.noFma_any (by decide))
     "Mathri.Exp.expf_alt" (some "Mathri.TMD.expf_cell"),
   Exp.altExpf Exp.F32.QuickInst.p20NoFma Exp.F32.P0.GenDirScalar.noFma
     Exp.F32.P0.GenDirScalar.noFma_any
     "Mathri.Exp.F32.P0.GenDirScalar.noFma_any"
     (Exp.expf_alt _ _ Exp.F32.P0.GenDirScalar.noFma_any (by decide))
     "Mathri.Exp.expf_alt" (some "Mathri.TMD.expf_cell"),
   Exp.altExpf Exp.F32.P20.Gen.p20NoFma Exp.F32.P0.GenDir.noFma Exp.F32.P0.GenDir.noFma_any
     "Mathri.Exp.F32.P0.GenDir.noFma_any" expf_p20nf_any "Mathri.Registry.expf_p20nf_any"
     (some "Mathri.TMD.expf_cell"),
   Exp.altExpf Exp.F32.P16.NoFma.certified Exp.F32.P0.GenDir.noFma Exp.F32.P0.GenDir.noFma_any
     "Mathri.Exp.F32.P0.GenDir.noFma_any" expf_p16nf_any "Mathri.Registry.expf_p16nf_any"
     (some "Mathri.TMD.expf_cell"),
   Exp.altExpf Exp.F32.P6.NoFma.certified Exp.F32.P0.GenDir.noFma Exp.F32.P0.GenDir.noFma_any
     "Mathri.Exp.F32.P0.GenDir.noFma_any" expf_p6nf_any "Mathri.Registry.expf_p6nf_any"
     (some "Mathri.TMD.expf_cell"),
   Expm1.altExpm1f Expm1.F32.P0.GenTab.noFma Expm1.F32.P0.Gen.noFma Expm1.F32.P0.Gen.noFma_any
     "Mathri.Expm1.F32.P0.Gen.noFma_any" expm1f_p0_tabnf_any "Mathri.Registry.expm1f_p0_tabnf_any",
   Expm1.altExpm1f Expm1.F32.P3.NoFma.certified Expm1.F32.P0.Gen.noFma Expm1.F32.P0.Gen.noFma_any
     "Mathri.Expm1.F32.P0.Gen.noFma_any" expm1f_p3nf_any "Mathri.Registry.expm1f_p3nf_any",
   Expm1.altExpm1f Expm1.F32.P14.NoFma.certified Expm1.F32.P0.Gen.noFma Expm1.F32.P0.Gen.noFma_any
     "Mathri.Expm1.F32.P0.Gen.noFma_any" expm1f_p14nf_any "Mathri.Registry.expm1f_p14nf_any",
   Exp2m1.altExp2m1f Exp2m1.F32.P0.GenTab.noFma Exp2m1.F32.P0.GenDir.certified Exp2m1.F32.P0.GenDir.any
     "Mathri.Exp2m1.F32.P0.GenDir.any" exp2m1f_p0_tabnf_any "Mathri.Registry.exp2m1f_p0_tabnf_any"
     (some "Mathri.TMD.exp2m1f_cell"),
   Exp2m1.altExp2m1f Exp2m1.F32.P3.NoFma.certified Exp2m1.F32.P0.GenDir.certified
     Exp2m1.F32.P0.GenDir.any "Mathri.Exp2m1.F32.P0.GenDir.any" exp2m1f_p3nf_any
     "Mathri.Registry.exp2m1f_p3nf_any"
     (some "Mathri.TMD.exp2m1f_cell"),
   Exp2m1.altExp2m1f Exp2m1.F32.P14.NoFma.certified Exp2m1.F32.P0.GenDir.certified
     Exp2m1.F32.P0.GenDir.any "Mathri.Exp2m1.F32.P0.GenDir.any" exp2m1f_p14nf_any
     "Mathri.Registry.exp2m1f_p14nf_any"
     (some "Mathri.TMD.exp2m1f_cell"),
   Exp10m1.altExp10m1f Exp10m1.F32.P0.GenTab.noFma Exp10m1.F32.P0.GenDir.certified Exp10m1.F32.P0.GenDir.any
     "Mathri.Exp10m1.F32.P0.GenDir.any" exp10m1f_p0_tabnf_any "Mathri.Registry.exp10m1f_p0_tabnf_any"
     (some "Mathri.TMD.exp10m1f_cell"),
   Exp10m1.altExp10m1f Exp10m1.F32.P4.NoFma.certified Exp10m1.F32.P0.GenDir.certified
     Exp10m1.F32.P0.GenDir.any "Mathri.Exp10m1.F32.P0.GenDir.any" exp10m1f_p4nf_any
     "Mathri.Registry.exp10m1f_p4nf_any"
     (some "Mathri.TMD.exp10m1f_cell"),
   Exp10m1.altExp10m1f Exp10m1.F32.P14.NoFma.certified Exp10m1.F32.P0.GenDir.certified
     Exp10m1.F32.P0.GenDir.any "Mathri.Exp10m1.F32.P0.GenDir.any" exp10m1f_p14nf_any
     "Mathri.Registry.exp10m1f_p14nf_any"
     (some "Mathri.TMD.exp10m1f_cell"),
   Exp10.altExp10f Exp10.F32.QuickInst.p6NoFma Exp10.F32.P0.GenDirScalar.noFma
     Exp10.F32.P0.GenDirScalar.noFma_any
     "Mathri.Exp10.F32.P0.GenDirScalar.noFma_any"
     (Exp10.exp10f_alt _ _ Exp10.F32.P0.GenDirScalar.noFma_any (by decide))
     "Mathri.Exp10.exp10f_alt" (some "Mathri.TMD.exp10f_cell"),
   Exp10.altExp10f Exp10.F32.QuickInst.p16NoFma Exp10.F32.P0.GenDirScalar.noFma
     Exp10.F32.P0.GenDirScalar.noFma_any
     "Mathri.Exp10.F32.P0.GenDirScalar.noFma_any"
     (Exp10.exp10f_alt _ _ Exp10.F32.P0.GenDirScalar.noFma_any (by decide))
     "Mathri.Exp10.exp10f_alt" (some "Mathri.TMD.exp10f_cell"),
   Exp10.altExp10f Exp10.F32.QuickInst.p20NoFma Exp10.F32.P0.GenDirScalar.noFma
     Exp10.F32.P0.GenDirScalar.noFma_any
     "Mathri.Exp10.F32.P0.GenDirScalar.noFma_any"
     (Exp10.exp10f_alt _ _ Exp10.F32.P0.GenDirScalar.noFma_any (by decide))
     "Mathri.Exp10.exp10f_alt" (some "Mathri.TMD.exp10f_cell"),
   Exp10.altExp10f Exp10.F32.P20.Gen.p20NoFma Exp10.F32.P0.GenDir.noFma
     Exp10.F32.P0.GenDir.noFma_any
     "Mathri.Exp10.F32.P0.GenDir.noFma_any" exp10f_p20nf_any "Mathri.Registry.exp10f_p20nf_any"
     (some "Mathri.TMD.exp10f_cell"),
   Exp10.altExp10f Exp10.F32.P16.NoFma.certified Exp10.F32.P0.GenDir.noFma
     Exp10.F32.P0.GenDir.noFma_any
     "Mathri.Exp10.F32.P0.GenDir.noFma_any" exp10f_p16nf_any "Mathri.Registry.exp10f_p16nf_any"
     (some "Mathri.TMD.exp10f_cell"),
   Exp10.altExp10f Exp10.F32.P6.NoFma.certified Exp10.F32.P0.GenDir.noFma
     Exp10.F32.P0.GenDir.noFma_any
     "Mathri.Exp10.F32.P0.GenDir.noFma_any" exp10f_p6nf_any "Mathri.Registry.exp10f_p6nf_any"
     (some "Mathri.TMD.exp10f_cell"),
   Sinh.altSinhf Sinh.F32.P0.NoFma.Inst.sinhf_p0 Sinh.F32.P0.DirInst.sinhf_p0
     Sinh.F32.P0.DirInst.sinhf_any "Mathri.Sinh.F32.P0.DirInst.sinhf_any"
     sinhf_p0_nf_any "Mathri.Registry.sinhf_p0_nf_any",
   Sinh.altCoshf Sinh.F32.P0.NoFma.Inst.coshf_p0 Sinh.F32.P0.DirInst.coshf_p0
     Sinh.F32.P0.DirInst.coshf_any "Mathri.Sinh.F32.P0.DirInst.coshf_any"
     coshf_p0_nf_any "Mathri.Registry.coshf_p0_nf_any",
   Sinh.altTanhf Sinh.F32.P6.NoFma.GenTanh.tanhf_p6 Sinh.F32.TanhCrAlt.tanhfNoFma Sinh.F32.TanhCrAlt.tanhfNoFma_any
     "Mathri.Sinh.F32.TanhCrAlt.tanhfNoFma_any" Sinh.F32.TanhCrAlt.tanhf_p6_nf_any
     "Mathri.Sinh.F32.TanhCrAlt.tanhf_p6_nf_any",
   Sinh.altTanhf Sinh.F32.P17.NoFma.GenTanh.tanhf_p17 Sinh.F32.TanhCrAlt.tanhfNoFma Sinh.F32.TanhCrAlt.tanhfNoFma_any
     "Mathri.Sinh.F32.TanhCrAlt.tanhfNoFma_any" Sinh.F32.TanhCrAlt.tanhf_p17_nf_any
     "Mathri.Sinh.F32.TanhCrAlt.tanhf_p17_nf_any",
   Pi.altPi32 Pi.F32.P0.WideInst.sinpif_p0NoFma Pi.F32.CrAlt.sinpifNoFma Pi.F32.CrAlt.sinpifNoFma_any
     "Mathri.Pi.F32.CrAlt.sinpifNoFma_any" Pi.F32.CrAlt.sinpif_p0_wide_nf_any
     "Mathri.Pi.F32.CrAlt.sinpif_p0_wide_nf_any",
   Pi.altPi32 Pi.F32.P0.WideInst.cospif_p0NoFma Pi.F32.CrAlt.cospifNoFma Pi.F32.CrAlt.cospifNoFma_any
     "Mathri.Pi.F32.CrAlt.cospifNoFma_any" Pi.F32.CrAlt.cospif_p0_wide_nf_any
     "Mathri.Pi.F32.CrAlt.cospif_p0_wide_nf_any",
   Pi.altPi32 Pi.F32.P0.WideInst.tanpif_p0NoFma Pi.F32.CrAlt.tanpifNoFma Pi.F32.CrAlt.tanpifNoFma_any
     "Mathri.Pi.F32.CrAlt.tanpifNoFma_any" Pi.F32.CrAlt.tanpif_p0_wide_nf_any
     "Mathri.Pi.F32.CrAlt.tanpif_p0_wide_nf_any",
   Pi.altPi32 Pi.F32.P12.NoFma.sinpif_p12 Pi.F32.CrAlt.sinpifNoFma Pi.F32.CrAlt.sinpifNoFma_any
     "Mathri.Pi.F32.CrAlt.sinpifNoFma_any" Pi.F32.CrAlt.sinpif_p12_nf_any
     "Mathri.Pi.F32.CrAlt.sinpif_p12_nf_any",
   Pi.altPi32 Pi.F32.NoFma.sinpif_p2 Pi.F32.CrAlt.sinpifNoFma Pi.F32.CrAlt.sinpifNoFma_any
     "Mathri.Pi.F32.CrAlt.sinpifNoFma_any" Pi.F32.CrAlt.sinpif_p2_nf_any
     "Mathri.Pi.F32.CrAlt.sinpif_p2_nf_any",
   Pi.altPi32 Pi.F32.P1.NoFma.sinpif_p1 Pi.F32.CrAlt.sinpifNoFma Pi.F32.CrAlt.sinpifNoFma_any
     "Mathri.Pi.F32.CrAlt.sinpifNoFma_any" Pi.F32.CrAlt.sinpif_p1_nf_any
     "Mathri.Pi.F32.CrAlt.sinpif_p1_nf_any",
   Pi.altPi32 Pi.F32.P12.NoFma.cospif_p12 Pi.F32.CrAlt.cospifNoFma Pi.F32.CrAlt.cospifNoFma_any
     "Mathri.Pi.F32.CrAlt.cospifNoFma_any" Pi.F32.CrAlt.cospif_p12_nf_any
     "Mathri.Pi.F32.CrAlt.cospif_p12_nf_any",
   Pi.altPi32 Pi.F32.NoFma.cospif_p2 Pi.F32.CrAlt.cospifNoFma Pi.F32.CrAlt.cospifNoFma_any
     "Mathri.Pi.F32.CrAlt.cospifNoFma_any" Pi.F32.CrAlt.cospif_p2_nf_any
     "Mathri.Pi.F32.CrAlt.cospif_p2_nf_any",
   Pi.altPi32 Pi.F32.P1.NoFma.cospif_p1 Pi.F32.CrAlt.cospifNoFma Pi.F32.CrAlt.cospifNoFma_any
     "Mathri.Pi.F32.CrAlt.cospifNoFma_any" Pi.F32.CrAlt.cospif_p1_nf_any
     "Mathri.Pi.F32.CrAlt.cospif_p1_nf_any",
   Pi.altPi32 Pi.F32.P13.NoFma.tanpif_p13 Pi.F32.CrAlt.tanpifNoFma Pi.F32.CrAlt.tanpifNoFma_any
     "Mathri.Pi.F32.CrAlt.tanpifNoFma_any" Pi.F32.CrAlt.tanpif_p13_nf_any
     "Mathri.Pi.F32.CrAlt.tanpif_p13_nf_any",
   Pi.altPi32 Pi.F32.P4.NoFma.tanpif_p4 Pi.F32.CrAlt.tanpifNoFma Pi.F32.CrAlt.tanpifNoFma_any
     "Mathri.Pi.F32.CrAlt.tanpifNoFma_any" Pi.F32.CrAlt.tanpif_p4_nf_any
     "Mathri.Pi.F32.CrAlt.tanpif_p4_nf_any",
   Pi.altPi32 Pi.F32.NoFma.tanpif_p3 Pi.F32.CrAlt.tanpifNoFma Pi.F32.CrAlt.tanpifNoFma_any
     "Mathri.Pi.F32.CrAlt.tanpifNoFma_any" Pi.F32.CrAlt.tanpif_p3_nf_any
     "Mathri.Pi.F32.CrAlt.tanpif_p3_nf_any",
   Atan.altAtanf Atan.F32.P13.NoFma.atanf_p13 Atan.F32.P0.DirInst.atanf_p0
     Atan.F32.P0.DirInst.any "Mathri.Atan.F32.P0.DirInst.any" atanf_p13_nf_any
     "Mathri.Registry.atanf_p13_nf_any",
   Atan.altAtanf Atan.F32.P0.NoFma.atanf_p0 Atan.F32.P0.DirInst.atanf_p0 Atan.F32.P0.DirInst.any
     "Mathri.Atan.F32.P0.DirInst.any" atanf_p0_nf_any "Mathri.Registry.atanf_p0_nf_any",
   Atanpi.altAtanpif Atanpi.F32.P13.NoFma.atanpif_p13 Atanpi.atanpifCr Atanpi.atanpifCr_any
     "Mathri.Atanpi.atanpifCr_any" Atanpi.F32.P13.NoFma.atanpif_p13_any
     "Mathri.Atanpi.F32.P13.NoFma.atanpif_p13_any",
   Atanpi.altAsinpif Atanpi.F32.P3.NoFma.asinpif_p3 Atanpi.asinpifCr Atanpi.asinpifCr_any
     "Mathri.Atanpi.asinpifCr_any" Atanpi.F32.P3.NoFma.asinpif_p3_any
     "Mathri.Atanpi.F32.P3.NoFma.asinpif_p3_any",
   Atanpi.altAsinpif Atanpi.F32.P0.NoFma.asinpif_p0 Atanpi.asinpifCr Atanpi.asinpifCr_any
     "Mathri.Atanpi.asinpifCr_any" Atanpi.F32.P0.NoFma.asinpif_p0_any
     "Mathri.Atanpi.F32.P0.NoFma.asinpif_p0_any",
   Atanpi.altAsinpif Atanpi.F32.P0.NoFma.asinpif_p0V Atanpi.asinpifCr Atanpi.asinpifCr_any
     "Mathri.Atanpi.asinpifCr_any" Atanpi.F32.P0.NoFma.asinpif_p0V_any
     "Mathri.Atanpi.F32.P0.NoFma.asinpif_p0V_any",
   Atanpi.altAcospif Atanpi.F32.P3.NoFma.acospif_p3 Atanpi.acospifCr Atanpi.acospifCr_any
     "Mathri.Atanpi.acospifCr_any" Atanpi.F32.P3.NoFma.acospif_p3_any
     "Mathri.Atanpi.F32.P3.NoFma.acospif_p3_any",
   Atanpi.altAcospif Atanpi.F32.P0.NoFma.acospif_p0 Atanpi.acospifCr Atanpi.acospifCr_any
     "Mathri.Atanpi.acospifCr_any" Atanpi.F32.P0.NoFma.acospif_p0_any
     "Mathri.Atanpi.F32.P0.NoFma.acospif_p0_any",
   Atanpi.altAcospif Atanpi.F32.P0.NoFma.acospif_p0V Atanpi.acospifCr Atanpi.acospifCr_any
     "Mathri.Atanpi.acospifCr_any" Atanpi.F32.P0.NoFma.acospif_p0V_any
     "Mathri.Atanpi.F32.P0.NoFma.acospif_p0V_any",
   Atan.altAsinf Atan.F32.P1.NoFma.Inst.asinf_p1 Atan.F32.CrAlt.asinfNf Atan.F32.CrAlt.asinfNf_any
     "Mathri.Atan.F32.CrAlt.asinfNf_any" Atan.F32.CrAlt.asinf_p1_nf_any
       "Mathri.Atan.F32.CrAlt.asinf_p1_nf_any",
   Atan.altAsinf Atan.F32.P6.NoFma.Inst.asinf_p6 Atan.F32.CrAlt.asinfNf Atan.F32.CrAlt.asinfNf_any
     "Mathri.Atan.F32.CrAlt.asinfNf_any" Atan.F32.CrAlt.asinf_p6_nf_any
       "Mathri.Atan.F32.CrAlt.asinf_p6_nf_any",
   Atan.altAcosf Atan.F32.P1.NoFma.Inst.acosf_p1 Atan.F32.CrAlt.acosfNf Atan.F32.CrAlt.acosfNf_any
     "Mathri.Atan.F32.CrAlt.acosfNf_any" Atan.F32.CrAlt.acosf_p1_nf_any
       "Mathri.Atan.F32.CrAlt.acosf_p1_nf_any",
   Atan.altAcosf Atan.F32.P6.NoFma.Inst.acosf_p6 Atan.F32.CrAlt.acosfNf Atan.F32.CrAlt.acosfNf_any
     "Mathri.Atan.F32.CrAlt.acosfNf_any" Atan.F32.CrAlt.acosf_p6_nf_any
       "Mathri.Atan.F32.CrAlt.acosf_p6_nf_any",
   Atan.altAsinf Atan.F32.P0.NoFma.asinf_p0 Atan.F32.CrAlt.asinfNf Atan.F32.CrAlt.asinfNf_any
     "Mathri.Atan.F32.CrAlt.asinfNf_any" Atan.F32.CrAlt.asinf_p0_nf_any
       "Mathri.Atan.F32.CrAlt.asinf_p0_nf_any",
   Atan.altAcosf Atan.F32.P0.NoFma.acosf_p0 Atan.F32.CrAlt.acosfNf Atan.F32.CrAlt.acosfNf_any
     "Mathri.Atan.F32.CrAlt.acosfNf_any" Atan.F32.CrAlt.acosf_p0_nf_any
       "Mathri.Atan.F32.CrAlt.acosf_p0_nf_any"]

/-- The binary32 programs of two arguments that run, outside round-to-nearest, a program of
`anyModes32Of2` (`Mathri.AltMode32Of2`), as `altModes32`. -/
def altModes32Of2 : List AltMode32Of2 :=
  [Atan2.altAtan2f Atan2.F32.P2.Gen.certified Atan2.F32.P0.RowAny.certified Atan2.F32.P0.RowAny.any
     "Mathri.Atan2.F32.P0.RowAny.any" Atan2.F32.P2.Gen.atan2f_p2_any
     "Mathri.Atan2.F32.P2.Gen.atan2f_p2_any",
   Atan2.altAtan2f Atan2.F32.P5.Gen.certified Atan2.F32.P0.RowAny.certified Atan2.F32.P0.RowAny.any
     "Mathri.Atan2.F32.P0.RowAny.any" Atan2.F32.P5.Gen.atan2f_p5_any
     "Mathri.Atan2.F32.P5.Gen.atan2f_p5_any",
   Atan2.altAtan2f Atan2.F32.P0.Row.atan2f_p0 Atan2.F32.P0.RowAny.certified Atan2.F32.P0.RowAny.any
     "Mathri.Atan2.F32.P0.RowAny.any" Atan2.F32.P0.Row.atan2f_p0_any
     "Mathri.Atan2.F32.P0.Row.atan2f_p0_any",
   Atan2.altAtan2f Atan2.F32.P12.Row.atan2f_p12 Atan2.F32.P0.RowAny.certified Atan2.F32.P0.RowAny.any
     "Mathri.Atan2.F32.P0.RowAny.any" Atan2.F32.P12.Row.atan2f_p12_any
     "Mathri.Atan2.F32.P12.Row.atan2f_p12_any"]

/-- The programs of FMA-free ladders of two arguments that run, outside round-to-nearest, an
FMA-free program proved in every mode (`anyModes32Of2NoFma`, or a program of both ladders in
`anyModes32Of2`), as `altModes32NoFma`. -/
def altModes32Of2NoFma : List AltMode32Of2 := []

/-- The correctly rounded binary64 programs that round in every mode themselves
(`Mathri.CRMode64`): printed without the rounding-mode guard, as `crModes32` for binary32. A
program that serves both ladders (no FMA) is listed here only. -/
def crModes64 : List CRMode64 :=
  [⟨Rsqrt.rsqrt, .mk Rsqrt.rsqrtR, fun v => 0 < v, Rsqrt.ofRsqrtCR Rsqrt.F64.CR.Gen.cr, rfl,
     fun {m} _ x hx hd _ => by
       rw [Erased.out_mk]; exact (Rsqrt.F64.CR.Gen.spec m).1 x hx hd,
     "Mathri.Rsqrt.F64.CR.Gen.spec"⟩,
   ⟨Rsqrt.rsqrt, .mk Rsqrt.rsqrtR, fun v => 0 < v, Rsqrt.ofRsqrtCR Rsqrt.F64.CR.GenWide.cr, rfl,
     fun {m} _ x hx hd _ => by
       rw [Erased.out_mk]; exact (Rsqrt.F64.CR.GenWide.spec m).1 x hx hd,
     "Mathri.Rsqrt.F64.CR.GenWide.spec"⟩,
   ⟨Cbrt.cbrt, .mk Real.cbrt, fun _ => True, Cbrt.ofCbrtCR Cbrt.F64.CR.Gen.cr, rfl,
     fun {m} _ x hx _ h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Cbrt.F64.CR.Gen.spec m).1 x hx fun e => h0 (by rw [e, Real.cbrt_zero]),
     "Mathri.Cbrt.F64.CR.Gen.spec"⟩,
   ⟨Erf.erf64, .mk FloatLib.Numerics.erf, fun _ => True, Erf.ofErfCR Erf.F64.CR.QuickInst.cr, rfl,
     fun {m} _ x hx _ h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact Erf.F64.CR.QuickInst.isRound m hx h0,
     "Mathri.Erf.F64.CR.QuickInst.isRound"⟩,
   ⟨Erfc.erfc64, .mk FloatLib.Numerics.erfc, fun _ => True,
     Erfc.ofErfcCR Erfc.F64.CR.DirInst.cr, rfl,
     fun {m} _ x hx _ _ => by
       rw [Erased.out_mk]; exact Erfc.F64.CR.DirInst.isRound m hx,
     "Mathri.Erfc.F64.CR.DirInst.isRound"⟩]

/-- The same for the FMA-free variants of the programs of `crModes64`: needed when the FMA-free
ladder runs another program under the same name. -/
def crModes64NoFma : List CRMode64 :=
  [⟨Rsqrt.rsqrt, .mk Rsqrt.rsqrtR, fun v => 0 < v, Rsqrt.ofRsqrtCR Rsqrt.F64.CR.Gen.crNoFma, rfl,
     fun {m} _ x hx hd _ => by
       rw [Erased.out_mk]; exact (Rsqrt.F64.CR.Gen.specNoFma m).1 x hx hd,
     "Mathri.Rsqrt.F64.CR.Gen.specNoFma"⟩,
   ⟨Cbrt.cbrt, .mk Real.cbrt, fun _ => True, Cbrt.ofCbrtCR Cbrt.F64.CR.Gen.crNoFma, rfl,
     fun {m} _ x hx _ h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact (Cbrt.F64.CR.Gen.specNoFma m).1 x hx fun e => h0 (by rw [e, Real.cbrt_zero]),
     "Mathri.Cbrt.F64.CR.Gen.specNoFma"⟩,
   ⟨Erf.erf64, .mk FloatLib.Numerics.erf, fun _ => True, Erf.ofErfCR Erf.F64.CR.Row.NoFma.cr, rfl,
     fun {m} _ x hx _ h0 => by
       rw [Erased.out_mk] at h0 ⊢
       exact Erf.F64.CR.Row.NoFma.isRound m hx h0,
     "Mathri.Erf.F64.CR.Row.NoFma.isRound"⟩,
   ⟨Erfc.erfc64, .mk FloatLib.Numerics.erfc, fun _ => True, Erfc.ofErfcCR Erfc.F64.CR.Row.NoFma.cr, rfl,
     fun {m} _ x hx _ _ => by
       rw [Erased.out_mk]; exact Erfc.F64.CR.Row.NoFma.isRound m hx,
     "Mathri.Erfc.F64.CR.Row.NoFma.isRound"⟩]

/-- The binary64 programs that run, outside round-to-nearest, a program proved in the caller's
mode on part of the domain (`Mathri.AltMode64`): printed with `MATHRI_RM_ALT64` in place of the
guard, the program of the caller's mode hidden beside them. -/
def altModes64 : List AltMode64 :=
  [Exp.F64.AnyMode.Inst.p9,
    Log2.F64.AnyMode.Inst.p0, Log2.F64.AnyMode.Inst.p1, Log2.F64.AnyMode.Inst.p2,
    Log2.F64.AnyMode.Inst.p3, Log2.F64.AnyMode.Inst.p20, Log2.F64.AnyMode.Inst.p26,
    Log.F64.AnyMode.Inst.p0, Log.F64.AnyMode.Inst.p1, Log.F64.AnyMode.Inst.p2,
    Log.F64.AnyMode.Inst.p3, Log.F64.AnyMode.Inst.p20, Log.F64.AnyMode.Inst.p26,
    Log10.F64.AnyMode.Inst.p0, Log10.F64.AnyMode.Inst.p2, Log10.F64.AnyMode.Inst.p4,
    Log10.F64.AnyMode.Inst.p20, Log10.F64.AnyMode.Inst.p27,
    Sinh.F64.AnyMode.HypInst.cosh_p0, Sinh.F64.AnyMode.HypInst.cosh_p5,
    Sinh.F64.AnyMode.HypInst.sinh_p0, Sinh.F64.AnyMode.HypInst.sinh_p5,
    Sinh.F64.AnyMode.TanhTabInst.tanh_p0, Sinh.F64.AnyMode.TanhTabInst.tanh_p2,
    Sinh.F64.AnyMode.TanhInst.tanh_p2,
    Asinh.F64.AnyMode.OneDivInst.atanh_p0, Asinh.F64.AnyMode.OneDivInst.atanh_p1,
    Asinh.F64.AnyMode.OneDivInst.atanh_p2,
    Asinh.F64.AnyMode.OneDivInst.atanh_p26, Asinh.F64.AnyMode.OneDivInst.asinh_p0,
    Asinh.F64.AnyMode.OneDivInst.asinh_p1, Asinh.F64.AnyMode.OneDivInst.asinh_p3,
    Asinh.F64.AnyMode.OneDivInst.asinh_p26,
    Asinh.F64.AnyMode.OneDivInst.acosh_p0, Asinh.F64.AnyMode.OneDivInst.acosh_p1,
    Asinh.F64.AnyMode.OneDivInst.acosh_p3, Asinh.F64.AnyMode.OneDivInst.acosh_p26, Erf.F64.P0.Row.Gen.alt,
    Erf.F64.P4.Row.Gen.alt, Erfc.F64.P0.Row.Gen.alt, Erfc.F64.P5.Row.Gen.alt, Rsqrt.F64.AnyMode.NoFma.p2,
    Rsqrt.F64.AnyMode.NoFma.p2Div,
    Rsqrt.F64.AnyMode.NoFma.p43,
    Cbrt.F64.P40.Gen.alt, Cbrt.F64.P31.Gen.alt, Cbrt.F64.P21.Gen.alt,
    Cbrt.F64.P12.Gen.alt, Cbrt.F64.P5.Gen.alt,
    Cbrt.F64.AnyMode.p24, Cbrt.F64.AnyMode.p15, Cbrt.F64.P0.Gen.alt,
    Sin.F64.AnyMode.Inst.p0, Sin.F64.AnyMode.Inst.p2, Sin.F64.AnyMode.Inst.p9,
    Sin.F64.AnyMode.Inst.p26, Sin.F64.AnyMode.Inst.p29,
    Cos.F64.AnyMode.Inst.p0, Cos.F64.AnyMode.Inst.p2, Cos.F64.AnyMode.Inst.p9,
    Cos.F64.AnyMode.Inst.p26,
    Tan.F64.AnyMode.Inst.p0, Tan.F64.AnyMode.Inst.p2, Tan.F64.AnyMode.Inst.p10,
    Tan.F64.AnyMode.Inst.p27, Tan.F64.AnyMode.Inst.p0v, Tan.F64.AnyMode.Inst.p2v,
    Tan.F64.AnyMode.Inst.p10v, Tan.F64.AnyMode.Inst.p27v, Pi.F64.AnyMode.RowInst.sinpi_p0,
    Pi.F64.AnyMode.RowInst.sinpi_p2Row, Pi.F64.AnyMode.RowInst.sinpi_p7Row,
    Pi.F64.AnyMode.RowInst.sinpi_p25Row, Pi.F64.AnyMode.RowInst.sinpi_p2,
    Pi.F64.AnyMode.RowInst.sinpi_p3, Pi.F64.AnyMode.RowInst.sinpi_p26, Pi.F64.AnyMode.RowInst.cospi_p0,
    Pi.F64.AnyMode.RowInst.cospi_p2Row, Pi.F64.AnyMode.RowInst.cospi_p7Row,
    Pi.F64.AnyMode.RowInst.cospi_p25Row, Pi.F64.AnyMode.RowInst.cospi_p2,
    Pi.F64.AnyMode.RowInst.cospi_p3, Pi.F64.AnyMode.RowInst.cospi_p26, Pi.F64.AnyMode.TauInst.tanpi_p0,
    Pi.F64.AnyMode.TauInst.tanpi_p2, Pi.F64.AnyMode.TauInst.tanpi_p19,
    Log2p1.F64.AnyMode.Inst.p0, Log2p1.F64.AnyMode.Inst.p4,
    Log2p1.F64.AnyMode.Inst.p5, Log2p1.F64.AnyMode.Inst.p12, Log2p1.F64.AnyMode.Inst.p28,
    Log10p1.F64.AnyMode.Inst.p0, Log10p1.F64.AnyMode.Inst.p4, Log10p1.F64.AnyMode.Inst.p5,
    Log10p1.F64.AnyMode.Inst.p12, Log10p1.F64.AnyMode.Inst.p28,
    Atan.F64.AnyMode.Inst.atan_p0, Atan.F64.AnyMode.Inst.atan_p12, Atan.F64.AnyMode.Inst.atan_p22,
    Atan.F64.AnyMode.Inst.atan_p27, Atan.F64.AnyMode.SqInst.asin_p0,
    Atan.F64.AnyMode.SqInst.asin_p2, Atan.F64.AnyMode.SqInst.asin_p10, Atan.F64.AnyMode.SqInst.asin_p26,
    Atan.F64.AnyMode.NoFma.Pn.asin_p18Fma, Atan.F64.AnyMode.SqInst.acos_p0, Atan.F64.AnyMode.SqInst.acos_p2,
    Atan.F64.AnyMode.SqInst.acos_p10, Atan.F64.AnyMode.SqInst.acos_p26, Atan.F64.AnyMode.Inst.acos_p19,
    Atan.F64.AnyMode.SqInst.acos_p0_v, Atan.F64.AnyMode.SqInst.acos_p2_v, Atan.F64.AnyMode.SqInst.acos_p10_v,
    Atan.F64.AnyMode.SqInst.acos_p26_v,
    Expm1.F64.AnyMode.WideInst.p0, Expm1.F64.AnyMode.WideInst.p9, Expm1.F64.AnyMode.WideInst.p17,
    Exp2m1.F64.AnyMode.WideInst.p0, Exp2m1.F64.AnyMode.WideInst.p9, Exp2m1.F64.AnyMode.WideInst.p10,
    Exp10m1.F64.AnyMode.WideInst.p0, Exp10m1.F64.AnyMode.WideInst.p8, Exp10m1.F64.AnyMode.WideInst.p9,
    Sinh.F64.AnyMode.P2Inst.sinh_p2, Sinh.F64.AnyMode.HypInst.cosh_p2,
    Atanpi.F64.AnyMode.Inst.atanpi_p0, Atanpi.F64.AnyMode.Inst.atanpi_p0V,
    Atanpi.F64.AnyMode.Inst.atanpi_p4, Atanpi.F64.AnyMode.Inst.atanpi_p13,
    Atanpi.F64.AnyMode.Inst.atanpi_p27, Atanpi.F64.AnyMode.Inst.atanpi_p28,
    Atanpi.F64.AnyMode.NoFma.Pn.asinpi_p0Fma, Atanpi.F64.AnyMode.NoFma.Pn.asinpi_p2Fma,
    Atanpi.F64.AnyMode.ArcInst.asinpi_p3, Atanpi.F64.AnyMode.NoFma.Pn.asinpi_p26Fma,
    Atanpi.F64.AnyMode.ArcInst.asinpi_p27, Atanpi.F64.AnyMode.QuickInst.acospi_p0,
    Atanpi.F64.AnyMode.QuickInst.acospi_p2, Atanpi.F64.AnyMode.ArcInst.acospi_p3,
    Atanpi.F64.AnyMode.QuickInst.acospi_p26, Atanpi.F64.AnyMode.ArcInst.acospi_p27]

/-- The same for the programs of FMA-free ladders. -/
def altModes64NoFma : List AltMode64 :=
  [Erf.F64.P0.Row.NoFma.alt, Erf.F64.P4.Row.NoFma.alt, Cbrt.F64.P0.Gen.altNoFma]

/-- The programs of two arguments, or of binary32, that outside round-to-nearest first try a program proved
in the caller's mode (`Mathri.TryMode`, `MATHRI_RM_TRY`). -/
def tryModes : List TryMode :=
  [Hypot.F64.AnyMode.Inst.p0, Hypot.F64.AnyMode.Inst.p0Scalar, Hypot.F64.AnyMode.Inst.p1,
    Hypot.F64.AnyMode.Inst.p1Scalar, Hypot.F64.AnyMode.Inst.p0Wide, Hypot.F64.AnyMode.Inst.p1Wide,
    Hypot.F64.AnyMode.NoFma.Inst.p45, Hypot.F64.Direct.altP45Scalar, Hypot.F64.AnyMode.NoFma.Inst.p49,
    Hypot.F64.Direct.altP49Scalar,
    Hypot.F32.AnyMode.Inst.p1, Hypot.F32.AnyMode.Inst.p20,
    Pow.F32.Any.Lite.powf_p0_f64, Pow.F32.Any.Lite.powf_p7, Pow.F32.Any.Lite.powf_p9, Pow.F32.Any.Lite.powf_p14, Pow.F32.Any.Lite.powf_p14_f64,
    Pow.F32.Any.Lite.powrf_p0_f64, Pow.F32.Any.Lite.powrf_p7, Pow.F32.Any.Lite.powrf_p9, Pow.F32.Any.Lite.powrf_p14, Pow.F32.Any.Lite.powrf_p14_f64, Pow.F32.Any.pownf_p0, Pow.F32.Any.pownf_p7,
    Pow.F32.Any.pownf_p9, Pow.F32.Any.pownf_p14, Pow.F32.Any.pownf_p14_f64, Rootn.F32.Any.rootnf_p0,
    Rootn.F32.Any.rootnf_p7, Rootn.F32.Any.rootnf_p14, Rootn.F32.Any.rootnf_p14_f64,
    Pow.F64.AnyMode.Early.pow_p0, Pow.F64.AnyMode.Early.pow_p12, Pow.F64.AnyMode.Early.pow_p25,
    Pow.F64.AnyMode.Inst.powr_p0, Pow.F64.AnyMode.Early.powr_p12, Pow.F64.AnyMode.Early.powr_p25,
    Pow.F64.AnyMode.Inst.pown_p0, Pow.F64.AnyMode.Early.pown_p12, Pow.F64.AnyMode.Early.pown_p25,
    Rootn.F64.AnyMode.Inst.rootn_p0, Rootn.F64.AnyMode.Inst.rootn_p12, Rootn.F64.AnyMode.Inst.rootn_p25,
    Compoundn.F64.AnyMode.Inst.compoundn_p0, Compoundn.F64.AnyMode.Inst.compoundn_p12,
    Compoundn.F64.AnyMode.Inst.compoundn_p25,
    Compoundn.F32.Any.compoundnf_p0, Compoundn.F32.Any.compoundnf_p7, Compoundn.F32.Any.compoundnf_p14,
    Compoundn.F32.Any.compoundnf_p14_f64,
    Atanpi.F32.Any.atan2pif_p0, Atanpi.F32.Any.atan2pif_p0_scalar,
    Atanpi.F32.Any.atan2pif_p3, Atanpi.F32.Any.atan2pif_p6, Atanpi.F32.Any.atan2pif_p12,
    Atan2.F64.AnyMode.Inst.p0, Atan2.F64.AnyMode.Inst.p3, Atan2.F64.AnyMode.Inst.p6,
    Atan2.F64.AnyMode.Inst.p12, Atan2.F64.AnyMode.Inst.p27, Atanpi.F64.AnyMode.Atan2Inst.p0,
    Atanpi.F64.AnyMode.Atan2Inst.p4, Atanpi.F64.AnyMode.Atan2Inst.p6, Atanpi.F64.AnyMode.Atan2Inst.p13]

/-- The same for the programs of FMA-free ladders. -/
def tryModesNoFma : List TryMode := [Hypot.F32.AnyMode.Inst.p20D,
    Atan2.Any.NoFma.atan2f_p0, Atan2.Any.NoFma.atan2f_p12, Atan2.Any.NoFma.atan2f_p13,
    Pow.F32.Any.NoFma.powf_p9, Pow.F32.Any.NoFma.powf_p14, Pow.F32.Any.NoFma.powrf_p9,
    Pow.F32.Any.NoFma.powrf_p14, Pow.F32.Any.NoFma.pownf_p0, Pow.F32.Any.NoFma.pownf_p7,
    Pow.F32.Any.NoFma.pownf_p14, Pow.F32.Any.NoFma.pownf_p14_f64, Rootn.F32.Any.NoFma.rootnf_p0,
    Rootn.F32.Any.NoFma.rootnf_p7, Rootn.F32.Any.NoFma.rootnf_p14, Rootn.F32.Any.NoFma.rootnf_p14_f64,
    Compoundn.F32.Any.NoFma.compoundnf_p0, Compoundn.F32.Any.NoFma.compoundnf_p7,
    Compoundn.F32.Any.NoFma.compoundnf_p14, Compoundn.F32.Any.NoFma.compoundnf_p14_f64,
    Atanpi.F32.Any.NoFma.atan2pif_p2,
    Atanpi.F32.Any.NoFma.atan2pif_p12, Atanpi.F32.Any.NoFma.atan2pif_p13]

/-- The same as `altDirs64` for a function of two arguments or of binary32 (`Mathri.TryDir`). -/
def tryDirs : List TryDir := [Hypot.F64.AnyMode.Inst.altDir, Hypot.F32.AnyMode.Inst.altDir,
    Pow.F32.Any.powfDir, Pow.F32.Any.powrfDir, Pow.F32.Any.pownfDir, Rootn.F32.Any.rootnfDir,
    Pow.F64.AnyMode.Inst.powDir, Pow.F64.AnyMode.Inst.powrDir, Pow.F64.AnyMode.Inst.pownDir,
    Rootn.F64.AnyMode.Inst.rootnDir, Compoundn.F64.AnyMode.Inst.compoundnDir,
    Compoundn.F32.Any.compoundnfDir, Atan2.F32.CR.Row.Any.atan2fDir,
    Atanpi.F32.CR.Atan2Row.Any.atan2pifDir, Atanpi.F64.AnyMode.Atan2Inst.altDir]

/-- The binary32 `sin` programs on a domain `|x| ≤ M`: work versions. -/
def sinfDomain : List Sin.CertifiedSin := [
  Sin.F32.P3.GenM256.certified,
  Sin.F32.P5.GenM256.certified,
  Sin.F32.P3.GenM32768.certified,
  Sin.F32.P0.GenM32768.certified
]

/-- The binary32 `cos` programs on a domain `|x| ≤ M`: work versions. -/
def cosfDomain : List Cos.CertifiedCos := [
  Cos.F32.P3.GenM256.certified,
  Cos.F32.P5.GenM256.certified,
  Cos.F32.P3.GenM32768.certified,
  Cos.F32.P0.GenM32768.certified
]

/-- What runs under a work version's name on a domain with hardware FMA (`fma`) or without: the
program itself when it has no FMA, else its automatic variant (`Mathri.Registry.NoFma`), if any. -/
def runAs {C : Type} (fma : Bool) (c : C) (hasFma : C → Bool) (nf : Option C) : Option C :=
  if fma || !hasFma c then some c else nf

/-- Every program `mathri-emit` prints, binary32, that a target with hardware FMA (`fma`) or without
has (`Fam.runs`), and its accuracy. -/
def progs32 (fma : Bool) : List (IR.Fn1 × Acc) :=
  fams.flatMap (fun φ => (φ.runs fma).filterMap fun m =>
    (φ.F.progs.asFn1 m.impl.fn).map (·, m.impl.acc)) ++
  sinfDomain.filterMap (fun c =>
    (runAs fma c (·.fn.body.hasFma) (NoFma.forSin c)).map fun c => (c.fn, .p c.p)) ++
  cosfDomain.filterMap (fun c =>
    (runAs fma c (·.fn.body.hasFma) (NoFma.forCos c)).map fun c => (c.fn, .p c.p))

/-- Every program `mathri-emit` prints, binary64, as `progs32`. -/
def progs64 (fma : Bool) : List (IR.Fn1D × Acc) :=
  fams.flatMap fun φ => (φ.runs fma).filterMap fun m =>
    (φ.F.progs.asFn1D m.impl.fn).map (·, m.impl.acc)

/-- Every program of two arguments `mathri-emit` prints, binary32, as `progs32`. -/
def progs32x2 (fma : Bool) : List (IR.Fn2 × Acc) :=
  fams.flatMap fun φ => (φ.runs fma).filterMap fun m =>
    (φ.F.progs.asFn2 m.impl.fn).map (·, m.impl.acc)

/-- Every program of two arguments `mathri-emit` prints, binary64, as `progs32`. -/
def progs64x2 (fma : Bool) : List (IR.Fn2D × Acc) :=
  fams.flatMap fun φ => (φ.runs fma).filterMap fun m =>
    (φ.F.progs.asFn2D m.impl.fn).map (·, m.impl.acc)

/-- Every program of a binary32 and an integer `mathri-emit` prints, as `progs32`. -/
def progs32n (fma : Bool) : List (IR.Fn2N × Acc) :=
  fams.flatMap fun φ => (φ.runs fma).filterMap fun m =>
    (φ.F.progs.asFn2N m.impl.fn).map (·, m.impl.acc)

/-- Every program of a binary64 and an integer `mathri-emit` prints, as `progs32`. -/
def progs64n (fma : Bool) : List (IR.Fn2ND × Acc) :=
  fams.flatMap fun φ => (φ.runs fma).filterMap fun m =>
    (φ.F.progs.asFn2ND m.impl.fn).map (·, m.impl.acc)

/-- Interval versions that with FMA first run a program of their own in the caller's mode, on one lane. -/
def tryInsFma : List (TryIn × Registry.Reach) :=
  [Sinh.F64.AnyMode.HypIn.sinh_in, Sinh.F64.AnyMode.HypIn.cosh_in, Sinh.F64.AnyMode.HypIn.tanh_in].map (·, .both [1])

/-- What `mathri-emit` prints: the lists above. -/
def mainEntries : Entries where
  fams := fams
  inFams := inFams
  inSpmd := inSpmd
  dirs32 := dirs32
  dirs32Of2 := dirs32Of2
  dirs32N := dirs32N
  dirs64 := dirs64
  altDirs64 := altDirs64
  dirs64Of2 := dirs64Of2
  dirs64Of2F := dirs64Of2F
  dirs64N := dirs64N
  crModes32 := crModes32
  crModes32NoFma := crModes32NoFma
  crModes32Spmd := crModes32Spmd
  crModes32SpmdNoFma := crModes32SpmdNoFma
  anyModesIn := anyModesIn
  anyModes32 := anyModes32
  anyModes32Spmd := anyModes32Spmd
  anyModes32Of2 := anyModes32Of2
  anyModes32NoFma := anyModes32NoFma
  anyModes32SpmdNoFma := anyModes32SpmdNoFma
  anyModes32Of2NoFma := anyModes32Of2NoFma
  altModes32 := altModes32
  altModes32NoFma := altModes32NoFma
  altModes32Of2 := altModes32Of2
  altModes32Of2NoFma := altModes32Of2NoFma
  crModes64 := crModes64
  crModes64NoFma := crModes64NoFma
  altModes64 := altModes64
  altSplit := Log1p.F64.AnyMode.Inst.splits
  windows64 := Exp2.Window.entries
  altModes64NoFma := altModes64NoFma ++ Registry.AnyNoFma.modes
  altDirs64NoFma := Registry.AnyNoFma.dirs
  altInsNoFma := Registry.AnyNoFma.ins ++ [Atan.F32.IN.AnyCr.acosf_in, Pi.F64.AnyMode.RowIn.sinpiIn,
    Pi.F64.AnyMode.RowIn.cospiIn, Pi.F64.AnyMode.TauIn.tanpiIn, Atanpi.F64.AnyMode.atanpiInFma]
  tryIns := [Atan2.F32.IN.RowAny.atan2fTryIn, Atanpi.F32.IN.Atan2RowAny.atan2pifTryIn]
  tryInsNoFma := Registry.AnyNoFma.tryIns
  tryInsNoFmaF := Registry.AnyNoFma.tryInsF
  tryDirsNoFma := Registry.AnyNoFma.tryDirs ++ [Atan2.Any.atan2fDirNoFma,
    Atanpi.F32.Any.atan2pifDirNoFma, Pow.F32.Any.NoFma.powfDir, Pow.F32.Any.NoFma.powrfDir,
    Hypot.F32.AnyMode.Inst.altDir]
  tryModes := tryModes
  tryModesNoFma := tryModesNoFma ++ Registry.AnyNoFma.tryModes
  trySplitNoFma :=
    [Pow.F32.Any.NoFma.powf_p0, Pow.F32.Any.NoFma.powf_p7, Pow.F32.Any.NoFma.powf_p14_f64,
     Pow.F32.Any.NoFma.powrf_p0, Pow.F32.Any.NoFma.powrf_p7, Pow.F32.Any.NoFma.powrf_p14_f64]
  tryDirs := tryDirs
  tryDirSplit := [Atan2.F64.AnyMode.Inst.altDir]
  switchLanesNoFma := Registry.AnyNoFma.switchLanes
  altInsFma := Registry.AnyNoFma.insFma
  altInsOn := [(Asinh.F64.AnyMode.OneDivIn.asinh_in, ⟨[1, 2, 4, 8], [1]⟩),
    (Asinh.F64.AnyMode.OneDivIn.acosh_in, ⟨[1, 2, 4, 8], [1]⟩),
    (Asinh.F64.AnyMode.OneDivIn.atanh_in, ⟨[1, 2, 4, 8], [1]⟩), (Tan.F64.AnyMode.Inst.inAny, ⟨[1, 2, 4, 8], []⟩),
    -- on 4 lanes and more one change of the mode costs less on x86
    (Atanpi.F64.AnyMode.RowInst.asinpi_in, ⟨[1, 2, 4, 8], [1, 2]⟩),
    (Atanpi.F64.AnyMode.RowInst.acospi_in, ⟨[1, 2, 4, 8], [1, 2]⟩)]
  tryInsFma := tryInsFma
  altIns := [(Sin.F64.AnyMode.Inst.inAny.toAlt, ⟨[1, 2, 4, 8], [1, 2]⟩),
    (Cos.F64.AnyMode.Inst.inAny.toAlt, ⟨[1, 2, 4, 8], [1, 2]⟩)]
  altDirsFma := Registry.AnyNoFma.dirsFma
  altModes64On := Registry.AnyNoFma.modesOn ++ [
    -- without the selects of the SPMD program, which cost latency
    (Atanpi.F64.AnyMode.QuickInst.acospi_p0S, .both [1]), (Atanpi.F64.AnyMode.QuickInst.acospi_p2S, .both [1]),
    (Atanpi.F64.AnyMode.QuickInst.acospi_p26S, .both [1])]
  tryModesOn := Registry.AnyNoFma.tryModesOn
  tryModesNNoFma := Registry.AnyNoFma.tryModesN
  tryModesNOn := Registry.AnyNoFma.tryModesNOn

/-- Attach the independently certified scalar and SPMD fast paths. -/
def library : Entries :=
  Entries.join [mainEntries, {
    trySplitNoFma := [Atanpi.F32.Any.NoFma.atan2pif_p0] }]

end Mathri.Registry
