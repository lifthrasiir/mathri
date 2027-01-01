/-
The FMA-free programs of binary64 that run outside round-to-nearest in the caller's mode, for
`Mathri.Registry`: those of the interval versions (`altInsNoFma`), of the correctly rounded programs
(`altDirs64NoFma`) and of the `_pN` (`altModes64NoFma`). In round-to-nearest the entries keep their programs.
Some programs with FMA run them as well, where they are faster than a change of the mode (`insFma`, `dirsFma`,
`modesOn`, `tryModesOn`), and `asin_in` and `acos_in` with FMA have programs of their own for it (`insWithFma`).
-/
module

public import Mathri.Registry.Base
public import Mathri.Atan.F64.AnyMode.CellIn
public import Mathri.Atan.F64.AnyMode.NoFma.Inst
public import Mathri.Atan.F64.AnyMode.NoFma.ArcInst
public import Mathri.Atan.F64.AnyMode.NoFma.Pn.Inst
public import Mathri.Atanpi.F64.AnyMode.NoFma.Inst
public import Mathri.Atanpi.F64.AnyMode.NoFma.Pn.Inst
public import Mathri.Exp.F64.AnyMode.NoFma.Inst
public import Mathri.Exp.F64.AnyMode.NoFma.Dir
public import Mathri.Exp.F64.AnyMode.NoFma.InAny
public import Mathri.Exp2.F64.AnyMode.NoFma.Inst
public import Mathri.Exp2.F64.AnyMode.NoFma.Dir
public import Mathri.Exp2.F64.AnyMode.NoFma.InAny
public import Mathri.Exp10.F64.AnyMode.NoFma.Inst
public import Mathri.Exp10.F64.AnyMode.NoFma.Dir
public import Mathri.Exp10.F64.AnyMode.NoFma.InAny
public import Mathri.Sin.F64.AnyMode.NoFma.Inst
public import Mathri.Cos.F64.AnyMode.NoFma.Inst
public import Mathri.Tan.F64.AnyMode.NoFma.Inst
public import Mathri.Pi.F64.AnyMode.NoFma.Inst
public import Mathri.Log.F64.AnyMode.NoFma.Inst
public import Mathri.Log2.F64.AnyMode.NoFma.Inst
public import Mathri.Log10.F64.AnyMode.NoFma.Inst
public import Mathri.Log1p.F64.AnyMode.NoFma.Inst
public import Mathri.Log2p1.F64.AnyMode.NoFma.Inst
public import Mathri.Log10p1.F64.AnyMode.NoFma.Inst
public import Mathri.Expm1.F64.AnyMode.NoFma.Inst
public import Mathri.Sinh.F64.AnyMode.NoFma.Inst
public import Mathri.Sinh.F64.AnyMode.NoFma.TanhInst
public import Mathri.Exp2m1.F64.AnyMode.NoFma.Inst
public import Mathri.Exp10m1.F64.AnyMode.NoFma.Inst
public import Mathri.Asinh.F64.AnyMode.NoFma.Inst
public import Mathri.Atan2.F64.AnyMode.NoFma.Inst
public import Mathri.Atan2.F64.AnyMode.NoFma.In
public import Mathri.Atanpi.F64.AnyMode.NoFma.Atan2Inst
public import Mathri.Atanpi.F64.AnyMode.NoFma.Atan2In
public import Mathri.Tgamma.F64.AnyMode.NoFma.Inst
public import Mathri.Lgamma.F64.AnyMode.NoFma.Inst
public import Mathri.Erf.F64.AnyMode.NoFma.Inst
public import Mathri.Erfc.F64.AnyMode.NoFma.Inst
public import Mathri.Atan2.F32.AnyMode.In
public import Mathri.Atanpi.F32.AnyMode.Atan2In
public import Mathri.Pow.F32.AnyMode.InTry
public import Mathri.Expm1.F64.AnyMode.NoFma.TryInSpec
public import Mathri.Exp2m1.F64.AnyMode.NoFma.TryInSpec
public import Mathri.Exp10m1.F64.AnyMode.NoFma.TryInSpec
public import Mathri.Sinh.F64.AnyMode.NoFma.TryInSpec
public import Mathri.Sinh.F64.AnyMode.NoFma.CoshTryInSpec
public import Mathri.Sinh.F64.AnyMode.NoFma.TanhTryInSpec
public import Mathri.Rsqrt.F64.AnyMode.NoFma.Fn
public import Mathri.Rsqrt.F64.AnyMode.NoFma.CrSpec
public import Mathri.Cbrt.F64.AnyMode.Fn
public import Mathri.Cbrt.F64.P40.Gen
public import Mathri.Rsqrt.F64.AnyMode.NoFma.In
public import Mathri.Hypot.F64.AnyMode.NoFma.Inst
public import Mathri.Hypot.F64.AnyMode.NoFma.In
public import Mathri.Pow.F64.AnyMode.NoFma.Inst
public import Mathri.Pow.F64.AnyMode.NoFma.TryInSpec
public import Mathri.Compoundn.F64.AnyMode.NoFma.TryInSpec
public import Mathri.Rootn.F64.AnyMode.NoFma.Inst
public import Mathri.Compoundn.F64.AnyMode.NoFma.Inst

@[expose] public section

namespace Mathri.Registry.AnyNoFma

open Mathri

/-- The interval versions that run another program with FMA in the directed modes: of each name the scalar
program, then that of the SPMD versions. -/
def insWithFma : List AnyModeIn :=
  [Atan.Cell.asinInAny, Atan.Cell.asinInAnyV, Atan.Cell.acosInAny, Atan.Cell.acosInAnyV]

/-- The interval versions. -/
def ins : List AnyModeIn :=
  [Atan.F64.AnyMode.NoFma.Inst.inAny, Atan.F64.AnyMode.NoFma.ArcInst.asinInAny,
    Atan.F64.AnyMode.NoFma.ArcInst.acosInAny, Atanpi.F64.AnyMode.NoFma.Inst.atanpiInAny,
    Atanpi.F64.AnyMode.NoFma.Inst.asinpiInAny, Atanpi.F64.AnyMode.NoFma.Inst.acospiInAny,
    Exp.F64.AnyMode.NoFma.In.inAny, Exp2.F64.AnyMode.NoFma.In.inAny,
    Exp10.F64.AnyMode.NoFma.In.inAny, Sin.F64.AnyMode.NoFma.Inst.inAny, Cos.F64.AnyMode.NoFma.Inst.inAny,
    Tan.F64.AnyMode.NoFma.Inst.inAny, Log.F64.AnyMode.NoFma.Inst.inAny,
    Log2.F64.AnyMode.NoFma.Inst.inAny, Log10.F64.AnyMode.NoFma.Inst.inAny,
    Pi.F64.AnyMode.NoFma.Inst.sinpiIn, Pi.F64.AnyMode.NoFma.Inst.cospiIn,
    Pi.F64.AnyMode.NoFma.Inst.tanpiIn, Asinh.F64.AnyMode.NoFma.Inst.asinhInAny,
    Asinh.F64.AnyMode.NoFma.Inst.acoshInAny, Asinh.F64.AnyMode.NoFma.Inst.atanhInAny,
    Log1p.F64.AnyMode.NoFma.Inst.inAny, Log2p1.F64.AnyMode.NoFma.Inst.inAny,
    Log10p1.F64.AnyMode.NoFma.Inst.inAny, Rsqrt.F64.AnyMode.NoFma.inAny, Hypot.F64.AnyMode.NoFma.inAny,
    Erf.F64.AnyMode.NoFma.Inst.inAny, Atan2.F64.AnyMode.inAny,
    Atanpi.F64.AnyMode.NoFma.inAny] ++ insWithFma

/-- The fast paths of the interval versions, which leave the inputs they cannot decide to a change of the
mode. -/
def tryIns : List TryIn :=
  [Erfc.F64.AnyMode.NoFma.Inst.tryIn, Expm1.F64.AnyMode.NoFma.Try.tryIn,
    Exp2m1.F64.AnyMode.NoFma.Try.tryIn, Exp10m1.F64.AnyMode.NoFma.Try.tryIn, Sinh.shaTryIn, Sinh.chTryIn,
    Sinh.thTryIn, Atan2.Any.atan2fTryIn, Atanpi.F32.Any.atan2pifTryIn, Pow.F32.Any.powfTryIn,
    Pow.F32.Any.powrfTryIn, Tgamma.F64.AnyMode.NoFma.Inst.tryIn,
    Lgamma.F64.AnyMode.NoFma.Inst.tryIn]

/-- The interval versions of the families that can fail. -/
def tryInsF : List TryInF :=
  [Pow.F64.AnyMode.NoFma.powTryIn, Pow.F64.AnyMode.NoFma.powrTryIn, Pow.F64.AnyMode.NoFma.pownTryIn,
    Compoundn.F64.AnyMode.NoFma.tryIn]

/-- The fast paths of the directed modes of `_cr`. -/
def dirs : List AltDir64 :=
  [Sinh.F64.AnyMode.NoFma.Inst.sinh_cr, Sinh.F64.AnyMode.NoFma.Inst.cosh_cr,
    Atan.F64.AnyMode.NoFma.Inst.altDir, Atan.F64.AnyMode.NoFma.ArcInst.asinDir,
    Atan.F64.AnyMode.NoFma.ArcInst.acosDir, Atanpi.F64.AnyMode.NoFma.Inst.atanpiDir,
    Atanpi.F64.AnyMode.NoFma.Inst.asinpiDir, Atanpi.F64.AnyMode.NoFma.Inst.acospiDir,
    Exp.F64.AnyMode.NoFma.Dir.altDir, Exp2.F64.AnyMode.NoFma.Dir.altDir,
    Exp10.F64.AnyMode.NoFma.Dir.altDir, Sin.F64.AnyMode.NoFma.Inst.altDir, Cos.F64.AnyMode.NoFma.Inst.altDir,
    Tan.F64.AnyMode.NoFma.Inst.altDir, Log.F64.AnyMode.NoFma.Inst.altDir,
    Log2.F64.AnyMode.NoFma.Inst.altDir, Log10.F64.AnyMode.NoFma.Inst.altDir,
    Expm1.F64.AnyMode.NoFma.Inst.altDir, Pi.F64.AnyMode.NoFma.Inst.sinpiDir,
    Pi.F64.AnyMode.NoFma.Inst.cospiDir, Pi.F64.AnyMode.NoFma.Inst.tanpiDir,
    Asinh.F64.AnyMode.NoFma.Inst.asinhDir, Asinh.F64.AnyMode.NoFma.Inst.acoshDir,
    Asinh.F64.AnyMode.NoFma.Inst.atanhDir, Rsqrt.F64.AnyMode.NoFma.altDir,
    Log1p.F64.AnyMode.NoFma.Inst.altDir, Log2p1.F64.AnyMode.NoFma.Inst.altDir,
    Log10p1.F64.AnyMode.NoFma.Inst.altDir, Sinh.F64.AnyMode.NoFma.TanhInst.tanh_cr,
    Exp2m1.F64.AnyMode.NoFma.Inst.altDir, Exp10m1.F64.AnyMode.NoFma.Inst.altDir,
    Erf.F64.AnyMode.NoFma.Inst.altDir, Tgamma.F64.AnyMode.NoFma.Inst.altDir,
    Lgamma.F64.AnyMode.NoFma.Inst.altDir]

/-- The same with two arguments. -/
def tryDirs : List TryDir :=
  [Hypot.F64.AnyMode.NoFma.Inst.altDir, Pow.F64.AnyMode.NoFma.Inst.powDir,
    Pow.F64.AnyMode.NoFma.Inst.powrDir, Pow.F64.AnyMode.NoFma.Inst.pownDir,
    Rootn.F64.AnyMode.NoFma.Inst.rootnDir, Compoundn.F64.AnyMode.NoFma.Inst.compoundnDir,
    Atan2.F64.AnyMode.NoFma.Inst.altDir, Atanpi.F64.AnyMode.NoFma.Atan2Inst.altDir]

/-- The programs of `_pN`. -/
def modes : List AltMode64 :=
  [Sinh.F64.AnyMode.NoFma.Inst.sinh_p0, Erfc.F64.AnyMode.NoFma.Inst.altP0,
    Erfc.F64.AnyMode.NoFma.Inst.altP5,
    Atan.F64.AnyMode.NoFma.Inst.atan_p0, Atan.F64.AnyMode.NoFma.Inst.atan_p22,
    Atan.F64.AnyMode.NoFma.Inst.atan_p27, Atan.F64.AnyMode.NoFma.Pn.asin_p0,
    Atan.F64.AnyMode.NoFma.Pn.asin_p2, Atan.F64.AnyMode.NoFma.Pn.asin_p10,
    Atan.F64.AnyMode.NoFma.Pn.asin_p18, Atan.F64.AnyMode.NoFma.Pn.asin_p26,
    Atan.F64.AnyMode.NoFma.Pn.acos_p0, Atan.F64.AnyMode.NoFma.Pn.acos_p2,
    Atan.F64.AnyMode.NoFma.Pn.acos_p19, Atan.F64.AnyMode.NoFma.Pn.acos_p26,
    Atanpi.F64.AnyMode.NoFma.Inst.atanpi_p0, Atanpi.F64.AnyMode.NoFma.Pn.asinpi_p0,
    Atanpi.F64.AnyMode.NoFma.Pn.asinpi_p3, Atanpi.F64.AnyMode.NoFma.Pn.asinpi_p27,
    Atanpi.F64.AnyMode.NoFma.Pn.acospi_p0, Atanpi.F64.AnyMode.NoFma.Pn.acospi_p3,
    Atanpi.F64.AnyMode.NoFma.Pn.acospi_p27,
    Exp.F64.AnyMode.NoFma.Inst.p0, Exp.F64.AnyMode.NoFma.Inst.p1,
    Exp.F64.AnyMode.NoFma.Inst.p4, Exp.F64.AnyMode.NoFma.Inst.p30,
    Exp.F64.AnyMode.NoFma.Inst.p49, Exp2.F64.AnyMode.NoFma.Inst.p0,
    Exp2.F64.AnyMode.NoFma.Inst.p1, Exp2.F64.AnyMode.NoFma.Inst.p4,
    Exp2.F64.AnyMode.NoFma.Inst.p49, Exp10.F64.AnyMode.NoFma.Inst.p0,
    Exp10.F64.AnyMode.NoFma.Inst.p1, Exp10.F64.AnyMode.NoFma.Inst.p4,
    Exp10.F64.AnyMode.NoFma.Inst.p30, Exp10.F64.AnyMode.NoFma.Inst.p49,
    Sin.F64.AnyMode.NoFma.Inst.p0, Sin.F64.AnyMode.NoFma.Inst.p2, Sin.F64.AnyMode.NoFma.Inst.p9,
    Sin.F64.AnyMode.NoFma.Inst.p26, Cos.F64.AnyMode.NoFma.Inst.p0, Cos.F64.AnyMode.NoFma.Inst.p2,
    Cos.F64.AnyMode.NoFma.Inst.p9, Cos.F64.AnyMode.NoFma.Inst.p26, Tan.F64.AnyMode.NoFma.Inst.p0,
    Tan.F64.AnyMode.NoFma.Inst.p2, Tan.F64.AnyMode.NoFma.Inst.p10,
    Tan.F64.AnyMode.NoFma.Inst.p27, Log.F64.AnyMode.NoFma.Inst.p0, Log.F64.AnyMode.NoFma.Inst.p3,
    Log.F64.AnyMode.NoFma.Inst.p20, Log2.F64.AnyMode.NoFma.Inst.p0,
    Log2.F64.AnyMode.NoFma.Inst.p3, Log2.F64.AnyMode.NoFma.Inst.p20,
    Log10.F64.AnyMode.NoFma.Inst.p0, Log10.F64.AnyMode.NoFma.Inst.p3,
    Log10.F64.AnyMode.NoFma.Inst.p20, Expm1.F64.AnyMode.NoFma.Inst.p0,
    Expm1.F64.AnyMode.NoFma.Inst.p9, Sinh.F64.AnyMode.NoFma.Inst.p0,
    Sinh.F64.AnyMode.NoFma.Inst.p2, Pi.F64.AnyMode.NoFma.Inst.sinpi_p0,
    Pi.F64.AnyMode.NoFma.Inst.sinpi_p2, Pi.F64.AnyMode.NoFma.Inst.sinpi_p3,
    Pi.F64.AnyMode.NoFma.Inst.sinpi_p26, Pi.F64.AnyMode.NoFma.Inst.cospi_p0,
    Pi.F64.AnyMode.NoFma.Inst.cospi_p2, Pi.F64.AnyMode.NoFma.Inst.cospi_p3,
    Pi.F64.AnyMode.NoFma.Inst.cospi_p9, Pi.F64.AnyMode.NoFma.Inst.cospi_p26,
    Pi.F64.AnyMode.NoFma.Inst.cospi_p26t, Pi.F64.AnyMode.NoFma.Inst.tanpi_p0,
    Pi.F64.AnyMode.NoFma.Inst.tanpi_p2, Pi.F64.AnyMode.NoFma.Inst.tanpi_p19,
    Cbrt.F64.P40.Gen.altNoFma, Cbrt.F64.AnyMode.p24NoFma, Cbrt.F64.AnyMode.p15NoFma,
    Asinh.F64.AnyMode.NoFma.Inst.asinh_p0, Asinh.F64.AnyMode.NoFma.Inst.asinh_p1,
    Asinh.F64.AnyMode.NoFma.Inst.asinh_p26, Asinh.F64.AnyMode.NoFma.Inst.acosh_p0,
    Asinh.F64.AnyMode.NoFma.Inst.acosh_p1, Asinh.F64.AnyMode.NoFma.Inst.acosh_p26,
    Asinh.F64.AnyMode.NoFma.Inst.atanh_p0, Asinh.F64.AnyMode.NoFma.Inst.atanh_base2,
    Asinh.F64.AnyMode.NoFma.Inst.atanh_p1, Asinh.F64.AnyMode.NoFma.Inst.atanh_p26,
    Log1p.F64.AnyMode.NoFma.Inst.p0, Log1p.F64.AnyMode.NoFma.Inst.p4,
    Log1p.F64.AnyMode.NoFma.Inst.p12, Log1p.F64.AnyMode.NoFma.Inst.p28,
    Log2p1.F64.AnyMode.NoFma.Inst.p0, Log2p1.F64.AnyMode.NoFma.Inst.p5,
    Log2p1.F64.AnyMode.NoFma.Inst.p12, Log2p1.F64.AnyMode.NoFma.Inst.p28,
    Log10p1.F64.AnyMode.NoFma.Inst.p0, Log10p1.F64.AnyMode.NoFma.Inst.p5,
    Log10p1.F64.AnyMode.NoFma.Inst.p12, Log10p1.F64.AnyMode.NoFma.Inst.p28,
    Sinh.F64.AnyMode.NoFma.Inst.sinh_p2, Sinh.F64.AnyMode.NoFma.TanhInst.tanh_p0,
    Sinh.F64.AnyMode.NoFma.TanhInst.tanh_p2,
    Exp2m1.F64.AnyMode.NoFma.Inst.p0, Exp2m1.F64.AnyMode.NoFma.Inst.p9,
    Exp2m1.F64.AnyMode.NoFma.Inst.p10, Exp10m1.F64.AnyMode.NoFma.Inst.p0,
    Exp10m1.F64.AnyMode.NoFma.Inst.p8, Exp10m1.F64.AnyMode.NoFma.Inst.p9]

/-- The same with two arguments. -/
def tryModes : List TryMode :=
  [Hypot.F64.AnyMode.NoFma.Inst.p0, Hypot.F64.AnyMode.NoFma.Inst.p0Scalar,
    Hypot.F64.AnyMode.NoFma.Inst.p1, Hypot.F64.AnyMode.NoFma.Inst.p1Scalar,
    Pow.F64.AnyMode.NoFma.Inst.pow_p0, Pow.F64.AnyMode.NoFma.Inst.pow_p12,
    Pow.F64.AnyMode.NoFma.Inst.pow_p25, Pow.F64.AnyMode.NoFma.Inst.powr_p0,
    Pow.F64.AnyMode.NoFma.Inst.powr_p12, Pow.F64.AnyMode.NoFma.Inst.powr_p25,
    Pow.F64.AnyMode.NoFma.Inst.pown_p0, Pow.F64.AnyMode.NoFma.Inst.pown_p12,
    Pow.F64.AnyMode.NoFma.Inst.pown_p25, Rootn.F64.AnyMode.NoFma.Inst.rootn_p0,
    Rootn.F64.AnyMode.NoFma.Inst.rootn_p12, Rootn.F64.AnyMode.NoFma.Inst.rootn_p25,
    Compoundn.F64.AnyMode.NoFma.Inst.compoundn_p0, Compoundn.F64.AnyMode.NoFma.Inst.compoundn_p12,
    Compoundn.F64.AnyMode.NoFma.Inst.compoundn_p25,
    Atan2.F64.AnyMode.NoFma.Inst.p0, Atan2.F64.AnyMode.NoFma.Inst.p4,
    Atan2.F64.AnyMode.NoFma.Inst.p6, Atanpi.F64.AnyMode.NoFma.Atan2Inst.p0,
    Atanpi.F64.AnyMode.NoFma.Atan2Inst.p4, Atanpi.F64.AnyMode.NoFma.Atan2Inst.p6,
    Lgamma.F64.AnyMode.NoFma.Inst.altP0]

/-- `Mathri.Registry.Entries.switchLanesNoFma`, by the timings of docs/timings.md. -/
def switchLanes : List (String × Nat) :=
  [("tanpi_p2", 8), ("tanpi_p19", 8), ("rootn_p12", 8), ("rootn_p25", 8),
    ("rootn_p0", 8), ("rootn_cr", 8), ("tgamma_p0", 8), ("tgamma_p3", 8),
    ("atan2pi_in", 8)]

/-- Which interval versions with FMA run these programs too (`Mathri.Registry.Entries.altInsFma`), by the
timings of docs/timings.md in the directed modes: where the latency grows by no more than a tenth, or by up
to a quarter for half the time in throughput. `tanpi_in` and `atanpi_in` run
programs with FMA (`Mathri.Pi.F64.AnyMode.TauIn`, `Mathri.Atanpi.F64.AnyMode.In`). -/
def insFma : List (String × Reach) :=
  let at_ (r : Reach) (l : List String) := l.map (·, r)
  at_ (.both [1, 2, 4, 8])
    ["asin_in", "acos_in", "atan_in", "log_in", "log2_in", "log10_in"] ++
  at_ ⟨[1, 2, 4, 8], [1, 2, 4]⟩
    ["log1p_in"] ++
  at_ ⟨[1, 2, 4, 8], [1, 2]⟩
    ["exp2m1_in", "exp10m1_in", "log2p1_in"] ++
  at_ ⟨[1, 2, 4, 8], [1, 2]⟩
    ["exp_in", "exp2_in", "exp10_in"] ++
  at_ ⟨[1, 2, 4, 8], [1]⟩
    ["atanpi_in", "tanpi_in", "cos_in", "sin_in", "erf_in", "erfc_in", "expm1_in"] ++
  at_ ⟨[1, 2, 4], [1]⟩
    ["log10p1_in"] ++
  at_ ⟨[1, 2, 4, 8], []⟩
    ["atan2_in", "hypot_in"] ++
  at_ ⟨[2, 4, 8], []⟩ -- on one lane a program with FMA: `Mathri.Registry.tryInsFma`
    ["sinh_in", "cosh_in", "tanh_in"] ++
  at_ ⟨[1, 4, 8, 16], []⟩
    ["atan2f_in", "atan2pif_in", "acosf_in"] ++
  at_ ⟨[1, 2, 4], []⟩
    ["acospi_in", "asinpi_in", "pow_in", "powr_in", "pown_in", "compoundn_in"] ++
  at_ ⟨[1, 4, 8], []⟩
    ["powf_in", "powrf_in"] ++
  at_ ⟨[1, 2], []⟩
    ["atan2pi_in", "tgamma_in"] ++
  at_ ⟨[1, 2, 4, 8], [4, 8]⟩
    ["lgamma_in"] ++
  -- with FMA, `Mathri.Pi.F64.AnyMode.RowIn`
  at_ (.both [1, 2, 4, 8])
    ["sinpi_in", "cospi_in"]

/-- The same for the first try of `_cr` (`Mathri.Registry.Entries.altDirsFma`). -/
def dirsFma : List (String × Reach) := [("tgamma", ⟨[1, 2], [1]⟩), ("lgamma", ⟨[1, 2, 4, 8], [4, 8]⟩)]

/-- The `_pN` with FMA that run these programs outside round-to-nearest in scalar code, or on few lanes, in
place of those of `altModes64`. -/
def modesOn : List (AltMode64 × Reach) :=
  [(Atan.F64.AnyMode.NoFma.Pn.asin_p0Fma, .both [1]), (Atan.F64.AnyMode.NoFma.Pn.acos_p0Fma, .both [1]),
    (Atan.F64.AnyMode.NoFma.Pn.acos_p19Fma, .both [1]),
    (Atanpi.F64.AnyMode.NoFma.Pn.asinpi_p0Fma, .both [1, 2, 4]),
    (Atanpi.F64.AnyMode.NoFma.Pn.acospi_p0Fma, .both [1])]

/-- The same where a program of `tryModes` would stand. -/
def tryModesOn : List (TryMode × Reach) :=
  [(Lgamma.F64.AnyMode.NoFma.Inst.altP0Fma, ⟨[1, 2, 4, 8], [4, 8]⟩)]

/-- The `_pN` that can also return NaN as the result (`Mathri.Registry.Entries.tryModesNNoFma`). -/
def tryModesN : List TryModeN :=
  [Tgamma.F64.AnyMode.NoFma.Inst.altP3, Tgamma.F64.AnyMode.NoFma.Inst.altP0]

/-- The same with FMA, on some lanes (`Mathri.Registry.Entries.tryModesNOn`). -/
def tryModesNOn : List (TryModeN × Reach) :=
  [(Tgamma.F64.AnyMode.NoFma.Inst.altP3Fma, ⟨[1, 2, 4, 8], [1, 2]⟩), (Tgamma.F64.AnyMode.NoFma.Inst.altP0Fma, ⟨[1, 2, 4, 8], [1, 2]⟩)]

end Mathri.Registry.AnyNoFma
