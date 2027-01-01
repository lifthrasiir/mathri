/-
`mathri_expf_in`, the strict enclosure of `e^x` in every rounding mode under the axiom of
`mathri_expf_cr`, `Mathri.TMD.expf_cell` (`Mathri.Exp.efInCPFn_spec`): the kernel of
`mathri_expf_cr` (`Mathri.Exp.F32.CR.Gen`) inside the interval shell, with every input the axiom
lists given the midpoint of its cell. The C runs it without the rounding-mode guard
(`Mathri.Registry.anyModesIn`).
-/
module

public import Mathri.Exp.F32.IN.CellSpec
public import Mathri.Exp.F32.CR.Gen
public import Mathri.Promise.AnyModeIn
public import Mathri.Exp.Promise

@[expose] public section

namespace Mathri.Exp.F32.IN.Gen

open Mathri.Exp Mathri.CellPoly

/-- The inputs listed by the axiom, with the binary64 midpoints of their cells. -/
def E : List (ℕ × ℕ) := [
  (0x33800000, 0x3ff0000018000000),
  (0x33ffffff, 0x3ff0000018000000),
  (0x343fffff, 0x3ff0000038000000),
  (0x347ffffe, 0x3ff0000038000000),
  (0x34dffffd, 0x3ff0000078000000),
  (0x34fffffc, 0x3ff0000078000000),
  (0x356ffff9, 0x3ff00000f8000000),
  (0x357ffff8, 0x3ff00000f8000000),
  (0x35bffff7, 0x3ff0000178000000),
  (0x35f7fff1, 0x3ff00001f8000000),
  (0x35fffff0, 0x3ff00001f8000000),
  (0x363fffee, 0x3ff00002f8000000),
  (0x367bffe1, 0x3ff00003f8000000),
  (0x367fffe0, 0x3ff00003f8000000),
  (0x369fffe7, 0x3ff00004f8000000),
  (0x36bfffdc, 0x3ff00005f8000000),
  (0x36dfffcf, 0x3ff00006f8000000),
  (0x36fdffc1, 0x3ff00007f8000000),
  (0x36ffffc0, 0x3ff00007f8000000),
  (0x371fffce, 0x3ff00009f8000000),
  (0x373fffb8, 0x3ff0000bf8000000),
  (0x375fff9e, 0x3ff0000df8000000),
  (0x377eff81, 0x3ff0000ff8000000),
  (0x377fff80, 0x3ff0000ff8000000),
  (0x378fffaf, 0x3ff00011f8000000),
  (0x383a3ef1, 0x3ff0002e98000000),
  (0x38e69cc1, 0x3ff0007348000000),
  (0x39c6be5b, 0x3ff0018d98000000),
  (0x39e5bb1d, 0x3ff001cb98000000),
  (0x3ab13d4f, 0x3ff0058ae8000000),
  (0x3b730a7d, 0x3ff00f37e8000000),
  (0x3d1a274e, 0x3ff09d1748000000),
  (0x3fe67199, 0x401834f4c8000000),
  (0x3ffe02ee, 0x401d19c0d8000000),
  (0x4001b249, 0x401e59a288000000),
  (0x4025c4e1, 0x402aa9cf18000000),
  (0x40315b33, 0x402ff48f98000000),
  (0x4195bc36, 0x41a007e588000000),
  (0x41b7ee9a, 0x4201ff6058000000),
  (0x41cbf87b, 0x423b8a17b8000000),
  (0x4288942b, 0x4616f498a8000000),
  (0x42a28a1b, 0x4742fe6138000000),
  (0xb3000000, 0x3feffffff8000000),
  (0xb4800001, 0x3fefffff88000000),
  (0xb5000002, 0x3fefffff08000000),
  (0xb5800004, 0x3feffffe08000000),
  (0xb5c00009, 0x3feffffd08000000),
  (0xb6000008, 0x3feffffc08000000),
  (0xb6400012, 0x3feffffa08000000),
  (0xb6800010, 0x3feffff808000000),
  (0xb6a00019, 0x3feffff608000000),
  (0xb6c00024, 0x3feffff408000000),
  (0xb6e00031, 0x3feffff208000000),
  (0xb7000020, 0x3feffff008000000),
  (0xb7200032, 0x3fefffec08000000),
  (0xb7400048, 0x3fefffe808000000),
  (0xb7600062, 0x3fefffe408000000),
  (0xb7800040, 0x3fefffe008000000),
  (0xb7900051, 0x3fefffdc08000000),
  (0xb9c5e18f, 0x3feffce898000000),
  (0xb9f24654, 0x3feffc3718000000),
  (0xba03cc7b, 0x3feffbe1e8000000),
  (0xbab1e4e4, 0x3feff4e3a8000000),
  (0xbae0e25c, 0x3feff1f4e8000000),
  (0xbb32cf64, 0x3fefe9add8000000),
  (0xbba3ec4a, 0x3fefd71f18000000),
  (0xbbb70ee8, 0x3fefd25cf8000000),
  (0xbbc3941f, 0x3fefcf4038000000),
  (0xbbf0edf1, 0x3fefc3fd18000000),
  (0xbc2a461a, 0x3fefab4dc8000000),
  (0xbca55088, 0x3fef5c5798000000),
  (0xbea82076, 0x3fe70b03e8000000),
  (0xbecbb365, 0x3fe57f1068000000),
  (0xbed67f95, 0x3fe50c3988000000),
  (0xc13d6631, 0x3ede51c668000000),
  (0xc16912cd, 0x3e9fa66358000000),
  (0xc236bd8c, 0x3bd108a598000000)]

/-- The perfect hash of the exceptions' words (`tools/gen/common/exhash.py`). -/
def H : Mathri.IR.ExHash := ⟨0xf870def9#32, 8⟩

set_option maxRecDepth 100000 in
theorem hashOK : cpHashOK H E = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem excOK : efCPExcOK E Mathri.TMD.expfCellNear = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem cover : Mathri.TMD.expfCellNear.all (fun p => (E.map Prod.fst).contains p.1) = true := by
  decide +kernel

/-- `mathri_expf_in`. -/
def fn : Mathri.IR.Fn1I := efInCPFn Mathri.Exp.F32.CR.Gen.E E H "mathri_expf_in"

/-- **`mathri_expf_in` keeps its promise in every rounding mode.** -/
theorem spec (m : Mathri.IR.Mode) : ExpSpec32In (fn.runM m) :=
  efInCPFn_spec Mathri.Exp.F32.CR.Gen.ok Mathri.TMD.expf_cell excOK cover hashOK _ m

/-- The enclosure. -/
def certified : CertifiedExpfIn where
  fn := fn
  theorem_ := "Mathri.Exp.F32.IN.Gen.certified"
  sound := fn.runM_nearest ▸ spec .nearest

/-- `mathri_expf_in` in every rounding mode. -/
def any : AnyModeIn where
  F := expfIn
  onRun f := ExpSpec32In f
  promise_iff f := by
    show ExpSpec32In f.run ↔ ExpSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fn
  implThm := "Mathri.Exp.F32.IN.Gen.certified"
  anyMode := spec
  theorem_ := "Mathri.Exp.F32.IN.Gen.spec"

end Mathri.Exp.F32.IN.Gen
