/-
The programs of the SPMD versions of `mathri_log1p_cr` and `mathri_log1p_p0`, `_p4`, `_p12`, `_p28` with FMA: the scalar
programs with a tiny `x` selected at the end (`Mathri.Log1p.F64.Spmd.Fn`). No axiom beyond those of `mathri_log1p_cr`.
-/
module

public import Mathri.Log1p.F64.Spmd.Fn
public import Mathri.Log1p.F64.CR.Gen
public import Mathri.Log1p.F64.P0.Gen
public import Mathri.Log1p.F64.P4.Gen
public import Mathri.Log1p.F64.P12.Gen
public import Mathri.Log1p.F64.P28.Gen

@[expose] public section

namespace Mathri.Log1p.F64.Spmd.Inst

open Mathri.Log1p Mathri.Log2

def cr : CertifiedLog1pCR where
  fn := ddCrSFn DDData.D 0x3e50000000000000#64 CR.Inst.log1p_cr.fn "log1p_slow" "mathri_log1p_cr"
  theorem_ := "Mathri.Log1p.F64.Spmd.Inst.cr"
  sound := crS_spec CR.Gen.cr.sound

def p0 : CertifiedLog1p where
  fn := ddP0SFn DDData.D 0x3e50000000000000#64 P0.Inst.log1p_p0.fn "log1p_p0_full" "mathri_log1p_p0"
  p := 0
  theorem_ := "Mathri.Log1p.F64.Spmd.Inst.p0"
  sound := p0S_spec DDData.inst.tiny (by decide +kernel) P0.Gen.p0.sound

def p4 : CertifiedLog1p where
  fn := ddMidSFn true DDData.Q4 0x3e50000000000000#64 P0.Inst.log1p_p0.fn "log1p_p0_full" "mathri_log1p_p4"
  p := 4
  theorem_ := "Mathri.Log1p.F64.Spmd.Inst.p4"
  sound := midS_spec (by decide) DDData.instQ4.tiny (by decide +kernel) P4.Gen.p4.sound

def p12 : CertifiedLog1p where
  fn := ddMidSFn false DDData.Q3 0x3e50000000000000#64 P0.Inst.log1p_p0.fn "log1p_p0_full" "mathri_log1p_p12"
  p := 12
  theorem_ := "Mathri.Log1p.F64.Spmd.Inst.p12"
  sound := midS_spec (by decide) DDData.instQ3.tiny (by decide +kernel) P12.Gen.p12.sound

def p28 : CertifiedLog1p where
  fn := l1p64SFn F64.P26.Data.PE F64.P26.Data.QE P0.Inst.log1p_p0.fn.body "mathri_log1p_p28"
  p := 28
  theorem_ := "Mathri.Log1p.F64.Spmd.Inst.p28"
  sound := l1p64S_spec (by decide) DDData.inst.tiny (by decide +kernel) P28.Gen.log1p_p28.sound

end Mathri.Log1p.F64.Spmd.Inst
