/-
`atanpi_in`, `asinpi_in` and `acospi_in` of every rounding mode without FMA, on the double-doubles
`anpHL`, `ansHL` and `ancHL`: the shell of `Mathri.F64.endsDD` with the truncating accurate paths of
`atanpi_in`, `asinpi_in` and `acospi_in`, which are in integer arithmetic. For
`2^-1018 ≤ |x| < 2^-32` the odd functions try a single high product before calling the accurate
path. The remaining ends are constants or come from the integer programs.
-/
module

public import Mathri.Atanpi.F64.AnyMode.NoFma.Spec
public import Mathri.Atanpi.F64.AnyMode.NoFma.AsinTiny
public import Mathri.Atanpi.F64.AnyMode.NoFma.WordTiny
public import Mathri.Atanpi.F64.IN.Gen
public import Mathri.Atanpi.F64.IN.AsinGen
public import Mathri.Atanpi.F64.IN.AcosGen
public import Mathri.Atan.F64.AnyMode.NoFma.ArcIn
public import Mathri.F64.InShellM
import Mathri.Atan.F64.CR.Inst
import Mathri.Atanpi.F64.AccSpec
import Mathri.Atanpi.F64.AccSpecSin
import Mathri.Atanpi.F64.CR.Spec
import Mathri.Atanpi.F64.CR.AsinSpec
import Mathri.Atanpi.F64.CR.AcosSpec
import Mathri.Atan.F64.CR.AccSpecWord
import Mathri.Atanpi.F64.IN.Spec
import Mathri.Atanpi.F64.IN.AsinSpec
import Mathri.Atanpi.F64.IN.AcosSpec
import Mathri.Atanpi.F64.IN.Ends
import Mathri.Atanpi.F64.IN.TMD
import Mathri.Atanpi.F64.TinySpec
import Mathri.Atanpi.F64.TnSpec
import Mathri.Atan.F64.SpecWord
import Mathri.Atan.F64.SpecReal
import Mathri.Log2.F64.IN.AccOut
import Mathri.F64.EndsX
import Mathri.F64.Bits
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Atanpi.F64.AnyMode

open _root_.Real Mathri.IR Mathri.Atan Mathri.Atanpi Mathri.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The programs -/

/-- Both ends NaN. -/
def anpNaNIR : Exp [.u64, .u64, .f64] (.tup [.f64, .f64]) :=
  .let_ "nan" (.note (.rem "NaN, and |x| > 1 for asinpi and acospi: both ends are NaN.")
      (.ofBits64 (.word 0x7ff8000000000000#64)))
    (.tcons (v# 0) (.tcons (v# 0) .tnil))

/-- The inputs next to `0` of the odd functions: `0x3e40..` or `0x3e50..` and below. -/
def anpTinyIR (more : Exp [.u64, .u64, .f64] (.tup [.f64, .f64])) :
    Exp [.u64, .u64, .f64] (.tup [.f64, .f64]) :=
  .ite (.note (.rem "|x| < 4*2^-1074: ends c (+-0 or +-2^-1074, sign of x) and -c.")
      (.ult (v# 0) (.word 4#64)))
    (.let_ "c" (.ofBits64 (.iadd (.isub (v# 1) (v# 0)) (.shr (.iadd (v# 0) (.word 3#64)) 2)))
      (arcEndsIR (.tcons (v# 0) (.tcons (.bits64 (.neg64 (v# 0))) .tnil))))
    more

private theorem anp_tiny_eval {more : Exp [.u64, .u64, .f64] (.tup [.f64, .f64])}
    {accF : BitVec 64 → Binary64} (x : Binary64)
    (hr : more.evalP (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) =
      let y := truncEnds (accF (bits64 x))
      (y.1, y.2, ())) :
    (anpTinyIR more).evalP (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) =
      if (absW x).toNat < 4 then
        ((endsSF (ExecFloat.Binary.ofNatBits (apTinyW (bits64 x) (absW x)).toNat)
          (bits64 (-(ExecFloat.Binary.ofNatBits (apTinyW (bits64 x) (absW x)).toNat : Binary64)))).1,
        (endsSF (ExecFloat.Binary.ofNatBits (apTinyW (bits64 x) (absW x)).toNat)
          (bits64 (-(ExecFloat.Binary.ofNatBits (apTinyW (bits64 x) (absW x)).toNat : Binary64)))).2,
          ())
      else ((endsSF (Mathri.Log2.withBits (accF (bits64 x))).1
          (Mathri.Log2.withBits (accF (bits64 x))).2).1,
        (endsSF (Mathri.Log2.withBits (accF (bits64 x))).1
          (Mathri.Log2.withBits (accF (bits64 x))).2).2, ()) := by
  unfold anpTinyIR env3
  have c : (Exp.evalP (Γ := [.u64, .u64, .f64]) (fun w => ExecFloat.Binary.ofNatBits w)
      (.note (.rem "|x| < 4*2^-1074: ends c (+-0 or +-2^-1074, sign of x) and -c.")
        (.ult (v# 0) (.word 4#64)))
      (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64)
        (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)))) =
      decide ((absW x).toNat < 4) := rfl
  by_cases h4 : (absW x).toNat < 4
  · rw [ite_eq_left h4]
    refine (a64ite_T _ (c.trans (decide_eq_true h4))).trans ?_
    rw [a64let_eval]
    exact arcEndsIR_eval _ _ rfl
  · rw [ite_eq_right h4]
    refine (a64ite_F _ (c.trans (decide_eq_false h4))).trans ?_
    exact hr

/-- `atanpi_in` outside `2^-27 ≤ |x| < 2^54`, `|x| ≠ 1`. -/
def anpRestIR : Exp [.u64, .u64, .f64] (.tup [.f64, .f64]) :=
  .ite (.ult (v# 0) (.word 0x3e40000000000000#64))
    (anpTinyIR (WordTiny.fastIR false (apCall "atanpi_accurate_in" IN.Gen.body)))
    (.ite (.ult (v# 0) (.word 0x7ff0000000000001#64))
      (.ite (.note (.rem "|x| = 1 gives exactly +-1/4.") (.eq (v# 0) (.word 0x3ff0000000000000#64)))
        (.let_ "q" (a64SgnIR (.f64 wQuarter64) (v# 1)) (arcPairIR (v# 0) (v# 0)))
        (.ite (.note (.rem "|x| >= 2^54: atanpi x is next to +-1/2; infinities give exactly +-1/2.")
            (.ult (v# 0) (.word 0x7ff0000000000000#64)))
          (.ite (.ult (v# 1) (.word 0x8000000000000000#64))
            (arcPairIR (.f64 wHalfD64) (.f64 wHalf64))
            (arcPairIR (.f64 0xbfe0000000000000) (.f64 0xbfdfffffffffffff)))
          (.let_ "h" (a64SgnIR (.f64 wHalf64) (v# 1)) (arcPairIR (v# 0) (v# 0)))))
      anpNaNIR)

/-- `asinpi_in` outside `2^-26 ≤ |x| < 1`. -/
def ansRestIR : Exp [.u64, .u64, .f64] (.tup [.f64, .f64]) :=
  .ite (.ult (v# 0) (.word 0x3e50000000000000#64))
    (anpTinyIR (truncEndsIR (.let_ "ux" (v# 1) (apCall "asinpi_accurate_in" IN.AsinGen.body _))))
    (.ite (.ult (v# 0) (.word 0x3ff0000000000001#64))
      (.let_ "h" (.note (.rem "|x| = 1: asinpi x = +-1/2.") (a64SgnIR (.f64 wHalf64) (v# 1)))
        (arcPairIR (v# 0) (v# 0)))
      anpNaNIR)

/-- `acospi_in` outside `2^-55 ≤ |x| < 1`. -/
def ancRestIR : Exp [.u64, .u64, .f64] (.tup [.f64, .f64]) :=
  .ite (.ult (v# 0) (.word 0x3ff0000000000000#64))
    (.note (.rem "|x| < 2^-55: acospi x is next to 1/2; x = 0 gives [1/2, 1/2].")
      (.ite (.eq (v# 0) (.word 0#64))
        (arcPairIR (.f64 wHalf64) (.f64 wHalf64))
        (.ite (.ult (v# 1) (.word 0x8000000000000000#64))
          (arcPairIR (.f64 wHalfD64) (.f64 wHalf64))
          (arcPairIR (.f64 wHalf64) (.f64 wHalfU64)))))
    (.ite (.ult (v# 0) (.word 0x3ff0000000000001#64))
      (.ite (.note (.rem "x = 1 gives 0, x = -1 gives 1.") (.ult (v# 1) (.word 0x8000000000000000#64)))
        (arcPairIR (.f64 wZero64) (.f64 wZero64))
        (arcPairIR (.f64 wOne64) (.f64 wOne64)))
      anpNaNIR)

/-- `2^-27 ≤ |x| < 2^54` without `|x| = 1`, on the words. -/
def anpMidIR : Exp [.u64, .u64, .f64] .bool :=
  .ult (.isub (v# 0) (.word 0x3e40000000000000#64))
    (.ite (.eq (v# 0) (.word 0x3ff0000000000000#64)) (.word 0#64) (.word 0x0510000000000000#64))

/-- The fast double-double of `atanpi`. -/
def anpHLIR : Exp [.f64] (.tup [.f64, .f64]) :=
  .unpack (ts := [.f64, .f64]) (names := ["h", "l"]) anfHLIR ivMulNIR

/-- The fast double-double of `asinpi`. -/
def ansHLIR : Exp [.f64] (.tup [.f64, .f64]) :=
  .unpack (ts := [.f64, .f64]) (names := ["h", "l"]) anfAsinHLIR ivMulNIR

/-- The fast double-double of `acospi`. -/
def ancHLIR : Exp [.f64] (.tup [.f64, .f64]) :=
  .unpack (ts := [.f64, .f64]) (names := ["h", "l"]) anfAcosHLIR ivMulNIR

/-- `atanpi_in` in every mode on a double-double `hl` of `atanpi x`, which `Mathri.F64.endsDD` tests. -/
def anpInFnOf (hl : Exp [.u64, .u64, .f64] (.tup [.f64, .f64])) (name : String) : Fn1DI :=
  ⟨name, inShellIR "atanpi_in: the two neighboring doubles around atan(x)/pi, the lower one first. The \
      float operations may round in any mode." anpMidIR hl wIvE
    (truncEndsIR (.let_ "ux" (v# 7) (apCall "atanpi_accurate_in" IN.Gen.body _))) anpRestIR⟩

/-- `atanpi_in` without FMA. -/
def anpInFn (name : String) : Fn1DI :=
  anpInFnOf (.call (ps := [.f64]) (params := ["x"]) "atanpi_hl_any_nf" .hot anpHLIR
    (.tcons (v# 2) .tnil)) name

/-- `asinpi_in` without FMA. -/
def ansInFn (name : String) : Fn1DI :=
  ⟨name, tnShellIR "asinpi_in: the two neighboring doubles around asin(x)/pi, the lower one first. The \
      float operations may round in any mode."
      (WordTiny.fastIR true (apCall "asinpi_accurate_in" IN.AsinGen.body)) anfAsinMidIR
    (.call (ps := [.f64]) (params := ["x"]) "asinpi_hl_any_nf" .hot ansHLIR (.tcons (v# 2) .tnil)) wIvE
    (truncEndsIR (.let_ "ux" (v# 7) (apCall "asinpi_accurate_in" IN.AsinGen.body _))) ansRestIR⟩

/-- `acospi_in` without FMA. -/
def ancInFn (name : String) : Fn1DI :=
  ⟨name, inShellIR "acospi_in: the two neighboring doubles around acos(x)/pi, the lower one first. The       float operations may round in any mode." anfAcosMidIR
    (.call (ps := [.f64]) (params := ["x"]) "acospi_hl_any_nf" .hot ancHLIR (.tcons (v# 2) .tnil)) wIvE
    (truncEndsIR (.let_ "ux" (v# 7) (apCall "acospi_accurate_in" IN.AcosGen.body _))) ancRestIR⟩

private theorem anpHLIR_evalM (m : Mode) (pool : Nat → Binary32) (x : Binary64) :
    anpHLIR.evalM m pool (.cons x .nil) =
      ((ivMulN m (anfHL m x).1 (anfHL m x).2).1, (ivMulN m (anfHL m x).1 (anfHL m x).2).2, ()) := by
  simp only [anpHLIR, Exp.evalM, anfHLIR_evalM, ivMulNIR_evalM, Env.pushT, List.reverseAux]

private theorem ansHLIR_evalM (m : Mode) (pool : Nat → Binary32) (x : Binary64) :
    ansHLIR.evalM m pool (.cons x .nil) =
      ((ivMulN m (anfAsinHL m x).1 (anfAsinHL m x).2).1,
        (ivMulN m (anfAsinHL m x).1 (anfAsinHL m x).2).2, ()) := by
  simp only [ansHLIR, Exp.evalM, anfAsinHLIR_evalM, ivMulNIR_evalM, Env.pushT, List.reverseAux]

private theorem ancHLIR_evalM (m : Mode) (pool : Nat → Binary32) (x : Binary64) :
    ancHLIR.evalM m pool (.cons x .nil) = ((ancHL m x).1, (ancHL m x).2, ()) := by
  simp only [ancHLIR, Exp.evalM, anfAcosHLIR_evalM, ivMulNIR_evalM, Env.pushT, List.reverseAux, ancHL]

/-! ## The accurate paths -/

private theorem anpTiny_noRnd (z : Bool) (Γ : List Ty) : (tinyIR z Γ).noRnd = true := by
  unfold tinyIR
  exact Lin.compile_noRnd _ (fun _ _ h => by simpa only [Exp.noRnd] using h) _ _ _

private theorem anpAcc_noRnd (D : ArcAccData) (Γ : List Ty) (z : Bool) :
    (atanpiAccIR D Γ z).noRnd = true := by
  unfold atanpiAccIR
  exact Lin.compile_noRnd _ (fun _ _ h => by simpa only [Exp.noRnd] using h) _ _ _

private theorem ansAcc_noRnd (D : ArcAccData) (Γ : List Ty) (z : Bool) :
    (asinpiAccIR D Γ z).noRnd = true := by
  unfold asinpiAccIR
  exact Lin.compile_noRnd _ (fun _ _ h => by simpa only [Exp.noRnd] using h) _ _ _

private theorem ancAcc_noRnd (D : ArcAccData) (Γ : List Ty) (z : Bool) :
    (acospiAccIR D Γ z).noRnd = true := by
  unfold acospiAccIR
  exact Lin.compile_noRnd _ (fun _ _ h => by simpa only [Exp.noRnd] using h) _ _ _

private theorem anpBody_noRnd : IN.Gen.body.noRnd = true := by
  unfold IN.Gen.body atanpiColdIR
  simp only [Exp.noRnd, anpTiny_noRnd, anpAcc_noRnd, Bool.and_self]

private theorem ansBody_noRnd : IN.AsinGen.body.noRnd = true := by
  unfold IN.AsinGen.body asinpiColdIR
  simp only [Exp.noRnd, anpTiny_noRnd, ansAcc_noRnd, Bool.and_self]

private theorem ancBody_noRnd : IN.AcosGen.body.noRnd = true := by
  unfold IN.AcosGen.body acospiColdIR
  exact ancAcc_noRnd _ _ _

private theorem anpCall_noRnd (name : String) (b : Exp [.u64] .f64) (h : b.noRnd = true)
    (Γ : List Ty) : (apCall name b Γ).noRnd = true := by
  simp only [apCall, Exp.noRnd, Bool.and_true]; exact h

private theorem atanpi_acc : AtanpiInAccSpec (atanpiColdF Mathri.Atan.F64.CR.AccData.D · true) := by
  intro x hx h4 hw h1
  beta_reduce
  have hb := sp64_bits x
  have h0 : val x ≠ 0 := fun e => by
    have := abs_ge4 hx h4
    rw [e, abs_zero] at this
    exact absurd this (not_le.2 (by positivity))
  by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTiny60
  · rw [atanpiColdF_tiny _ (by rw [hb]; exact ht) true, hb]
    have hE : arcE (ExecFloat.Binary.toNatBits x) ≤ 1000 := by unfold arcE wTiny60 at *; omega
    have hlt : |val x| < 2 ^ 60 := by
      have h1 := sp64_abs_le_of hx (c := wTiny60) (by unfold wTiny60; norm_num) ht
      have h2 : max (wordAbs wTiny60) (1 / 2 ^ 55) ≤ 1 :=
        max_le (by unfold wordAbs wTiny60; norm_num) (by norm_num)
      linarith only [h1, h2]
    obtain ⟨f, e⟩ := tiny_in (G := atanpiR) hx ht h4 atanpi_tiny atanpiR_neg (k := 118)
      (by norm_num) (Mathri.TMD.atanpi_in_tmd x hx h0 h1 hlt)
    refine ⟨f, ?_⟩
    rw [toNatBits_ofNatBits64 _ (tpOut_lt true _ hE)]
    exact e
  · have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wTiny60 at ht; omega
    obtain ⟨-, -, -, hxa⟩ := sp64_abs hx hn
    have hlo : 1 / 2 ^ 60 ≤ |val x| := by
      rw [hxa, show (1 : ℝ) / 2 ^ 60 = wordAbs wTiny60 by unfold wordAbs wTiny60; norm_num]
      exact sp64_le (by unfold wTiny60; norm_num) (by omega)
    have hhi : |val x| < 2 ^ 54 := by rw [hxa, ← sp64_wa_huge]; exact sp64_lt hn hw
    obtain ⟨hP, f, e⟩ := atanpiAccIn_spec Mathri.Atan.F64.CR.AccData.inst hx hlo hhi h1
    rw [atanpiColdF_acc Mathri.Atan.F64.CR.Inst.lin (by rw [hb]; exact ht) (by rw [hb]; exact hP)
      true, hb]
    have hlt : atanpiAccIn Mathri.Atan.F64.CR.AccData.D (ExecFloat.Binary.toNatBits x) < 2 ^ 64 := by
      have := (Mathri.Log2.c64BitsZ_spec (k := 0) hP.2 (atanpiN_lt hP.1)
        (arcS (ExecFloat.Binary.toNatBits x)) (by norm_num)).1
      simpa [atanpiAccIn] using this
    rw [show atanpiAccG true Mathri.Atan.F64.CR.AccData.D (ExecFloat.Binary.toNatBits x) =
      atanpiAccIn Mathri.Atan.F64.CR.AccData.D (ExecFloat.Binary.toNatBits x) from rfl,
      toNatBits_ofNatBits64 _ hlt]
    exact ⟨f, e⟩

private theorem asinpi_acc : AsinpiInAccSpec (asinpiColdF Mathri.Atan.F64.CR.AccData.D · true) := by
  intro x hx h4 h1
  beta_reduce
  have hb := sp64_bits x
  have h0 : val x ≠ 0 := fun e => by
    have := abs_ge4 hx h4
    rw [e, abs_zero] at this
    exact absurd this (not_le.2 (by positivity))
  have hn1 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∨
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 52 := by omega
  have hlt1 : |val x| < 1 := by
    rcases hn1 with hn | hn
    · obtain ⟨-, -, -, hxa⟩ := sp64_abs hx hn
      rw [hxa, ← sp64_wa_one]; exact sp64_lt hn h1
    · have h := sp64_abs_le_of hx (c := 0x3e50000000000000) (by norm_num) (by omega)
      rw [sp64_wa_as, max_eq_left (by norm_num)] at h
      exact lt_of_le_of_lt h (by norm_num)
  by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTiny60
  · rw [asinpiColdF_tiny _ (by rw [hb]; exact ht) true, hb]
    have hE : arcE (ExecFloat.Binary.toNatBits x) ≤ 1000 := by unfold arcE wTiny60 at *; omega
    obtain ⟨f, e⟩ := tiny_in (G := fun t => Real.arcsin t / Real.pi) hx ht h4 asinpi_tiny asinpiR_odd
      (k := 117) (by norm_num) (Mathri.TMD.asinpi_in_tmd x hx h0 hlt1)
    refine ⟨f, ?_⟩
    rw [toNatBits_ofNatBits64 _ (tpOut_lt true _ hE)]
    exact e
  · have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wTiny60 at ht; omega
    obtain ⟨-, -, -, hxa⟩ := sp64_abs hx hn
    have hlo : 1 / 2 ^ 60 ≤ |val x| := by
      rw [hxa, show (1 : ℝ) / 2 ^ 60 = wordAbs wTiny60 by unfold wordAbs wTiny60; norm_num]
      exact sp64_le (by unfold wTiny60; norm_num) (by omega)
    obtain ⟨hP, f, e⟩ := asinpiAccIn_spec Mathri.Atan.F64.CR.AccData.inst hx hlo hlt1
    rw [asinpiColdF_acc Mathri.Atan.F64.CR.Inst.lin (by rw [hb]; exact ht) (by rw [hb]; exact hP)
      true, hb]
    have hlt : asinpiAccG true Mathri.Atan.F64.CR.AccData.D (ExecFloat.Binary.toNatBits x) < 2 ^ 64 :=
      accG_lt hP.2.2 (mulIP_lt hP.2.1) _ true
    rw [toNatBits_ofNatBits64 _ hlt]
    exact ⟨f, e⟩

private theorem acospi_acc : AcospiInAccSpec (acospiColdF Mathri.Atan.F64.CR.AccData.D · true) := by
  intro x hx hlo hhi
  beta_reduce
  obtain ⟨hP, f, e⟩ := acospiAccIn_spec Mathri.Atan.F64.CR.AccData.inst hx hlo hhi
  rw [acospiColdF_acc Mathri.Atan.F64.CR.Inst.lin (by rw [sp64_bits]; exact hP) true, sp64_bits]
  have hlt : acospiAccG true Mathri.Atan.F64.CR.AccData.D (ExecFloat.Binary.toNatBits x) < 2 ^ 64 :=
    accG_lt hP.2.2 (mulIP_lt hP.2.1) _ true
  rw [toNatBits_ofNatBits64 _ hlt]
  exact ⟨f, e⟩


private theorem atanpi_pick : AtanpiInAccSpec
    (fun w => WordTiny.pick w (atanpiColdF Mathri.Atan.F64.CR.AccData.D w true)) := by
  intro x hx h4 h1 hne
  beta_reduce
  rcases WordTiny.pick_ok tnReal_atanpi atanpiR_neg x
      (atanpiColdF Mathri.Atan.F64.CR.AccData.D (bits64 x) true) with e | tr
  · rw [e]; exact atanpi_acc x hx h4 h1 hne
  exact ⟨tr.1, (enclX_trunc tr).1⟩

/-! ## `atanpi` -/

private theorem anp_mid_eval (x : Binary64) :
    anpMidIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) = true ↔
      996 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1077 * 2 ^ 52 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 1023 * 2 ^ 52 := by
  have one : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64 =
      0x3ff0000000000000#64) ↔ ExecFloat.Binary.toNatBits x % 2 ^ 63 = 1023 * 2 ^ 52 := by
    rw [← BitVec.toNat_inj, F64.word64_abs_toNat]; rfl
  simp only [anpMidIR, env3, Exp.evalP, Env.get, decide_eq_true_eq]
  rw [BitVec.toNat_sub, F64.word64_abs_toNat]
  by_cases h : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 1023 * 2 ^ 52
  · rw [ite_eq_left (one.2 h)]
    simp only [BitVec.toNat_ofNat]
    omega
  · rw [ite_eq_right (mt one.1 h)]
    simp only [BitVec.toNat_ofNat]
    omega

private theorem anp_rest_eval (x : Binary64)
    (h : ¬ (996 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1077 * 2 ^ 52 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 1023 * 2 ^ 52)) :
    ((anpRestIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (env3 x)).1,
      (anpRestIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (env3 x)).2.1) =
      atanpi64InF false Mathri.Atan.F64.XData.W
        (fun w => WordTiny.pick w (atanpiColdF Mathri.Atan.F64.CR.AccData.D w true)) x := by
  have hw : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (toNatBits_lt64 x)
  have av : (absW x).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by rw [sp64_absW]
  have one : absW x = 0x3ff0000000000000#64 ↔
      ExecFloat.Binary.toNatBits x % 2 ^ 63 = 1023 * 2 ^ 52 := by
    rw [← BitVec.toNat_inj, av]; rfl
  have one' : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64 =
      0x3ff0000000000000#64) ↔ ExecFloat.Binary.toNatBits x % 2 ^ 63 = 1023 * 2 ^ 52 := by
    rw [← BitVec.toNat_inj, F64.word64_abs_toNat]; rfl
  unfold atanpi64InF
  simp only [av, one, sp64_bits]
  have t := anp_tiny_eval
    (accF := fun w => WordTiny.pick w (atanpiColdF Mathri.Atan.F64.CR.AccData.D w true)) x
    (WordTiny.fastIR_eval (apCall_ir' "atanpi_accurate_in" IN.Gen.body) x false (by simp))
  simp only [av] at t
  simp only [anpRestIR, anpNaNIR, arcPairIR, a64SgnIR, env3, Exp.evalP, Env.get, decide_eq_true_eq,
    F64.word64_abs_toNat, hw, one', BitVec.toNat_ofNat] at t ⊢
  split_ifs <;> (try rw [t]) <;> (try split_ifs) <;> first | rfl | (simp only [av] at *; omega)

/-! ## `asinpi`, `acospi` -/

private theorem anfAsin_mid_eval (x : Binary64) :
    anfAsinMidIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) = true ↔
      997 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1023 * 2 ^ 52 := by
  simp only [anfAsinMidIR, env3, Exp.evalP, Env.get, decide_eq_true_eq]
  rw [BitVec.toNat_sub, F64.word64_abs_toNat]
  simp only [BitVec.toNat_ofNat]
  omega

private theorem anfAcos_mid_eval (x : Binary64) :
    anfAcosMidIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) = true ↔
      968 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1023 * 2 ^ 52 := by
  simp only [anfAcosMidIR, env3, Exp.evalP, Env.get, decide_eq_true_eq]
  rw [BitVec.toNat_sub, F64.word64_abs_toNat]
  simp only [BitVec.toNat_ofNat]
  omega


private theorem ans_rest_eval (x : Binary64)
    (h : ¬ (997 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1023 * 2 ^ 52)) :
    ((ansRestIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (env3 x)).1,
      (ansRestIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (env3 x)).2.1) =
      asinpi64InF false (asinpiColdF Mathri.Atan.F64.CR.AccData.D · true) x := by
  have hw : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (toNatBits_lt64 x)
  have av : (absW x).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by rw [sp64_absW]
  unfold asinpi64InF
  simp only [av, wOne64]
  have t := anp_tiny_eval
    (more := truncEndsIR (.let_ "ux" (v# 1) (apCall "asinpi_accurate_in" IN.AsinGen.body _)))
    (accF := (asinpiColdF Mathri.Atan.F64.CR.AccData.D · true)) x (truncEndsIR_eval _ _ rfl)
  simp only [av] at t
  simp only [ansRestIR, anpNaNIR, arcPairIR, a64SgnIR, env3, Exp.evalP, Env.get, decide_eq_true_eq,
    F64.word64_abs_toNat, BitVec.toNat_ofNat] at t ⊢
  split_ifs <;> (try rw [t]) <;> (try split_ifs) <;> first | rfl | (simp only [av] at *; omega)

private theorem anc_rest_eval (acc : BitVec 64 → Binary64) (x : Binary64)
    (h : ¬ (968 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1023 * 2 ^ 52)) :
    ((ancRestIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (env3 x)).1,
      (ancRestIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (env3 x)).2.1) =
      acospi64InF false acc x := by
  have hw : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (toNatBits_lt64 x)
  have av : (absW x).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by rw [sp64_absW]
  have z : absW x = 0#64 ↔ ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0 := by
    rw [← BitVec.toNat_inj, av]; rfl
  have z' : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64 = 0#64) ↔
      ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0 := by
    rw [← BitVec.toNat_inj, F64.word64_abs_toNat]; rfl
  unfold acospi64InF
  simp only [av, z, sp64_bits, wOne64]
  simp only [ancRestIR, anpNaNIR, env3, Exp.evalP, Env.get, decide_eq_true_eq,
    F64.word64_abs_toNat, hw, z', BitVec.toNat_ofNat]
  split_ifs <;> first | rfl | omega

private theorem anpRest_noRnd : anpRestIR.noRnd = true := by
  simp only [anpRestIR, anpTinyIR, WordTiny.fastIR, Bool.false_eq_true, ite_false, truncEndsIR, anpNaNIR, arcEndsIR, a64SgnIR, arcPairIR,
    endsSIR, Exp.noRnd, anpCall_noRnd _ _ anpBody_noRnd, Bool.and_self]

private theorem ansRest_noRnd : ansRestIR.noRnd = true := by
  simp only [ansRestIR, anpTinyIR, truncEndsIR, anpNaNIR, arcEndsIR, a64SgnIR, arcPairIR,
    endsSIR, Exp.noRnd, anpCall_noRnd _ _ ansBody_noRnd, Bool.and_self]

/-- **`anpInFnOf` in the mode `m`** (axiom `Mathri.TMD.atanpi_in_tmd`), for a double-double near `atanpi x` on
`2^-27 ≤ |x| < 2^54`. -/
theorem anpInFnOf_spec {hl : Exp [.u64, .u64, .f64] (.tup [.f64, .f64])} (m : Mode)
    {H : Binary64 → Binary64 × Binary64} {e B : ℝ}
    (hH : ∀ x, hl.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (env3 x) = ((H x).1, (H x).2, ()))
    (near : ∀ x, Fin64 x → 1 / 2 ^ 27 ≤ |val x| → ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1077 * 2 ^ 52 →
      NearDD (ExecFloat.Binary.ofNatBits wIvE) (H x).1 (H x).2 (atanpiR (val x)) e B)
    (name : String) : AtanpiSpec64In ((anpInFnOf hl name).runM m) := by
  have run : ∀ x, (anpInFnOf hl name).runM m x = _ := fun x =>
    inShellIR_cases m rfl (by
        simp only [truncEndsIR, Exp.noRnd, anpCall_noRnd _ _ anpBody_noRnd, Bool.true_and]; rfl)
      anpRest_noRnd name x
      (h := (H x).1) (l := (H x).2) (hH x)
      (S := truncEnds (atanpiColdF Mathri.Atan.F64.CR.AccData.D (bits64 x) true))
      fun d ub lb w => truncEndsIR_eval _ _ rfl
  have old : AtanpiSpec64In (atanpi64InF false Mathri.Atan.F64.XData.W
      (fun w => WordTiny.pick w (atanpiColdF Mathri.Atan.F64.CR.AccData.D w true))) :=
    atanpi64InF_spec Mathri.Atan.F64.XData.inst atanpi_pick
  have out : ∀ x, ¬ (996 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1077 * 2 ^ 52 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 1023 * 2 ^ 52) →
      (anpInFnOf hl name).runM m x = atanpi64InF false Mathri.Atan.F64.XData.W
        (fun w => WordTiny.pick w (atanpiColdF Mathri.Atan.F64.CR.AccData.D w true)) x := by
    intro x h
    rw [run, ite_eq_right (mt (anp_mid_eval x).1 h)]
    exact anp_rest_eval x h
  have mid : ∀ x, Fin64 x → 996 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 →
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1077 * 2 ^ 52 →
      ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 1023 * 2 ^ 52 →
      EnclX ((anpInFnOf hl name).runM m x).1 ((anpInFnOf hl name).runM m x).2 (atanpiR (val x)) := by
    intro x hx h1 h2 h3
    have big := (le_abs_of_word hx (T := 996) (by norm_num) (by omega)).1
    rw [show (2 : ℝ) ^ ((996 : ℕ) - 1023 : ℤ) = 1 / 2 ^ 27 by norm_num] at big
    have ne1 : |val x| ≠ 1 := by
      intro e
      rcases lt_or_gt_of_ne h3 with c | c
      · have := abs_lt_of_word hx (T := 1023) (by norm_num) (by omega)
        rw [show (2 : ℝ) ^ ((1023 : ℕ) - 1023 : ℤ) = 1 by norm_num, e] at this
        exact lt_irrefl _ this
      · have w := (word_cmp hx (c := 1023 * 2 ^ 52) (by norm_num)).2.2 c
        have ew : wordAbs (1023 * 2 ^ 52) = 1 := by unfold wordAbs; norm_num
        rw [ew, e] at w
        exact lt_irrefl _ w
    have h4 : 4 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := le_trans (by norm_num) h1
    rw [run, ite_eq_left ((anp_mid_eval x).2 ⟨h1, h2, h3⟩)]
    obtain ⟨-, hE⟩ := atanpi_acc x hx h4 (lt_of_lt_of_le h2 (by norm_num)) ne1
    exact endsDD_enclX m (near x hx big h2)
      (atanpi_strict hx hE ne1 (abs_ge4 hx h4))
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · by_cases h : 996 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1077 * 2 ^ 52 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 1023 * 2 ^ 52
    · exact mid x hx h.1 h.2.1 h.2.2
    · rw [out x h]; exact old.1 x hx
  · rw [out _ (by decide +kernel)]; exact old.2.1
  · rw [out _ (by decide +kernel)]; exact old.2.2.1
  · rw [out x (by have := sp64_nan_word hx; omega)]; exact old.2.2.2.1 x hx
  · rw [out x (by have := sp64_zero hx h0; omega)]; exact old.2.2.2.2 x hx h0

/-- **`atanpi_in` without FMA in the mode `m`** (axiom `Mathri.TMD.atanpi_in_tmd`). -/
theorem anpIn_spec (name : String) (m : Mode) : AtanpiSpec64In ((anpInFn name).runM m) := by
  refine anpInFnOf_spec m (H := fun x => ivMulN m (anfHL m x).1 (anfHL m x).2)
    (e := 5 / 2 ^ 64) (B := 122 / 2 ^ 69)
    (fun x => anpHLIR_evalM m _ x) (fun x hx big h2 => ?_) name
  have c : ¬ (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3e40000000000000#64).toNat :=
    mt (am_lo_cond hx).1 (not_lt.2 big)
  have a : anpArc m x = anfHL m x := by unfold anpArc; exact ite_eq_right c
  have e : (ivMulN m (anfHL m x).1 (anfHL m x).2) = anpHL m x := by
    unfold anpHL
    rw [a]
  have lo : wAnTiny ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    rw [show (bits64 x &&& 0x7fffffffffffffff#64).toNat = _ from sp64_absW x] at c
    exact le_trans (by decide) (not_lt.1 c)
  beta_reduce
  rw [e]
  obtain ⟨p1, p2, er, el, v0, v1⟩ := anp_mid m hx lo (h2.trans (by decide))
  exact anp_dd p1 p2 er el v0 v1

/-- **`asinpi_in` without FMA in the mode `m`** (axiom `Mathri.TMD.asinpi_in_tmd`). -/
theorem ansIn_spec (name : String) (m : Mode) : AsinpiSpec64In ((ansInFn name).runM m) := by
  set F : Fn1DI := ⟨name, inShellIR "asinpi_in: the two neighboring doubles around asin(x)/pi, the lower one \
      first. The float operations may round in any mode." anfAsinMidIR
    (.call (ps := [.f64]) (params := ["x"]) "asinpi_hl_any_nf" .hot ansHLIR (.tcons (v# 2) .tnil)) wIvE
    (truncEndsIR (.let_ "ux" (v# 7) (apCall "asinpi_accurate_in" IN.AsinGen.body _))) ansRestIR⟩ with hF
  have run : ∀ x, F.runM m x = _ := fun x =>
    inShellIR_cases m rfl (by
        simp only [truncEndsIR, Exp.noRnd, anpCall_noRnd _ _ ansBody_noRnd, Bool.true_and]; rfl)
      ansRest_noRnd name x
      (h := (ivMulN m (anfAsinHL m x).1 (anfAsinHL m x).2).1)
      (l := (ivMulN m (anfAsinHL m x).1 (anfAsinHL m x).2).2) (ansHLIR_evalM m _ x)
      (S := truncEnds (asinpiColdF Mathri.Atan.F64.CR.AccData.D (bits64 x) true))
      fun d ub lb w => truncEndsIR_eval _ _ rfl
  have old : AsinpiSpec64In (asinpi64InF false (asinpiColdF Mathri.Atan.F64.CR.AccData.D · true)) :=
    asinpi64InF_spec asinpi_acc
  have out : ∀ x, ¬ (997 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1023 * 2 ^ 52) →
      F.runM m x =
        asinpi64InF false (asinpiColdF Mathri.Atan.F64.CR.AccData.D · true) x := by
    intro x h
    rw [run, ite_eq_right (mt (anfAsin_mid_eval x).1 h)]
    exact ans_rest_eval x h
  have mid : ∀ x, Fin64 x → 997 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 →
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1023 * 2 ^ 52 →
      EnclX (F.runM m x).1 (F.runM m x).2 (asinpiR (val x)) := by
    intro x hx h1 h2
    have big := (le_abs_of_word hx (T := 997) (by norm_num) (by omega)).1
    rw [show (2 : ℝ) ^ ((997 : ℕ) - 1023 : ℤ) = 1 / 2 ^ 26 by norm_num] at big
    have hi := abs_lt_of_word hx (T := 1023) (by norm_num) (by omega)
    rw [show (2 : ℝ) ^ ((1023 : ℕ) - 1023 : ℤ) = 1 by norm_num] at hi
    have h4 : 4 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := le_trans (by norm_num) h1
    have lo : wAnTiny ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := le_trans (by decide) h1
    rw [run, ite_eq_left ((anfAsin_mid_eval x).2 ⟨h1, h2⟩)]
    have e : (ivMulN m (anfAsinHL m x).1 (anfAsinHL m x).2) = ansHL m x := by
      have c : ¬ (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3e40000000000000#64).toNat :=
        mt (am_lo_cond hx).1 (not_lt.2 (le_trans (by norm_num) big))
      have a : ansArc m x = anfAsinHL m x := by unfold ansArc; exact ite_eq_right c
      unfold ansHL
      rw [a]
    rw [e]
    obtain ⟨p1, p2, er, el, v0, v1⟩ := ans_mid m hx lo hi
    obtain ⟨-, hE⟩ := asinpi_acc x hx h4 h2
    exact endsDD_enclX m (anp_dd p1 p2 er el v0 v1)
      (asinpi_strict hx hE hi (abs_ge4 hx h4))
  have main : AsinpiSpec64In (F.runM m) := by
    refine ⟨fun x hx hx1 => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
    · by_cases h : 997 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
          ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1023 * 2 ^ 52
      · exact mid x hx h.1 h.2
      · rw [out x h]; exact old.1 x hx hx1
    · rw [out x]
      · exact old.2.1 x hx
      · intro h
        have fx : Fin64 x := (fin_iff_word64 x).2 (by omega)
        have := abs_lt_of_word fx (T := 1023) (by norm_num) (by omega)
        rw [show (2 : ℝ) ^ ((1023 : ℕ) - 1023 : ℤ) = 1 by norm_num] at this
        exact hx ⟨fx, this.le⟩
    · rw [out x (by have := sp64_zero hx h0; omega)]
      exact old.2.2 x hx h0
  -- The condition for the high word is already known here.
  have front : ∀ x, (ansInFn name).runM m x = if tnDom x then
      truncEnds (WordTiny.pick (bits64 x) (asinpiColdF Mathri.Atan.F64.CR.AccData.D (bits64 x) true))
      else F.runM m x := by
    intro x
    unfold ansInFn
    rw [tnShellIR_runM]
    split_ifs with hd
    · rw [Exp.evalM_of_noRnd m _ _ (by
        simp only [WordTiny.fastIR, truncEndsIR, endsSIR, Exp.noRnd, anpCall_noRnd _ _ ansBody_noRnd,
          Bool.true_and]; rfl)]
      rw [WordTiny.fastIR_eval (apCall_ir' "asinpi_accurate_in" IN.AsinGen.body) x true (fun _ => hd)]
      rfl
    · rfl
  have off : ∀ x, ¬ (2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3df0000000000000) → (ansInFn name).runM m x = F.runM m x :=
    fun x h => by rw [front, ite_eq_right (tnDom_out h)]
  refine ⟨fun x hx hx1 => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · rw [front]
    split_ifs with hd
    · have lo : 4 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
          ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1023 * 2 ^ 52 := by
        have := mt tnDom_out (not_not_intro hd)
        push Not at this
        omega
      obtain ⟨-, hE⟩ := asinpi_acc x hx lo.1 lo.2
      have hi := abs_lt_of_word hx (T := 1023) (by norm_num) (by omega)
      rw [show (2 : ℝ) ^ ((1023 : ℕ) - 1023 : ℤ) = 1 by norm_num] at hi
      rcases WordTiny.pick_ok tnReal_asinpi (fun t => by unfold asinpiR; rw [arcsin_neg, neg_div]) x
          (asinpiColdF Mathri.Atan.F64.CR.AccData.D (bits64 x) true) with e | tr
      · rw [e]
        exact asinpi_strict hx hE hi (abs_ge4 hx lo.1)
      exact enclX_trunc tr
    · exact main.1 x hx hx1
  · rw [off x]
    · exact main.2.1 x hx
    · intro h
      have fx : Fin64 x := (fin_iff_word64 x).2 (by omega)
      have := abs_lt_of_word fx (T := 1023) (by norm_num) (by omega)
      rw [show (2 : ℝ) ^ ((1023 : ℕ) - 1023 : ℤ) = 1 by norm_num] at this
      exact hx ⟨fx, this.le⟩
  · rw [off x (by have := sp64_zero hx h0; omega)]
    exact main.2.2 x hx h0

/-- **`acospi_in` without FMA in the mode `m`** (axiom `Mathri.TMD.acospi_in_tmd`). -/
theorem ancIn_spec (name : String) (m : Mode) : AcospiSpec64In ((ancInFn name).runM m) := by
  have run : ∀ x, (ancInFn name).runM m x = _ := fun x =>
    inShellIR_cases m rfl (by
        simp only [truncEndsIR, Exp.noRnd, anpCall_noRnd _ _ ancBody_noRnd, Bool.true_and]; rfl)
      rfl name x (h := (ancHL m x).1) (l := (ancHL m x).2) (ancHLIR_evalM m _ x)
      (S := truncEnds (acospiColdF Mathri.Atan.F64.CR.AccData.D (bits64 x) true))
      fun d ub lb w => truncEndsIR_eval _ _ rfl
  have old : AcospiSpec64In (acospi64InF false (acospiColdF Mathri.Atan.F64.CR.AccData.D · true)) :=
    acospi64InF_spec acospi_acc
  have out : ∀ x, ¬ (968 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1023 * 2 ^ 52) →
      (ancInFn name).runM m x =
        acospi64InF false (acospiColdF Mathri.Atan.F64.CR.AccData.D · true) x := by
    intro x h
    rw [run, ite_eq_right (mt (anfAcos_mid_eval x).1 h)]
    exact anc_rest_eval _ x h
  have mid : ∀ x, Fin64 x → 968 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 →
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1023 * 2 ^ 52 →
      EnclX ((ancInFn name).runM m x).1 ((ancInFn name).runM m x).2 (acospiR (val x)) := by
    intro x hx h1 h2
    have big := (le_abs_of_word hx (T := 968) (by norm_num) (by omega)).1
    rw [show (2 : ℝ) ^ ((968 : ℕ) - 1023 : ℤ) = 1 / 2 ^ 55 by norm_num] at big
    have hi := abs_lt_of_word hx (T := 1023) (by norm_num) (by omega)
    rw [show (2 : ℝ) ^ ((1023 : ℕ) - 1023 : ℤ) = 1 by norm_num] at hi
    rw [run, ite_eq_left ((anfAcos_mid_eval x).2 ⟨h1, h2⟩)]
    obtain ⟨p1, p2, er, el, v0, v1⟩ := anc_mid m hx hi
    obtain ⟨-, hE⟩ := acospi_acc x hx big hi
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := le_trans (by norm_num) h1
    have hv := abs_le.1 (arc_word_lt1 hx hi hn)
    have hA := arccos_low27 (v := val x) (by linarith only [hv.1]) hv.2
    exact endsDD_enclX m (anp_dd p1 p2 er el v0 v1)
      (acospi_strict hx hE (le_trans (by norm_num) big) hi hA)
  refine ⟨fun x hx hx1 => ?_, fun x hx => ?_⟩
  · by_cases h : 968 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1023 * 2 ^ 52
    · exact mid x hx h.1 h.2
    · rw [out x h]; exact old.1 x hx hx1
  · rw [out x]
    · exact old.2 x hx
    · intro h
      have fx : Fin64 x := (fin_iff_word64 x).2 (by omega)
      have := abs_lt_of_word fx (T := 1023) (by norm_num) (by omega)
      rw [show (2 : ℝ) ^ ((1023 : ℕ) - 1023 : ℤ) = 1 by norm_num] at this
      exact hx ⟨fx, this.le⟩

end Mathri.Atanpi.F64.AnyMode
