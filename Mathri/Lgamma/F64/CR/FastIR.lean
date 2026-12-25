/-
The MathriIR programs of the fast paths of the correctly rounded binary64 `lgamma`
(`Mathri.Lgamma.F64.CR.FastPDef`), on the kernels of `….CR.FastIRKer`, and their values:

* `lgCrIR nf acc`: round-to-nearest, `acc` (the accurate path) when Ziv's test fails (`lgCrM`);
* `lgInCrIR nf acc`: the ends of an enclosure, `acc` when the test fails (`lgInM`).

`nf`: without FMA.
-/
module

public import Mathri.Lgamma.F64.CR.FastPDef
public import Mathri.Lgamma.F64.CR.FastIRPath
public import Mathri.F64.EndsSIR
import Mathri.F64.Bits
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 Mathri.Pow Mathri.IR FloatLib.Floats
open Mathri.Lgamma.F64.CR.FastData

set_option maxRecDepth 20000

-- one simp set for all paths
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false

/-- The zero cell's index table. -/
def ziT : List (BitVec 32) := Mathri.Lgamma.F64.Data.ZI.map (BitVec.ofNat 32)

private theorem zi_ok : Mathri.Lgamma.F64.Data.ZI.length = 64 ∧
    (Mathri.Lgamma.F64.Data.ZI.all fun j => decide (j < 32)) = true := by
  constructor <;> decide +kernel

private theorem zi_lt (i : ℕ) : Mathri.Lgamma.F64.Data.ZI.getD (i % 64) 30 < 32 := by
  have h : i % 64 < Mathri.Lgamma.F64.Data.ZI.length := by
    rw [zi_ok.1]; exact Nat.mod_lt _ (by norm_num)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  simpa using List.all_eq_true.1 zi_ok.2 _ (List.getElem_mem h)

private theorem zi_get (i : ℕ) :
    (ziT.getD (i % ziT.length) 0).toNat = Mathri.Lgamma.F64.Data.ZI.getD (i % 64) 30 := by
  have l : ziT.length = 64 := by unfold ziT; rw [List.length_map, zi_ok.1]
  have h : i % 64 < Mathri.Lgamma.F64.Data.ZI.length := by
    rw [zi_ok.1]; exact Nat.mod_lt _ (by norm_num)
  have e : ziT.getD (i % 64) 0 =
      BitVec.ofNat 32 (Mathri.Lgamma.F64.Data.ZI.getD (i % 64) 30) := by
    unfold ziT
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem h]
    rfl
  have b := zi_lt i
  rw [l, e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (b.trans (by norm_num))]

private theorem trunc_word (b : ℕ) : (BitVec.ofNat 64 b).setWidth 32 = BitVec.ofNat 32 b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

def lgFastB (nf : Bool) : Exp [.f64] tripleT :=
  .note (.rem "Fast path: log |Gamma(x)| as h + l, and the width e = |h| * 2^-65 of the tests.") <|
  .ite (.lt64 (absD (v# 0)) (.f64 0x3c70000000000000))
    (.note (.rem "|x| < 2^-56.") <|
     .unpack (names := ["h", "l"]) (lgfTinyIR nf (v# 0)) <|
    .tcons ((v# 1)) (.tcons ((v# 0)) (.tcons (.mul64 (absD (v# 1)) (.f64 0x3be0000000000000))
        (.tnil))))
    (.ite (.lt64 (.f64 0xc031800000000000) (v# 0))
      (.ite (.lt64 (v# 0) (.f64 0x4021000000000000))
        (.note (.rem
          "-17.5 < x < 8.5: j is the zero of log |Gamma| whose neighborhood may hold x.") <|
         .let_ "s" (.add64 (v# 0) (.f64 0x4338000000000000)) <|
        .let_ "j" (.table "" ziT (.iadd (.iadd (.trunc (.bits64 (v# 0))) (.trunc (.bits64 (v# 0))))
            (.ite
            (.lt64 (v# 1) (.sub64 (v# 0) (.f64 0x4338000000000000))) (.word 35#32) (.word
            34#32)))) <|
        .ite (.lt64 (tabIR (lgfZcol fun z => z.getD 3 0) (v# 0))
            (absD (.sub64 (v# 2) (tabIR (lgfZcol fun z => z.getD 0 0) (v# 0)))))
          (.unpack (names := ["h", "l"]) (lgfMidIR nf (v# 2)) <|
          .tcons ((v# 1)) (.tcons ((v# 0)) (.tcons (.mul64 (absD (v# 1)) (.f64
              0x3be0000000000000)) (.tnil))))
          (lgZeroIR nf (v# 2) (v# 0)))
        (.note (.rem "x >= 8.5.") <|
         .unpack (names := ["h", "l"]) (lgStirIR nf (v# 0)) <|
        .tcons ((v# 1)) (.tcons ((v# 0)) (.tcons (.mul64 (absD (v# 1)) (.f64 0x3be0000000000000))
            (.tnil)))))
      (.note (.rem "x <= -17.5.") <|
       .unpack (names := ["h", "l"]) (lgReflIR nf (v# 0)) <|
      .tcons ((v# 1)) (.tcons ((v# 0)) (.tcons (.mul64 (absD (v# 1)) (.f64 0x3be0000000000000))
          (.tnil)))))

def lgfFastIR (nf : Bool) {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ tripleT :=
  .call (ps := [.f64]) (params := ["x"]) (nm nf "gam64_lg_fast") .hot (lgFastB nf) (.tcons (x)
      (.tnil))

theorem lgFastB_nofail (nf : Bool) : (lgFastB nf).hasFail = false := by
  unfold lgFastB
  cases nf <;> simp only [Exp.hasFail, tabIR_nofail, absD_nofail, pdMAIR_nofail, pdTPIR_nofail,
      f2sIR_nofail, ddMulDIR_nofail, ddMulIR_nofail, ddAddIR_nofail, ddAddDIR_nofail,
      lnDDIR_nofail, lgfStirIR_nofail, cellIR_nofail, lgfCellIR_nofail, lgLnAbsIR_nofail,
      lgfTinyIR_nofail, lgfBigIR_nofail, lgStirIR_nofail, lgReflIR_nofail, lgfChainPIR_nofail,
      lgfChainNIR_nofail, lgfMidIR_nofail, lgZeroIR_nofail, Bool.or_false]

theorem lgfFastIR_nofail (nf : Bool) {Γ : List Ty} (x : Exp Γ .f64) :
    (lgfFastIR nf x).hasFail = (x.hasFail) := by
  simp [lgfFastIR, Exp.hasFail, lgFastB_nofail, Bool.or_assoc]

theorem lgfFastIR_eval (nf : Bool) {Γ : List Ty} (x : Exp Γ .f64) (pool : Nat → Binary32) (ρ : Env
    Γ) :
    (lgfFastIR nf x).evalP pool ρ = pr3 (lgFastP nf (x.evalP pool ρ)) := by
  unfold lgfFastIR
  rw [ev_call1]
  generalize x.evalP pool ρ = vx
  unfold lgFastB
  try dsimp only [List.reverseAux]
  simp only [lgFastP, lgZCell, lgZI, lgEW, lgE, tabIR, absD_eval, lgfTinyIR_eval,
    lgfMidIR_eval, lgZeroIR_eval, lgStirIR_eval, lgReflIR_eval, ev_var, get0, getS, ev_f64,
      ev_word, ev_neg, ev_add, ev_sub, ev_mul, ev_div, ev_bits, ev_ofBits, ev_and, ev_iadd,
      ev_shr, ev_trunc, ev_table, ev_lt, ev_ult, ev_eq, ev_expect, ev_bconst, ev_ite, ev_let,
          ev_note,
      ev_un2, ev_un3, ev_tcons, ev_tnil, Prod.mk.eta, pr, pr3, trunc_word, zi_get, zc_get _ (zi_lt
      _),
    Nat.mod_eq_of_lt (zi_lt _), decide_eq_true_eq]
  split_ifs <;> rfl

/-! ## The programs -/

/-- The guard of the tests (`lgOK`), context `[e, l, h, …]`. -/
def lgOKIR {Γ : List Ty} (c : Exp (.f64 :: .f64 :: .f64 :: Γ) .bool) :
    Exp (.f64 :: .f64 :: .f64 :: Γ) .bool :=
  .ite (.lt64 (absD (v# 1)) (.mul64 (absD (v# 2)) (.f64 0x3e10000000000000)))
    (.ite (.lt64 (.f64 0x07b0000000000000) (absD (v# 2))) c (.bconst false)) (.bconst false)

/-- Ziv's test (`lgZiv`), context `[e, l, h, …]`. -/
def lgZivIR {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: Γ) .bool :=
  lgOKIR (.eq (.bits64 (.add64 (v# 2) (.sub64 (v# 1) (v# 0))))
    (.bits64 (.add64 (v# 2) (.add64 (v# 1) (v# 0)))))

/-- The interval test (`lgNear`), context `[e, l, h, …]`. -/
def lgNearIR {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: Γ) .bool :=
  lgOKIR (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))
    (.and (.bits64 (.add64 (.sub64 (v# 2) (.add64 (v# 2) (v# 1))) (v# 1)))
      (.word 0x7fffffffffffffff#64)))

private theorem word_beq (a b : Binary64) :
    decide (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a) =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits b)) =
      (ExecFloat.Binary.toNatBits a == ExecFloat.Binary.toNatBits b) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have := congrArg BitVec.toNat h
  rwa [word64_toNat, word64_toNat] at this

theorem lgZivIR_eval {Γ : List Ty} (pool : Nat → Binary32) (h l e : Binary64) (ρ : Env Γ) :
    lgZivIR.evalP pool (.cons e (.cons l (.cons h ρ))) = lgZiv h l e := by
  simp only [lgZivIR, lgOKIR, lgZiv, lgOK, absD_eval, ev_var, get0, getS, ev_f64, ev_word, ev_neg,
    ev_add, ev_sub, ev_mul, ev_div, ev_bits, ev_ofBits, ev_and, ev_iadd, ev_shr, ev_trunc,
    ev_table, ev_lt, ev_ult, ev_eq, ev_expect, ev_bconst, ev_ite, ev_let, ev_note, ev_un2, ev_un3,
    ev_tcons, ev_tnil, Prod.mk.eta, fw_def, word_beq]
  cases decide (ExecFloat.Binary.abs l < ExecFloat.Binary.abs h * fw 0x3e10000000000000) <;>
    cases decide (fw 0x07b0000000000000 < ExecFloat.Binary.abs h) <;> rfl

theorem lgNearIR_eval {Γ : List Ty} (pool : Nat → Binary32) (h l e : Binary64) (ρ : Env Γ) :
    lgNearIR.evalP pool (.cons e (.cons l (.cons h ρ))) = lgNear h l e := by
  simp only [lgNearIR, lgOKIR, lgNear, lgOK, absD_eval, ev_var, get0, getS, ev_f64, ev_word,
    ev_neg, ev_add, ev_sub, ev_mul, ev_div, ev_bits, ev_ofBits, ev_and, ev_iadd, ev_shr, ev_trunc,
    ev_table, ev_lt, ev_ult, ev_eq, ev_expect, ev_bconst, ev_ite, ev_let, ev_note, ev_un2, ev_un3,
    ev_tcons, ev_tnil, Prod.mk.eta, fw_def,
    word64_abs_toNat]
  cases decide (ExecFloat.Binary.abs l < ExecFloat.Binary.abs h * fw 0x3e10000000000000) <;>
    cases decide (fw 0x07b0000000000000 < ExecFloat.Binary.abs h) <;> rfl

/-- `lgCrM`: the sum of Ziv's test when it passes, else the function `aname` of body `acc`. -/
def lgCrIR (nf : Bool) (aname : String) (acc : Exp [.f64] .f64) : Exp [.f64] .f64 :=
  .unpack (names := ["h", "l", "e"]) (lgfFastIR nf (v# 0)) <|
  .note (.rem "Ziv's test: if h + (l - e) = h + (l + e), that is the rounded result.") <|
  .ite (.expect lgZivIR true) (.add64 (v# 2) (.sub64 (v# 1) (v# 0)))
    (.call (ps := [.f64]) (params := ["x"]) (nm nf aname) .cold acc (.tcons (v# 3) .tnil))

/-- `lgInM`: the ends of the enclosure when the test passes, else the function `aname`. -/
def lgInCrIR (nf : Bool) (aname : String) (acc : Exp [.f64] (.tup [.f64, .f64])) :
    Exp [.f64] (.tup [.f64, .f64]) :=
  .unpack (names := ["h", "l", "e"]) (lgfFastIR nf (v# 0)) <|
  .note (.rem "If the value is farther than e from a double, the ends are its two neighbors.") <|
  .ite (.expect lgNearIR true)
    (.let_ "s" (.add64 (v# 2) (v# 1)) <|
      .let_ "w" (.bits64 (.add64 (.sub64 (v# 3) (v# 0)) (v# 2))) endsSIR)
    (.call (ps := [.f64]) (params := ["x"]) (nm nf aname) .cold acc (.tcons (v# 3) .tnil))

theorem lgCrIR_eval (nf : Bool) (aname : String) (acc : Exp [.f64] .f64)
    (pool : Nat → Binary32) (x : Binary64) :
    (lgCrIR nf aname acc).evalP pool (.cons x .nil) =
      lgCrM nf x (acc.evalP pool (.cons x .nil)) := by
  unfold lgCrIR lgCrM
  simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, lgfFastIR_eval, pr3, lgZivIR_eval]

theorem lgInCrIR_eval (nf : Bool) (aname : String) (acc : Exp [.f64] (.tup [.f64, .f64]))
    (x : Binary64) (a : Binary64 × Binary64)
    (ha : acc.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = (a.1, a.2, ())) :
    (lgInCrIR nf aname acc).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      ((lgInM nf x a).1, (lgInM nf x a).2, ()) := by
  unfold lgInCrIR lgInM
  simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, lgfFastIR_eval, pr3, lgNearIR_eval,
    endsSIR_eval, ha]
  split_ifs <;> rfl

private theorem fast_nofail (nf : Bool) :
    (lgfFastIR nf (Γ := [.f64]) (v# 0)).hasFail = false := by
  rw [lgfFastIR_nofail]; rfl

/-- `lgCrIR` fails only where the test fails and `acc` does. -/
theorem lgCrIR_fails (nf : Bool) (aname : String) (acc : Exp [.f64] .f64)
    (pool : Nat → Binary32) (x : Binary64) :
    (lgCrIR nf aname acc).failsP pool (.cons x .nil) =
      (!lgZiv (lgFastP nf x).1.1 (lgFastP nf x).1.2 (lgFastP nf x).2 &&
        acc.failsP pool (.cons x .nil)) := by
  have z : ∀ σ : Env [.f64, .f64, .f64, .f64], lgZivIR.failsP pool σ = false :=
    fun σ => Exp.failsP_of_hasFail pool _ rfl σ
  unfold lgCrIR
  have ff : ∀ σ : Env [.f64], (lgfFastIR nf (v# 0)).failsP pool σ = false :=
    fun σ => Exp.failsP_of_hasFail pool _ (fast_nofail nf) σ
  simp only [Exp.failsP, Exp.evalP, Env.get, Env.pushT, List.reverseAux, ff, lgfFastIR_eval, pr3,
    lgZivIR_eval, z, Bool.false_or, Bool.or_false]
  cases lgZiv (lgFastP nf x).1.1 (lgFastP nf x).1.2 (lgFastP nf x).2 <;> rfl

/-- `lgInCrIR` fails only where the test fails and `acc` does. -/
theorem lgInCrIR_fails (nf : Bool) (aname : String) (acc : Exp [.f64] (.tup [.f64, .f64]))
    (pool : Nat → Binary32) (x : Binary64) :
    (lgInCrIR nf aname acc).failsP pool (.cons x .nil) =
      (!lgNear (lgFastP nf x).1.1 (lgFastP nf x).1.2 (lgFastP nf x).2 &&
        acc.failsP pool (.cons x .nil)) := by
  have z : ∀ σ : Env [.f64, .f64, .f64, .f64], lgNearIR.failsP pool σ = false :=
    fun σ => Exp.failsP_of_hasFail pool _ rfl σ
  have e : ∀ σ : Env [.u64, .f64, .f64, .f64, .f64, .f64],
      (endsSIR : Exp [.u64, .f64, .f64, .f64, .f64, .f64] _).failsP pool σ = false :=
    fun σ => Exp.failsP_of_hasFail pool _ rfl σ
  unfold lgInCrIR
  have ff : ∀ σ : Env [.f64], (lgfFastIR nf (v# 0)).failsP pool σ = false :=
    fun σ => Exp.failsP_of_hasFail pool _ (fast_nofail nf) σ
  simp only [Exp.failsP, Exp.evalP, Env.get, Env.pushT, List.reverseAux, ff, lgfFastIR_eval, pr3,
    lgNearIR_eval, z, e, Bool.false_or, Bool.or_false]
  cases lgNear (lgFastP nf x).1.1 (lgFastP nf x).1.2 (lgFastP nf x).2 <;> rfl
end Mathri.Lgamma
