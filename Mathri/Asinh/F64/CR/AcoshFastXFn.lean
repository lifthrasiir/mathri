/-
The argument of the fast path of the binary64 correctly rounded `acosh` as MathriIR (`acXIR`), for
`1 < x < 2^1022`: that of `Mathri.Asinh.F64.CR.AcoshFastX`. The programs that use it are
`Mathri.Asinh.F64.CR.AcoshAll` and those of `p0` and `in`.
-/
module

public import Mathri.Asinh.F64.CR.FastXFn
public import Mathri.Asinh.F64.CR.AcoshFastX
import Mathri.Asinh.F64.AcoshCore
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The program -/

/-- `1 < x < 2^1022`, by the word. -/
def acDomIR : Exp [.f64] .bool :=
  .ult (.isub (.bits64 (v# 0)) (.word 0x3ff0000000000001#64)) (.word 0x3fdfffffffffffff#64)

/-- `(T, X)` below `2^50`, on `[x, …]`. -/
def acXMIR {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  .unpack (names := ["n", "r"]) (.ite (.expect (.lt64 (v# 0) (.f64 wP25)) true)
    -- g: [x, …]
    (.note (.rem "x < 2^25: x^2 - 1 = (x - 1)*(x + 1) has no cancellation; g = x - 1 is exact") <|
    .let_ "g" (.sub64 (v# 0) (.f64 wOne64))
    -- p: [g, x, …]
    (.let_ "p" (.add64 (v# 1) (.f64 wOne64))
    -- sh: [p, g, x, …]
    (.note (.rem "sh + sl ~= x^2 - 1 (p plus the error of rounding x + 1)") <|
    .let_ "sh" (.mul64 (v# 1) (v# 0))
    -- sl: [sh, p, g, x, …]
    (.let_ "sl" (.fma64 (v# 2) (.sub64 (.f64 wOne64) (.sub64 (v# 1) (v# 3)))
      (.fma64 (v# 2) (v# 1) (.neg64 (v# 0)))) fsSqrtIR))))
    (.tcons (.f64 wMOne64) (.tcons (v# 0) .tnil)))
  -- X: [r, n, x, …]
  (.let_ "X" (.add64 (v# 2) (v# 0))
  -- [X, r, n, x, …]
  (.tcons (.fma64 (v# 2) (.div64 (.f64 wHalfFs) (v# 1)) (.sub64 (v# 1) (.sub64 (v# 0) (v# 3))))
    (.tcons (v# 0) .tnil)))

/-- `(T, X)`, on `[x, …]`. -/
def acXIR {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  .ite (.expect (.lt64 (v# 0) (.f64 wP50)) true) acXMIR (.tcons (.f64 wZero64) (.tcons (.add64 (v# 0) (v# 0)) .tnil))

/-! ## Its meaning -/

theorem acXMIR_eval {Γ : List Ty} (x : Binary64) (ρ : Env Γ) (pool : Nat → Binary32) :
    acXMIR.evalP pool (.cons x ρ) = ((acXM x).2, (acXM x).1, ()) := by
  unfold acXMIR fsSqrtIR acXM acRN
  by_cases hc : x < d64 wP25
  · simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq, hc, ↓reduceIte]; rfl
  · simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq, hc, ↓reduceIte]

theorem acXIR_eval {Γ : List Ty} (x : Binary64) (ρ : Env Γ) (pool : Nat → Binary32) :
    acXIR.evalP pool (.cons x ρ) = ((acX x).2, (acX x).1, ()) := by
  unfold acXIR acX
  by_cases hc : x < d64 wP50
  · simp only [Exp.evalP, Env.get, decide_eq_true_eq, hc, ↓reduceIte, acXMIR_eval]
  · simp only [Exp.evalP, Env.get, decide_eq_true_eq, hc, ↓reduceIte]

/-- The test on the word of `x`. -/
def acDom (x : Binary64) : Bool :=
  decide ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) - 0x3ff0000000000001#64).toNat <
    (0x3fdfffffffffffff#64).toNat)

private theorem wa_1022 : wordAbs 0x7fd0000000000000 = 2 ^ (1022 : ℤ) := by unfold wordAbs; norm_num
private theorem wa_1 : wordAbs 0x3ff0000000000001 = 1 + 1 / 2 ^ 52 := by unfold wordAbs; norm_num

/-- What the test says. -/
theorem acDom_spec {x : Binary64} (h : acDom x = true) :
    Fin64 x ∧ 1 + 1 / 2 ^ 52 ≤ val x ∧ val x ≤ 2 ^ (1022 : ℤ) := by
  have h1 := of_decide_eq_true h
  have hw := toNatBits_lt64 x
  have hb : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hw
  rw [BitVec.toNat_sub, hb,
    show (0x3ff0000000000001#64).toNat = 0x3ff0000000000001 from rfl,
    show (0x3fdfffffffffffff#64).toNat = 0x3fdfffffffffffff from rfl] at h1
  have h3 : 0x3ff0000000000001 ≤ ExecFloat.Binary.toNatBits x ∧
      ExecFloat.Binary.toNatBits x < 0x7fd0000000000000 := by omega
  have hm : ExecFloat.Binary.toNatBits x % 2 ^ 63 = ExecFloat.Binary.toNatBits x :=
    Nat.mod_eq_of_lt (by omega)
  have hf : Fin64 x := (fin_iff_word64 x).2 (by omega)
  have hp := (sign_word hf (by omega)).1 (by omega)
  have c0 := word_cmp hf (c := 0x3ff0000000000001) (by norm_num)
  have c1 := word_cmp hf (c := 0x7fd0000000000000) (by norm_num)
  rw [wa_1, abs_of_pos hp, hm] at c0
  rw [wa_1022, abs_of_pos hp, hm] at c1
  refine ⟨hf, ?_, (c1.1 h3.2).le⟩
  rcases Nat.lt_or_eq_of_le h3.1 with h | h
  · exact (c0.2.2 h).le
  · exact (c0.2.1 h.symm).ge

end Mathri.Asinh
