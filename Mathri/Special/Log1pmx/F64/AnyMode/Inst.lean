/-
`mathri_log1pmx_p0` with FMA in the directed modes (`Mathri.AltMode64`): a program of the caller's mode, `anyFn`,
within an ulp on every input. On the words `w` of `x` and `a` of `|x|`:

    1/32 ≤ |x|, -1 < x < 2^64       `farM`
    2^-64 ≤ |x| < 1/32              `nearM`
    otherwise, out of line:
      2^-110 ≤ |x| < 2^-64          `midM`                  -x²/2 as a double-double, corrected
      0 < |x| < 2^-110              `tinyM`                 (-x/2)·x
      the rest                      as in round-to-nearest (`Mathri.Special.Log1pmx.F64.slowF`), with no rounding
-/
module

public import Mathri.Special.Log1pmx.F64.AnyMode.Near
public import Mathri.Special.Log1pmx.F64.AnyMode.Far
public import Mathri.Special.Log1pmx.F64.AnyMode.Tiny
public import Mathri.Special.Log1pmx.F64.P0.Gen
public import Mathri.Special.Log1pmx.Promise
public import Mathri.Promise.Alt64
public import Mathri.Log2.F64.AnyMode.Inst
public import Mathri.IR.Cold
import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.F64.Sign
import Mathri.F64.Class
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Special.Log1pmx.F64.AnyMode.Inst

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Log2.F64.AnyMode.Inst (wAll alt64_all)

set_option exponentiation.threshold 2000

/-- The words of `1/32`, `2^-110`. -/
def wS : BitVec 64 := 0x3fa0000000000000#64
def wT : BitVec 64 := 0x3910000000000000#64

/-! ## The program -/

/-- The arm of a small `x`, on `[x]`. -/
def midIR : Exp [.f64] .f64 :=
  .note (.rem "|x| < 2^-64: -x^2/2 = h + l exactly.") <|
  .let_ "a" (.mul64 (.f64 0xbfe0000000000000) (v# 0))
  (.let_ "h" (.mul64 (v# 0) (v# 1))
  (.let_ "l" (.fma64 (v# 1) (v# 2) (.neg64 (v# 0))) fixDDIR))

/-- The program on the other `x`. -/
def restFn : Fn1D := ⟨"log1pmx_rest",
  -- a: [a, x]
  .let_ "a" (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word wT0))
    (.ite (.ult (v# 0) (.word wT))
      (.note (.rem "|x| < 2^-110: no double lies between -x^2/2 and the result, which may be subnormal; +0 at zero.")
      <| .ite (.eq (v# 0) (.word 0#64)) (.ofBits64 (.word 0#64))
        (.mul64 (.mul64 (.f64 0xbfe0000000000000) (v# 1)) (v# 1)))
      (.let_ "x'" (v# 1) (.call (ps := [.f64]) (params := ["x"]) "log1pmx_mid" .hot midIR (.tcons (v# 0) .tnil))))
    (.note (.rem "\nx >= 2^64 and +inf: log(1 + x) is below half an ulp of x.")
    <| .ite (.ult (.bits64 (v# 1)) (.word 0x7ff0000000000001#64)) (.neg64 (v# 1))
      (.note (.rem "\nx = -1 gives -inf (pole); x < -1 and NaN give NaN.")
      <| .ite (.eq (.bits64 (v# 1)) (.word 0xbff0000000000000#64))
        (.flag .divByZero (.f64 0) (.ofBits64 (.word 0xfff0000000000000#64)))
        (.flag .invalid (v# 1) (.ofBits64 (.word 0x7ff8000000000000#64))))))⟩

/-- The program. -/
def anyFn : Fn1D := ⟨"mathri_log1pmx_p0_any",
  .note (.rem "log(1 + x) - x, within an ulp in the current rounding mode.") <|
  .ite (.expect (.ult (.isub (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wS))
      (.ite (.ult (.bits64 (v# 0)) (.word 0x8000000000000000#64)) (.word (wT2 - wS))
        (.word (0x3ff0000000000000#64 - wS)))) true)
    farMIR
    (.ite (.ult (.isub (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wT0)) (.word (wS - wT0)))
      nearMIR
      (restFn.cold "log1pmx_rest" (v# 0)))⟩

/-! ## The model -/

/-- The other `x`. -/
noncomputable def restM (m : Mode) (x : Binary64) : Binary64 :=
  if (absW x).toNat < wT0.toNat then
    if (absW x).toNat < wT.toNat then (if absW x = 0#64 then zero64 else tinyM m x) else midM m x
  else if (bits64 x).toNat < (0x7ff0000000000001#64).toNat then -x
  else if bits64 x = 0xbff0000000000000#64 then ninf64
  else d64 wNaN64

/-- The whole. -/
noncomputable def anyM (m : Mode) (x : Binary64) : Binary64 :=
  if (absW x - wS).toNat <
      (if (bits64 x).toNat < (0x8000000000000000#64).toNat then wT2 - wS else 0x3ff0000000000000#64 - wS).toNat
    then farM m x
  else if (absW x - wT0).toNat < (wS - wT0).toNat then nearM m x
  else restM m x

private theorem restFn_runM (m : Mode) (pool : Nat → Binary32) (x : Binary64) :
    restFn.body.evalM m pool (.cons x .nil) = restM m x := by
  unfold restFn restM midIR
  simp only [Exp.evalM, Env.get, Env.pushT, decide_eq_true_eq]
  rfl

private theorem ite_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} {t : Ty}
    (c : Exp Γ .bool) (a b : Exp Γ t) (ρ : Env Γ) :
    (Exp.ite c a b).evalM m pool ρ = if c.evalM m pool ρ = true then a.evalM m pool ρ
      else b.evalM m pool ρ := by rw [Exp.evalM]

theorem anyFn_runM (m : Mode) (x : Binary64) : anyFn.runM m x = anyM m x := by
  unfold anyFn Fn1D.runM
  dsimp only
  generalize (fun w => ExecFloat.Binary.ofNatBits w : Nat → Binary32) = pool
  have c : (restFn.cold "log1pmx_rest" (v# 0) : Exp [.f64] .f64).evalM m pool (.cons x .nil) = restM m x := by
    unfold Fn1D.cold; simp only [Exp.evalM, Env.pushT, Env.get]; exact restFn_runM m pool x
  rw [Exp.evalM, ite_evalM, ite_evalM, farMIR_evalM, nearMIR_evalM, c]
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  rfl

/-! ## The words -/

private theorem subW {a t c : BitVec 64} (htc : t.toNat ≤ c.toNat) :
    (a - t).toNat < (c - t).toNat ↔ t.toNat ≤ a.toNat ∧ a.toNat < c.toNat := by
  rw [BitVec.toNat_sub, BitVec.toNat_sub]
  have := a.isLt; have := c.isLt; have := t.isLt
  omega

/-- The model by the words. -/
private theorem anyM_eq (m : Mode) (x : Binary64) :
    anyM m x =
      if 0x3fa0000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
          ExecFloat.Binary.toNatBits x % 2 ^ 63 <
            (if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 0x43f0000000000000 else 0x3ff0000000000000)
        then farM m x
      else if 0x3bf0000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
          ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fa0000000000000 then nearM m x
      else restM m x := by
  unfold anyM
  refine if_congr ?_ rfl (if_congr ?_ rfl rfl)
  · rw [sp64_bits, show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl]
    split_ifs <;> rw [subW (by decide), sp64_absW] <;> exact Iff.rfl
  · rw [subW (by decide), sp64_absW]; exact Iff.rfl

private theorem wa (E : ℕ) {r : ℝ} (h : (2 : ℝ) ^ ((E : ℤ) - 1023) = r) : wordAbs (E * 2 ^ 52) = r := by
  unfold wordAbs
  rw [Nat.mul_mod_left, Nat.mul_div_cancel _ (by norm_num), ← h]
  push_cast
  rw [show (4503599627370496 : ℝ) = 2 ^ (52 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
  congr 1; ring

/-- Off the kernels and the tiny `x`, the program of round-to-nearest gives the same. -/
private theorem rest_eq (m : Mode) {x : Binary64}
    (h1 : ¬ (0x3fa0000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 63 <
      (if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 0x43f0000000000000 else 0x3ff0000000000000)))
    (h2 : ¬ (0x3bf0000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fa0000000000000))
    (h3 : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0 ∨ 0x3bf0000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    restM m x = P0.Gen.p0.fn.run x := by
  have e : P0.Gen.p0.fn.run x = slowF x := by
    change (lFn true Mathri.Log2.F64.Data.W "mathri_log1pmx_p0").run x = _
    rw [lFn_run]
    unfold lF
    rw [ite_eq_right, ite_eq_right]
    · rw [sp64_bits, show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl]
      intro h
      split_ifs at h h1 <;> rw [subW (by decide), sp64_absW] at h
      · have h' : 0x3fb0000000000000 ≤ _ ∧ _ < 0x43f0000000000000 := h
        omega
      · have h' : 0x3fb0000000000000 ≤ _ ∧ _ < 0x3ff0000000000000 := h
        omega
    · rw [subW (by decide), sp64_absW]
      intro h
      have h' : 0x3bf0000000000000 ≤ _ ∧ _ < 0x3fb0000000000000 := h
      split_ifs at h1 <;> omega
  rw [e]
  unfold restM slowF
  rw [sp64_absW, show wT0.toNat = 0x3bf0000000000000 from rfl]
  rcases h3 with h3 | h3
  · have z : absW x = 0#64 := by apply BitVec.eq_of_toNat_eq; rw [sp64_absW, h3]; rfl
    rw [h3, ite_eq_left (by norm_num), ite_eq_left (by decide), ite_eq_left z, ite_eq_left (by norm_num), ite_eq_left z]
  · rw [ite_eq_right (not_lt.2 h3), ite_eq_right (not_lt.2 h3)]

/-- The kernels' inputs are finite and above `-1`. -/
private theorem dom {x : Binary64} (h : 0x3bf0000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
    ExecFloat.Binary.toNatBits x % 2 ^ 63 <
      (if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 0x43f0000000000000 else 0x3ff0000000000000)) :
    Fin64 x ∧ -1 < val x ∧ val x ≠ 0 := by
  have hw := toNatBits_lt64 x
  have fx : Fin64 x := (fin_iff_word64 x).2 (by split_ifs at h <;> omega)
  obtain ⟨s1, -, s3, -⟩ := val_word_sign x fx
  refine ⟨fx, ?_, s3 (by omega)⟩
  split_ifs at h with s
  · exact lt_of_lt_of_le (by norm_num) (s1 s)
  · have := (word_cmp fx (c := 1023 * 2 ^ 52) (by norm_num)).1 h.2
    rw [wa 1023 (r := 1) (by norm_num)] at this
    exact (abs_lt.1 this).1

/-! ## The theorem -/

/-- **`log1pmx` within one ulp** in the directed modes, on every binary64 input. -/
theorem anyFn_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) : Spec64 (anyFn.runM m) 0 := by
  rw [show anyFn.runM m = anyM m from funext (anyFn_runM m)]
  have R := P0.Gen.p0.sound
  -- an input of the special values: none of the kernels', and not tiny
  have off : ∀ x : Binary64, ¬ (Fin64 x ∧ -1 < val x ∧ val x ≠ 0) → anyM m x = P0.Gen.p0.fn.run x := by
    intro x hx
    have h1 : ¬ (0x3fa0000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 63 <
        (if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 0x43f0000000000000 else 0x3ff0000000000000)) :=
      fun h => hx (dom ⟨le_trans (by norm_num) h.1, h.2⟩)
    have h2 : ¬ (0x3bf0000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fa0000000000000) :=
      fun h => hx (dom ⟨h.1, by split_ifs <;> omega⟩)
    rw [anyM_eq, ite_eq_right h1, ite_eq_right h2]
    refine rest_eq m h1 h2 ?_
    by_contra h3
    push Not at h3
    have hw := toNatBits_lt64 x
    have fx : Fin64 x := (fin_iff_word64 x).2 (by omega)
    have := (word_cmp fx (c := 1023 * 2 ^ 52) (by norm_num)).1 (by omega)
    rw [wa 1023 (r := 1) (by norm_num)] at this
    exact hx ⟨fx, (abs_lt.1 this).1, (val_word_sign x fx).2.2.1 h3.1⟩
  refine ⟨fun x fx h1 => ?_, fun x fx h0 => ?_, fun x fx h0 => ?_, fun x fx h0 => ?_, ?_, ?_, fun x hx => ?_⟩
  · have hw := toNatBits_lt64 x
    have g5 := word_ge fx (c := 1018 * 2 ^ 52) (by norm_num)
    have c5 := (word_cmp fx (c := 1018 * 2 ^ 52) (by norm_num)).1
    have g0 := word_ge fx (c := 959 * 2 ^ 52) (by norm_num)
    have c0 := (word_cmp fx (c := 959 * 2 ^ 52) (by norm_num)).1
    have gt := word_ge fx (c := 913 * 2 ^ 52) (by norm_num)
    have ct := (word_cmp fx (c := 913 * 2 ^ 52) (by norm_num)).1
    have c2 := (word_cmp fx (c := 1087 * 2 ^ 52) (by norm_num)).1
    rw [wa 1018 (r := 1 / 32) (by norm_num)] at g5 c5
    rw [wa 959 (r := 1 / 2 ^ 64) (by norm_num)] at g0 c0
    rw [wa 913 (r := 1 / 2 ^ 110) (by norm_num)] at gt ct
    rw [wa 1087 (r := 2 ^ 64) (by norm_num)] at c2
    by_cases a1 : 0x3fa0000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 63 <
        (if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 0x43f0000000000000 else 0x3ff0000000000000)
    · rw [anyM_eq, ite_eq_left a1, zpow_zero, one_mul]
      refine farM_spec hm fx h1 (g5 (by omega)) (c2 (lt_of_lt_of_le a1.2 ?_)).le
      split_ifs <;> norm_num
    by_cases a2 : 0x3bf0000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fa0000000000000
    · rw [anyM_eq, ite_eq_right a1, ite_eq_left a2, zpow_zero, one_mul]
      exact nearM_spec hm fx (g0 (by omega)) (c5 (by omega)).le
    rw [anyM_eq, ite_eq_right a1, ite_eq_right a2]
    by_cases a3 : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0 ∨ 0x3bf0000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63
    · rw [rest_eq m a1 a2 a3]; exact R.1 x fx h1
    push Not at a3
    unfold restM
    rw [sp64_absW, show wT0.toNat = 0x3bf0000000000000 from rfl, show wT.toNat = 0x3910000000000000 from rfl,
      ite_eq_left a3.2, zpow_zero, one_mul]
    split_ifs with b1 b2
    · exact absurd (by rw [← sp64_absW, b2]; rfl : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0) a3.1
    · exact tinyM_spec hm fx (ct (by omega)).le
    · exact midM_spec hm fx (gt (by omega)) (c0 (by omega)).le
  · rw [off x fun h => h.2.2 h0]; exact R.2.1 x fx h0
  · rw [off x fun h => by linarith only [h.2.1, h0]]; exact R.2.2.1 x fx h0
  · rw [off x fun h => by linarith only [h.2.1, h0]]; exact R.2.2.2.1 x fx h0
  · rw [off _ fun h => absurd h.1 (by decide)]; exact R.2.2.2.2.1
  · rw [off _ fun h => absurd h.1 (by decide)]; exact R.2.2.2.2.2.1
  · rw [off x fun h => nan_not_fin hx h.1]; exact R.2.2.2.2.2.2 x hx

/-- `mathri_log1pmx_p0`, `anyFn` outside round-to-nearest. -/
def p0 : AltMode64 where
  F := log1pmx
  onRun g := fun | .cr => False | .p n => Spec64 g n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofLog1pmx P0.Gen.p0
  alt := anyFn
  bound := wAll
  anyMode m hm := alt64_all (P := (Spec64 · 0)) P0.Gen.p0.sound (fun _ h => anyFn_spec h) m hm
  theorem_ := "Mathri.Special.Log1pmx.F64.AnyMode.Inst.p0"

end Mathri.Special.Log1pmx.F64.AnyMode.Inst
