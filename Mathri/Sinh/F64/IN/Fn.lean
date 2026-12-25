/-
The shell of the binary64 `sinh_in`, `cosh_in` and `tanh_in`, on `a = |x|`:

    |x| < tiny        → the program `tiny` (a pair, no axiom)
    tiny ≤ |x| < big  → z = RZ(f a) from the fast path when its test passes, else the cold
                        accurate path on the word of `a`
    big ≤ |x| < ∞     → z = the constant `bigC` (the largest finite binary64, or `1 - 2^-53`)
    then              → endsSF(±z, bits(±z)) with the sign of `x` for an odd `f`
    ±∞                → the program `inf`;   NaN → [NaN, NaN]

`hypInIRG_main`: on a finite `x` past `tiny`, the ends enclose `f x` strictly, for a fast path that
returns a non-finite value or a strict truncation of `f a` (`Mathri.F64.TruncOK`), an accurate path
that returns a strict truncation, and a `bigC` that is one past `big`.
-/
module

public import Mathri.F64.EndsSIR
public import Mathri.F64.EndsZ
public import Mathri.IR
public import Mathri.IR.Lin
import Mathri.F64.Abs
import Mathri.F64.Bits
import Mathri.F64.Sign
import Mathri.F64.Interval

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.IR FloatLib.Floats Formats.BinaryInterchange

/-- A fast path program on `[a, ax, ux, x]` computes `F a`. -/
def HypFastIR (fast : Exp [.f64, .u64, .u64, .f64] .f64) (F : Binary64 → Binary64) : Prop :=
  ∀ (a : Binary64) (ρ : Env [.u64, .u64, .f64]),
    fast.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) = F a

/-- `[NaN, NaN]`. -/
def nanPairIR {Γ : List Ty} : Exp Γ (.tup [.f64, .f64]) :=
  .tcons (.ofBits64 (.word 0x7ff8000000000000#64)) (.tcons (.ofBits64 (.word 0x7ff8000000000000#64)) .tnil)

/-- The whole program; `odd` negates `z` for a negative `x`. -/
def hypInIRG (odd : Bool) (tinyW bigW bigC : BitVec 64)
    (tiny inf : Exp [.u64, .u64, .f64] (.tup [.f64, .f64]))
    (fast : Exp [.f64, .u64, .u64, .f64] .f64)
    (acc : Exp [.u64, .f64, .f64, .u64, .u64, .f64] .f64) : Exp [.f64] (.tup [.f64, .f64]) :=
  .note (.rem "Interval version: two doubles enclosing f(x). ux = bits of x, ax = bits of |x|.") <|
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
    -- [ax, ux, x]
    (.ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
      (.note (.rem "tiny |x|: known ends; else z = f(|x|) toward zero, then the ends") <|
      .ite (.ult (v# 0) (.word tinyW)) tiny
        (.let_ "z"
          (.ite (.ult (v# 0) (.word bigW))
            (.let_ "a" (.ofBits64 (v# 0))
              -- [a, ax, ux, x]
              (.note (.rem "fast path; non-finite means undecided: accurate path") <|
              .let_ "y" fast
                -- [y, a, ax, ux, x]
                (.ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))
                    (.word 0x7ff0000000000000#64))
                  (v# 0)
                  (.let_ "axw" (v# 2) acc))))
            (.ofBits64 (.word bigC)))
          -- [za, ax, ux, x]
          (.note (.rem "restore the sign for an odd f, then the ends of the interval around za") <|
          .let_ "za" (if odd then .ite (.ult (v# 2) (.word 0x8000000000000000#64)) (v# 0) (.neg64 (v# 0))
              else v# 0)
            (.let_ "uz" (.bits64 (v# 0)) endsSIR))))
      (.ite (.ult (v# 0) (.word 0x7ff0000000000001#64)) inf nanPairIR)))

/-- The function. -/
def hypInFnG (name : String) (odd : Bool) (tinyW bigW bigC : BitVec 64)
    (tiny inf : Exp [.u64, .u64, .f64] (.tup [.f64, .f64]))
    (fast : Exp [.f64, .u64, .u64, .f64] .f64)
    (acc : Exp [.u64, .f64, .f64, .u64, .u64, .f64] .f64) : Fn1DI :=
  ⟨name, hypInIRG odd tinyW bigW bigC tiny inf fast acc⟩

/-- The sign-adjusted `z`. -/
def hypSgn (odd : Bool) (ux : BitVec 64) (z : Binary64) : Binary64 :=
  if odd then (if ux.toNat < (0x8000000000000000#64).toNat then z else -z) else z

set_option maxRecDepth 10000 in
/-- **The run**, for a fast path that computes `F`. -/
theorem hypInFnG_run {odd : Bool} {tinyW bigW bigC : BitVec 64}
    {tiny inf : Exp [.u64, .u64, .f64] (.tup [.f64, .f64])}
    {fast : Exp [.f64, .u64, .u64, .f64] .f64} {F : Binary64 → Binary64} (hf : HypFastIR fast F)
    {acc : Exp [.u64, .f64, .f64, .u64, .u64, .f64] .f64} (name : String) (x : Binary64) :
    (hypInFnG name odd tinyW bigW bigC tiny inf fast acc).run x =
      let ux := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
      let ax := ux &&& 0x7fffffffffffffff#64
      let ρ : Env [.u64, .u64, .f64] := .cons ax (.cons ux (.cons x .nil))
      if ax.toNat < (0x7ff0000000000000#64).toNat then
        if ax.toNat < tinyW.toNat then
          ((tiny.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ).1,
            (tiny.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ).2.1)
        else
          let a : Binary64 := ExecFloat.Binary.ofNatBits ax.toNat
          let za := if ax.toNat < bigW.toNat then
              (if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (F a)) &&& 0x7fffffffffffffff#64).toNat <
                  (0x7ff0000000000000#64).toNat then F a
                else acc.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons ax (.cons (F a) (.cons a ρ))))
            else ExecFloat.Binary.ofNatBits bigC.toNat
          endsSF (hypSgn odd ux za) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (hypSgn odd ux za)))
      else if ax.toNat < (0x7ff0000000000001#64).toNat then
        ((inf.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ).1,
          (inf.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ).2.1)
      else (ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat,
        ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat) := by
  unfold hypInFnG Fn1DI.run Exp.eval hypInIRG hypSgn
  cases odd <;>
  · simp only [Exp.evalP, Env.get, decide_eq_true_eq, endsSIR_eval, nanPairIR, Bool.false_eq_true,
      ↓reduceIte]
    rw [hf]
    split_ifs <;> rfl

set_option maxRecDepth 10000 in
/-- **The main case**: on a finite `x` past `tiny`, the ends enclose `f x` strictly. -/
theorem hypInFnG_main {odd : Bool} {tinyW bigW bigC : BitVec 64}
    {tiny inf : Exp [.u64, .u64, .f64] (.tup [.f64, .f64])}
    {fast : Exp [.f64, .u64, .u64, .f64] .f64} {F : Binary64 → Binary64} (hf : HypFastIR fast F)
    {acc : Exp [.u64, .f64, .f64, .u64, .u64, .f64] .f64} {f : ℝ → ℝ}
    (hodd : ∀ t, f (-t) = if odd then -f t else f t)
    (hF : ∀ a : Binary64, Fin64 a → ExecFloat.Binary.toNatBits a < 2 ^ 63 →
      tinyW.toNat ≤ ExecFloat.Binary.toNatBits a → ExecFloat.Binary.toNatBits a < bigW.toNat →
      ¬ Fin64 (F a) ∨ TruncOK (F a) (f (val a)))
    (hacc : ∀ (ρ : Env [.u64, .f64, .f64, .u64, .u64, .f64]) (a : Binary64),
      ρ.word 0 = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a) → Fin64 a →
      ExecFloat.Binary.toNatBits a < 2 ^ 63 →
      tinyW.toNat ≤ ExecFloat.Binary.toNatBits a → ExecFloat.Binary.toNatBits a < bigW.toNat →
      TruncOK (acc.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) (f (val a)))
    (hbig : ∀ a : Binary64, Fin64 a → ExecFloat.Binary.toNatBits a < 2 ^ 63 →
      bigW.toNat ≤ ExecFloat.Binary.toNatBits a →
      TruncOK (ExecFloat.Binary.ofNatBits bigC.toNat) (f (val a)))
    (name : String) {x : Binary64} (hx : Fin64 x)
    (ht : tinyW.toNat ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    EnclX ((hypInFnG name odd tinyW bigW bigC tiny inf fast acc).run x).1
      ((hypInFnG name odd tinyW bigW bigC tiny inf fast acc).run x).2 (f (val x)) := by
  have hax : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    rw [and_mask, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by norm_num)]
  have hux : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (toNatBits_lt64 x)
  have hfw := (fin_iff_word64 x).1 hx
  have hf1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2047 * 2 ^ 52 := by
    have := toNatBits_lt64 x; omega
  rw [hypInFnG_run hf]
  simp only
  rw [hax, show (0x7ff0000000000000#64).toNat = 2047 * 2 ^ 52 from rfl]
  simp only [hf1, ↓reduceIte, not_lt.2 ht]
  -- `a = |x|`
  set W := ExecFloat.Binary.toNatBits x % 2 ^ 63 with hWd
  have hW63 : W < 2 ^ 63 := Nat.mod_lt _ (by norm_num)
  have ea : (ExecFloat.Binary.ofNatBits W : Binary64) = ExecFloat.Binary.abs x := (abs_eq_word x).symm
  have fa : Fin64 (ExecFloat.Binary.ofNatBits W : Binary64) := by rw [ea]; exact abs_fin hx
  have va : val (ExecFloat.Binary.ofNatBits W : Binary64) = |val x| := by rw [ea]; exact val_abs hx
  have wa : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits W : Binary64) = W := by
    rw [ea]; exact toNatBits_abs64 x
  set a : Binary64 := ExecFloat.Binary.ofNatBits W with had
  -- `za` truncates `f |x|`
  have hza : TruncOK (if W < bigW.toNat then
      (if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (F a)) &&& 0x7fffffffffffffff#64).toNat <
          2047 * 2 ^ 52 then F a
        else acc.evalP (fun w => ExecFloat.Binary.ofNatBits w)
          (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64)
            (.cons (F a) (.cons a (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&&
              0x7fffffffffffffff#64) (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))
                (.cons x .nil)))))))
      else ExecFloat.Binary.ofNatBits bigC.toNat) (f |val x|) := by
    rw [← va]
    split_ifs with hb hy
    · rcases hF a fa (by rw [wa]; exact hW63) (by rw [wa]; exact ht) (by rw [wa]; exact hb) with h | h
      · exfalso; apply h
        refine (fin_iff_word64 _).2 ?_
        rw [and_mask, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by norm_num)] at hy
        have := toNatBits_lt64 (F a); omega
      · exact h
    · refine hacc _ a ?_ fa (by rw [wa]; exact hW63) (by rw [wa]; exact ht) (by rw [wa]; exact hb)
      rw [Lin.word_cons_zero]
      apply BitVec.eq_of_toNat_eq
      rw [hax, wa, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    · exact hbig a fa (by rw [wa]; exact hW63) (by rw [wa]; exact not_lt.1 hb)
  generalize (if W < bigW.toNat then _ else _ : Binary64) = za at hza ⊢
  refine enclX_trunc ?_
  have hsx := val_word_sign x hx
  unfold hypSgn
  cases odd
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · rwa [abs_of_nonneg (hsx.1 hs)] at hza
    · rw [abs_of_nonpos (hsx.2.1 (by omega)), hodd] at hza
      simpa using hza
  · simp only [↓reduceIte]
    rw [hux, show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl]
    by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · simp only [hs, ↓reduceIte]
      rwa [abs_of_nonneg (hsx.1 hs)] at hza
    · simp only [hs, ↓reduceIte]
      rw [abs_of_nonpos (hsx.2.1 (by omega)), hodd] at hza
      simp only [↓reduceIte] at hza
      have := truncOK_neg hza
      rwa [neg_neg] at this

end Mathri.Sinh
