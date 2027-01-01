/-
The binary64 `sinh`, `cosh` and `tanh` of the directed modes on every input, infinities and NaN included,
with no change of the mode (`Mathri.Sinh.fullFn`):

    S ≤ |x| < H                 the program `near`
    |x| < S, B ≤ |x| < ∞        a trivial result, by selects: x or 1, ±∞ or ±1
    otherwise                   `far`: a whole program without FMA, or the infinities and NaN

Over all magnitudes a tiny `x` is as likely as a huge one, and the rest is rare, so no branch that is taken
often is hard to predict. `near` is any program that is faithful from `S` to `H` (`SinhNear`, `CoshNear`,
`TanhNear`).
-/
module

public import Mathri.F64.Quick
public import Mathri.Sinh.F64.Quick
public import Mathri.IR.Cold
public import Mathri.Sinh.Promise
public import Mathri.Promise.Alt64
public import Mathri.Sinh.F64.AnyMode.NoFma.SinhFn
public import Mathri.Exp2.F64.AnyMode.Data
import Mathri.Sinh.F64.AnyMode.NoFma.Inst
import Mathri.Sinh.F64.AnyMode.NoFma.SinhSpec
import Mathri.Expm1.F64.AnyMode.NoFma.Spec
import Mathri.Sinh.F64.TanhSpec
import Mathri.F64.Bits
import Mathri.F64.Class
import Mathri.F64.Interval
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Word
import Mathri.Real.Sinh
import Mathri.Real.Tanh
import Mathri.Sinh.F64.IN.Tiny

@[expose] public section

namespace Mathri.Sinh

set_option exponentiation.threshold 2000

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## The shell -/

/-- `near` on `S ≤ |x| < H`, `val` on `|x| < S` and `B ≤ |x| < ∞`, else `far`. -/
def fullFn (S H B : ℕ) (val : Exp [.f64] .f64) (near far : Fn1D) (farName name : String) : Fn1D :=
  ⟨name, .ite (.expect (rangeE S H) true) near.body
    (.ite (.expect (quickCond S B) true) val (far.cold farName (v# 0)))⟩

/-- The word of `|x|`, as a number. -/
abbrev aw (x : Binary64) : ℕ := ExecFloat.Binary.toNatBits x % 2 ^ 63

theorem fin_of_aw {x : Binary64} (h : aw x < 0x7ff0000000000000) : Fin64 x := by
  unfold aw at h
  have hw := toNatBits_lt64 x
  exact (fin_iff_word64 x).2 (by omega)

/-- `quickCond` holds of every finite `x` out of `[S, B)`. -/
theorem quickCond_of (m : Mode) (pool : ℕ → Binary32) {S B : ℕ} (hSB : S < B) (hB : B < 0x7ff0000000000000)
    {x : Binary64} (h : aw x < S ∨ B ≤ aw x) (hx : aw x < 0x7ff0000000000000) :
    (quickCond S B).evalM m pool (.cons x .nil) = true := by
  have ha := axE_toNat m pool x
  have h1 : ¬ (axE.evalM m pool (.cons x .nil) - BitVec.ofNat 64 S).toNat < (BitVec.ofNat 64 (B - S)).toNat := by
    rw [BitVec.toNat_sub, ha, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : S < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : B - S < 2 ^ 64)]
    unfold aw at h hx
    omega
  have h2 : (axE.evalM m pool (.cons x .nil)).toNat < (0x7ff0000000000000#64).toNat := by rw [ha]; exact hx
  unfold quickCond
  simp only [Exp.evalM, h1, h2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- What `fullFn` returns. -/
theorem fullFn_cases {S H B : ℕ} {val : Exp [.f64] .f64} {near far : Fn1D} {farName name : String}
    (hS : 2 ^ 52 ≤ S) (hSH : S < H) (hH : H < 2 ^ 63) (hSB : S < B) (hB : B < 0x7ff0000000000000)
    (m : Mode) (x : Binary64) :
    (S ≤ aw x ∧ aw x < H ∧ (fullFn S H B val near far farName name).runM m x = near.runM m x) ∨
    (Fin64 x ∧ (aw x < S ∨ B ≤ aw x) ∧ (fullFn S H B val near far farName name).runM m x =
      val.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)) ∨
    (((H ≤ aw x ∧ aw x < B) ∨ 0x7ff0000000000000 ≤ aw x) ∧
      (fullFn S H B val near far farName name).runM m x = far.runM m x) := by
  unfold fullFn Fn1D.runM Fn1D.cold
  simp only [Exp.evalM]
  by_cases h1 : (rangeE S H).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = true
  · obtain ⟨a, b⟩ := (rangeE_iff m _ x hSH hH).1 h1
    exact .inl ⟨a, b, ite_eq_left h1⟩
  by_cases h2 : (quickCond S B).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = true
  · obtain ⟨hx, h⟩ := quickCond_spec hS hSB hB h2
    refine .inr (.inl ⟨hx, h.imp And.left And.left, (ite_eq_right h1).trans (ite_eq_left h2)⟩)
  · refine .inr (.inr ⟨?_, (ite_eq_right h1).trans (ite_eq_right h2)⟩)
    have a : ¬ (S ≤ aw x ∧ aw x < H) := mt (rangeE_iff m _ x hSH hH).2 h1
    have b := fun u v => h2 (quickCond_of m _ hSB hB (x := x) u v)
    by_contra c
    exact b (by omega) (by omega)

/-- `name` runs `g` in every directed mode on every input (`wEvery64`): the promise of `g` there and that of `f`
in round-to-nearest are all there is to prove. -/
theorem runAlt64_every {f g : Fn1D} {P : (Binary64 → Binary64) → Prop} (hf : P f.run)
    (hg : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → P (g.runM m)) (m : Mode) (hm : m.InC) :
    P (f.runAlt64 g wEvery64 m) := by
  rcases hm with rfl | hm
  · rwa [show f.runAlt64 g wEvery64 .nearest = f.run from
      funext fun x => ite_eq_right fun h => h.1 rfl]
  · have hn : m ≠ .nearest := by rcases hm with rfl | rfl | rfl <;> decide
    rw [show f.runAlt64 g wEvery64 m = g.runM m from funext fun x => ite_eq_left ⟨hn, by
      unfold alt64Cond
      rw [word64_abs_toNat, show wEvery64.toNat = 0xffffffffffffffff from rfl]
      have := Nat.mod_lt (ExecFloat.Binary.toNatBits x) (show 0 < 2 ^ 63 by norm_num)
      omega⟩]
    exact hg m hm

theorem one_ulp (v : ℝ) : (2 : ℝ) ^ (0 : ℤ) * ulp v = ulp v := by rw [zpow_zero, one_mul]

theorem nan_not_fin {x : Binary64} (h : ExecFloat.Binary.isNaN x = true) : ¬ Fin64 x := fun h' => by
  have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) h
  exact Bool.false_ne_true (this.symm.trans h')

/-- `x` is finite, or the word of `|x|` is not below that of `∞`. -/
def finE : Exp [.f64] .bool := .ult axE (.word 0x7ff0000000000000#64)

theorem finE_iff (m : Mode) (pool : ℕ → Binary32) (x : Binary64) :
    finE.evalM m pool (.cons x .nil) = true ↔ Fin64 x := by
  have h := axE_toNat m pool x
  refine decide_eq_true_iff.trans ?_
  change BitVec.toNat (axE.evalM m pool (.cons x .nil)) < (0x7ff0000000000000#64).toNat ↔ _
  rw [h, show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]
  have hw := toNatBits_lt64 x
  exact ⟨fun h => (fin_iff_word64 x).2 (by omega), fun h => by
    have := (fin_iff_word64 x).1 h
    omega⟩

/-- `f` on the finite `x`, `e` on the others. -/
def orFn (f : Fn1D) (e : Exp [.f64] .f64) (name : String) : Fn1D := ⟨name, .ite finE f.body e⟩

theorem orFn_fin (f : Fn1D) (e : Exp [.f64] .f64) (name : String) (m : Mode) {x : Binary64}
    (hx : Fin64 x) : (orFn f e name).runM m x = f.runM m x := by
  unfold orFn Fn1D.runM
  simp only [Exp.evalM]
  exact ite_eq_left ((finE_iff m _ x).2 hx)

theorem orFn_not (f : Fn1D) (e : Exp [.f64] .f64) (name : String) (m : Mode) {x : Binary64}
    (hx : ¬ Fin64 x) : (orFn f e name).runM m x =
      e.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) := by
  unfold orFn Fn1D.runM
  simp only [Exp.evalM]
  exact ite_eq_right (mt (finE_iff m _ x).1 hx)

/-! ## The trivial results -/

/-- The sign bit of `x`. -/
def sgE : Exp [.f64] .u64 := .and (.bits64 (v# 0)) (.word 0x8000000000000000#64)

/-- `x` below `S`, `±w` from there on. -/
def oddVal (S : ℕ) (w : BitVec 64) : Exp [.f64] .f64 :=
  .ofBits64 (.ite (smallE S) (.bits64 (v# 0)) (.or sgE (.word w)))

/-- The value of `sinh`, with its flags: underflow of a subnormal `x`, overflow of a huge one. -/
def sinhValD : Exp [.f64] .f64 :=
  .flag .underflow (v# 0) <|
    .flag .overflow (.ite (smallE wSinhTinyQ) (.f64 0x3ff0000000000000) (.f64 wMaxQ)) <|
      oddVal wSinhTinyQ 0x7ff0000000000000#64

/-- The value of `cosh`. -/
def coshValD : Exp [.f64] .f64 :=
  .flag .overflow (.ite (smallE wSinhTinyQ) (.f64 0x3ff0000000000000) (.f64 wMaxQ)) <|
    .ofBits64 (.ite (smallE wSinhTinyQ) (.word 0x3ff0000000000000#64) (.word 0x7ff0000000000000#64))

/-- The value of `tanh`. -/
def tanhValD : Exp [.f64] .f64 :=
  .flag .underflow (v# 0) <| oddVal wTanhTinyQ 0x3ff0000000000000#64

theorem oddVal_small {m : Mode} {pool : ℕ → Binary32} {S : ℕ} {w : BitVec 64} {x : Binary64}
    (hS : S < 2 ^ 63) (h : aw x < S) : (oddVal S w).evalM m pool (.cons x .nil) = x := by
  have e : (oddVal S w).evalM m pool (.cons x .nil) =
      ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat :=
    congrArg (fun b : BitVec 64 => (ExecFloat.Binary.ofNatBits b.toNat : Binary64))
      (ite_eq_left ((smallE_iff m pool x hS).2 h))
  rw [e, word64_toNat, ExecFloat.Binary.ofNatBits_toNatBits]

theorem oddVal_big {m : Mode} {pool : ℕ → Binary32} {S : ℕ} {w : BitVec 64} {x : Binary64}
    (hS : S < 2 ^ 63) (h : ¬ aw x < S) : (oddVal S w).evalM m pool (.cons x .nil) =
      if ExecFloat.Binary.toNatBits x < 2 ^ 63 then ExecFloat.Binary.ofNatBits w.toNat
      else ExecFloat.Binary.ofNatBits (0x8000000000000000#64 ||| w).toNat := by
  have hs : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x8000000000000000#64 =
      if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 0#64 else 0x8000000000000000#64 := by
    have hw := toNatBits_lt64 x
    refine BitVec.eq_of_toNat_eq ?_
    rw [BitVec.toNat_and, word64_toNat, show (0x8000000000000000#64 : BitVec 64).toNat = 2 ^ 63 from rfl,
      Nat.and_two_pow, Nat.toNat_testBit]
    split_ifs with hp
    · rw [show (0#64 : BitVec 64).toNat = 0 from rfl]; omega
    · rw [show (0x8000000000000000#64 : BitVec 64).toNat = 2 ^ 63 from rfl]; omega
  have e : (oddVal S w).evalM m pool (.cons x .nil) =
      ExecFloat.Binary.ofNatBits ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&&
        0x8000000000000000#64) ||| w).toNat :=
    congrArg (fun b : BitVec 64 => (ExecFloat.Binary.ofNatBits b.toNat : Binary64))
      (ite_eq_right (mt (smallE_iff m pool x hS).1 h))
  rw [e, hs]
  split_ifs
  · rw [BitVec.zero_or]
  · rfl

theorem w_inf : (ExecFloat.Binary.ofNatBits (0x7ff0000000000000#64 : BitVec 64).toNat : Binary64) = inf64 := by
  decide +kernel

end Mathri.Sinh
