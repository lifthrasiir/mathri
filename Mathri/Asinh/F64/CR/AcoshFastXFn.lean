/-
The binary64 correctly rounded `acosh` with a fast path (`acoshFastFn`), and its correctness from that of
its slow path (`acoshFastFn_spec`): for `1 < x < 2^1022`, `log` of the argument of
`Mathri.Asinh.F64.CR.AcoshFastX`.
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

/-- `h + l`. -/
def acFinIR : Exp FsCtx .f64 := .add64 (v# 3) (v# 1)

/-- The program, `g` its slow path, printed as the cold function `cold`. -/
def acoshFastFn (g : Fn1D) (cold name : String) : Fn1D := fsFn acDomIR acXIR acFinIR g cold name

/-! ## Its meaning -/

private theorem acXMIR_eval {Γ : List Ty} (x : Binary64) (ρ : Env Γ) (pool : Nat → Binary32) :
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

theorem acoshFastFn_run (g : Fn1D) (cold name : String) (x : Binary64) :
    (acoshFastFn g cold name).run x = if acDom x = true then
      lfDD fsP (acX x).1 (acX x).2 (fun y => y) (g.run x) else g.run x := by
  unfold acoshFastFn
  refine fsFn_run x g cold name ?_ (acXIR_eval x _ _) ?_
  · simp only [acDomIR, Exp.evalP, Env.get]; rfl
  · intros
    simp only [acFinIR, Exp.evalP, Env.get]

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

/-- The fast path, from its slow path. -/
private theorem acFast_spec {x slow : Binary64} (hd : acDom x = true)
    (hs : Fin64 slow ∧ val slow = Model.roundAt fmt (Real.arcosh (val x))) :
    Fin64 (lfDD fsP (acX x).1 (acX x).2 (fun y => y) slow) ∧
      val (lfDD fsP (acX x).1 (acX x).2 (fun y => y) slow) =
        Model.roundAt fmt (Real.arcosh (val x)) := by
  obtain ⟨hx, h1, hbig⟩ := acDom_spec hd
  have hA := acX_spec hx h1 hbig
  have hZ : Real.log (val x + √(val x * val x - 1)) = Real.arcosh (val x) := by
    rw [Real.arcosh, sq]
  have hY := arcosh_ge h1
  have hZ0 : 0 < val x + √(val x * val x - 1) := by
    have := Real.sqrt_nonneg (val x * val x - 1); linarith only [this, h1]
  refine fsDD_of hA hZ0 (by rw [hZ]; exact le_trans (by linarith only [hY]) (le_abs_self _))
    (fun y fy vy => ?_) hs
  rw [hZ] at vy
  exact ⟨fy, vy⟩

/-- **`acosh_cr` with its fast path is correctly rounded**, around a slow path that is. -/
theorem acoshFastFn_spec {g : Fn1D} (hg : AcoshSpec64CR g.run) (cold name : String) :
    AcoshSpec64CR (acoshFastFn g cold name).run := by
  have hr := acoshFastFn_run g cold name
  obtain ⟨hs, e1, e2⟩ := hg
  have off : ∀ x, ¬ acDom x = true → (acoshFastFn g cold name).run x = g.run x := fun x h => by
    rw [hr, ite_eq_right h]
  refine ⟨fun x hx h1 => ?_, ?_, fun x hx hi => ?_⟩
  · by_cases hd : acDom x = true
    · rw [hr, ite_eq_left hd]; exact acFast_spec hd (hs x hx h1)
    · rw [off x hd]; exact hs x hx h1
  · rw [off _ (by decide +kernel)]; exact e1
  · rw [off x (fun h => hx ⟨(acDom_spec h).1, le_trans (by norm_num) (acDom_spec h).2.1⟩)]
    exact e2 x hx hi

end Mathri.Asinh
