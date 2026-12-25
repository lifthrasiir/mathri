/-
The binary64 correctly rounded `asinh` with a fast path (`asinhFastFn`), and its correctness from that of
its slow path (`asinhFastFn_spec`): for `2^-26 ≤ |x| < 2^1000`, `log` of the argument of
`Mathri.Asinh.F64.CR.FastX` at `|x|`, with the sign of `x`.
-/
module

public import Mathri.Asinh.F64.CR.FastProg
public import Mathri.Asinh.F64.CR.FastX
public import Mathri.Asinh.Spec
public import Mathri.F64.Word
import Mathri.Asinh.F64.CR.Spec
import Mathri.Asinh.F64.Core

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The program -/

/-- `2^-26 ≤ |x| < 2^1000`, by the word. -/
def asDomIR : Exp [.f64] .bool :=
  .ult (.isub (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0x3e50000000000000#64))
    (.word 0x4020000000000000#64)

/-- `r + rl = √(sh + sl)`, on `[sl, sh, …]`: binds `rl` and `r`. -/
def fsSqrtIR {Γ : List Ty} {t : Ty} (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) t) :
    Exp (.f64 :: .f64 :: Γ) t :=
  -- r: [sl, sh, …]
  .note (.rem "r + rl ~= sqrt(sh + sl): r = sqrt(sh), rl = (sh - r^2 + sl)/(2r), a Newton step") <|
  .let_ "r" (.sqrt64 (v# 1))
  -- rl: [r, sl, sh, …]
  (.let_ "rl" (.mul64 (.add64 (.fma64 (.neg64 (v# 0)) (v# 0) (v# 2)) (v# 1)) (.div64 (.f64 wHalfFs) (v# 0)))
    body)

/-- `(T, X)`, on `[a, …]`, `a = |x|`. -/
def asXIR {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "(T, X) with X + T ~= a + sqrt(1 + a^2), so that asinh(a) = log(X + T), for a = \
      |x|") <|
  .ite (.expect (.lt64 (v# 0) (.f64 wP25)) true)
    -- p: [a, …]
    (.note (.rem "a < 2^25: sh + sl ~= 1 + a^2, sl from the rounding errors of the sum and of \
        a*a") <|
    .let_ "p" (.mul64 (v# 0) (v# 0))
    -- sh: [p, a, …]
    (.let_ "sh" (.add64 (.f64 wOne64) (v# 0))
    -- sl: [sh, p, a, …]
    (.let_ "sl" (.add64 (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wOne64))) (.fma64 (v# 2) (v# 2) (.neg64 (v# 1))))
    (fsSqrtIR
      -- X: [rl, r, sl, sh, p, a, …]
      (.note (.rem "X + T ~= a + (r + rl): X = r + a, T its rounding error plus rl") <|
      .let_ "X" (.add64 (v# 1) (v# 5))
      -- [X, rl, r, sl, sh, p, a, …]
      (.tcons (.add64 (.sub64 (v# 6) (.sub64 (v# 0) (v# 2))) (v# 1)) (.tcons (v# 0) .tnil)))))))
    (.note (.rem "a >= 2^25: X = 2a and T = 0.5/a, as a + sqrt(1 + a^2) = 2a + 1/(2a) + ...") <|
    .tcons (.div64 (.f64 wHalfFs) (v# 0)) (.tcons (.add64 (v# 0) (v# 0)) .tnil))

/-- `(T, X)`, on `x`. -/
def asArgIR : Exp [.f64] (.tup [.f64, .f64]) :=
  .note (.rem "Fast path of asinh for 2^-26 <= |x| < 2^1000: log of a double-double, a \
      rounding\ntest, and the slow path where the test fails") <|
  .let_ "a" (.ofBits64 (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))) asXIR

/-- `h + l` with the sign of `x`. -/
def asFinIR : Exp FsCtx .f64 :=
  .ofBits64 (.xor (.bits64 (.add64 (v# 3) (v# 1))) (.and (.bits64 (v# 19)) (.word 0x8000000000000000#64)))

/-- The program, `g` its slow path, printed as the cold function `cold`. -/
def asinhFastFn (g : Fn1D) (cold name : String) : Fn1D := fsFn asDomIR asArgIR asFinIR g cold name

/-! ## Its meaning -/

/-- `|x|`. -/
def asAbs (x : Binary64) : Binary64 := lfAbs x

private theorem asXIR_eval {Γ : List Ty} (a : Binary64) (ρ : Env Γ) (pool : Nat → Binary32) :
    asXIR.evalP pool (.cons a ρ) = ((asX a).2, (asX a).1, ()) := by
  unfold asXIR fsSqrtIR asX
  by_cases hc : a < d64 wP25
  · simp only [Exp.evalP, Env.get, decide_eq_true_eq, hc, ↓reduceIte]; rfl
  · simp only [Exp.evalP, Env.get, decide_eq_true_eq, hc, ↓reduceIte]

private theorem asArgIR_eval (x : Binary64) :
    asArgIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      ((asX (asAbs x)).2, (asX (asAbs x)).1, ()) := asXIR_eval (asAbs x) _ _

/-- The test on the word of `x`. -/
def asDom (x : Binary64) : Bool :=
  decide (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) -
    0x3e50000000000000#64).toNat < (0x4020000000000000#64).toNat)

theorem asinhFastFn_run (g : Fn1D) (cold name : String) (x : Binary64) :
    (asinhFastFn g cold name).run x = if asDom x = true then
      lfDD fsP (asX (asAbs x)).1 (asX (asAbs x)).2 (fun y => a64Sgn y x) (g.run x) else g.run x := by
  unfold asinhFastFn
  refine fsFn_run x g cold name ?_ (asArgIR_eval x) ?_
  · simp only [asDomIR, Exp.evalP, Env.get]; rfl
  · intros
    simp only [asFinIR, Exp.evalP, Env.get]; rfl

private theorem wa_1000 : wordAbs 0x7e70000000000000 = 2 ^ (1000 : ℤ) := by unfold wordAbs; norm_num
private theorem wa_m26 : wordAbs 0x3e50000000000000 = 1 / 2 ^ 26 := by unfold wordAbs; norm_num

/-- What the test says. -/
private theorem asDom_spec {x : Binary64} (h : asDom x = true) :
    Fin64 x ∧ 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧ 1 / 2 ^ 26 ≤ |val x| ∧
      |val x| ≤ 2 ^ (1000 : ℤ) := by
  have h1 := of_decide_eq_true h
  have hw := toNatBits_lt64 x
  have ha : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
      show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [BitVec.toNat_sub, ha, show (0x3e50000000000000#64).toNat = 0x3e50000000000000 from rfl,
    show (0x4020000000000000#64).toNat = 0x4020000000000000 from rfl] at h1
  have h3 : 0x3e50000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7e70000000000000 := by omega
  have hf : Fin64 x := (fin_iff_word64 x).2 (by omega)
  have c26 := word_cmp hf (c := 0x3e50000000000000) (by norm_num)
  have c1 := word_cmp hf (c := 0x7e70000000000000) (by norm_num)
  rw [wa_m26] at c26; rw [wa_1000] at c1
  refine ⟨hf, by omega, ?_, (c1.1 h3.2).le⟩
  rcases Nat.lt_or_eq_of_le h3.1 with h | h
  · exact (c26.2.2 h).le
  · exact (c26.2.1 h.symm).ge

/-- The fast path, from its slow path. -/
private theorem asFast_spec {x slow : Binary64} (hd : asDom x = true)
    (hs : Fin64 slow ∧ val slow = Model.roundAt fmt (Real.arsinh (val x))) :
    Fin64 (lfDD fsP (asX (asAbs x)).1 (asX (asAbs x)).2 (fun y => a64Sgn y x) slow) ∧
      val (lfDD fsP (asX (asAbs x)).1 (asX (asAbs x)).2 (fun y => a64Sgn y x) slow) =
        Model.roundAt fmt (Real.arsinh (val x)) := by
  obtain ⟨hx, hn, h26, hbig⟩ := asDom_spec hd
  obtain ⟨fa, va⟩ := lfAbs_spec hx
  replace va : val (asAbs x) = |val x| := va
  replace fa : Fin64 (asAbs x) := fa
  generalize asAbs x = a at fa va
  rw [← va] at h26 hbig
  have hA := asX_spec fa h26 hbig
  have hZ : Real.log (val a + √(1 + val a * val a)) = Real.arsinh (val a) := by
    rw [Real.arsinh, sq]
  have hY := arsinh_ge h26
  have hZ0 : 0 < val a + √(1 + val a * val a) := by
    have := Real.sqrt_nonneg (1 + val a * val a); linarith only [this, h26]
  refine fsDD_of hA hZ0 (by rw [hZ]; exact hY.trans (le_abs_self _)) (fun y fy vy => ?_) hs
  rw [hZ, va, (sp64_abs hx hn).2.2.2] at vy
  exact as_odd_cr Real.arsinh_neg hx hn fy vy

/-- **`asinh_cr` with its fast path is correctly rounded**, around a slow path that is. -/
theorem asinhFastFn_spec {g : Fn1D} (hg : AsinhSpec64CR g.run) (cold name : String) :
    AsinhSpec64CR (asinhFastFn g cold name).run := by
  have hr := asinhFastFn_run g cold name
  obtain ⟨hs, e1, e2, e3, e4⟩ := hg
  have off : ∀ x, ¬ asDom x = true → (asinhFastFn g cold name).run x = g.run x := fun x h => by
    rw [hr, ite_eq_right h]
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · by_cases hd : asDom x = true
    · rw [hr, ite_eq_left hd]; exact asFast_spec hd (hs x hx)
    · rw [off x hd]; exact hs x hx
  · rw [off _ (by decide +kernel)]; exact e1
  · rw [off _ (by decide +kernel)]; exact e2
  · rw [off x (fun h => by
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans (asDom_spec h).1))]
    exact e3 x hx
  · rw [off x (fun h => by
      have := (asDom_spec h).2.2.1; rw [h0, abs_zero] at this; norm_num at this)]
    exact e4 x hx h0

end Mathri.Asinh
