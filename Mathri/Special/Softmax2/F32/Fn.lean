/-
The program of `softmax2f`: `1/(1 + e^(y - x))` in binary64, rounded once to binary32.

    d = RN(y - x), clamped to [-200, 200]: beyond, the result is within 2^-200 of 0 or 1
    R = 1/(1 + exp(d))                     exp within 2 ulp

around the special inputs. `sm2Shell` and `sm2Ker` are the model, `sm2IR` the program.
-/
module

public import Mathri.Special.Softmax2.Spec
public import Mathri.Special.F32.Pair
public import Mathri.F64.Cvt

@[expose] public section

namespace Mathri.Special.Softmax2.F32

open Mathri.IR Mathri.F32 Mathri.F32.Pair FloatLib.Floats
open Mathri.F64 (extF rndF d64 wOne64)

/-- The words of `200` and `-200`. -/
def w200 : Nat := 0x4069000000000000
def wm200 : Nat := 0xc069000000000000

/-! ## The model -/

/-- `d` clamped to `[-200, 200]`. -/
def clamp (d : Binary64) : Binary64 :=
  let c := if decide (d64 w200 < d) then d64 w200 else d
  if decide (c < d64 wm200) then d64 wm200 else c

/-- `1/(1 + e(y - x))` in binary64. -/
def sm2Z (e : Binary64 → Binary64) (x y : Binary32) : Binary64 :=
  d64 wOne64 / (d64 wOne64 + e (clamp (extF y - extF x)))

/-- The special inputs, around a kernel on the finite pairs. -/
def sm2Shell (ker : Binary32 → Binary32 → Binary32) (x y : Binary32) : Binary32 :=
  if decide (((wAbs x + 0x800000#32) ||| (wAbs y + 0x800000#32)).toNat < (0x80000000#32).toNat) then
    ker x y
  else if decide ((0x7f800000#32).toNat < (wAbs x).toNat) then
    ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat
  else if decide ((0x7f800000#32).toNat < (wAbs y).toNat) then
    ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat
  else if decide (wd x = wd y) then ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat
  else if decide (wd x = 0x7f800000#32) then ExecFloat.Binary.ofNatBits (0x3f800000#32).toNat
  else if decide (wd y = 0xff800000#32) then ExecFloat.Binary.ofNatBits (0x3f800000#32).toNat
  else ExecFloat.Binary.ofNatBits (0#32).toNat

/-! ## The program -/

/-- The kernel on `[y, x]`, calling `exp`, the body of a binary64 `exp`. `sfx` ends the names of the C
functions that depend on it. -/
def sm2KerIR (sfx : String) (exp : Exp [.f64] .f64) : Exp [.f32, .f32] .f32 :=
  -- d: [d, y, x]
  .let_ "d" (.sub64 (.ext (v# 0)) (.ext (v# 1)))
  -- c: [c, d, y, x]
  (.let_ "c" (.ite (.lt64 (.f64 w200) (v# 0)) (.f64 w200) (v# 0))
  -- c': [c', c, d, y, x]
  (.let_ "cp" (.ite (.lt64 (v# 0) (.f64 wm200)) (.f64 wm200) (v# 0))
    (.rnd (.div64 (.f64 wOne64) (.add64 (.f64 wOne64)
      (.call (ps := [.f64]) ("softmax2f_exp" ++ sfx) .hot exp (.tcons (v# 0) .tnil)))))))

/-- The program around a kernel. -/
def sm2IR (sfx : String) (ker : Exp [.f32, .f32] .f32) : Exp [.f32, .f32] .f32 :=
  -- wx, wy: [wy, wx, y, x]
  .let_ "" (.and (.bits (v# 1)) (.word 0x7fffffff#32))
  (.let_ "" (.and (.bits (v# 1)) (.word 0x7fffffff#32))
    (.ite (.ult (.or (.iadd (v# 1) (.word 0x800000#32))
        (.iadd (v# 0) (.word 0x800000#32))) (.word 0x80000000#32))
      (.let_ "" (.call (ps := [.f32, .f32]) ("softmax2f_ker" ++ sfx) .hot ker
          (.tcons (v# 3) (.tcons (v# 2) .tnil)))
        (.flag .underflow (v# 0) (v# 0)))
      (.ite (.ult (.word 0x7f800000#32) (v# 1)) (.ofBits (.word 0x7fc00000#32))
      (.ite (.ult (.word 0x7f800000#32) (v# 0)) (.ofBits (.word 0x7fc00000#32))
      (.ite (.eq (.bits (v# 3)) (.bits (v# 2)))
        (.flag .invalid (v# 3) (.ofBits (.word 0x7fc00000#32)))
      (.ite (.eq (.bits (v# 3)) (.word 0x7f800000#32)) (.ofBits (.word 0x3f800000#32))
      (.ite (.eq (.bits (v# 2)) (.word 0xff800000#32)) (.ofBits (.word 0x3f800000#32))
        (.ofBits (.word 0#32)))))))))

/-- The function around a binary64 `exp`. -/
def sm2Fn (sfx : String) (exp : Fn1D) (name : String) : Fn2 := ⟨name, sm2IR sfx (sm2KerIR sfx exp.body)⟩

private theorem sm2KerIR_eval (sfx : String) (exp : Fn1D) (x y : Binary32) :
    (sm2KerIR sfx exp.body).eval (.cons y (.cons x .nil)) = rndF (sm2Z exp.run x y) := by
  simp only [sm2KerIR, sm2Z, clamp, Fn1D.run, Exp.eval, Exp.evalP, Env.get, Env.pushT, extF, rndF,
    d64]
  rfl

private theorem sm2IR_eval (sfx : String) (ker : Exp [.f32, .f32] .f32) {kerF : Binary32 → Binary32 → Binary32}
    (h : ∀ x y : Binary32, ker.eval (.cons y (.cons x .nil)) = kerF x y) (x y : Binary32) :
    (sm2IR sfx ker).eval (.cons y (.cons x .nil)) = sm2Shell kerF x y := by
  obtain rfl : kerF = fun x y => ker.eval (.cons y (.cons x .nil)) :=
    funext₂ fun x y => (h x y).symm
  rfl

theorem sm2Fn_run (sfx : String) (exp : Fn1D) (name : String) (x y : Binary32) :
    (sm2Fn sfx exp name).run x y = sm2Shell (fun x y => rndF (sm2Z exp.run x y)) x y := by
  rw [Fn2.run, show (sm2Fn sfx exp name).body = sm2IR sfx (sm2KerIR sfx exp.body) from rfl]
  exact sm2IR_eval sfx _ (sm2KerIR_eval sfx exp) x y

/-! ## The special inputs -/

/-- The main path, on finite inputs. -/
theorem sm2Shell_fin (ker : Binary32 → Binary32 → Binary32) {x y : Binary32} (fx : Fin32 x)
    (fy : Fin32 y) : sm2Shell ker x y = ker x y := by
  unfold sm2Shell
  rw [ite_eq_left (decide_eq_true ((main_iff x y).2 ⟨fx, fy⟩))]

private theorem not_fin_inf {s : Binary32} (h : s = inf32 ∨ s = ninf32) : ¬ Fin32 s := by
  rcases h with rfl | rfl <;> decide

/-- With an infinite input and no NaN: what the tests on the words give. -/
private theorem sm2Shell_inf (ker : Binary32 → Binary32 → Binary32) {x y : Binary32}
    (hf : ¬ (Fin32 x ∧ Fin32 y)) (nx : ExecFloat.Binary.isNaN x = false)
    (ny : ExecFloat.Binary.isNaN y = false) :
    sm2Shell ker x y = if x = y then ExecFloat.Binary.ofNatBits 0x7fc00000
      else if x = inf32 then one32 else if y = ninf32 then one32 else zero32 := by
  have e1 : wd inf32 = 0x7f800000#32 := by decide
  have e2 : wd ninf32 = 0xff800000#32 := by decide
  have h1 : ¬ (0x7f800000#32).toNat < (wAbs x).toNat := fun h => by
    rw [(nan_iff_wAbs x).2 h] at nx; exact Bool.noConfusion nx
  have h2 : ¬ (0x7f800000#32).toNat < (wAbs y).toNat := fun h => by
    rw [(nan_iff_wAbs y).2 h] at ny; exact Bool.noConfusion ny
  unfold sm2Shell
  rw [ite_eq_right (fun h => hf ((main_iff x y).1 (of_decide_eq_true h))),
    ite_eq_right (fun h => h1 (of_decide_eq_true h)),
    ite_eq_right (fun h => h2 (of_decide_eq_true h)), ← e1, ← e2]
  simp only [decide_eq_true_eq, wd_eq_iff]
  rfl

theorem sm2Shell_ends (ker : Binary32 → Binary32 → Binary32) :
    Softmax2Ends32 (sm2Shell ker) := by
  have n1 : ExecFloat.Binary.isNaN inf32 = false := by decide
  have n2 : ExecFloat.Binary.isNaN ninf32 = false := by decide
  have ne : inf32 ≠ ninf32 := by decide
  have f1 := not_fin_inf (.inl rfl : inf32 = inf32 ∨ inf32 = ninf32)
  have f2 := not_fin_inf (.inr rfl : ninf32 = inf32 ∨ ninf32 = ninf32)
  refine ⟨fun x y h => ?_, ?_, ?_, fun y hn hy => ⟨?_, ?_⟩, fun y hn hy => ⟨?_, ?_⟩⟩
  · unfold sm2Shell
    have hf : ¬ (Fin32 x ∧ Fin32 y) := by
      rintro ⟨a, b⟩
      exact h.elim (fun h => nan_not_fin h a) (fun h => nan_not_fin h b)
    rw [ite_eq_right (fun h => hf ((main_iff x y).1 (of_decide_eq_true h)))]
    by_cases hx : (0x7f800000#32).toNat < (wAbs x).toNat
    · rw [ite_eq_left (decide_eq_true hx)]; decide
    · have hy : (0x7f800000#32).toNat < (wAbs y).toNat := (nan_iff_wAbs y).1 (h.resolve_left fun h => hx ((nan_iff_wAbs x).1 h))
      rw [ite_eq_right (fun h => hx (of_decide_eq_true h)), ite_eq_left (decide_eq_true hy)]
      decide
  · rw [sm2Shell_inf ker (fun h => f1 h.1) n1 n1, ite_eq_left rfl]; decide
  · rw [sm2Shell_inf ker (fun h => f2 h.1) n2 n2, ite_eq_left rfl]; decide
  · rw [sm2Shell_inf ker (fun h => f1 h.1) n1 hn, ite_eq_right (Ne.symm hy), ite_eq_left rfl]
  · rw [sm2Shell_inf ker (fun h => f1 h.2) hn n1, ite_eq_right hy, ite_eq_right hy, ite_eq_right ne]
  · rw [sm2Shell_inf ker (fun h => f2 h.1) n2 hn, ite_eq_right (Ne.symm hy), ite_eq_right ne.symm, ite_eq_right hy]
  · rw [sm2Shell_inf ker (fun h => f2 h.2) hn n2, ite_eq_right hy, ite_eq_left (rfl : ninf32 = ninf32), ite_self]

end Mathri.Special.Softmax2.F32
