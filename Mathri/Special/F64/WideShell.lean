/-
The shell of a binary64 function of one argument: a kernel below a threshold `|x| < t`, another one on
every other finite input, a constant at `±∞`, NaN on NaN (`shellIR`, its Lean model `shellF`, and its
value on each class of inputs). As `Mathri.Special.F32.WideShell` for binary32.
-/
module

public import Mathri.F64.Ops
public import Mathri.F64.Scale
public import Mathri.F64.Special
import Mathri.F64.Word
import Mathri.F64.Class
public import Mathri.IR

@[expose] public section

namespace Mathri.F64

open Mathri.IR FloatLib.Floats

/-- `|x| < t`: `Ks`; finite: `K`, both in the context `[|x|'s word, x]`; `±∞`: `i`; NaN: NaN. -/
def shellIR (t i : BitVec 64) (Ks K : Exp [.u64, .f64] .f64) : Exp [.f64] .f64 :=
  .let_ "" (.and (.bits64 (v# 0)) (.word (0x7fffffffffffffff#64)))
  (.ite (.ult (v# 0) (.word (0x7ff0000000000000#64)))
    (.ite (.ult (v# 0) (.word t)) Ks K)
    (.ite (.eq (v# 0) (.word (0x7ff0000000000000#64))) (.ofBits64 (.word i))
      (.ofBits64 (.word (0x7ff8000000000000#64)))))

/-- The model of `shellIR`, `ks` and `k` those of the kernels on the word of `|x|` and `x`. -/
def shellF (t i : BitVec 64) (ks k : BitVec 64 → Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x7ff0000000000000#64).toNat then
    if (bits64 x &&& 0x7fffffffffffffff#64).toNat < t.toNat then
      ks (bits64 x &&& 0x7fffffffffffffff#64) x
    else k (bits64 x &&& 0x7fffffffffffffff#64) x
  else if bits64 x &&& 0x7fffffffffffffff#64 = 0x7ff0000000000000#64 then
    ExecFloat.Binary.ofNatBits i.toNat
  else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat

theorem shellIR_run (name : String) (t i : BitVec 64) (Ks K : Exp [.u64, .f64] .f64)
    (ks k : BitVec 64 → Binary64 → Binary64)
    (hs : ∀ w x, Ks.eval (.cons w (.cons x .nil)) = ks w x)
    (h : ∀ w x, K.eval (.cons w (.cons x .nil)) = k w x) :
    (⟨name, shellIR t i Ks K⟩ : Fn1D).run = shellF t i ks k := by
  funext x
  unfold Fn1D.run shellIR shellF
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  split_ifs <;> first | rfl | exact hs _ _ | exact h _ _

section

variable {t i : BitVec 64} {ks k : BitVec 64 → Binary64 → Binary64}

/-- Below the threshold. -/
theorem shellF_small {x : Binary64} (hx : Fin64 x)
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < t.toNat) :
    shellF t i ks k x = ks (bits64 x &&& 0x7fffffffffffffff#64) x := by
  unfold shellF
  rw [ite_eq_left (by rw [word64_abs_toNat]; exact sp64_fin_lt hx), ite_eq_left (by
    rw [word64_abs_toNat]; exact h)]

/-- From the threshold on. -/
theorem shellF_fin {x : Binary64} (hx : Fin64 x)
    (h : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < t.toNat) :
    shellF t i ks k x = k (bits64 x &&& 0x7fffffffffffffff#64) x := by
  unfold shellF
  rw [ite_eq_left (by rw [word64_abs_toNat]; exact sp64_fin_lt hx), ite_eq_right (by
    rw [word64_abs_toNat]; exact h)]

/-- At the infinities. -/
theorem shellF_inf : shellF t i ks k inf64 = ExecFloat.Binary.ofNatBits i.toNat ∧
    shellF t i ks k ninf64 = ExecFloat.Binary.ofNatBits i.toNat := by
  have h1 : bits64 inf64 &&& 0x7fffffffffffffff#64 = 0x7ff0000000000000#64 := by decide
  have h2 : bits64 ninf64 &&& 0x7fffffffffffffff#64 = 0x7ff0000000000000#64 := by decide
  unfold shellF
  rw [h1, h2]
  constructor <;> rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl]

/-- On NaN. -/
theorem shellF_nan {x : Binary64} (hx : ExecFloat.Binary.isNaN x = true) :
    ExecFloat.Binary.isNaN (shellF t i ks k x) = true := by
  have h := sp64_nan_word hx
  have e0 : (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 := rfl
  have e1 := word64_abs_toNat x
  unfold shellF
  rw [ite_eq_right (by rw [e1, e0]; omega), ite_eq_right]
  · exact sp64_isNaN_nan
  · intro h'; rw [h', e0] at e1; omega

end

end Mathri.F64
