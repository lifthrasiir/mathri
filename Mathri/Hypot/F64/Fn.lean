/-
The special inputs of `hypot`, around a kernel on the finite pairs.

    wx = bits(x) & 0x7fffffffffffffff, wy = bits(y) & 0x7fffffffffffffff
    x, y finite         → the kernel (wx + 2^52 and wy + 2^52 are both below 2^63)
    x = ±∞              → +∞
    y = ±∞              → +∞
    otherwise           → NaN (a NaN, and no infinity)

The kernel runs in the context `[wy, wx, y, x]`.
-/
module

public import Mathri.Hypot.Spec
public import Mathri.F64.Abs
import Mathri.F64.Scale
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.Hypot.F64

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The word of `|x|`. -/
def wAbs (x : Binary64) : BitVec 64 :=
  BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64

/-! ## The Lean model -/

/-- The whole function around a kernel `ker`, which sees `x` and `y`. -/
def hShell (ker : Binary64 → Binary64 → Binary64) (x y : Binary64) : Binary64 :=
  if decide (((wAbs x + 0x10000000000000#64) ||| (wAbs y + 0x10000000000000#64)).toNat <
      (0x8000000000000000#64).toNat) then
    ker x y
  else if decide (wAbs x = 0x7ff0000000000000#64) then
    ExecFloat.Binary.ofNatBits (0x7ff0000000000000#64).toNat
  else if decide (wAbs y = 0x7ff0000000000000#64) then
    ExecFloat.Binary.ofNatBits (0x7ff0000000000000#64).toNat
  else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat

/-! ## The program -/

/-- The context of the kernel: `[wy, wx, y, x]`. -/
abbrev KCtx : List Ty := [.u64, .u64, .f64, .f64]

/-- The whole program around a kernel in the context `[wy, wx, y, x]`, with underflow (`Flag`) on a
subnormal result of the kernel: an exact one too (an undeserved underflow, which C's Annex F
allows), as the kernel need not raise it on an inexact one. -/
def hShellIR (ker : Exp KCtx .f64) : Exp [.f64, .f64] .f64 :=
  -- [y, x]; wx: [wx, y, x]
  .note (.rem "wx, wy are the words of |x|, |y|. Both finite: run the kernel.") <|
  .let_ "wx" (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))
  -- wy: [wy, wx, y, x]
  (.let_ "wy" (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))
    (.ite (.ult (.or (.iadd (v# 1) (.word 0x10000000000000#64))
        (.iadd (v# 0) (.word 0x10000000000000#64))) (.word 0x8000000000000000#64))
      (.let_ "h" ker (.flag .underflow (v# 0) (v# 0)))
      (.note (.rem "An infinity gives +inf, even with a NaN; else there is a NaN.") <|
       .ite (.eq (v# 1) (.word 0x7ff0000000000000#64))
        (.ofBits64 (.word 0x7ff0000000000000#64))
        (.ite (.eq (v# 0) (.word 0x7ff0000000000000#64))
          (.ofBits64 (.word 0x7ff0000000000000#64))
          (.ofBits64 (.word 0x7ff8000000000000#64))))))

/-- The program around a kernel computes the function around its model. -/
theorem hShellIR_run {ker : Exp KCtx .f64} {kerF : Binary64 → Binary64 → Binary64}
    (hk : ∀ x y : Binary64, ker.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (wAbs y) (.cons (wAbs x) (.cons y (.cons x .nil)))) = kerF x y)
    (x y : Binary64) :
    (hShellIR ker).eval (.cons y (.cons x .nil)) = hShell kerF x y := by
  obtain rfl : kerF = fun x y => ker.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (wAbs y) (.cons (wAbs x) (.cons y (.cons x .nil)))) := funext₂ fun x y => (hk x y).symm
  rfl

/-! ## The interval versions

The same shell around a kernel that returns the two ends `(lo, hi)`: at the special inputs both
ends are the special result. -/

/-- A special result at both ends. -/
def both (w : BitVec 64) : Binary64 × Binary64 × Unit :=
  (ExecFloat.Binary.ofNatBits w.toNat, ExecFloat.Binary.ofNatBits w.toNat, ())

/-- The whole interval function around a kernel `ker`. -/
def hShellI (ker : Binary64 → Binary64 → Binary64 × Binary64 × Unit) (x y : Binary64) :
    Binary64 × Binary64 × Unit :=
  if decide (((wAbs x + 0x10000000000000#64) ||| (wAbs y + 0x10000000000000#64)).toNat <
      (0x8000000000000000#64).toNat) then
    ker x y
  else if decide (wAbs x = 0x7ff0000000000000#64) then
    both 0x7ff0000000000000#64
  else if decide (wAbs y = 0x7ff0000000000000#64) then
    both 0x7ff0000000000000#64
  else both 0x7ff8000000000000#64

/-- Each end of `hShellI` is `hShell` around that end of the kernel. -/
theorem hShellI_ends (ker : Binary64 → Binary64 → Binary64 × Binary64 × Unit) (x y : Binary64) :
    (hShellI ker x y).1 = hShell (fun x y => (ker x y).1) x y ∧
      (hShellI ker x y).2.1 = hShell (fun x y => (ker x y).2.1) x y := by
  unfold hShellI hShell both
  split_ifs <;> exact ⟨rfl, rfl⟩

/-- A special result at both ends, as a program. -/
def bothIR {Γ : List Ty} (w : BitVec 64) : Exp Γ (.tup [.f64, .f64]) :=
  .tcons (.ofBits64 (.word w)) (.tcons (.ofBits64 (.word w)) .tnil)

/-- The whole interval program around a kernel in the context `[wy, wx, y, x]`. -/
def hShellIRI (ker : Exp KCtx (.tup [.f64, .f64])) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "wx, wy are the words of |x|, |y|. Both finite: run the kernel.") <|
  .let_ "wx" (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))
  (.let_ "wy" (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))
    (.ite (.ult (.or (.iadd (v# 1) (.word 0x10000000000000#64))
        (.iadd (v# 0) (.word 0x10000000000000#64))) (.word 0x8000000000000000#64))
      ker
      (.note (.rem "An infinity gives +inf at both ends, even with a NaN; else there is a NaN.") <|
       .ite (.eq (v# 1) (.word 0x7ff0000000000000#64))
        (bothIR 0x7ff0000000000000#64)
        (.ite (.eq (v# 0) (.word 0x7ff0000000000000#64))
          (bothIR 0x7ff0000000000000#64)
          (bothIR 0x7ff8000000000000#64)))))

/-- The interval program around a kernel computes the function around its model. -/
theorem hShellIRI_run {ker : Exp KCtx (.tup [.f64, .f64])}
    {kerF : Binary64 → Binary64 → Binary64 × Binary64 × Unit}
    (hk : ∀ x y : Binary64, ker.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (wAbs y) (.cons (wAbs x) (.cons y (.cons x .nil)))) = kerF x y)
    (x y : Binary64) :
    (hShellIRI ker).eval (.cons y (.cons x .nil)) = hShellI kerF x y := by
  obtain rfl : kerF = fun x y => ker.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (wAbs y) (.cons (wAbs x) (.cons y (.cons x .nil)))) := funext₂ fun x y => (hk x y).symm
  rfl

/-! ## The special inputs -/

private theorem wAbs_toNat (x : Binary64) : (wAbs x).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
  have c : (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 := rfl
  rw [wAbs, BitVec.toNat_and, c, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (toNatBits_lt64 x)]

/-- The word of `|x|` gives `|x|`. -/
private theorem ofBits_wAbs (x : Binary64) :
    ExecFloat.Binary.ofNatBits (wAbs x).toNat = ExecFloat.Binary.abs x := by
  rw [wAbs_toNat, abs_eq_word]

/-- `|x|`, as the program reads it from the word `wAbs x`. -/
def absW (x : Binary64) : Binary64 := ExecFloat.Binary.ofNatBits (wAbs x).toNat

theorem absW_spec {x : Binary64} (hx : Fin64 x) : Fin64 (absW x) ∧ val (absW x) = |val x| := by
  rw [absW, ofBits_wAbs]; exact ⟨abs_fin hx, val_abs hx⟩

/-- `|x|` of a finite zero is `+0`. -/
theorem absW_zero {x : Binary64} (hx : Fin64 x) (h0 : val x = 0) :
    absW x = ExecFloat.Binary.ofNatBits 0 := by
  rw [absW, ofBits_wAbs, abs_eq_word]
  by_contra hc
  exact val_ne_zero_of_word hx (fun h => hc (by rw [h])) h0

/-- Finite exactly when the word of `|x|` is below that of `+∞`. -/
theorem fin_iff_wAbs (x : Binary64) : Fin64 x ↔ (wAbs x).toNat < 0x7ff0000000000000 := by
  rw [Fin64, fin_iff_word64, wAbs_toNat]
  have := toNatBits_lt64 x
  omega

/-- The test of the main path: both words below that of `+∞`. -/
private theorem main_iff (x y : Binary64) :
    ((wAbs x + 0x10000000000000#64) ||| (wAbs y + 0x10000000000000#64)).toNat <
      (0x8000000000000000#64).toNat ↔ Fin64 x ∧ Fin64 y := by
  rw [fin_iff_wAbs, fin_iff_wAbs]
  have hx := wAbs_toNat x
  have hy := wAbs_toNat y
  have hx' : (wAbs x).toNat < 2 ^ 63 := by rw [hx]; exact Nat.mod_lt _ (by norm_num)
  have hy' : (wAbs y).toNat < 2 ^ 63 := by rw [hy]; exact Nat.mod_lt _ (by norm_num)
  have ex : (wAbs x + 0x10000000000000#64).toNat = (wAbs x).toNat + 2 ^ 52 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have ey : (wAbs y + 0x10000000000000#64).toNat = (wAbs y).toNat + 2 ^ 52 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  rw [BitVec.toNat_or, ex, ey, show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl]
  clear ex ey hx hy
  constructor
  · intro h
    have h1 : (wAbs x).toNat + 2 ^ 52 ≤ ((wAbs x).toNat + 2 ^ 52 ||| (wAbs y).toNat + 2 ^ 52) :=
      Nat.left_le_or
    have h2 : (wAbs y).toNat + 2 ^ 52 ≤ ((wAbs x).toNat + 2 ^ 52 ||| (wAbs y).toNat + 2 ^ 52) :=
      Nat.right_le_or
    omega
  · intro ⟨h1, h2⟩
    exact Nat.or_lt_two_pow (by omega) (by omega)

/-- The word of `|x|` is that of `+∞` exactly at the infinities. -/
private theorem inf_iff_wAbs (x : Binary64) : IsInf64 x ↔ wAbs x = 0x7ff0000000000000#64 := by
  have hx := wAbs_toNat x
  have hw := toNatBits_lt64 x
  constructor
  · rintro (h | h) <;> subst h <;> decide
  · intro h
    have h' := congrArg BitVec.toNat h
    rw [hx] at h'
    simp only [BitVec.toNat_ofNat] at h'
    have : ExecFloat.Binary.toNatBits x = 0x7ff0000000000000 ∨
        ExecFloat.Binary.toNatBits x = 0xfff0000000000000 := by
      omega
    rcases this with h1 | h1
    · left; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h1]; rfl
    · right; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h1]; rfl

private theorem wAbs_inf_iff (x : Binary64) : wAbs x = 0x7ff0000000000000#64 ↔ IsInf64 x :=
  (inf_iff_wAbs x).symm

private theorem not_fin_of_inf {x : Binary64} (h : IsInf64 x) : ¬ Fin64 x := by
  rcases h with h | h <;> subst h <;> decide

private theorem not_fin_of_nan {x : Binary64} (h : ExecFloat.Binary.isNaN x = true) : ¬ Fin64 x := by
  intro hf
  have := FloatLib.Floats.Formats.BinaryInterchange.Model.isFinite_eq_false_of_isNaN
    (x := ExecFloat.Binary.toModel x) h
  exact Bool.false_ne_true (this.symm.trans hf)

/-- The special inputs, given the kernel at two zeros. -/
theorem hShell_ends {kerF : Binary64 → Binary64 → Binary64}
    (hz : ∀ x y : Binary64, Fin64 x → Fin64 y → val x = 0 → val y = 0 → kerF x y = zero64) :
    HypotSpecEnds64 (hShell kerF) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y h
    have hm : ¬ (Fin64 x ∧ Fin64 y) := by
      rintro ⟨fx, fy⟩
      rcases h with h | h
      · exact not_fin_of_inf h fx
      · exact not_fin_of_inf h fy
    unfold hShell
    rw [ite_eq_right (fun h' => hm ((main_iff x y).1 (of_decide_eq_true h')))]
    by_cases hx : IsInf64 x
    · rw [ite_eq_left (decide_eq_true ((wAbs_inf_iff x).2 hx))]; rfl
    · rw [ite_eq_right (fun h' => hx ((wAbs_inf_iff x).1 (of_decide_eq_true h')))]
      have hy : IsInf64 y := h.resolve_left hx
      rw [ite_eq_left (decide_eq_true ((wAbs_inf_iff y).2 hy))]; rfl
  · intro x y hn hi
    have hm : ¬ (Fin64 x ∧ Fin64 y) := by
      rintro ⟨fx, fy⟩
      rcases hn with h | h
      · exact not_fin_of_nan h fx
      · exact not_fin_of_nan h fy
    unfold hShell
    rw [ite_eq_right (fun h' => hm ((main_iff x y).1 (of_decide_eq_true h'))),
      ite_eq_right (fun h' => hi (.inl ((wAbs_inf_iff x).1 (of_decide_eq_true h')))),
      ite_eq_right (fun h' => hi (.inr ((wAbs_inf_iff y).1 (of_decide_eq_true h'))))]
    decide
  · intro x y fx fy hx hy
    unfold hShell
    rw [ite_eq_left (decide_eq_true ((main_iff x y).2 ⟨fx, fy⟩))]
    exact hz x y fx fy hx hy

/-- The main path, on finite inputs. -/
theorem hShell_fin (kerF : Binary64 → Binary64 → Binary64) {x y : Binary64} (fx : Fin64 x)
    (fy : Fin64 y) : hShell kerF x y = kerF x y := by
  unfold hShell
  rw [ite_eq_left (decide_eq_true ((main_iff x y).2 ⟨fx, fy⟩))]

end Mathri.Hypot.F64
