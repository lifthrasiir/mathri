/-
The special inputs of `hypotf`, around a kernel on the finite pairs.

    wx = bits(x) & 0x7fffffff, wy = bits(y) & 0x7fffffff
    x, y finite         → the kernel (wx + 2^23 and wy + 2^23 are both below 2^31)
    x = ±∞              → +∞
    y = ±∞              → +∞
    otherwise           → NaN (a NaN, and no infinity)

The kernel runs in the context `[wy, wx, y, x]`.
-/
module

public import Mathri.Hypot.Spec
public import Mathri.F32.Sign

@[expose] public section

namespace Mathri.Hypot.F32

open Mathri.IR Mathri.F32 FloatLib.Floats

/-- The word of `|x|`. -/
def wAbs (x : Binary32) : BitVec 32 := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32

/-! ## The Lean model -/

/-- The whole function around a kernel `ker`, which sees `x` and `y`. -/
def hShell (ker : Binary32 → Binary32 → Binary32) (x y : Binary32) : Binary32 :=
  if decide (((wAbs x + 0x800000#32) ||| (wAbs y + 0x800000#32)).toNat < (0x80000000#32).toNat) then
    ker x y
  else if decide (wAbs x = 0x7f800000#32) then
    ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat
  else if decide (wAbs y = 0x7f800000#32) then
    ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-! ## The program -/

/-- The context of the kernel: `[wy, wx, y, x]`. -/
abbrev KCtx : List Ty := [.u32, .u32, .f32, .f32]

/-- The whole program around a kernel in the context `[wy, wx, y, x]`, with underflow (`Flag`) on a
subnormal result of the kernel: an exact one too (an undeserved underflow, which C's Annex F
allows), as the kernel need not raise it on an inexact one. -/
def hShellIR (ker : Exp KCtx .f32) : Exp [.f32, .f32] .f32 :=
  -- [y, x]; wx: [wx, y, x]
  .note (.rem "Special inputs of hypot around the kernel. wx, wy: bits of |x|, |y|.") <|
  .let_ "wx" (.and (.bits (v# 1)) (.word 0x7fffffff#32))
  -- wy: [wy, wx, y, x]
  (.let_ "wy" (.and (.bits (v# 1)) (.word 0x7fffffff#32))
    (.note (.rem "Both finite (one test): kernel. Else +inf if one is infinite, else NaN.") <|
     .ite (.ult (.or (.iadd (v# 1) (.word 0x800000#32))
        (.iadd (v# 0) (.word 0x800000#32))) (.word 0x80000000#32))
      (.let_ "h" ker (.flag .underflow (v# 0) (v# 0)))
      (.ite (.eq (v# 1) (.word 0x7f800000#32))
        (.ofBits (.word 0x7f800000#32))
        (.ite (.eq (v# 0) (.word 0x7f800000#32))
          (.ofBits (.word 0x7f800000#32))
          (.ofBits (.word 0x7fc00000#32))))))

/-- The program around a kernel computes the function around its model. -/
theorem hShellIR_run {ker : Exp KCtx .f32} {kerF : Binary32 → Binary32 → Binary32}
    (hk : ∀ x y : Binary32, ker.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (wAbs y) (.cons (wAbs x) (.cons y (.cons x .nil)))) = kerF x y)
    (x y : Binary32) :
    (hShellIR ker).eval (.cons y (.cons x .nil)) = hShell kerF x y := by
  obtain rfl : kerF = fun x y => ker.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (wAbs y) (.cons (wAbs x) (.cons y (.cons x .nil)))) := funext₂ fun x y => (hk x y).symm
  rfl

/-! ## The interval versions

The same shell around a kernel that returns the two ends `(lo, hi)`: at the special inputs both
ends are the special result. -/

/-- A special result at both ends. -/
def both (w : BitVec 32) : Binary32 × Binary32 × Unit :=
  (ExecFloat.Binary.ofNatBits w.toNat, ExecFloat.Binary.ofNatBits w.toNat, ())

/-- The whole interval function around a kernel `ker`. -/
def hShellI (ker : Binary32 → Binary32 → Binary32 × Binary32 × Unit) (x y : Binary32) :
    Binary32 × Binary32 × Unit :=
  if decide (((wAbs x + 0x800000#32) ||| (wAbs y + 0x800000#32)).toNat < (0x80000000#32).toNat) then
    ker x y
  else if decide (wAbs x = 0x7f800000#32) then both 0x7f800000#32
  else if decide (wAbs y = 0x7f800000#32) then both 0x7f800000#32
  else both 0x7fc00000#32

/-- Each end of `hShellI` is `hShell` around that end of the kernel. -/
theorem hShellI_ends (ker : Binary32 → Binary32 → Binary32 × Binary32 × Unit) (x y : Binary32) :
    (hShellI ker x y).1 = hShell (fun x y => (ker x y).1) x y ∧
      (hShellI ker x y).2.1 = hShell (fun x y => (ker x y).2.1) x y := by
  unfold hShellI hShell both
  split_ifs <;> exact ⟨rfl, rfl⟩

/-- A special result at both ends, as a program. -/
def bothIR {Γ : List Ty} (w : BitVec 32) : Exp Γ (.tup [.f32, .f32]) :=
  .tcons (.ofBits (.word w)) (.tcons (.ofBits (.word w)) .tnil)

/-- The whole interval program around a kernel in the context `[wy, wx, y, x]`. -/
def hShellIRI (ker : Exp KCtx (.tup [.f32, .f32])) : Exp [.f32, .f32] (.tup [.f32, .f32]) :=
  .note (.rem "Special inputs of the interval hypot: both ends are the special result.") <|
  .let_ "wx" (.and (.bits (v# 1)) (.word 0x7fffffff#32))
  (.let_ "wy" (.and (.bits (v# 1)) (.word 0x7fffffff#32))
    (.ite (.ult (.or (.iadd (v# 1) (.word 0x800000#32))
        (.iadd (v# 0) (.word 0x800000#32))) (.word 0x80000000#32))
      ker
      (.ite (.eq (v# 1) (.word 0x7f800000#32))
        (bothIR 0x7f800000#32)
        (.ite (.eq (v# 0) (.word 0x7f800000#32))
          (bothIR 0x7f800000#32)
          (bothIR 0x7fc00000#32)))))

/-- The interval program around a kernel computes the function around its model. -/
theorem hShellIRI_run {ker : Exp KCtx (.tup [.f32, .f32])}
    {kerF : Binary32 → Binary32 → Binary32 × Binary32 × Unit}
    (hk : ∀ x y : Binary32, ker.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (wAbs y) (.cons (wAbs x) (.cons y (.cons x .nil)))) = kerF x y)
    (x y : Binary32) :
    (hShellIRI ker).eval (.cons y (.cons x .nil)) = hShellI kerF x y := by
  obtain rfl : kerF = fun x y => ker.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (wAbs y) (.cons (wAbs x) (.cons y (.cons x .nil)))) := funext₂ fun x y => (hk x y).symm
  rfl

/-! ## The special inputs -/

private theorem wAbs_toNat (x : Binary32) : (wAbs x).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
  have c : (0x7fffffff#32).toNat = 2 ^ 31 - 1 := rfl
  rw [wAbs, BitVec.toNat_and, c, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Mathri.F32.bits32_lt x)]

/-- Finite exactly when the word of `|x|` is below that of `+∞`. -/
private theorem fin_iff_wAbs (x : Binary32) : Fin32 x ↔ (wAbs x).toNat < 0x7f800000 := by
  rw [Fin32, fin_iff_word, wAbs_toNat]
  have := Mathri.F32.bits32_lt x
  omega

/-- The test of the main path: both words below that of `+∞`. -/
private theorem main_iff (x y : Binary32) :
    ((wAbs x + 0x800000#32) ||| (wAbs y + 0x800000#32)).toNat < (0x80000000#32).toNat ↔
      Fin32 x ∧ Fin32 y := by
  rw [fin_iff_wAbs, fin_iff_wAbs]
  have hx := wAbs_toNat x
  have hy := wAbs_toNat y
  have ex : (wAbs x + 0x800000#32).toNat = (wAbs x).toNat + 2 ^ 23 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have ey : (wAbs y + 0x800000#32).toNat = (wAbs y).toNat + 2 ^ 23 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  rw [BitVec.toNat_or, ex, ey, show (0x80000000#32).toNat = 2 ^ 31 from rfl]
  constructor
  · intro h
    have h1 : (wAbs x).toNat + 2 ^ 23 ≤ ((wAbs x).toNat + 2 ^ 23 ||| (wAbs y).toNat + 2 ^ 23) :=
      Nat.left_le_or
    have h2 : (wAbs y).toNat + 2 ^ 23 ≤ ((wAbs x).toNat + 2 ^ 23 ||| (wAbs y).toNat + 2 ^ 23) :=
      Nat.right_le_or
    omega
  · intro ⟨h1, h2⟩
    exact Nat.or_lt_two_pow (by omega) (by omega)

/-- The word of `|x|` is that of `+∞` exactly at the infinities. -/
private theorem inf_iff_wAbs (x : Binary32) : IsInf32 x ↔ wAbs x = 0x7f800000#32 := by
  have hx := wAbs_toNat x
  have hw := Mathri.F32.bits32_lt x
  constructor
  · rintro (h | h) <;> subst h <;> decide
  · intro h
    have h' := congrArg BitVec.toNat h
    rw [hx] at h'
    simp only [BitVec.toNat_ofNat] at h'
    have : ExecFloat.Binary.toNatBits x = 0x7f800000 ∨ ExecFloat.Binary.toNatBits x = 0xff800000 := by
      omega
    rcases this with h1 | h1
    · left; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h1]; rfl
    · right; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h1]; rfl

private theorem wAbs_inf_iff (x : Binary32) : wAbs x = 0x7f800000#32 ↔ IsInf32 x :=
  (inf_iff_wAbs x).symm

private theorem not_fin_of_inf {x : Binary32} (h : IsInf32 x) : ¬ Fin32 x := by
  rcases h with h | h <;> subst h <;> decide

private theorem not_fin_of_nan {x : Binary32} (h : ExecFloat.Binary.isNaN x = true) : ¬ Fin32 x := by
  intro hf
  have := FloatLib.Floats.Formats.BinaryInterchange.Model.isFinite_eq_false_of_isNaN
    (x := ExecFloat.Binary.toModel x) h
  exact Bool.false_ne_true (this.symm.trans hf)

/-- `|x|` of a finite zero is `+0`. -/
theorem abs_zero_word {x : Binary32} (hx : Fin32 x) (h0 : val x = 0) :
    ExecFloat.Binary.abs x = ExecFloat.Binary.ofNatBits 0 := by
  rw [← ExecFloat.Binary.ofNatBits_toNatBits (ExecFloat.Binary.abs x), F32.toNatBits_abs32]
  by_contra hc
  exact F32.val_ne_zero_of_word hx (fun h => hc (by rw [h])) h0

/-- The special inputs, given the kernel at two zeros. -/
theorem hShell_ends {kerF : Binary32 → Binary32 → Binary32}
    (hz : ∀ x y : Binary32, Fin32 x → Fin32 y → val x = 0 → val y = 0 → kerF x y = zero32) :
    HypotSpecEnds32 (hShell kerF) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y h
    have hm : ¬ (Fin32 x ∧ Fin32 y) := by
      rintro ⟨fx, fy⟩
      rcases h with h | h
      · exact not_fin_of_inf h fx
      · exact not_fin_of_inf h fy
    unfold hShell
    rw [ite_eq_right (fun h' => hm ((main_iff x y).1 (of_decide_eq_true h')))]
    by_cases hx : IsInf32 x
    · rw [ite_eq_left (decide_eq_true ((wAbs_inf_iff x).2 hx))]; rfl
    · rw [ite_eq_right (fun h' => hx ((wAbs_inf_iff x).1 (of_decide_eq_true h')))]
      have hy : IsInf32 y := h.resolve_left hx
      rw [ite_eq_left (decide_eq_true ((wAbs_inf_iff y).2 hy))]; rfl
  · intro x y hn hi
    have hm : ¬ (Fin32 x ∧ Fin32 y) := by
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
theorem hShell_fin (kerF : Binary32 → Binary32 → Binary32) {x y : Binary32} (fx : Fin32 x)
    (fy : Fin32 y) : hShell kerF x y = kerF x y := by
  unfold hShell
  rw [ite_eq_left (decide_eq_true ((main_iff x y).2 ⟨fx, fy⟩))]

end Mathri.Hypot.F32
