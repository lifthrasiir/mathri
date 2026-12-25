/-
`rootnf` as a MathriIR program around a core of the binary32 powers, and its Lean model.

The core is that of `powf` (`Mathri.Pow.pwMag`, `Mathri.Pow.pqMag`), on the word `ax` of `|x|`
(finite, nonzero) and the exponent `yd = 1/(double)n`, a binary64 division: `|x|^yd` is within
`2^-42` of `|x|^(1/n)` relatively (`|log2|x|| ≤ 150`, `|yd - 1/n| ≤ 2^-50`). The division does not
wait for the logarithm, so it adds nothing to the latency of the core.

The shell (`rootnfG`), F.10.4.8:

    n = 0                          → NaN (a domain error)
    x a NaN                        → NaN
    x = ±0                         → ±∞ (odd n < 0), +∞ (even n < 0), +0 (even n > 0), ±0 (odd n > 0)
    x < 0 (-∞ too), n even         → NaN
    x = ±∞                         → ±0 for n < 0, x for n > 0
    otherwise                      → core(ax, 1/(double)n), with the sign of x

The fast path (`rootnfQG`): for `x` positive and finite, `n = 0` (a NaN, raising invalid), else the core.

The shell is written around a core of `(ax, n)` (`rootnfGN`, `rootnfIRN`), so that a correctly
rounded core can see `n` itself; `rootnfG mag` is the shell around `mag ax (1/(double)n)`.
-/
module

public import Mathri.Pow.F32.P0.Fn

@[expose] public section

namespace Mathri.Rootn

open Mathri.IR Mathri.F64 FloatLib.Floats Mathri.Pow
open Mathri.F32 (wordOf)

/-- `1/(double)n`. -/
def ydOf (n : BitVec 64) : Binary64 := f64w 0x3ff0000000000000 / cvt64F n

/-- `rootnf(x, n)` around the core `mag ax n`. -/
def rootnfGN (mag : BitVec 32 → BitVec 64 → BitVec 32) (x : Binary32) (n : BitVec 64) : Binary32 :=
  let ux := wordOf x
  let ax := ux &&& 0x7fffffff#32
  if decide (n = 0#64) then ofW32 0x7fc00000#32
  else if decide ((0x7f800000#32).toNat < ax.toNat) then ofW32 0x7fc00000#32
  else
    let nneg := decide ((0x7fffffffffffffff#64).toNat < n.toNat)
    let odd := decide ((n &&& 1#64) = 1#64)
    let sx := ux &&& 0x80000000#32
    let rest := if decide (ax = 0x7f800000#32) then (if nneg then ofW32 sx else x)
      else ofW32 (mag ax n ||| sx)
    if decide (ax.toNat < (1#32).toNat) then
      (if nneg then (if odd then ofW32 (sx ||| 0x7f800000#32) else ofW32 0x7f800000#32)
        else (if odd then x else ofW32 0#32))
    else if odd then rest
    else if decide (sx = 0x80000000#32) then ofW32 0x7fc00000#32
    else rest

/-- `rootnf(x, n)` around the core `mag ax yd`, on `yd = 1/(double)n`. -/
abbrev rootnfG (mag : BitVec 32 → Binary64 → BitVec 32) : Binary32 → BitVec 64 → Binary32 :=
  rootnfGN fun ax n => mag ax (ydOf n)

/-- `1/(double)n`, from the word `n`. -/
def ydIR {Γ : List Ty} (n : Exp Γ .u64) : Exp Γ .f64 := .div64 (.f64 0x3ff0000000000000) (.cvt64 n)

/-- A core program of `(ax, n)` computes its model. -/
abbrev RtMagOK (mag : ∀ {Γ' : List Ty}, Exp Γ' .u32 → Exp Γ' .u64 → Exp Γ' .u32)
    (magF : BitVec 32 → BitVec 64 → BitVec 32) : Prop :=
  ∀ {Γ' : List Ty} (ax : Exp Γ' .u32) (n : Exp Γ' .u64) (ρ : Env Γ'),
    (mag ax n).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      magF (ax.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
        (n.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)

/-- A core of `(ax, yd)` on `yd = 1/(double)n`. -/
abbrev ydMag (mag : ∀ {Γ' : List Ty}, Exp Γ' .u32 → Exp Γ' .f64 → Exp Γ' .u32) {Γ' : List Ty}
    (ax : Exp Γ' .u32) (n : Exp Γ' .u64) : Exp Γ' .u32 :=
  mag ax (ydIR n)

theorem ydMag_ok {mag : ∀ {Γ' : List Ty}, Exp Γ' .u32 → Exp Γ' .f64 → Exp Γ' .u32}
    {magF : BitVec 32 → Binary64 → BitVec 32} (hm : PwMagOK mag magF) :
    RtMagOK (ydMag mag) (fun ax n => magF ax (ydOf n)) := by
  intro Γ' ax n ρ
  simp only [ydMag, hm, ydIR, Exp.evalP]
  rfl

/-- The rest of the shell, in the context `[sx, odd, nneg, ax, ux, n, x]`. -/
def rootnfRestIRN (mag : ∀ {Γ' : List Ty}, Exp Γ' .u32 → Exp Γ' .u64 → Exp Γ' .u32) :
    Exp [.u32, .bool, .bool, .u32, .u32, .u64, .f32] .f32 :=
  .ite (.eq (v# 3) (.word 0x7f800000#32)) (.ite (v# 2) (.ofBits (v# 0)) (v# 6))
    (.ofBits (.or (mag (v# 3) (v# 5)) (v# 0)))

/-- `rootnf`, in the context `[n, x]`. -/
def rootnfIRN (mag : ∀ {Γ' : List Ty}, Exp Γ' .u32 → Exp Γ' .u64 → Exp Γ' .u32) :
    Exp [.u64, .f32] .f32 :=
  -- ux: [n, x]; ax: [ux, n, x]
  .note (.rem "rootnf(x, n) with all special cases; the core computes |x|^(1/n) for finite") <|
  .note (.rem "|x| > 0") <|
  .let_ "ux" (.bits (v# 1))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
  -- [ax, ux, n, x]
  (.ite (.eq (v# 2) (.word 0#64)) (.flag .invalid (v# 3) (.ofBits (.word 0x7fc00000#32)))
  (.ite (.ult (.word 0x7f800000#32) (v# 0)) (.ofBits (.word 0x7fc00000#32))
  -- nneg: [ax, ux, n, x]; odd: [nneg, …]; sx: [odd, nneg, …]
  (.note (.rem "n != 0 and x not a NaN: sign of n, parity of n, sign of x")
  (.let_ "nneg" (.ult (.word 0x7fffffffffffffff#64) (v# 2))
  (.let_ "odd" (.eq (.and (v# 3) (.word 1#64)) (.word 1#64))
  (.let_ "sx" (.and (v# 3) (.word 0x80000000#32))
  -- [sx, odd, nneg, ax, ux, n, x]
  (.note (.rem "x = +-0")
  (.ite (.ult (v# 3) (.word 1#32))
    (.ite (v# 2)
      (.flag .divByZero (v# 6)
        (.ite (v# 1) (.ofBits (.or (v# 0) (.word 0x7f800000#32))) (.ofBits (.word 0x7f800000#32))))
      (.ite (v# 1) (v# 6) (.ofBits (.word 0#32))))
  (.note (.rem "odd n keeps the sign of x; even n rejects x < 0")
  (.ite (v# 1) (rootnfRestIRN mag)
  (.ite (.eq (v# 0) (.word 0x80000000#32)) (.flag .invalid (v# 6) (.ofBits (.word 0x7fc00000#32)))
    (rootnfRestIRN mag)))))))))))))

theorem rootnfIRN_eval {mag : ∀ {Γ' : List Ty}, Exp Γ' .u32 → Exp Γ' .u64 → Exp Γ' .u32}
    {magF : BitVec 32 → BitVec 64 → BitVec 32} (hm : RtMagOK mag magF) (x : Binary32)
    (n : BitVec 64) :
    (rootnfIRN mag).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) =
      rootnfGN magF x n := by
  simp only [rootnfIRN, rootnfRestIRN, Exp.evalP, Env.get, hm]
  rfl

/-! ## The fast path -/

/-- `rootnf` with the fast path, around the core `mag ax n`. -/
def rootnfQGN (mag : BitVec 32 → BitVec 64 → BitVec 32) (x : Binary32) (n : BitVec 64) : Binary32 :=
  if pqFastNW (wordOf x) then
    (if decide (n = 0#64) then ofW32 0x7fc00000#32 else ofW32 (mag (wordOf x) n))
  else rootnfGN mag x n

/-- `rootnf` with the fast path, around the core `mag ax yd`. -/
abbrev rootnfQG (mag : BitVec 32 → Binary64 → BitVec 32) : Binary32 → BitVec 64 → Binary32 :=
  rootnfQGN fun ax n => mag ax (ydOf n)

def rootnfQIRGN (slow : String) (mag : ∀ {Γ' : List Ty}, Exp Γ' .u32 → Exp Γ' .u64 → Exp Γ' .u32) :
    Exp [.u64, .f32] .f32 :=
  .ite (pqFastNIR (.bits (v# 1)))
    (.note (.rem "Fast path: x > 0 and finite; else the slow function")
    (.ite (.eq (v# 0) (.word 0#64)) (.flag .invalid (v# 1) (.ofBits (.word 0x7fc00000#32)))
      (.ofBits (mag (.bits (v# 1)) (v# 0)))))
    (.call (ps := [.f32, .u64]) (params := ["x", "n"]) slow .cold (rootnfIRN mag) (.tcons (v# 1)
      (.tcons (v# 0) .tnil)))

/-- The program around a core of `(ax, yd)`. -/
abbrev rootnfQIRG (slow : String) (mag : ∀ {Γ' : List Ty}, Exp Γ' .u32 → Exp Γ' .f64 → Exp Γ' .u32) :
    Exp [.u64, .f32] .f32 :=
  rootnfQIRGN slow (ydMag mag)

theorem rootnfQIRGN_eval (slow : String) {mag : ∀ {Γ' : List Ty}, Exp Γ' .u32 → Exp Γ' .u64 → Exp Γ' .u32}
    {magF : BitVec 32 → BitVec 64 → BitVec 32} (hm : RtMagOK mag magF) (x : Binary32)
    (n : BitVec 64) :
    (rootnfQIRGN slow mag).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) =
      rootnfQGN magF x n := by
  have h := rootnfIRN_eval hm x n
  have hc : (Exp.call (ps := [.f32, .u64]) (params := ["x", "n"]) slow .cold (rootnfIRN mag) (.tcons
    (v# 1) (.tcons (v# 0) .tnil))).evalP
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) =
      (rootnfIRN mag).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) := rfl
  unfold rootnfQIRGN
  rw [Exp.evalP, hc, h]
  simp only [pqFastNIR, Exp.evalP, Env.get, hm]
  rfl

theorem rootnfQIRG_eval (slow : String) {mag : ∀ {Γ' : List Ty}, Exp Γ' .u32 → Exp Γ' .f64 → Exp Γ' .u32}
    {magF : BitVec 32 → Binary64 → BitVec 32} (hm : PwMagOK mag magF) (x : Binary32)
    (n : BitVec 64) :
    (rootnfQIRG slow mag).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) =
      rootnfQG magF x n :=
  rootnfQIRGN_eval slow (ydMag_ok hm) x n

private theorem and_low {a : BitVec 32} (h : a.toNat < 2139095040) : a &&& 0x7fffffff#32 = a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0x7fffffff#32).toNat = 2 ^ 31 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt (by omega)

private theorem and_sign {a : BitVec 32} (h : a.toNat < 2139095040) : a &&& 0x80000000#32 = 0#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0x80000000#32).toNat = 2 ^ 31 from rfl, Nat.and_two_pow,
    Nat.testBit_lt_two_pow (by omega)]
  rfl

theorem rootnfQGN_eq (mag : BitVec 32 → BitVec 64 → BitVec 32) : rootnfQGN mag = rootnfGN mag := by
  funext x n
  unfold rootnfQGN
  split
  · rename_i h
    obtain ⟨h1, h2⟩ := pqFastNW_bits h
    by_cases h3 : n = 0#64
    · unfold rootnfGN; simp [h3]
    have hA := and_low h2
    have e2 : ¬ (0x7f800000#32).toNat < (wordOf x).toNat := by show ¬ 2139095040 < _; omega
    have e4 : ¬ (wordOf x).toNat < (1#32).toNat := by show ¬ _ < 1; omega
    have e5 : wordOf x ≠ 0x7f800000#32 := fun e => by rw [e] at h2; simp at h2
    have e6 : wordOf x &&& 0x80000000#32 = 0#32 := and_sign h2
    unfold rootnfGN
    simp only [hA, e2, e4, e5, e6, h3, decide_false, Bool.false_eq_true, ite_false, ite_self,
      BitVec.or_zero, show (0#32 : BitVec 32) ≠ 0x80000000#32 by decide]
  · rfl

theorem rootnfQG_eq (mag : BitVec 32 → Binary64 → BitVec 32) : rootnfQG mag = rootnfG mag :=
  rootnfQGN_eq _

end Mathri.Rootn
