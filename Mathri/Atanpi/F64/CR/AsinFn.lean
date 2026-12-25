/-
The correctly rounded binary64 `asinpi` and `acospi` as Lean models (`asinpi64CRF`, `acospi64CRF`)
and MathriIR programs (`asinpi64CRIR`, `acospi64CRIR`), and the programs compute the models.

`asinpi`:
* `2^-26 ≤ |x| < 1`: `asin`'s fast pair on the square-root reduction (`Mathri.Atan.sqAsinCRF`)
  times `1/π` (`ap64MulZ`), with Ziv's test at `2^-62` (`ap64Sel`), else the accurate path;
* `|x| < 2^-26`: a path of its own (`accT`, `Mathri.Atanpi.tnAccF` in front of the accurate one);
* the accurate path is the cold function `asinpi_accurate` (`asinpiColdIR`): the tiny
  path of `atanpi` below `2^-60` (`asinpi x = x/π` within `2^-121`), above it `asin`'s accurate path
  times `1/π` (`asinpiAccIR`);
* `±1`: `±1/2`; off `[-1, 1]` and NaN: NaN, raising invalid on a finite input.

`acospi`:
* `2^-55 ≤ |x| < 1`: `acos`'s fast pair (`Mathri.Atan.sqAcosCRF`) times `1/π`, Ziv's test at
  `2^-62` (`ap64SelU`), else the cold `acospi_accurate` (`acos`'s accurate path times `1/π`);
* `|x| < 2^-55`: `1/2`; `1`: `+0`; `-1`: `1`; off `[-1, 1]` and NaN: NaN.
-/
module

public import Mathri.Atanpi.F64.CR.Fn
public import Mathri.Atanpi.F64.LinAsin
public import Mathri.Atan.F64.CR.SqFn
import Mathri.Atan.F64.CR.FnEval
import Mathri.Atan.F64.FnEval

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.IR.Lin Mathri.F64 Mathri.Atan FloatLib.Floats

/-! ## The models -/

/-- The fast path's answer when Ziv's test passes, else `acc` on `x`'s word; no sign. -/
def ap64SelU (k : Binary64 × Binary64) (acc : BitVec 64 → Binary64) (x : Binary64) : Binary64 :=
  if 0 < (bits64 (ap64Ziv k).1 ^^^ bits64 (ap64Ziv k).2).toNat then acc (bits64 x)
  else (ap64Ziv k).1

/-- `asinpi` `cr`, around the accurate path `acc` and the path `accT` below `2^-26`. -/
def asinpi64CRF (fm : Bool) (acc accT : BitVec 64 → Binary64) (x : Binary64) : Binary64 :=
  if (absW x).toNat < wOne64 then
    if (absW x).toNat < 0x3e50000000000000 then accT (bits64 x)
    else ap64Sel (ap64MulZ fm (sqAsinCRF fm (d64 (absW x).toNat))) acc x
  else if (absW x).toNat < wOne64 + 1 then a64Sgn (d64 wHalf64) x
  else d64 wNaN64

/-- `acospi` `cr`, around the accurate path `acc`. -/
def acospi64CRF (fm : Bool) (acc : BitVec 64 → Binary64) (x : Binary64) : Binary64 :=
  if (absW x).toNat < wOne64 then
    if (absW x).toNat < 0x3c80000000000000 then d64 wHalf64
    else ap64SelU (ap64MulZ fm (sqAcosCRF fm (d64 (absW x).toNat) (!decide ((bits64 x).toNat < 2 ^ 63))))
      acc x
  else if (absW x).toNat < wOne64 + 1 then
    if (bits64 x).toNat < 2 ^ 63 then d64 wZero64 else d64 wOne64
  else d64 wNaN64

/-! ## The programs -/

section
variable {Γ : List Ty}

/-- Ziv's test at `2^-62` on the pair `k`: the result, or `acc`; no sign. -/
def ap64SelUIR (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64)
    (k : Exp (.u64 :: Γ) (.tup [.f64, .f64])) : Exp (.u64 :: Γ) .f64 :=
  -- [l, h, ux, …]
  .unpack (names := ["h", "l"]) k
  -- [e, l, h, ux, …]
  (.let_ "e" (.note (.rem "Ziv test: h + (l - e) and h + (l + e), e = h*2^-62, must round alike.")
      (.mul64 (v# 1) (.f64 wE62)))
  -- [lb, e, l, h, ux, …]
  (.let_ "lb" (.add64 (v# 2) (.sub64 (v# 1) (v# 0)))
  -- [ub, lb, e, l, h, ux, …]
  (.let_ "ub" (.add64 (v# 3) (.add64 (v# 2) (v# 1)))
  (.ite (.ult (.word 0#64) (.xor (.bits64 (v# 1)) (.bits64 (v# 0))))
    (.note (.rem "They differ: the accurate path.") <|
      .let_ "ux" (v# 5) (acc _))
    (v# 1)))))

end

/-- The cold accurate path of `asinpi` on the word on top of its context: the tiny path below
`2^-60`, `asin`'s accurate path times `1/π` above; rounded to nearest, or truncated (`z`). -/
def asinpiColdIR (D : ArcAccData) (z : Bool := false) : Exp [.u64] .f64 :=
  -- [ax, ux]
  .let_ "ax" (.note (.rem "Accurate asin(x)/pi.") (.and (v# 0) (.word 0x7fffffffffffffff#64)))
  (.ite (.ult (v# 0) (.word (BitVec.ofNat 64 wTiny60)))
    (.let_ "ux" (v# 1) (.let_ "r"
      (.note (.rem "Below 2^-60 asin(x)/pi = x/pi to 2^-121: the tiny path of atan(x)/pi.")
        (tinyIR z _)) (.flag .underflow (v# 0) (v# 0))))
    (.let_ "ux" (v# 1) (asinpiAccIR D _ z)))

/-- The cold accurate path of `acospi` on the word on top of its context. -/
def acospiColdIR (D : ArcAccData) (z : Bool := false) : Exp [.u64] .f64 :=
  acospiAccIR D _ z

/-- `asinpi` `cr`. -/
def asinpi64CRIR (fm : Bool) (acc accT : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) : Exp [.f64] .f64 :=
  -- [ux, x], then [ax, ux, x]
  .let_ "ux" (.note (.rem "Correctly rounded asin(x)/pi.") (.bits64 (v# 0)))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word 0x3ff0000000000000#64))
    (.ite (.ult (v# 0) (.word 0x3e50000000000000#64))
      -- [ux, ax, ux, x]
      (.let_ "ux" (v# 1) (accT _))
      -- [ux, ax, ux, x], then [a, ux, ax, ux, x]
      (.let_ "ux" (v# 1) (ap64SelIR acc (ap64MulZIR fm (.let_ "a"
        (.note (.rem "2^-26 <= |x| < 1: fast asin(|x|)/pi in double-double, then Ziv's test.")
          (.ofBits64 (v# 1))) (sqAsinCRIR fm))))))
    (.ite (.ult (v# 0) (.word 0x3ff0000000000001#64)) (a64SgnIR (.f64 wHalf64) (v# 1))
      (.note (.rem "Outside [-1, 1], or NaN: NaN, with invalid.")
        (.flag .invalid (v# 2) (.ofBits64 (.word 0x7ff8000000000000#64)))))))

/-- `acospi` `cr`. -/
def acospi64CRIR (fm : Bool) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) : Exp [.f64] .f64 :=
  .let_ "ux" (.note (.rem "Correctly rounded acos(x)/pi; below |x| = 2^-55 it rounds to 1/2.")
      (.bits64 (v# 0)))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word 0x3ff0000000000000#64))
    (.ite (.ult (v# 0) (.word 0x3c80000000000000#64)) (.f64 wHalf64)
      (.let_ "ux" (v# 1) (ap64SelUIR acc (ap64MulZIR fm (.let_ "a"
        (.note (.rem "Fast acos(x)/pi as a double-double, then Ziv's test.") (.ofBits64 (v# 1)))
        (sqAcosCRIR fm))))))
    (.ite (.ult (v# 0) (.word 0x3ff0000000000001#64))
      (.ite (.ult (v# 1) (.word 0x8000000000000000#64)) (.f64 wZero64) (.f64 wOne64))
      (.note (.rem "Outside [-1, 1], or NaN: NaN, with invalid.")
        (.flag .invalid (v# 2) (.ofBits64 (.word 0x7ff8000000000000#64)))))))

/-! ## The programs compute the models -/

/-- Take the true arm of the `ite` at the head of the left side. -/
local macro "iteT " h:term : tactic =>
  `(tactic| (refine (a64ite_T _ ?_).trans ?_; exact decide_eq_true $h))

/-- Take the false arm of the `ite` at the head of the left side. -/
local macro "iteF " h:term : tactic =>
  `(tactic| (refine (a64ite_F _ ?_).trans ?_; exact decide_eq_false $h))

section
variable {Γ : List Ty}

private theorem ap64SelUIR_eval {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : ArcAccIR acc accF)
    (k : Exp (.u64 :: Γ) (.tup [.f64, .f64])) (x : Binary64) (ρ : Env Γ) {H L : Binary64}
    (hk : k.evalP a64Pool (.cons (bits64 x) ρ) = (H, L, ())) :
    (ap64SelUIR acc k).evalP a64Pool (.cons (bits64 x) ρ) = ap64SelU (H, L) accF x := by
  unfold ap64SelUIR
  rw [a64unpack_eval, hk]
  unfold ap64SelU
  by_cases h : 0 < (bits64 (ap64Ziv (H, L)).1 ^^^ bits64 (ap64Ziv (H, L)).2).toNat
  · rw [ite_eq_left h]
    iteT h
    exact hacc _ _ _
  · rw [ite_eq_right h]
    iteF h
    rfl

private theorem ap64SelIR_eval' {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : ArcAccIR acc accF)
    (k : Exp (.u64 :: Γ) (.tup [.f64, .f64])) (x : Binary64) (ρ : Env Γ) {H L : Binary64}
    (hk : k.evalP a64Pool (.cons (bits64 x) ρ) = (H, L, ())) :
    (ap64SelIR acc k).evalP a64Pool (.cons (bits64 x) ρ) = ap64Sel (H, L) accF x := by
  unfold ap64SelIR
  rw [a64unpack_eval, hk]
  unfold ap64Sel
  by_cases h : 0 < (bits64 (ap64Ziv (H, L)).1 ^^^ bits64 (ap64Ziv (H, L)).2).toNat
  · rw [ite_eq_left h]
    iteT h
    exact hacc _ _ _
  · rw [ite_eq_right h]
    iteF h
    rfl

end

theorem asinpi64CRIR_run {fm : Bool} {acc accT : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF accTF : BitVec 64 → Binary64} (hacc : ArcAccIR acc accF) (haccT : ArcAccIR accT accTF) (name : String) :
    (⟨name, asinpi64CRIR fm acc accT⟩ : Fn1D).run = asinpi64CRF fm accF accTF := by
  funext x
  unfold Fn1D.run Exp.eval asinpi64CRIR asinpi64CRF
  rw [a64let_eval, a64let_eval]
  by_cases h1 : (absW x).toNat < wOne64
  · iteT h1; rw [ite_eq_left h1]
    by_cases h3 : (absW x).toNat < 0x3e50000000000000
    · iteT h3; rw [ite_eq_left h3, a64let_eval]; exact haccT _ _ _
    · iteF h3; rw [ite_eq_right h3, a64let_eval]
      exact ap64SelIR_eval' hacc _ x _ (ap64MulZIR_eval fm _ _
        ((a64let_eval _ _ _ _).trans (sqAsinCRIR_eval fm _ _)))
  · iteF h1; rw [ite_eq_right h1]
    by_cases h2 : (absW x).toNat < wOne64 + 1
    · iteT h2; rw [ite_eq_left h2]; rfl
    · iteF h2; rw [ite_eq_right h2]; rfl

theorem acospi64CRIR_run {fm : Bool} {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : ArcAccIR acc accF) (name : String) :
    (⟨name, acospi64CRIR fm acc⟩ : Fn1D).run = acospi64CRF fm accF := by
  funext x
  unfold Fn1D.run Exp.eval acospi64CRIR acospi64CRF
  rw [a64let_eval, a64let_eval]
  by_cases h1 : (absW x).toNat < wOne64
  · iteT h1; rw [ite_eq_left h1]
    by_cases h3 : (absW x).toNat < 0x3c80000000000000
    · iteT h3; rw [ite_eq_left h3]; rfl
    · iteF h3; rw [ite_eq_right h3, a64let_eval]
      exact ap64SelUIR_eval hacc _ x _ (ap64MulZIR_eval fm _ _
        ((a64let_eval _ _ _ _).trans (sqAcosCRIR_eval fm _ _ _)))
  · iteF h1; rw [ite_eq_right h1]
    by_cases h2 : (absW x).toNat < wOne64 + 1
    · iteT h2; rw [ite_eq_left h2]
      by_cases hs : (bits64 x).toNat < 2 ^ 63
      · iteT hs; rw [ite_eq_left hs]; rfl
      · iteF hs; rw [ite_eq_right hs]; rfl
    · iteF h2; rw [ite_eq_right h2]; rfl

/-! ## The cold paths -/

/-- What the cold accurate path of `asinpi` computes. -/
def asinpiColdF (D : ArcAccData) (w : BitVec 64) (z : Bool := false) : Binary64 :=
  (asinpiColdIR D z).evalP a64Pool (.cons w .nil)

/-- What the cold accurate path of `acospi` computes. -/
def acospiColdF (D : ArcAccData) (w : BitVec 64) (z : Bool := false) : Binary64 :=
  (acospiColdIR D z).evalP a64Pool (.cons w .nil)

private theorem and_mask' (w : BitVec 64) : (w &&& 0x7fffffffffffffff#64).toNat = w.toNat % 2 ^ 63 := by
  rw [BitVec.toNat_and, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

/-- The cold path of `asinpi` below `2^-60`: the tiny path's word. -/
theorem asinpiColdF_tiny (D : ArcAccData) {w : BitVec 64} (h : w.toNat % 2 ^ 63 < wTiny60)
    (z : Bool := false) :
    asinpiColdF D w z = ExecFloat.Binary.ofNatBits (tpOut z w.toNat) := by
  have h' : (w &&& 0x7fffffffffffffff#64).toNat < wTiny60 := by rw [and_mask']; exact h
  unfold asinpiColdF asinpiColdIR
  rw [a64let_eval]
  iteT h'
  rw [a64let_eval, a64let_eval]
  show (tinyIR z _).evalP a64Pool _ = _
  have hE : arcE w.toNat ≤ 1000 := by unfold arcE wTiny60 at *; omega
  exact tinyIR_eval a64Pool z _ (word_cons_zero _ w) hE

/-- The cold path of `asinpi` from `2^-60` on. -/
theorem asinpiColdF_acc {D : ArcAccData} (hL : ArcLinOK D = true) {w : BitVec 64}
    (h : ¬ w.toNat % 2 ^ 63 < wTiny60) (hP : ArcPreAsinpi D w.toNat) (z : Bool := false) :
    asinpiColdF D w z = ExecFloat.Binary.ofNatBits (asinpiAccG z D w.toNat) := by
  have h' : ¬ (w &&& 0x7fffffffffffffff#64).toNat < wTiny60 := by rw [and_mask']; exact h
  unfold asinpiColdF asinpiColdIR
  rw [a64let_eval]
  iteF h'
  rw [a64let_eval]
  exact asinpiAccIR_eval a64Pool hL _ (word_cons_zero _ w) hP z

/-- The cold path of `acospi`. -/
theorem acospiColdF_acc {D : ArcAccData} (hL : ArcLinOK D = true) {w : BitVec 64}
    (hP : ArcPreAcospi D w.toNat) (z : Bool := false) :
    acospiColdF D w z = ExecFloat.Binary.ofNatBits (acospiAccG z D w.toNat) :=
  acospiAccIR_eval a64Pool hL _ (word_cons_zero _ w) hP z

end Mathri.Atanpi
