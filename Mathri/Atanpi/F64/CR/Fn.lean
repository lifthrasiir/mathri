/-
The correctly rounded binary64 `atanpi` as a Lean model (`atanpi64CRF`) and as a MathriIR program
(`atanpi64CRIR`), and the program computes the model (`atanpi64CRIR_run`).

* `|x| ≥ 2^54` and `±∞`: `±1/2`; NaN: NaN.
* `2^-27 ≤ |x| < 2^54`: `atan`'s fast pair (`Mathri.Atan.a64AtanF`) times `1/π` (`ap64MulZ`), with
  Ziv's test at `2^-62` (`ap64Sel`); the accurate path when the test fails.
* `|x| < 2^-27`: a path of its own (`accT`, `Mathri.Atanpi.tnAccF` in front of the accurate one);
* the accurate path is the cold function `atanpi_accurate` (`atanpiColdIR`): below
  `2^-60` the tiny path (`Mathri.Atanpi.tinyIR`, with the underflow flag), above it `atan`'s
  accurate path times `1/π` (`atanpiAccIR`).
-/
module

public import Mathri.Atan.F64.CR.Fn
public import Mathri.Atan.F64.CR.FnRun
public import Mathri.Atanpi.F64.Fn
public import Mathri.Atanpi.F64.MulS
public import Mathri.Atanpi.F64.MulZ
public import Mathri.Atanpi.F64.LinAcc
import Mathri.Atan.F64.CR.FnEval
import Mathri.Atan.F64.FnEval

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.IR.Lin Mathri.F64 Mathri.Atan FloatLib.Floats

/-- `2^-62`, the margin of Ziv's test. -/
def wE62 : Nat := 0x3c10000000000000

/-- `|x|` below which the accurate path is the tiny one: `2^-60`. -/
def wTiny60 : Nat := 0x3c30000000000000

/-! ## The model -/

/-- The bounds of Ziv's test at `2^-62`. -/
def ap64Ziv (k : Binary64 × Binary64) : Binary64 × Binary64 :=
  (k.1 + (k.2 - k.1 * d64 wE62), k.1 + (k.2 + k.1 * d64 wE62))

/-- The fast path's answer with the sign of `x` when Ziv's test passes, else `acc` on `x`'s word. -/
def ap64Sel (k : Binary64 × Binary64) (acc : BitVec 64 → Binary64) (x : Binary64) : Binary64 :=
  if 0 < (bits64 (ap64Ziv k).1 ^^^ bits64 (ap64Ziv k).2).toNat then acc (bits64 x)
  else a64Sgn (ap64Ziv k).1 x

/-- `atanpi` `cr`, around the accurate path `acc` and the path `accT` below `2^-27`. -/
def atanpi64CRF (fm : Bool) (W : A64CRWords) (acc accT : BitVec 64 → Binary64) (x : Binary64) : Binary64 :=
  if (absW x).toNat < 0x7ff0000000000001 then
    if (absW x).toNat < 0x4350000000000000 then
      if (absW x).toNat < 0x3e40000000000000 then accT (bits64 x)
      else ap64Sel (ap64MulZ fm (a64AtanF fm W (d64 (absW x).toNat))) acc x
    else a64Sgn (d64 wHalf64) x
  else d64 wNaN64

/-! ## The program -/

section
variable {Γ : List Ty}

/-- `ap64MulZ` on a pair. -/
def ap64MulZIR (fm : Bool) (k : Exp Γ (.tup [.f64, .f64])) : Exp Γ (.tup [.f64, .f64]) :=
  -- [L, H, …]
  .unpack (names := ["h", "l"]) k (ap64MulSIR fm (a64F2SIR (v# 1) (v# 0)))

/-- Ziv's test at `2^-62` on the pair `k`: the result with the sign of `ux`, or `acc`. -/
def ap64SelIR (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64)
    (k : Exp (.u64 :: Γ) (.tup [.f64, .f64])) : Exp (.u64 :: Γ) .f64 :=
  -- [l, h, ux, …]
  .unpack (names := ["h", "l"]) k
  -- [e, l, h, ux, …]
  (.let_ "e"
      (.note (.rem "Ziv's test, margin 2^-62: do h + (l - h*2^-62) and h + (l + h*2^-62) agree?")
      (.mul64 (v# 1) (.f64 wE62)))
  -- [lb, e, l, h, ux, …]
  (.let_ "lb" (.add64 (v# 2) (.sub64 (v# 1) (v# 0)))
  -- [ub, lb, e, l, h, ux, …]
  (.let_ "ub" (.add64 (v# 3) (.add64 (v# 2) (v# 1)))
  (.ite (.ult (.word 0#64) (.xor (.bits64 (v# 1)) (.bits64 (v# 0))))
    (.let_ "ux" (v# 5) (.note (.rem "The two bounds round differently: the accurate path decides.")
        (acc _)))
    (a64SgnIR (v# 1) (v# 5))))))

end

/-- The cold accurate path of `atanpi` on the word on top of its context: the tiny path below
`2^-60`, `atan`'s accurate path times `1/π` above; rounded to nearest, or truncated (`z`) for
`atanpi_in`. -/
def atanpiColdIR (D : ArcAccData) (z : Bool := false) : Exp [.u64] .f64 :=
  -- [ax, ux]
  .let_ "ax" (.note (.rem "Accurate path of atanpi (cold): ux = bits of x, ax = |x|.")
      (.and (v# 0) (.word 0x7fffffffffffffff#64)))
  (.ite (.ult (v# 0) (.word (BitVec.ofNat 64 wTiny60)))
    -- [ux, ax, ux], then [r, ux, ax, ux]
    (.let_ "ux" (v# 1) (.let_ "r"
        (.note
          (.rem "|x| < 2^-60: x/pi (atanpi(x) up to a relative x^2/3), with the underflow flag.")
        (tinyIR z _)) (.flag .underflow (v# 0) (v# 0))))
    (.let_ "ux" (v# 1)
        (.note
          (.rem "|x| >= 2^-60: atan's accurate path times 1/pi, rounded or, for _in, truncated.")
        (atanpiAccIR D _ z))))

/-- `atanpi` `cr`: the scalar program, or with `spmd` the SPMD one. -/
def atanpi64CRIR (fm : Bool) (W : A64CRWords) (acc accT : (Γ : List Ty) → Exp (.u64 :: Γ) .f64)
    (spmd : Bool := false) : Exp [.f64] .f64 :=
  -- [ux, x], then [ax, ux, x]
  .let_ "ux" (.note (.rem "atanpi(x) = atan(x)/pi, correctly rounded.") (.bits64 (v# 0)))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word 0x7ff0000000000001#64))
    (.ite (.ult (v# 0) (.word 0x4350000000000000#64))
      (.ite (.ult (v# 0) (.word 0x3e40000000000000#64))
        -- [ux, ax, ux, x]
        (.let_ "ux" (v# 1) (accT _))
        -- [ux, ax, ux, x], then [a, ux, ax, ux, x]
        (.let_ "ux" (v# 1) (ap64SelIR acc (ap64MulZIR fm
          (.let_ "a" (.note (.rem "\nFast path: atan(|x|) as h + l, times 1/pi, then Ziv's test.")
              (.ofBits64 (v# 1))) (if spmd then a64AtanFVIR fm W else a64AtanFIR fm W))))))
      (.note (.rem "|x| >= 2^54 or infinite: +-1/2 with the sign of x.")
          (a64SgnIR (.f64 wHalf64) (v# 1))))
    (.note (.rem "NaN input.") (.ofBits64 (.word 0x7ff8000000000000#64)))))

/-! ## The program computes the model -/

/-- Take the true arm of the `ite` at the head of the left side. -/
local macro "iteT " h:term : tactic =>
  `(tactic| (refine (a64ite_T _ ?_).trans ?_; exact decide_eq_true $h))

/-- Take the false arm of the `ite` at the head of the left side. -/
local macro "iteF " h:term : tactic =>
  `(tactic| (refine (a64ite_F _ ?_).trans ?_; exact decide_eq_false $h))

section
variable {Γ : List Ty}

theorem ap64MulZIR_eval (fm : Bool) (k : Exp Γ (.tup [.f64, .f64])) (ρ : Env Γ) {H L : Binary64}
    (hk : k.evalP a64Pool ρ = (H, L, ())) :
    (ap64MulZIR fm k).evalP a64Pool ρ = ((ap64MulZ fm (H, L)).1, (ap64MulZ fm (H, L)).2, ()) := by
  unfold ap64MulZIR
  rw [a64unpack_eval, hk]
  exact ap64MulSIR_eval a64Pool fm _ _ rfl

private theorem ap64SelIR_eval {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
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

private theorem atanpi64CRIR_eval {fm : Bool} (W : A64CRWords)
    {acc accT : (Γ : List Ty) → Exp (.u64 :: Γ) .f64} {accF accTF : BitVec 64 → Binary64}
    (hacc : ArcAccIR acc accF) (haccT : ArcAccIR accT accTF) (spmd : Bool) (x : Binary64) :
    (atanpi64CRIR fm W acc accT spmd).evalP a64Pool (.cons x .nil) = atanpi64CRF fm W accF accTF x := by
  unfold atanpi64CRIR atanpi64CRF
  rw [a64let_eval, a64let_eval]
  by_cases h1 : (absW x).toNat < 0x7ff0000000000001
  · iteT h1; rw [ite_eq_left h1]
    by_cases h2 : (absW x).toNat < 0x4350000000000000
    · iteT h2; rw [ite_eq_left h2]
      by_cases h3 : (absW x).toNat < 0x3e40000000000000
      · iteT h3; rw [ite_eq_left h3, a64let_eval]; exact haccT _ _ _
      · iteF h3; rw [ite_eq_right h3, a64let_eval]
        exact ap64SelIR_eval hacc _ x _ (ap64MulZIR_eval fm _ _ (by
          cases spmd
          · exact (a64let_eval _ _ _ _).trans (a64AtanFIR_eval (fm := fm) _ W _ _)
          · exact (a64let_eval _ _ _ _).trans (a64AtanFVIR_eval (fm := fm) _ W _ _)))
    · iteF h2; rw [ite_eq_right h2]; rfl
  · iteF h1; rw [ite_eq_right h1]; rfl

theorem atanpi64CRIR_run {fm : Bool} (W : A64CRWords) {acc accT : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF accTF : BitVec 64 → Binary64} (hacc : ArcAccIR acc accF) (haccT : ArcAccIR accT accTF) (name : String) (spmd : Bool := false) :
    (⟨name, atanpi64CRIR fm W acc accT spmd⟩ : Fn1D).run = atanpi64CRF fm W accF accTF :=
  funext (atanpi64CRIR_eval (fm := fm) W hacc haccT spmd)

/-- What the cold accurate path computes, as a function of the word. -/
def atanpiColdF (D : ArcAccData) (w : BitVec 64) (z : Bool := false) : Binary64 :=
  (atanpiColdIR D z).evalP a64Pool (.cons w .nil)

private theorem and_mask (w : BitVec 64) : (w &&& 0x7fffffffffffffff#64).toNat = w.toNat % 2 ^ 63 := by
  rw [BitVec.toNat_and, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

/-- The cold accurate path below `2^-60`: the tiny path's word. -/
theorem atanpiColdF_tiny (D : ArcAccData) {w : BitVec 64} (h : w.toNat % 2 ^ 63 < wTiny60)
    (z : Bool := false) :
    atanpiColdF D w z = ExecFloat.Binary.ofNatBits (tpOut z w.toNat) := by
  have h' : (w &&& 0x7fffffffffffffff#64).toNat < wTiny60 := by rw [and_mask]; exact h
  unfold atanpiColdF atanpiColdIR
  rw [a64let_eval]
  iteT h'
  rw [a64let_eval, a64let_eval]
  show (tinyIR z _).evalP a64Pool _ = _
  have hE : arcE w.toNat ≤ 1000 := by unfold arcE wTiny60 at *; omega
  exact tinyIR_eval a64Pool z _ (word_cons_zero _ w) hE

/-- The cold accurate path from `2^-60` on: `atanpiAcc`. -/
theorem atanpiColdF_acc {D : ArcAccData} (hL : ArcLinOK D = true) {w : BitVec 64}
    (h : ¬ w.toNat % 2 ^ 63 < wTiny60) (hP : ArcPreAtanpi D w.toNat) (z : Bool := false) :
    atanpiColdF D w z = ExecFloat.Binary.ofNatBits (atanpiAccG z D w.toNat) := by
  have h' : ¬ (w &&& 0x7fffffffffffffff#64).toNat < wTiny60 := by rw [and_mask]; exact h
  unfold atanpiColdF atanpiColdIR
  rw [a64let_eval]
  iteF h'
  rw [a64let_eval]
  exact atanpiAccIR_eval a64Pool hL _ (word_cons_zero _ w) hP z

/-- The cold call of a shared body on the word on top of the context. -/
def apCall (name : String) (body : Exp [.u64] .f64) (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) (params := ["ux"]) name .cold body (.tcons (v# 0) .tnil)

/-- A cold call on the word on top of the context computes its body on that word alone. Stated
for any body, so that the kernel never unfolds the accurate path itself. -/
theorem apCall_ir' (name : String) (body : Exp [.u64] .f64) :
    ArcAccIR (apCall name body) (fun w => body.evalP a64Pool (.cons w .nil)) :=
  fun _ _ _ => rfl

theorem apCall_ir (D : ArcAccData) (name : String) (z : Bool := false) :
    ArcAccIR (apCall name (atanpiColdIR D z)) (atanpiColdF D · z) :=
  apCall_ir' _ _

end Mathri.Atanpi
