/-
The binary64 `atanpi` as a Lean model (`atp64F`) and as a MathriIR program (`atp64IR`), and the
proof that the program computes the model (`atp64IR_eval`).

On `a = |x|` the kernel of the binary64 `atan_p0` (`Mathri.Atan.a64Ker`) gives `H + L ≈ arctan`
of `a` (`a ≤ 1`) or of `1/a` (`a > 1`, from `a64DivS`); the product by `1/π = IPh + IPl` keeps a
double-double `(p, s)`:

    (p, e) = H·IPh exactly (FMA) or as Dekker's product,  s = e + (L·IPh + H·IPl)

and the result is `RN(p + s)`. For `a > 1` the kernel's pair goes first through
`π/2 - (H + L)` as a double-double (`ap64Comb`, the steps of `Mathri.Atan.a64CombSub` without its
last rounding), so the product is always of `arctan a`:

    u = π_h/2 - H,  f = ((π_h/2 - u) - H) + (π_l/2 - L)

`|x| < 2^-28` gives `RN(x / RN(π))`, `|x| ≥ 2^54` gives `±1/2`, `±∞` give `±1/2`.
-/
module

public import Mathri.Atan.F64.Fn
public import Mathri.Atan.F64.FnEval

@[expose] public section

namespace Mathri.Atanpi

open Mathri.Atan Mathri.IR Mathri.F64 FloatLib.Floats

/-- `RN(1/π)`. -/
def wIPh : Nat := 0x3fd45f306dc9c883

/-- `RN(1/π - RN(1/π))`. -/
def wIPl : Nat := 0xbc76b01ec5417056

/-- `1/2`. -/
def wHalf64 : Nat := 0x3fe0000000000000

/-- The double-double `(p, s)`, `p + s ≈ (H + L)/π`, of the kernel's `k = (H, L)`. -/
def ap64Mul (fm : Bool) (k : Binary64 × Binary64) : Binary64 × Binary64 :=
  let pe := a64ProdF fm k.1 (d64 wIPh)
  (pe.1, pe.2 + (k.2 * d64 wIPh + k.1 * d64 wIPl))

/-- `(Ch + Cl) - (H + L)` as a double-double `(u, f)`. -/
def ap64Comb (ch cl : Nat) (k : Binary64 × Binary64) : Binary64 × Binary64 :=
  let u := d64 ch - k.1
  (u, ((d64 ch - u) - k.1) + (d64 cl - k.2))

/-- `arctan(a)/π` for `2^-28 ≤ a < 2^54`. -/
def ap64K (fm : Bool) (W : A64Words) (a : Binary64) : Binary64 :=
  if (bits64 a).toNat < wOne64 + 1 then a64Sum (ap64Mul fm (a64Ker W a (d64 wZero64)))
  else
    let q := a64DivS fm (d64 wOne64) (d64 wZero64) a
    a64Sum (ap64Mul fm (ap64Comb wPI2h wPI2l (a64Ker W q.1 q.2)))

/-- The model of `atanpi`. -/
def atp64F (fm : Bool) (W : A64Words) (x : Binary64) : Binary64 :=
  if (absW x).toNat < 0x7ff0000000000001 then
    if (absW x).toNat < 0x4350000000000000 then
      if (absW x).toNat < 0x3e30000000000000 then x / d64 wPIh
      else a64Sgn (ap64K fm W (d64 (absW x).toNat)) x
    else a64Sgn (d64 wHalf64) x
  else d64 wNaN64

/-! ## The program -/

section
variable {Γ : List Ty}

/-- `ap64Mul` on the kernel's pair. -/
def ap64MulIR (fm : Bool) (k : Exp Γ (.tup [.f64, .f64])) : Exp Γ (.tup [.f64, .f64]) :=
  -- [L, H, …], then [e, p, L, H, …]
  .unpack (names := ["h", "l"]) k (.unpack (names := ["p", "e"])
    (.note (.rem "(h + l)/pi as p + s: p + e = h*IPh exactly, s = e + l*IPh + h*IPl.")
      (a64ProdFIR fm (v# 1) (.f64 wIPh)))
    (.tcons (v# 1) (.tcons (.add64 (v# 0) (.add64 (.mul64 (v# 2) (.f64 wIPh))
      (.mul64 (v# 3) (.f64 wIPl)))) .tnil)))

/-- `ap64Comb` on a pair. -/
def ap64CombIR (ch cl : Nat) (k : Exp Γ (.tup [.f64, .f64])) : Exp Γ (.tup [.f64, .f64]) :=
  -- [L, H, …], then [u, L, H, …]
  .unpack (names := ["h", "l"]) k (.let_ "u" (.note (.rem "(Ch + Cl) - (h + l) as u + f.")
      (.sub64 (.f64 ch) (v# 1)))
    (.tcons (v# 0) (.tcons (.add64 (.sub64 (.sub64 (.f64 ch) (v# 0)) (v# 2))
      (.sub64 (.f64 cl) (v# 1))) .tnil)))

/-- `ap64K` on `[a, …]`. -/
def ap64KIR (fm : Bool) (W : A64Words) : Exp (.f64 :: Γ) .f64 :=
  .ite (.note (.rem "atan(a) from the kernel for a <= 1, else pi/2 - atan(1/a); then times 1/pi.")
      (.ult (.bits64 (v# 0)) (.word 0x3ff0000000000001#64)))
    (a64SumIR (ap64MulIR fm (a64KerIR W (v# 0) (.f64 wZero64))))
    -- [ql, qh, a, …]
    (.unpack (a64DivSIR fm (.f64 wOne64) (.f64 wZero64) (v# 0))
      (a64SumIR (ap64MulIR fm (ap64CombIR wPI2h wPI2l (a64KerIR W (v# 1) (v# 0))))))

end

/-- The program. -/
def atp64IR (fm : Bool) (W : A64Words) : Exp [.f64] .f64 :=
  -- [ux, x], then [ax, ux, x]
  .let_ "ux" (.note (.rem "atanpi(x) = atan(x)/pi. |x| >= 2^54 and infinities give +-1/2.")
      (.bits64 (v# 0)))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word 0x7ff0000000000001#64))
    (.ite (.ult (v# 0) (.word 0x4350000000000000#64))
      (.ite (.note (.rem "|x| < 2^-28: x/pi.")
          (.ult (v# 0) (.word 0x3e30000000000000#64))) (.div64 (v# 2) (.f64 wPIh))
        (a64SgnIR (.let_ "a" (.ofBits64 (v# 0)) (ap64KIR fm W)) (v# 1)))
      (a64SgnIR (.f64 wHalf64) (v# 1)))
    (.ofBits64 (.word 0x7ff8000000000000#64))))

/-! ## The program computes the model -/

section
variable (pool : Nat → Binary32) {Γ : List Ty}

/-- Take the true arm of the `ite` at the head of the left side. -/
local macro "iteT " h:term : tactic =>
  `(tactic| (refine (a64ite_T _ ?_).trans ?_; exact decide_eq_true $h))

/-- Take the false arm of the `ite` at the head of the left side. -/
local macro "iteF " h:term : tactic =>
  `(tactic| (refine (a64ite_F _ ?_).trans ?_; exact decide_eq_false $h))

private theorem ap64MulIR_eval (fm : Bool) (k : Exp Γ (.tup [.f64, .f64])) (ρ : Env Γ)
    {H L : Binary64} (hk : k.evalP pool ρ = (H, L, ())) :
    (ap64MulIR fm k).evalP pool ρ = ((ap64Mul fm (H, L)).1, (ap64Mul fm (H, L)).2, ()) := by
  change (Exp.unpack _ _ _).evalP pool (Env.pushT (k.evalP pool ρ) ρ) = _
  rw [hk]; unfold ap64Mul a64ProdF a64ProdFIR; cases fm <;> rfl

private theorem ap64CombIR_eval (ch cl : Nat) (k : Exp Γ (.tup [.f64, .f64])) (ρ : Env Γ)
    {H L : Binary64} (hk : k.evalP pool ρ = (H, L, ())) :
    (ap64CombIR ch cl k).evalP pool ρ =
      ((ap64Comb ch cl (H, L)).1, (ap64Comb ch cl (H, L)).2, ()) := by
  change (Exp.let_ _ _ _).evalP pool (Env.pushT (k.evalP pool ρ) ρ) = _
  rw [hk]; rfl

private theorem ap64KIR_eval (fm : Bool) (W : A64Words) (a : Binary64) (ρ : Env Γ) :
    (ap64KIR fm W).evalP pool (.cons a ρ) = ap64K fm W a := by
  unfold ap64KIR ap64K
  by_cases h : (bits64 a).toNat < wOne64 + 1
  · iteT h; rw [ite_eq_left h]
    exact a64SumIR_eval pool _ _ (ap64MulIR_eval pool fm _ _ (a64KerIR_eval pool W _ _ _))
  · iteF h; rw [ite_eq_right h]
    change (a64SumIR _).evalP pool (Env.pushT ((a64DivSIR fm _ _ _).evalP pool _) _) = _
    rw [a64DivSIR_eval (fm := fm)]
    exact a64SumIR_eval pool _ _ (ap64MulIR_eval pool fm _ _
      (ap64CombIR_eval pool _ _ _ _ (a64KerIR_eval pool W _ _ _)))

/-- **The program computes the model.** -/
theorem atp64IR_eval (fm : Bool) (W : A64Words) (x : Binary64) :
    (atp64IR fm W).eval (.cons x .nil) = atp64F fm W x := by
  show (atp64IR fm W).evalP _ (.cons x .nil) = _
  unfold atp64IR atp64F
  rw [a64let_eval, a64let_eval]
  by_cases h1 : (absW x).toNat < 0x7ff0000000000001
  · iteT h1; rw [ite_eq_left h1]
    by_cases h2 : (absW x).toNat < 0x4350000000000000
    · iteT h2; rw [ite_eq_left h2]
      by_cases h3 : (absW x).toNat < 0x3e30000000000000
      · iteT h3; rw [ite_eq_left h3]; rfl
      · iteF h3; rw [ite_eq_right h3]
        change ExecFloat.Binary.ofNatBits (bits64 ((ap64KIR fm W).evalP _ (.cons _ _)) ^^^ _).toNat = _
        rw [ap64KIR_eval]; rfl
    · iteF h2; rw [ite_eq_right h2]; rfl
  · iteF h1; rw [ite_eq_right h1]; rfl

end

end Mathri.Atanpi
