/-
The binary64 `atan_p0` on the extended table (`Mathri.Atan.F64.XData`): one division for
`a = |x| < 255`, as a Lean model and as a MathriIR program, and the proof that the program computes
the model (`atan64XIR_eval`). On `a`:

    a < 2^-4·(1 + 2^-7):   the Taylor branch of the core, H + L of K(a, 0)
    a < 255:               t = a rounded to 7 significant bits, j its index from 2^-8
                           h = (a - t)/(1 + a·t)          (the denominator one FMA with `fm`)
                           RN(Th[j] + (Tl[j] + (h + h·(S·(C3 + S·(C5 + S·C7)))))),  S = h·h
    otherwise:             π/2 - K(1/a), as `Mathri.Atan.a64AtanK`

`arctan a = arctan t + arctan h` with `|h| ≤ 2^-8`: for `a > 1` this replaces the double-double
`1/a` (two divisions) and the core's division by one division. The branches are those of the
special inputs and the two ends, so the SPMD versions run the same program.
-/
module

public import Mathri.Atan.F64.FnEval
public import Mathri.Atan.F64.XTab

@[expose] public section

namespace Mathri.Atan

variable {fm : Bool}

open Mathri.IR Mathri.F64 FloatLib.Floats

/-! ## The model -/

/-- `1 + a·t`: one FMA (`fm`), or a product and a sum. -/
def a64XDen (fm : Bool) (a t : Binary64) : Binary64 :=
  if fm then ExecFloat.Binary.fma a t (d64 wOne64) else d64 wOne64 + a * t

/-- The table branch on `a`, `2^-4 < a < 255`: `(Th[j], Tl[j] + (h + h·(S·P)))`. -/
def a64KerXB (fm : Bool) (W : A64Words) (a : Binary64) : Binary64 × Binary64 :=
  let tw := a64TW a
  let t := d64 tw.toNat
  let j := (tw - BitVec.ofNat 64 wT02) >>> 46
  let h := (a - t) / a64XDen fm a t
  let S := h * h
  (a64Tab F64.XData.Th j, a64Tab F64.XData.Tl j +
    (h + h * (S * (d64 W.wC3 + S * (d64 W.wC5 + S * d64 W.wC7)))))

/-- `arctan a` for `2^-27 ≤ a < 2^54`. -/
def a64AtanX (fm : Bool) (W : A64Words) (a : Binary64) : Binary64 :=
  if (bits64 a).toNat < wTay then a64Sum (a64Ker W a (d64 wZero64))
  else if (bits64 a).toNat < wX255 then a64Sum (a64KerXB fm W a)
  else
    let q := a64DivS fm (d64 wOne64) (d64 wZero64) a
    a64CombSub (d64 wPI2h) (d64 wPI2l) (a64Ker W q.1 q.2)

/-- `atan`. -/
def atan64XF (fm : Bool) (W : A64Words) (x : Binary64) : Binary64 :=
  if (absW x).toNat < 0x7ff0000000000001 then
    if (absW x).toNat < 0x4350000000000000 then
      if (absW x).toNat < 0x3e40000000000000 then x
      else a64Sgn (a64AtanX fm W (d64 (absW x).toNat)) x
    else a64Sgn (d64 wPI2h) x
  else d64 wNaN64

/-! ## The program -/

section
variable {Γ : List Ty}

/-- `1 + a·t`. -/
def a64XDenIR (fm : Bool) (a t : Exp Γ .f64) : Exp Γ .f64 :=
  if fm then .fma64 a t (.f64 wOne64) else .add64 (.f64 wOne64) (.mul64 a t)

/-- The table branch, on `[a, …]`. -/
def a64KerXBIR (fm : Bool) (W : A64Words) : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  -- [tw, a, …]
  .note (.rem "Table branch: arctan a = arctan t + arctan h with h = (a - t)/(1 + a*t). t = a") <|
  .note (.rem "rounded to 7 significant bits, by adding half a unit and masking its word.") <|
  .let_ "tw" (.and (.iadd (.bits64 (v# 0)) (.word 0x200000000000#64)) (.word 0xffffc00000000000#64))
  -- [t, tw, a, …]
  (.let_ "t" (.ofBits64 (v# 0))
  -- [j, t, tw, a, …]
  (.note (.rem "j: index of t in the table, counted from 2^-8; |h| <= 2^-8.") <|
  .let_ "j" (.trunc (.shr (.isub (v# 1) (.word 0x3f70000000000000#64)) 46))
  -- [h, j, t, tw, a, …]
  (.let_ "h" (.div64 (.sub64 (v# 3) (v# 1)) (a64XDenIR fm (v# 3) (v# 1)))
  -- [S, h, j, t, tw, a, …]
  (.note (.rem "Result pair (hi, lo): arctan t from the table, plus h + h*(S*(C3 + S*(C5 +") <|
   .note (.rem "S*C7))) with S = h^2.") <|
  .let_ "S" (.mul64 (v# 0) (v# 0))
  (.tcons (.ofBits64 (.table "" F64.XData.Th (v# 2)))
    (.tcons (.add64 (.ofBits64 (.table "" F64.XData.Tl (v# 2))) (.add64 (v# 1) (.mul64 (v# 1)
      (.mul64 (v# 0) (.add64 (.f64 W.wC3) (.mul64 (v# 0)
        (.add64 (.f64 W.wC5) (.mul64 (v# 0) (.f64 W.wC7))))))))) .tnil))))))

/-- `arctan a`, on `[a, …]`. -/
def a64AtanXIR (fm : Bool) (W : A64Words) : Exp (.f64 :: Γ) .f64 :=
  .ite (.note (.rem "arctan a for a >= 2^-27. Below 2^-4*(1 + 2^-7) use the Taylor branch of") <|
        .note (.rem "the core; below 255 the table and one division; above that pi/2 -") <|
        .note (.rem "arctan(1/a).")
      (.ult (.bits64 (v# 0)) (.word 0x3fb0200000000000#64)))
    (a64SumIR (a64KerIR W (v# 0) (.f64 wZero64)))
    (.ite (.ult (.bits64 (v# 0)) (.word 0x406fe00000000000#64))
      (a64SumIR (a64KerXBIR fm W))
      -- [ql, qh, a, …]
      (.unpack (names := ["qh", "ql"]) (a64DivSIR fm (.f64 wOne64) (.f64 wZero64) (v# 0))
        (a64CombSubIR wPI2h wPI2l (a64KerIR W (v# 1) (v# 0)))))

end

/-- `atan` on the extended table: the scalar program, which the SPMD versions run as well. -/
def atan64XIR (fm : Bool) (W : A64Words) : Exp [.f64] .f64 := atan64IRk fun _ => a64AtanXIR fm W

/-! ## The program computes the model -/

section
variable (pool : Nat → Binary32) {Γ : List Ty}

/-- Take the true arm of the `ite` at the head of the left side. -/
local macro "iteT " h:term : tactic =>
  `(tactic| (refine (a64ite_T _ ?_).trans ?_; exact decide_eq_true $h))

/-- Take the false arm of the `ite` at the head of the left side. -/
local macro "iteF " h:term : tactic =>
  `(tactic| (refine (a64ite_F _ ?_).trans ?_; exact decide_eq_false $h))

private theorem a64KerXBIR_eval (W : A64Words) (a : Binary64) (ρ : Env Γ) :
    (a64KerXBIR fm W).evalP pool (.cons a ρ) =
      ((a64KerXB fm W a).1, (a64KerXB fm W a).2, ()) := by
  unfold a64KerXBIR a64KerXB a64XDenIR a64XDen; cases fm <;> rfl

private theorem a64AtanXIR_eval (W : A64Words) (a : Binary64) (ρ : Env Γ) :
    (a64AtanXIR fm W).evalP pool (.cons a ρ) = a64AtanX fm W a := by
  unfold a64AtanXIR a64AtanX
  by_cases h : (bits64 a).toNat < wTay
  · iteT h; rw [ite_eq_left h]
    exact a64SumIR_eval pool _ _ (a64KerIR_eval pool W _ _ _)
  · iteF h; rw [ite_eq_right h]
    by_cases h2 : (bits64 a).toNat < wX255
    · iteT h2; rw [ite_eq_left h2]
      exact a64SumIR_eval pool _ _ (a64KerXBIR_eval pool W a ρ)
    · iteF h2; rw [ite_eq_right h2]
      change (a64CombSubIR _ _ _).evalP pool (Env.pushT ((a64DivSIR fm _ _ _).evalP pool _) _) = _
      rw [a64DivSIR_eval (fm := fm)]
      exact a64CombSubIR_eval pool _ _ _ _ (a64KerIR_eval pool W _ _ _)

private theorem atan64XIR_evalP (W : A64Words) (x : Binary64) :
    (atan64XIR fm W).evalP pool (.cons x .nil) = atan64XF fm W x := by
  unfold atan64XIR atan64IRk atan64XF
  rw [a64note_eval, a64let_eval, a64let_eval]
  by_cases h1 : (absW x).toNat < 0x7ff0000000000001
  · iteT h1; rw [ite_eq_left h1]
    by_cases h2 : (absW x).toNat < 0x4350000000000000
    · iteT h2; rw [ite_eq_left h2]
      by_cases h3 : (absW x).toNat < 0x3e40000000000000
      · iteT h3; rw [ite_eq_left h3]; rfl
      · iteF h3; rw [ite_eq_right h3]
        change ExecFloat.Binary.ofNatBits
          (bits64 ((a64AtanXIR fm W).evalP pool (.cons _ _)) ^^^ _).toNat = _
        rw [a64AtanXIR_eval]; rfl
    · iteF h2; rw [ite_eq_right h2]; rfl
  · iteF h1; rw [ite_eq_right h1]; rfl

end

theorem atan64XIR_eval (W : A64Words) (x : Binary64) :
    (atan64XIR fm W).eval (.cons x .nil) = atan64XF fm W x :=
  atan64XIR_evalP _ W x

end Mathri.Atan
