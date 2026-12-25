/-
The middle path of the binary64 `tgamma`, `2^-56 ≤ |x| < 8.5`, as a MathriIR program: `tgMidIR`, on the
cell at `u` (`tgCellIR`, `tgGc`) and the chain of products (`tgChainIR`); it computes its Lean model
`tgMid`.
-/
module

public import Mathri.Tgamma.F64.NegFn
public import Mathri.Tgamma.F64.ExpFn
public import Mathri.Erf.F32.Fn
public import Mathri.F64.HornerDD


@[expose] public section

namespace Mathri.Tgamma

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Pow (pdTP pdTPIR pdTPIR_eval pdMA pdMAIR pdMAIR_eval yNotIntD yNotIntDIR
  yNotIntDIR_eval)
open Mathri.Log2 (L64Words l64KerN l64KerNIR l64KerNIR_eval w1024)
open Mathri.Exp2 (E64Words)
open Mathri.Erf (erfTab hornerTIR hornerTIR_evalM)

set_option linter.unusedTactic false in
private theorem evalM_nearest (pool : Nat → Binary32) {Γ : List Ty} {t : Ty} (e : Exp Γ t)
    (ρ : Env Γ) : e.evalM .nearest pool ρ = e.evalP pool ρ := by
  induction e with
  | _ => simp_all [Exp.evalM, Exp.evalP] <;> rfl

/-! ## The cell -/

section
variable {Γ : List Ty}

/-- The cell at `u`, context `[u]`. -/
def tgCellB : Exp [.f64] (.tup [.f64, .f64]) :=
  -- y: [y, u, …]
  .note (.rem "Gamma(1 + u), |u| <= 1/2, as a double-double: y = 32*u, k = round(y), z = y - k,") <|
  .note (.rem "cell index k + 16; the two leading coefficients are double-doubles.") <|
  .let_ "y" (.mul64 (v# 0) (.f64 w32)) <|
  -- s: [s, y, u, …]
  .let_ "s" (.add64 (v# 0) (.f64 wMagic)) <|
  -- z: [z, s, y, u, …]
  .let_ "z" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wMagic))) <|
  -- i: [i, z, s, y, u, …]
  .let_ "i" (.iadd (.trunc (.bits64 (v# 1))) (.word 16#32)) <|
  -- c0h: [c0h, i, z, …]; c0l: [c0l, c0h, i, z, …]; c1h: [c1h, c0l, c0h, i, z, …]
  .let_ "c0h" (.ofBits64 (.table "" (tgT.getD 0 []) (v# 0))) <|
  .let_ "c0l" (.ofBits64 (.table "" (tgT.getD 1 []) (v# 1))) <|
  .let_ "c1h" (.ofBits64 (.table "" (tgT.getD 2 []) (v# 2))) <|
  -- z: [z, c1h, c0l, c0h, i, z, …]
  .let_ "z" (v# 4) <|
  -- r: [r, z, c1h, c0l, c0h, i, …]
  .let_ "r" (.add64 (.ofBits64 (.table "" (tgT.getD 3 []) (v# 4)))
    (.mul64 (v# 0) (hornerTIR (v# 0) (v# 4) (tgT.drop 4))))
  hddIR

/-- The cell as a C function, context `[u, …]`. -/
def tgCellIR : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  .call (ps := [.f64]) (params := ["u"]) "gam64_g1" .hot tgCellB (.tcons (v# 0) .tnil)

private theorem tgCellB_evalP (pool : Nat → Binary32) (u : Binary64) :
    tgCellB.evalP pool (.cons u .nil) = ((tgGc u).1, (tgGc u).2, ()) := by
  rw [← evalM_nearest]
  simp only [tgCellB, Exp.evalM, Env.get, hornerTIR_evalM, hddIR_evalM]
  rfl

theorem tgCellIR_evalP (pool : Nat → Binary32) (u : Binary64) (ρ : Env Γ) :
    (tgCellIR (Γ := Γ)).evalP pool (.cons u ρ) = ((tgGc u).1, (tgGc u).2, ()) := by
  rw [← tgCellB_evalP pool u]
  simp only [tgCellIR, Exp.evalP, Env.pushT]
  rfl

end

/-! ## The middle path -/

/-- The factor `k` of the chain, context `[l, h, pos, r, x, …]`. -/
def tgFacIR {Γ : List Ty} (k : ℕ) : Exp (.f64 :: .f64 :: .bool :: .f64 :: .f64 :: Γ) .f64 :=
  .ite (v# 2)
    (.ite (.lt64 (.f64 (facPA.getD k 0)) (v# 3)) (.sub64 (v# 4) (.f64 (facPC.getD k 0)))
      (.f64 wOne64))
    (.ite (.lt64 (v# 3) (.f64 (facNA.getD k 0))) (.sub64 (v# 4) (.f64 (facNC.getD k 0)))
      (.f64 wOne64))

/-- `ddMD`, a step of the chain, as a C function, context `[f, l, h, …]`. -/
def ddStepIR (nf : Bool) {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64]) (params := ["h", "l", "f"]) (if nf then "gam64_ddstep_nofma" else "gam64_ddstep") .hot
    -- [f, l, h]; [h', f, l, h]
    (.note (.rem "Multiply the double-double (h, l) by the factor f.") <|
      .let_ "hp" (.mul64 (v# 2) (v# 0)) <|
      .tcons (v# 0) (.tcons (pdMAIR nf (v# 2) (v# 1) (pdTPIR nf (v# 3) (v# 1) (v# 0))) .tnil))
    (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil)))

theorem ddStepIR_eval (nf : Bool) (pool : Nat → Binary32) {Γ : List Ty} (f l h : Binary64)
    (ρ : Env Γ) : (ddStepIR nf).evalP pool (.cons f (.cons l (.cons h ρ))) =
      ((ddMD nf h l f).1, (ddMD nf h l f).2, ()) := by
  simp only [ddStepIR, Exp.evalP, Env.pushT, Env.get, List.reverseAux, pdMAIR_eval, pdTPIR_eval]
  rfl

/-- The chain of products, context `[l, h, pos, r, x, …]`. -/
def tgChainIR (nf : Bool) : List ℕ → {Γ : List Ty} →
    Exp (.f64 :: .f64 :: .bool :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64])
  | [], _ => .tcons (v# 1) (.tcons (v# 0) .tnil)
  | k :: ks, _ =>
    -- f: [f, l, h, pos, r, x, …]
    .let_ "f" (tgFacIR k) <|
    -- [l', h', f, l, h, pos, r, x, …]
    .unpack (names := ["hp", "lp"]) (ddStepIR nf) <|
    -- [l', h', pos, r, x, l', h', f, l, h, pos, r, x, …]
    .let_ "x" (v# 7) <| .let_ "r" (v# 7) <| .let_ "pos" (v# 7) <| .let_ "h" (v# 4) <|
    .let_ "l" (v# 4) <|
    tgChainIR nf ks

theorem tgChainIR_evalP (nf : Bool) (pool : Nat → Binary32) :
    ∀ (ks : List ℕ) {Γ : List Ty} (l h : Binary64) (pos : Bool) (r x : Binary64) (ρ : Env Γ),
      (tgChainIR nf ks).evalP pool (.cons l (.cons h (.cons pos (.cons r (.cons x ρ))))) =
        ((ddChain nf (h, l) (ks.map fun k => tgFac pos x r k)).1,
          (ddChain nf (h, l) (ks.map fun k => tgFac pos x r k)).2, ())
  | [], _, _, _, _, _, _, _ => rfl
  | k :: ks, _, l, h, pos, r, x, ρ => by
    simp only [tgChainIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, ddStepIR_eval,
      tgChainIR_evalP nf pool ks, List.map_cons, ddChain]
    have hf : (tgFacIR k).evalP pool (.cons l (.cons h (.cons pos (.cons r (.cons x ρ))))) =
        tgFac pos x r k := by
      cases pos <;> simp only [tgFacIR, tgFac, Exp.evalP, Env.get]
    rw [hf]

/-- The middle path, context `[x]`. -/
def tgMidIR (nf : Bool) : Exp [.f64] .f64 :=
  -- r: [r, x]; t: [t, r, x]
  .note (.rem "Middle path: r = round(x), t = x - r, then the cell of Gamma(1 + t).") <|
  .let_ "r" (.sub64 (.add64 (v# 0) (.f64 wMagic)) (.f64 wMagic)) <|
  .let_ "t" (.sub64 (v# 1) (v# 0)) <|
  -- [g2, g1, t, r, x]
  .unpack (names := ["g1", "g2"]) tgCellIR <|
  -- gh: [gh, g2, g1, t, r, x]; gl: [gl, gh, g2, g1, t, r, x]
  .let_ "gh" (.add64 (v# 1) (v# 0)) <|
  .let_ "gl" (.add64 (.sub64 (v# 2) (v# 0)) (v# 1)) <|
  -- pos: [pos, gl, gh, g2, g1, t, r, x]
  .let_ "pos" (.expect (.lt64 (.f64 wHalf64) (v# 5)) true) <|
  -- h0: [h0, pos, gl, gh, g2, g1, t, r, x]; l0: [l0, h0, pos, gl, gh, g2, g1, t, r, x]
  .note (.rem "x >= 1/2 rounds to r >= 1: multiply the cell by factors; else divide it by them.") <|
  .let_ "h0" (.ite (v# 0) (v# 2) (v# 5)) <|
  .let_ "l0" (.ite (v# 1) (v# 2) (.f64 0)) <|
  -- [l0, h0, pos, r, x, l0, h0, pos, gl, gh, …]
  .let_ "x" (v# 9) <| .let_ "r" (v# 9) <| .let_ "pos" (v# 4) <| .let_ "h0" (v# 4) <|
  .let_ "l0" (v# 4) <|
  -- [pl, ph, l0, h0, pos, r, x, l0, h0, pos, gl, gh, g2, g1, t, r, x]
  .note (.rem "Up to eight factors x - k (r >= 1) or x + k (r <= -1); unused ones are 1.") <|
  .unpack (names := ["ph", "pl"]) (tgChainIR nf (List.range 8)) <|
  .ite (v# 4) (.add64 (v# 1) (v# 0)) <|
    -- (gh + gl)/(ph + pl): q1: [q1, pl, ph, l0, h0, pos, r, x, l0, h0, pos, gl, gh, …]
    .note (.rem "(gh + gl)/(ph + pl): q1 = gh/ph plus the residual divided by ph.") <|
    .let_ "q1" (.div64 (v# 11) (v# 1)) <|
    -- p: [p, q1, pl, ph, …]; e: [e, p, q1, pl, ph, …]
    .let_ "p" (.mul64 (v# 0) (v# 2)) <|
    .let_ "e" (pdTPIR nf (v# 1) (v# 3) (v# 0)) <|
    -- r': [r', e, p, q1, pl, ph, l0, h0, pos, r, x, l0, h0, pos, gl, gh, …]
    .let_ "rp" (.sub64 (.sub64 (v# 14) (v# 1)) (v# 0)) <|
    -- s: [s, r', e, p, q1, pl, ph, …]
    .let_ "s" (.sub64 (.add64 (v# 0) (v# 14)) (.mul64 (v# 3) (v# 4))) <|
    .add64 (v# 4) (.div64 (v# 0) (v# 6))

set_option maxRecDepth 100000 in
theorem tgMidIR_evalP (nf : Bool) (pool : Nat → Binary32) (x : Binary64) :
    (tgMidIR nf).evalP pool (.cons x .nil) = tgMid nf x := by
  simp only [tgMidIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, tgCellIR_evalP,
    tgChainIR_evalP, pdTPIR_eval]
  unfold tgMid tgG tgTt tgR ddDiv
  generalize tgGc (x - ((x + f64w wMagic) - f64w wMagic)) = g
  generalize hr : (x + f64w wMagic) - f64w wMagic = r
  by_cases hp : decide (f64w wHalf64 < r) = true <;>
    simp only [hp]
  all_goals rfl

end Mathri.Tgamma
