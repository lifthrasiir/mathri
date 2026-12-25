/-
The middle path of the binary64 `tgamma_p4` (`Mathri.Tgamma.tgMidD`) as a MathriIR program: the
double-double cell of `tgamma_p0` (`tgGc`) rounded to a double, the chain of up to eight factors in
plain doubles, and one division below `1/2`. No FMA is used, so the same program serves both kinds
of target.
-/
module

public import Mathri.Tgamma.F64.Fn

@[expose] public section

namespace Mathri.Tgamma

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The chain of products in plain doubles. -/
noncomputable def dChain : Binary64 → List Binary64 → Binary64
  | h, [] => h
  | h, f :: fs => dChain (h * f) fs

/-- **The middle path in doubles**: the cell `gh = RN(g₁ + g₂)`, times the factors (`n ≥ 1`) or
divided by `t·` the factors (`n ≤ 0`). -/
noncomputable def tgMidD (x : Binary64) : Binary64 :=
  let g := tgG x
  let gh := g.1 + g.2
  let pos := decide (f64w wHalf64 < tgR x)
  let p := dChain (if pos then gh else tgTt x) ((List.range 8).map fun k => tgFac pos x (tgR x) k)
  if pos then p else gh / p

/-- The factor `k` of the chain, context `[h, pos, r, x, …]`. -/
def tgFacDIR {Γ : List Ty} (k : ℕ) : Exp (.f64 :: .bool :: .f64 :: .f64 :: Γ) .f64 :=
  .ite (v# 1)
    (.ite (.lt64 (.f64 (facPA.getD k 0)) (v# 2)) (.sub64 (v# 3) (.f64 (facPC.getD k 0)))
      (.f64 wOne64))
    (.ite (.lt64 (v# 2) (.f64 (facNA.getD k 0))) (.sub64 (v# 3) (.f64 (facNC.getD k 0)))
      (.f64 wOne64))

/-- The chain of products, context `[h, pos, r, x, …]`. -/
def tgChainDIR : List ℕ → {Γ : List Ty} → Exp (.f64 :: .bool :: .f64 :: .f64 :: Γ) .f64
  | [], _ => v# 0
  | k :: ks, _ =>
    -- f: [f, h, pos, r, x, …]
    .let_ "f" (tgFacDIR k) <|
    -- h': [h', f, h, pos, r, x, …]
    .let_ "hp" (.mul64 (v# 1) (v# 0)) <|
    -- [h', pos, r, x, h', f, h, pos, r, x, …]
    .let_ "" (v# 5) <| .let_ "" (v# 5) <| .let_ "" (v# 5) <| .let_ "" (v# 3) <|
    tgChainDIR ks

theorem tgChainDIR_evalP (pool : Nat → Binary32) :
    ∀ (ks : List ℕ) {Γ : List Ty} (h : Binary64) (pos : Bool) (r x : Binary64) (ρ : Env Γ),
      (tgChainDIR ks).evalP pool (.cons h (.cons pos (.cons r (.cons x ρ)))) =
        dChain h (ks.map fun k => tgFac pos x r k)
  | [], _, _, _, _, _, _ => rfl
  | k :: ks, _, h, pos, r, x, ρ => by
    simp only [tgChainDIR, Exp.evalP, Env.get, tgChainDIR_evalP pool ks, List.map_cons, dChain]
    have hf : (tgFacDIR k).evalP pool (.cons h (.cons pos (.cons r (.cons x ρ)))) =
        tgFac pos x r k := by
      cases pos <;> simp only [tgFacDIR, tgFac, Exp.evalP, Env.get]
    rw [hf]

/-- The middle path, context `[x]`. -/
def tgMidDIR : Exp [.f64] .f64 :=
  -- r: [r, x]; t: [t, r, x]
  .note (.rem "Middle path in doubles: r = round(x), t = x - r, the cell of Gamma(1 + t).") <|
  .let_ "r" (.sub64 (.add64 (v# 0) (.f64 wMagic)) (.f64 wMagic)) <|
  .let_ "t" (.sub64 (v# 1) (v# 0)) <|
  -- [g2, g1, t, r, x]
  .unpack (names := ["g1", "g2"]) tgCellIR <|
  -- gh: [gh, g2, g1, t, r, x]; pos: [pos, gh, g2, g1, t, r, x]
  .let_ "gh" (.add64 (v# 1) (v# 0)) <|
  .let_ "pos" (.expect (.lt64 (.f64 wHalf64) (v# 4)) true) <|
  -- h0: [h0, pos, gh, g2, g1, t, r, x]
  .let_ "h0" (.ite (v# 0) (v# 1) (v# 4)) <|
  -- [h0, pos, r, x, h0, pos, gh, …]
  .let_ "" (v# 7) <| .let_ "" (v# 7) <| .let_ "" (v# 3) <| .let_ "" (v# 3) <|
  -- p: [p, h0, pos, r, x, h0, pos, gh, …]
  .note (.rem "Product of up to eight factors: from gh for r >= 1 (the result), from t for r <=") <|
  .note (.rem "0") <|
  .note (.rem "(then gh divided by it).") <|
  .let_ "p" (tgChainDIR (List.range 8)) <|
  .ite (v# 2) (v# 0) (.div64 (v# 7) (v# 0))

set_option maxRecDepth 100000 in
theorem tgMidDIR_evalP (pool : Nat → Binary32) (x : Binary64) :
    tgMidDIR.evalP pool (.cons x .nil) = tgMidD x := by
  simp only [tgMidDIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, tgCellIR_evalP,
    tgChainDIR_evalP]
  unfold tgMidD tgG tgTt tgR
  generalize tgGc (x - ((x + f64w wMagic) - f64w wMagic)) = g
  generalize hr : (x + f64w wMagic) - f64w wMagic = r
  by_cases hp : decide (f64w wHalf64 < r) = true <;>
    simp only [hp]

end Mathri.Tgamma
