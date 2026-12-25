/-
The middle path of the binary64 `lgamma`, `-17.5 < x < 8.5`, as a MathriIR program: `lgMidIR`, with the
zero cells of `FnZero`; it computes its Lean model `Mathri.Lgamma.lgMid`.
-/
module

public import Mathri.Lgamma.F64.FnZero
import Mathri.Lgamma.F64.CR.FastIRKer

@[expose] public section

namespace Mathri.Lgamma

open Mathri.IR Mathri.F64 Mathri.Tgamma FloatLib.Floats
open Mathri.Pow (pdTP pdTPIR pdTPIR_eval pdMA pdMAIR pdMAIR_eval yNotIntD yNotIntDIR
  yNotIntDIR_eval)
open Mathri.Log2 (L64Words l64KerN l64KerNIR l64KerNIR_eval l64Pre w1024 w1076 w2p52 wMinN)
open Mathri.Pow.F64.Ln (wLN2H wLN2L)
open Mathri.Erf (erfTab hornerTIR hornerTIR_evalM)

/-! ## The middle path -/

/-- A step of a chain as a C function: `h + l` times `x - c` where `a < b`, times `1` elsewhere. -/
def lgStepIR (nf : Bool) {Γ : List Ty} (h l a b x c : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64]) (if nf then "gam64_lgstep_nofma" else
    "gam64_lgstep") .hot
    -- [c, x, b, a, l, h]; [f, …, l, h]
    (.let_ "c" (.ite (.lt64 (v# 3) (v# 2)) (.sub64 (v# 1) (v# 0)) (.f64 Tgamma.wOne64)) <|
      .let_ "" (v# 6) <| .let_ "" (v# 6) <| .let_ "" (v# 2) <| Tgamma.ddStepIR nf)
    (.tcons h (.tcons l (.tcons a (.tcons b (.tcons x (.tcons c .tnil))))))

theorem lgStepIR_eval (nf : Bool) (pool : Nat → Binary32) {Γ : List Ty} (h l a b x c : Exp Γ .f64)
    (ρ : Env Γ) : (lgStepIR nf h l a b x c).evalP pool ρ =
      ((ddMD nf (h.evalP pool ρ) (l.evalP pool ρ) (if a.evalP pool ρ < b.evalP pool ρ then
          x.evalP pool ρ - c.evalP pool ρ else f64w Tgamma.wOne64)).1,
        (ddMD nf (h.evalP pool ρ) (l.evalP pool ρ) (if a.evalP pool ρ < b.evalP pool ρ then
          x.evalP pool ρ - c.evalP pool ρ else f64w Tgamma.wOne64)).2, ()) := by
  simp only [lgStepIR, Exp.evalP, Env.pushT, Env.get, Tgamma.ddStepIR_eval]
  rfl

/-- The chain for `n ≥ 1`, from `h + l`. -/
def lgChainPIR (nf : Bool) : List ℕ → {Γ : List Ty} → (h l r x : Var Γ .f64) →
    Exp Γ (.tup [.f64, .f64])
  | [], _, h, l, _, _ => .tcons (.var h) (.tcons (.var l) .tnil)
  | k :: ks, _, h, l, r, x =>
    .unpack (lgStepIR nf (.var h) (.var l) (.f64 (mfPA.getD k 0)) (.var r) (.var x)
      (.f64 (mfPC.getD k 0))) (lgChainPIR nf ks (.succ .zero) .zero r.succ.succ x.succ.succ)

theorem lgChainPIR_evalP (nf : Bool) (pool : Nat → Binary32) :
    ∀ (ks : List ℕ) {Γ : List Ty} (h l r x : Var Γ .f64) (ρ : Env Γ),
      (lgChainPIR nf ks h l r x).evalP pool ρ =
        ((ddChain nf (ρ.get h, ρ.get l) (ks.map (lgFacP (ρ.get x) (ρ.get r)))).1,
          (ddChain nf (ρ.get h, ρ.get l) (ks.map (lgFacP (ρ.get x) (ρ.get r)))).2, ())
  | [], _, _, _, _, _, _ => rfl
  | k :: ks, _, h, l, r, x, ρ => by
    simp only [lgChainPIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, lgStepIR_eval,
      lgChainPIR_evalP nf pool ks, List.map_cons, ddChain, lgFacP, decide_eq_true_eq]
    rfl

/-- The chain for `n ≤ 0`, from `h + l`. -/
def lgChainNIR (nf : Bool) : List ℕ → {Γ : List Ty} → (h l r x : Var Γ .f64) →
    Exp Γ (.tup [.f64, .f64])
  | [], _, h, l, _, _ => .tcons (.var h) (.tcons (.var l) .tnil)
  | k :: ks, _, h, l, r, x =>
    .unpack (lgStepIR nf (.var h) (.var l) (.var r) (.f64 (mfNA.getD k 0)) (.var x)
      (.f64 (mfNC.getD k 0))) (lgChainNIR nf ks (.succ .zero) .zero r.succ.succ x.succ.succ)

theorem lgChainNIR_evalP (nf : Bool) (pool : Nat → Binary32) :
    ∀ (ks : List ℕ) {Γ : List Ty} (h l r x : Var Γ .f64) (ρ : Env Γ),
      (lgChainNIR nf ks h l r x).evalP pool ρ =
        ((ddChain nf (ρ.get h, ρ.get l) (ks.map (lgFacN (ρ.get x) (ρ.get r)))).1,
          (ddChain nf (ρ.get h, ρ.get l) (ks.map (lgFacN (ρ.get x) (ρ.get r)))).2, ())
  | [], _, _, _, _, _, _ => rfl
  | k :: ks, _, h, l, r, x, ρ => by
    simp only [lgChainNIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, lgStepIR_eval,
      lgChainNIR_evalP nf pool ks, List.map_cons, ddChain, lgFacN, decide_eq_true_eq]
    rfl

section
variable {Γ : List Ty}

/-- `lgPi`, context `[x, …]`. -/
def lgPiIR (nf : Bool) : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  -- r: [r, x]
  .let_ "r" (.sub64 (.add64 (v# 0) (.f64 wMagic)) (.f64 wMagic)) <|
  .ite (.lt64 (.f64 Tgamma.wHalf64) (v# 0))
    (-- [l0, h0, r, x]
      .let_ "" (.f64 Tgamma.wOne64) <| .let_ "" (.f64 0) <|
        lgChainPIR nf (List.range 7) (.succ .zero) .zero (.succ (.succ .zero))
          (.succ (.succ (.succ .zero))))
    (-- [l0, t, r, x]
      .let_ "" (.sub64 (v# 1) (v# 0)) <| .let_ "" (.f64 0) <|
        lgChainNIR nf (List.range 17) (.succ .zero) .zero (.succ (.succ .zero))
          (.succ (.succ (.succ .zero))))

theorem lgPiIR_evalP (nf : Bool) (pool : Nat → Binary32) (x : Binary64) (ρ : Env Γ) :
    (lgPiIR (Γ := Γ) nf).evalP pool (.cons x ρ) = ((lgPi nf x).1, (lgPi nf x).2, ()) := by
  simp only [lgPiIR, Exp.evalP, Env.get, lgChainPIR_evalP, lgChainNIR_evalP]
  unfold lgPi lgPosB tgTt tgR
  simp only [f64w]
  split_ifs <;> rfl

/-- `lgMidG`, context `[x, …]`. -/
def lgMidGIR (nf : Bool) (L : L64Words) : Exp (.f64 :: Γ) .f64 :=
  -- r: [r, x]; t: [t, r, x]
  .let_ "r" (.sub64 (.add64 (v# 0) (.f64 wMagic)) (.f64 wMagic)) <|
  .let_ "" (.sub64 (v# 1) (v# 0)) <|
  -- [g2, g1, t, r, x]; [gl, gh, g2, g1, t, r, x]
  .unpack lgGzIR <|
  .unpack (names := ["gh", "gl", "x", "ph"]) f2sSIR <|
  -- [pl, ph, x, gl, gh, g2, g1, t, r, x]
  .let_ "pl" (v# 6) <|
  .unpack (lgPiIR nf) <|
  -- pos: [pos, pl, ph, …]; a: [a, pos, pl, ph, …]
  .let_ "pos" (.lt64 (.f64 Tgamma.wHalf64) (v# 8)) <|
  .let_ "" (absIR (v# 2)) <|
  -- [l2, l1, a, pos, pl, ph, x, gl, gh, …]
  .unpack (lnSIR nf L) <|
  -- w: [w, l2, l1, a, pos, pl, ph, x, gl, gh, …]
  .let_ "w" (.add64 (v# 0) (.div64 (v# 4) (v# 5))) <|
  -- A: [A, w, l2, l1, a, pos, …]; sw: [sw, A, w, l2, l1, a, pos, pl, ph, x, gl, gh, …]
  .let_ "A" (.ite (v# 4) (v# 2) (.neg64 (v# 2))) <|
  .let_ "A" (.ite (v# 5) (v# 1) (.neg64 (v# 1))) <|
  -- [gh, A, sw, A, w, l2, l1, a, pos, pl, ph, x, gl, gh, …]
  .let_ "gh" (v# 1) <| .let_ "" (v# 12) <|
  -- [S2, S1, gh, A, sw, A, w, l2, l1, a, pos, pl, ph, x, gl, …]
  .unpack f2sSIR <|
  .add64 (v# 1) (.add64 (v# 0) (.add64 (v# 14) (v# 4)))

set_option maxRecDepth 100000 in
theorem lgMidGIR_evalP (nf : Bool) (L : L64Words) (pool : Nat → Binary32) (x : Binary64)
    (ρ : Env Γ) : (lgMidGIR (Γ := Γ) nf L).evalP pool (.cons x ρ) = lgMidG nf L x := by
  simp only [lgMidGIR, absIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, lgGzIR_evalP,
    f2sSIR_evalP, lgPiIR_evalP, lnSIR_evalP]
  unfold lgMidG lgPosB tgTt tgR absX word64 ofW64
  rfl

end

/-- **The middle path**, context `[x]`. -/
def lgMidIR (nf : Bool) (L : L64Words) : Exp [.f64] .f64 :=
  -- s: [s, x]; r: [r, s, x]
  .let_ "s" (.add64 (v# 0) (.f64 wMagic)) <|
  .let_ "r" (.sub64 (v# 0) (.f64 wMagic)) <|
  -- i: [i, r, s, x]
  .let_ "i" (.iadd (.iadd (.trunc (.bits64 (v# 1))) (.trunc (.bits64 (v# 1))))
    (.ite (.lt64 (v# 2) (v# 0)) (.word 35#32) (.word 34#32))) <|
  .ite (.lt64 (zTabIR 2 (v# 0)) (absIR (.sub64 (v# 3) (zTabIR 0 (v# 0)))))
    (.let_ "" (v# 3) (lgMidGIR nf L))
    (.let_ "" (v# 3) <| .let_ "" (v# 1) <| zCellIR nf)

set_option maxRecDepth 100000 in
theorem lgMidIR_evalP (nf : Bool) (L : L64Words) (pool : Nat → Binary32) (x : Binary64) :
    (lgMidIR nf L).evalP pool (.cons x .nil) = lgMid nf L x := by
  unfold lgMidIR absIR zTabIR
  simp only [ev_let, ev_ite, ev_add, ev_sub, ev_iadd, ev_trunc, ev_bits, ev_ofBits, ev_table, ev_and,
    ev_lt, ev_word, ev_f64, ev_var, get0, getS, lgMidGIR_evalP, zCellIR_evalP]
  unfold lgMid lgMidI lgZIdx zCo absX word64 ofW64 tgR
  rfl

end Mathri.Lgamma
