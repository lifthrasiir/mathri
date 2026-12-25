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
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64]) (params := ["h", "l", "a", "b", "x", "c"])
    (if nf then "gam64_lgstep_nofma" else "gam64_lgstep") .hot
    -- [c, x, b, a, l, h]; [f, …, l, h]
    (.note (.rem "(h + l) * (x - c) if a < b, else h + l: a step of the product Pi.") <|
      .let_ "f" (.ite (.lt64 (v# 3) (v# 2)) (.sub64 (v# 1) (v# 0)) (.f64 Tgamma.wOne64)) <|
      .let_ "h" (v# 6) <| .let_ "l" (v# 6) <| .let_ "f" (v# 2) <| Tgamma.ddStepIR nf)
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
    .unpack (names := ["h", "l"]) (lgStepIR nf (.var h) (.var l) (.f64 (mfPA.getD k 0)) (.var r) (.var x)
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
    .unpack (names := ["h", "l"]) (lgStepIR nf (.var h) (.var l) (.var r) (.f64 (mfNA.getD k 0)) (.var x)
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

/-- The first 8 factors of the chain for `n ≤ 0`, context `[r, x]`. -/
def lgChainNPreIR (nf : Bool) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "The first 8 factors of t * x(x + 1)...(x - n - 1), as hi + lo") <|
  -- [l0, t, r, x]
  .let_ "t" (.sub64 (v# 1) (v# 0)) <| .let_ "l0" (.f64 0) <|
    lgChainNIR nf (List.range 8) (.succ .zero) .zero (.succ (.succ .zero))
      (.succ (.succ (.succ .zero)))

theorem lgChainNPreIR_evalP (nf : Bool) (pool : Nat → Binary32) (r x : Binary64) :
    (lgChainNPreIR nf).evalP pool (.cons r (.cons x .nil)) =
      ((ddChain nf (x - r, f64w 0) ((List.range 8).map (lgFacN x r))).1,
        (ddChain nf (x - r, f64w 0) ((List.range 8).map (lgFacN x r))).2, ()) := by
  simp only [lgChainNPreIR, Exp.evalP, Env.get, lgChainNIR_evalP]

section
variable {Γ : List Ty}

/-- The chain for `n ≤ 0` from `t = x - r`, context `[r, x, …]`. Without FMA its first 8 factors are a
C function of their own (`Mathri.Emit.Vec.isFramed`): all 17 take a stack frame past a page on 8
lanes. -/
def lgPiNIR (nf : Bool) : Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "n <= 0: Pi = t * x(x + 1)...(x - n - 1)") <|
  if nf then
    -- [l, h, r, x, …]
    .unpack (names := ["h", "l"]) (.call (ps := [.f64, .f64]) (params := ["x", "r"])
      "lgamma_chainn_frame_nofma" .dontCare (lgChainNPreIR nf) (.tcons (v# 1) (.tcons (v# 0) .tnil))) <|
    lgChainNIR nf ((List.range 17).drop 8) (.succ .zero) .zero (.succ (.succ .zero))
      (.succ (.succ (.succ .zero)))
  else
    -- [l0, t, r, x, …]
    .let_ "t" (.sub64 (v# 1) (v# 0)) <| .let_ "l0" (.f64 0) <|
    lgChainNIR nf (List.range 17) (.succ .zero) .zero (.succ (.succ .zero))
      (.succ (.succ (.succ .zero)))

theorem lgPiNIR_evalP (nf : Bool) (pool : Nat → Binary32) (r x : Binary64) (ρ : Env Γ) :
    (lgPiNIR (Γ := Γ) nf).evalP pool (.cons r (.cons x ρ)) =
      ((ddChain nf (x - r, f64w 0) ((List.range 17).map (lgFacN x r))).1,
        (ddChain nf (x - r, f64w 0) ((List.range 17).map (lgFacN x r))).2, ()) := by
  unfold lgPiNIR
  split_ifs
  · rw [show List.range 17 = List.range 8 ++ (List.range 17).drop 8 from rfl, List.map_append,
      ddChain_append]
    simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, lgChainNPreIR_evalP, lgChainNIR_evalP]
    rfl
  · simp only [Exp.evalP, Env.get, lgChainNIR_evalP]

/-- `lgPi`, context `[x, …]`. -/
def lgPiIR (nf : Bool) : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  -- r: [r, x]
  .note (.rem "Pi as hi + lo, with n = round(x), t = x - n: Gamma(x) = Pi*Gamma(1+t) if n >= 1,") <|
  .note (.rem "and Gamma(1+t)/Pi if n <= 0; each factor slot not needed is 1") <|
  .let_ "r" (.sub64 (.add64 (v# 0) (.f64 wMagic)) (.f64 wMagic)) <|
  .ite (.lt64 (.f64 Tgamma.wHalf64) (v# 0))
    (-- [l0, h0, r, x]
      .note (.rem "n >= 1: Pi = (x - 1)(x - 2)...(x - n + 1)") <|
      .let_ "h0" (.f64 Tgamma.wOne64) <| .let_ "l0" (.f64 0) <|
        lgChainPIR nf (List.range 7) (.succ .zero) .zero (.succ (.succ .zero))
          (.succ (.succ (.succ .zero))))
    (lgPiNIR nf)

theorem lgPiIR_evalP (nf : Bool) (pool : Nat → Binary32) (x : Binary64) (ρ : Env Γ) :
    (lgPiIR (Γ := Γ) nf).evalP pool (.cons x ρ) = ((lgPi nf x).1, (lgPi nf x).2, ()) := by
  simp only [lgPiIR, Exp.evalP, Env.get, lgChainPIR_evalP, lgPiNIR_evalP]
  unfold lgPi lgPosB tgTt tgR
  simp only [f64w]
  split_ifs <;> rfl

/-- `lgMidG`, context `[x, …]`. -/
def lgMidGIR (nf : Bool) (L : L64Words) : Exp (.f64 :: Γ) .f64 :=
  -- r: [r, x]; t: [t, r, x]
  .note (.rem "middle range: n = round(x), t = x - n, log|Gamma(x)| =") <|
  .note (.rem "log Gamma(1+t) + log Pi (n >= 1) or log Gamma(1+t) - log|Pi| (n <= 0)") <|
  .let_ "r" (.sub64 (.add64 (v# 0) (.f64 wMagic)) (.f64 wMagic)) <|
  .let_ "t" (.sub64 (v# 1) (v# 0)) <|
  -- [g2, g1, t, r, x]; [gl, gh, g2, g1, t, r, x]
  .unpack (names := ["g1", "g2"]) lgGzIR <|
  .unpack (names := ["gh", "gl"]) f2sSIR <|
  -- [pl, ph, x, gl, gh, g2, g1, t, r, x]
  .let_ "x" (v# 6) <|
  .note (.rem "\nthe product Pi of the recurrence, as ph + pl") <|
  .unpack (names := ["ph", "pl"]) (lgPiIR nf) <|
  -- pos: [pos, pl, ph, …]; a: [a, pos, pl, ph, …]
  .let_ "pos" (.lt64 (.f64 Tgamma.wHalf64) (v# 8)) <|
  .let_ "a" (absIR (v# 2)) <|
  -- [l2, l1, a, pos, pl, ph, x, gl, gh, …]
  .note (.rem "\nlog|Pi| = log|ph| + pl/ph, added for n >= 1 and subtracted for n <= 0") <|
  .unpack (names := ["lk1", "lk2"]) (lnSIR nf L) <|
  -- w: [w, l2, l1, a, pos, pl, ph, x, gl, gh, …]
  .let_ "w" (.add64 (v# 0) (.div64 (v# 4) (v# 5))) <|
  -- A: [A, w, l2, l1, a, pos, …]; sw: [sw, A, w, l2, l1, a, pos, pl, ph, x, gl, gh, …]
  .let_ "A" (.ite (v# 4) (v# 2) (.neg64 (v# 2))) <|
  .let_ "sw" (.ite (v# 5) (v# 1) (.neg64 (v# 1))) <|
  -- [gh, A, sw, A, w, l2, l1, a, pos, pl, ph, x, gl, gh, …]
  .let_ "A" (v# 1) <| .let_ "gh" (v# 12) <|
  -- [S2, S1, gh, A, sw, A, w, l2, l1, a, pos, pl, ph, x, gl, …]
  .note (.rem "\nadd the two logs exactly (S1 + S2), then the small parts") <|
  .unpack (names := ["S1", "S2"]) f2sSIR <|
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
  .note (.rem "-17.5 < x < 8.5: r = n = round(x), table index i = 2*(n + 17) + (x < n)") <|
  .let_ "s" (.add64 (v# 0) (.f64 wMagic)) <|
  .let_ "r" (.sub64 (v# 0) (.f64 wMagic)) <|
  -- i: [i, r, s, x]
  .let_ "i" (.iadd (.iadd (.trunc (.bits64 (v# 1))) (.trunc (.bits64 (v# 1))))
    (.ite (.lt64 (v# 2) (v# 0)) (.word 35#32) (.word 34#32))) <|
  .note (.rem "outside the radius of the zero cell of i: recurrence; inside: the zero cell") <|
  .ite (.lt64 (zTabIR 2 (v# 0)) (absIR (.sub64 (v# 3) (zTabIR 0 (v# 0)))))
    (.let_ "x" (v# 3) (lgMidGIR nf L))
    (.let_ "x" (v# 3) <| .let_ "i" (v# 1) <| zCellIR nf)

set_option maxRecDepth 100000 in
theorem lgMidIR_evalP (nf : Bool) (L : L64Words) (pool : Nat → Binary32) (x : Binary64) :
    (lgMidIR nf L).evalP pool (.cons x .nil) = lgMid nf L x := by
  unfold lgMidIR absIR zTabIR
  simp only [ev_note, ev_let, ev_ite, ev_add, ev_sub, ev_iadd, ev_trunc, ev_bits, ev_ofBits, ev_table, ev_and,
    ev_lt, ev_word, ev_f64, ev_var, get0, getS, lgMidGIR_evalP, zCellIR_evalP]
  unfold lgMid lgMidI lgZIdx zCo absX word64 ofW64 tgR
  rfl

end Mathri.Lgamma
