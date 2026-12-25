/-
The binary64 `lgamma` as MathriIR programs, round-to-nearest, and the proofs that they compute
their Lean models:

* `lgCellIR`, `lnKIR`, `f2sSIR`, `zCellIR`: the cell `L1`, `log` in double-double, Fast2Sum with
  the larger term first, a zero cell;
* `lgMidIR`: the middle path `-17.5 < x < 8.5` (`lgMid`), a C function of its own;
* `lgPosWIR`: `ln 2 ×` Stirling's series in base 2 up to `184`, the natural Stirling series above
  (`lgPosW`);
* `lgNegWIR`: `ln 2 ×` the reflection in base 2 from `-184` to `-17.5`, the natural reflection
  below (`lgNegW`);
* `lgTinyIR`: `-log |x|` below `2^-56`;
* `lgIR`: the shell, ISO C Annex F (F.10.5.3) on the special inputs (`lgW`).
-/
module

public import Mathri.Lgamma.F64.MidFn
public import Mathri.Lgamma.F64.Wrap
public import Mathri.Lgamma.F64.BigNeg
public import Mathri.Tgamma.F64.Fn
public import Mathri.Tgamma.F64.StirFn
public import Mathri.Erf.F32.Fn
public import Mathri.F64.HornerDD
public import Mathri.Lgamma.F64.BigFn
public import Mathri.Lgamma.F64.Tiny

@[expose] public section

namespace Mathri.Lgamma

open Mathri.IR Mathri.F64 Mathri.Tgamma FloatLib.Floats
open Mathri.Pow (pdTP pdTPIR pdTPIR_eval pdMA pdMAIR pdMAIR_eval yNotIntD yNotIntDIR
  yNotIntDIR_eval)
open Mathri.Log2 (L64Words l64KerN l64KerNIR l64KerNIR_eval l64Pre w1024 w1076 w2p52 wMinN)
open Mathri.Pow.F64.Ln (wLN2H wLN2L)
open Mathri.Erf (erfTab hornerTIR hornerTIR_evalM)

set_option linter.unusedTactic false in
private theorem evalM_nearest (pool : Nat → Binary32) {Γ : List Ty} {t : Ty} (e : Exp Γ t)
    (ρ : Env Γ) : e.evalM .nearest pool ρ = e.evalP pool ρ := by
  induction e with
  | _ => simp_all [Exp.evalM, Exp.evalP] <;> rfl

/-- `-17.5`, `2.5`, `2^1015`. -/
def wM175 : Nat := 0xc031800000000000
def w25 : Nat := 0x4004000000000000
def w1015 : Nat := 0x7f60000000000000

section
variable {Γ : List Ty}

/-- `|a|`, from its word. -/
def absIR (a : Exp Γ .f64) : Exp Γ .f64 :=
  .ofBits64 (.and (.bits64 a) (.word 0x7fffffffffffffff#64))

/-- The cell `L1` at `u` (`lgGc`), context `[u, …]`. -/
def lgL1B : Exp [.f64] (.tup [.f64, .f64]) :=
  -- y: [y, u, …]
  .let_ (.mul64 (v# 0) (.f64 w32)) <|
  -- s: [s, y, u, …]
  .let_ (.add64 (v# 0) (.f64 wMagic)) <|
  -- z: [z, s, y, u, …]
  .let_ (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wMagic))) <|
  -- i: [i, z, s, y, u, …]
  .let_ (.iadd (.trunc (.bits64 (v# 1))) (.word 16#32)) <|
  -- c0h, c0l, c1h: [c1h, c0l, c0h, i, z, …]
  .let_ (.ofBits64 (.table (lgT.getD 0 []) (v# 0))) <|
  .let_ (.ofBits64 (.table (lgT.getD 1 []) (v# 1))) <|
  .let_ (.ofBits64 (.table (lgT.getD 2 []) (v# 2))) <|
  -- z: [z, c1h, c0l, c0h, i, z, …]
  .let_ (v# 4) <|
  -- r: [r, z, c1h, c0l, c0h, i, …]
  .let_ (.add64 (.ofBits64 (.table (lgT.getD 3 []) (v# 4)))
    (.mul64 (v# 0) (hornerTIR (v# 0) (v# 4) (lgT.drop 4))))
  hddIR

/-- `lgGc` as a C function, context `[u, …]`. -/
def lgCellIR : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  .call (ps := [.f64]) "gam64_l1" .hot lgL1B (.tcons (v# 0) .tnil)

private theorem lgL1B_evalP (pool : Nat → Binary32) (u : Binary64) :
    lgL1B.evalP pool (.cons u .nil) = ((lgGc u).1, (lgGc u).2, ()) := by
  rw [← evalM_nearest]
  simp only [lgL1B, Exp.evalM, Env.get, hornerTIR_evalM, hddIR_evalM]
  rfl

theorem lgCellIR_evalP (pool : Nat → Binary32) (u : Binary64) (ρ : Env Γ) :
    (lgCellIR (Γ := Γ)).evalP pool (.cons u ρ) = ((lgGc u).1, (lgGc u).2, ()) := by
  rw [← lgL1B_evalP pool u]
  simp only [lgCellIR, Exp.evalP, Env.pushT]
  rfl

/-- `lnK`, context `[q]`. -/
def lnKB (nf : Bool) (L : L64Words) : Exp [.f64] (.tup [.f64, .f64]) :=
  -- c: [c, q]; a: [a, c, q]; x': [x', a, c, q]
  .let_ (.ult (.bits64 (v# 0)) (.word wMinN)) <|
  .let_ (.ite (v# 0) (.f64 w1076) (.f64 w1024)) <|
  .let_ (.ite (v# 1) (.mul64 (v# 2) (.f64 w2p52)) (v# 2)) <|
  -- [r2, r1, x', a, c, q]; H: [H, r2, r1, …]
  .unpack (tgL2kIR nf L) <|
  .let_ (.mul64 (v# 1) (.f64 wLN2H)) <|
  .tcons (v# 0) (.tcons (.add64 (pdTPIR nf (v# 2) (.f64 wLN2H) (v# 0))
    (.add64 (.mul64 (v# 2) (.f64 wLN2L)) (.mul64 (v# 1) (.f64 wLN2H)))) .tnil)

/-- `lnK` as a C function, context `[q, …]`. -/
def lnKIR (nf : Bool) (L : L64Words) : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  .call (ps := [.f64]) (if nf then "gam64_lnk_nofma" else "gam64_lnk") .hot (lnKB nf L)
    (.tcons (v# 0) .tnil)

private theorem lnKB_evalP (nf : Bool) (L : L64Words) (pool : Nat → Binary32) (q : Binary64) :
    (lnKB nf L).evalP pool (.cons q .nil) = ((lnK nf L q).1, (lnK nf L q).2, ()) := by
  simp only [lnKB, Exp.evalP, Env.get, Env.pushT, List.reverseAux, tgL2kIR_eval, pdTPIR_eval]
  unfold lnK mulLn2 l64Pre
  by_cases h : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits q)).toNat < wMinN.toNat
  · simp only [h, decide_true, ↓reduceIte]
  · simp only [h, decide_false, ↓reduceIte, Bool.false_eq_true]

theorem lnKIR_evalP (nf : Bool) (L : L64Words) (pool : Nat → Binary32) (q : Binary64)
    (ρ : Env Γ) :
    (lnKIR (Γ := Γ) nf L).evalP pool (.cons q ρ) = ((lnK nf L q).1, (lnK nf L q).2, ()) := by
  rw [← lnKB_evalP nf L pool q]
  simp only [lnKIR, Exp.evalP, Env.pushT]
  rfl

/-- `ln 2 × (h + l)`, then the sum, context `[l, h, …]`. -/
def ln2AddIR (nf : Bool) : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .let_ (.mul64 (v# 1) (.f64 wLN2H)) <|
  .add64 (v# 0) (.add64 (pdTPIR nf (v# 2) (.f64 wLN2H) (v# 0))
    (.add64 (.mul64 (v# 2) (.f64 wLN2L)) (.mul64 (v# 1) (.f64 wLN2H))))

theorem ln2AddIR_evalP (nf : Bool) (pool : Nat → Binary32) (h l : Binary64) (ρ : Env Γ) :
    (ln2AddIR (Γ := Γ) nf).evalP pool (.cons l (.cons h ρ)) = (mulLn2 nf h l).1 + (mulLn2 nf h l).2 := by
  simp only [ln2AddIR, Exp.evalP, Env.get, pdTPIR_eval]
  rfl

/-- `lgGz`, context `[t, …]`. -/
def lgGzIR : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  -- [g2, g1, t]; z: [z, g2, g1, t]
  .unpack lgCellIR <|
  .let_ (.lt64 (absIR (v# 2)) (.f64 wT60)) <|
  .tcons (.ite (v# 0) (.f64 0) (v# 2)) (.tcons (.ite (v# 0) (.f64 0) (v# 1)) .tnil)

theorem lgGzIR_evalP (pool : Nat → Binary32) (t : Binary64) (ρ : Env Γ) :
    (lgGzIR (Γ := Γ)).evalP pool (.cons t ρ) = ((lgGz t).1, (lgGz t).2, ()) := by
  simp only [lgGzIR, absIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, lgCellIR_evalP]
  unfold lgGz absX word64 ofW64
  simp only [f64w]
  split_ifs <;> rfl

/-- `f2sS a b`, context `[b, a, …]`. -/
def f2sSIR : Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  -- sw: [sw, b, a]; big: [big, sw, b, a]; sm: [sm, big, sw, b, a]; s: [s, sm, big, …]
  .let_ (.lt64 (absIR (v# 1)) (absIR (v# 0))) <|
  .let_ (.ite (v# 0) (v# 1) (v# 2)) <|
  .let_ (.ite (v# 1) (v# 3) (v# 2)) <|
  .let_ (.add64 (v# 1) (v# 0)) <|
  .tcons (v# 0) (.tcons (.add64 (.sub64 (v# 2) (v# 0)) (v# 1)) .tnil)

theorem f2sSIR_evalP (pool : Nat → Binary32) (a b : Binary64) (ρ : Env Γ) :
    (f2sSIR (Γ := Γ)).evalP pool (.cons b (.cons a ρ)) = ((f2sS a b).1, (f2sS a b).2, ()) := by
  simp only [f2sSIR, absIR, Exp.evalP, Env.get]
  unfold f2sS absX word64 ofW64
  rfl

/-- `lnS`, context `[a, …]`. -/
def lnSIR (nf : Bool) (L : L64Words) : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  -- [l2, l1, a]
  .unpack (lnKIR nf L) <|
  .tcons (.ite (.lt64 (v# 2) (.f64 Tgamma.wOne64)) (v# 1)
      (.ite (.lt64 (.f64 Tgamma.wOne64) (v# 2)) (v# 1) (.f64 0)))
    (.tcons (.ite (.lt64 (v# 2) (.f64 Tgamma.wOne64)) (v# 0)
      (.ite (.lt64 (.f64 Tgamma.wOne64) (v# 2)) (v# 0) (.f64 0))) .tnil)

theorem lnSIR_evalP (nf : Bool) (L : L64Words) (pool : Nat → Binary32) (a : Binary64) (ρ : Env Γ) :
    (lnSIR (Γ := Γ) nf L).evalP pool (.cons a ρ) = ((lnS nf L a).1, (lnS nf L a).2, ()) := by
  simp only [lnSIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, lnKIR_evalP]
  unfold lnS
  simp only [f64w]
  split_ifs <;> rfl

end

/-! ## The middle path -/

/-- The chain for `n ≥ 1`, context `[l, h, r, x, …]`. -/
def lgChainPIR (nf : Bool) : List ℕ → {Γ : List Ty} →
    Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64])
  | [], _ => .tcons (v# 1) (.tcons (v# 0) .tnil)
  | k :: ks, _ =>
    -- f: [f, l, h, r, x, …]; [l', h', f, l, h, r, x, …]
    .let_ (.ite (.lt64 (.f64 (mfPA.getD k 0)) (v# 2)) (.sub64 (v# 3) (.f64 (mfPC.getD k 0)))
      (.f64 Tgamma.wOne64)) <|
    .unpack (Tgamma.ddStepIR nf) <|
    -- [l', h', r, x, l', h', f, l, h, r, x, …]
    .let_ (v# 6) <| .let_ (v# 6) <| .let_ (v# 3) <| .let_ (v# 3) <|
    lgChainPIR nf ks

theorem lgChainPIR_evalP (nf : Bool) (pool : Nat → Binary32) :
    ∀ (ks : List ℕ) {Γ : List Ty} (l h r x : Binary64) (ρ : Env Γ),
      (lgChainPIR nf ks).evalP pool (.cons l (.cons h (.cons r (.cons x ρ)))) =
        ((ddChain nf (h, l) (ks.map (lgFacP x r))).1,
          (ddChain nf (h, l) (ks.map (lgFacP x r))).2, ())
  | [], _, _, _, _, _, _ => rfl
  | k :: ks, _, l, h, r, x, ρ => by
    simp only [lgChainPIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, Tgamma.ddStepIR_eval,
      lgChainPIR_evalP nf pool ks, List.map_cons, ddChain]
    rfl

/-- The chain for `n ≤ 0`, context `[l, h, r, x, …]`. -/
def lgChainNIR (nf : Bool) : List ℕ → {Γ : List Ty} →
    Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64])
  | [], _ => .tcons (v# 1) (.tcons (v# 0) .tnil)
  | k :: ks, _ =>
    .let_ (.ite (.lt64 (v# 2) (.f64 (mfNA.getD k 0))) (.sub64 (v# 3) (.f64 (mfNC.getD k 0)))
      (.f64 Tgamma.wOne64)) <|
    .unpack (Tgamma.ddStepIR nf) <|
    .let_ (v# 6) <| .let_ (v# 6) <| .let_ (v# 3) <| .let_ (v# 3) <|
    lgChainNIR nf ks

theorem lgChainNIR_evalP (nf : Bool) (pool : Nat → Binary32) :
    ∀ (ks : List ℕ) {Γ : List Ty} (l h r x : Binary64) (ρ : Env Γ),
      (lgChainNIR nf ks).evalP pool (.cons l (.cons h (.cons r (.cons x ρ)))) =
        ((ddChain nf (h, l) (ks.map (lgFacN x r))).1,
          (ddChain nf (h, l) (ks.map (lgFacN x r))).2, ())
  | [], _, _, _, _, _, _ => rfl
  | k :: ks, _, l, h, r, x, ρ => by
    simp only [lgChainNIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, Tgamma.ddStepIR_eval,
      lgChainNIR_evalP nf pool ks, List.map_cons, ddChain]
    rfl

section
variable {Γ : List Ty}

/-- `lgPi`, context `[x, …]`. -/
def lgPiIR (nf : Bool) : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  -- r: [r, x]
  .let_ (.sub64 (.add64 (v# 0) (.f64 wMagic)) (.f64 wMagic)) <|
  .ite (.lt64 (.f64 Tgamma.wHalf64) (v# 0))
    (-- [l0, h0, r, x]
      .let_ (.f64 Tgamma.wOne64) <| .let_ (.f64 0) <| lgChainPIR nf (List.range 7))
    (-- [l0, t, r, x]
      .let_ (.sub64 (v# 1) (v# 0)) <| .let_ (.f64 0) <| lgChainNIR nf (List.range 17))

theorem lgPiIR_evalP (nf : Bool) (pool : Nat → Binary32) (x : Binary64) (ρ : Env Γ) :
    (lgPiIR (Γ := Γ) nf).evalP pool (.cons x ρ) = ((lgPi nf x).1, (lgPi nf x).2, ()) := by
  simp only [lgPiIR, Exp.evalP, Env.get, lgChainPIR_evalP, lgChainNIR_evalP]
  unfold lgPi lgPosB tgTt tgR
  simp only [f64w]
  split_ifs <;> rfl

/-- `lgMidG`, context `[x, …]`. -/
def lgMidGIR (nf : Bool) (L : L64Words) : Exp (.f64 :: Γ) .f64 :=
  -- r: [r, x]; t: [t, r, x]
  .let_ (.sub64 (.add64 (v# 0) (.f64 wMagic)) (.f64 wMagic)) <|
  .let_ (.sub64 (v# 1) (v# 0)) <|
  -- [g2, g1, t, r, x]; [gl, gh, g2, g1, t, r, x]
  .unpack lgGzIR <|
  .unpack f2sSIR <|
  -- [pl, ph, x, gl, gh, g2, g1, t, r, x]
  .let_ (v# 6) <|
  .unpack (lgPiIR nf) <|
  -- pos: [pos, pl, ph, …]; a: [a, pos, pl, ph, …]
  .let_ (.lt64 (.f64 Tgamma.wHalf64) (v# 8)) <|
  .let_ (absIR (v# 2)) <|
  -- [l2, l1, a, pos, pl, ph, x, gl, gh, …]
  .unpack (lnSIR nf L) <|
  -- w: [w, l2, l1, a, pos, pl, ph, x, gl, gh, …]
  .let_ (.add64 (v# 0) (.div64 (v# 4) (v# 5))) <|
  -- A: [A, w, l2, l1, a, pos, …]; sw: [sw, A, w, l2, l1, a, pos, pl, ph, x, gl, gh, …]
  .let_ (.ite (v# 4) (v# 2) (.neg64 (v# 2))) <|
  .let_ (.ite (v# 5) (v# 1) (.neg64 (v# 1))) <|
  -- [gh, A, sw, A, w, l2, l1, a, pos, pl, ph, x, gl, gh, …]
  .let_ (v# 1) <| .let_ (v# 12) <|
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

/-- A column of the zero cells' table at `i`. -/
def zTabIR (r : ℕ) (i : Exp Γ .u32) : Exp Γ .f64 := .ofBits64 (.table (ZTb.getD r []) i)

/-- The polynomial of the zero cell `i` at `u` (`DCell.eval`), context `[u, i, …]`. -/
def zPolyIR : Exp (.f64 :: .u32 :: Γ) (.tup [.f64, .f64]) :=
  -- [c0h, u, i]; [c0l, c0h, u, i]; [c1h, c0l, c0h, u, i]; z: [z, c1h, c0l, c0h, u, i]
  .let_ (zTabIR 5 (v# 1)) <|
  .let_ (zTabIR 6 (v# 2)) <|
  .let_ (zTabIR 7 (v# 3)) <|
  .let_ (v# 3) <|
  -- r: [r, z, c1h, c0l, c0h, u, i]
  .let_ (.add64 (zTabIR 8 (v# 5)) (.mul64 (v# 0) (hornerTIR (v# 0) (v# 5) (ZTb.drop 9))))
  hddIR

/-- The zero cell of the index `i` at `x` (`zCellAt`), context `[i, x, …]`. -/
def zCellIR (nf : Bool) : Exp (.u32 :: .f64 :: Γ) .f64 :=
  -- h1: [h1, i, x]; cl: [cl, h1, i, x]; hs: [hs, cl, h1, i, x]; h2: [h2, hs, cl, h1, i, x]
  .let_ (.sub64 (v# 1) (zTabIR 0 (v# 0))) <|
  .let_ (zTabIR 1 (v# 1)) <|
  .let_ (.sub64 (v# 1) (v# 0)) <|
  .let_ (.sub64 (.sub64 (v# 2) (v# 0)) (v# 1)) <|
  -- S: [S, h2, hs, cl, h1, i, x]; u: [u, S, h2, hs, cl, h1, i, x]
  .let_ (zTabIR 3 (v# 4)) <|
  .let_ (.mul64 (v# 2) (v# 0)) <|
  -- [u, i, u, S, …]; [a2, a1, u, i, u, S, h2, hs, cl, h1, i, x]
  .let_ (v# 6) <| .let_ (v# 1) <|
  .unpack zPolyIR <|
  -- ah: [ah, a2, a1, …]; al: [al, ah, a2, a1, …]
  .let_ (.add64 (v# 1) (v# 0)) <|
  .let_ (.add64 (.sub64 (v# 2) (v# 0)) (v# 1)) <|
  -- p: [p, al, ah, a2, a1, u, i, u, S, h2, hs, cl, h1, i, x]
  .let_ (.mul64 (v# 4) (v# 1)) <|
  .add64 (v# 0) (.add64 (.add64 (pdTPIR nf (v# 5) (v# 2) (v# 0)) (.mul64 (v# 5) (v# 1)))
    (.add64 (.mul64 (.mul64 (v# 9) (v# 8)) (v# 2)) (zTabIR 4 (v# 6))))

private theorem zWs_get (i : BitVec 32) (k : ℕ) (hk : k < 18) :
    (zWs i).getD k 0 = erfTab (ZTb.getD (5 + k) []) i := by
  have hl : ZTb.length = 23 := by decide
  unfold zWs
  rw [List.getD_eq_getElem _ _ (by simp [hl]; omega), List.getD_eq_getElem _ _ (by simp [hl]; omega)]
  simp [Nat.add_comm]

private theorem zWs_drop (i : BitVec 32) :
    (zWs i).drop 4 = (ZTb.drop 9).map fun T => erfTab T i := by
  unfold zWs; rw [← List.map_drop, List.drop_drop]

theorem zPolyIR_evalP (pool : Nat → Binary32) (u : Binary64) (i : BitVec 32) (ρ : Env Γ) :
    (zPolyIR (Γ := Γ)).evalP pool (.cons u (.cons i ρ)) =
      (((⟨zWs i, 0⟩ : DCell).eval .nearest u).1, ((⟨zWs i, 0⟩ : DCell).eval .nearest u).2, ()) := by
  rw [← evalM_nearest]
  simp only [zPolyIR, zTabIR, Exp.evalM, Env.get, hornerTIR_evalM, hddIR_evalM]
  unfold DCell.eval DCell.w
  rw [zWs_get i 0 (by norm_num), zWs_get i 1 (by norm_num), zWs_get i 2 (by norm_num),
    zWs_get i 3 (by norm_num), zWs_drop]
  rfl

set_option maxRecDepth 100000 in
theorem zCellIR_evalP (nf : Bool) (pool : Nat → Binary32) (i : BitVec 32) (x : Binary64)
    (ρ : Env Γ) : (zCellIR (Γ := Γ) nf).evalP pool (.cons i (.cons x ρ)) = zCellAt nf x i := by
  simp only [zCellIR, zTabIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, zPolyIR_evalP,
    pdTPIR_eval]
  unfold zCellAt zEv zCo
  rfl

end

/-- **The middle path**, context `[x]`. -/
def lgMidIR (nf : Bool) (L : L64Words) : Exp [.f64] .f64 :=
  -- s: [s, x]; r: [r, s, x]
  .let_ (.add64 (v# 0) (.f64 wMagic)) <|
  .let_ (.sub64 (v# 0) (.f64 wMagic)) <|
  -- i: [i, r, s, x]
  .let_ (.iadd (.iadd (.trunc (.bits64 (v# 1))) (.trunc (.bits64 (v# 1))))
    (.ite (.lt64 (v# 2) (v# 0)) (.word 35#32) (.word 34#32))) <|
  .ite (.lt64 (zTabIR 2 (v# 0)) (absIR (.sub64 (v# 3) (zTabIR 0 (v# 0)))))
    (.let_ (v# 3) (lgMidGIR nf L))
    (.let_ (v# 3) <| .let_ (v# 1) <| zCellIR nf)

set_option maxRecDepth 100000 in
theorem lgMidIR_evalP (nf : Bool) (L : L64Words) (pool : Nat → Binary32) (x : Binary64) :
    (lgMidIR nf L).evalP pool (.cons x .nil) = lgMid nf L x := by
  simp only [lgMidIR, absIR, zTabIR, Exp.evalP, Env.get, lgMidGIR_evalP, zCellIR_evalP]
  unfold lgMid lgMidI lgZIdx zCo absX word64 ofW64 tgR
  rfl

/-! ## From `8.5` up, from `-17.5` down, below `2^-56` -/

section
variable {Γ : List Ty}

/-- `lgBig nf L neg y E`, context `[E, y, …]`. -/
def lgBigIR (nf : Bool) (L : L64Words) (neg : Bool) : Exp (.f64 :: .f64 :: Γ) .f64 :=
  -- P: [P, E, y]; s: [s, P, E, y]
  .let_ (.ite (.lt64 (.f64 wP500) (v# 1)) (.f64 wM520) (.f64 F64.wOne64)) <|
  .let_ (.mul64 (v# 2) (v# 0)) <|
  -- [L2, L1, y', s, P, E, y]; D: [D, L2, L1, y', s, P, E, y]
  .let_ (v# 3) <| .unpack (lnKIR nf L) <|
  .let_ (.sub64 (v# 1) (.f64 F64.wOne64)) <|
  -- ph: [ph, D, …]; pl: [pl, ph, D, L2, L1, y', s, P, E, y]
  .let_ (.mul64 (v# 4) (v# 0)) <|
  .let_ (pdTPIR nf (v# 5) (v# 1) (v# 0)) <|
  -- a: [a, pl, ph, D, L2, L1, y', s, P, E, y]
  .let_ (.add64 (v# 6) (.mul64 (if neg then .f64 Tgamma.wHalf64 else .f64 wMHalf) (v# 7))) <|
  -- q: [q, a, pl, ph, D, L2, L1, y', s, P, E, y]
  .let_ (.div64 (.f64 F64.wOne64) (v# 10)) <|
  -- m: [m, q, a, pl, ph, D, L2, L1, y', s, P, E, y]
  .let_ (.add64 (.add64 (.f64 wBgC0)
      (.mul64 (v# 0) (.sub64 (.f64 wA12) (.mul64 (.mul64 (v# 0) (v# 0)) (.f64 wA360)))))
    (.mul64 (if neg then .f64 Tgamma.wHalf64 else .f64 wMHalf) (v# 6))) <|
  .mul64 (.add64 (v# 4) (.add64 (.add64 (v# 3) (.add64 (.mul64 (v# 2) (v# 6)) (.mul64 (v# 0) (v# 10))))
      (.mul64 (v# 11) (v# 10))))
    (.ite (.lt64 (.f64 wP500) (v# 12)) (.f64 wP520) (.f64 F64.wOne64))

set_option maxRecDepth 100000 in
theorem lgBigIR_evalP (nf : Bool) (L : L64Words) (neg : Bool) (pool : Nat → Binary32)
    (y E : Binary64) (ρ : Env Γ) :
    (lgBigIR (Γ := Γ) nf L neg).evalP pool (.cons E (.cons y ρ)) = lgBig nf L neg y E := by
  simp only [lgBigIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, lnKIR_evalP, pdTPIR_eval]
  unfold lgBig lgBigZ bgP bgQ bgBig bgH bgC
  cases neg <;> rfl

end

/-- `lgPosW`: `lgPos` up to `184`, `lgBig` above; context `[x]`. -/
noncomputable def lgPosW (nf : Bool) (L : L64Words) (x : Binary64) : Binary64 :=
  if decide (f64w w184 < x) then lgBig nf L false x (f64w 0) else lgPos nf L x

def lgPosWIR (nf : Bool) (L : L64Words) : Exp [.f64] .f64 :=
  .ite (.lt64 (.f64 w184) (v# 0)) (.let_ (.f64 0) (lgBigIR nf L false))
    (.unpack (tgStirIR nf L) (ln2AddIR nf))

set_option maxRecDepth 100000 in
theorem lgPosWIR_evalP (nf : Bool) (L : L64Words) (pool : Nat → Binary32) (x : Binary64) :
    (lgPosWIR nf L).evalP pool (.cons x .nil) = lgPosW nf L x := by
  simp only [lgPosWIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, lgBigIR_evalP,
    tgStirIR_eval, ln2AddIR_evalP]
  unfold lgPosW lgPos
  rfl

/-- `lgNegW`: `lgNeg` above `-184`, `lgBigN` from there down; context `[x]`. -/
noncomputable def lgNegW (nf : Bool) (L : L64Words) (x : Binary64) : Binary64 :=
  if decide (absX x < f64w w184) then lgNeg nf L x else lgBigN nf L x

def lgNegWIR (nf : Bool) (L : L64Words) : Exp [.f64] .f64 :=
  .ite (.lt64 (absIR (v# 0)) (.f64 w184)) (.unpack (tgXIR nf L) (ln2AddIR nf))
    (-- t: [t, x]
    .let_ (.ite (.lt64 (absIR (v# 0)) (.f64 w2p51))
      (.sub64 (v# 0) (.sub64 (.add64 (v# 0) (.f64 wMagic)) (.f64 wMagic))) (.f64 Tgamma.wHalf64)) <|
    -- [g12, g11, t, x]; [g22, g21, mt, g12, g11, t, x]; [Lt2, Lt1, at, g22, g21, mt, g12, g11, t, x]
    .unpack lgCellIR <| .let_ (.neg64 (v# 2)) <| .unpack lgCellIR <|
    .let_ (absIR (v# 5)) <| .unpack (lnKIR nf L) <|
    -- E: [E, …, x] (x at 10); [E, y, E, …]
    .let_ (.add64 (.sub64 (v# 1) (.add64 (v# 7) (v# 4))) (.sub64 (v# 0) (.add64 (v# 6) (v# 3)))) <|
    .let_ (.neg64 (v# 10)) <| .let_ (v# 1) <|
    .neg64 (lgBigIR nf L true))

set_option maxRecDepth 100000 in
theorem lgNegWIR_evalP (nf : Bool) (L : L64Words) (x : Binary64) :
    (lgNegWIR nf L).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = lgNegW nf L x := by
  simp only [lgNegWIR, absIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, lgBigIR_evalP,
    tgXIR_evalP, ln2AddIR_evalP, lgCellIR_evalP, lnKIR_evalP]
  unfold lgNegW lgNeg lgBigN lgEN lgEt absX word64 ofW64
  rfl

/-- `-log |x|` below `2^-56`, context `[x]`. -/
def lgTinyIR (nf : Bool) (L : L64Words) : Exp [.f64] .f64 :=
  .let_ (absIR (v# 0)) <| .unpack (lnKIR nf L) <| .add64 (.neg64 (v# 1)) (.neg64 (v# 0))

theorem lgTinyIR_evalP (nf : Bool) (L : L64Words) (pool : Nat → Binary32) (x : Binary64) :
    (lgTinyIR nf L).evalP pool (.cons x .nil) = lgTiny nf L x := by
  simp only [lgTinyIR, absIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, lnKIR_evalP]
  unfold lgTiny absX word64 ofW64
  rfl

/-! ## The shell -/

/-- `+∞`. -/
noncomputable def lgInf : Binary64 := ofW64 0x7ff0000000000000#64

/-- **The binary64 `lgamma`**, as its program (`lgIR`) computes it. -/
noncomputable def lgW (nf : Bool) (L : L64Words) (x : Binary64) : Binary64 :=
  if decide ((word64 x &&& 0x7fffffffffffffff#64).toNat < (0x3c70000000000000#64).toNat) then
    (if decide (word64 x &&& 0x7fffffffffffffff#64 = 0#64) then lgInf else lgTiny nf L x)
  else if decide ((word64 x &&& 0x7fffffffffffffff#64).toNat < (0x7ff0000000000000#64).toNat) then
    (if decide (x < f64w w85) then
      (if decide (f64w wM175 < x) then
        (if yNotIntD (word64 x &&& 0x7fffffffffffffff#64) then lgMid nf L x
        else if decide (f64w w25 < x) then lgMid nf L x
        else if decide (f64w 0 < x) then f64w 0 else lgInf)
      else if yNotIntD (word64 x &&& 0x7fffffffffffffff#64) then lgNegW nf L x else lgInf)
    else if decide (x < f64w w1015) then lgPosW nf L x else lgInf)
  else if decide (word64 x &&& 0x7fffffffffffffff#64 = 0x7ff0000000000000#64) then lgInf
  else x + x

/-- The program, context `[x]`: the C functions `mname` (the middle path), `pname` (from `8.5`
up), `qname` (from `-17.5` down) and `tname` (below `2^-56`). -/
def lgIR (nf : Bool) (L : L64Words) (mname pname qname tname : String) : Exp [.f64] .f64 :=
  -- [b, x]; [a, b, x]
  .let_ (.bits64 (v# 0)) <|
  .let_ (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .ite (.ult (v# 0) (.word 0x3c70000000000000#64))
    (.ite (.eq (v# 0) (.word 0#64))
      (.flag .divByZero (.f64 0) (.ofBits64 (.word 0x7ff0000000000000#64)))
      (.call (ps := [.f64]) tname .dontCare (lgTinyIR nf L) (.tcons (v# 2) .tnil)))
  (.ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
    (.ite (.lt64 (v# 2) (.f64 w85))
      (.ite (.lt64 (.f64 wM175) (v# 2))
        (.ite (yNotIntDIR (v# 0))
          (.call (ps := [.f64]) mname .dontCare (lgMidIR nf L) (.tcons (v# 2) .tnil))
          (.ite (.lt64 (.f64 w25) (v# 2))
            (.call (ps := [.f64]) mname .dontCare (lgMidIR nf L) (.tcons (v# 2) .tnil))
            (.ite (.lt64 (.f64 0) (v# 2)) (.f64 0)
              (.flag .divByZero (.f64 0) (.ofBits64 (.word 0x7ff0000000000000#64))))))
        (.ite (yNotIntDIR (v# 0))
          (.call (ps := [.f64]) qname .dontCare (lgNegWIR nf L) (.tcons (v# 2) .tnil))
          (.flag .divByZero (.f64 0) (.ofBits64 (.word 0x7ff0000000000000#64)))))
      (.ite (.lt64 (v# 2) (.f64 w1015))
        (.call (ps := [.f64]) pname .dontCare (lgPosWIR nf L) (.tcons (v# 2) .tnil))
        (.flag .overflow (.f64 0x7fe0000000000000) (.ofBits64 (.word 0x7ff0000000000000#64)))))
    (.ite (.eq (v# 0) (.word 0x7ff0000000000000#64)) (.ofBits64 (.word 0x7ff0000000000000#64))
      (.add64 (v# 2) (v# 2))))

set_option maxRecDepth 100000 in
theorem lgIR_evalP (nf : Bool) (L : L64Words) (mname pname qname tname : String) (x : Binary64) :
    (lgIR nf L mname pname qname tname).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons x .nil) = lgW nf L x := by
  have hm : ∀ ρ : Env [.f64], (lgMidIR nf L).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      lgMid nf L (ρ.get .zero) := by
    intro ρ; cases ρ with | cons y ρ => cases ρ; exact lgMidIR_evalP nf L _ y
  have hp : ∀ ρ : Env [.f64], (lgPosWIR nf L).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      lgPosW nf L (ρ.get .zero) := by
    intro ρ; cases ρ with | cons y ρ => cases ρ; exact lgPosWIR_evalP nf L _ y
  have hq : ∀ ρ : Env [.f64], (lgNegWIR nf L).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      lgNegW nf L (ρ.get .zero) := by
    intro ρ; cases ρ with | cons y ρ => cases ρ; exact lgNegWIR_evalP nf L y
  have ht : ∀ ρ : Env [.f64], (lgTinyIR nf L).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      lgTiny nf L (ρ.get .zero) := by
    intro ρ; cases ρ with | cons y ρ => cases ρ; exact lgTinyIR_evalP nf L _ y
  simp only [lgIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, hm, hp, hq, ht, yNotIntDIR_eval]
  rfl

end Mathri.Lgamma
