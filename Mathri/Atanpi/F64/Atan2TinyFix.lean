/-
The tiny branch of the binary64 `atan2pi` (`a2pFixIR`), on `x > 0`, `|y| ≤ |x|` and
`Q = a/b ≤ 2^-55` (`a`, `b` the smaller and the larger of `|y|`, `|x|`, prescaled, `b ≥ 2^-967`),
where `atan2pi(y, x)` is `arctan(Q)/π ≤ 2^-56.6`: `Q/π` within `2^-100`, relatively, subnormal or
below the least subnormal for small `Q`. It takes the fraction as an integer, so that nothing is
rounded twice and no operation has a subnormal operand or result but the first:

    a1 = a·2^64 if a is subnormal, a otherwise              exact, normal
    A  = a1 with the exponent of 1/4, B = b with that of 1/2     A ∈ [1/4, 1/2), B ∈ [1/2, 1)
    f  = E(a1) - E(b) + 2098 (2034 after the 2^64)          Q = (A/B)·2^(f - 2097), 1 ≤ f ≤ 2043
    (p, s) = (A/B)·(1/π) as a double-double                 p in [1/16, 1/2)
    U  = p·2^65 + RN(s·2^65)                                a 64-bit integer, 2^61 ≤ U < 3·2^62
    c  = U >> 62                                            0, 1 or 2: the binade of U
    K  = max(c + f - 1079, 0)                               the exponent field of the result, less 1
    n  = C + 1 - f + K                                      the bits of U below the result's grid
    t  = U >> n                                             in two shifts, the second at most by 63

`U` is within `1` of `(Q/π)·2^(2162 - f)`. `t` counts ulps of the result (`C = 1087`) or halves of
them (`C = 1086`), and `K·2^52 + ((t + 1) >> 1)` is then the result's word (`a2pTinyRnIR`): within an
ulp as it is (`Mathri.Atanpi.a2pTiny`). Where the low `n` bits of `U` are not all zero, the result
lies strictly between `t` and `t + 1`; `atan2pi_cr` and `atan2pi_in` take `slow` otherwise
(`a2pFixOrIR`), once in about `2^8` to `2^11`.
-/
module

public import Mathri.Atanpi.F64.MulS
public import Mathri.Atan2.F64.Fn

@[expose] public section

namespace Mathri.Atanpi

open Mathri.Atan Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Atan2 (a2Norm a2NormIR Tiny64Ctx)

/-- `2^64`. -/
def w2p64 : Nat := 0x43f0000000000000

/-- The exponent field of `2^(e + 1074)`: `E(a1) - E(b) + 2098`, less `64` after the `2^64`. -/
def a2pField (sub : Bool) (w1 wb : BitVec 64) : BitVec 64 :=
  (w1 >>> 52) + (if sub then 2034#64 else 2098#64) - (wb >>> 52)

/-- `1.5·2^-13`, whose ulp is `2^-65`. -/
def wFixM : Nat := 0x3f28000000000000

/-- `U = (p + s)·2^65` as an integer. -/
def a2pFixU (k : Binary64 × Binary64) : BitVec 64 :=
  ((((bits64 k.1 &&& 0x000fffffffffffff#64) ||| 0x0010000000000000#64) <<<
      (((bits64 k.1 >>> 52) - 1010#64).toNat % 64)) + bits64 (k.2 + d64 wFixM)) -
    BitVec.ofNat 64 wFixM

/-- `K`. -/
def a2pFixK (U f : BitVec 64) : BitVec 64 :=
  if decide (((U >>> 62) + f).toNat < (1080#64).toNat) = true then 0#64 else (U >>> 62) + f - 1079#64

/-- The second shift: `n - 1`, at most `63`. -/
def a2pFixS (C f K : BitVec 64) : BitVec 64 :=
  if decide ((C - f + K).toNat < (63#64).toNat) = true then C - f + K else 63#64

/-- `t`. -/
def a2pFixT (U s : BitVec 64) : BitVec 64 := (U >>> 1) >>> (s.toNat % 64)

/-- The words `U`, `K`, `s`, `t` of the branch. -/
structure A2pFix where
  U : BitVec 64
  K : BitVec 64
  s : BitVec 64
  t : BitVec 64

/-- The words of the branch on `U` and `f`. -/
def a2pFixW (C U f : BitVec 64) : A2pFix :=
  ⟨U, a2pFixK U f, a2pFixS C f (a2pFixK U f), a2pFixT U (a2pFixS C f (a2pFixK U f))⟩

/-- Whether the low bits of `U` are all zero. -/
def A2pFix.bad (w : A2pFix) : Bool :=
  decide ((w.t <<< (w.s.toNat % 64)) <<< 1 = w.U)

/-- The words of the branch on `a`, `b`. -/
def a2pFix (fm : Bool) (C : BitVec 64) (a b : Binary64) : A2pFix :=
  let sub := decide ((bits64 a).toNat < (0x0010000000000000#64).toNat)
  let a1 := if sub then a * d64 w2p64 else a
  let A := a2Norm (bits64 a1) (bits64 a1 + 0x0010000000000000#64)
  let B := a2Norm (bits64 b) (bits64 b)
  let q := a64DivS fm A (d64 wZero64) B
  a2pFixW C (a2pFixU (ap64MulS fm (q.1, q.2))) (a2pField sub (bits64 a1) (bits64 b))

/-- The word of the result, rounded to nearest from the grid of half an ulp. -/
def A2pFix.rn (w : A2pFix) : Binary64 := d64 ((w.K <<< 52) + ((w.t + 1#64) >>> 1)).toNat

/-- The context of the branch's end:
`[t, s, n - 1, K, c + f, f, U, word(p), s, p, B, A, word(a1), a1, sub, word(b), word(a), b, a, …]`. -/
abbrev FixCtx (Γ : List Ty) : List Ty :=
  .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: .f64 :: .f64 :: .f64 :: .f64 ::
    .u64 :: .f64 :: .bool :: Tiny64Ctx Γ

/-- `b` in the context of the ends. -/
def fixVb {Γ : List Ty} : Var (FixCtx Γ) .f64 :=
  (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ (.succ (.succ .zero)))))))))))))))))

/-- `a` in the context of the ends. -/
def fixVa {Γ : List Ty} : Var (FixCtx Γ) .f64 :=
  (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
      (.succ (.succ (.succ (.succ .zero))))))))))))))))))

/-- The branch from `f` and `U` on: `body` on its words. -/
def a2pFixEndIR (C : BitVec 64) {Γ : List Ty} {t : Ty}
    (body : Exp (.u64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: Γ) t) :
    Exp (.u64 :: .u64 :: Γ) t :=
  -- [g, f, U, …]
  .let_ "g"
      (.note (.rem "K: exponent field of the result; t = U cut to twice its grid, n1 + 1 bits below it.") <|
      .iadd (.shr (v# 1) 62) (v# 0))
  -- [K, g, f, U, …]
  (.let_ "K" (.ite (.ult (v# 0) (.word 1080#64)) (.word 0#64) (.isub (v# 0) (.word 1079#64)))
  -- [n - 1, K, g, f, U, …]
  (.let_ "n1" (.iadd (.isub (.word C) (v# 2)) (v# 0))
  -- [s, n - 1, K, g, f, U, …]
  (.let_ "s" (.ite (.ult (v# 0) (.word 63#64)) (v# 0) (.word 63#64))
  -- [t, s, n - 1, K, g, f, U, …]
  (.let_ "t" (.shrv (.shr (v# 5) 1) (v# 0)) body))))

/-- `fast` where the low bits of `U` are not all zero, or `slow`. -/
def a2pFixOrIR {Γ : List Ty} {t : Ty} (slow fast : Exp (FixCtx Γ) t) : Exp (FixCtx Γ) t :=
  .ite (.eq (.shl (.shlv (v# 0) (v# 1)) 1) (v# 6)) slow fast

/-- `Mathri.Atanpi.A2pFix.rn`, with underflow (`Flag`) where it is subnormal or zero. -/
def a2pTinyRnIR {Γ : List Ty} : Exp (FixCtx Γ) .f64 :=
  -- [r, t, s, n - 1, K, …]
  .let_ "r" (.note (.rem "Round t to nearest; the bits cut off are not all zero, so it is no tie.") <|
      .iadd (.shl (v# 3) 52) (.shr (.iadd (v# 0) (.word 1#64)) 1))
    (.flag .underflow (.ofBits64 (.or (v# 0) (.word 1#64))) (.ofBits64 (v# 0)))

/-- `U` from `word(p)` and `s`. -/
def a2pFixUIR {Γ : List Ty} : Exp (.u64 :: .f64 :: Γ) .u64 :=
  .isub (.iadd (.shlv (.or (.and (v# 0) (.word 0x000fffffffffffff#64))
        (.word 0x0010000000000000#64)) (.isub (.shr (v# 0) 52) (.word 1010#64)))
      (.bits64 (.add64 (v# 1) (.f64 wFixM)))) (.word (BitVec.ofNat 64 wFixM))

/-- The branch from the double-double `(p, s)` on. -/
def a2pFixMidIR (C : BitVec 64) {Γ : List Ty} {t : Ty} (body : Exp (FixCtx Γ) t) :
    Exp (.f64 :: .f64 :: .f64 :: .f64 :: .u64 :: .f64 :: .bool :: Tiny64Ctx Γ) t :=
  -- [w, s, p, B, A, w1, a1, sub, wb, …]
  .let_ "w" (.note (.rem "p + s = (A/B)/pi; U = (p + s)*2^65, f: the exponent of a/b, biased.")
      (.bits64 (v# 1)))
  -- [U, w, s, p, …]
  (.let_ "U" a2pFixUIR
  -- [f, U, w, s, p, B, A, w1, a1, sub, wb, …]
  (.let_ "f" (.isub (.iadd (.shr (v# 6) 52) (.ite (v# 8) (.word 2034#64) (.word 2098#64)))
      (.shr (v# 9) 52))
    (a2pFixEndIR C body)))

/-- The branch, in a context `[word(b), word(a), b, a, …]`. -/
def a2pFixIR (fm : Bool) (C : BitVec 64) {Γ : List Ty} {t : Ty} (body : Exp (FixCtx Γ) t) :
    Exp (Tiny64Ctx Γ) t :=
  -- [sub, wb, wa, b, a]
  .let_ "sub" (.note (.rem "Tiny ratio: atan2(y, x)/pi ~ (a/b)/pi, its fraction as an integer U.") <|
      .ult (v# 1) (.word 0x0010000000000000#64))
  -- [a1, sub, wb, wa, b, a]
  (.let_ "a1" (.ite (v# 0) (.mul64 (v# 4) (.f64 w2p64)) (v# 4))
  -- [w1, a1, sub, wb, …]
  (.let_ "w1" (.bits64 (v# 0))
  -- [A, w1, a1, sub, wb, …]
  (.let_ "A" (.note (.rem "a1: a, scaled by 2^64 if subnormal. A in [1/4, 1/2), B in [1/2, 1).") <|
      a2NormIR (v# 0) (.iadd (v# 0) (.word 0x0010000000000000#64)))
  -- [B, A, w1, a1, sub, wb, …]
  (.let_ "B" (a2NormIR (v# 4) (v# 4))
  -- [s, p, B, A, w1, a1, sub, wb, …]
  (.unpack (names := ["p", "s"]) (ap64MulSIR fm (a64DivSIR fm (v# 1) (.f64 wZero64) (v# 0)))
    (a2pFixMidIR C body))))))

section
variable {Γ : List Ty} (ρ : Env Γ)

private theorem fixG_eval (U f : BitVec 64) :
    (Exp.iadd (.shr (v# 1) 62) (v# 0) : Exp (.u64 :: .u64 :: Γ) .u64).evalP
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons f (.cons U ρ)) = (U >>> 62) + f := rfl

private theorem fixK_eval (U f : BitVec 64) :
    (Exp.ite (.ult (v# 0) (.word 1080#64)) (.word 0#64) (.isub (v# 0) (.word 1079#64)) :
      Exp (.u64 :: Γ) .u64).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons ((U >>> 62) + f) ρ) = a2pFixK U f := rfl

private theorem fixN_eval (C K g f : BitVec 64) :
    (Exp.iadd (.isub (.word C) (v# 2)) (v# 0) : Exp (.u64 :: .u64 :: .u64 :: Γ) .u64).evalP
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons K (.cons g (.cons f ρ))) = C - f + K := rfl

private theorem fixS_eval (C f K : BitVec 64) :
    (Exp.ite (.ult (v# 0) (.word 63#64)) (v# 0) (.word 63#64) : Exp (.u64 :: Γ) .u64).evalP
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons (C - f + K) ρ) = a2pFixS C f K := rfl

private theorem fixT_eval (s n K g f U : BitVec 64) :
    (Exp.shrv (.shr (v# 5) 1) (v# 0) :
      Exp (.u64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: Γ) .u64).evalP
      (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons s (.cons n (.cons K (.cons g (.cons f (.cons U ρ)))))) = a2pFixT U s := rfl

end

private theorem a2pFixEndIR_eval (C : BitVec 64) {Γ : List Ty} {t : Ty}
    (body : Exp (.u64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: Γ) t)
    (U f : BitVec 64) (ρ : Env Γ) :
    (a2pFixEndIR C body).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons f (.cons U ρ)) =
      body.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons (a2pFixW C U f).t
          (.cons (a2pFixW C U f).s (.cons (C - f + (a2pFixW C U f).K) (.cons (a2pFixW C U f).K
            (.cons ((U >>> 62) + f) (.cons f (.cons U ρ))))))) := by
  have hK : (a2pFixW C U f).K = a2pFixK U f := rfl
  have hs : (a2pFixW C U f).s = a2pFixS C f (a2pFixK U f) := rfl
  have ht : (a2pFixW C U f).t = a2pFixT U (a2pFixS C f (a2pFixK U f)) := rfl
  unfold a2pFixEndIR
  rw [ht, hs, hK]
  rw [a64let_eval, a64note_eval, fixG_eval, a64let_eval, fixK_eval, a64let_eval, fixN_eval, a64let_eval, fixS_eval,
    a64let_eval, fixT_eval]

private theorem a2pFixUIR_eval {Γ : List Ty} (s p : Binary64) (ρ : Env Γ) :
    a2pFixUIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons (bits64 p) (.cons s ρ)) =
      a2pFixU (p, s) := rfl

private theorem fixW_eval (s p : Binary64) {Γ : List Ty} (ρ : Env Γ) :
    (Exp.bits64 (v# 1) : Exp (.f64 :: .f64 :: Γ) .u64).evalP
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons s (.cons p ρ)) = bits64 p := rfl

private theorem fixF_eval (U w : BitVec 64) (s p B A : Binary64) (w1 : BitVec 64) (a1 : Binary64)
    (sub : Bool) (wb : BitVec 64) {Γ : List Ty} (ρ : Env Γ) :
    (Exp.isub (.iadd (.shr (v# 6) 52) (.ite (v# 8) (.word 2034#64) (.word 2098#64)))
      (.shr (v# 9) 52) : Exp (.u64 :: .u64 :: .f64 :: .f64 :: .f64 :: .f64 :: .u64 :: .f64 ::
        .bool :: .u64 :: Γ) .u64).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons U (.cons w (.cons s (.cons p (.cons B (.cons A (.cons w1 (.cons a1 (.cons sub
        (.cons wb ρ)))))))))) = a2pField sub w1 wb := rfl

/-- The words `W` of the branch, in the environment of its ends. -/
def fixEnv (C : BitVec 64) (W : A2pFix) (f : BitVec 64) (s p B A : Binary64) (w1 : BitVec 64)
    (a1 : Binary64) (sub : Bool) (a b : Binary64) {Γ : List Ty} (ρ : Env Γ) : Env (FixCtx Γ) :=
  .cons W.t (.cons W.s (.cons (C - f + W.K) (.cons W.K (.cons ((W.U >>> 62) + f) (.cons f (.cons W.U
    (.cons (bits64 p) (.cons s (.cons p (.cons B (.cons A (.cons w1 (.cons a1 (.cons sub
      (.cons (bits64 b) (.cons (bits64 a) (.cons b (.cons a ρ))))))))))))))))))

private theorem a2pFixMidIR_eval (C : BitVec 64) {Γ : List Ty} {t : Ty} (body : Exp (FixCtx Γ) t)
    (s p B A : Binary64) (w1 : BitVec 64) (a1 : Binary64) (sub : Bool) (a b : Binary64) (ρ : Env Γ)
    (W : A2pFix) (hW : a2pFixW C (a2pFixU (p, s)) (a2pField sub w1 (bits64 b)) = W) :
    (a2pFixMidIR C body).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons s (.cons p (.cons B (.cons A (.cons w1 (.cons a1 (.cons sub
          (.cons (bits64 b) (.cons (bits64 a) (.cons b (.cons a ρ))))))))))) =
      body.evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (fixEnv C W (a2pField sub w1 (bits64 b)) s p B A w1 a1 sub a b ρ) := by
  subst hW
  unfold a2pFixMidIR
  rw [a64let_eval, a64note_eval, fixW_eval, a64let_eval, a2pFixUIR_eval, a64let_eval, fixF_eval]
  exact a2pFixEndIR_eval C body _ _ _

private theorem fixP_eval (fm : Bool) {Γ : List Ty} {t : Ty}
    (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) t) (A B : Binary64) (ρ : Env Γ) :
    (Exp.unpack (ts := [.f64, .f64])
      (ap64MulSIR fm (a64DivSIR fm (v# 1) (.f64 wZero64) (v# 0))) body).evalP
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons B (.cons A ρ)) =
    body.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (ap64MulS fm ((a64DivS fm A (d64 wZero64) B).1, (a64DivS fm A (d64 wZero64) B).2)).2
        (.cons (ap64MulS fm ((a64DivS fm A (d64 wZero64) B).1, (a64DivS fm A (d64 wZero64) B).2)).1
          (.cons B (.cons A ρ)))) := by
  refine (a64unpack_eval _ _ _ _).trans ?_
  rw [ap64MulSIR_eval _ fm _ _ (a64DivSIR_eval _ _ _ _ _)]
  rfl

/-- **The branch computes its words**: `body` on them, `b` and `a`. -/
theorem a2pFixIR_eval (fm : Bool) (C : BitVec 64) {Γ : List Ty} {t : Ty} (body : Exp (FixCtx Γ) t)
    (a b : Binary64) (ρ : Env Γ) :
    ∃ f s p B A w1 a1 sub, (a2pFixIR fm C body).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons (bits64 b) (.cons (bits64 a) (.cons b (.cons a ρ)))) =
      body.evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (fixEnv C (a2pFix fm C a b) f s p B A w1 a1 sub a b ρ) := by
  unfold a2pFixIR
  rw [a64let_eval, a64let_eval, a64let_eval, a64let_eval, a64let_eval]
  exact ⟨_, _, _, _, _, _, _, _, (fixP_eval fm _ _ _ _).trans
    (a2pFixMidIR_eval C body _ _ _ _ _ _ _ a b ρ _ rfl)⟩

theorem a2pFixOrIR_eval {Γ : List Ty} {t : Ty} (slow fast : Exp (FixCtx Γ) t) (C : BitVec 64)
    (W : A2pFix) (f : BitVec 64) (s p B A : Binary64) (w1 : BitVec 64) (a1 : Binary64) (sub : Bool)
    (a b : Binary64) (ρ : Env Γ) :
    (a2pFixOrIR slow fast).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (fixEnv C W f s p B A w1 a1 sub a b ρ) =
      if W.bad = true then
        slow.evalP (fun w => ExecFloat.Binary.ofNatBits w) (fixEnv C W f s p B A w1 a1 sub a b ρ)
      else fast.evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (fixEnv C W f s p B A w1 a1 sub a b ρ) := rfl

theorem a2pTinyRnIR_eval {Γ : List Ty} (C : BitVec 64)
    (W : A2pFix) (f : BitVec 64) (s p B A : Binary64) (w1 : BitVec 64) (a1 : Binary64) (sub : Bool)
    (a b : Binary64) (ρ : Env Γ) :
    a2pTinyRnIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (fixEnv C W f s p B A w1 a1 sub a b ρ) =
      W.rn := rfl

/-! ## Failures -/

private theorem let_nf {nm : String} {Γ : List Ty} {s t : Ty} (e : Exp Γ s) (b : Exp (s :: Γ) t)
    (he : e.hasFail = false) (ρ : Env Γ) :
    (Exp.let_ nm e b).failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      b.failsP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons (e.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) ρ) := by
  simp [Exp.failsP, Exp.failsP_of_hasFail _ e he]

private theorem a2pFixEndIR_fails (C : BitVec 64) {Γ : List Ty} {t : Ty}
    (body : Exp (.u64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: Γ) t)
    (U f : BitVec 64) (ρ : Env Γ) :
    (a2pFixEndIR C body).failsP (fun w => ExecFloat.Binary.ofNatBits w) (.cons f (.cons U ρ)) =
      body.failsP (fun w => ExecFloat.Binary.ofNatBits w) (.cons (a2pFixW C U f).t
          (.cons (a2pFixW C U f).s (.cons (C - f + (a2pFixW C U f).K) (.cons (a2pFixW C U f).K
            (.cons ((U >>> 62) + f) (.cons f (.cons U ρ))))))) := by
  have hK : (a2pFixW C U f).K = a2pFixK U f := rfl
  have hs : (a2pFixW C U f).s = a2pFixS C f (a2pFixK U f) := rfl
  have ht : (a2pFixW C U f).t = a2pFixT U (a2pFixS C f (a2pFixK U f)) := rfl
  unfold a2pFixEndIR
  rw [ht, hs, hK]
  rw [let_nf _ _ rfl, a64note_eval, fixG_eval, let_nf _ _ rfl, fixK_eval, let_nf _ _ rfl, fixN_eval,
    let_nf _ _ rfl, fixS_eval, let_nf _ _ rfl, fixT_eval]

private theorem a2pFixMidIR_fails (C : BitVec 64) {Γ : List Ty} {t : Ty} (body : Exp (FixCtx Γ) t)
    (s p B A : Binary64) (w1 : BitVec 64) (a1 : Binary64) (sub : Bool) (a b : Binary64) (ρ : Env Γ)
    (W : A2pFix) (hW : a2pFixW C (a2pFixU (p, s)) (a2pField sub w1 (bits64 b)) = W) :
    (a2pFixMidIR C body).failsP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons s (.cons p (.cons B (.cons A (.cons w1 (.cons a1 (.cons sub
          (.cons (bits64 b) (.cons (bits64 a) (.cons b (.cons a ρ))))))))))) =
      body.failsP (fun w => ExecFloat.Binary.ofNatBits w)
        (fixEnv C W (a2pField sub w1 (bits64 b)) s p B A w1 a1 sub a b ρ) := by
  subst hW
  unfold a2pFixMidIR
  rw [let_nf _ _ rfl, a64note_eval, fixW_eval, let_nf _ _ rfl, a2pFixUIR_eval, let_nf _ _ rfl, fixF_eval]
  exact a2pFixEndIR_fails C body _ _ _

private theorem fixP_fails (fm : Bool) {Γ : List Ty} {t : Ty}
    (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) t) (A B : Binary64) (ρ : Env Γ) :
    (Exp.unpack (ts := [.f64, .f64])
      (ap64MulSIR fm (a64DivSIR fm (v# 1) (.f64 wZero64) (v# 0))) body).failsP
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons B (.cons A ρ)) =
    body.failsP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (ap64MulS fm ((a64DivS fm A (d64 wZero64) B).1, (a64DivS fm A (d64 wZero64) B).2)).2
        (.cons (ap64MulS fm ((a64DivS fm A (d64 wZero64) B).1, (a64DivS fm A (d64 wZero64) B).2)).1
          (.cons B (.cons A ρ)))) := by
  refine (show _ = (_ || _) from rfl).trans ?_
  rw [Exp.failsP_of_hasFail _ _ (by cases fm <;> rfl), Bool.false_or,
    ap64MulSIR_eval _ fm _ _ (a64DivSIR_eval _ _ _ _ _)]
  rfl

/-- **The branch fails** where `body` does. -/
theorem a2pFixIR_fails (fm : Bool) (C : BitVec 64) {Γ : List Ty} {t : Ty} (body : Exp (FixCtx Γ) t)
    (a b : Binary64) (ρ : Env Γ) :
    ∃ f s p B A w1 a1 sub, (a2pFixIR fm C body).failsP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons (bits64 b) (.cons (bits64 a) (.cons b (.cons a ρ)))) =
      body.failsP (fun w => ExecFloat.Binary.ofNatBits w)
        (fixEnv C (a2pFix fm C a b) f s p B A w1 a1 sub a b ρ) := by
  unfold a2pFixIR
  rw [let_nf _ _ rfl, let_nf _ _ rfl, let_nf _ _ rfl, let_nf _ _ rfl, let_nf _ _ rfl]
  exact ⟨_, _, _, _, _, _, _, _, (fixP_fails fm _ _ _ _).trans
    (a2pFixMidIR_fails C body _ _ _ _ _ _ _ a b ρ _ rfl)⟩

theorem a2pFixOrIR_fails {Γ : List Ty} {t : Ty} (slow fast : Exp (FixCtx Γ) t)
    (hfast : fast.hasFail = false) (C : BitVec 64)
    (W : A2pFix) (f : BitVec 64) (s p B A : Binary64) (w1 : BitVec 64) (a1 : Binary64) (sub : Bool)
    (a b : Binary64) (ρ : Env Γ) :
    (a2pFixOrIR slow fast).failsP (fun w => ExecFloat.Binary.ofNatBits w)
        (fixEnv C W f s p B A w1 a1 sub a b ρ) =
      (W.bad && slow.failsP (fun w => ExecFloat.Binary.ofNatBits w)
        (fixEnv C W f s p B A w1 a1 sub a b ρ)) := by
  show (false || if W.bad = true then _ else fast.failsP (fun w => ExecFloat.Binary.ofNatBits w) _) = _
  rw [Exp.failsP_of_hasFail _ fast hfast, Bool.false_or]
  cases W.bad <;> rfl

end Mathri.Atanpi
