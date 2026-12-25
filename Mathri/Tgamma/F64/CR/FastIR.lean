/-
The fast path of the correctly rounded binary64 `tgamma` (`Mathri.Tgamma.F64.CR.FastPDef`) as C
functions on the paths of `….CR.FastIRPath`: the dispatch, the tests, and the programs
`tgCrIR` and `tg64InIR` around the accurate path.

* `tgCrIR nf aname acc`: round-to-nearest, `acc` when a test fails (`tgCrM`);
* `tg64InIR nf aname acc`: the ends of an enclosure, `acc` when a test fails (`tgInM`).

`nf`: without FMA.
-/
module

public import Mathri.Tgamma.F64.CR.FastPDef
public import Mathri.Tgamma.F64.CR.FastIRPath
public import Mathri.F64.EndsSIR
import Mathri.F64.Bits
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F64 Mathri.Pow Mathri.IR Mathri.Lgamma FloatLib.Floats

set_option maxRecDepth 20000

/-- `(h, l, ie, sg)`. -/
abbrev quadT : Ty := .tup [.f64, .f64, .u64, .u64]

/-- The value of the fast path. -/
def pr4 (p : (Binary64 × Binary64) × BitVec 64 × BitVec 64) :
    Binary64 × Binary64 × BitVec 64 × BitVec 64 × Unit :=
  (p.1.1, p.1.2, p.2.1, p.2.2, ())

/-- The sign word (`tgSign`), context `[x]`. -/
def tgSignIRB : Exp [.f64] .u64 :=
  -- s: [s, x]
  .note (.rem "Sign of Gamma(x), x < 0 non-integer: from the parity of round(x) (low bit of s)") <|
  .note (.rem "and") <|
  .note (.rem "the side of t = x - round(x).") <|
  .let_ "s" (.add64 (v# 0) (.f64 0x4338000000000000)) <|
  -- t: [t, s, x]
  .let_ "t" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 0x4338000000000000))) <|
  .ite (.eq (.and (.bits64 (v# 1)) (.word 1#64)) (.word 1#64))
    (.ite (.lt64 (v# 0) (.f64 0)) (.word 0#64) (.word 0x8000000000000000#64))
    (.ite (.lt64 (v# 0) (.f64 0)) (.word 0x8000000000000000#64) (.word 0#64))

theorem tgSignIRB_eval (pool : Nat → Binary32) (x : Binary64) :
    tgSignIRB.evalP pool (.cons x .nil) = tgSign x := by
  have h1 : (f64w Mathri.Tgamma.wMagic : Binary64) = fw 0x4338000000000000 := rfl
  have h0 : (f64w Mathri.Tgamma.wZero64 : Binary64) = fw 0 := rfl
  unfold tgSignIRB tgSign tgTt tgR word64
  rw [h1, h0]
  simp only [ev_let, ev_note, ev_ite, ev_eq, ev_and, ev_bits, ev_word, ev_add, ev_sub, ev_lt,
    ev_var,
    get0, getS, ev_f64]

/-- The dispatch, context `[x]`. -/
def crPB (nf : Bool) : Exp [.f64] quadT :=
  .note (.rem "Fast path, result (h, l, ie, sg) with Gamma(x) ~ +-2^ie * (h + l):") <|
  .note (.rem "cells and recurrence for |x| < 8.5, Stirling for x >= 8.5, reflection for x <=") <|
  .note (.rem "-8.5.") <|
  .ite (.lt64 (.f64 0xc021000000000000) (v# 0))
    (.ite (.lt64 (v# 0) (.f64 0x4021000000000000))
      (.unpack (names := ["h", "l"]) (crMidIR nf (v# 0)) <|
        .tcons (v# 1) (.tcons (v# 0) (.tcons (.word 0#64) (.tcons (.word 0#64) .tnil))))
      (.unpack (names := ["h", "l", "ie"]) (crStirIR nf (v# 0)) <|
        .tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) (.tcons (.word 0#64) .tnil)))))
    (.unpack (names := ["h", "l", "ie"]) (crReflIR nf (v# 0)) <|
      .tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) (.tcons
        (.call (ps := [.f64]) (params := ["x"]) "gam64_tg_sign" .hot tgSignIRB
          (.tcons (v# 3) .tnil)) .tnil))))

theorem crPB_eval (nf : Bool) (pool : Nat → Binary32) (x : Binary64) :
    (crPB nf).evalP pool (.cons x .nil) = pr4 (tgFastP nf x) := by
  unfold crPB tgFastP
  by_cases h1 : fw 0xc021000000000000 < x
  · by_cases h2 : x < fw 0x4021000000000000
    · simp only [ev_note, ev_ite, ev_lt, ev_var, get0, ev_f64, h1, h2, decide_true, ↓reduceIte]
      simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, crMidIR_eval, pr, pr4]
    · simp only [ev_note, ev_ite, ev_lt, ev_var, get0, ev_f64, h1, h2, decide_true, decide_false,
        Bool.false_eq_true, ↓reduceIte]
      simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, crStirIR_eval, prE, pr4]
  · simp only [ev_note, ev_ite, ev_lt, ev_var, get0, ev_f64, h1, decide_false, Bool.false_eq_true,
      ↓reduceIte]
    rw [Exp.evalP.eq_def]
    simp only [Env.pushT, List.reverseAux, crReflIR_eval, prE, pr4]
    simp only [ev_tcons, ev_tnil, ev_var, getS, get0, ev_call1, tgSignIRB_eval]

def crPIR (nf : Bool) {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ quadT :=
  .call (ps := [.f64]) (params := ["x"]) (nm nf "gam64_tg_fast") .dontCare (crPB nf)
    (.tcons x .tnil)

theorem crPB_nofail (nf : Bool) : (crPB nf).hasFail = false := by
  simp [crPB, tgSignIRB, Exp.hasFail, crMidIR_nofail, crStirIR_nofail, crReflIR_nofail]

theorem crPIR_eval (nf : Bool) {Γ : List Ty} (x : Exp Γ .f64) (pool : Nat → Binary32)
    (ρ : Env Γ) : (crPIR nf x).evalP pool ρ = pr4 (tgFastP nf (x.evalP pool ρ)) := by
  unfold crPIR
  rw [ev_call1, crPB_eval]

/-! ## The tests -/

/-- `tgRange` of `ie`, context `[sg, ie, l, h, …]`, then `c`. -/
def tgRangeIR {Γ : List Ty} (c : Exp (.u64 :: .u64 :: .f64 :: .f64 :: Γ) .bool) :
    Exp (.u64 :: .u64 :: .f64 :: .f64 :: Γ) .bool :=
  .ite (.ult (.iadd (v# 1) (.word 1021#64)) (.word 2043#64)) c (.bconst false)

/-- The tests of `_cr`, context `[sg, ie, l, h, …]`. -/
def tgZivIR {Γ : List Ty} : Exp (.u64 :: .u64 :: .f64 :: .f64 :: Γ) .bool :=
  tgRangeIR (.eq
    (.bits64 (.add64 (v# 3) (.sub64 (v# 2) (.mul64 (absD (v# 3)) (.f64 0x3be0000000000000)))))
    (.bits64 (.add64 (v# 3) (.add64 (v# 2) (.mul64 (absD (v# 3)) (.f64 0x3be0000000000000))))))

/-- The tests of `_in`, context `[sg, ie, l, h, …]`. -/
def tgNearIR {Γ : List Ty} : Exp (.u64 :: .u64 :: .f64 :: .f64 :: Γ) .bool :=
  tgRangeIR (.ult
    (.and (.bits64 (.mul64 (absD (v# 3)) (.f64 0x3be0000000000000)))
      (.word 0x7fffffffffffffff#64))
    (.and (.bits64 (.add64 (.sub64 (v# 3) (.add64 (v# 3) (v# 2))) (v# 2)))
      (.word 0x7fffffffffffffff#64)))

private theorem word_beq (a b : Binary64) :
    decide (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a) =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits b)) =
      (ExecFloat.Binary.toNatBits a == ExecFloat.Binary.toNatBits b) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have := congrArg BitVec.toNat h
  rwa [word64_toNat, word64_toNat] at this

theorem tgZivIR_eval (pool : Nat → Binary32) {Γ : List Ty} (ρ : Env Γ) (h l : Binary64)
    (ie sg : BitVec 64) :
    tgZivIR.evalP pool (.cons sg (.cons ie (.cons l (.cons h ρ)))) =
      (tgRange ie && tgZiv h l) := by
  have e : tgE = fw 0x3be0000000000000 := rfl
  simp only [tgZivIR, tgRangeIR, tgRange, tgZiv, ev_ite, ev_ult, ev_iadd, ev_word, ev_eq,
    ev_bits, ev_add, ev_sub, ev_mul, absD_eval, ev_var, get0, getS, ev_f64, ev_bconst, word_beq,
    e]
  simp [BitVec.ult]

theorem tgNearIR_eval (pool : Nat → Binary32) {Γ : List Ty} (ρ : Env Γ) (h l : Binary64)
    (ie sg : BitVec 64) :
    tgNearIR.evalP pool (.cons sg (.cons ie (.cons l (.cons h ρ)))) =
      (tgRange ie && tgNear h l) := by
  have e : tgE = fw 0x3be0000000000000 := rfl
  simp only [tgNearIR, tgRangeIR, tgRange, tgNear, ev_ite, ev_ult, ev_iadd, ev_word, ev_and,
    ev_bits, ev_add, ev_sub, ev_mul, absD_eval, ev_var, get0, getS, ev_f64, ev_bconst, e]
  rw [word64_abs_toNat, word64_abs_toNat]
  simp [BitVec.ult]

/-! ## The programs -/

/-- `tgScale` of the variable `r` with `ie` and `sg`. -/
def tgScaleIR {Γ : List Ty} (r : Exp Γ .f64) (ie sg : Exp Γ .u64) : Exp Γ .f64 :=
  .note (.rem "+-2^ie * r, by adding ie to the exponent of r and applying the sign word.") <|
  .ofBits64 (.xor (.iadd (.bits64 r) (.shl ie 52)) sg)

/-- The call of the accurate path `acc` on `x`. -/
def tgAccCall {Γ : List Ty} {t : Ty} (nf : Bool) (aname : String) (acc : Exp [.f64] t)
    (x : Exp Γ .f64) : Exp Γ t :=
  .call (ps := [.f64]) (params := ["x"]) (nm nf aname) .cold acc (.tcons x .tnil)

/-- The body of `_cr`, context `[x]`. -/
def tgCrBody (nf : Bool) (aname : String) (acc : Exp [.f64] .f64) : Exp [.f64] .f64 :=
  .note (.rem "Fast path, then Ziv's test (both ends of its error bound round alike); else the") <|
  .note (.rem "accurate path.") <|
  .unpack (names := ["h", "l", "ie", "sg"]) (crPIR nf (v# 0)) <|
  .ite (.expect tgZivIR true)
    (tgScaleIR (.add64 (v# 3) (v# 2)) (v# 1) (v# 0))
    (tgAccCall nf aname acc (v# 4))

/-- `tgCrM`: the fast path when the tests pass, else the function `aname`. -/
def tgCrIR (nf : Bool) (aname : String) (acc : Exp [.f64] .f64) : Exp [.f64] .f64 :=
  .note (.rem "|x| < 2^-106 and x <= -177 go straight to the accurate path.") <|
  .ite (.lt64 (absD (v# 0)) (.f64 0x3950000000000000)) (tgAccCall nf aname acc (v# 0))
    (.ite (.lt64 (.f64 0xc066200000000000) (v# 0)) (tgCrBody nf aname acc)
      (tgAccCall nf aname acc (v# 0)))

/-- The ends of `_in`, context `[c1, c0, sg, ie, l, h, x]` (`c0`, `c1`: the ends before scaling). -/
def tgEndsIR : Exp [.f64, .f64, .u64, .u64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  -- lo: [lo, c0, c1, sg, …]
  .note (.rem "Scale the two ends and order them: they swap when the sign word is set.") <|
  .let_ "lo" (tgScaleIR (v# 1) (v# 3) (v# 2)) <|
  -- hi: [hi, lo, c1, c0, sg, …]
  .let_ "hi" (tgScaleIR (v# 1) (v# 4) (v# 3)) <|
  .ite (.eq (v# 4) (.word 0#64)) (.tcons (v# 1) (.tcons (v# 0) .tnil))
    (.tcons (v# 0) (.tcons (v# 1) .tnil))

/-- The body of `_in`, context `[x]`. -/
def tgInBody (nf : Bool) (aname : String) (acc : Exp [.f64] (.tup [.f64, .f64])) :
    Exp [.f64] (.tup [.f64, .f64]) :=
  .note (.rem "Fast path; its test passes when the sum is not too close to a binary64, else the") <|
  .note (.rem "accurate path.") <|
  .unpack (names := ["h", "l", "ie", "sg"]) (crPIR nf (v# 0)) <|
  .ite (.expect tgNearIR true)
    -- [c, sg, ie, l, h, x], then [w, c, sg, …]
    (.note (.rem "c = RN(h + l) and the sign of the error e give the two ends before scaling.") <|
     .unpack (names := ["c0", "c1"]) (.let_ "c" (.add64 (v# 3) (v# 2)) <|
      .let_ "e" (.bits64 (.add64 (.sub64 (v# 4) (v# 0)) (v# 3))) endsSIR) tgEndsIR)
    (tgAccCall nf aname acc (v# 4))

/-- `tgInM`: the ends of the enclosure when the tests pass, else the function `aname`. -/
def tg64InIR (nf : Bool) (aname : String) (acc : Exp [.f64] (.tup [.f64, .f64])) :
    Exp [.f64] (.tup [.f64, .f64]) :=
  .note (.rem "|x| < 2^-106 and x <= -177 go straight to the accurate path.") <|
  .ite (.lt64 (absD (v# 0)) (.f64 0x3950000000000000)) (tgAccCall nf aname acc (v# 0))
    (.ite (.lt64 (.f64 0xc066200000000000) (v# 0)) (tgInBody nf aname acc)
      (tgAccCall nf aname acc (v# 0)))

theorem tgScaleIR_eval (pool : Nat → Binary32) {Γ : List Ty} (r : Exp Γ .f64)
    (ie sg : Exp Γ .u64) (ρ : Env Γ) (hp : pool = fun w => ExecFloat.Binary.ofNatBits w) :
    (tgScaleIR r ie sg).evalP pool ρ =
      tgScale (r.evalP pool ρ) (ie.evalP pool ρ) (sg.evalP pool ρ) := by
  subst hp
  simp only [tgScaleIR, tgScale, Exp.evalP]

theorem tgCrIR_eval (nf : Bool) (aname : String) (acc : Exp [.f64] .f64) (x : Binary64) :
    (tgCrIR nf aname acc).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      tgCrM nf x (acc.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)) := by
  have c1 : decide (ExecFloat.Binary.abs x < fw 0x3950000000000000) =
      true → tgSkip x = true := by intro h; simp [tgSkip, h]
  unfold tgCrIR tgCrM
  by_cases h1 : ExecFloat.Binary.abs x < fw 0x3950000000000000
  · have s : tgSkip x = true := c1 (decide_eq_true h1)
    simp only [ev_note, ev_ite, ev_lt, absD_eval, ev_var, get0, ev_f64, h1, decide_true,
      ↓reduceIte, s,
      tgAccCall, ev_call1]
  by_cases h2 : fw 0xc066200000000000 < x
  · have s : tgSkip x = false := by simp [tgSkip, h1, h2]
    have b : (tgCrBody nf aname acc).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons x .nil) = if tgRange (tgFastP nf x).2.1 &&
          tgZiv (tgFastP nf x).1.1 (tgFastP nf x).1.2 then
            tgScale ((tgFastP nf x).1.1 + (tgFastP nf x).1.2) (tgFastP nf x).2.1
              (tgFastP nf x).2.2
          else acc.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) := by
      simp only [tgCrBody, Exp.evalP, Env.get, Env.pushT, List.reverseAux, crPIR_eval, pr4,
        tgZivIR_eval, tgScaleIR, tgScale, tgAccCall]
    simp only [ev_note, ev_ite, ev_lt, absD_eval, ev_var, get0, ev_f64, h1, h2, decide_true,
      decide_false,
      Bool.false_eq_true, ↓reduceIte, s, b]
  · have s : tgSkip x = true := by simp [tgSkip, h2]
    simp only [ev_note, ev_ite, ev_lt, absD_eval, ev_var, get0, ev_f64, h1, h2, decide_false,
      Bool.false_eq_true, ↓reduceIte, s, tgAccCall, ev_call1]

private theorem ends_eval (nf : Bool) (aname : String) (acc : Exp [.f64] (.tup [.f64, .f64]))
    (x : Binary64) (a : Binary64 × Binary64)
    (ha : acc.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = (a.1, a.2, ())) :
    (tgInBody nf aname acc).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      let p := tgFastP nf x
      let c := endsSF (p.1.1 + p.1.2)
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (p.1.1 - (p.1.1 + p.1.2) + p.1.2)))
      let r := if tgRange p.2.1 && tgNear p.1.1 p.1.2 then
        (if p.2.2 == 0#64 then (tgScale c.1 p.2.1 p.2.2, tgScale c.2 p.2.1 p.2.2)
          else (tgScale c.2 p.2.1 p.2.2, tgScale c.1 p.2.1 p.2.2)) else a
      (r.1, r.2, ()) := by
  have z : ∀ s : BitVec 64, decide (s = 0#64) = (s == 0#64) := fun _ => rfl
  simp only [tgInBody, tgEndsIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, crPIR_eval, pr4,
    tgNearIR_eval, endsSIR_eval, tgScaleIR, tgScale, tgAccCall, ha, z]
  split_ifs <;> rfl

theorem tg64InIR_eval (nf : Bool) (aname : String) (acc : Exp [.f64] (.tup [.f64, .f64]))
    (x : Binary64) (a : Binary64 × Binary64)
    (ha : acc.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = (a.1, a.2, ())) :
    (tg64InIR nf aname acc).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      ((tgInM nf x a).1, (tgInM nf x a).2, ()) := by
  have acall : (tgAccCall (Γ := [.f64]) nf aname acc (v# 0)).evalP
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = (a.1, a.2, ()) := by
    rw [tgAccCall, ev_call1]
    exact ha
  unfold tg64InIR tgInM
  by_cases h1 : ExecFloat.Binary.abs x < fw 0x3950000000000000
  · have s : tgSkip x = true := by simp [tgSkip, h1]
    simp only [ev_note, ev_ite, ev_lt, absD_eval, ev_var, get0, ev_f64, h1, decide_true,
      ↓reduceIte, s,
      acall]
  by_cases h2 : fw 0xc066200000000000 < x
  · have s : tgSkip x = false := by simp [tgSkip, h1, h2]
    simp only [ev_note, ev_ite, ev_lt, absD_eval, ev_var, get0, ev_f64, h1, h2, decide_true,
      decide_false,
      Bool.false_eq_true, ↓reduceIte, s, ends_eval nf aname acc x a ha]
  · have s : tgSkip x = true := by simp [tgSkip, h2]
    simp only [ev_note, ev_ite, ev_lt, absD_eval, ev_var, get0, ev_f64, h1, h2, decide_false,
      Bool.false_eq_true, ↓reduceIte, s, acall]

/-! ## Failure: only where a test fails, or the argument is skipped, and `acc` fails -/

/-- The fast path passes its tests (`p` the test of the sums). -/
noncomputable def tgPass (nf : Bool) (p : Binary64 → Binary64 → Bool) (x : Binary64) : Bool :=
  !tgSkip x && (tgRange (tgFastP nf x).2.1 && p (tgFastP nf x).1.1 (tgFastP nf x).1.2)

private theorem acc_fails {t : Ty} (nf : Bool) (aname : String) (acc : Exp [.f64] t)
    (pool : Nat → Binary32) {Γ : List Ty} (x : Exp Γ .f64) (hx : x.hasFail = false) (ρ : Env Γ) :
    (tgAccCall nf aname acc x).failsP pool ρ = acc.failsP pool (.cons (x.evalP pool ρ) .nil) := by
  have h : x.failsP pool ρ = false := Exp.failsP_of_hasFail pool _ hx ρ
  simp only [tgAccCall, Exp.failsP, Exp.evalP, Env.pushT, h, Bool.false_or]
  rfl

private theorem ite_fails (pool : Nat → Binary32) {Γ : List Ty} {t : Ty} (c : Exp Γ .bool)
    (a b : Exp Γ t) (σ : Env Γ) (hc : c.hasFail = false) :
    (Exp.ite c a b).failsP pool σ =
      if c.evalP pool σ then a.failsP pool σ else b.failsP pool σ := by
  simp only [Exp.failsP, Exp.failsP_of_hasFail pool c hc σ, Bool.false_or]

theorem tgCrIR_fails (nf : Bool) (aname : String) (acc : Exp [.f64] .f64)
    (pool : Nat → Binary32) (x : Binary64) :
    (tgCrIR nf aname acc).failsP pool (.cons x .nil) =
      (!tgPass nf tgZiv x && acc.failsP pool (.cons x .nil)) := by
  have ff : ∀ σ : Env [.f64], (crPIR nf (v# 0)).failsP pool σ = false := fun σ =>
    Exp.failsP_of_hasFail pool _ (by simp [crPIR, Exp.hasFail, crPB_nofail]) σ
  have z : ∀ σ : Env [.u64, .u64, .f64, .f64, .f64], tgZivIR.failsP pool σ = false :=
    fun σ => Exp.failsP_of_hasFail pool _ rfl σ
  have sc : ∀ σ : Env [.u64, .u64, .f64, .f64, .f64],
      (tgScaleIR (.add64 (v# 3) (v# 2)) (v# 1) (v# 0)).failsP pool σ = false :=
    fun σ => Exp.failsP_of_hasFail pool _ rfl σ
  have b : (tgCrBody nf aname acc).failsP pool (.cons x .nil) =
      (!(tgRange (tgFastP nf x).2.1 && tgZiv (tgFastP nf x).1.1 (tgFastP nf x).1.2) &&
        acc.failsP pool (.cons x .nil)) := by
    simp only [tgCrBody, Exp.failsP, Exp.evalP, Env.get, Env.pushT, List.reverseAux, ff,
      crPIR_eval, pr4, tgZivIR_eval, z, sc,
      acc_fails nf aname acc pool (v# 4) (by simp [Exp.hasFail]),
      Bool.false_or]
    cases (tgRange (tgFastP nf x).2.1 && tgZiv (tgFastP nf x).1.1 (tgFastP nf x).1.2) <;> rfl
  unfold tgCrIR tgPass tgSkip
  have k1 : (Exp.lt64 (Γ := [.f64]) (absD (v# 0)) (.f64 0x3950000000000000)).hasFail = false := by
    simp [absD, Exp.hasFail]
  have k2 : (Exp.lt64 (Γ := [.f64]) (.f64 0xc066200000000000) (v# 0)).hasFail = false := by
    simp [Exp.hasFail]
  rw [Exp.failsP, ite_fails _ _ _ _ _ k1, ite_fails _ _ _ _ _ k2]
  simp only [b, acc_fails nf aname acc pool (v# 0) (by simp [Exp.hasFail]), ev_lt, absD_eval,
    ev_var, get0, ev_f64]
  by_cases h1 : ExecFloat.Binary.abs x < fw 0x3950000000000000
  · simp [h1]
  by_cases h2 : fw 0xc066200000000000 < x
  · simp [h1, h2]
  · simp [h1, h2]

theorem tg64InIR_fails (nf : Bool) (aname : String) (acc : Exp [.f64] (.tup [.f64, .f64]))
    (pool : Nat → Binary32) (x : Binary64) :
    (tg64InIR nf aname acc).failsP pool (.cons x .nil) =
      (!tgPass nf tgNear x && acc.failsP pool (.cons x .nil)) := by
  have ff : ∀ σ : Env [.f64], (crPIR nf (v# 0)).failsP pool σ = false := fun σ =>
    Exp.failsP_of_hasFail pool _ (by simp [crPIR, Exp.hasFail, crPB_nofail]) σ
  have z : ∀ σ : Env [.u64, .u64, .f64, .f64, .f64], tgNearIR.failsP pool σ = false :=
    fun σ => Exp.failsP_of_hasFail pool _ rfl σ
  have en : ∀ σ : Env [.u64, .f64, .u64, .u64, .f64, .f64, .f64],
      (endsSIR : Exp [.u64, .f64, .u64, .u64, .f64, .f64, .f64] _).failsP pool σ = false :=
    fun σ => Exp.failsP_of_hasFail pool _ rfl σ
  have sc : ∀ σ : Env [.f64, .f64, .u64, .u64, .f64, .f64, .f64],
      tgEndsIR.failsP pool σ = false := fun σ => Exp.failsP_of_hasFail pool _ rfl σ
  have b : (tgInBody nf aname acc).failsP pool (.cons x .nil) =
      (!(tgRange (tgFastP nf x).2.1 && tgNear (tgFastP nf x).1.1 (tgFastP nf x).1.2) &&
        acc.failsP pool (.cons x .nil)) := by
    simp only [tgInBody, Exp.failsP, Exp.evalP, Env.get, Env.pushT, List.reverseAux, ff, crPIR_eval,
      pr4, tgNearIR_eval, z, en, sc, acc_fails nf aname acc pool (v# 4) (by simp [Exp.hasFail]),
      Bool.false_or, Bool.or_false]
    cases (tgRange (tgFastP nf x).2.1 && tgNear (tgFastP nf x).1.1 (tgFastP nf x).1.2) <;> rfl
  unfold tg64InIR tgPass tgSkip
  have k1 : (Exp.lt64 (Γ := [.f64]) (absD (v# 0)) (.f64 0x3950000000000000)).hasFail = false := by
    simp [absD, Exp.hasFail]
  have k2 : (Exp.lt64 (Γ := [.f64]) (.f64 0xc066200000000000) (v# 0)).hasFail = false := by
    simp [Exp.hasFail]
  rw [Exp.failsP, ite_fails _ _ _ _ _ k1, ite_fails _ _ _ _ _ k2]
  simp only [b, acc_fails nf aname acc pool (v# 0) (by simp [Exp.hasFail]), ev_lt, absD_eval,
    ev_var, get0, ev_f64]
  by_cases h1 : ExecFloat.Binary.abs x < fw 0x3950000000000000
  · simp [h1]
  by_cases h2 : fw 0xc066200000000000 < x
  · simp [h1, h2]
  · simp [h1, h2]

end Mathri.Tgamma
