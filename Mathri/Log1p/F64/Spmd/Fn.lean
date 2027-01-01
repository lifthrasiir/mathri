/-
The SPMD form of the binary64 `log1p` programs: a tiny `x` is its own result, chosen by a select after the program.
On inputs of every magnitude half are tiny, so that of two lanes one mostly is: with an arm of its own for them
(`Mathri.Log1p.lpRestCr`, `lpRest1`) the SPMD code runs both arms behind branches that are mispredicted in most
calls. Here the lanes of a tiny `x` pass the test of the fast path and run it for nothing (`1 + x = 1`, and nothing
underflows). Scalar code is better off with the branch, whose tiny arm is short.
-/
module

public import Mathri.Log1p.F64.DDProg
public import Mathri.Log1p.F64.PnFn
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Log1p

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Log2 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

/-! ## The parts -/

/-- The test of the fast path, `|x| - lo < n` as words and `x > -1`, or `|x| < w`; `u ? n : u` is the "and",
`d ? d : t` the "or", which keep the masks at the width of a lane. -/
def lpDomSIR (lo n w : BitVec 64) : Exp [.f64] .bool :=
  .let_ "t" (lpTinyIR w) <|
  .let_ "u" (.ult (.isub (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) (.word lo)) (.word n)) <|
  .let_ "n" (.ult (.bits64 (v# 2)) (.word 0xbff0000000000000#64)) <|
  .let_ "d" (.ite (v# 1) (v# 0) (v# 1)) <|
  .ite (v# 0) (v# 0) (v# 3)

/-- `x` for `|x| < w`, else `r`. -/
def lpSelSIR (w : BitVec 64) (bd : String) (r : Exp [.f64] .f64) : Exp [.f64] .f64 :=
  .note (.rem ("|x| < " ++ bd ++ ": x itself, selected at the end. Such a lane passes the test of the fast path.")) <|
  .let_ "r" r <|
  .ite (.ult (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) (.word w)) (v# 1) (v# 0)

/-- `lpShellIR`, the tiny `x` on the fast path. -/
def lpShellSIR (q : Bool) (lo w : BitVec 64) (fast : Exp [.f64, .f64, .f64, .f64, .f64] .f64) (slow : Exp [.f64] .f64) :
    Exp [.f64] .f64 :=
  .note (.rem ("Fast path for " ++ lpLoS lo ++ " <= |x| < 2^1019, x > -1; else the slow function.")) <|
  .ite (.expect (lpDomSIR lo (0x7fa0000000000000#64 - lo) w) true)
    (.note (.rem (if q then "X + T = 1 + x, exactly up to 2^51 and within an ulp of X above." else
          "X + T = 1 + x exactly, whichever of 1 and x is larger.")) <|
       .let_ "X" (.add64 (.f64 wOne64) (v# 0))
      (.let_ "bb" (.sub64 (v# 0) (.f64 wOne64))
      (.let_ "T" (if q then .sub64 (v# 2) (v# 0) else
          .add64 (.sub64 (.f64 wOne64) (.sub64 (v# 1) (v# 0))) (.sub64 (v# 2) (v# 0)))
      (.let_ "X" (v# 2) fast))))
    slow

private theorem and_or (c u : Prop) [Decidable c] [Decidable u] :
    (if (if u then decide c else decide u) = true then (if u then decide c else decide u) else false) =
      if c then decide u else false := by
  by_cases hu : u <;> by_cases hc : c <;> simp [hu, hc]

theorem lpDomSIR_eval {lo n w : BitVec 64} {pool : Nat → Binary32} {x : Binary64} (h : ¬ lpTiny w x) :
    (lpDomSIR lo n w).evalP pool (.cons x .nil) =
      if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < (0xbff0000000000000#64).toNat then
        decide (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - lo).toNat < n.toNat)
      else false := by
  unfold lpTiny at h
  simp only [lpDomSIR, lpTinyIR, Exp.evalP, Env.get, decide_eq_true_eq, h, decide_false]
  exact and_or ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < (0xbff0000000000000#64).toNat)
    (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - lo).toNat < n.toNat)

theorem lpSelSIR_eval (w : BitVec 64) (bd : String) (r : Exp [.f64] .f64) (pool : Nat → Binary32) (x : Binary64) :
    (lpSelSIR w bd r).evalP pool (.cons x .nil) = if lpTiny w x then x else r.evalP pool (.cons x .nil) := by
  simp only [lpSelSIR, Exp.evalP, Env.get, decide_eq_true_eq]
  rfl

theorem lpShellSIR_eval {q : Bool} {lo w : BitVec 64} {fast : Exp [.f64, .f64, .f64, .f64, .f64] .f64}
    {slow : Exp [.f64] .f64} {pool : Nat → Binary32} {x : Binary64} (h : ¬ lpTiny w x) :
    (lpShellSIR q lo w fast slow).evalP pool (.cons x .nil) =
      (lpShellIR q lo fast slow).evalP pool (.cons x .nil) := by
  unfold lpShellSIR lpShellIR
  simp only [Exp.evalP, lpDomSIR_eval h, Env.get, decide_eq_true_eq]
  by_cases hu : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < (0xbff0000000000000#64).toNat
  · simp only [hu, ↓reduceIte, decide_eq_true_eq]
  · simp only [hu, ↓reduceIte, Bool.false_eq_true, ite_self]

/-- What a program of this form is worth, from the one with the tiny arm. -/
theorem selS_run {w : BitVec 64} {bd name : String} {r : Exp [.f64] .f64} {f : Binary64 → Binary64} (x : Binary64)
    (h : ¬ lpTiny w x → r.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = f x) :
    (Fn1D.mk name (lpSelSIR w bd r)).run x = if lpTiny w x then x else f x := by
  rw [fn1d_run, lpSelSIR_eval]
  split_ifs with ht
  · rfl
  · exact h ht

/-- The same around the two shells, whose slow arms agree where `x` is not tiny. -/
theorem shellS_run {q : Bool} {lo w : BitVec 64} {bd name : String}
    {fast : Exp [.f64, .f64, .f64, .f64, .f64] .f64} {s1 s2 : Exp [.f64] .f64} (x : Binary64)
    (hs : ¬ lpTiny w x → s1.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      s2.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)) :
    (Fn1D.mk name (lpSelSIR w bd (lpShellSIR q lo w fast s1))).run x =
      if lpTiny w x then x else (Fn1D.mk name (lpShellIR q lo fast s2)).run x :=
  selS_run (f := (Fn1D.mk name (lpShellIR q lo fast s2)).run) x fun ht => by
    rw [lpShellSIR_eval ht, lpShellIR_eval, fn1d_run, lpShellIR_eval]
    by_cases hd : lpDom lo x
    · rw [ite_eq_left hd, ite_eq_left hd]
    · rw [ite_eq_right hd, ite_eq_right hd]; exact hs ht

/-! ## The programs -/

/-- `ddCrFn` in this form. -/
def ddCrSFn (P : LFWords) (lo : BitVec 64) (g : Fn1D) (cold name : String) : Fn1D :=
  ⟨name, lpSelSIR 0x3c90000000000000#64 "2^-54" <| lpShellSIR false lo 0x3c90000000000000#64
    (lpDDKerIR true P (lfEndIR P (g.cold cold (v# 22)) (.add64 (v# 3) (v# 1)))) (g.cold cold (v# 0))⟩

/-- `ddP0Fn` in this form. -/
def ddP0SFn (P : LFWords) (lo : BitVec 64) (g : Fn1D) (cold name : String) : Fn1D :=
  ⟨name, lpSelSIR 0x3c50000000000000#64 "2^-58" <| lpShellSIR false lo 0x3c50000000000000#64
    (lpDDKerIR true P (lpHLIR P (.add64 (v# 2) (v# 0)))) (lpRest1IR true .fma P (g.cold cold (v# 0)))⟩

/-- `ddMidFn` in this form. -/
def ddMidSFn (q4 : Bool) (P : LFWords) (lo : BitVec 64) (g : Fn1D) (cold name : String) : Fn1D :=
  ⟨name, lpSelSIR 0x3c50000000000000#64 "2^-58" <| lpShellSIR true lo 0x3c50000000000000#64
    (dmIR true q4 P) (lpRest1IR true .fma P (g.cold cold (v# 0)))⟩

/-- `l1p64Fn` in this form. -/
def l1p64SFn (P : LR64Words) (Q : LRQ) (slow : Exp [.f64] .f64) (name : String) : Fn1D :=
  ⟨name, lpSelSIR 0x3c50000000000000#64 "2^-58" <|
    .note (.rem "Fast path for 2^-20 <= |x| < 2^1022, x > -1:") <|
    .note (.rem "log of X = RN(1 + x) stands for log1p(x).") <|
    .ite (.expect (lpDomSIR 0x3eb0000000000000#64 0x4120000000000000#64 0x3c50000000000000#64) true)
      (.let_ "X" (.add64 (.f64 wOne64) (v# 0)) (lr64FastIR P Q)) slow⟩

/-! ## They keep the promises of the programs they come from -/

private theorem restCrS {P : LFWords} {g : Fn1D} {cold : String} {x : Binary64}
    (ht : ¬ lpTiny 0x3c90000000000000#64 x) :
    (g.cold cold (v# 0) : Exp [.f64] .f64).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      (lpRestCrIR true false P (g.cold cold)).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) := by
  rw [lpRestCrIR_eval (z := g.run x) true false P fun y ρ hy => by rw [Fn1D.cold_eval, hy], Fn1D.cold_eval]
  simp only [lpRestCr, ↓reduceIte, ht, Exp.evalP, Env.get]

/-- **`cr`**. -/
theorem crS_spec {P : LFWords} {lo : BitVec 64} {g : Fn1D} {cold name : String}
    (h : Log1pSpec64CR (ddCrFn true P lo g cold name).run) : Log1pSpec64CR (ddCrSFn P lo g cold name).run := by
  have e : (ddCrSFn P lo g cold name).run = fun x => lpRestCr true false P x ((ddCrFn true P lo g cold name).run x) := by
    funext x
    unfold ddCrSFn ddCrFn
    rw [shellS_run x (restCrS (P := P))]
    simp only [lpRestCr, ↓reduceIte]
  rw [e]
  exact tiny_cr false P h

/-- A tier of this form, from the run of the program it comes from. -/
theorem pnS_of {P : LFWords} (hP : TinyOK true P 1) (hz : lpZeroOK1 true .prod P = true) {N : ℤ} (hN : 0 ≤ N)
    {f g : Binary64 → Binary64} (hf : ∀ x, f x = if lpTiny 0x3c50000000000000#64 x then x else g x)
    (hg : Log1pSpec64 g N) : Log1pSpec64 f N := by
  rw [show f = fun x => lpRest1 true .prod P x (g x) from funext hf]
  exact tiny_of le_rfl (fun x h => lpTiny_tier hP hN (fun h => absurd h.2 (by decide)) h)
    (fun x fx h0 => lpZero_spec hz fx h0) hg

private theorem restS {P : LFWords} {pool : Nat → Binary32} {x : Binary64} (slow : Exp [.f64] .f64)
    (ht : ¬ lpTiny 0x3c50000000000000#64 x) :
    (lpRest1IR true .fma P slow).evalP pool (.cons x .nil) = (lpRestPIR true .fma P slow).evalP pool (.cons x .nil) := by
  rw [lpRestPIR_eval, lpRest1IR_eval]
  exact (ite_eq_right ht).symm

/-- **`p0`**. -/
theorem p0S_spec {P : LFWords} {lo : BitVec 64} {g : Fn1D} {cold name : String} (hP : TinyOK true P 1)
    (hz : lpZeroOK1 true .prod P = true) (h : Log1pSpec64 (ddP0Fn true P lo g cold name).run 0) :
    Log1pSpec64 (ddP0SFn P lo g cold name).run 0 :=
  pnS_of hP hz le_rfl (fun x => by
    unfold ddP0SFn ddP0Fn
    exact shellS_run x (restS _)) h

/-- **A middle tier**. -/
theorem midS_spec {P : LFWords} {lo : BitVec 64} {q4 : Bool} {N : ℤ} {g : Fn1D} {cold name : String} (hN : 0 ≤ N)
    (hP : TinyOK true P 1) (hz : lpZeroOK1 true .prod P = true) (h : Log1pSpec64 (ddMidFn true q4 P lo g cold name).run N) :
    Log1pSpec64 (ddMidSFn q4 P lo g cold name).run N :=
  pnS_of hP hz hN (fun x => by
    unfold ddMidSFn ddMidFn
    exact shellS_run x (restS _)) h

/-- **The logarithm of `RN(1 + x)`**. -/
theorem l1p64S_spec {P : LFWords} {R : LR64Words} {Q : LRQ} {slow : Exp [.f64] .f64} {name : String} {N : ℤ}
    (hN : 0 ≤ N) (hP : TinyOK true P 1) (hz : lpZeroOK1 true .prod P = true)
    (h : Log1pSpec64 (l1p64Fn R Q slow name).run N) : Log1pSpec64 (l1p64SFn R Q slow name).run N :=
  pnS_of hP hz hN (fun x => selS_run x fun ht => by
    unfold l1p64Fn l1p64IR l1p64TestIR
    rw [fn1d_run]
    simp only [Exp.evalP, lpDomSIR_eval ht, Env.get, decide_eq_true_eq]
    by_cases hu : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < (0xbff0000000000000#64).toNat
    · simp only [hu, ↓reduceIte, decide_eq_true_eq]
      split_ifs <;> first | rfl | (exfalso; simp_all)
    · simp only [hu, ↓reduceIte, Bool.false_eq_true]
      rw [ite_eq_right (by simp)]) h

end Mathri.Log1p
