/-
The program of the two-stage correctly rounded binary64 `tan` (`Mathri.Tan.F64.CR.Quick`): the first
stage as a MathriIR term, and any correctly rounded `tan` as the second stage, called cold.
-/
module

public import Mathri.Tan.F64.CR.Quick
public import Mathri.Sin.F64.CR.QuickFn
public import Mathri.Tan.Spec
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Tan

open Mathri.Sin Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000

/-- The kernel, in the context `[r, rl, rh, i]`: `(q0, rr, inv)`. -/
def tqKerIR (ws : List (BitVec 64)) : Exp [.f64, .f64, .f64, .u32] (.tup [.f64, .f64, .f64]) :=
  .note (.rem "First stage: tan(a + r) ~ q0 + rr*inv, a = i*pi/128, r = rh + rl, from table row i.") <|
  .let_ "idx" (.shl (v# 3) 2)
  (.let_ "sh" (.ofBits64 (.table "" ws (v# 0)))
  (.let_ "sl" (.ofBits64 (.table "" ws (.iadd (v# 1) (.word (1#32)))))
  (.let_ "ch" (.ofBits64 (.table "" ws (.iadd (v# 2) (.word (2#32)))))
  (.let_ "cl" (.ofBits64 (.table "" ws (.iadd (v# 3) (.word (3#32)))))
  (.let_ "z" (.mul64 (v# 5) (v# 5))
  (.let_ "r3" (.mul64 (v# 6) (v# 0))
  (.note (.rem "\nCheap sin and cos of a + r (to about 2^-34) give q0 = sA/cA, and inv = q0*sA + cA ~ 1/cA") <|
   .note (.rem "without a second division, as sA^2 + cA^2 ~ 1.") <|
   .let_ "q1" (.fma64 (v# 1) (.f64 wqC4) (.f64 wNH))
  (.let_ "v1" (.fma64 (v# 1) (.f64 wtA3) (v# 8))
  (.let_ "sA" (.fma64 (v# 5) (v# 0) (.fma64 (.mul64 (v# 7) (v# 3)) (v# 1) (v# 7)))
  (.let_ "cA" (.fma64 (.neg64 (v# 8)) (v# 1) (.fma64 (.mul64 (v# 6) (v# 4)) (v# 2) (v# 6)))
  (.let_ "q0" (.div64 (v# 1) (v# 0))
  (.let_ "inv" (.fma64 (v# 0) (v# 2) (v# 1))
  (.note (.rem "\nPolynomials shared by both sides: v ~ sin(r) - r + rl, c ~ cos(r) - 1.") <|
   .let_ "z4" (.mul64 (v# 7) (v# 7))
  (.let_ "v" (.fma64 (v# 7) (.fma64 (v# 8) (.fma64 (v# 8) (.f64 wS3) (.f64 wS2)) (.f64 wS1)) (v# 15))
  (.let_ "c" (.mul64 (v# 9) (.fma64 (v# 1) (.f64 wqC6) (v# 7)))
  (.note (.rem "\nsin(a + r) as a double-double hs + ls.") <|
   .let_ "p" (.mul64 (v# 12) (v# 18))
  (.let_ "pe" (.fma64 (v# 13) (v# 19) (.neg64 (v# 0)))
  (.let_ "hs" (.add64 (v# 16) (v# 1))
  (.let_ "he" (.add64 (.sub64 (v# 17) (v# 0)) (v# 2))
  (.let_ "ls" (.fma64 (v# 16) (v# 5) (.fma64 (v# 18) (v# 4) (.add64 (.add64 (v# 0) (v# 17)) (.fma64 (v# 15) (v# 22) (v# 2)))))
  (.note (.rem "\ncos(a + r) as hc + lc: the row (ch, cl, -sh, -sl) is that of a + pi/2.") <|
   .let_ "p" (.mul64 (.neg64 (v# 19)) (v# 23))
  (.let_ "pe" (.fma64 (.neg64 (v# 20)) (v# 24) (.neg64 (v# 0)))
  (.let_ "hc" (.add64 (v# 19) (v# 1))
  (.let_ "he" (.add64 (.sub64 (v# 20) (v# 0)) (v# 2))
  (.let_ "lc" (.fma64 (.neg64 (v# 23)) (v# 10) (.fma64 (v# 21) (v# 9) (.add64 (.add64 (v# 0) (v# 20)) (.fma64 (.neg64 (v# 22)) (v# 27) (v# 2)))))
    (.note (.rem "\nrr = (hs + ls) - q0*(hc + lc), the remainder of q0, so that rr*inv corrects q0.") <|
     .tcons (v# 14) (.tcons (.add64 (.fma64 (.neg64 (v# 14)) (v# 2) (v# 7)) (.fma64 (.neg64 (v# 14)) (v# 0) (v# 5))) (.tcons (v# 13) .tnil))))))))))))))))))))))))))))

theorem tqKerIR_eval (ws : List (BitVec 64)) (i : BitVec 32) (rh rl r : Binary64) :
    (tqKerIR ws).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons r (.cons rl (.cons rh (.cons i .nil)))) =
      ((tqKer ws i rh rl r).1, (tqKer ws i rh rl r).2.1, (tqKer ws i rh rl r).2.2, ()) := by
  simp only [tqKerIR, Exp.evalP, Env.get, tqKer, tqQ, tqApx, qkSide, qkPoly]

/-- The kernel as a call of `trig64_tan_quick` on `i, rh, rl, r`. -/
def tqCall {Γ : List Ty} (ws : List (BitVec 64)) (i : Exp Γ .u32) (rh rl r : Exp Γ .f64) :
    Exp Γ (.tup [.f64, .f64, .f64]) :=
  .call (ps := [.u32, .f64, .f64, .f64]) "trig64_tan_quick" .hot (tqKerIR ws)
    (.tcons i (.tcons rh (.tcons rl (.tcons r .tnil))))
    (params := ["i", "rh", "rl", "r"])

theorem tqCall_eval {Γ : List Ty} (ws : List (BitVec 64)) (i : Exp Γ .u32) (rh rl r : Exp Γ .f64)
    (ρ : Env Γ) {q : Binary64 × Binary64 × Binary64}
    (hq : tqKer ws (i.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
      (rh.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
      (rl.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
      (r.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) = q) :
    (tqCall ws i rh rl r).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      (q.1, q.2.1, q.2.2, ()) := by
  subst hq
  exact tqKerIR_eval ws _ _ _ _

/-- Bind three doubles, the last on top. -/
def unpack3 {Γ : List Ty} {t : Ty} (e : Exp Γ (.tup [.f64, .f64, .f64]))
    (body : Exp (.f64 :: .f64 :: .f64 :: Γ) t) : Exp Γ t :=
  .unpack (names := ["q0", "rr", "inv"]) (ts := [.f64, .f64, .f64]) e body

theorem unpack3_eval {Γ : List Ty} {t : Ty} (pool : Nat → Binary32)
    (e : Exp Γ (.tup [.f64, .f64, .f64])) (body : Exp (.f64 :: .f64 :: .f64 :: Γ) t) (ρ : Env Γ) :
    (unpack3 e body).evalP pool ρ = body.evalP pool (.cons (e.evalP pool ρ).2.2.1
      (.cons (e.evalP pool ρ).2.1 (.cons (e.evalP pool ρ).1 ρ))) := (rfl)

/-- The result `RN(rr·inv + q0)` where the test and the gates pass, else `s`. -/
def tqSel (ax : BitVec 64) (q0 rr inv s : Binary64) : Binary64 :=
  if BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (qkLo (ExecFloat.Binary.ofNatBits wtE) q0 (rr * inv))) =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (qkHi (ExecFloat.Binary.ofNatBits wtE) q0 (rr * inv))) then
    if ax.toNat < ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits q0) &&&
        0x7fffffffffffffff#64) + 0x0250000000000000#64).toNat then
      if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits q0) &&& 0x7fffffffffffffff#64).toNat <
          (0x4080000000000000#64).toNat then ExecFloat.Binary.fma rr inv q0
      else s
    else s
  else s

/-- `tqSel`, in the context `[inv, rr, q0, r, rl, rh, kf, kf0, ax, x]`. -/
def tqSelIR (sname : String) (slow : Exp [.f64] .f64) :
    Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .u64, .f64] .f64 :=
  .note (.rem
      "y = RN(q0 + rr*inv). Test: q0 + (rr*inv -+ 1.25*2^-61*q0) round alike.") <|
  .let_ "y" (.fma64 (v# 1) (v# 0) (v# 2))
  (.let_ "w" (.mul64 (v# 2) (v# 1))
  (.let_ "lb" (.add64 (v# 4) (.fma64 (v# 4) (.neg64 (.f64 wtE)) (v# 0)))
  (.let_ "ub" (.add64 (v# 5) (.fma64 (v# 5) (.f64 wtE) (v# 1)))
  (.let_ "aq" (.and (.bits64 (v# 6)) (.word (0x7fffffffffffffff#64)))
    (.note (.rem
         "\nKeep y if it passes, |x| < ~2^37*|q0| and |q0| < 2^9; else the second stage.") <|
     .ite (.expect (.eq (.bits64 (v# 2)) (.bits64 (v# 1))) true)
      (.ite (.expect (.ult (v# 13) (.iadd (v# 0) (.word (0x0250000000000000#64)))) true)
        (.ite (.expect (.ult (v# 0) (.word (0x4080000000000000#64))) true)
          (v# 4) (qkSlow sname slow (v# 14)))
        (qkSlow sname slow (v# 14)))
      (qkSlow sname slow (v# 14)))))))

theorem tqSelIR_eval (sname : String) (slow : Exp [.f64] .f64)
    (inv rr q0 r rl rh kf kf0 : Binary64) (ax : BitVec 64) (x : Binary64) :
    (tqSelIR sname slow).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons inv (.cons rr (.cons q0 (.cons r (.cons rl (.cons rh (.cons kf (.cons kf0 (.cons ax
        (.cons x .nil)))))))))) =
      tqSel ax q0 rr inv (slow.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)) := by
  simp only [tqSelIR, Exp.evalP, Env.get, qkSlow_eval, decide_eq_true_eq]
  rfl

/-- The whole program: `2^-26 ≤ |x| < 2^30` takes the first stage. -/
def tqIR (ws : List (BitVec 64)) (sname : String) (slow : Exp [.f64] .f64) : Exp [.f64] .f64 :=
  .note (.rem "First stage for 2^-26 <= |x| < 2^30, the second stage for every other x.") <|
  .let_ "ax" (.and (.bits64 (v# 0)) (.word (0x7fffffffffffffff#64)))
  (.ite (.expect (.ult (.isub (v# 0) (.word (0x3e50000000000000#64)))
      (.word (0x0380000000000000#64))) true)
    (.note (.rem
         "\nCody-Waite: kf = round(x*128/pi) (low bits of kf0), rh + rl = x - kf*pi/128.") <|
     .let_ "kf0" (.fma64 (v# 1) (.f64 wMK) (.f64 wC))
    (.let_ "kf" (.sub64 (v# 0) (.f64 wC))
    (.let_ "rh" (.fma64 (v# 0) (.f64 wNP1) (v# 3))
    (.let_ "rl" (.mul64 (v# 1) (.f64 wqNP2))
    (.let_ "r" (.add64 (v# 1) (v# 0))
    (unpack3 (tqCall ws (.trunc (.bits64 (v# 4))) (v# 2) (v# 1) (v# 0))
      (tqSelIR sname slow)))))))
    (qkSlow sname slow (v# 1)))

/-- The function. -/
def tqFn (name : String) (ws : List (BitVec 64)) (sname : String) (slow : Fn1D) : Fn1D :=
  ⟨name, tqIR ws sname slow.body⟩

private theorem tqIR_eval (ws : List (BitVec 64)) (sname : String) (slow : Exp [.f64] .f64)
    (x : Binary64) :
    (tqIR ws sname slow).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      if ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) -
          0x3e50000000000000#64).toNat < (0x0380000000000000#64).toNat then
        tqSel (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64)
          (tqHL ws x).1 (tqHL ws x).2.1 (tqHL ws x).2.2
          (slow.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil))
      else slow.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) := by
  have hK : tqKer ws ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (qkRed x).1)).setWidth 32)
      (qkRed x).2.1 (qkRed x).2.2.1 (qkRed x).2.2.2 = tqHL ws x := (rfl)
  simp only [qkRed] at hK
  rw [tqIR]
  simp only [Exp.evalP, Env.get, unpack3_eval, decide_eq_true_eq, qkSlow_eval]
  rw [tqCall_eval (q := tqHL ws x) (hq := by simpa only [Exp.evalP, Env.get] using hK)]
  simp only [tqSelIR_eval]

private theorem fn1D_run (f : Fn1D) (x : Binary64) :
    f.run x = f.body.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) := (rfl)

/-- **The two-stage `tan`**: at every input the second stage's value, or `x` is finite with
`2^-26 ≤ |x|` and it is `tan x` rounded to nearest. -/
theorem tqFn_cases (name : String) {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (hw : tabRot T.ws = true)
    (sname : String) (slow : Fn1D) (x : Binary64) :
    (tqFn name T.ws sname slow).run x = slow.run x ∨
      (Fin64 x ∧ 1 / 2 ^ 26 ≤ |val x| ∧ Fin64 ((tqFn name T.ws sname slow).run x) ∧
        val ((tqFn name T.ws sname slow).run x) = Model.roundAt fmt (Real.tan (val x))) := by
  rw [tqFn, fn1D_run, tqIR_eval, fn1D_run]
  unfold tqSel
  split_ifs with h1 h2 h3 h4
  · right
    have hwx := toNatBits_lt64 x
    have c1 : (0x3e50000000000000#64).toNat = 997 * 2 ^ 52 := rfl
    have c2 : (0x0380000000000000#64).toNat = 56 * 2 ^ 52 := rfl
    have cg : (0x0250000000000000#64).toNat = 37 * 2 ^ 52 := rfl
    have ch : (0x4080000000000000#64).toNat = 1032 * 2 ^ 52 := rfl
    rw [BitVec.toNat_sub, F64.word64_abs_toNat, c1, c2] at h1
    have hb : 997 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1053 * 2 ^ 52 := by omega
    have hx : Fin64 x := (fin_iff_word64 x).2 (by omega)
    have hlo := (le_abs_of_word hx (T := 997) (by norm_num) (by omega)).1
    rw [show (2 : ℝ) ^ ((997 : ℕ) - 1023 : ℤ) = 1 / 2 ^ 26 by norm_num] at hlo
    have hhi := abs_lt_of_word hx (T := 1053) (by norm_num) (by omega)
    rw [show (2 : ℝ) ^ ((1053 : ℕ) - 1023 : ℤ) = 2 ^ 30 by norm_num] at hhi
    rw [F64.word64_abs_toNat, ch] at h4
    rw [BitVec.toNat_add, F64.word64_abs_toNat, F64.word64_abs_toNat, cg] at h3
    have hg : ExecFloat.Binary.toNatBits x % 2 ^ 63 <
        ExecFloat.Binary.toNatBits (tqHL T.ws x).1 % 2 ^ 63 + 37 * 2 ^ 52 := by omega
    exact ⟨hx, hlo, tq_ok hok hcr hw hx hlo hhi h2 hg h4⟩
  all_goals left; rfl

/-- **`tan`**: over a correctly rounded second stage, correctly rounded. -/
theorem tqFn_spec (name sname : String) {slow : Fn1D} (hs : TanSpec64CR slow.run) {T : D1Tab}
    (hok : T.ok = true) (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true)
    (hw : tabRot T.ws = true) : TanSpec64CR (tqFn name T.ws sname slow).run := by
  have key := tqFn_cases name hok hcr hw sname slow
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · rcases key x with h | ⟨-, -, h1, h2⟩
    · rw [h]; exact hs.1 x hx
    · exact ⟨h1, h2⟩
  · rcases key x with h | ⟨h, -⟩
    · rw [h]; exact hs.2.1 x hx
    · exact absurd h hx
  · rcases key x with h | ⟨-, h, -⟩
    · rw [h]; exact hs.2.2 x hx h0
    · rw [h0, abs_zero] at h; norm_num at h

end Mathri.Tan
