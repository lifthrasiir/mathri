/-
The programs of the two-stage correctly rounded binary64 `sin` and `cos` (`Mathri.Sin.F64.CR.Quick`):
the first stage as a MathriIR term, any program of the same function as the second stage, called cold, and
another for the inputs outside the first stage's range (`Mathri.Sin.farFn`).
-/
module

public import Mathri.Sin.F64.CR.Quick
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000

/-- The kernel, in the context `[r, rl, rh, i]`: `(h, l)`. -/
def qkKerIR (ws : List (BitVec 64)) : Exp [.f64, .f64, .f64, .u32] (.tup [.f64, .f64]) :=
  .note (.rem "First stage kernel: h + l ~ sin(i*pi/128 + rh + rl), with r = rh + rl. The table \
      row i mod 256 holds sin and cos of i*pi/128 as sh + sl and ch + cl.") <|
    .let_ "j" (.shl (v# 3) 2)
  (.let_ "sh" (.ofBits64 (.table "" ws (v# 0)))
  (.let_ "sl" (.ofBits64 (.table "" ws (.iadd (v# 1) (.word (1#32)))))
  (.let_ "ch" (.ofBits64 (.table "" ws (.iadd (v# 2) (.word (2#32)))))
  (.let_ "cl" (.ofBits64 (.table "" ws (.iadd (v# 3) (.word (3#32)))))
  (.note (.rem "\nPolynomials: v ~ sin r - r + rl and c ~ cos r - 1.") <|
    .let_ "z" (.mul64 (v# 5) (v# 5))
  (.let_ "r3" (.mul64 (v# 6) (v# 0))
  (.let_ "z4" (.mul64 (v# 1) (v# 1))
  (.let_ "v" (.fma64 (v# 1) (.fma64 (v# 2) (.fma64 (v# 2) (.f64 wS3) (.f64 wS2)) (.f64 wS1)) (v# 9))
  (.let_ "c" (.mul64 (v# 3) (.fma64 (v# 1) (.f64 wqC6) (.fma64 (v# 3) (.f64 wqC4) (.f64 wNH))))
  (.note (.rem "\nh + he = sh + ch*rh, the head of the result and its rounding error; pe is the \
      error of the product ch*rh.") <|
    .let_ "p" (.mul64 (v# 6) (v# 12))
  (.let_ "pe" (.fma64 (v# 7) (v# 13) (.neg64 (v# 0)))
  (.let_ "h" (.add64 (v# 10) (v# 1))
  (.let_ "he" (.add64 (.sub64 (v# 11) (v# 0)) (v# 2))
    (.note (.rem "l collects all below h: he, sl, cl*rh, sh*(cos r - 1) and ch*(sin r - r + \
        rl).") <|
     .tcons (v# 1) (.tcons (.fma64 (v# 10) (v# 5) (.fma64 (v# 12) (v# 4) (.add64 (.add64 (v# 0) (v# 11)) (.fma64 (v# 9) (v# 16) (v# 2))))) .tnil)))))))))))))))

theorem qkKerIR_eval (ws : List (BitVec 64)) (i : BitVec 32) (rh rl r : Binary64) :
    (qkKerIR ws).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons r (.cons rl (.cons rh (.cons i .nil)))) =
      ((qkKer ws i rh rl r).1, (qkKer ws i rh rl r).2, ()) := by
  simp only [qkKerIR, Exp.evalP, Env.get, qkKer, qkSide, qkPoly]

/-- The kernel as a call of `trig64_quick` on `i, rh, rl, r`. -/
def qkCall {Γ : List Ty} (ws : List (BitVec 64)) (i : Exp Γ .u32) (rh rl r : Exp Γ .f64) :
    Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.u32, .f64, .f64, .f64]) (params := ["i", "rh", "rl", "r"]) "trig64_quick" .hot (qkKerIR ws)
    (.tcons i (.tcons rh (.tcons rl (.tcons r .tnil))))

theorem qkCall_eval {Γ : List Ty} (ws : List (BitVec 64)) (i : Exp Γ .u32) (rh rl r : Exp Γ .f64)
    (ρ : Env Γ) : (qkCall ws i rh rl r).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      ((qkKer ws (i.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
          (rh.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
          (rl.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
          (r.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)).1,
        (qkKer ws (i.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
          (rh.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
          (rl.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
          (r.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)).2, ()) :=
  qkKerIR_eval ws _ _ _ _

/-- Bind a pair of doubles, its second component on top. -/
def unpack2 {Γ : List Ty} {t : Ty} (e : Exp Γ (.tup [.f64, .f64])) (body : Exp (.f64 :: .f64 :: Γ) t) :
    Exp Γ t := .unpack (ts := [.f64, .f64]) (names := ["h", "l"]) e body

theorem unpack2_eval {Γ : List Ty} {t : Ty} (pool : Nat → Binary32) (e : Exp Γ (.tup [.f64, .f64]))
    (body : Exp (.f64 :: .f64 :: Γ) t) (ρ : Env Γ) :
    (unpack2 e body).evalP pool ρ =
      body.evalP pool (.cons (e.evalP pool ρ).2.1 (.cons (e.evalP pool ρ).1 ρ)) := (rfl)

/-- The second stage: the program `slow` on `x`, cold. -/
def qkSlow {Γ : List Ty} (sname : String) (slow : Exp [.f64] .f64) (x : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64]) (params := ["x"]) sname .cold slow (.tcons x .tnil)

theorem qkSlow_eval {Γ : List Ty} (pool : Nat → Binary32) (sname : String) (slow : Exp [.f64] .f64)
    (x : Exp Γ .f64) (ρ : Env Γ) :
    (qkSlow sname slow x).evalP pool ρ = slow.evalP pool (.cons (x.evalP pool ρ) .nil) := (rfl)

/-- The result `h + l` where the test and the gate pass, else `s`. -/
def qkSel (ax : BitVec 64) (h l s : Binary64) : Binary64 :=
  if BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (qkLo (ExecFloat.Binary.ofNatBits wqE) h l)) =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (qkHi (ExecFloat.Binary.ofNatBits wqE) h l)) then
    if ax.toNat < ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (h + l)) &&&
        0x7fffffffffffffff#64) + 0x0250000000000000#64).toNat then h + l
    else s
  else s

/-- `qkSel`, in the context `[l, h, r, rl, rh, kf, kf0, ax, x]`. -/
def qkSelIR (sname : String) (slow : Exp [.f64] .f64) :
    Exp [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .u64, .f64] .f64 :=
  .note (.rem "\nRounding test: y = h + l is the result if h + (l - 1.5*2^-62*h) and h + (l + \
      1.5*2^-62*h) round to the same double.") <|
    .let_ "y" (.add64 (v# 1) (v# 0))
  (.let_ "lb" (.add64 (v# 2) (.fma64 (v# 2) (.neg64 (.f64 wqE)) (v# 1)))
  (.let_ "ub" (.add64 (v# 3) (.fma64 (v# 3) (.f64 wqE) (v# 2)))
    (.ite (.expect (.eq (.bits64 (v# 1)) (.bits64 (v# 0))) true)
      (.note (.rem "The short reduction is precise enough only for |x| below about 2^37*|y|.") <|
       .ite (.expect (.ult (v# 10) (.iadd (.and (.bits64 (v# 2)) (.word (0x7fffffffffffffff#64)))
          (.word (0x0250000000000000#64)))) true)
        (v# 2) (qkSlow sname slow (v# 11)))
      (.note (.rem "The test failed: the second, full stage.")
        (qkSlow sname slow (v# 11))))))

theorem qkSelIR_eval (sname : String) (slow : Exp [.f64] .f64) (l h r rl rh kf kf0 : Binary64)
    (ax : BitVec 64) (x : Binary64) :
    (qkSelIR sname slow).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons l (.cons h (.cons r (.cons rl (.cons rh (.cons kf (.cons kf0 (.cons ax
        (.cons x .nil))))))))) =
      qkSel ax h l (slow.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)) := by
  simp only [qkSelIR, Exp.evalP, Env.get, qkSlow_eval, decide_eq_true_eq]
  rfl

/-- The row's index `i + off`. -/
def qkIdx {Γ : List Ty} (off : BitVec 32) (i : Exp Γ .u32) : Exp Γ .u32 :=
  if off = 0#32 then i else .iadd i (.word off)

theorem qkIdx_eval {Γ : List Ty} (pool : Nat → Binary32) (off : BitVec 32) (i : Exp Γ .u32)
    (ρ : Env Γ) : (qkIdx off i).evalP pool ρ = (i.evalP pool ρ : BitVec 32) + off := by
  unfold qkIdx
  split_ifs with h
  · rw [h]; exact (BitVec.add_zero _).symm
  · simp only [Exp.evalP]

/-- The whole program: `|x|` in `[lo, 2^30)` takes the first stage at the row `K + off`, and `slow` where that
does not decide; any other input takes `far`. -/
def qkIR (lo : BitVec 64) (off : BitVec 32) (ws : List (BitVec 64)) (sname fname : String)
    (slow far : Exp [.f64] .f64) : Exp [.f64] .f64 :=
  .note (.rem "Two stages: a short one with a rounding test, and a full second stage, called \
      cold, for every input the first cannot decide.") <|
    .let_ "ax" (.and (.bits64 (v# 0)) (.word (0x7fffffffffffffff#64)))
  (.ite (.expect (.ult (.isub (v# 0) (.word lo)) (.word (0x41d0000000000000#64 - lo))) true)
    (.note (.rem "\nShort reduction: x = k*pi/128 + rh + rl with k = round(x*128/pi), in the low \
        bits of kf0.") <|
      .let_ "kf0" (.fma64 (v# 1) (.f64 wMK) (.f64 wC))
    (.let_ "kf" (.sub64 (v# 0) (.f64 wC))
    (.let_ "rh" (.fma64 (v# 0) (.f64 wNP1) (v# 3))
    (.let_ "rl" (.mul64 (v# 1) (.f64 wqNP2))
    (.let_ "r" (.add64 (v# 1) (v# 0))
    (unpack2 (qkCall ws (qkIdx off (.trunc (.bits64 (v# 4)))) (v# 2) (v# 1) (v# 0))
      (qkSelIR sname slow)))))))
    (.note (.rem "\nOutside the range of the short reduction.")
      (.call (ps := [.f64]) (params := ["x"]) fname .dontCare far (.tcons (v# 1) .tnil))))

/-- The function. -/
def qkFn (name : String) (lo : BitVec 64) (off : BitVec 32) (ws : List (BitVec 64)) (sname fname : String)
    (slow far : Fn1D) : Fn1D := ⟨name, qkIR lo off ws sname fname slow.body far.body⟩

private theorem qkIR_eval (lo : BitVec 64) (off : BitVec 32) (ws : List (BitVec 64)) (sname fname : String)
    (slow far : Exp [.f64] .f64) (x : Binary64) :
    (qkIR lo off ws sname fname slow far).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      if ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - lo).toNat <
          (0x41d0000000000000#64 - lo).toNat then
        qkSel (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64)
          (qkHL ws off x).1 (qkHL ws off x).2
          (slow.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil))
      else far.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) := by
  have hK : qkHL ws off x = qkKer ws
      ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (qkRed x).1)).setWidth 32 + off)
      (qkRed x).2.1 (qkRed x).2.2.1 (qkRed x).2.2.2 := (rfl)
  rw [qkIR]
  simp only [Exp.evalP, Env.get, unpack2_eval, qkCall_eval, qkIdx_eval, qkSelIR_eval,
    decide_eq_true_eq]
  rw [hK]
  simp only [qkRed]
  rfl

private theorem fn1D_run (f : Fn1D) (x : Binary64) :
    f.run x = f.body.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) := (rfl)

theorem qkFn_run (name : String) (lo : BitVec 64) (off : BitVec 32) (ws : List (BitVec 64))
    (sname fname : String) (slow far : Fn1D) (x : Binary64) :
    (qkFn name lo off ws sname fname slow far).run x =
      if ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - lo).toNat <
          (0x41d0000000000000#64 - lo).toNat then
        qkSel (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64)
          (qkHL ws off x).1 (qkHL ws off x).2 (slow.run x)
      else far.run x := by
  rw [qkFn, fn1D_run, qkIR_eval, fn1D_run, fn1D_run]

/-- **The two-stage function**: at every input it is the value of `slow` or of `far`, or `x` is finite with
`2^-27 ≤ |x| < 2^30` and it is `sin(x + off·π/128)` rounded to nearest. -/
theorem qkFn_cases (name : String) {lo : BitVec 64} {T0 : ℕ} (hT : lo.toNat = T0 * 2 ^ 52)
    (hT1 : 996 ≤ T0) (hT2 : T0 ≤ 1000) {off : BitVec 32} {T : D1Tab}
    (hok : T.ok = true) (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true)
    (sname fname : String) (slow far : Fn1D) (x : Binary64) :
    ((qkFn name lo off T.ws sname fname slow far).run x = slow.run x ∨
        (qkFn name lo off T.ws sname fname slow far).run x = far.run x) ∨
      (Fin64 x ∧ 1 / 2 ^ 27 ≤ |val x| ∧ Fin64 ((qkFn name lo off T.ws sname fname slow far).run x) ∧
        val ((qkFn name lo off T.ws sname fname slow far).run x) =
          Model.roundAt fmt (Real.sin (val x + off.toNat * Real.pi / 128))) := by
  rw [qkFn_run]
  unfold qkSel
  split_ifs with h1 h2 h3
  · right
    have hw := toNatBits_lt64 x
    have c30 : (0x41d0000000000000#64).toNat = 1053 * 2 ^ 52 := rfl
    have cg : (0x0250000000000000#64).toNat = 37 * 2 ^ 52 := rfl
    rw [BitVec.toNat_sub, BitVec.toNat_sub, F64.word64_abs_toNat, hT, c30] at h1
    have hb : T0 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1053 * 2 ^ 52 := by omega
    have hx : Fin64 x := (fin_iff_word64 x).2 (by omega)
    have hlo := (le_abs_of_word hx (T := 996) (by norm_num) (by omega)).1
    rw [show (2 : ℝ) ^ ((996 : ℕ) - 1023 : ℤ) = 1 / 2 ^ 27 by norm_num] at hlo
    have hhi := abs_lt_of_word hx (T := 1053) (by norm_num) (by omega)
    rw [show (2 : ℝ) ^ ((1053 : ℕ) - 1023 : ℤ) = 2 ^ 30 by norm_num] at hhi
    rw [BitVec.toNat_add, F64.word64_abs_toNat, F64.word64_abs_toNat, cg] at h3
    have hg : ExecFloat.Binary.toNatBits x % 2 ^ 63 <
        ExecFloat.Binary.toNatBits ((qkHL T.ws off x).1 + (qkHL T.ws off x).2) % 2 ^ 63 +
          37 * 2 ^ 52 := by omega
    exact ⟨hx, hlo, qk_ok hok hcr hx hlo hhi h2 hg⟩
  · exact .inl (.inl rfl)
  · exact .inl (.inl rfl)
  · exact .inl (.inr rfl)

/-- **`sin`**: over correctly rounded `slow` and `far`, correctly rounded. -/
theorem qkSin_spec (name sname fname : String) {slow far : Fn1D} (hs : SinSpec64CR slow.run)
    (hf : SinSpec64CR far.run) {T : D1Tab}
    (hok : T.ok = true) (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) :
    SinSpec64CR (qkFn name 0x3e50000000000000#64 0#32 T.ws sname fname slow far).run := by
  have key := qkFn_cases name (lo := 0x3e50000000000000#64) (T0 := 997) rfl (by norm_num)
    (by norm_num) (off := 0#32) hok hcr sname fname slow far
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · rcases key x with (h | h) | ⟨-, -, h1, h2⟩
    · rw [h]; exact hs.1 x hx
    · rw [h]; exact hf.1 x hx
    · refine ⟨h1, ?_⟩
      rw [h2]; simp
  · rcases key x with (h | h) | ⟨h, -⟩
    · rw [h]; exact hs.2.1 x hx
    · rw [h]; exact hf.2.1 x hx
    · exact absurd h hx
  · rcases key x with (h | h) | ⟨-, h, -⟩
    · rw [h]; exact hs.2.2 x hx h0
    · rw [h]; exact hf.2.2 x hx h0
    · rw [h0, abs_zero] at h; norm_num at h

end Mathri.Sin
