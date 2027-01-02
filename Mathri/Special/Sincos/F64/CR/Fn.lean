/-
The correctly rounded binary64 `sincos` in every rounding mode, with FMA or without: one reduction, one kernel
that gives `hs + ls` close to `sin x` and `hc + lc` close to `cos x` in any mode, and a rounding test for each,
which holds in any mode as well. So the path of almost every input does not ask for the mode. What a test does
not decide goes to the slow path of that function alone (`Mathri.Special.Sincos.slowFn`), called cold.
Below `2^-27` the results are `x` and `1` or their neighbours (`restFn`).
-/
module

public import Mathri.Special.Sincos.F64.CR.Slow
public import Mathri.Special.Sincos.Spec
public import Mathri.Sin.F64.AnyMode.NoFma.Fn
public import Mathri.Sin.F64.AnyMode.Spec
public import Mathri.F64.ModeEnds
public import Mathri.Sin.F64.AnyMode.NoFma.Spec
import Mathri.Cos.F64.AnyMode.NoFma.Spec
import Mathri.Sin.F64.AnyMode.FullSpec
import Mathri.Cos.F64.CR.Acc
import Mathri.Sin.F64.CR.Tiny
import Mathri.F64.ModeDD
import Mathri.F64.ModeOut
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Word
import Mathri.F64.Class

@[expose] public section

namespace Mathri.Special.Sincos

open Mathri.IR Mathri.Sin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The rounding test -/

/-- `h + l` moved down and up by `E·h`, in the mode `m`, with FMA or without. -/
def bnd (fma : Bool) (m : Mode) (E h l : Binary64) : Binary64 × Binary64 :=
  if fma then (ExecFloat.Binary.add h (ExecFloat.Binary.fma h (-E) l m) m,
    ExecFloat.Binary.add h (ExecFloat.Binary.fma h E l m) m)
  else (lbDD m (ExecFloat.Binary.mul h E m) h l, ubDD m (ExecFloat.Binary.mul h E m) h l)

/-- `bnd`, on `[l, h]`. -/
def bndIR (fma : Bool) (wE : Nat) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "Rounding test, in any mode: h + l moved down and up by more than its error. If the two are equal, \
      they are the result.") <|
  if fma then .tcons (.add64 (v# 1) (.fma64 (v# 1) (.neg64 (.f64 wE)) (v# 0)))
    (.tcons (.add64 (v# 1) (.fma64 (v# 1) (.f64 wE) (v# 0))) .tnil)
  else .let_ "w" (.mul64 (v# 1) (.f64 wE))
    (.tcons (.add64 (v# 2) (.sub64 (v# 1) (v# 0))) (.tcons (.add64 (v# 2) (.add64 (v# 1) (v# 0))) .tnil))

theorem bndIR_evalM (fma : Bool) (wE : Nat) (m : Mode) (pool : Nat → Binary32) (h l : Binary64) :
    (bndIR fma wE).evalM m pool (.cons l (.cons h .nil)) =
      ((bnd fma m (ExecFloat.Binary.ofNatBits wE) h l).1, (bnd fma m (ExecFloat.Binary.ofNatBits wE) h l).2, ()) := by
  cases fma <;> rfl

/-- The two ends are finite. -/
private theorem bnd_fin {fma : Bool} {m : Mode} {E h l : Binary64} {v e B : ℝ} (H : NearDD E h l v e B) :
    Fin64 (bnd fma m E h l).1 := by
  obtain ⟨fh, fl, fE, hE, he1, hB0, hBe, hv, hl, h1, h2⟩ := H
  have v0 := abs_nonneg v
  have he0 : 0 ≤ e := by linarith only [hB0, hBe]
  have hB : B * |v| ≤ 1 * |v| := mul_le_mul_of_nonneg_right (by linarith only [he1, hBe]) v0
  have big : 64 * (2 : ℝ) ^ (900 : ℤ) ≤ 2 ^ (1023 : ℤ) := by
    rw [show (64 : ℝ) = 2 ^ (6 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have one : (1 : ℝ) ≤ 2 ^ (900 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  have hη : 2 * η ≤ 1 := by unfold η; norm_num
  have hu : 2 * u ≤ 1 := by rw [u_eq]; norm_num
  generalize (2 : ℝ) ^ (900 : ℤ) = T at h2 big one
  have hh : |val h| ≤ 3 * T := by
    have a := abs_le_of_sub hv
    have b : |val h| ≤ |val h + val l| + |val l| := by
      have := abs_sub (val h + val l) (val l); rwa [add_sub_cancel_right] at this
    linarith only [a, b, hB, hl, h2, v0]
  have hhe : |val h * e| ≤ 3 * T := by
    rw [abs_mul, abs_of_nonneg he0]
    have := mul_le_mul hh (show e ≤ 1 by linarith only [he1]) he0 (by linarith only [one])
    linarith only [this]
  have hl' : |val l| ≤ T := by linarith only [hl, h2, v0]
  have grow : ∀ {y z : ℝ}, |y - z| ≤ 2 * u * |z| + 2 * η → |y| ≤ 2 * |z| + 1 := by
    intro y z h
    have a := abs_le_of_sub h
    have b := mul_le_mul_of_nonneg_right hu (abs_nonneg z)
    linarith only [a, b, hη]
  cases fma
  · obtain ⟨f1, r1⟩ := mulM_err m fh fE (by rw [hE]; linarith only [hhe, big, one])
    rw [hE] at r1
    have b1 := grow r1
    have c1 := abs_sub (val l) (val (ExecFloat.Binary.mul h E m))
    obtain ⟨f2, r2⟩ := subM_err m fl f1 (by linarith only [c1, b1, hhe, hl', big, one])
    have b2 := grow r2
    have c2 := abs_add_le (val h) (val (ExecFloat.Binary.sub l (ExecFloat.Binary.mul h E m) m))
    exact (addM_spec m fh f2 (by linarith only [c2, b2, c1, b1, hhe, hl', hh, big, one])).1
  · have e1 : |val h * val (-E) + val l| ≤ 4 * T := by
      rw [val_neg fE, hE, mul_neg]
      have := abs_add_le (-(val h * e)) (val l)
      rw [abs_neg] at this
      linarith only [this, hhe, hl']
    obtain ⟨f1, r1⟩ := fmaM_val m fh (neg_fin fE) fl (by linarith only [e1, big, one])
    have r1' := roundAtM_err m (val h * val (-E) + val l)
    rw [← r1] at r1'
    have b1 := grow r1'
    have c2 := abs_add_le (val h) (val (ExecFloat.Binary.fma h (-E) l m))
    exact (addM_spec m fh f1 (by linarith only [c2, b1, e1, hh, big, one])).1

/-- **The test**: two equal ends are the value rounded in the mode. -/
theorem bnd_spec {fma : Bool} {m : Mode} {E h l : Binary64} {v e B : ℝ} (H : NearDD E h l v e B)
    (hc : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (bnd fma m E h l).1) =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (bnd fma m E h l).2)) :
    IsRound m v (bnd fma m E h l).1 := by
  have nn : (bnd fma m E h l).1 ≠ ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat := fun h' => by
    have := bnd_fin (fma := fma) (m := m) H
    rw [h'] at this
    exact absurd this (by decide +kernel)
  cases fma
  · have h1 := zivDDN_spec m H
    have e : zivDDN m E h l = (bnd false m E h l).1 := ite_eq_left hc
    rw [e] at h1
    exact h1.resolve_left nn
  · have h1 := zivDD_spec m H.fh H.fl H.fE H.hE H.he1 H.hB0
      (by have := H.hBe; have := H.hB0; linarith only [H.hBe, H.hB0]) H.hv H.hl H.h1 H.h2
    have e : zivDD m E h l = (bnd true m E h l).1 := ite_eq_left hc
    rw [e] at h1
    exact h1.resolve_left nn

/-! ## The other inputs -/

/-- `3·2^52`, the word of `2^-1020`. -/
def wSub : BitVec 64 := 0x0030000000000000#64

/-- Below `2^-27`, the infinities and NaN. -/
def restFn (name sname cname : String) (S C : Fn1D) : Fn1DI := ⟨name,
  .note (.rem "|x| < 2^-27, the infinities and NaN.") <|
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word (0x7fffffffffffffff#64)))
    (.ite (.expect .isRn true)
      (.ite (.ult (v# 0) (.word wAnLo))
        (.note (.rem "To nearest, x and 1.") <|
          .flag .underflow (v# 2) (.tcons (v# 2) (.tcons (.f64 0x3ff0000000000000) .tnil)))
        nanEndsIR)
      (.ite (.expect (.ult (.isub (v# 0) (.word wSub)) (.word (wAnLo - wSub))) true)
        (.note (.rem "In the other modes sin x is just below x in magnitude, and cos x just below 1.") <|
          .tcons (subStepIR false (v# 1) (v# 2)) (.tcons (oneStepIR false (v# 0)) .tnil))
        (.note (.rem "Zero, |x| < 2^-1020, the infinities and NaN.") <|
          .tcons (.call (ps := [.f64]) (params := ["x"]) sname .cold S.body (.tcons (v# 2) .tnil))
          (.tcons (.call (ps := [.f64]) (params := ["x"]) cname .cold C.body (.tcons (v# 2) .tnil)) .tnil)))))⟩

theorem restFn_nearest (name sname cname : String) (S C : Fn1D) (x : Binary64) :
    (restFn name sname cname S C).runM .nearest x =
      if alt64Cond wAnLo x then (x, ExecFloat.Binary.ofNatBits 0x3ff0000000000000)
      else (ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat,
        ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat) := by
  unfold restFn Fn1DI.runM alt64Cond nanEndsIR
  simp only [Exp.evalM, Env.get, decide_true, ite_true, decide_eq_true_eq]
  split_ifs <;> rfl

/-- `|x|` in `[2^-1020, 2^-27)`. -/
def inStep (x : Binary64) : Prop :=
  ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - wSub).toNat < (wAnLo - wSub).toNat

instance (x : Binary64) : Decidable (inStep x) := by unfold inStep; infer_instance

theorem restFn_directed (name sname cname : String) (S C : Fn1D) {m : Mode} (hm : m ≠ .nearest) (x : Binary64) :
    (restFn name sname cname S C).runM m x =
      if inStep x then (subStepM m false x, oneStepM m false) else (S.runM m x, C.runM m x) := by
  unfold restFn Fn1DI.runM Fn1D.runM
  by_cases h : inStep x
  · have h1 := h
    unfold inStep at h1
    have hs := subStepIR_evalM m (fun w => ExecFloat.Binary.ofNatBits w) false (v# 1) (v# 2)
      (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64)
        (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) : Env [.u64, .u64, .f64]) rfl
    have ho := oneStepIR_evalM m (fun w => ExecFloat.Binary.ofNatBits w) false (v# 0)
      (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64)
        (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) : Env [.u64, .u64, .f64]) (by
        simp only [Exp.evalM, Env.get]
        rw [BitVec.toNat_sub, show wSub.toNat = 3 * 2 ^ 52 from rfl,
          show (wAnLo - wSub).toNat = 993 * 2 ^ 52 from rfl] at h1
        have := (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).isLt
        omega)
    simp only [Exp.evalM, Env.get, hm, decide_false, Bool.false_eq_true, ite_false, h1, decide_true, ite_true, h]
    simp only [Exp.evalM, Env.get] at hs ho
    rw [hs, ho]
  · have h1 := h
    unfold inStep at h1
    simp only [Exp.evalM, Env.get, hm, decide_false, Bool.false_eq_true, ite_false, h1, h]
    rfl

/-! ## The program -/

/-- The result of a test, `s` if it does not decide. -/
def tested (fma : Bool) (m : Mode) (E h l s : Binary64) : Binary64 :=
  if BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (bnd fma m E h l).1) =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (bnd fma m E h l).2) then (bnd fma m E h l).1 else s

/-- The name of the test of the first kernel. -/
def boundsName (fma : Bool) : String := if fma then "trig64_any_bounds" else "trig64_any_nf_bounds"

/-- `tested` of `h` and `l`, over the program `S` of `x`; `bname` names the test. -/
def testedIR {Γ : List Ty} (fma : Bool) (wE : Nat) (bname sname : String) (S : Exp [.f64] .f64) (h l : Exp Γ .f64)
    (x : Exp (.f64 :: .f64 :: Γ) .f64) : Exp Γ .f64 :=
  .unpack (ts := [.f64, .f64]) (names := ["lb", "ub"])
    (.call (ps := [.f64, .f64]) (params := ["h", "l"]) bname .hot
      (bndIR fma wE) (.tcons h (.tcons l .tnil)))
    (.ite (.expect (.eq (.bits64 (v# 1)) (.bits64 (v# 0))) true) (v# 1)
      (.call (ps := [.f64]) (params := ["x"]) sname .cold S (.tcons x .tnil)))

/-- The names of the functions the program calls: reduction, kernel, the two slow paths, the rest. -/
structure Names where
  red : String
  ker : String
  sin : String
  cos : String
  rest : String

/-- The body around the programs of its parts. -/
def crBody (fma : Bool) (wE : Nat) (n : Names) (red : Exp [.u64, .u64, .f64] (.tup [.u32, .f64, .f64]))
    (ker : Exp [.f64, .f64, .u32] (.tup [.f64, .f64, .f64, .f64])) (S C : Exp [.f64] .f64)
    (rest : Exp [.f64] (.tup [.f64, .f64])) : Exp [.f64] (.tup [.f64, .f64]) :=
  .note (.rem "In any rounding mode: sin x ~ hs + ls and cos x ~ hc + lc, each with a rounding test.") <|
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word (0x7fffffffffffffff#64)))
    (.ite (.expect (.ult (.isub (v# 0) (.word wAnLo)) (.word (wAnInf - wAnLo))) true)
      (.unpack (ts := [.u32, .f64, .f64]) (names := ["i", "rh", "rl"])
        (.call (ps := [.f64, .u64, .u64]) (params := ["x", "ux", "ax"]) n.red .hot red
          (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil))))
      (.unpack (ts := [.f64, .f64, .f64, .f64]) (names := ["hs", "ls", "hc", "lc"])
        (.call (ps := [.u32, .f64, .f64]) (params := ["i", "rh", "rl"]) n.ker .hot ker
          (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil))))
        -- [lc, hc, ls, hs, rl, rh, i, ax, ux, x]
        (.let_ "sinx" (testedIR fma wE (boundsName fma) n.sin S (v# 3) (v# 2) (v# 11))
        (.let_ "cosx" (testedIR fma wE (boundsName fma) n.cos C (v# 2) (v# 1) (v# 12))
          (.tcons (v# 1) (.tcons (v# 0) .tnil))))))
      (.call (ps := [.f64]) (params := ["x"]) n.rest .dontCare rest (.tcons (v# 2) .tnil))))

theorem testedIR_evalM {Γ : List Ty} (fma : Bool) (wE : Nat) (bname sname : String) (S : Exp [.f64] .f64)
    (h l : Exp Γ .f64) (x : Exp (.f64 :: .f64 :: Γ) .f64) (m : Mode) (pool : Nat → Binary32) (ρ : Env Γ)
    {X : Binary64} (hX : ∀ a b : Binary64, x.evalM m pool (.cons b (.cons a ρ)) = X) :
    (testedIR fma wE bname sname S h l x).evalM m pool ρ =
      tested fma m (ExecFloat.Binary.ofNatBits wE) (h.evalM m pool ρ) (l.evalM m pool ρ)
        (S.evalM m pool (.cons X .nil)) := by
  have e := bndIR_evalM fma wE m pool (h.evalM m pool ρ) (l.evalM m pool ρ)
  unfold testedIR tested
  simp only [Exp.evalM]
  erw [e]
  simp only [Env.pushT, List.reverseAux, Env.get, decide_eq_true_eq]
  rw [hX]

/-- `|x|` in `[2^-27, 2^1024)`. -/
def inMid (x : Binary64) : Prop :=
  ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - wAnLo).toNat < (wAnInf - wAnLo).toNat

instance (x : Binary64) : Decidable (inMid x) := by unfold inMid; infer_instance

theorem crBody_evalM (fma : Bool) (wE : Nat) (n : Names) {red : Exp [.u64, .u64, .f64] (.tup [.u32, .f64, .f64])}
    {ker : Exp [.f64, .f64, .u32] (.tup [.f64, .f64, .f64, .f64])} {S C : Exp [.f64] .f64}
    {rest : Exp [.f64] (.tup [.f64, .f64])} (m : Mode) (pool : Nat → Binary32) (x : Binary64) {i : BitVec 32}
    {rh rl hs ls hc lc : Binary64} (e1 : red.evalM m pool (env3 x) = (i, rh, rl, ()))
    (e2 : ker.evalM m pool (.cons rl (.cons rh (.cons i .nil))) = (hs, ls, hc, lc, ())) :
    (crBody fma wE n red ker S C rest).evalM m pool (.cons x .nil) =
      if inMid x then (tested fma m (ExecFloat.Binary.ofNatBits wE) hs ls (S.evalM m pool (.cons x .nil)),
        tested fma m (ExecFloat.Binary.ofNatBits wE) hc lc (C.evalM m pool (.cons x .nil)), ())
      else rest.evalM m pool (.cons x .nil) := by
  unfold env3 at e1
  unfold crBody inMid
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  split_ifs
  · erw [e1]
    simp only [Env.pushT, List.reverseAux, Env.get]
    erw [e2]
    rw [testedIR_evalM (X := x) (hX := fun _ _ => rfl)]
    rw [testedIR_evalM (X := x) (hX := fun _ _ => rfl)]
    rfl
  · rfl

/-! ## The promise -/

theorem mid_iff (x : Binary64) : inMid x ↔ Fin64 x ∧ ¬ alt64Cond wAnLo x := by
  have hw := toNatBits_lt64 x
  have hf := fin_iff_word64 x
  refine Iff.trans ?_ (and_congr_left' hf).symm
  unfold inMid alt64Cond
  rw [BitVec.toNat_sub, word64_abs_toNat, show wAnLo.toNat = 996 * 2 ^ 52 from rfl,
    show (wAnInf - wAnLo).toNat = 1051 * 2 ^ 52 from rfl]
  omega

private theorem step_iff (x : Binary64) : inStep x ↔ alt64Cond wAnLo x ∧ ¬ alt64Cond 0x0030000000000000#64 x := by
  have hw := toNatBits_lt64 x
  unfold inStep alt64Cond
  rw [BitVec.toNat_sub, word64_abs_toNat, show wAnLo.toNat = 996 * 2 ^ 52 from rfl, show wSub.toNat = 3 * 2 ^ 52 from rfl,
    show (wAnLo - wSub).toNat = 993 * 2 ^ 52 from rfl, show (0x0030000000000000#64).toNat = 3 * 2 ^ 52 from rfl]
  omega

/-- To nearest, a rounding of a value of at most 1 is a finite rounding. -/
theorem rn_of_isRound {v : ℝ} (hv : |v| ≤ 1) {y : Binary64} (h : IsRound .nearest v y) :
    Fin64 y ∧ val y = Model.roundAt fmt v := by
  have g : OnGrid (1 : ℝ) := by simpa using onGrid_int 1 (by norm_num)
  obtain ⟨a, b⟩ := abs_le.1 hv
  have c := roundAtM_between .nearest (onGrid_neg g) g a b
  have one : (1 : ℝ) ≤ maxR := by
    rw [maxR, posMax_eq]
    have : (1 : ℝ) ≤ 2 ^ (971 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
    nlinarith only [this]
  have hle : |Model.roundAt fmt v .nearest| ≤ maxR := (abs_le.2 ⟨c.1, c.2⟩).trans one
  unfold IsRound at h
  rw [ite_eq_left hle] at h
  exact ⟨h.1, h.2.1⟩

/-- `cos x` is just below `1`. -/
private theorem cos_just_below {X : ℝ} (h0 : X ≠ 0) (hlt : |X| < 1 / 2 ^ 27) :
    0 < (Real.cos X - 1) * (-1) ∧ |Real.cos X - 1| ≤ 1 / 2 ^ 54 := by
  have h1 := Real.one_sub_sq_div_two_le_cos (x := X)
  have h2 : Real.cos X < 1 := by
    have p := Real.pi_gt_three
    obtain ⟨a, b⟩ := abs_lt.1 hlt
    exact lt_of_le_of_ne (Real.cos_le_one X) fun h => h0 ((Real.cos_eq_one_iff_of_lt_of_lt
      (by linarith only [a, p]) (by linarith only [b, p])).1 h)
  have h3 : X ^ 2 ≤ 1 / 2 ^ 27 * (1 / 2 ^ 27) := by
    rw [← sq_abs, sq]; exact mul_le_mul hlt.le hlt.le (abs_nonneg _) (by norm_num)
  refine ⟨by linarith only [h2], ?_⟩
  rw [abs_of_neg (by linarith only [h2])]
  linarith only [h1, h3]

/-- **The program keeps the promise in every mode**, on any reduction and kernel that come near the two values in
every mode, over two slow paths that keep theirs. -/
theorem cr_spec {f : Binary64 → Binary64 × Binary64} {fma : Bool} {m : Mode} {E : Binary64} {e B : ℝ}
    {hl : Binary64 → (Binary64 × Binary64) × Binary64 × Binary64} {S C : Fn1D} {name sname cname : String}
    (hf : ∀ x, f x = if inMid x then (tested fma m E (hl x).1.1 (hl x).1.2 (S.runM m x),
      tested fma m E (hl x).2.1 (hl x).2.2 (C.runM m x)) else (restFn name sname cname S C).runM m x)
    (ns : ∀ x, Fin64 x → 1 / 2 ^ 27 ≤ |val x| → NearDD E (hl x).1.1 (hl x).1.2 (Real.sin (val x)) e B)
    (nc : ∀ x, Fin64 x → 1 / 2 ^ 27 ≤ |val x| → NearDD E (hl x).2.1 (hl x).2.2 (Real.cos (val x)) e B)
    (rn : m = .nearest → SinSpec64CR (S.runM .nearest) ∧ Cos.CosSpec64CR (C.runM .nearest))
    (rd : m = .down ∨ m = .up ∨ m = .towardZero → Spec64Dir m fun x => (S.runM m x, C.runM m x)) :
    Spec64CRM m f := by
  have mid : ∀ {x : Binary64}, Fin64 x → ¬ alt64Cond wAnLo x →
      ((f x).1 = S.runM m x ∨ IsRound m (Real.sin (val x)) (f x).1) ∧
        ((f x).2 = C.runM m x ∨ IsRound m (Real.cos (val x)) (f x).2) := by
    intro x hx h
    have hlo := (anLo_cond hx).2 h
    rw [hf, ite_eq_left ((mid_iff x).2 ⟨hx, h⟩)]
    constructor
    · dsimp only [tested]
      split_ifs with h1
      exacts [.inr (bnd_spec (ns x hx hlo) h1), .inl rfl]
    · dsimp only [tested]
      split_ifs with h1
      exacts [.inr (bnd_spec (nc x hx hlo) h1), .inl rfl]
  have out : ∀ {x : Binary64}, ¬ (Fin64 x ∧ ¬ alt64Cond wAnLo x) → f x = (restFn name sname cname S C).runM m x := by
    intro x h; rw [hf, ite_eq_right (mt (mid_iff x).1 h)]
  have zero : ∀ {x : Binary64}, Fin64 x → val x = 0 → alt64Cond wAnLo x ∧ ¬ inStep x := by
    intro x hx h0
    have h : alt64Cond wAnLo x := by
      by_contra h
      have := (anLo_cond hx).2 h
      rw [h0, abs_zero] at this; norm_num at this
    refine ⟨h, fun h1 => ?_⟩
    have := ge_of_not_tiny hx ((step_iff x).1 h1).2
    rw [h0, abs_zero] at this
    exact absurd this (not_le.2 (two_zpow_pos _))
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · subst hm
    obtain ⟨rs, rc⟩ := rn rfl
    have nan : ∀ {x : Binary64}, ¬ Fin64 x → f x = (ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat,
        ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat) := by
      intro x hx
      rw [out (fun h => hx h.1), restFn_nearest,
        ite_eq_right (c := alt64Cond wAnLo x) (fun h => hx (anInf_cond (lt_trans h (by decide))))]
    have low : ∀ {x : Binary64}, alt64Cond wAnLo x → f x = (x, ExecFloat.Binary.ofNatBits 0x3ff0000000000000) := by
      intro x h; rw [out (fun h' => h'.2 h), restFn_nearest, ite_eq_left h]
    refine ⟨⟨fun x hx => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩, fun x hx => ?_, fun x hx => ?_⟩
    · by_cases h : alt64Cond wAnLo x
      · dsimp only; rw [low h]
        refine ⟨hx, ?_⟩
        change val x = _
        by_cases h0 : val x = 0
        · rw [h0, Real.sin_zero]; exact (Model.roundAt_zero fmt .nearest).symm
        · exact (roundAt_sin_tiny64 (onGrid_val hx) h0
            (((anLo_cond hx).1 h).trans (by norm_num))).symm
      · rcases (mid hx h).1 with h1 | h1
        · dsimp only; rw [h1]; exact rs.1 x hx
        · exact rn_of_isRound (Real.abs_sin_le_one _) h1
    · dsimp only; rw [nan hx]; decide +kernel
    · dsimp only; rw [low (zero hx h0).1]
    · by_cases h : alt64Cond wAnLo x
      · dsimp only; rw [low h]
        obtain ⟨f1, v1⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
        push_cast at v1
        exact ⟨f1, v1.trans (Cos.roundAt_cos_tiny64 ((anLo_cond hx).1 h)).symm⟩
      · rcases (mid hx h).2 with h1 | h1
        · dsimp only; rw [h1]; exact rc.1 x hx
        · exact rn_of_isRound (Real.abs_cos_le_one _) h1
    · dsimp only; rw [nan hx]; decide +kernel
  · have hn : m ≠ .nearest := by rintro rfl; simp at hm
    obtain ⟨ds, dc, dn, dz⟩ := rd hm
    have step : ∀ {x : Binary64}, inStep x → f x = (subStepM m false x, oneStepM m false) := by
      intro x h
      rw [out (fun h' => h'.2 ((step_iff x).1 h).1), restFn_directed _ _ _ _ _ hn, ite_eq_left h]
    have slow : ∀ {x : Binary64}, ¬ (Fin64 x ∧ ¬ alt64Cond wAnLo x) → ¬ inStep x → f x = (S.runM m x, C.runM m x) := by
      intro x h h'
      rw [out h, restFn_directed _ _ _ _ _ hn, ite_eq_right h']
    have low : ∀ {x : Binary64}, Fin64 x → inStep x → val x ≠ 0 ∧ |val x| < 1 / 2 ^ 27 ∧ (2 : ℝ) ^ (-1020 : ℤ) ≤ |val x| := by
      intro x hx h
      obtain ⟨a, b⟩ := (step_iff x).1 h
      have := ge_of_not_tiny hx b
      exact ⟨abs_pos.1 ((two_zpow_pos _).trans_le this), (anLo_cond hx).1 a, this⟩
    refine ⟨fun x hx h0 => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
    · by_cases h : alt64Cond wAnLo x
      · by_cases h' : inStep x
        · obtain ⟨-, b, c⟩ := low hx h'
          rw [step h']
          have both := sin_just_below h0 b
          exact subStepM_isRound hm hx c (b.le.trans ((by norm_num : (1 : ℝ) / 2 ^ 27 ≤ 1).trans
            (one_le_zpow₀ (by norm_num) (by norm_num)))) both.1 both.2
        · rw [slow (fun h'' => h''.2 h) h']; exact ds x hx h0
      · rcases (mid hx h).1 with h1 | h1
        · rw [h1]; exact ds x hx h0
        · exact h1
    · by_cases h : alt64Cond wAnLo x
      · by_cases h' : inStep x
        · obtain ⟨a, b, -⟩ := low hx h'
          rw [step h']
          have both := cos_just_below a b
          exact oneStepM_isRound hm both.1 both.2
        · rw [slow (fun h'' => h''.2 h) h']; exact dc x hx
      · rcases (mid hx h).2 with h1 | h1
        · rw [h1]; exact dc x hx
        · exact h1
    · rw [slow (fun h => hx h.1) (fun h => hx (anInf_cond (lt_trans ((step_iff x).1 h).1 (by decide))))]
      exact dn x hx
    · rw [slow (fun h => h.2 (zero hx h0).1) (zero hx h0).2]; exact dz x hx h0

end Mathri.Special.Sincos
