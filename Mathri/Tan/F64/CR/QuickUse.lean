/-
Two more uses of the first stage of `mathri_tan_cr` (`Mathri.Tan.tqKer`), whose value `q0 + rr·inv` is within
`292·2^-69` of `tan x`, relatively, where its two gates pass (`tq_near`):

* `tqP0Fn`, the faithful `tan`: the result without the rounding test;
* `tqInFn`, the strict enclosure: the neighbour test (`Mathri.F64.NbrS`) on
  `lo = q0 + fma(rr, inv, -w)`, `hi = q0 + fma(rr, inv, w)`, `w` a little less than half a unit of `q0`.

    if 2^-26 ≤ |x| < 2^30  and  |x| < 2^37·|q0|, about,  and  |q0| < 2^9:  the result (if the test passes)
    else slow(x)

No axiom in either.
-/
module

public import Mathri.Tan.F64.CR.QuickFn
public import Mathri.F64.NbrIR
public import Mathri.F64.NbrS
public import Mathri.Sin.F64.SlowCall
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Tan

open Mathri.Sin Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The programs -/

/-- The gates on the word `ax` of `|x|` and on `q0`: `a` where both pass, else `b`. -/
def tqGated {α : Type} (ax : BitVec 64) (q0 : Binary64) (a b : α) : α :=
  if ax.toNat < ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits q0) &&&
      0x7fffffffffffffff#64) + 0x0250000000000000#64).toNat then
    if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits q0) &&& 0x7fffffffffffffff#64).toNat <
        (0x4080000000000000#64).toNat then a
    else b
  else b

/-- The Lean model of both: `f` on the kernel's values. -/
def tqUseF {α : Type} (ws : List (BitVec 64)) (f : Binary64 × Binary64 × Binary64 → α → α)
    (slow : Binary64 → α) (x : Binary64) : α :=
  if ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) -
      0x3e50000000000000#64).toNat < (0x0380000000000000#64).toNat then
    tqGated (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) (tqHL ws x).1
      (f (tqHL ws x) (slow x)) (slow x)
  else slow x

/-- The context of the ends: `[aq, inv, rr, q0, r, rl, rh, kf, kf0, ax, x]`, `aq` the word of `|q0|`. -/
abbrev TqCtx : List Ty :=
  [.u64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .f64, .u64, .f64]

/-- The program around the end `e`, over the slow path `s` (a cold call on a variable) and `s0`, the same
out of the range (a call that is not cold: a vector runs it once, on its lanes there). -/
def tqUseIR (ws : List (BitVec 64)) {t : Ty} (e : Exp TqCtx t)
    (s s0 : {Γ : List Ty} → Exp Γ .f64 → Exp Γ t) : Exp [.f64] t :=
  .note (.rem "The first stage of the correctly rounded tan for 2^-26 <= |x| < 2^30, else the slow program.") <|
  .let_ "ax" (.and (.bits64 (v# 0)) (.word (0x7fffffffffffffff#64)))
  (.ite (.expect (.ult (.isub (v# 0) (.word (0x3e50000000000000#64)))
      (.word (0x0380000000000000#64))) true)
    (.note (.rem "\nCody-Waite: kf = round(x*128/pi) (low bits of kf0), rh + rl = x - kf*pi/128.") <|
     .let_ "kf0" (.fma64 (v# 1) (.f64 wMK) (.f64 wC))
    (.let_ "kf" (.sub64 (v# 0) (.f64 wC))
    (.let_ "rh" (.fma64 (v# 0) (.f64 wNP1) (v# 3))
    (.let_ "rl" (.mul64 (v# 1) (.f64 wqNP2))
    (.let_ "r" (.add64 (v# 1) (v# 0))
    (unpack3 (tqCall ws (.trunc (.bits64 (v# 4))) (v# 2) (v# 1) (v# 0))
      (.note (.rem "\ntan x ~ q0 + rr*inv is good enough for |x| < ~2^37*|q0| and |q0| < 2^9.") <|
       .let_ "aq" (.and (.bits64 (v# 2)) (.word (0x7fffffffffffffff#64)))
      (.ite (.expect (.ult (v# 9) (.iadd (v# 0) (.word (0x0250000000000000#64)))) true)
        (.ite (.expect (.ult (v# 0) (.word (0x4080000000000000#64))) true) e (s (v# 10)))
        (s (v# 10))))))))))
    (s0 (v# 1)))

/-- `tqUseIR` against its model, for `e` and `s` of values `E` and `Sl`. -/
private theorem tqUseIR_eval (ws : List (BitVec 64)) {t : Ty} {e : Exp TqCtx t}
    {s s0 : {Γ : List Ty} → Exp Γ .f64 → Exp Γ t} {E : Binary64 × Binary64 × Binary64 → t.denote → t.denote}
    {Sl : Binary64 → t.denote} (x : Binary64)
    (hs : ∀ {Γ : List Ty} (y : Exp Γ .f64) (ρ : Env Γ), (s y).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      Sl (y.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ))
    (hs0 : ∀ {Γ : List Ty} (y : Exp Γ .f64) (ρ : Env Γ), (s0 y).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      Sl (y.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ))
    (he : ∀ aq q0 rr inv r rl rh kf kf0 ax, e.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons aq (.cons inv (.cons rr (.cons q0 (.cons r (.cons rl (.cons rh (.cons kf (.cons kf0 (.cons ax
        (.cons x .nil))))))))))) = E (q0, rr, inv) (Sl x)) :
    (tqUseIR ws e s s0).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      tqUseF ws E Sl x := by
  have hK : tqKer ws ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (qkRed x).1)).setWidth 32)
      (qkRed x).2.1 (qkRed x).2.2.1 (qkRed x).2.2.2 = tqHL ws x := (rfl)
  simp only [qkRed] at hK
  rw [tqUseIR]
  simp only [Exp.evalP, Env.get, unpack3_eval, decide_eq_true_eq, hs, hs0]
  rw [tqCall_eval (q := tqHL ws x) (hq := by simpa only [Exp.evalP, Env.get] using hK)]
  simp only [he]
  rfl

/-! ### The faithful `tan` -/

/-- The end of `p0`. -/
def tqP0End (q : Binary64 × Binary64 × Binary64) (_ : Binary64) : Binary64 :=
  ExecFloat.Binary.fma q.2.1 q.2.2 q.1

/-- The program. -/
def tqP0Fn (name : String) (ws : List (BitVec 64)) (sname : String) (slow : Fn1D) : Fn1D :=
  ⟨name, tqUseIR ws (.fma64 (v# 2) (v# 1) (v# 3)) (fun {_} y => retryD slow sname y)
    (fun {_} y => warmD slow sname y)⟩

theorem tqP0Fn_run (name : String) (ws : List (BitVec 64)) (sname : String) (slow : Fn1D)
    (x : Binary64) : (tqP0Fn name ws sname slow).run x = tqUseF ws tqP0End slow.run x :=
  tqUseIR_eval (t := .f64) ws (s := fun {_} y => retryD slow sname y) 
    (s0 := fun {_} y => warmD slow sname y) (E := tqP0End)
    (Sl := slow.run) x (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => rfl)

/-! ### The enclosure -/

/-- `53·2^52 + D`, `D = 294·2^38`. -/
def wtNbr : BitVec 64 := 0x0350498000000000#64

/-- The two ends. -/
def tqEnds (q : Binary64 × Binary64 × Binary64) : Binary64 × Binary64 :=
  (q.1 + ExecFloat.Binary.fma q.2.1 q.2.2 (-nbrHalf wtNbr q.1),
    q.1 + ExecFloat.Binary.fma q.2.1 q.2.2 (nbrHalf wtNbr q.1))

/-- The ends in MathriIR, `slow` where the neighbour test fails. -/
def tqInEndIR (s : {Γ : List Ty} → Exp Γ .f64 → Exp Γ (.tup [.f64, .f64])) :
    Exp TqCtx (.tup [.f64, .f64]) :=
  .note (.rem "lo and hi are the ends of q0 + rr*inv -+ w, w a little less than half a unit of q0: adjacent") <|
  .note (.rem "doubles around tan x if the test passes.") <|
  .let_ "w" (nbrHalfIR wtNbr (v# 3))
  (.let_ "lo" (.add64 (v# 4) (.fma64 (v# 3) (v# 2) (.neg64 (v# 0))))
  (.let_ "hi" (.add64 (v# 5) (.fma64 (v# 4) (v# 3) (v# 1)))
    (nbrEndSIR (s (v# 13)))))

/-- The program. -/
def tqInFn (name : String) (ws : List (BitVec 64)) (sname : String) (slow : Fn1DI) : Fn1DI :=
  ⟨name, tqUseIR ws (tqInEndIR (fun {_} y => retryDI slow sname y)) (fun {_} y => retryDI slow sname y)
    (fun {_} y => warmDI slow sname y)⟩

private def tup2 (p : Binary64 × Binary64) : Binary64 × Binary64 × Unit := (p.1, p.2, ())

private theorem run_of_eval (f : Fn1DI) (x : Binary64) (p : Binary64 × Binary64)
    (h : f.body.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = tup2 p) :
    f.run x = p := by
  have e : f.run x = ((f.body.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)).1,
    (f.body.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)).2.1) := (rfl)
  rw [e, h]; rfl

private theorem tqInEndIR_eval (sname : String) (slow : Fn1DI) (aq ax : BitVec 64)
    (q0 rr inv r rl rh kf kf0 x : Binary64) :
    (tqInEndIR (fun {_} y => retryDI slow sname y)).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons aq (.cons inv (.cons rr (.cons q0 (.cons r (.cons rl (.cons rh (.cons kf (.cons kf0 (.cons ax
        (.cons x .nil))))))))))) = tup2 (nbrSelS (tqEnds (q0, rr, inv)) (slow.run x)) := by
  unfold tqInEndIR
  simp only [Exp.evalP, Env.get, nbrHalfIR]
  rw [nbrEndSIR_eval (z := slow.run x) _ _ _ (by rfl)]
  rfl

theorem tqInFn_run (name : String) (ws : List (BitVec 64)) (sname : String) (slow : Fn1DI)
    (x : Binary64) :
    (tqInFn name ws sname slow).run x = tqUseF ws (fun q z => nbrSelS (tqEnds q) z) slow.run x := by
  refine run_of_eval _ _ _ ?_
  refine (tqUseIR_eval (t := .tup [.f64, .f64]) ws (s := fun {_} y => retryDI slow sname y)
    (s0 := fun {_} y => warmDI slow sname y)
    (E := fun q _ => tup2 (nbrSelS (tqEnds q) (slow.run x))) (Sl := fun y => tup2 (slow.run y)) x
    (fun _ _ => rfl) (fun _ _ => rfl) (fun aq q0 rr inv r rl rh kf kf0 ax =>
      tqInEndIR_eval sname slow aq ax q0 rr inv r rl rh kf kf0 x)).trans ?_
  unfold tqUseF tqGated
  split_ifs <;> rfl

/-! ## The proofs -/

/-- The slow path's value, or `f`'s on a kernel value near `tan x`. -/
theorem tqUseF_cases {α : Type} {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (hw : tabRot T.ws = true)
    (f : Binary64 × Binary64 × Binary64 → α → α) (slow : Binary64 → α) (x : Binary64) :
    tqUseF T.ws f slow x = slow x ∨ (Fin64 x ∧ 1 / 2 ^ 26 ≤ |val x| ∧
      tqUseF T.ws f slow x = f (tqHL T.ws x) (slow x) ∧
      Fin64 (tqHL T.ws x).1 ∧ Fin64 (tqHL T.ws x).2.1 ∧ Fin64 (tqHL T.ws x).2.2 ∧
      |val (tqHL T.ws x).1 + val (tqHL T.ws x).2.1 * val (tqHL T.ws x).2.2 - Real.tan (val x)| ≤
        292 / 2 ^ 69 * |Real.tan (val x)| ∧
      |val (tqHL T.ws x).2.1 * val (tqHL T.ws x).2.2| ≤ 1 / 2 ^ 32 * |Real.tan (val x)| ∧
      1 / 2 ^ 70 ≤ |Real.tan (val x)| ∧ |Real.tan (val x)| ≤ 2 ^ 61) := by
  unfold tqUseF tqGated
  split_ifs with h1 h3 h4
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
    exact ⟨hx, hlo, rfl, tq_near hok hcr hw hx hlo hhi hg h4⟩
  all_goals left; rfl

/-- **The faithful `tan`**, over a faithful slow path. -/
theorem tqP0Fn_spec {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (hw : tabRot T.ws = true)
    {slow : Fn1D} (hs : TanSpec64 slow.run 0) (name sname : String) :
    TanSpec64 (tqP0Fn name T.ws sname slow).run 0 := by
  rw [show (tqP0Fn name T.ws sname slow).run = _ from funext (tqP0Fn_run name T.ws sname slow)]
  have key := tqUseF_cases hok hcr hw tqP0End slow.run
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · rcases key x with h | ⟨-, -, h, f1, f2, f3, r1, -, -, r4⟩
    · rw [h]; exact hs.1 x hx
    · rw [h, zpow_zero, one_mul]
      unfold tqP0End
      have f : Fin64 (ExecFloat.Binary.fma (tqHL T.ws x).2.1 (tqHL T.ws x).2.2 (tqHL T.ws x).1) :=
        fma_fin f2 f3 f1 (fin_le (by
          rw [add_comm]; have := abs_le_of_sub r1; linarith only [this, r4]))
      refine ⟨f, ?_⟩
      rw [fma_val f, add_comm]
      refine faithful (r1.trans ?_)
      have h2 := ulp_ge (Real.tan (val x))
      rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at h2
      linarith only [h2, abs_nonneg (Real.tan (val x))]
  · rcases key x with h | ⟨h, -⟩
    · rw [h]; exact hs.2.1 x hx
    · exact absurd h hx
  · rcases key x with h | ⟨-, h, -⟩
    · rw [h]; exact hs.2.2 x hx h0
    · rw [h0, abs_zero] at h; norm_num at h

/-- **The ends are strict** where they pass the neighbour test. -/
private theorem tq_nbr {q : Binary64 × Binary64 × Binary64} {t : ℝ} (f1 : Fin64 q.1) (f2 : Fin64 q.2.1)
    (f3 : Fin64 q.2.2) (r1 : |val q.1 + val q.2.1 * val q.2.2 - t| ≤ 292 / 2 ^ 69 * |t|)
    (r2 : |val q.2.1 * val q.2.2| ≤ 1 / 2 ^ 32 * |t|) (r3 : 1 / 2 ^ 70 ≤ |t|) (r4 : |t| ≤ 2 ^ 61)
    (ht : nbrOKS (tqEnds q).1 (tqEnds q).2) : EnclX (tqEnds q).1 (tqEnds q).2 t := by
  obtain ⟨a, b, c⟩ := q
  dsimp only [tqEnds] at *
  have h0 := abs_nonneg t
  have b1 := abs_le_of_sub r1
  have b2 := abs_sub_abs_le_abs_sub t (val a + val b * val c)
  rw [abs_sub_comm] at b2
  have b3 := abs_add_le (val a) (val b * val c)
  have b4 := abs_sub (val a + val b * val c) (val b * val c)
  rw [add_sub_cancel_right] at b4
  have hal : 9999 / 10000 * |t| ≤ |val a| := by linarith only [b2, b3, r1, r2, h0]
  have hau : |val a| ≤ 10001 / 10000 * |t| := by linarith only [b1, b4, r2, h0]
  have ha1 : (2 : ℝ) ^ (-900 : ℤ) ≤ |val a| := by
    refine le_trans (zpow_le_zpow_right₀ (by norm_num) (show (-900 : ℤ) ≤ -72 by norm_num)) ?_
    norm_num; linarith only [hal, r3]
  have hK : wtNbr.toNat = 53 * 2 ^ 52 + 294 * 2 ^ 38 := by decide
  obtain ⟨fw, i, vw, i1, -⟩ := nbrHalf_spec hK (by norm_num) (by norm_num) f1 ha1
  have hwb : |val (nbrHalf wtNbr a)| ≤ 1 / 2 ^ 52 * |val a| := by
    have hi := two_zpow_pos i
    rw [vw, abs_of_nonneg (mul_nonneg hi.le (by push_cast; norm_num))]
    push_cast; linarith only [i1, hi]
  have fb : ∀ w : Binary64, Fin64 w → |val w| ≤ 1 / 2 ^ 52 * |val a| →
      Fin64 (ExecFloat.Binary.fma b c w) ∧
        |val (ExecFloat.Binary.fma b c w) - (val b * val c + val w)| ≤ 1 / 2 ^ 80 * |val a| := fun w fw hw => by
    have m := abs_add_le (val b * val c) (val w)
    have f : Fin64 (ExecFloat.Binary.fma b c w) := fma_fin f2 f3 fw (fin_le (by
      linarith only [m, hw, r2, hau, r4, h0]))
    refine ⟨f, ?_⟩
    have e := weaken_η (roundAt_err (val b * val c + val w))
    rw [← fma_val f] at e
    linarith only [e, m, hw, r2, hal, r3, h0]
  obtain ⟨g1, e1⟩ := fb (-nbrHalf wtNbr a) (neg_fin fw) (by rw [val_neg fw, abs_neg]; exact hwb)
  obtain ⟨g2, e2⟩ := fb (nbrHalf wtNbr a) fw hwb
  rw [val_neg fw, ← sub_eq_add_neg] at e1
  refine nbr_ends (β := val b * val c) (ε := 29203 / 100 / 2 ^ 69) (ρ := 1 / 2 ^ 80) (κ := 1 / 2 ^ 31) hK
    (by norm_num) (by norm_num) f1 f1 g1 g2 ha1 (by linarith only [abs_nonneg (val a)]) ?_ (by norm_num) ?_
    (by norm_num) e1 e2 ?_ ?_ ht
  · refine le_trans (show |val a| ≤ 2 ^ (62 : ℤ) by norm_num; linarith only [hau, r4]) ?_
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  · linarith only [r2, hal, h0]
  · linarith only [r1, hal, h0]
  · push_cast; linarith only [abs_nonneg (val a)]

/-- **The strict enclosure of `tan`**, over a strict slow path. -/
theorem tqInFn_spec {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (hw : tabRot T.ws = true)
    {slow : Fn1DI} (hs : TanSpec64In slow.run) (name sname : String) :
    TanSpec64In (tqInFn name T.ws sname slow).run := by
  rw [show (tqInFn name T.ws sname slow).run = _ from funext (tqInFn_run name T.ws sname slow)]
  have key := tqUseF_cases hok hcr hw (fun q z => nbrSelS (tqEnds q) z) slow.run
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · rcases key x with h | ⟨-, -, h, f1, f2, f3, r1, r2, r3, r4⟩
    · rw [h]; exact hs.1 x hx
    · rw [h]; exact nbrSelS_enclX (tq_nbr f1 f2 f3 r1 r2 r3 r4) (hs.1 x hx)
  · rcases key x with h | ⟨h, -⟩
    · rw [h]; exact hs.2.1 x hx
    · exact absurd h hx
  · rcases key x with h | ⟨-, h, -⟩
    · rw [h]; exact hs.2.2 x hx h0
    · rw [h0, abs_zero] at h; norm_num at h

end Mathri.Tan
