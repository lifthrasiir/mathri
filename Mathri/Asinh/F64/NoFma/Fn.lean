/-
The fast paths of the binary64 `asinh`, `acosh` and `atanh` without FMA, on `h + l` near the function
within `e` (`Mathri.Asinh.F64.NoFma.Near`), in front of other programs:

* `nkP0IR`: `h + l`, faithful, then given its sign and, for `atanh`, halved, which is exact;
* `nkCrIR`: the same where `h + (l - e)` and `h + (l + e)` are the same number, correctly rounded;
* `nkInIR`: the ends of the neighbour test, on `h`, `l` and `e` with the sign and halved.

The domains are those of the fast paths with FMA.
-/
module

public import Mathri.Asinh.F64.IN.Quick
public import Mathri.Asinh.F64.NoFma.Near
public import Mathri.Asinh.F64.P0.Fn
import Mathri.Asinh.F64.CR.Spec
import Mathri.F64.EFT
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## The ends -/

private theorem sum_le {h l e : Binary64} {Y : ℝ} (k : KNear h l e Y) : |val (h + l)| ≤ 2 ^ 13 := by
  have h1 := k.h1
  have hl := k.hl
  have h3 := abs_add_le (val h) (val l)
  have b : |val h + val l| ≤ 2000 := by linarith only [h1, hl, h3]
  obtain ⟨-, r⟩ := lf_add k.fh k.fl (b.trans (by norm_num))
  have := (r.abs_le b).2
  exact this.trans (by norm_num)

private theorem sum_ge {h l e : Binary64} {Y : ℝ} (k : NkNear h l e Y) : 1 / 2 ^ 100 ≤ |val (h + l)| := by
  have h0 := k.h0
  have h1 := k.h1
  have hl := k.hl
  have h2 := abs_add_le (val h) (val l)
  have h3 := abs_sub_abs_le_abs_sub (val h) (-val l)
  rw [abs_neg, sub_neg_eq_add] at h3
  have b : |val h + val l| ≤ 2 * |val h| := by linarith only [hl, h2, abs_nonneg (val h)]
  obtain ⟨-, r⟩ := lf_add k.fh k.fl (by linarith only [b, h1])
  have e := (r.abs_le b).1
  have h4 := abs_sub_abs_le_abs_sub (val h + val l) (val (h + l))
  rw [abs_sub_comm] at h4
  linarith only [h3, h4, e, hl, h0]

/-- `h + l`, given the sign of `x` and halved as `nkFinIR` says. -/
def nkP0IR (sg half : Bool) : Exp NkCtx .f64 := nkFinIR sg half (.add64 (v# 1) (v# 0)) (v# 27)

/-- `nkP0IR`, or `g` where the rounding test fails: the test is the same at half the numbers. -/
def nkCrIR (sg half : Bool) (g : Fn1D) (cold : String) : Exp NkCtx .f64 :=
  .note (.rem "\nthe rounding test: h + l where h + (l - e) and h + (l + e) are the same number, else the") <|
  .note (.rem "slow path") <|
  .ite (.expect (.ult (.word 0#64) (.xor (.bits64 (.add64 (v# 1) (.sub64 (v# 0) (v# 2))))
      (.bits64 (.add64 (v# 1) (.add64 (v# 0) (v# 2)))))) false)
    (g.cold cold (v# 27)) (nkP0IR sg half)

/-- The ends of the neighbour test, or `g`'s. -/
def nkInIR (g : Fn1DI) (cold : String) : Exp NkCtx (.tup [.f64, .f64]) := kendsIR (g.cold cold (v# 30))

/-- `f (h + l)`, or `slow`. -/
def nkCr (h l e slow : Binary64) (f : Binary64 → Binary64) : Binary64 :=
  if 0 < (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (h + (l - e))) ^^^
    BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (h + (l + e)))).toNat then slow else f (h + l)

theorem nkCr_spec {h l e slow : Binary64} {Y R : ℝ} {f : Binary64 → Binary64} (k : KNear h l e Y)
    (hs : Fin64 slow ∧ val slow = Model.roundAt fmt R)
    (hf : ∀ z, Fin64 z → val z = Model.roundAt fmt Y → |val z| ≤ 2 ^ 13 →
      Fin64 (f z) ∧ val (f z) = Model.roundAt fmt R) :
    Fin64 (nkCr h l e slow f) ∧ val (nkCr h l e slow f) = Model.roundAt fmt R := by
  unfold nkCr
  split_ifs with hx
  · exact hs
  · have h1 := k.h1
    have hl := k.hl
    have he := k.he
    obtain ⟨fz, vz⟩ := ziv_mid k.fh k.fl k.fe le_rfl k.e0 (by linarith only [he, h1]) (by linarith only [hl, h1])
      (by linarith only [h1]) k.near (lf_eq_of_xor hx)
    exact hf _ fz vz (sum_le k)

theorem nkP0IR_eval (sg half : Bool) {l h e x : Binary64} {ρ : Env (.f64 :: .f64 :: .f64 :: Log1p.LnCtx [.f64])}
    {pool : Nat → Binary32}
    (hx : (v# 24 : Exp (.f64 :: .f64 :: .f64 :: Log1p.LnCtx [.f64]) .f64).evalP pool ρ = x) :
    (nkP0IR sg half).evalP pool (.cons l (.cons h (.cons e ρ))) = nkFin sg half (h + l) x := by
  unfold nkP0IR
  rw [nkFinIR_eval]
  refine congrArg _ ?_
  simp only [Exp.evalP, Env.get] at hx ⊢; exact hx

theorem nkCrIR_eval (sg half : Bool) (g : Fn1D) (cold : String) {l h e x : Binary64}
    {ρ : Env (.f64 :: .f64 :: .f64 :: Log1p.LnCtx [.f64])}
    (hx : (v# 24 : Exp (.f64 :: .f64 :: .f64 :: Log1p.LnCtx [.f64]) .f64).evalP
      (fun w => ExecFloat.Binary.ofNatBits w) ρ = x) :
    (nkCrIR sg half g cold).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons l (.cons h (.cons e ρ))) =
      nkCr h l e (g.run x) (fun z => nkFin sg half z x) := by
  have hc : (g.cold cold (v# 27 : Exp NkCtx .f64)).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons l (.cons h (.cons e ρ))) = g.run x := by
    rw [Fn1D.cold_eval]
    refine congrArg g.run ?_
    simp only [Exp.evalP, Env.get] at hx ⊢; exact hx
  have hp := nkP0IR_eval sg half (l := l) (h := h) (e := e) hx
  unfold nkCrIR nkCr
  generalize g.run x = s at hc ⊢
  generalize g.cold cold (v# 27 : Exp NkCtx .f64) = c at hc ⊢
  simp only [Exp.evalP, Env.get, hc, hp, decide_eq_true_eq]
  rfl

theorem nkInIR_eval (g : Fn1DI) (cold : String) {l h e x : Binary64}
    {ρ : Env (.f64 :: .f64 :: .f64 :: Log1p.LnCtx [.f64])}
    (hx : (v# 24 : Exp (.f64 :: .f64 :: .f64 :: Log1p.LnCtx [.f64]) .f64).evalP
      (fun w => ExecFloat.Binary.ofNatBits w) ρ = x) :
    (nkInIR g cold).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons l (.cons h (.cons e ρ))) =
      ((nbrSelS (kends h l e) (g.run x)).1, (nbrSelS (kends h l e) (g.run x)).2, ()) := by
  refine kendsIR_eval _ _ _ _ fun a b c => ?_
  rw [Fn1DI.cold_eval]
  have : (v# 30 : Exp (.f64 :: .f64 :: .f64 :: NkCtx) .f64).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons a (.cons b (.cons c (.cons l (.cons h (.cons e ρ)))))) = x := by
    simp only [Exp.evalP, Env.get] at hx ⊢; exact hx
  rw [this]

/-! ## The programs -/

/-- A program: the end `body` on the kernel at the argument `arg`, where `dom` holds, `off` elsewhere. -/
def nkFn {t : Ty} (sg half : Bool) (dom : Exp [.f64] .bool) (arg : Exp [.f64] (.tup [.f64, .f64]))
    (body : Exp NkCtx t) (off : Exp [.f64] t) : Exp [.f64] t := knIR dom arg (nkIR sg half body) off

/-- `asinh`'s and `atanh`'s arguments, on `[x]`. -/
def asnArgIR : Exp [.f64] (.tup [.f64, .f64]) := .let_ "a" absOneIR asnXIR
@[inherit_doc asnArgIR]
def atnArgIR : Exp [.f64] (.tup [.f64, .f64]) := .let_ "a" absOneIR atnXIR

theorem asnArgIR_eval (x : Binary64) : asnArgIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
    ((asnX (absOne x)).2, (asnX (absOne x)).1, ()) := by
  unfold asnArgIR; rw [let_evalP (absOneIR_eval x)]; exact asnXIR_eval _ _ _

theorem atnArgIR_eval (x : Binary64) : atnArgIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
    ((atnX (absOne x)).2, (atnX (absOne x)).1, ()) := by
  unfold atnArgIR; rw [let_evalP (absOneIR_eval x)]; exact atnXIR_eval _ _ _

theorem nkFn_p0 {sg half : Bool} {dom : Exp [.f64] .bool} {arg : Exp [.f64] (.tup [.f64, .f64])}
    {off : Exp [.f64] .f64} {D : Bool} {X T x : Binary64}
    (hd : dom.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = D)
    (ha : arg.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = (T, X, ())) :
    (nkFn false false dom arg (nkP0IR sg half) off).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons x .nil) =
      if D = true then nkFin sg half ((nkHL X T).1 + (nkHL X T).2) x
      else off.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) := by
  refine (knIR_eval hd ha).trans ?_
  obtain ⟨ρ, h, hx⟩ := nkIR_eval false false (nkP0IR sg half) X T x (fun w => ExecFloat.Binary.ofNatBits w)
  rw [h, nkP0IR_eval sg half hx]; rfl

theorem nkFn_cr {sg half : Bool} {dom : Exp [.f64] .bool} {arg : Exp [.f64] (.tup [.f64, .f64])}
    {g : Fn1D} {cold : String} {D : Bool} {X T x : Binary64}
    (hd : dom.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = D)
    (ha : arg.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = (T, X, ())) :
    (nkFn false false dom arg (nkCrIR sg half g cold) (g.cold cold (v# 0))).evalP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      if D = true then nkCr (nkHL X T).1 (nkHL X T).2 (nkE X T) (g.run x) (fun z => nkFin sg half z x)
      else g.run x := by
  refine (knIR_eval hd ha).trans ?_
  obtain ⟨ρ, h, hx⟩ := nkIR_eval false false (nkCrIR sg half g cold) X T x
    (fun w => ExecFloat.Binary.ofNatBits w)
  rw [h, nkCrIR_eval sg half g cold hx, Fn1D.cold_eval]
  rfl

theorem nkFn_in {sg half : Bool} {dom : Exp [.f64] .bool} {arg : Exp [.f64] (.tup [.f64, .f64])}
    {g : Fn1DI} {cold : String} {off : Exp [.f64] (.tup [.f64, .f64])} {D : Bool} {X T x : Binary64}
    (hd : dom.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = D)
    (ha : arg.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = (T, X, ()))
    (ho : off.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = ((g.run x).1, (g.run x).2, ()))
    (name : String) :
    (⟨name, nkFn sg half dom arg (nkInIR g cold) off⟩ : Fn1DI).run x =
      if D = true then nbrSelS (kends
      (nkH sg half X T x) (nkL sg half X T x) (nkEE half X T x)) (g.run x)
      else g.run x := by
  have e : (nkFn sg half dom arg (nkInIR g cold) off).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons x .nil) = if D = true then
        ((nbrSelS (kends (nkH sg half X T x) (nkL sg half X T x) (nkEE half X T x)) (g.run x)).1,
          (nbrSelS (kends (nkH sg half X T x) (nkL sg half X T x) (nkEE half X T x)) (g.run x)).2, ())
        else ((g.run x).1, (g.run x).2, ()) := by
    refine (knIR_eval hd ha).trans ?_
    obtain ⟨ρ, h, hx⟩ := nkIR_eval sg half (nkInIR g cold) X T x (fun w => ExecFloat.Binary.ofNatBits w)
    rw [h, ho, nkInIR_eval g cold hx]
  refine Log1p.fn1di_run _ _ _ (e.trans ?_)
  by_cases h : D = true
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]

/-! ## The functions -/

private theorem asDomIR_eval (x : Binary64) :
    asDomIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = asDom x := by
  simp only [asDomIR, Exp.evalP, Env.get]; rfl
private theorem acDomIR_eval (x : Binary64) :
    acDomIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = acDom x := by
  simp only [acDomIR, Exp.evalP, Env.get]; rfl
private theorem atDomIR_eval (x : Binary64) :
    atDomIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = atDom x := by
  simp only [atDomIR, Exp.evalP, Env.get]; rfl

/-- `asinh`: faithful, `g` elsewhere. -/
def asnP0Fn (g : Fn1D) (name : String) : Fn1D :=
  ⟨name, nkFn false false asDomIR asnArgIR (nkP0IR true false) g.body⟩
/-- `acosh`. -/
def acnP0Fn (g : Fn1D) (name : String) : Fn1D := ⟨name, nkFn false false acDomIR acnXIR (nkP0IR false false) g.body⟩
/-- `atanh`. -/
def atnP0Fn (g : Fn1D) (name : String) : Fn1D := ⟨name, nkFn false false atDomIR atnArgIR (nkP0IR true true) g.body⟩

/-- `asinh`: correctly rounded, `g` its slow path, printed as the cold function `cold`. -/
def asnCrFn (g : Fn1D) (cold name : String) : Fn1D :=
  ⟨name, nkFn false false asDomIR asnArgIR (nkCrIR true false g cold) (g.cold cold (v# 0))⟩
/-- `acosh`. -/
def acnCrFn (g : Fn1D) (cold name : String) : Fn1D :=
  ⟨name, nkFn false false acDomIR acnXIR (nkCrIR false false g cold) (g.cold cold (v# 0))⟩
/-- `atanh`. -/
def atnCrFn (g : Fn1D) (cold name : String) : Fn1D :=
  ⟨name, nkFn false false atDomIR atnArgIR (nkCrIR true true g cold) (g.cold cold (v# 0))⟩

/-- `asinh`: the interval. -/
def asnInFn (g : Fn1DI) (cold name : String) : Fn1DI :=
  ⟨name, nkFn true false asDomIR asnArgIR (nkInIR g cold) (asInOffIR g cold)⟩
/-- `acosh`. -/
def acnInFn (g : Fn1DI) (cold name : String) : Fn1DI :=
  ⟨name, nkFn false false acDomIR acnXIR (nkInIR g cold) (g.cold cold (v# 0))⟩
/-- `atanh`. -/
def atnInFn (g : Fn1DI) (cold name : String) : Fn1DI :=
  ⟨name, nkFn true true atDomIR atnArgIR (nkInIR g cold) (atInOffIR g cold)⟩

/-! ### What they compute -/

theorem asnP0Fn_run (g : Fn1D) (name : String) (x : Binary64) : (asnP0Fn g name).run x =
    if asDom x = true then nkFin true false ((nkHL (asnX (absOne x)).1 (asnX (absOne x)).2).1 +
      (nkHL (asnX (absOne x)).1 (asnX (absOne x)).2).2) x else g.run x :=
  nkFn_p0 (asDomIR_eval x) (asnArgIR_eval x)

theorem asnCrFn_run (g : Fn1D) (cold name : String) (x : Binary64) : (asnCrFn g cold name).run x =
    if asDom x = true then nkCr (nkHL (asnX (absOne x)).1 (asnX (absOne x)).2).1
      (nkHL (asnX (absOne x)).1 (asnX (absOne x)).2).2 (nkE (asnX (absOne x)).1 (asnX (absOne x)).2)
      (g.run x) (fun z => nkFin true false z x) else g.run x :=
  nkFn_cr (asDomIR_eval x) (asnArgIR_eval x)

theorem acnP0Fn_run (g : Fn1D) (name : String) (x : Binary64) : (acnP0Fn g name).run x =
    if acDom x = true then nkFin false false ((nkHL (acnX x).1 (acnX x).2).1 +
      (nkHL (acnX x).1 (acnX x).2).2) x else g.run x :=
  nkFn_p0 (acDomIR_eval x) (acnXIR_eval x _ _)

theorem acnCrFn_run (g : Fn1D) (cold name : String) (x : Binary64) : (acnCrFn g cold name).run x =
    if acDom x = true then nkCr (nkHL (acnX x).1 (acnX x).2).1
      (nkHL (acnX x).1 (acnX x).2).2 (nkE (acnX x).1 (acnX x).2)
      (g.run x) (fun z => nkFin false false z x) else g.run x :=
  nkFn_cr (acDomIR_eval x) (acnXIR_eval x _ _)

theorem atnP0Fn_run (g : Fn1D) (name : String) (x : Binary64) : (atnP0Fn g name).run x =
    if atDom x = true then nkFin true true ((nkHL (atnX (absOne x)).1 (atnX (absOne x)).2).1 +
      (nkHL (atnX (absOne x)).1 (atnX (absOne x)).2).2) x else g.run x :=
  nkFn_p0 (atDomIR_eval x) (atnArgIR_eval x)

theorem atnCrFn_run (g : Fn1D) (cold name : String) (x : Binary64) : (atnCrFn g cold name).run x =
    if atDom x = true then nkCr (nkHL (atnX (absOne x)).1 (atnX (absOne x)).2).1
      (nkHL (atnX (absOne x)).1 (atnX (absOne x)).2).2 (nkE (atnX (absOne x)).1 (atnX (absOne x)).2)
      (g.run x) (fun z => nkFin true true z x) else g.run x :=
  nkFn_cr (atDomIR_eval x) (atnArgIR_eval x)

/-! ### The special values: off the domains -/

private theorem asinh_ends {F G : Binary64 → Binary64} (off : ∀ x, ¬ asDom x = true → F x = G x)
    (h : AsinhEnds64 G) : AsinhEnds64 F := by
  obtain ⟨e1, e2, e3, e4⟩ := h
  refine ⟨?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · rw [off _ (by decide +kernel)]; exact e1
  · rw [off _ (by decide +kernel)]; exact e2
  · rw [off x (fun h => not_fin_nan hx (asDom_spec h).1)]; exact e3 x hx
  · rw [off x (fun h => by
      have := (asDom_spec h).2.2.1; rw [h0, abs_zero] at this; norm_num at this)]
    exact e4 x hx h0

private theorem acosh_ends {F G : Binary64 → Binary64} (off : ∀ x, ¬ acDom x = true → F x = G x)
    (h : AcoshEnds64 G) : AcoshEnds64 F := by
  obtain ⟨e1, e2⟩ := h
  refine ⟨?_, fun x hx hi => ?_⟩
  · rw [off _ (by decide +kernel)]; exact e1
  · rw [off x (fun h => hx ⟨(acDom_spec h).1, le_trans (by norm_num) (acDom_spec h).2.1⟩)]
    exact e2 x hx hi

private theorem atanh_ends {F G : Binary64 → Binary64} (off : ∀ x, ¬ atDom x = true → F x = G x)
    (h : AtanhEnds64 G) : AtanhEnds64 F := by
  obtain ⟨e1, e2, e3, e4⟩ := h
  refine ⟨?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · rw [off _ (by decide +kernel)]; exact e1
  · rw [off _ (by decide +kernel)]; exact e2
  · rw [off x (fun h => hx ⟨(atDom_spec h).1, (atDom_spec h).2.2.trans (by norm_num)⟩)]
    exact e3 x hx
  · rw [off x (fun h => by
      have := (atDom_spec h).2.1; rw [h0, abs_zero] at this; norm_num at this)]
    exact e4 x hx h0

/-! ### What they promise -/

private theorem asn_p0 {x : Binary64} (hd : asDom x = true) :
    Fin64 (nkFin true false ((nkHL (asnX (absOne x)).1 (asnX (absOne x)).2).1 +
      (nkHL (asnX (absOne x)).1 (asnX (absOne x)).2).2) x) ∧
      |val (nkFin true false ((nkHL (asnX (absOne x)).1 (asnX (absOne x)).2).1 +
        (nkHL (asnX (absOne x)).1 (asnX (absOne x)).2).2) x) - Real.arsinh (val x)| ≤
        2 ^ (0 : ℤ) * ulp (Real.arsinh (val x)) := by
  obtain ⟨hx, hn, -⟩ := asDom_spec hd
  obtain ⟨f, h⟩ := (asnh_near hd).toK.faithful
  rw [(sp64_abs hx hn).2.2.2] at h
  exact sp64_odd Real.arsinh_neg hx hn f h

private theorem asn_cr {x slow : Binary64} (hd : asDom x = true)
    (hs : Fin64 slow ∧ val slow = Model.roundAt fmt (Real.arsinh (val x))) :
    Fin64 (nkCr (nkHL (asnX (absOne x)).1 (asnX (absOne x)).2).1 (nkHL (asnX (absOne x)).1 (asnX (absOne x)).2).2
        (nkE (asnX (absOne x)).1 (asnX (absOne x)).2) slow (fun z => nkFin true false z x)) ∧
      val (nkCr (nkHL (asnX (absOne x)).1 (asnX (absOne x)).2).1 (nkHL (asnX (absOne x)).1 (asnX (absOne x)).2).2
        (nkE (asnX (absOne x)).1 (asnX (absOne x)).2) slow (fun z => nkFin true false z x)) =
        Model.roundAt fmt (Real.arsinh (val x)) := by
  obtain ⟨hx, hn, -⟩ := asDom_spec hd
  refine nkCr_spec (asnh_near hd).toK hs fun z fz vz _ => ?_
  rw [(sp64_abs hx hn).2.2.2] at vz
  exact as_odd_cr Real.arsinh_neg hx hn fz vz

private theorem two_ge {x : Binary64} (hd : atDom x = true) : 1 / 2 ^ 50 ≤ |2 * Real.artanh (|val x|)| := by
  obtain ⟨-, h26, h1⟩ := atDom_spec hd
  have h := at_log_ge (x := |val x|) (by rw [abs_abs]; linarith only [h1])
  rw [abs_abs, show Real.log ((1 + |val x|) / (1 - |val x|)) = 2 * Real.artanh |val x| by
    rw [Real.artanh_eq_half_log ⟨by linarith only [abs_nonneg (val x)], by linarith only [h1]⟩]; ring] at h
  linarith only [h, h26]

private theorem atn_p0 {x : Binary64} (hd : atDom x = true) :
    Fin64 (nkFin true true ((nkHL (atnX (absOne x)).1 (atnX (absOne x)).2).1 +
      (nkHL (atnX (absOne x)).1 (atnX (absOne x)).2).2) x) ∧
      |val (nkFin true true ((nkHL (atnX (absOne x)).1 (atnX (absOne x)).2).1 +
        (nkHL (atnX (absOne x)).1 (atnX (absOne x)).2).2) x) - Real.artanh (val x)| ≤
        2 ^ (0 : ℤ) * ulp (Real.artanh (val x)) := by
  have hx := (atDom_spec hd).1
  have hn := atDom_word hd
  have k := (atnh_near hd).toK
  obtain ⟨f, h⟩ := k.faithful
  have h2 := two_ge hd
  have hu := (nk_two (h2.trans' (by norm_num))).2
  rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hu
  obtain ⟨g, w⟩ := nk_half f (sum_ge (atnh_near hd)) (sum_le k)
  refine sp64_odd (r := ((nkHL (atnX (absOne x)).1 (atnX (absOne x)).2).1 +
    (nkHL (atnX (absOne x)).1 (atnX (absOne x)).2).2) * d64 wHalfFs) artanh_odd hx hn g ?_
  rw [← (sp64_abs hx hn).2.2.2, w, hu,
    show ∀ a b : ℝ, a / 2 - b = (a - 2 * b) / 2 from fun a b => by ring, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith only [h]

private theorem atn_cr {x slow : Binary64} (hd : atDom x = true)
    (hs : Fin64 slow ∧ val slow = Model.roundAt fmt (Real.artanh (val x))) :
    Fin64 (nkCr (nkHL (atnX (absOne x)).1 (atnX (absOne x)).2).1 (nkHL (atnX (absOne x)).1 (atnX (absOne x)).2).2
        (nkE (atnX (absOne x)).1 (atnX (absOne x)).2) slow (fun z => nkFin true true z x)) ∧
      val (nkCr (nkHL (atnX (absOne x)).1 (atnX (absOne x)).2).1 (nkHL (atnX (absOne x)).1 (atnX (absOne x)).2).2
        (nkE (atnX (absOne x)).1 (atnX (absOne x)).2) slow (fun z => nkFin true true z x)) =
        Model.roundAt fmt (Real.artanh (val x)) := by
  have hx := (atDom_spec hd).1
  have hn := atDom_word hd
  refine nkCr_spec (atnh_near hd).toK hs fun z fz vz bz => ?_
  have h2 := two_ge hd
  have hr := (nk_two (h2.trans' (by norm_num))).1
  rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hr
  have he := rn_err (2 * Real.artanh |val x|)
  rw [← vz] at he
  obtain ⟨g, w⟩ := nk_half fz (by
    have := abs_sub_abs_le_abs_sub (2 * Real.artanh |val x|) (val z)
    rw [abs_sub_comm] at this
    linarith only [this, he, h2]) bz
  refine as_odd_cr (z := z * d64 wHalfFs) artanh_odd hx hn g ?_
  rw [← (sp64_abs hx hn).2.2.2, w, vz, hr]

/-- **`asinh` is faithful**, around a faithful program. -/
theorem asnP0Fn_spec {g : Fn1D} (hg : AsinhSpec64 g.run 0) (name : String) :
    AsinhSpec64 (asnP0Fn g name).run 0 := by
  have hr := asnP0Fn_run g name
  refine ⟨fun x hx => ?_, asinh_ends (fun x h => by rw [hr, ite_eq_right h]) hg.2⟩
  rw [hr]
  split_ifs with hd
  · exact asn_p0 hd
  · exact hg.1 x hx

/-- **`asinh` is correctly rounded**, around a slow path that is. -/
theorem asnCrFn_spec {g : Fn1D} (hg : AsinhSpec64CR g.run) (cold name : String) :
    AsinhSpec64CR (asnCrFn g cold name).run := by
  have hr := asnCrFn_run g cold name
  refine ⟨fun x hx => ?_, asinh_ends (fun x h => by rw [hr, ite_eq_right h]) hg.2⟩
  rw [hr]
  split_ifs with hd
  · exact asn_cr hd (hg.1 x hx)
  · exact hg.1 x hx

/-- **`acosh` is faithful**, around a faithful program. -/
theorem acnP0Fn_spec {g : Fn1D} (hg : AcoshSpec64 g.run 0) (name : String) :
    AcoshSpec64 (acnP0Fn g name).run 0 := by
  have hr := acnP0Fn_run g name
  refine ⟨fun x hx h1 => ?_, acosh_ends (fun x h => by rw [hr, ite_eq_right h]) hg.2⟩
  rw [hr]
  split_ifs with hd
  · rw [zpow_zero, one_mul]; exact (acnh_near hd).toK.faithful
  · exact hg.1 x hx h1

/-- **`acosh` is correctly rounded**, around a slow path that is. -/
theorem acnCrFn_spec {g : Fn1D} (hg : AcoshSpec64CR g.run) (cold name : String) :
    AcoshSpec64CR (acnCrFn g cold name).run := by
  have hr := acnCrFn_run g cold name
  refine ⟨fun x hx h1 => ?_, acosh_ends (fun x h => by rw [hr, ite_eq_right h]) hg.2⟩
  rw [hr]
  split_ifs with hd
  · exact nkCr_spec (acnh_near hd).toK (hg.1 x hx h1) fun z fz vz _ => ⟨fz, vz⟩
  · exact hg.1 x hx h1

/-- **`atanh` is faithful**, around a faithful program. -/
theorem atnP0Fn_spec {g : Fn1D} (hg : AtanhSpec64 g.run 0) (name : String) :
    AtanhSpec64 (atnP0Fn g name).run 0 := by
  have hr := atnP0Fn_run g name
  refine ⟨fun x hx h1 => ?_, atanh_ends (fun x h => by rw [hr, ite_eq_right h]) hg.2⟩
  rw [hr]
  split_ifs with hd
  · exact atn_p0 hd
  · exact hg.1 x hx h1

/-- **`atanh` is correctly rounded**, around a slow path that is. -/
theorem atnCrFn_spec {g : Fn1D} (hg : AtanhSpec64CR g.run) (cold name : String) :
    AtanhSpec64CR (atnCrFn g cold name).run := by
  have hr := atnCrFn_run g cold name
  refine ⟨fun x hx h1 => ?_, atanh_ends (fun x h => by rw [hr, ite_eq_right h]) hg.2⟩
  rw [hr]
  split_ifs with hd
  · exact atn_cr hd (hg.1 x hx h1)
  · exact hg.1 x hx h1

theorem asnInFn_run {g : Fn1DI} (ht : TinyIn wT26 (fun x => F64.bits64 (-x)) g) (cold name : String)
    (x : Binary64) :
    (asnInFn g cold name).run x = if asDom x = true then nbrSelS (kends
      (nkH true false (asnX (absOne x)).1 (asnX (absOne x)).2 x)
      (nkL true false (asnX (absOne x)).1 (asnX (absOne x)).2 x)
      (nkEE false (asnX (absOne x)).1 (asnX (absOne x)).2 x)) (g.run x) else g.run x :=
  nkFn_in (asDomIR_eval x) (asnArgIR_eval x) (asInOff_eval ht cold x) name

theorem acnInFn_run {g : Fn1DI} (cold name : String) (x : Binary64) :
    (acnInFn g cold name).run x = if acDom x = true then nbrSelS (kends
      (nkH false false (acnX x).1 (acnX x).2 x)
      (nkL false false (acnX x).1 (acnX x).2 x) (nkEE false (acnX x).1 (acnX x).2 x)) (g.run x) else g.run x :=
  nkFn_in (acDomIR_eval x) (acnXIR_eval x _ _) (Fn1DI.cold_eval g cold _ _) name

theorem atnInFn_run {g : Fn1DI} (ht : TinyIn wT27 F64.bits64 g) (cold name : String) (x : Binary64) :
    (atnInFn g cold name).run x = if atDom x = true then nbrSelS (kends
      (nkH true true (atnX (absOne x)).1 (atnX (absOne x)).2 x)
      (nkL true true (atnX (absOne x)).1 (atnX (absOne x)).2 x)
      (nkEE true (atnX (absOne x)).1 (atnX (absOne x)).2 x)) (g.run x) else g.run x :=
  nkFn_in (atDomIR_eval x) (atnArgIR_eval x) (atInOff_eval ht cold x) name

/-- **`asinh_in` with the fast path encloses strictly**, around a slow path that does. -/
theorem asnInFn_spec {g : Fn1DI} (hg : AsinhSpec64In g.run)
    (ht : TinyIn wT26 (fun x => F64.bits64 (-x)) g) (cold name : String) :
    AsinhSpec64In (asnInFn g cold name).run := by
  have hr := asnInFn_run ht cold name
  obtain ⟨hs, e1, e2, e3, e4⟩ := hg
  have off : ∀ x, ¬ asDom x = true → (asnInFn g cold name).run x = g.run x := fun x h => by
    rw [hr, ite_eq_right h]
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · by_cases hd : asDom x = true
    · rw [hr, ite_eq_left hd]
      exact nbrSelS_enclX (asnh_knear hd).nbr (hs x hx)
    · rw [off x hd]; exact hs x hx
  · rw [off _ (by decide +kernel)]; exact e1
  · rw [off _ (by decide +kernel)]; exact e2
  · rw [off x (fun h => not_fin_nan hx (asDom_spec h).1)]; exact e3 x hx
  · rw [off x (fun h => by
      have := (asDom_spec h).2.2.1; rw [h0, abs_zero] at this; norm_num at this)]
    exact e4 x hx h0

/-- **`acosh_in` with the fast path encloses strictly**, around a slow path that does. -/
theorem acnInFn_spec {g : Fn1DI} (hg : AcoshSpec64In g.run) (cold name : String) :
    AcoshSpec64In (acnInFn g cold name).run := by
  have hr := acnInFn_run (g := g) cold name
  obtain ⟨hs, e0, e1, e2⟩ := hg
  have off : ∀ x, ¬ acDom x = true → (acnInFn g cold name).run x = g.run x := fun x h => by
    rw [hr, ite_eq_right h]
  refine ⟨fun x hx h1 => ?_, ?_, ?_, fun x hx hi => ?_⟩
  · by_cases hd : acDom x = true
    · rw [hr, ite_eq_left hd]; exact nbrSelS_enclX (acnh_near hd).toK.nbr (hs x hx h1)
    · rw [off x hd]; exact hs x hx h1
  · rw [off _ (by decide +kernel)]; exact e0
  · rw [off _ (by decide +kernel)]; exact e1
  · rw [off x (fun h => hx ⟨(acDom_spec h).1, le_trans (by norm_num) (acDom_spec h).2.1⟩)]
    exact e2 x hx hi

/-- **`atanh_in` with the fast path encloses strictly**, around a slow path that does. -/
theorem atnInFn_spec {g : Fn1DI} (hg : AtanhSpec64In g.run)
    (ht : TinyIn wT27 F64.bits64 g) (cold name : String) :
    AtanhSpec64In (atnInFn g cold name).run := by
  have hr := atnInFn_run ht cold name
  obtain ⟨hs, e1, e2, e3, e4⟩ := hg
  have off : ∀ x, ¬ atDom x = true → (atnInFn g cold name).run x = g.run x := fun x h => by
    rw [hr, ite_eq_right h]
  refine ⟨fun x hx h1 => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · by_cases hd : atDom x = true
    · rw [hr, ite_eq_left hd]; exact nbrSelS_enclX (atnh_knear hd).nbr (hs x hx h1)
    · rw [off x hd]; exact hs x hx h1
  · rw [off _ (by decide +kernel)]; exact e1
  · rw [off _ (by decide +kernel)]; exact e2
  · rw [off x (fun h => hx ⟨(atDom_spec h).1, (atDom_spec h).2.2.trans (by norm_num)⟩)]
    exact e3 x hx
  · rw [off x (fun h => by
      have := (atDom_spec h).2.1; rw [h0, abs_zero] at this; norm_num at this)]
    exact e4 x hx h0

end Mathri.Asinh
